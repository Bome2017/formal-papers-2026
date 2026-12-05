module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Youjia Wang, "Spectral
   partitioning for $k$-block averaging kernels of finite Markov chains", arXiv:2608.21466 (v1),
   https://arxiv.org/abs/2608.21466. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21466.SpectralRelaxation

/-!
# The Two-Block Spectral Sweep

Formalization of Section 3 (`\label{sec:two-block}`) of `arXiv:2608.21466v1`:
* `\label{eq:GS-rank-one}`: `twoBlockPart`, `twoBlockVec`, `gibbsKernelOfPart_twoBlockPart`,
  `centeredGibbs_twoBlockPart`, `twoBlockObj`, `twoBlockOpt`, `sqEigVal_zero_le_twoBlockOpt`.
* `\label{eq:delta-two}`, `\label{eq:weighted-two-means}`, `\label{lem:threshold-property}`:
  `twoBlockRoundingErr`, `twoBlockMinRoundingErr`, `blockMean`,
  `twoBlockRoundingErr_eq_weighted_two_means`, `IsThresholdSet`,
  `exists_threshold_minimizer_twoBlockRoundingErr`.
* `\label{alg:two-block-sweep}`, `\label{eq:delta-sweep}`, `\label{thm:two-block-guarantee}`,
  `\label{cor:two-valued}`: `twoBlockSweepOrder`, `twoBlockSweepCut`,
  `twoBlockMinRoundingErr_eq_min_sweep`, `twoBlockSweepOpt`, `twoBlockSweep_chain`,
  `twoBlockSweep_gap`, `twoBlockSweep_relative`, `twoBlockSweep_of_card_image_eq_two`.
* Cheeger contrast: `cheegerConductance`, `cheegerOpt`, `twoBlockObj_eq_one_sub_flow_div`,
  `cheegerConductance_eq_max_mul_one_sub_twoBlockObj`.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace
open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2608_21466

section Helpers

private lemma sum_pos_of_nonempty {X : Type*} {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {A : Finset X} (hA : A.Nonempty) : 0 < ∑ x ∈ A, π x :=
  let ⟨x₀, hx₀⟩ := hA; lt_of_lt_of_le (hπ_pos x₀) (single_le_sum (fun x _ ↦ (hπ_pos x).le) hx₀)

variable {X : Type*} [Fintype X]

private lemma l2Inner_sub_smul_self (π f g : X → ℝ) (c : ℝ) :
    l2Inner π (f - c • g) (f - c • g) =
      l2Inner π f f - 2 * c * l2Inner π f g + c ^ 2 * l2Inner π g g := by
  simp only [l2Inner_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_congr rfl fun x _ ↦ show π x * ((f x - c * g x) * (f x - c * g x)) =
      π x * (f x * f x) - 2 * c * (π x * (f x * g x)) + c ^ 2 * (π x * (g x * g x)) by ring]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]

private lemma l2Inner_self_eq_zero_iff {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x) (f : X → ℝ) :
    l2Inner π f f = 0 ↔ f = 0 := by
  rw [l2Inner_def, sum_eq_zero_iff_of_nonneg fun x _ ↦
    mul_nonneg (hπ_pos x).le (mul_self_nonneg _)]
  exact ⟨fun h ↦ funext fun x ↦ mul_self_eq_zero.mp
    ((mul_eq_zero.mp (h x (mem_univ x))).resolve_left (hπ_pos x).ne'), fun h x _ ↦ by simp [h]⟩

private lemma sum_compl_eq_one_sub {π : X → ℝ} (hπ : IsProbDist π) [DecidableEq X]
    (S : Finset X) : ∑ x ∈ Sᶜ, π x = 1 - ∑ x ∈ S, π x := by
  linarith [sum_add_sum_compl S π, hπ.sum_eq_one]

private lemma exists_nonempty_compl_nonempty [Nontrivial X] [DecidableEq X] :
    ∃ S : Finset X, S.Nonempty ∧ Sᶜ.Nonempty :=
  let ⟨x, y, hxy⟩ := exists_pair_ne X; ⟨{x}, singleton_nonempty x, ⟨y, by simp [hxy.symm]⟩⟩

private lemma csInf_le_nonempty_proper [DecidableEq X]
    (f : ∀ S : Finset X, S.Nonempty → Sᶜ.Nonempty → ℝ) {S : Finset X}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    sInf {r : ℝ | ∃ (T : Finset X) (hT : T.Nonempty) (hTc : Tᶜ.Nonempty), r = f T hT hTc} ≤
      f S hS hSc := by
  classical
  have hsub : {r : ℝ | ∃ (T : Finset X) (hT : T.Nonempty) (hTc : Tᶜ.Nonempty), r = f T hT hTc} ⊆
      Set.range fun T : {T : Finset X // T.Nonempty ∧ Tᶜ.Nonempty} ↦ f T.1 T.2.1 T.2.2 :=
    fun _ ⟨T, hT, hTc, hr⟩ ↦ ⟨⟨T, hT, hTc⟩, hr.symm⟩
  exact csInf_le ((Set.finite_range _).subset hsub).bddBelow ⟨S, hS, hSc, rfl⟩

end Helpers

/-! ### 1. Two-Block Partition, Rank-One Representation, and Frobenius Objective -/

section TwoBlockRankOne

variable {X : Type*} [DecidableEq X]

/-- Centered unit vector $z_S = \sqrt{(1 - \pi(S)) / \pi(S)}\,\mathbf{1}_S -
\sqrt{\pi(S) / (1 - \pi(S))}\,\mathbf{1}_{S^c}$ associated with a subset `S`. -/
noncomputable def twoBlockVec (π : X → ℝ) (S : Finset X) (x : X) : ℝ :=
  if x ∈ S then √((1 - ∑ z ∈ S, π z) / ∑ z ∈ S, π z)
  else -√((∑ z ∈ S, π z) / (1 - ∑ z ∈ S, π z))

lemma twoBlockVec_def (π : X → ℝ) (S : Finset X) : twoBlockVec π S = fun x ↦
    if x ∈ S then √((1 - ∑ z ∈ S, π z) / ∑ z ∈ S, π z)
    else -√((∑ z ∈ S, π z) / (1 - ∑ z ∈ S, π z)) := by rfl

@[simp, grind =]
lemma twoBlockVec_apply (π : X → ℝ) (S : Finset X) (x : X) : twoBlockVec π S x =
    if x ∈ S then √((1 - ∑ z ∈ S, π z) / ∑ z ∈ S, π z)
    else -√((∑ z ∈ S, π z) / (1 - ∑ z ∈ S, π z)) := by rfl

variable [Fintype X]

/-- Two-block partition $\{S, S^c\}$ of `Finset.univ` for a nonempty proper subset `S`. -/
def twoBlockPart {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    Finpartition (Finset.univ : Finset X) where
  parts := {S, Sᶜ}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun a ha b hb hab ↦ by
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [absurd rfl hab, disjoint_compl_right, disjoint_compl_left, absurd rfl hab]
  sup_parts := by simp [Finset.sup_insert, Finset.sup_singleton]
  bot_notMem := by simp only [bot_eq_empty, mem_insert, mem_singleton]; rintro (h | h) <;>
    [exact hS.ne_empty h.symm; exact hSc.ne_empty h.symm]

lemma parts_twoBlockPart {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    (twoBlockPart hS hSc).parts = {S, Sᶜ} := by rfl

lemma ne_compl_of_nonempty {S : Finset X} (hS : S.Nonempty) : S ≠ Sᶜ :=
  let ⟨_, hx⟩ := hS; fun h ↦ (mem_compl.mp (h ▸ hx)) hx

@[simp] lemma card_parts_twoBlockPart {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    (twoBlockPart hS hSc).parts.card = 2 := by
  rw [parts_twoBlockPart, Finset.card_pair (ne_compl_of_nonempty hS)]

lemma twoBlockPart_part_of_mem {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {x : X}
    (hx : x ∈ S) : (twoBlockPart hS hSc).part x = S :=
  (twoBlockPart hS hSc).part_eq_of_mem (by simp [parts_twoBlockPart]) hx

lemma twoBlockPart_part_of_notMem {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {x : X}
    (hx : x ∉ S) : (twoBlockPart hS hSc).part x = Sᶜ :=
  (twoBlockPart hS hSc).part_eq_of_mem (by simp [parts_twoBlockPart]) (mem_compl.mpr hx)

lemma twoBlockPart_compl {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    twoBlockPart hSc (by simpa using hS) = twoBlockPart hS hSc := by
  ext A; simp [parts_twoBlockPart, or_comm]

lemma twoBlockVec_compl {π : X → ℝ} (hπ : IsProbDist π) (S : Finset X) :
    twoBlockVec π Sᶜ = -twoBlockVec π S := by
  ext x; have h2 := sum_compl_eq_one_sub hπ S
  by_cases hx : x ∈ S <;> simp [twoBlockVec_apply, hx, h2, sub_sub_cancel]

lemma twoBlockVec_mem_centeredSubspace {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    twoBlockVec π S ∈ centeredSubspace π := by
  rw [mem_centeredSubspace_iff, l2Inner_def, ← sum_add_sum_compl S]
  simp only [twoBlockVec_apply, mul_one]
  set a := ∑ z ∈ S, π z; set b := ∑ z ∈ Sᶜ, π z
  have ha := sum_pos_of_nonempty hπ_pos hS; have hb := sum_pos_of_nonempty hπ_pos hSc
  have h1sub : 1 - a = b := (sum_compl_eq_one_sub hπ S).symm
  have hmul (u v : ℝ) (hu : 0 < u) (hv : 0 ≤ v) : u * √(v / u) = √u * √v := by
    rw [Real.sqrt_div hv, mul_div_assoc', div_eq_iff (Real.sqrt_pos.mpr hu).ne',
      mul_right_comm, Real.mul_self_sqrt hu.le]
  rw [h1sub, sum_congr rfl fun x hx ↦ show π x * (if x ∈ S then √(b / a) else -√(a / b)) =
        π x * √(b / a) by simp [hx], sum_congr rfl fun x hx ↦ show π x *
        (if x ∈ S then √(b / a) else -√(a / b)) = -(π x * √(a / b)) by simp [mem_compl.mp hx],
      sum_neg_distrib, ← sum_mul, ← sum_mul, hmul a b ha hb.le, hmul b a hb ha.le,
      mul_comm (√b), add_neg_cancel]

lemma l2Inner_twoBlockVec_self {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    l2Inner π (twoBlockVec π S) (twoBlockVec π S) = 1 := by
  rw [l2Inner_def, ← sum_add_sum_compl S]; simp only [twoBlockVec_apply]
  set a := ∑ z ∈ S, π z; set b := ∑ z ∈ Sᶜ, π z
  have ha := sum_pos_of_nonempty hπ_pos hS; have hb := sum_pos_of_nonempty hπ_pos hSc
  have h1sub : 1 - a = b := (sum_compl_eq_one_sub hπ S).symm
  have hS_sq : √(b / a) * √(b / a) = b / a := Real.mul_self_sqrt (div_nonneg hb.le ha.le)
  have hSc_sq : √(a / b) * √(a / b) = a / b := Real.mul_self_sqrt (div_nonneg ha.le hb.le)
  rw [h1sub, sum_congr rfl fun x hx ↦ show π x * ((if x ∈ S then √(b / a) else -√(a / b)) *
        (if x ∈ S then √(b / a) else -√(a / b))) = π x * (b / a) by
        simp only [hx, ↓reduceIte, hS_sq],
      sum_congr rfl fun x hx ↦ show π x * ((if x ∈ S then √(b / a) else -√(a / b)) *
        (if x ∈ S then √(b / a) else -√(a / b))) = π x * (a / b) by
        simp only [mem_compl.mp hx, ↓reduceIte, neg_mul_neg, hSc_sq],
      ← sum_mul, ← sum_mul, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne', add_comm]
  exact (sum_add_sum_compl S π).trans hπ.sum_eq_one

/-- Rank-one decomposition (`\label{eq:GS-rank-one}`):
$G_{\{S, S^c\}} = \Pi + z_S \otimes_\pi z_S$. -/
theorem gibbsKernelOfPart_twoBlockPart {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    gibbsKernelOfPart π (twoBlockPart hS hSc) =
      stationaryProj π + rankOneOp π (twoBlockVec π S) (twoBlockVec π S) := by
  ext x y
  simp only [gibbsKernelOfPart_apply, Matrix.add_apply, stationaryProj_apply, rankOneOp_apply,
    twoBlockVec_apply]
  set a := ∑ z ∈ S, π z; set b := ∑ z ∈ Sᶜ, π z
  have ha := sum_pos_of_nonempty hπ_pos hS; have hb := sum_pos_of_nonempty hπ_pos hSc
  have h1sub : 1 - a = b := (sum_compl_eq_one_sub hπ S).symm
  have htot : a + b = 1 := (sum_add_sum_compl S π).trans hπ.sum_eq_one
  have hprod : √(b / a) * √(a / b) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hb.le ha.le), div_mul_div_comm, mul_comm b a,
      div_self (mul_ne_zero ha.ne' hb.ne'), Real.sqrt_one]
  rw [h1sub]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp only [twoBlockPart_part_of_mem hS hSc hx, twoBlockPart_part_of_mem hS hSc hy,
      ↓reduceIte, hx, hy, mul_left_comm _ (π y)]
    rw [Real.mul_self_sqrt (div_nonneg hb.le ha.le)]
    field_simp [ha.ne']; linear_combination -π y * htot
  · simp only [twoBlockPart_part_of_mem hS hSc hx, twoBlockPart_part_of_notMem hS hSc hy,
      (ne_compl_of_nonempty hS).symm, ↓reduceIte, hx, hy]; linear_combination π y * hprod
  · simp only [twoBlockPart_part_of_notMem hS hSc hx, twoBlockPart_part_of_mem hS hSc hy,
      ne_compl_of_nonempty hS, ↓reduceIte, hx, hy]; linear_combination π y * hprod
  · simp only [twoBlockPart_part_of_notMem hS hSc hx, twoBlockPart_part_of_notMem hS hSc hy,
      ↓reduceIte, hx, hy, mul_neg, neg_mul, neg_neg, mul_left_comm _ (π y)]
    rw [Real.mul_self_sqrt (div_nonneg ha.le hb.le)]
    field_simp [hb.ne']; linear_combination -π y * htot

/-- Rank-one centered Gibbs projection: $Q_{\{S, S^c\}} = z_S \otimes_\pi z_S$. -/
theorem centeredGibbs_twoBlockPart {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    centeredGibbs π (twoBlockPart hS hSc) = rankOneOp π (twoBlockVec π S) (twoBlockVec π S) := by
  rw [centeredGibbs_def, gibbsKernelOfPart_twoBlockPart hπ hπ_pos hS hSc, add_sub_cancel_left]

/-- Two-block Frobenius objective $F(S) := F(\{S, S^c\})$. -/
noncomputable def twoBlockObj (P : Matrix X X ℝ) (π : X → ℝ) {S : Finset X}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) : ℝ := frobeniusObj P π (twoBlockPart hS hSc)

lemma twoBlockObj_def (P : Matrix X X ℝ) (π : X → ℝ) {S : Finset X} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) :
    twoBlockObj P π hS hSc = frobeniusObj P π (twoBlockPart hS hSc) := by rfl

lemma twoBlockObj_congr (P : Matrix X X ℝ) (π : X → ℝ) {S T : Finset X} (hST : S = T)
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (hT : T.Nonempty) (hTc : Tᶜ.Nonempty) :
    twoBlockObj P π hS hSc = twoBlockObj P π hT hTc := by subst hST; rfl

lemma twoBlockObj_nonneg (P : Matrix X X ℝ) {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x) {S : Finset X}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) : 0 ≤ twoBlockObj P π hS hSc :=
  frobeniusObj_nonneg P hπ_pos (twoBlockPart hS hSc)

lemma twoBlockObj_compl (P : Matrix X X ℝ) (π : X → ℝ) {S : Finset X} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) : twoBlockObj P π hSc (by simpa using hS) = twoBlockObj P π hS hSc := by
  rw [twoBlockObj_def, twoBlockObj_def, twoBlockPart_compl hS hSc]

/-- Quadratic-form identity: $F(S) = \langle z_S, P^2 z_S \rangle_\pi$. -/
theorem twoBlockObj_eq_l2Inner {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    twoBlockObj P π hS hSc = l2Inner π (twoBlockVec π S) ((P ^ 2) *ᵥ twoBlockVec π S) := by
  rw [twoBlockObj_def, frobeniusObj_eq_trace hP hrev hπ hπ_pos,
    centeredGibbs_twoBlockPart hπ hπ_pos hS hSc, trace_rankOneOp_mul]

/-- Norm-squared identity: $F(S) = \|P z_S\|_\pi^2$. -/
theorem twoBlockObj_eq_norm_sq {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    twoBlockObj P π hS hSc = l2Inner π (P *ᵥ twoBlockVec π S) (P *ᵥ twoBlockVec π S) := by
  rw [twoBlockObj_eq_l2Inner hP hrev hπ hπ_pos hS hSc, sq, ← Matrix.mulVec_mulVec,
    ← l2Inner_mulVec_eq hrev]

/-- Optimal two-block Frobenius value $F_2^* = \inf_{\varnothing \ne S \subsetneq X} F(S)$. -/
noncomputable def twoBlockOpt (P : Matrix X X ℝ) (π : X → ℝ) : ℝ := sInf
  {r : ℝ | ∃ (S : Finset X) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty), r = twoBlockObj P π hS hSc}

lemma twoBlockOpt_def (P : Matrix X X ℝ) (π : X → ℝ) : twoBlockOpt P π = sInf
    {r : ℝ | ∃ (S : Finset X) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty),
      r = twoBlockObj P π hS hSc} := by rfl

lemma twoBlockOpt_le (P : Matrix X X ℝ) (π : X → ℝ) {S : Finset X} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) : twoBlockOpt P π ≤ twoBlockObj P π hS hSc :=
  csInf_le_nonempty_proper (fun _ hT hTc ↦ twoBlockObj P π hT hTc) hS hSc

/-- Single-cut spectral relaxation lower bound $\eta_1 \le F(S)$. -/
theorem sqEigVal_zero_le_twoBlockObj [Nontrivial X] {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    sqEigVal hP hrev hπ hπ_pos ⟨0, by have := Fintype.one_lt_card (α := X); omega⟩ ≤
      twoBlockObj P π hS hSc := by
  have hlb := relaxedLowerBound_le_frobeniusObj hP hrev hπ hπ_pos (twoBlockPart hS hSc)
  rw [card_parts_twoBlockPart hS hSc, relaxedLowerBound_eq_sum_fin hP hrev hπ hπ_pos
    Fintype.one_lt_card, ← twoBlockObj_def] at hlb; simpa using hlb

/-- Spectral relaxation lower bound $\eta_1 \le F_2^*$. -/
theorem sqEigVal_zero_le_twoBlockOpt [Nontrivial X] {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) :
    sqEigVal hP hrev hπ hπ_pos ⟨0, by have := Fintype.one_lt_card (α := X); omega⟩ ≤
      twoBlockOpt P π := by
  obtain ⟨S₀, hS₀, hS₀c⟩ := exists_nonempty_compl_nonempty (X := X)
  exact le_csInf ⟨twoBlockObj P π hS₀ hS₀c, S₀, hS₀, hS₀c, rfl⟩
    fun _ ⟨_, hS, hSc, hr⟩ ↦ hr ▸ sqEigVal_zero_le_twoBlockObj hP hrev hπ hπ_pos hS hSc

end TwoBlockRankOne

/-! ### 2. Weighted Two-Means Rounding and Threshold Property -/

section WeightedTwoMeans

variable {X : Type*}

/-- Weighted block mean $\overline{\phi}_A = \frac{1}{\pi(A)} \sum_{x \in A} \pi(x) \phi(x)$. -/
noncomputable def blockMean (π φ : X → ℝ) (A : Finset X) : ℝ :=
  (∑ x ∈ A, π x * φ x) / ∑ x ∈ A, π x

lemma blockMean_def (π φ : X → ℝ) (A : Finset X) :
    blockMean π φ A = (∑ x ∈ A, π x * φ x) / ∑ x ∈ A, π x := by rfl

private lemma sum_mul_sub_blockMean_sq_le {π : X → ℝ} (φ : X → ℝ) {A : Finset X}
    (hA_pos : 0 < ∑ x ∈ A, π x) (c : ℝ) :
    ∑ x ∈ A, π x * (φ x - blockMean π φ A) ^ 2 ≤ ∑ x ∈ A, π x * (φ x - c) ^ 2 := by
  set m := blockMean π φ A
  have hm : ∑ x ∈ A, π x * (φ x - m) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, m, blockMean_def,
      mul_div_cancel₀ _ hA_pos.ne', sub_self]
  have hdiff : ∑ x ∈ A, π x * (φ x - c) ^ 2 - ∑ x ∈ A, π x * (φ x - m) ^ 2 =
      (∑ x ∈ A, π x) * (m - c) ^ 2 := by
    rw [← sum_sub_distrib, sum_congr rfl fun x _ ↦ show π x * (φ x - c) ^ 2 -
        π x * (φ x - m) ^ 2 = 2 * (m - c) * (π x * (φ x - m)) + π x * (m - c) ^ 2 by ring,
      sum_add_distrib, ← mul_sum, hm, mul_zero, zero_add, ← sum_mul]
  linarith [mul_nonneg hA_pos.le (sq_nonneg (m - c))]

private lemma exists_le_blockMean {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x) (φ : X → ℝ)
    {A : Finset X} (hA : A.Nonempty) : ∃ x ∈ A, φ x ≤ blockMean π φ A := by
  by_contra h; push Not at h
  have hlt := Finset.sum_lt_sum_of_nonempty hA fun x hx ↦ mul_lt_mul_of_pos_left (h x hx)
    (hπ_pos x)
  rw [← sum_mul, blockMean_def, mul_div_cancel₀ _ (sum_pos_of_nonempty hπ_pos hA).ne'] at hlt
  exact lt_irrefl _ hlt

private lemma exists_blockMean_le {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x) (φ : X → ℝ)
    {A : Finset X} (hA : A.Nonempty) : ∃ x ∈ A, blockMean π φ A ≤ φ x := by
  obtain ⟨x, hx, h⟩ := exists_le_blockMean hπ_pos (-φ) hA
  exact ⟨x, hx, by simpa [blockMean_def, sum_neg_distrib, neg_div] using h⟩

variable [Fintype X] [DecidableEq X]

/-- Two-block rounding error $\delta(S) = \|(I - G_S)\phi\|_\pi^2$ (`\label{eq:delta-two}`). -/
noncomputable def twoBlockRoundingErr (π φ : X → ℝ) {S : Finset X}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) : ℝ :=
  l2Inner π (φ - gibbsKernelOfPart π (twoBlockPart hS hSc) *ᵥ φ)
    (φ - gibbsKernelOfPart π (twoBlockPart hS hSc) *ᵥ φ)

lemma twoBlockRoundingErr_def (π φ : X → ℝ) {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    twoBlockRoundingErr π φ hS hSc =
      l2Inner π (φ - gibbsKernelOfPart π (twoBlockPart hS hSc) *ᵥ φ)
        (φ - gibbsKernelOfPart π (twoBlockPart hS hSc) *ᵥ φ) := by rfl

lemma twoBlockRoundingErr_congr (π φ : X → ℝ) {S T : Finset X} (hST : S = T) (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) (hT : T.Nonempty) (hTc : Tᶜ.Nonempty) :
    twoBlockRoundingErr π φ hS hSc = twoBlockRoundingErr π φ hT hTc := by subst hST; rfl

lemma twoBlockRoundingErr_nonneg {π : X → ℝ} (hπ_nn : ∀ x, 0 ≤ π x) (φ : X → ℝ) {S : Finset X}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) : 0 ≤ twoBlockRoundingErr π φ hS hSc :=
  l2Inner_self_nonneg hπ_nn _

lemma twoBlockRoundingErr_compl (π φ : X → ℝ) {S : Finset X} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) :
    twoBlockRoundingErr π φ hSc (by simpa using hS) = twoBlockRoundingErr π φ hS hSc := by
  rw [twoBlockRoundingErr_def, twoBlockRoundingErr_def, twoBlockPart_compl hS hSc]

/-- Minimum two-block rounding error $\delta_2(\phi) = \inf_{\varnothing \ne S \subsetneq X}
\delta(S)$ (`\label{eq:delta-two}`). -/
noncomputable def twoBlockMinRoundingErr (π φ : X → ℝ) : ℝ := sInf
  {r : ℝ | ∃ (S : Finset X) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty),
    r = twoBlockRoundingErr π φ hS hSc}

lemma twoBlockMinRoundingErr_def (π φ : X → ℝ) : twoBlockMinRoundingErr π φ = sInf
    {r : ℝ | ∃ (S : Finset X) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty),
      r = twoBlockRoundingErr π φ hS hSc} := by rfl

lemma twoBlockMinRoundingErr_le (π φ : X → ℝ) {S : Finset X} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) : twoBlockMinRoundingErr π φ ≤ twoBlockRoundingErr π φ hS hSc :=
  csInf_le_nonempty_proper (fun _ hT hTc ↦ twoBlockRoundingErr π φ hT hTc) hS hSc

lemma twoBlockMinRoundingErr_nonneg [Nontrivial X] {π : X → ℝ} (hπ_nn : ∀ x, 0 ≤ π x)
    (φ : X → ℝ) : 0 ≤ twoBlockMinRoundingErr π φ :=
  let ⟨S₀, hS₀, hS₀c⟩ := exists_nonempty_compl_nonempty (X := X)
  le_csInf ⟨twoBlockRoundingErr π φ hS₀ hS₀c, S₀, hS₀, hS₀c, rfl⟩
    fun _ ⟨_, hS, hSc, hr⟩ ↦ hr ▸ twoBlockRoundingErr_nonneg hπ_nn φ hS hSc

/-- Correlation identity: $\delta(S) = 1 - \langle \phi, z_S \rangle_\pi^2$ when
$\phi \in \ell^2_0(\pi)$ and $\|\phi\|_\pi = 1$. -/
theorem twoBlockRoundingErr_eq_one_sub_sq {π φ : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (hφ_cent : φ ∈ centeredSubspace π) (hφ_norm : l2Inner π φ φ = 1)
    {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    twoBlockRoundingErr π φ hS hSc = 1 - (l2Inner π φ (twoBlockVec π S)) ^ 2 := by
  let _ : Nonempty X := ⟨hS.choose⟩
  have hG : gibbsKernelOfPart π (twoBlockPart hS hSc) *ᵥ φ =
      l2Inner π φ (twoBlockVec π S) • twoBlockVec π S := by
    rw [gibbsKernelOfPart_twoBlockPart hπ hπ_pos hS hSc, Matrix.add_mulVec,
      (stationaryProj_mulVec_eq_zero_iff φ).mpr hφ_cent, zero_add, rankOneOp_mulVec, l2Inner_comm]
  rw [twoBlockRoundingErr_def, hG, l2Inner_sub_smul_self, hφ_norm,
    l2Inner_twoBlockVec_self hπ hπ_pos hS hSc]; ring

private lemma gibbsKernelOfPart_twoBlockPart_mulVec_of_eq (π φ : X → ℝ) {S : Finset X}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {A : Finset X}
    (hAmem : A ∈ (twoBlockPart hS hSc).parts) {x : X} (hx : (twoBlockPart hS hSc).part x = A) :
    (gibbsKernelOfPart π (twoBlockPart hS hSc) *ᵥ φ) x = blockMean π φ A := by
  simp only [Matrix.mulVec, dotProduct, gibbsKernelOfPart_apply, hx, blockMean_def]
  have hfilt : (Finset.univ.filter fun y : X ↦ (twoBlockPart hS hSc).part y = A) = A := by
    ext y; simp [(twoBlockPart hS hSc).part_eq_iff_mem hAmem]
  simp only [ite_mul, zero_mul, ← Finset.sum_filter, hfilt, div_mul_eq_mul_div, ← Finset.sum_div]

lemma gibbsKernelOfPart_twoBlockPart_mulVec_of_mem (π φ : X → ℝ) {S : Finset X}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {x : X} (hx : x ∈ S) :
    (gibbsKernelOfPart π (twoBlockPart hS hSc) *ᵥ φ) x = blockMean π φ S :=
  gibbsKernelOfPart_twoBlockPart_mulVec_of_eq π φ hS hSc (by simp [parts_twoBlockPart])
    (twoBlockPart_part_of_mem hS hSc hx)

lemma gibbsKernelOfPart_twoBlockPart_mulVec_of_notMem (π φ : X → ℝ) {S : Finset X}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {x : X} (hx : x ∉ S) :
    (gibbsKernelOfPart π (twoBlockPart hS hSc) *ᵥ φ) x = blockMean π φ Sᶜ :=
  gibbsKernelOfPart_twoBlockPart_mulVec_of_eq π φ hS hSc (by simp [parts_twoBlockPart])
    (twoBlockPart_part_of_notMem hS hSc hx)

/-- Weighted two-means representation (`\label{eq:weighted-two-means}`):
$\delta(S) = \sum_{x \in S} \pi(x) (\phi(x) - \overline{\phi}_S)^2 +
\sum_{x \in S^c} \pi(x) (\phi(x) - \overline{\phi}_{S^c})^2$. -/
theorem twoBlockRoundingErr_eq_weighted_two_means (π φ : X → ℝ) {S : Finset X}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) : twoBlockRoundingErr π φ hS hSc =
    ∑ x ∈ S, π x * (φ x - blockMean π φ S) ^ 2 +
      ∑ x ∈ Sᶜ, π x * (φ x - blockMean π φ Sᶜ) ^ 2 := by
  rw [twoBlockRoundingErr_def, l2Inner_def, ← sum_add_sum_compl S]
  refine congrArg₂ (· + ·) (sum_congr rfl fun x hx ↦ ?_) (sum_congr rfl fun x hx ↦ ?_)
  · simp [gibbsKernelOfPart_twoBlockPart_mulVec_of_mem π φ hS hSc hx, sq]
  · simp [gibbsKernelOfPart_twoBlockPart_mulVec_of_notMem π φ hS hSc (mem_compl.mp hx), sq]

/-- A nonempty proper subset `S` is a threshold set of `φ` if there exists `τ : ℝ` with
`{x | φ x < τ} ⊆ S ⊆ {x | φ x ≤ τ}`. -/
def IsThresholdSet (φ : X → ℝ) (S : Finset X) : Prop :=
  S.Nonempty ∧ Sᶜ.Nonempty ∧ ∃ τ : ℝ, (∀ x, φ x < τ → x ∈ S) ∧ (∀ x ∈ S, φ x ≤ τ)

lemma isThresholdSet_def (φ : X → ℝ) (S : Finset X) : IsThresholdSet φ S =
    (S.Nonempty ∧ Sᶜ.Nonempty ∧ ∃ τ : ℝ, (∀ x, φ x < τ → x ∈ S) ∧ (∀ x ∈ S, φ x ≤ τ)) := by rfl

@[simp, grind =]
lemma isThresholdSet_iff (φ : X → ℝ) (S : Finset X) : IsThresholdSet φ S ↔
    S.Nonempty ∧ Sᶜ.Nonempty ∧ ∃ τ : ℝ, (∀ x, φ x < τ → x ∈ S) ∧ (∀ x ∈ S, φ x ≤ τ) := by
  rw [isThresholdSet_def]

private lemma exists_filter_le_minimizer_twoBlockRoundingErr [Nontrivial X]
    {π φ : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hφ_cent : φ ∈ centeredSubspace π) (hφ_norm : l2Inner π φ φ = 1) :
    ∃ (τ : ℝ) (hT : (Finset.univ.filter (fun x ↦ φ x ≤ τ)).Nonempty)
      (hTc : (Finset.univ.filter (fun x ↦ φ x ≤ τ))ᶜ.Nonempty),
      twoBlockRoundingErr π φ hT hTc = twoBlockMinRoundingErr π φ := by
  let R : Set ℝ := {r : ℝ | ∃ (S : Finset X) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty),
    r = twoBlockRoundingErr π φ hS hSc}
  obtain ⟨S₀, hS₀, hS₀c⟩ := exists_nonempty_compl_nonempty (X := X)
  have hR_ne : R.Nonempty := ⟨twoBlockRoundingErr π φ hS₀ hS₀c, S₀, hS₀, hS₀c, rfl⟩
  obtain ⟨S₁, hS₁, hS₁c, hmin₁⟩ := hR_ne.csInf_mem ((Set.finite_range fun S :
      {S : Finset X // S.Nonempty ∧ Sᶜ.Nonempty} ↦ twoBlockRoundingErr π φ S.2.1 S.2.2).subset
    fun _ ⟨S, hS, hSc, hr⟩ ↦ ⟨⟨S, hS, hSc⟩, hr.symm⟩)
  obtain ⟨S, hS, hSc, hS_min, hm_le⟩ : ∃ (S : Finset X) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty),
      twoBlockRoundingErr π φ hS hSc = twoBlockMinRoundingErr π φ ∧
        blockMean π φ S ≤ blockMean π φ Sᶜ :=
    if hm : blockMean π φ S₁ ≤ blockMean π φ S₁ᶜ then ⟨S₁, hS₁, hS₁c, hmin₁.symm, hm⟩
    else ⟨S₁ᶜ, hS₁c, by simpa using hS₁, (twoBlockRoundingErr_compl π φ hS₁ hS₁c).trans
      hmin₁.symm, by simp only [compl_compl]; exact (not_le.mp hm).le⟩
  set m₁ := blockMean π φ S; set m₂ := blockMean π φ Sᶜ
  have hpS := sum_pos_of_nonempty hπ_pos hS; have hpSc := sum_pos_of_nonempty hπ_pos hSc
  have hm_ne : m₁ ≠ m₂ := by
    intro hm_eq
    have hm_zero : m₁ = 0 := by
      have hsp : (∑ x ∈ S, π x) * m₁ + (∑ x ∈ Sᶜ, π x) * m₂ = 0 := by
        simp only [m₁, m₂, blockMean_def, mul_div_cancel₀ _ hpS.ne', mul_div_cancel₀ _ hpSc.ne',
          sum_add_sum_compl]; simpa [mem_centeredSubspace_iff, l2Inner_def] using hφ_cent
      rwa [← hm_eq, ← add_mul, (sum_add_sum_compl S π).trans hπ.sum_eq_one, one_mul] at hsp
    have hδ_one : twoBlockRoundingErr π φ hS hSc = 1 := by
      rw [twoBlockRoundingErr_eq_weighted_two_means, show blockMean π φ S = 0 from hm_zero,
        show blockMean π φ Sᶜ = 0 from hm_eq.symm.trans hm_zero]
      simp only [sub_zero, sum_add_sum_compl S (fun x ↦ π x * φ x ^ 2)]
      simpa [l2Inner_def, sq] using hφ_norm
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, φ x₀ ≠ 0 := by
      by_contra h; push Not at h; simp [l2Inner_def, h] at hφ_norm
    obtain ⟨y₀, hy₀⟩ := exists_ne x₀
    have hA : ({x₀} : Finset X).Nonempty := singleton_nonempty x₀
    have hAc : ({x₀} : Finset X)ᶜ.Nonempty := ⟨y₀, by simp [hy₀]⟩
    have hδ_lt : twoBlockRoundingErr π φ hA hAc < 1 := by
      rw [twoBlockRoundingErr_eq_weighted_two_means]
      have hA0 : ∑ x ∈ ({x₀} : Finset X), π x * (φ x - blockMean π φ {x₀}) ^ 2 = 0 := by
        simp [blockMean_def, mul_div_cancel_left₀ _ (hπ_pos x₀).ne']
      have hAc_le := sum_mul_sub_blockMean_sq_le φ (sum_pos_of_nonempty hπ_pos hAc) 0
      have htot : π x₀ * φ x₀ ^ 2 + ∑ x ∈ ({x₀} : Finset X)ᶜ, π x * φ x ^ 2 = 1 := by
        rw [← sum_singleton (fun x ↦ π x * φ x ^ 2) x₀,
          sum_add_sum_compl {x₀} (fun x ↦ π x * φ x ^ 2)]; simpa [l2Inner_def, sq] using hφ_norm
      simp only [sub_zero] at hAc_le; linarith [mul_pos (hπ_pos x₀) (sq_pos_of_ne_zero hx₀)]
    linarith [twoBlockMinRoundingErr_le π φ hA hAc]
  have hm_lt : m₁ < m₂ := lt_of_le_of_ne hm_le hm_ne
  set τ : ℝ := (m₁ + m₂) / 2; let T : Finset X := Finset.univ.filter (fun x ↦ φ x ≤ τ)
  have hT : T.Nonempty := let ⟨x₁, _, hx₁⟩ := exists_le_blockMean hπ_pos φ hS
    ⟨x₁, mem_filter.mpr ⟨mem_univ x₁, hx₁.trans (by dsimp only [τ]; linarith)⟩⟩
  have hTc : Tᶜ.Nonempty := let ⟨x₂, _, hx₂⟩ := exists_blockMean_le hπ_pos φ hSc
    ⟨x₂, mem_compl.mpr fun h ↦ by have := (mem_filter.mp h).2; dsimp only [τ] at *; linarith⟩
  have hT_le_S : twoBlockRoundingErr π φ hT hTc ≤ twoBlockRoundingErr π φ hS hSc := by
    rw [twoBlockRoundingErr_eq_weighted_two_means, twoBlockRoundingErr_eq_weighted_two_means]
    have h1 := sum_mul_sub_blockMean_sq_le φ (sum_pos_of_nonempty hπ_pos hT) m₁
    have h2 := sum_mul_sub_blockMean_sq_le φ (sum_pos_of_nonempty hπ_pos hTc) m₂
    have hs (A : Finset X) : ∑ x ∈ A, π x * (φ x - m₁) ^ 2 + ∑ x ∈ Aᶜ, π x * (φ x - m₂) ^ 2 =
        ∑ x : X, π x * (if x ∈ A then (φ x - m₁) ^ 2 else (φ x - m₂) ^ 2) := by
      rw [← sum_add_sum_compl A]; refine congrArg₂ (· + ·)
        (sum_congr rfl fun _ h ↦ by simp [h]) (sum_congr rfl fun _ h ↦ by simp [mem_compl.mp h])
    have hvor : ∑ x : X, π x * (if x ∈ T then (φ x - m₁) ^ 2 else (φ x - m₂) ^ 2) ≤
        ∑ x : X, π x * (if x ∈ S then (φ x - m₁) ^ 2 else (φ x - m₂) ^ 2) :=
      sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (by
        have hdiff : (φ x - m₁) ^ 2 - (φ x - m₂) ^ 2 = 2 * (m₂ - m₁) * (φ x - τ) := by
          dsimp only [τ]; ring
        by_cases hxT : x ∈ T <;> simp only [hxT, ↓reduceIte]
        · have := (mem_filter.mp hxT).2; split_ifs <;> nlinarith
        · have : τ < φ x := not_le.mp fun h ↦ hxT (mem_filter.mpr ⟨mem_univ x, h⟩)
          split_ifs <;> nlinarith) (hπ_pos x).le
    linarith [h1, h2, hs T, hs S, hvor]
  exact ⟨τ, hT, hTc, le_antisymm (hT_le_S.trans hS_min.le) (twoBlockMinRoundingErr_le π φ hT hTc)⟩

/-- Threshold property (`\label{lem:threshold-property}`): for a normalized centered function
$\phi$, some threshold set of $\phi$ attains the minimum rounding error $\delta_2(\phi)$. -/
theorem exists_threshold_minimizer_twoBlockRoundingErr [Nontrivial X]
    {π φ : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hφ_cent : φ ∈ centeredSubspace π) (hφ_norm : l2Inner π φ φ = 1) :
    ∃ (S : Finset X) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty),
      IsThresholdSet φ S ∧ twoBlockRoundingErr π φ hS hSc = twoBlockMinRoundingErr π φ :=
  let ⟨τ, hT, hTc, hmin⟩ :=
    exists_filter_le_minimizer_twoBlockRoundingErr hπ hπ_pos hφ_cent hφ_norm
  ⟨Finset.univ.filter (fun x ↦ φ x ≤ τ), hT, hTc,
    ⟨hT, hTc, τ, fun x hx ↦ mem_filter.mpr ⟨mem_univ x, hx.le⟩,
      fun _ hx ↦ (mem_filter.mp hx).2⟩, hmin⟩

end WeightedTwoMeans

/-! ### 3. Two-Block Spectral Sweep Algorithm, Guarantees, and Two-Valued Case -/

section SpectralSweep

variable {X : Type*} [Fintype X]

/-- Ordering $x_{(0)}, \ldots, x_{(n-1)}$ of the states so that $j \mapsto \phi(x_{(j)})$ is
nondecreasing. -/
noncomputable def twoBlockSweepOrder (φ : X → ℝ) : Fin (Fintype.card X) ≃ X :=
  (Tuple.sort (φ ∘ (Fintype.equivFin X).symm)).trans (Fintype.equivFin X).symm

lemma twoBlockSweepOrder_def (φ : X → ℝ) : twoBlockSweepOrder φ =
    (Tuple.sort (φ ∘ (Fintype.equivFin X).symm)).trans (Fintype.equivFin X).symm := by rfl

lemma monotone_twoBlockSweepOrder (φ : X → ℝ) : Monotone (φ ∘ twoBlockSweepOrder φ) := by
  rw [twoBlockSweepOrder_def]; exact Tuple.monotone_sort (φ ∘ (Fintype.equivFin X).symm)

private lemma sweepIndex_nonempty [Nontrivial X] :
    (Finset.univ : Finset (Fin (Fintype.card X - 1))).Nonempty :=
  Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.sub_pos_of_lt Fintype.one_lt_card))

variable [DecidableEq X]

/-- Prefix sweep cut $S_j = \{x_{(0)}, \ldots, x_{(j)}\}$ for $j \in \llbracket n - 1 \rrbracket$.
-/
noncomputable def twoBlockSweepCut (φ : X → ℝ) (j : Fin (Fintype.card X - 1)) : Finset X :=
  (Finset.univ.filter (fun r : Fin (Fintype.card X) ↦ r.1 ≤ j.1)).image (twoBlockSweepOrder φ)

lemma twoBlockSweepCut_def (φ : X → ℝ) (j : Fin (Fintype.card X - 1)) :
    twoBlockSweepCut φ j = (Finset.univ.filter (fun r : Fin (Fintype.card X) ↦ r.1 ≤ j.1)).image
      (twoBlockSweepOrder φ) := by rfl

lemma mem_twoBlockSweepCut_iff (φ : X → ℝ) (j : Fin (Fintype.card X - 1)) (x : X) :
    x ∈ twoBlockSweepCut φ j ↔ ((twoBlockSweepOrder φ).symm x).1 ≤ j.1 := by
  rw [twoBlockSweepCut_def, mem_image]
  exact ⟨fun ⟨_, hr, hrx⟩ ↦ by subst hrx; simpa using hr,
    fun hx ↦ ⟨_, mem_filter.mpr ⟨mem_univ _, hx⟩, (twoBlockSweepOrder φ).apply_symm_apply x⟩⟩

lemma twoBlockSweepCut_nonempty (φ : X → ℝ) (j : Fin (Fintype.card X - 1)) :
    (twoBlockSweepCut φ j).Nonempty :=
  ⟨twoBlockSweepOrder φ ⟨0, by have := j.isLt; omega⟩,
    (mem_twoBlockSweepCut_iff φ j _).mpr (by rw [Equiv.symm_apply_apply]; exact Nat.zero_le _)⟩

lemma twoBlockSweepCut_compl_nonempty (φ : X → ℝ) (j : Fin (Fintype.card X - 1)) :
    (twoBlockSweepCut φ j)ᶜ.Nonempty := by
  refine ⟨twoBlockSweepOrder φ ⟨j.1 + 1, by have := j.isLt; omega⟩, mem_compl.mpr ?_⟩
  rw [mem_twoBlockSweepCut_iff, Equiv.symm_apply_apply]; dsimp only; omega

lemma card_twoBlockSweepCut (φ : X → ℝ) (j : Fin (Fintype.card X - 1)) :
    (twoBlockSweepCut φ j).card = j.1 + 1 := by
  rw [twoBlockSweepCut_def, Finset.card_image_of_injective _ (twoBlockSweepOrder φ).injective]
  exact (Finset.card_bij (fun r _ ↦ r.1) (fun _ h ↦ mem_range.mpr (Nat.lt_succ_of_le
    (mem_filter.mp h).2)) (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ⟨⟨k, by
    have := mem_range.mp hk; have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _,
    Nat.lt_succ_iff.mp (mem_range.mp hk)⟩, rfl⟩).trans (by simp)

lemma filter_le_eq_twoBlockSweepCut (φ : X → ℝ) (τ : ℝ)
    (hT : (Finset.univ.filter (fun x : X ↦ φ x ≤ τ)).Nonempty)
    (hTc : (Finset.univ.filter (fun x : X ↦ φ x ≤ τ))ᶜ.Nonempty) :
    ∃ j : Fin (Fintype.card X - 1),
      Finset.univ.filter (fun x : X ↦ φ x ≤ τ) = twoBlockSweepCut φ j := by
  let T : Finset X := Finset.univ.filter (fun x : X ↦ φ x ≤ τ)
  have hT_pos : 0 < T.card := Finset.card_pos.mpr hT
  have hc_pos : 0 < Tᶜ.card := Finset.card_pos.mpr hTc
  have hcomp := Finset.card_compl_add_card T; refine ⟨⟨T.card - 1, by omega⟩, ?_⟩
  have hcard_eq : T.card = (Finset.univ.filter
      (fun i : Fin (Fintype.card X) ↦ (φ ∘ twoBlockSweepOrder φ) i ≤ τ)).card :=
    Finset.card_bij (fun x _ ↦ (twoBlockSweepOrder φ).symm x)
      (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ (twoBlockSweepOrder φ).symm.injective h) (fun i hi ↦
        ⟨twoBlockSweepOrder φ i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩,
          (twoBlockSweepOrder φ).symm_apply_apply i⟩)
  ext x; rw [mem_twoBlockSweepCut_iff]
  have hlt := Tuple.lt_card_le_iff_apply_le_of_monotone (monotone_twoBlockSweepOrder φ)
    (j := (twoBlockSweepOrder φ).symm x) (a := τ)
  rw [← hcard_eq, Function.comp_apply, Equiv.apply_symm_apply] at hlt
  change x ∈ T ↔ ((twoBlockSweepOrder φ).symm x).1 ≤ T.card - 1
  rw [show x ∈ T ↔ φ x ≤ τ by simp [T], ← hlt]; omega

/-- Sweep characterization of the minimum rounding error (`\label{eq:delta-sweep}`):
$\delta_2(\phi) = \min_{j \in \llbracket n - 1 \rrbracket} \delta(S_j)$. -/
theorem twoBlockMinRoundingErr_eq_min_sweep [Nontrivial X] {π φ : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (hφ_cent : φ ∈ centeredSubspace π)
    (hφ_norm : l2Inner π φ φ = 1) : twoBlockMinRoundingErr π φ = Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr
        (Fin.pos_iff_nonempty.mp (Nat.sub_pos_of_lt Fintype.one_lt_card)))
      fun j : Fin (Fintype.card X - 1) ↦
        twoBlockRoundingErr π φ (twoBlockSweepCut_nonempty φ j)
          (twoBlockSweepCut_compl_nonempty φ j) := by
  obtain ⟨τ, hT, hTc, hmin⟩ :=
    exists_filter_le_minimizer_twoBlockRoundingErr hπ hπ_pos hφ_cent hφ_norm
  obtain ⟨j₀, hj₀⟩ := filter_le_eq_twoBlockSweepCut φ τ hT hTc
  exact le_antisymm (Finset.le_inf' _ _ fun j _ ↦ twoBlockMinRoundingErr_le π φ _ _)
    ((Finset.inf'_le _ (mem_univ j₀)).trans_eq
      ((twoBlockRoundingErr_congr π φ hj₀.symm _ _ hT hTc).trans hmin))

lemma exists_sweepCut_eq_twoBlockMinRoundingErr [Nontrivial X] {π φ : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (hφ_cent : φ ∈ centeredSubspace π)
    (hφ_norm : l2Inner π φ φ = 1) :
    ∃ j : Fin (Fintype.card X - 1), twoBlockRoundingErr π φ (twoBlockSweepCut_nonempty φ j)
      (twoBlockSweepCut_compl_nonempty φ j) = twoBlockMinRoundingErr π φ := by
  rw [twoBlockMinRoundingErr_eq_min_sweep hπ hπ_pos hφ_cent hφ_norm]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' sweepIndex_nonempty
    fun j : Fin (Fintype.card X - 1) ↦ twoBlockRoundingErr π φ
      (twoBlockSweepCut_nonempty φ j) (twoBlockSweepCut_compl_nonempty φ j)
  exact ⟨j, hj.symm⟩

/-- Index $j \in \llbracket n - 1 \rrbracket$ minimizing $F(S_j)$ in the two-block spectral
sweep (`\label{alg:two-block-sweep}`). -/
noncomputable def twoBlockSweepOptIdx [Nontrivial X]
    (P : Matrix X X ℝ) (π φ : X → ℝ) : Fin (Fintype.card X - 1) :=
  Classical.choose <| Finset.exists_min_image Finset.univ
    (fun j : Fin (Fintype.card X - 1) ↦
      twoBlockObj P π (twoBlockSweepCut_nonempty φ j) (twoBlockSweepCut_compl_nonempty φ j))
    sweepIndex_nonempty

/-- Output cut $\widehat{S}$ of the two-block spectral sweep (`\label{alg:two-block-sweep}`),
attaining $\min_{j \in \llbracket n - 1 \rrbracket} F(S_j)$. -/
noncomputable def twoBlockSweepOpt [Nontrivial X] (P : Matrix X X ℝ) (π φ : X → ℝ) : Finset X :=
  twoBlockSweepCut φ (twoBlockSweepOptIdx P π φ)

lemma twoBlockSweepOpt_def [Nontrivial X] (P : Matrix X X ℝ) (π φ : X → ℝ) :
    twoBlockSweepOpt P π φ = twoBlockSweepCut φ (twoBlockSweepOptIdx P π φ) := by rfl

lemma twoBlockSweepOpt_mem_cuts [Nontrivial X] (P : Matrix X X ℝ) (π φ : X → ℝ) :
    ∃ j : Fin (Fintype.card X - 1), twoBlockSweepOpt P π φ = twoBlockSweepCut φ j :=
  ⟨twoBlockSweepOptIdx P π φ, twoBlockSweepOpt_def P π φ⟩

lemma twoBlockSweepOpt_nonempty [Nontrivial X] (P : Matrix X X ℝ) (π φ : X → ℝ) :
    (twoBlockSweepOpt P π φ).Nonempty := twoBlockSweepCut_nonempty φ _

lemma twoBlockSweepOpt_compl_nonempty [Nontrivial X] (P : Matrix X X ℝ) (π φ : X → ℝ) :
    (twoBlockSweepOpt P π φ)ᶜ.Nonempty := twoBlockSweepCut_compl_nonempty φ _

lemma twoBlockSweepOpt_le_cut [Nontrivial X] (P : Matrix X X ℝ) (π φ : X → ℝ)
    (j : Fin (Fintype.card X - 1)) :
    twoBlockObj P π (twoBlockSweepOpt_nonempty P π φ) (twoBlockSweepOpt_compl_nonempty P π φ) ≤
      twoBlockObj P π (twoBlockSweepCut_nonempty φ j) (twoBlockSweepCut_compl_nonempty φ j) := by
  rw [twoBlockObj_congr P π (twoBlockSweepOpt_def P π φ) _ _ _ _]
  exact (Classical.choose_spec <| Finset.exists_min_image Finset.univ
    (fun i : Fin (Fintype.card X - 1) ↦
      twoBlockObj P π (twoBlockSweepCut_nonempty φ i) (twoBlockSweepCut_compl_nonempty φ i))
    sweepIndex_nonempty).2 j (mem_univ j)

/-- Spectral sandwich inequality for any nontrivial two-block cut $S$:
$\eta_1 + (\eta_2 - \eta_1)\delta(S) \le F(S) \le \eta_1 + (\eta_{n-1} - \eta_1)\delta(S)$. -/
theorem twoBlockObj_sandwich [Nontrivial X] (hn : 3 ≤ Fintype.card X)
    {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {φ : X → ℝ} (hφ_cent : φ ∈ centeredSubspace π)
    (hφ_norm : l2Inner π φ φ = 1)
    (hφ_eig : (P ^ 2) *ᵥ φ = sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩ • φ)
    {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩ + (sqEigVal hP hrev hπ hπ_pos ⟨1, by omega⟩ -
        sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩) * twoBlockRoundingErr π φ hS hSc ≤
      twoBlockObj P π hS hSc ∧ twoBlockObj P π hS hSc ≤ sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩ +
        (sqEigVal hP hrev hπ hπ_pos ⟨Fintype.card X - 2, by omega⟩ -
          sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩) * twoBlockRoundingErr π φ hS hSc := by
  obtain ⟨u', hu', hu'0⟩ := exists_isEigenbasisFor_cons_first
    (hrev.pow 2) hπ hπ_pos (isEigenbasisFor_sqEigFun hP hrev hπ hπ_pos) hφ_cent hφ_norm hφ_eig
  let j0 : Fin (Fintype.card X - 1) := ⟨0, by omega⟩
  let η := sqEigVal hP hrev hπ hπ_pos; have hmono := monotone_sqEigVal hP hrev hπ hπ_pos
  let c : Fin (Fintype.card X - 1) → ℝ := fun j ↦ l2Inner π (twoBlockVec π S) (u' j)
  have hz_cent := twoBlockVec_mem_centeredSubspace hπ hπ_pos hS hSc
  have hz_norm : ∑ j : Fin (Fintype.card X - 1), (c j) ^ 2 = 1 := by
    have h := l2Inner_eq_sum_eigenbasis hπ hπ_pos hu' hz_cent hz_cent
    rw [l2Inner_twoBlockVec_self hπ hπ_pos hS hSc] at h; simpa [c, sq] using h.symm
  have hδ : twoBlockRoundingErr π φ hS hSc = ∑ j ∈ univ.erase j0, (c j) ^ 2 := by
    rw [twoBlockRoundingErr_eq_one_sub_sq hπ hπ_pos hφ_cent hφ_norm hS hSc,
      Finset.sum_erase_eq_sub (mem_univ j0), hz_norm]; simp [c, j0, hu'0, l2Inner_comm]
  have hF : twoBlockObj P π hS hSc = η j0 + ∑ j ∈ univ.erase j0, (η j - η j0) * (c j) ^ 2 := by
    rw [twoBlockObj_eq_l2Inner hP hrev hπ hπ_pos hS hSc,
      l2Inner_self_mulVec_eq_sum_eigenbasis hπ hπ_pos hu' hz_cent,
      Finset.sum_erase_eq_sub (mem_univ j0)]
    simp only [sub_self, zero_mul, sub_zero, sub_mul, sum_sub_distrib, ← mul_sum, hz_norm,
      mul_one]; ring
  simp only [hF, hδ, mul_sum]
  refine ⟨add_le_add_right ?_ _, add_le_add_right ?_ _⟩
  · exact sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (sub_le_sub_right (hmono
      (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦
        (Finset.mem_erase.mp hj).1 (Fin.ext h))))) _) (sq_nonneg _)
  · exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (sub_le_sub_right (hmono
      (Fin.mk_le_mk.mpr (by omega))) _) (sq_nonneg _)

/-- Two-block sweep guarantee (`\label{thm:two-block-guarantee}`, `\label{eq:two-block-chain}`):
$\eta_1 + (\eta_2 - \eta_1)\delta_2(\phi) \le F_2^* \le F(\widehat{S}) \le
\eta_1 + (\eta_{n-1} - \eta_1)\delta_2(\phi)$. -/
theorem twoBlockSweep_chain [Nontrivial X] (hn : 3 ≤ Fintype.card X)
    {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {φ : X → ℝ} (hφ_cent : φ ∈ centeredSubspace π)
    (hφ_norm : l2Inner π φ φ = 1)
    (hφ_eig : (P ^ 2) *ᵥ φ = sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩ • φ) :
    sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩ + (sqEigVal hP hrev hπ hπ_pos ⟨1, by omega⟩ -
        sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩) * twoBlockMinRoundingErr π φ ≤ twoBlockOpt P π ∧
      twoBlockOpt P π ≤ twoBlockObj P π (twoBlockSweepOpt_nonempty P π φ)
        (twoBlockSweepOpt_compl_nonempty P π φ) ∧
      twoBlockObj P π (twoBlockSweepOpt_nonempty P π φ) (twoBlockSweepOpt_compl_nonempty P π φ) ≤
        sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩ +
          (sqEigVal hP hrev hπ hπ_pos ⟨Fintype.card X - 2, by omega⟩ -
            sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩) * twoBlockMinRoundingErr π φ := by
  have hgap_nn : 0 ≤ sqEigVal hP hrev hπ hπ_pos ⟨1, by omega⟩ -
      sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩ :=
    sub_nonneg.mpr (monotone_sqEigVal hP hrev hπ hπ_pos (Fin.mk_le_mk.mpr (by omega)))
  refine ⟨?_, twoBlockOpt_le P π _ _, ?_⟩
  · obtain ⟨S₀, hS₀, hS₀c⟩ := exists_nonempty_compl_nonempty (X := X)
    refine le_csInf ⟨twoBlockObj P π hS₀ hS₀c, S₀, hS₀, hS₀c, rfl⟩ fun _ ⟨S, hS, hSc, hr⟩ ↦ by
      have hsand := (twoBlockObj_sandwich hn hP hrev hπ hπ_pos hφ_cent hφ_norm hφ_eig hS hSc).1
      have hδ_le := twoBlockMinRoundingErr_le π φ hS hSc; rw [hr]; nlinarith
  · obtain ⟨j, hj⟩ := exists_sweepCut_eq_twoBlockMinRoundingErr hπ hπ_pos hφ_cent hφ_norm
    have hsand := (twoBlockObj_sandwich hn hP hrev hπ hπ_pos hφ_cent hφ_norm hφ_eig
      (twoBlockSweepCut_nonempty φ j) (twoBlockSweepCut_compl_nonempty φ j)).2
    rw [hj] at hsand; exact (twoBlockSweepOpt_le_cut P π φ j).trans hsand

/-- Additive suboptimality gap (`\label{eq:two-block-gap}`):
$0 \le F(\widehat{S}) - F_2^* \le (\eta_{n-1} - \eta_2)\delta_2(\phi)$. -/
theorem twoBlockSweep_gap [Nontrivial X] (hn : 3 ≤ Fintype.card X)
    {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {φ : X → ℝ} (hφ_cent : φ ∈ centeredSubspace π)
    (hφ_norm : l2Inner π φ φ = 1)
    (hφ_eig : (P ^ 2) *ᵥ φ = sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩ • φ) :
    0 ≤ twoBlockObj P π (twoBlockSweepOpt_nonempty P π φ)
          (twoBlockSweepOpt_compl_nonempty P π φ) - twoBlockOpt P π ∧
      twoBlockObj P π (twoBlockSweepOpt_nonempty P π φ) (twoBlockSweepOpt_compl_nonempty P π φ) -
        twoBlockOpt P π ≤ (sqEigVal hP hrev hπ hπ_pos ⟨Fintype.card X - 2, by omega⟩ -
          sqEigVal hP hrev hπ hπ_pos ⟨1, by omega⟩) * twoBlockMinRoundingErr π φ :=
  let ⟨_, _, _⟩ := twoBlockSweep_chain hn hP hrev hπ hπ_pos hφ_cent hφ_norm hφ_eig
  ⟨by linarith, by linarith⟩

/-- Relative approximation bound (`\label{eq:two-block-relative}`): when $\eta_2 > \eta_1$,
$F(\widehat{S}) - \eta_1 \le \frac{\eta_{n-1} - \eta_1}{\eta_2 - \eta_1}(F_2^* - \eta_1)$. -/
theorem twoBlockSweep_relative [Nontrivial X] (hn : 3 ≤ Fintype.card X)
    {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {φ : X → ℝ} (hφ_cent : φ ∈ centeredSubspace π)
    (hφ_norm : l2Inner π φ φ = 1)
    (hφ_eig : (P ^ 2) *ᵥ φ = sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩ • φ)
    (hgap : sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩ < sqEigVal hP hrev hπ hπ_pos ⟨1, by omega⟩) :
    twoBlockObj P π (twoBlockSweepOpt_nonempty P π φ) (twoBlockSweepOpt_compl_nonempty P π φ) -
        sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩ ≤
      ((sqEigVal hP hrev hπ hπ_pos ⟨Fintype.card X - 2, by omega⟩ -
          sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩) / (sqEigVal hP hrev hπ hπ_pos ⟨1, by omega⟩ -
          sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩)) *
        (twoBlockOpt P π - sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩) := by
  let η0 := sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩
  let η1 := sqEigVal hP hrev hπ hπ_pos ⟨1, by omega⟩
  let ηn := sqEigVal hP hrev hπ hπ_pos ⟨Fintype.card X - 2, by omega⟩
  obtain ⟨h1, _, h3⟩ := twoBlockSweep_chain hn hP hrev hπ hπ_pos hφ_cent hφ_norm hφ_eig
  have hδ_le : twoBlockMinRoundingErr π φ ≤ (twoBlockOpt P π - η0) / (η1 - η0) :=
    (le_div_iff₀' (sub_pos.mpr hgap)).mpr (by linarith)
  have hnum_nn : 0 ≤ ηn - η0 :=
    sub_nonneg.mpr (monotone_sqEigVal hP hrev hπ hπ_pos (Fin.mk_le_mk.mpr (by omega)))
  have hmul := mul_le_mul_of_nonneg_left hδ_le hnum_nn
  rw [mul_div_assoc', ← div_mul_eq_mul_div] at hmul
  change twoBlockObj P π _ _ - η0 ≤ ((ηn - η0) / (η1 - η0)) * (twoBlockOpt P π - η0); linarith

/-- Two-state exactness: when $|X| = 2$, there is only one nontrivial two-block partition up to
complementation, so the sweep recovers $F(\widehat{S}) = F_2^* = \eta_1$. -/
theorem twoBlockSweep_exact_of_card_eq_two [Nontrivial X] (hcard : Fintype.card X = 2)
    {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (φ : X → ℝ) :
    twoBlockObj P π (twoBlockSweepOpt_nonempty P π φ) (twoBlockSweepOpt_compl_nonempty P π φ) =
        twoBlockOpt P π ∧
      twoBlockOpt P π = sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩ := by
  let j0 : Fin (Fintype.card X - 1) := ⟨0, by omega⟩; let S0 := twoBlockSweepCut φ j0
  have hS0 := twoBlockSweepCut_nonempty φ j0; have hS0c := twoBlockSweepCut_compl_nonempty φ j0
  have hF_S0 : twoBlockObj P π hS0 hS0c = sqEigVal hP hrev hπ hπ_pos ⟨0, by omega⟩ := by
    have hu := isEigenbasisFor_sqEigFun hP hrev hπ hπ_pos
    have hz := twoBlockVec_mem_centeredSubspace hπ hπ_pos hS0 hS0c
    have hexp := mulVec_eq_sum_eigenbasis hπ hπ_pos hu hz
    have hze := centeredSubspace_eq_sum_eigenbasis hπ hπ_pos hu hz
    have hsum1 : ∀ f : Fin (Fintype.card X - 1) → X → ℝ,
        ∑ j : Fin (Fintype.card X - 1), f j = f ⟨0, by omega⟩ := fun f ↦ Finset.sum_eq_single
      ⟨0, by omega⟩ (fun _ _ hj ↦ absurd (Fin.ext (by omega)) hj) (fun h ↦ absurd (mem_univ _) h)
    rw [hsum1] at hexp hze
    rw [twoBlockObj_eq_l2Inner hP hrev hπ hπ_pos hS0 hS0c, hexp, ← smul_smul, ← hze,
      l2Inner_comm, l2Inner_smul_left, l2Inner_twoBlockVec_self hπ hπ_pos hS0 hS0c, mul_one]
  have hopt := le_antisymm ((twoBlockOpt_le P π hS0 hS0c).trans_eq hF_S0)
    (sqEigVal_zero_le_twoBlockOpt hP hrev hπ hπ_pos)
  exact ⟨le_antisymm ((twoBlockSweepOpt_le_cut P π φ j0).trans_eq (hF_S0.trans hopt.symm))
    (twoBlockOpt_le P π _ _), hopt⟩

/-- Two-valued eigenfunction exactness (`\label{cor:two-valued}`): if a normalized bottom
eigenfunction $\phi$ takes exactly two distinct values, then $\delta_2(\phi) = 0$ and
$F(\widehat{S}) = F_2^* = \eta_1$. -/
theorem twoBlockSweep_of_card_image_eq_two [Nontrivial X]
    {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {φ : X → ℝ} (hφ_cent : φ ∈ centeredSubspace π)
    (hφ_norm : l2Inner π φ φ = 1)
    (hφ_eig : (P ^ 2) *ᵥ φ =
      sqEigVal hP hrev hπ hπ_pos ⟨0, by have := Fintype.one_lt_card (α := X); omega⟩ • φ)
    (himg : (Finset.univ.image φ).card = 2) : twoBlockMinRoundingErr π φ = 0 ∧
      twoBlockObj P π (twoBlockSweepOpt_nonempty P π φ) (twoBlockSweepOpt_compl_nonempty P π φ) =
        twoBlockOpt P π ∧ twoBlockOpt P π =
        sqEigVal hP hrev hπ hπ_pos ⟨0, by have := Fintype.one_lt_card (α := X); omega⟩ := by
  let η0 := sqEigVal hP hrev hπ hπ_pos ⟨0, by have := Fintype.one_lt_card (α := X); omega⟩
  obtain ⟨a, b, hab, himg_eq⟩ := Finset.card_eq_two.mp himg
  wlog hab_lt : a < b
  · exact this hP hrev hπ hπ_pos hφ_cent hφ_norm hφ_eig himg b a hab.symm
      (by rw [himg_eq, Finset.pair_comm]) ((lt_or_gt_of_ne hab).resolve_left hab_lt)
  let S : Finset X := Finset.univ.filter (fun x ↦ φ x = a)
  have hS : S.Nonempty := let ⟨x, _, hx⟩ := mem_image.mp (by rw [himg_eq]; simp :
    a ∈ Finset.univ.image φ); ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩
  have hSc : Sᶜ.Nonempty := let ⟨x, _, hx⟩ := mem_image.mp (by rw [himg_eq]; simp :
    b ∈ Finset.univ.image φ); ⟨x, mem_compl.mpr (by simp [S, hx, hab.symm])⟩
  have hφ_Sc : ∀ x ∈ Sᶜ, φ x = b := fun x hx ↦
    ((by simpa [himg_eq] using mem_image_of_mem φ (mem_univ x) : φ x = a ∨ φ x = b).resolve_left
      fun h ↦ mem_compl.mp hx (mem_filter.mpr ⟨mem_univ x, h⟩))
  have hδS : twoBlockRoundingErr π φ hS hSc = 0 := le_antisymm (by
    rw [twoBlockRoundingErr_eq_weighted_two_means]
    have h1 := (sum_mul_sub_blockMean_sq_le φ (sum_pos_of_nonempty hπ_pos hS) a).trans_eq
      (sum_eq_zero fun x hx ↦ by simp [(mem_filter.mp hx).2])
    have h2 := (sum_mul_sub_blockMean_sq_le φ (sum_pos_of_nonempty hπ_pos hSc) b).trans_eq
      (sum_eq_zero fun x hx ↦ by simp [hφ_Sc x hx])
    exact add_nonpos h1 h2) (twoBlockRoundingErr_nonneg (fun x ↦ (hπ_pos x).le) φ hS hSc)
  have hδ_min : twoBlockMinRoundingErr π φ = 0 := le_antisymm
    ((twoBlockMinRoundingErr_le π φ hS hSc).trans_eq hδS)
    (twoBlockMinRoundingErr_nonneg (fun x ↦ (hπ_pos x).le) φ)
  set c : ℝ := l2Inner π φ (twoBlockVec π S)
  have hc_sq : c ^ 2 = 1 := by
    linarith [twoBlockRoundingErr_eq_one_sub_sq hπ hπ_pos hφ_cent hφ_norm hS hSc]
  have hz_eq : twoBlockVec π S = c • φ := by
    have h0 : l2Inner π (φ - c • twoBlockVec π S) (φ - c • twoBlockVec π S) = 0 := by
      rw [l2Inner_sub_smul_self, hφ_norm, l2Inner_twoBlockVec_self hπ hπ_pos hS hSc]
      change 1 - 2 * c * c + c ^ 2 * 1 = 0; linear_combination -hc_sq
    rw [sub_eq_zero.mp ((l2Inner_self_eq_zero_iff hπ_pos _).mp h0), smul_smul, ← sq, hc_sq,
      one_smul]
  have hF_S : twoBlockObj P π hS hSc = η0 := by
    rw [twoBlockObj_eq_l2Inner hP hrev hπ hπ_pos hS hSc, hz_eq, Matrix.mulVec_smul,
      l2Inner_smul_left, hφ_eig, l2Inner_comm, l2Inner_smul_left, l2Inner_smul_left, hφ_norm]
    change c * (c * (η0 * 1)) = η0; linear_combination η0 * hc_sq
  have hS_filt : S = Finset.univ.filter (fun x ↦ φ x ≤ a) := Finset.ext fun x ↦ by
    simp only [S, mem_filter, mem_univ, true_and]
    exact ⟨le_of_eq, fun hx ↦ by_contra fun hxS ↦ by
      linarith [hφ_Sc x (mem_compl.mpr (by simpa [S] using hxS))]⟩
  obtain ⟨j, hj⟩ := filter_le_eq_twoBlockSweepCut φ a (hS_filt ▸ hS) (hS_filt ▸ hSc)
  have hopt := le_antisymm ((twoBlockOpt_le P π hS hSc).trans_eq hF_S)
    (sqEigVal_zero_le_twoBlockOpt hP hrev hπ hπ_pos)
  exact ⟨hδ_min, le_antisymm ((twoBlockSweepOpt_le_cut P π φ j).trans_eq
    ((twoBlockObj_congr P π (hj.symm.trans hS_filt.symm) _ _ hS hSc).trans
      (hF_S.trans hopt.symm))) (twoBlockOpt_le P π _ _), hopt⟩

end SpectralSweep

/-! ### 4. Contrast with Classical Cheeger Sweep -/

section CheegerContrast

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Two-step Cheeger conductance
$h_{P^2}(S) = \mathcal Q_{P^2}(S, S^c) / \min\{\pi(S), \pi(S^c)\}$. -/
noncomputable def cheegerConductance (P : Matrix X X ℝ) (π : X → ℝ) (S : Finset X) : ℝ :=
  kernelFlow π (P ^ 2) S Sᶜ / min (∑ x ∈ S, π x) (∑ x ∈ Sᶜ, π x)

lemma cheegerConductance_def (P : Matrix X X ℝ) (π : X → ℝ) (S : Finset X) :
    cheegerConductance P π S =
      kernelFlow π (P ^ 2) S Sᶜ / min (∑ x ∈ S, π x) (∑ x ∈ Sᶜ, π x) := by rfl

/-- Minimum two-step Cheeger conductance $h_{P^2}^* = \min_{\varnothing \ne S \subsetneq X}
h_{P^2}(S)$. -/
noncomputable def cheegerOpt (P : Matrix X X ℝ) (π : X → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ S : Finset X, S.Nonempty ∧ Sᶜ.Nonempty ∧ r = cheegerConductance P π S}

lemma cheegerOpt_def (P : Matrix X X ℝ) (π : X → ℝ) : cheegerOpt P π =
    sInf {r : ℝ | ∃ S : Finset X, S.Nonempty ∧ Sᶜ.Nonempty ∧
      r = cheegerConductance P π S} := by rfl

lemma kernelFlow_compl {B : Matrix X X ℝ} {π : X → ℝ} (hrev : IsReversibleMeasure B π)
    (S : Finset X) : kernelFlow π B Sᶜ S = kernelFlow π B S Sᶜ := by
  rw [kernelFlow_def, kernelFlow_def, sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ hrev y x

lemma cheegerConductance_compl {P : Matrix X X ℝ} {π : X → ℝ} (hrev : IsReversibleMeasure P π)
    (S : Finset X) : cheegerConductance P π Sᶜ = cheegerConductance P π S := by
  rw [cheegerConductance_def, cheegerConductance_def, compl_compl,
    kernelFlow_compl (hrev.pow 2), min_comm]

lemma cheegerConductance_eq_flow_div {π : X → ℝ} (hπ : IsProbDist π) (P : Matrix X X ℝ)
    (S : Finset X) : cheegerConductance P π S =
      kernelFlow π (P ^ 2) S Sᶜ / min (∑ x ∈ S, π x) (1 - ∑ x ∈ S, π x) := by
  rw [cheegerConductance_def, sum_compl_eq_one_sub hπ S]

/-- Reverse normalized-cut identity for the two-block objective:
$F(S) = 1 - \frac{\mathcal Q_{P^2}(S, S^c)}{\pi(S)\pi(S^c)}$. -/
theorem twoBlockObj_eq_one_sub_flow_div {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    twoBlockObj P π hS hSc =
      1 - kernelFlow π (P ^ 2) S Sᶜ / ((∑ x ∈ S, π x) * (∑ x ∈ Sᶜ, π x)) := by
  rw [twoBlockObj_def, frobeniusObj_eq_ncut hP hrev hπ hπ_pos (twoBlockPart hS hSc),
    card_parts_twoBlockPart hS hSc, ncut_def, parts_twoBlockPart,
    Finset.sum_pair (ne_compl_of_nonempty hS)]
  norm_num only; rw [compl_compl, kernelFlow_compl (hrev.pow 2)]
  have hpS := sum_pos_of_nonempty hπ_pos hS; have hpSc := sum_pos_of_nonempty hπ_pos hSc
  rw [show kernelFlow π (P ^ 2) S Sᶜ / ∑ x ∈ S, π x + kernelFlow π (P ^ 2) S Sᶜ /
      ∑ x ∈ Sᶜ, π x = kernelFlow π (P ^ 2) S Sᶜ * (∑ x ∈ S, π x + ∑ x ∈ Sᶜ, π x) /
      ((∑ x ∈ S, π x) * ∑ x ∈ Sᶜ, π x) by field_simp [hpS.ne', hpSc.ne']; ring,
    (sum_add_sum_compl S π).trans hπ.sum_eq_one, mul_one]

/-- Bridge between two-step Cheeger conductance and the two-block Frobenius objective:
$h_{P^2}(S) = \max\{\pi(S), \pi(S^c)\} (1 - F(S))$. -/
theorem cheegerConductance_eq_max_mul_one_sub_twoBlockObj {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {S : Finset X} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    cheegerConductance P π S =
      max (∑ x ∈ S, π x) (∑ x ∈ Sᶜ, π x) * (1 - twoBlockObj P π hS hSc) := by
  rw [cheegerConductance_def, twoBlockObj_eq_one_sub_flow_div hP hrev hπ hπ_pos hS hSc]
  have hpS := sum_pos_of_nonempty hπ_pos hS; have hpSc := sum_pos_of_nonempty hπ_pos hSc
  rcases le_total (∑ x ∈ S, π x) (∑ x ∈ Sᶜ, π x) with hle | hle <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hle] <;>
    field_simp [hpS.ne', hpSc.ne'] <;> ring

lemma cheegerOpt_le (P : Matrix X X ℝ) (π : X → ℝ) {S : Finset X}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) : cheegerOpt P π ≤ cheegerConductance P π S := by
  classical
  have hsub : {r : ℝ | ∃ T : Finset X, T.Nonempty ∧ Tᶜ.Nonempty ∧ r = cheegerConductance P π T} ⊆
      Set.range fun T : {T : Finset X // T.Nonempty ∧ Tᶜ.Nonempty} ↦ cheegerConductance P π T.1 :=
    fun _ ⟨T, hT, hTc, hr⟩ ↦ ⟨⟨T, hT, hTc⟩, hr.symm⟩
  exact csInf_le ((Set.finite_range _).subset hsub).bddBelow ⟨S, hS, hSc, rfl⟩

end CheegerContrast

end Papers.arxiv_2608_21466
