module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, "Optimal Oracle Complexity for
   Finite-Sum Monotone Inclusions", arXiv:2610.05038, https://arxiv.org/abs/2610.05038. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05038.Defs
public import PaperLib.Optimization.MonotoneOperator.SumTheorem
public import PaperLib.Optimization.MonotoneOperator.Yosida

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Operator Facts, Resolvents, and Perturbations of Roots

Monotone operator calculus used throughout `arXiv:2610.05038` (Sections 2.1--2.2, Section 3.4, and
Appendix A.1): Lipschitz continuity of the finite-sum mean, maximal monotonicity of `F + G` and the
regularized/shifted operators `B_{λ, b}` and `H̃`, strong-monotonicity resolvent contraction and
root perturbation estimates, the regularized resolvent identity (eq. (3)), observable
forward--backward residual control, and invariance under zero-sum component offsets.

## Main declarations

- `Papers.arxiv_2610_05038.norm_meanOp_sub_le`, `Papers.arxiv_2610_05038.continuous_meanOp`
- `Papers.arxiv_2610_05038.isMaximalMonotone_opAdd_meanOp`,
  `Papers.arxiv_2610_05038.isMaximalMonotone_regOp`,
  `Papers.arxiv_2610_05038.isMaximalMonotone_shiftedOp`
- `Papers.arxiv_2610_05038.norm_resolvent_sub_le_of_stronglyMonotone`,
  `Papers.arxiv_2610_05038.norm_sub_le_of_stronglyMonotone_perturbation`,
  `Papers.arxiv_2610_05038.resolvent_regOp_eq`
- `Papers.arxiv_2610_05038.shiftedZero`, `Papers.arxiv_2610_05038.shiftedZero_mem_zeroSet`,
  `Papers.arxiv_2610_05038.eq_shiftedZero_of_mem_zeroSet`,
  `Papers.arxiv_2610_05038.shiftedZero_doubling`,
  `Papers.arxiv_2610_05038.norm_sub_resolvent_le_of_mem_zeroSet`
- `Papers.arxiv_2610_05038.norm_fbResidual_le`,
  `Papers.arxiv_2610_05038.meanOp_add_const_of_sum_eq_zero`
-/

namespace Papers.arxiv_2610_05038

open MonotoneOperator
open scoped BigOperators RealInnerProductSpace

public section

/-! ### Lipschitz continuity and maximal monotonicity of the mean operator -/

/-- Jensen's inequality: mean-square `L`-Lipschitz components imply an `L`-Lipschitz mean. -/
theorem norm_meanOp_sub_le {n d : ℕ} {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hn : 0 < n) (hL : 0 ≤ L) (hF : IsMeanSquareLipschitz L F)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖meanOp F x - meanOp F y‖ ≤ L * ‖x - y‖ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : meanOp F x - meanOp F y = ((n : ℝ)⁻¹) • ∑ i : Fin n, (F i x - F i y) := by
    simp only [meanOp_apply, ← smul_sub, Finset.sum_sub_distrib]
  have hnorm_sum : ‖meanOp F x - meanOp F y‖ ≤ ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖F i x - F i y‖ := by
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hn_pos.le)
  have hcs : (∑ i : Fin n, ‖F i x - F i y‖) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, ‖F i x - F i y‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun _ : Fin n ↦ (1 : ℝ)) (g := fun i ↦ ‖F i x - F i y‖)
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hmsl := (isMeanSquareLipschitz_iff.1 hF) x y
  have hsq : ‖meanOp F x - meanOp F y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    have h1 : ‖meanOp F x - meanOp F y‖ ^ 2 ≤
        (((n : ℝ)⁻¹) * ∑ i : Fin n, ‖F i x - F i y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
    have h2 : (((n : ℝ)⁻¹) * ∑ i : Fin n, ‖F i x - F i y‖) ^ 2 ≤
        ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖F i x - F i y‖ ^ 2 := by
      rw [mul_pow]
      have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (n : ℝ)⁻¹)
      have hsimp : ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖F i x - F i y‖ ^ 2) =
          ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖F i x - F i y‖ ^ 2 := by
        field_simp [hn_pos.ne']
      linarith
    have h3 : L ^ 2 * ‖x - y‖ ^ 2 = (L * ‖x - y‖) ^ 2 := by ring
    linarith
  have hnonneg : 0 ≤ L * ‖x - y‖ := mul_nonneg hL (norm_nonneg _)
  nlinarith [norm_nonneg (meanOp F x - meanOp F y), hnonneg, hsq]

theorem continuous_meanOp {n d : ℕ} {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hn : 0 < n) (hL : 0 ≤ L) (hF : IsMeanSquareLipschitz L F) :
    Continuous (meanOp F) := by
  have hlip : LipschitzWith L.toNNReal (meanOp F) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL]
    exact norm_meanOp_sub_le hn hL hF x y
  exact hlip.continuous

theorem isMaximalMonotone_opAdd_ofFun_of_continuous {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {G : H → Set H}
    (hF_mono : IsMonotoneOperator F) (hF_cont : Continuous F)
    (hG_max : IsMaximalMonotone G) :
    IsMaximalMonotone (opAdd (ofFun F) G) := by
  have hF_max : IsMaximalMonotone (ofFun F) :=
    isMaximalMonotone_ofFun_of_continuous hF_mono hF_cont
  have hdom : effectiveDomain (ofFun F) = Set.univ := by
    ext x
    simp [effectiveDomain_def, ofFun_def]
  exact hF_max.opAdd_of_effectiveDomain_eq_univ hG_max hdom

theorem isMaximalMonotone_opAdd_meanOp {n d : ℕ} {L R : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {u₀ : EuclideanSpace ℝ (Fin d)}
    (h : MainAssumption L R F G u₀) :
    IsMaximalMonotone (opAdd (ofFun (meanOp F)) G) :=
  isMaximalMonotone_opAdd_ofFun_of_continuous h.hF_mono
    (continuous_meanOp h.hn h.hL.le h.hF_msl) h.hG_max

/-! ### Strong monotonicity of set-valued operators, resolvents, and perturbations -/

theorem isMaximalMonotone_regOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {G : H → Set H} (hG : IsMaximalMonotone G)
    {lam : ℝ} (hlam : 0 ≤ lam) (b : H) :
    IsMaximalMonotone (regOp G lam b) := by
  have hlin_mono : IsMonotoneOperator (fun x : H ↦ lam • x - b) := by
    rw [isMonotoneOperator_iff]
    intro x y
    have hsub : (lam • x - b) - (lam • y - b) = lam • (x - y) := by
      rw [sub_sub_sub_cancel_right, smul_sub]
    rw [hsub, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    exact mul_nonneg hlam (sq_nonneg _)
  have hlin_cont : Continuous (fun x : H ↦ lam • x - b) :=
    (continuous_const.smul continuous_id).sub continuous_const
  have hlin_max : IsMaximalMonotone (ofFun (fun x : H ↦ lam • x - b)) :=
    isMaximalMonotone_ofFun_of_continuous hlin_mono hlin_cont
  have hdom : effectiveDomain (ofFun (fun x : H ↦ lam • x - b)) = Set.univ := by
    ext x; simp [effectiveDomain_def, ofFun_def]
  rw [regOp_def]
  exact hG.opAdd_of_effectiveDomain_eq_univ_right hlin_max hdom

theorem isMaximalMonotone_shiftedOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {F : H → H} {G : H → Set H}
    (hF_mono : IsMonotoneOperator F) (hF_cont : Continuous F)
    (hG : IsMaximalMonotone G) {lam : ℝ} (hlam : 0 ≤ lam) (b e : H) :
    IsMaximalMonotone (shiftedOp F G lam b e) := by
  have hFe_mono : IsMonotoneOperator (fun x ↦ F x + e) := by
    rw [isMonotoneOperator_iff] at hF_mono ⊢
    intro x y
    simpa [add_sub_add_right_eq_sub] using hF_mono x y
  have hFe_cont : Continuous (fun x ↦ F x + e) := hF_cont.add continuous_const
  rw [shiftedOp_def]
  exact isMaximalMonotone_opAdd_ofFun_of_continuous hFe_mono hFe_cont
    (isMaximalMonotone_regOp hG hlam b)

theorem isSetStronglyMonotone_regOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : H → Set H} (hG : IsSetMonotone G) (lam : ℝ) (b : H) :
    IsSetStronglyMonotone lam (regOp G lam b) := by
  rw [isSetStronglyMonotone_iff]
  intro x y u v hu hv
  rw [mem_regOp_iff] at hu hv
  rcases hu with ⟨u₁, hu₁, rfl⟩
  rcases hv with ⟨v₁, hv₁, rfl⟩
  have hG_ip : 0 ≤ ⟪x - y, u₁ - v₁⟫ := (isSetMonotone_iff.1 hG) hu₁ hv₁
  have hsub : (u₁ + (lam • x - b)) - (v₁ + (lam • y - b)) = (u₁ - v₁) + lam • (x - y) := by
    rw [smul_sub]; abel
  rw [hsub, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

theorem isSetStronglyMonotone_shiftedOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → H} {G : H → Set H} (hF_mono : IsMonotoneOperator F) (hG : IsSetMonotone G)
    (lam : ℝ) (b e : H) :
    IsSetStronglyMonotone lam (shiftedOp F G lam b e) := by
  rw [isSetStronglyMonotone_iff]
  intro x y u v hu hv
  rw [mem_shiftedOp_iff] at hu hv
  rcases hu with ⟨u₁, hu₁, rfl⟩
  rcases hv with ⟨v₁, hv₁, rfl⟩
  have hF_ip : 0 ≤ ⟪x - y, F x - F y⟫ := by
    rw [real_inner_comm]
    exact (isMonotoneOperator_iff.1 hF_mono) x y
  have hG_ip : 0 ≤ ⟪x - y, u₁ - v₁⟫ := (isSetMonotone_iff.1 hG) hu₁ hv₁
  have hsub : (F x + e + (u₁ + (lam • x - b))) - (F y + e + (v₁ + (lam • y - b))) =
      (F x - F y) + (u₁ - v₁) + lam • (x - y) := by
    rw [smul_sub]; abel
  rw [hsub, inner_add_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

/-- If `A` is maximally monotone and `λ`-strongly monotone, then `J_{τ A}` is
`(1 + τ λ)⁻¹`-Lipschitz (Appendix A.1). -/
theorem norm_resolvent_sub_le_of_stronglyMonotone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA_max : IsMaximalMonotone A)
    {lam τ : ℝ} (hA_str : IsSetStronglyMonotone lam A)
    (hlam : 0 ≤ lam) (hτ : 0 < τ) (v₁ v₂ : H) :
    ‖resolvent A τ v₁ - resolvent A τ v₂‖ ≤ (1 + τ * lam)⁻¹ * ‖v₁ - v₂‖ := by
  set x₁ := resolvent A τ v₁
  set x₂ := resolvent A τ v₂
  rcases hA_max.resolvent_spec hτ v₁ with ⟨u₁, hu₁, hx₁⟩
  rcases hA_max.resolvent_spec hτ v₂ with ⟨u₂, hu₂, hx₂⟩
  have hdiff : v₁ - v₂ = (x₁ - x₂) + τ • (u₁ - u₂) := by
    rw [← hx₁, ← hx₂, smul_sub]; abel
  have hstr : lam * ‖x₁ - x₂‖ ^ 2 ≤ ⟪x₁ - x₂, u₁ - u₂⟫ :=
    (isSetStronglyMonotone_iff.1 hA_str) hu₁ hu₂
  have hip : (1 + τ * lam) * ‖x₁ - x₂‖ ^ 2 ≤ ⟪x₁ - x₂, v₁ - v₂⟫ := by
    rw [hdiff, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith
  have hcs : ⟪x₁ - x₂, v₁ - v₂⟫ ≤ ‖x₁ - x₂‖ * ‖v₁ - v₂‖ :=
    real_inner_le_norm (x₁ - x₂) (v₁ - v₂)
  have hpos : 0 < 1 + τ * lam := by nlinarith
  have hmul : (1 + τ * lam) * ‖x₁ - x₂‖ ≤ ‖v₁ - v₂‖ := by
    by_cases h0 : ‖x₁ - x₂‖ = 0
    · rw [h0, mul_zero]; exact norm_nonneg _
    · have hlt : 0 < ‖x₁ - x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  rw [← le_div_iff₀' hpos] at hmul
  simpa [div_eq_inv_mul] using hmul

/-- Elementary root perturbation estimate (Appendix A.1): if `A` is `λ`-strongly monotone,
`0 ∈ A(z)`, and `-h ∈ A(z')` (i.e., `0 ∈ A(z') + h`), then `‖z - z'‖ ≤ ‖h‖ / λ`. -/
theorem norm_sub_le_of_stronglyMonotone_perturbation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H → Set H} {lam : ℝ} (hA_str : IsSetStronglyMonotone lam A)
    (hlam : 0 < lam) {z z' h : H}
    (hz : (0 : H) ∈ A z) (hz' : -h ∈ A z') :
    ‖z - z'‖ ≤ ‖h‖ / lam := by
  have hstr : lam * ‖z - z'‖ ^ 2 ≤ ⟪z - z', (0 : H) - (-h)⟫ :=
    (isSetStronglyMonotone_iff.1 hA_str) hz hz'
  rw [zero_sub, neg_neg] at hstr
  have hcs : ⟪z - z', h⟫ ≤ ‖z - z'‖ * ‖h‖ := real_inner_le_norm (z - z') h
  have hmul : lam * ‖z - z'‖ ≤ ‖h‖ := by
    by_cases h0 : ‖z - z'‖ = 0
    · rw [h0, mul_zero]; exact norm_nonneg _
    · have hlt : 0 < ‖z - z'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  exact (le_div_iff₀' hlam).2 hmul

/-- Regularized resolvent identity (eq. (3)):
`J_{τ B_{λ, b}}(v) = J_{(τ / (1 + τ λ)) G}((v + τ b) / (1 + τ λ))`. -/
theorem resolvent_regOp_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {G : H → Set H} (hG : IsMaximalMonotone G)
    {lam τ : ℝ} (hlam : 0 ≤ lam) (hτ : 0 < τ) (b v : H) :
    resolvent (regOp G lam b) τ v =
      resolvent G (τ / (1 + τ * lam)) ((1 + τ * lam)⁻¹ • (v + τ • b)) := by
  have hpos : 0 < 1 + τ * lam := by nlinarith
  have hτ' : 0 < τ / (1 + τ * lam) := div_pos hτ hpos
  have hB : IsMaximalMonotone (regOp G lam b) := isMaximalMonotone_regOp hG hlam b
  symm
  rw [hB.eq_resolvent_iff hτ]
  rcases hG.resolvent_spec hτ' ((1 + τ * lam)⁻¹ • (v + τ • b)) with ⟨g, hg, hgx⟩
  set y := resolvent G (τ / (1 + τ * lam)) ((1 + τ * lam)⁻¹ • (v + τ • b))
  refine ⟨g + (lam • y - b), ?_, ?_⟩
  · rw [mem_regOp_iff]
    exact ⟨g, hg, rfl⟩
  · have hscale : (1 + τ * lam) • (y + (τ / (1 + τ * lam)) • g) = v + τ • b := by
      rw [hgx, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hrew : (1 + τ * lam) • (y + (τ / (1 + τ * lam)) • g) =
        y + (τ * lam) • y + τ • g := by
      rw [smul_add, add_smul, one_smul, smul_smul, mul_div_cancel₀ _ hpos.ne']
    rw [hrew] at hscale
    rw [smul_add, smul_sub, smul_smul]
    have htmp : y + (τ • g + ((τ * lam) • y - τ • b)) =
        (y + (τ * lam) • y + τ • g) - τ • b := by abel
    rw [htmp, hscale]
    abel

/-! ### Unique zeros of shifted regularized operators and displacement bounds -/

/-- The unique zero of `H̃ = F + B_{λ, b} + e`, given explicitly by
`J_{λ⁻¹ (F + e + G)}(λ⁻¹ b)` (Appendix A.1). -/
noncomputable def shiftedZero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (G : H → Set H) (lam : ℝ) (b e : H) : H :=
  resolvent (opAdd (ofFun (fun x ↦ F x + e)) G) lam⁻¹ (lam⁻¹ • b)

theorem shiftedZero_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (G : H → Set H) (lam : ℝ) (b e : H) :
    shiftedZero F G lam b e =
      resolvent (opAdd (ofFun (fun x ↦ F x + e)) G) lam⁻¹ (lam⁻¹ • b) := by
  unfold shiftedZero
  rfl

theorem shiftedZero_mem_zeroSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {F : H → H} {G : H → Set H}
    (hF_mono : IsMonotoneOperator F) (hF_cont : Continuous F) (hG : IsMaximalMonotone G)
    {lam : ℝ} (hlam : 0 < lam) (b e : H) :
    shiftedZero F G lam b e ∈ zeroSet (shiftedOp F G lam b e) := by
  have hFe_mono : IsMonotoneOperator (fun x ↦ F x + e) := by
    rw [isMonotoneOperator_iff] at hF_mono ⊢
    intro x y; simpa [add_sub_add_right_eq_sub] using hF_mono x y
  have hT : IsMaximalMonotone (opAdd (ofFun (fun x ↦ F x + e)) G) :=
    isMaximalMonotone_opAdd_ofFun_of_continuous hFe_mono (hF_cont.add continuous_const) hG
  set z := shiftedZero F G lam b e
  have hmem := hT.sub_resolvent_mem (inv_pos.2 hlam) (lam⁻¹ • b)
  rw [inv_inv, ← shiftedZero_def] at hmem
  rw [mem_opAdd_iff] at hmem
  rcases hmem with ⟨u, hu, g, hg, hug⟩
  rw [mem_ofFun_iff] at hu
  subst hu
  rw [mem_zeroSet_iff, mem_shiftedOp_iff]
  refine ⟨g, hg, ?_⟩
  have hsmul : lam • (lam⁻¹ • b - z) = b - lam • z := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  rw [hsmul] at hug
  have : F z + e + g = b - lam • z := hug
  have hgoal : F z + e + (g + (lam • z - b)) = (F z + e + g) - (b - lam • z) := by abel
  rw [hgoal, this, sub_self]

theorem eq_shiftedZero_of_mem_zeroSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {F : H → H} {G : H → Set H}
    (hF_mono : IsMonotoneOperator F) (hF_cont : Continuous F) (hG : IsMaximalMonotone G)
    {lam : ℝ} (hlam : 0 < lam) {b e z : H}
    (hz : z ∈ zeroSet (shiftedOp F G lam b e)) :
    z = shiftedZero F G lam b e := by
  have hstr := isSetStronglyMonotone_shiftedOp hF_mono hG.isSetMonotone lam b e
  have hz0 := shiftedZero_mem_zeroSet hF_mono hF_cont hG hlam b e
  rw [mem_zeroSet_iff] at hz hz0
  have hnorm : ‖z - shiftedZero F G lam b e‖ ≤ ‖(0 : H)‖ / lam := by
    refine norm_sub_le_of_stronglyMonotone_perturbation hstr hlam hz ?_
    simpa using hz0
  rw [norm_zero, zero_div] at hnorm
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hnorm)

/-- Fixed-point characterization `z = J_{τ B_{λ, b}}(z - τ (F(z) + e))`. -/
theorem shiftedZero_eq_resolvent_regOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {F : H → H} {G : H → Set H}
    (hF_mono : IsMonotoneOperator F) (hF_cont : Continuous F) (hG : IsMaximalMonotone G)
    {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (b e : H) :
    shiftedZero F G lam b e =
      resolvent (regOp G lam b) τ
        (shiftedZero F G lam b e - τ • (F (shiftedZero F G lam b e) + e)) := by
  have hB : IsMaximalMonotone (regOp G lam b) := isMaximalMonotone_regOp hG hlam.le b
  set z := shiftedZero F G lam b e
  have hz := shiftedZero_mem_zeroSet hF_mono hF_cont hG hlam b e
  rw [mem_zeroSet_iff, mem_shiftedOp_iff] at hz
  rcases hz with ⟨g, hg, hsum⟩
  rw [hB.eq_resolvent_iff hτ]
  refine ⟨g + (lam • z - b), ?_, ?_⟩
  · rw [mem_regOp_iff]; exact ⟨g, hg, rfl⟩
  · have hneg : g + (lam • z - b) = -(F z + e) := eq_neg_of_add_eq_zero_right hsum
    rw [hneg, smul_neg, ← sub_eq_add_neg]

/-- At stage `s = 0` (`e = 0`, `b = λ u₀`), `shiftedZero F G lam (lam • u₀) 0 = J_{λ⁻¹(F+G)}(u₀)`.
-/
theorem shiftedZero_init_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (G : H → Set H) {lam : ℝ} (hlam : lam ≠ 0) (u₀ : H) :
    shiftedZero F G lam (lam • u₀) 0 =
      resolvent (opAdd (ofFun F) G) lam⁻¹ u₀ := by
  rw [shiftedZero_def, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  have hfun : (fun x ↦ F x + (0 : H)) = F := by ext x; exact add_zero _
  rw [hfun]

/-- Doubling identity for regularized roots: with `b' = b + λ x`, the unique zero of
`H̃_{2λ, b', e}` equals `J_{λ⁻¹ H̃_{λ, b, e}}(x)` (Appendix B.2). -/
theorem shiftedZero_doubling {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {F : H → H} {G : H → Set H}
    (hF_mono : IsMonotoneOperator F) (hF_cont : Continuous F) (hG : IsMaximalMonotone G)
    {lam : ℝ} (hlam : 0 < lam) (b e x : H) :
    shiftedZero F G (2 * lam) (b + lam • x) e =
      resolvent (shiftedOp F G lam b e) lam⁻¹ x := by
  have hH : IsMaximalMonotone (shiftedOp F G lam b e) :=
    isMaximalMonotone_shiftedOp hF_mono hF_cont hG hlam.le b e
  set z' := shiftedZero F G (2 * lam) (b + lam • x) e
  have hz' := shiftedZero_mem_zeroSet hF_mono hF_cont hG (by positivity : 0 < 2 * lam)
    (b + lam • x) e
  rw [mem_zeroSet_iff, mem_shiftedOp_iff] at hz'
  rcases hz' with ⟨g, hg, hsum⟩
  rw [hH.eq_resolvent_iff (inv_pos.2 hlam)]
  refine ⟨F z' + e + (g + (lam • z' - b)), ?_, ?_⟩
  · rw [mem_shiftedOp_iff]; exact ⟨g, hg, rfl⟩
  · have hstep : F z' + e + (g + (lam • z' - b)) = lam • (x - z') := by
      have h2 : (2 * lam) • z' = lam • z' + lam • z' := by
        rw [two_mul, add_smul]
      rw [h2] at hsum
      rw [smul_sub]
      have hsub : (F z' + e + (g + (lam • z' - b))) - (lam • x - lam • z') =
          F z' + e + (g + (lam • z' + lam • z' - (b + lam • x))) := by abel
      exact sub_eq_zero.1 (hsub.trans hsum)
    rw [hstep, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, add_sub_cancel]

/-- Displacement nonexpansiveness: for any maximally monotone `A`, `γ > 0`, and `z ∈ zer(A)`,
`‖x - J_{γ A}(x)‖ ≤ ‖x - z‖` (Appendix B.2). -/
theorem norm_sub_resolvent_le_of_mem_zeroSet {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ)
    {z : H} (hz : z ∈ zeroSet A) (x : H) :
    ‖x - resolvent A γ x‖ ≤ ‖x - z‖ := by
  have hfirm : IsFirmlyNonexpansive (resolvent A γ) := hA.isFirmlyNonexpansive_resolvent hγ
  have hsub_firm : IsFirmlyNonexpansive (fun u ↦ u - resolvent A γ u) :=
    isFirmlyNonexpansive_sub_id_iff.2 hfirm
  have hlip : LipschitzWith 1 (fun u ↦ u - resolvent A γ u) := hsub_firm.lipschitzWith_one
  have hfix : resolvent A γ z = z := (hA.isFixedPt_resolvent_iff hγ).2 hz
  have hdist := hlip.dist_le_mul x z
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, hfix, sub_self, sub_zero] at hdist
  exact hdist

/-! ### Observable forward--backward residual (Section 2.2) -/

/-- Forward--backward residual control (Section 2.2): for any `g ∈ G(u)` and `η > 0`,
`‖P_η(u)‖ ≤ ‖F(u) + g‖`. -/
theorem norm_fbResidual_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {F : H → H} {G : H → Set H} (hG : IsMaximalMonotone G)
    {η : ℝ} (hη : 0 < η) {u g : H} (hg : g ∈ G u) :
    ‖fbResidual F G η u‖ ≤ ‖F u + g‖ := by
  have hfix : u = resolvent G η (u + η • g) := by
    rw [hG.eq_resolvent_iff hη]
    exact ⟨g, hg, rfl⟩
  have hlip : LipschitzWith 1 (resolvent G η) :=
    (hG.isFirmlyNonexpansive_resolvent hη).lipschitzWith_one
  have hdist := hlip.dist_le_mul (u + η • g) (u - η • F u)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hdist
  rw [← hfix] at hdist
  have hdiff : (u + η • g) - (u - η • F u) = η • (F u + g) := by
    rw [smul_add]; abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg hη.le] at hdist
  rw [fbResidual_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη.le)]
  have hmul := mul_le_mul_of_nonneg_left hdist (inv_nonneg.2 hη.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] at hmul

/-! ### Offset invariance under zero-sum component shifts (Section 3.4) -/

theorem meanOp_add_const_of_sum_eq_zero {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : Fin n → EuclideanSpace ℝ (Fin d)) (hc : ∑ i : Fin n, c i = 0) :
    meanOp (fun i x ↦ F i x + c i) = meanOp F := by
  ext x
  simp only [meanOp_apply, Finset.sum_add_distrib, hc, add_zero]

theorem isMeanSquareLipschitz_add_const_iff {n d : ℕ} (L : ℝ)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsMeanSquareLipschitz L (fun i x ↦ F i x + c i) ↔ IsMeanSquareLipschitz L F := by
  simp [isMeanSquareLipschitz_iff, add_sub_add_right_eq_sub]

end

end Papers.arxiv_2610_05038
