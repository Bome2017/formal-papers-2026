module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "On the
   integro-differential equation arising in the ruin problem for annuity payment models",
   arXiv:2601.01447v1, https://arxiv.org/abs/2601.01447v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01447.IteratedRenewal
public import Papers.arxiv_2601_01447.RuinProbability

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Pathwise Jump-Chain Decomposition and Temporal Ruin Avoidance

Formalization of the pathwise evaluation of $G(X^u_{T \wedge \tau^u})$ on finite atomic jump
configurations and Lebesgue almost-everywhere avoidance of diffusion ruin times at jump epochs
(Section 3, Lemma 4, lines 366–375) for Platon Promyslov's *"On the integro-differential equation
arising in the ruin problem for annuity payment models"* (`arXiv:2601.01447`).

## Main declarations

* `Papers.arxiv_2601_01447.jumpChainMeasure`: atomic point measure
  $\sum_{(t_i, y_i)} \delta_{(t_i, y_i)}$.
* `Papers.arxiv_2601_01447.IsStrictJumpChain`: strict temporal ordering and positive jump sizes
  on $(s_0, T]$.
* `Papers.arxiv_2601_01447.evalJumpChain`: recursive jump-by-jump evaluation of $G$ along a
  strict jump chain.
* `Papers.arxiv_2601_01447.ae_chainAvoidsHitting`: Lebesgue almost-everywhere avoidance of
  diffusion ruin times at jump epochs.
* `Papers.arxiv_2601_01447.survivalCandidate_stopped_reserveProcess_jumpChain_eq`: pathwise
  equality of $G(X^u_{T \wedge \tau^u})$ on a finite atomic jump measure with `evalJumpChain`.

## Source correspondence

* Section 3 (Lemma 4, lines 366–375): `jumpChainMeasure`, `IsStrictJumpChain`, `evalJumpChain`,
  `ae_chainAvoidsHitting`, `survivalCandidate_stopped_reserveProcess_jumpChain_eq`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01447

section FiniteJumpExpansion

variable {Ω : Type*}

/-! ### 1. Atomic Jump-Chain Measure and Shifted Reserve Process -/

/-- Atomic point measure $\sum_{(t_i, y_i) \in \mathrm{jumps}} \delta_{(t_i, y_i)}$. -/
def jumpChainMeasure : List (ℝ≥0 × ℝ) → Measure (ℝ≥0 × ℝ)
  | [] => 0
  | q :: rest => Measure.dirac q + jumpChainMeasure rest

theorem jumpChainMeasure_nil : jumpChainMeasure [] = 0 := rfl

theorem jumpChainMeasure_cons (q : ℝ≥0 × ℝ) (rest : List (ℝ≥0 × ℝ)) :
    jumpChainMeasure (q :: rest) = Measure.dirac q + jumpChainMeasure rest := rfl

theorem jumpChainMeasure_perm {l₁ l₂ : List (ℝ≥0 × ℝ)} (h : l₁.Perm l₂) :
    jumpChainMeasure l₁ = jumpChainMeasure l₂ := by
  induction h with
  | nil => rfl
  | cons q _ ih => simp [jumpChainMeasure_cons, ih]
  | swap q₁ q₂ l =>
    simp only [jumpChainMeasure_cons]
    ac_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem jumpChainMeasure_ofFn {n : ℕ} (t : Fin n → ℝ≥0) (y : Fin n → ℝ) :
    jumpChainMeasure (List.ofFn fun i : Fin n ↦ (t i, y i)) =
      ∑ i : Fin n, Measure.dirac (t i, y i) := by
  induction n with
  | zero => simp [jumpChainMeasure_nil]
  | succ n ih =>
    rw [List.ofFn_succ, jumpChainMeasure_cons, Fin.sum_univ_succ, ih]

instance instIsFiniteMeasure_jumpChainMeasure (jumps : List (ℝ≥0 × ℝ)) :
    IsFiniteMeasure (jumpChainMeasure jumps) := by
  induction jumps with
  | nil => dsimp [jumpChainMeasure]; infer_instance
  | cons q rest ih => dsimp [jumpChainMeasure]; infer_instance

/-- Strict temporal ordering
$s_0 < r_1 < \dots < r_k \le T$ with positive jump sizes $y_i > 0$. -/
def IsStrictJumpChain (s₀ T : ℝ≥0) : List (ℝ≥0 × ℝ) → Prop
  | [] => s₀ ≤ T
  | (r, y) :: rest => s₀ < r ∧ 0 < y ∧ IsStrictJumpChain r T rest

theorem IsStrictJumpChain.le_end {s₀ T : ℝ≥0} {jumps : List (ℝ≥0 × ℝ)}
    (h : IsStrictJumpChain s₀ T jumps) : s₀ ≤ T := by
  induction jumps generalizing s₀ with
  | nil => exact h
  | cons q rest ih => exact h.1.le.trans (ih h.2.2)

theorem IsStrictJumpChain.forall_mem {s₀ T : ℝ≥0} {jumps : List (ℝ≥0 × ℝ)}
    (h : IsStrictJumpChain s₀ T jumps) :
    ∀ q ∈ jumps, s₀ < q.1 ∧ q.1 ≤ T ∧ 0 < q.2 := by
  induction jumps generalizing s₀ with
  | nil => intro _ hq; cases hq
  | cons q₀ rest ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact ⟨h.1, h.2.2.le_end, h.2.1⟩
    · obtain ⟨h1, h2, h3⟩ := ih h.2.2 q hmem
      exact ⟨h.1.trans h1, h2, h3⟩

theorem IsStrictJumpChain.shift {r T : ℝ≥0} {rest : List (ℝ≥0 × ℝ)}
    (h : IsStrictJumpChain r T rest) :
    IsStrictJumpChain 0 (T - r) (rest.map fun q ↦ (q.1 - r, q.2)) := by
  suffices ∀ (s : ℝ≥0) (l : List (ℝ≥0 × ℝ)), r ≤ s → IsStrictJumpChain s T l →
      IsStrictJumpChain (s - r) (T - r) (l.map fun q ↦ (q.1 - r, q.2)) by
    simpa using this r rest le_rfl h
  intro s l hrs hl
  induction l generalizing s with
  | nil => exact tsub_le_tsub_right hl r
  | cons q l' ih =>
    rcases q with ⟨r', y'⟩
    refine ⟨tsub_lt_tsub_right_of_le hrs hl.1, hl.2.1, ih r' (hrs.trans hl.1.le) hl.2.2⟩

/-- Shifted capital reserve process starting at $(s_0, x_0)$
with deterministic jump list `jumps`. -/
def shiftedJumpReserve (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (s₀ : ℝ≥0) (x₀ : ℝ)
    (jumps : List (ℝ≥0 × ℝ)) (v : ℝ≥0) (ω : Ω) : ℝ :=
  shiftedReserveHat p W s₀ x₀ v ω +
    discountBase p W v ω *
      ∫ q in (Ioc s₀ v ×ˢ (univ : Set ℝ)),
        (discountBase p W q.1 ω)⁻¹ * q.2 ∂(jumpChainMeasure jumps)

theorem shiftedJumpReserve_zero_left (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (u : ℝ)
    (jumps : List (ℝ≥0 × ℝ)) (v : ℝ≥0) {ω : Ω} (h0 : W 0 ω = 0) :
    shiftedJumpReserve p W 0 u jumps v ω =
      reserveProcess p W (fun _ ↦ jumpChainMeasure jumps) u v ω := by
  rw [shiftedJumpReserve, shiftedReserveHat_zero_left p W u v h0,
    reserveProcess_eq_reserveHat_add]

theorem shiftedJumpReserve_nil (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (s₀ : ℝ≥0) (x₀ : ℝ)
    (v : ℝ≥0) (ω : Ω) :
    shiftedJumpReserve p W s₀ x₀ [] v ω = shiftedReserveHat p W s₀ x₀ v ω := by
  simp [shiftedJumpReserve, jumpChainMeasure_nil]

theorem shiftedJumpReserve_of_le (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) {s₀ v : ℝ≥0} (x₀ : ℝ)
    (jumps : List (ℝ≥0 × ℝ)) (hvs : v ≤ s₀) (ω : Ω) :
    shiftedJumpReserve p W s₀ x₀ jumps v ω = x₀ := by
  have hIoc : Ioc s₀ v = ∅ := Ioc_eq_empty (not_lt.mpr hvs)
  simp [shiftedJumpReserve, shiftedReserveHat_of_le p W x₀ hvs ω, hIoc]

private lemma jumpChainMeasure_Ioc_eq_zero_of_lt {s₀ r v : ℝ≥0} {jumps : List (ℝ≥0 × ℝ)}
    (hall : ∀ q ∈ jumps, r ≤ q.1) (hvr : v < r) :
    jumpChainMeasure jumps (Ioc s₀ v ×ˢ (univ : Set ℝ)) = 0 := by
  induction jumps with
  | nil => simp [jumpChainMeasure_nil]
  | cons q rest ih =>
    rw [jumpChainMeasure_cons, add_apply,
      Measure.dirac_apply' _ (measurableSet_Ioc.prod MeasurableSet.univ),
      ih fun q' hq' ↦ hall q' (List.mem_cons_of_mem _ hq'), add_zero]
    have hnot : q ∉ Ioc s₀ v ×ˢ (univ : Set ℝ) := by
      rintro ⟨⟨_, hqv⟩, _⟩
      exact hvr.not_ge ((hall q List.mem_cons_self).trans hqv)
    simp [hnot]

private lemma jumpChainMeasure_Ioc_eq_zero_of_gt {s₀ v : ℝ≥0} {jumps : List (ℝ≥0 × ℝ)}
    (hall : ∀ q ∈ jumps, v < q.1) :
    jumpChainMeasure jumps (Ioc s₀ v ×ˢ (univ : Set ℝ)) = 0 := by
  induction jumps with
  | nil => simp [jumpChainMeasure_nil]
  | cons q rest ih =>
    rw [jumpChainMeasure_cons, add_apply,
      Measure.dirac_apply' _ (measurableSet_Ioc.prod MeasurableSet.univ),
      ih fun q' hq' ↦ hall q' (List.mem_cons_of_mem _ hq'), add_zero]
    have hnot : q ∉ Ioc s₀ v ×ˢ (univ : Set ℝ) := by
      rintro ⟨⟨_, hqv⟩, _⟩
      exact (hall q List.mem_cons_self).not_ge hqv
    simp [hnot]

private lemma restrict_dirac_of_mem {α : Type*} [MeasurableSpace α]
    (x : α) {S : Set α} (hS : MeasurableSet S) (hx : x ∈ S) :
    (Measure.dirac x).restrict S = Measure.dirac x := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.restrict_apply hA, Measure.dirac_apply' _ (hA.inter hS), Measure.dirac_apply' _ hA]
  by_cases hxA : x ∈ A <;> simp [hx, hxA]

private lemma restrict_dirac_of_notMem {α : Type*} [MeasurableSpace α]
    (x : α) {S : Set α} (hS : MeasurableSet S) (hx : x ∉ S) :
    (Measure.dirac x).restrict S = 0 := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.restrict_apply hA, Measure.dirac_apply' _ (hA.inter hS)]
  simp [hx]

private lemma integrable_restrict_jumpChainMeasure (jumps : List (ℝ≥0 × ℝ))
    {S : Set (ℝ≥0 × ℝ)} (hS : MeasurableSet S) (f : ℝ≥0 × ℝ → ℝ) :
    Integrable f ((jumpChainMeasure jumps).restrict S) := by
  induction jumps with
  | nil =>
    rw [jumpChainMeasure_nil, Measure.restrict_zero]
    exact integrable_zero_measure
  | cons q rest ih =>
    rw [jumpChainMeasure_cons, Measure.restrict_add]
    refine Integrable.add_measure ?_ ih
    by_cases hq : q ∈ S
    · rw [restrict_dirac_of_mem q hS hq]
      exact integrable_dirac (lt_top_iff_ne_top.mpr eNorm_ne_top)
    · rw [restrict_dirac_of_notMem q hS hq]
      exact integrable_zero_measure

theorem shiftedJumpReserve_cons_of_lt (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) {s₀ T r v : ℝ≥0}
    {x₀ y : ℝ} {rest : List (ℝ≥0 × ℝ)}
    (hchain : IsStrictJumpChain s₀ T ((r, y) :: rest)) (hvr : v < r) (ω : Ω) :
    shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest) v ω = shiftedReserveHat p W s₀ x₀ v ω := by
  have hall : ∀ q ∈ (r, y) :: rest, r ≤ q.1 := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact le_rfl
    · exact (hchain.2.2.forall_mem q hmem).1.le
  rw [shiftedJumpReserve,
    Measure.restrict_eq_zero.mpr (jumpChainMeasure_Ioc_eq_zero_of_lt hall hvr),
    integral_zero_measure, mul_zero, add_zero]

theorem shiftedJumpReserve_cons_of_ge (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ} {s₀ T r v : ℝ≥0}
    {x₀ y : ℝ} {rest : List (ℝ≥0 × ℝ)}
    (hchain : IsStrictJumpChain s₀ T ((r, y) :: rest)) (hrv : r ≤ v) {ω : Ω}
    (hW : Continuous (fun t ↦ W t ω)) :
    shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest) v ω =
      shiftedJumpReserve p W r (shiftedReserveHat p W s₀ x₀ r ω + y) rest v ω := by
  have hsr : s₀ < r := hchain.1
  have hsv : s₀ ≤ v := hsr.le.trans hrv
  have hZr : discountBase p W r ω ≠ 0 := discountBase_ne_zero p W r ω
  have hZs₀ : discountBase p W s₀ ω ≠ 0 := discountBase_ne_zero p W s₀ ω
  have hhat_semigroup :
      shiftedReserveHat p W s₀ x₀ v ω + (discountBase p W v ω / discountBase p W r ω) * y =
        shiftedReserveHat p W r (shiftedReserveHat p W s₀ x₀ r ω + y) v ω := by
    rw [shiftedReserveHat_of_ge p W x₀ hsv ω, shiftedReserveHat_of_ge p W x₀ hsr.le ω,
      shiftedReserveHat_of_ge p W _ hrv ω]
    have hsp := integral_Ioc_split_nnreal hrv (integrableOn_inv_discountBase p hW v)
    have hsp0 := integral_Ioc_split_nnreal hsr.le (integrableOn_inv_discountBase p hW r)
    have hsp1 := integral_Ioc_split_nnreal hsv (integrableOn_inv_discountBase p hW v)
    have hdiv_s₀_v : (∫ u in Ioc s₀ v, (discountBase p W u ω / discountBase p W s₀ ω)⁻¹
        ∂nnvolume) = discountBase p W s₀ ω *
          ∫ u in Ioc s₀ v, (discountBase p W u ω)⁻¹ ∂nnvolume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      field_simp [hZs₀, discountBase_ne_zero p W u ω]
    have hdiv_s₀_r : (∫ u in Ioc s₀ r, (discountBase p W u ω / discountBase p W s₀ ω)⁻¹
        ∂nnvolume) = discountBase p W s₀ ω *
          ∫ u in Ioc s₀ r, (discountBase p W u ω)⁻¹ ∂nnvolume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      field_simp [hZs₀, discountBase_ne_zero p W u ω]
    have hdiv_r_v : (∫ u in Ioc r v, (discountBase p W u ω / discountBase p W r ω)⁻¹
        ∂nnvolume) = discountBase p W r ω *
          ∫ u in Ioc r v, (discountBase p W u ω)⁻¹ ∂nnvolume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      field_simp [hZr, discountBase_ne_zero p W u ω]
    rw [hdiv_s₀_v, hdiv_s₀_r, hdiv_r_v]
    have hIoc_sv : (∫ u in Ioc s₀ v, (discountBase p W u ω)⁻¹ ∂nnvolume) =
        (∫ u in Ioc s₀ r, (discountBase p W u ω)⁻¹ ∂nnvolume) +
          ∫ u in Ioc r v, (discountBase p W u ω)⁻¹ ∂nnvolume := by linarith
    rw [hIoc_sv]
    field_simp [hZs₀, hZr]
    ring
  have hB_split : Ioc s₀ v ×ˢ (univ : Set ℝ) =
      (Ioc s₀ r ×ˢ (univ : Set ℝ)) ∪ (Ioc r v ×ˢ (univ : Set ℝ)) := by
    rw [← union_prod, @Ioc_union_Ioc_eq_Ioc ℝ≥0 _ s₀ r v hsr.le hrv]
  have hB_disj : Disjoint (Ioc s₀ r ×ˢ (univ : Set ℝ)) (Ioc r v ×ˢ (univ : Set ℝ)) :=
    Set.disjoint_prod.mpr (Or.inl (Ioc_disjoint_Ioc_of_le le_rfl))
  have hrest_sr : jumpChainMeasure rest (Ioc s₀ r ×ˢ (univ : Set ℝ)) = 0 :=
    jumpChainMeasure_Ioc_eq_zero_of_gt fun q hq ↦ (hchain.2.2.forall_mem q hq).1
  have hdirac_rv : Measure.dirac (r, y) (Ioc r v ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_Ioc.prod MeasurableSet.univ)]
    simp
  have hdirac_sr : (Measure.dirac (r, y)).restrict (Ioc s₀ r ×ˢ (univ : Set ℝ)) =
      Measure.dirac (r, y) :=
    restrict_dirac_of_mem (r, y) (measurableSet_Ioc.prod MeasurableSet.univ)
      ⟨⟨hsr, le_rfl⟩, mem_univ _⟩
  have hres_eq : (jumpChainMeasure ((r, y) :: rest)).restrict (Ioc s₀ v ×ˢ (univ : Set ℝ)) =
      Measure.dirac (r, y) +
        (jumpChainMeasure rest).restrict (Ioc r v ×ˢ (univ : Set ℝ)) := by
    rw [jumpChainMeasure_cons, Measure.restrict_add, hB_split,
      Measure.restrict_union hB_disj (measurableSet_Ioc.prod MeasurableSet.univ),
      Measure.restrict_union hB_disj (measurableSet_Ioc.prod MeasurableSet.univ),
      hdirac_sr, Measure.restrict_eq_zero.mpr hdirac_rv, add_zero,
      Measure.restrict_eq_zero.mpr hrest_sr, zero_add]
  have hint_eq : (∫ q in (Ioc s₀ v ×ˢ (univ : Set ℝ)),
        (discountBase p W q.1 ω)⁻¹ * q.2 ∂(jumpChainMeasure ((r, y) :: rest))) =
      (discountBase p W r ω)⁻¹ * y +
        ∫ q in (Ioc r v ×ˢ (univ : Set ℝ)),
          (discountBase p W q.1 ω)⁻¹ * q.2 ∂(jumpChainMeasure rest) := by
    rw [hres_eq, integral_add_measure
      (integrable_dirac (lt_top_iff_ne_top.mpr eNorm_ne_top))
      (integrable_restrict_jumpChainMeasure rest (measurableSet_Ioc.prod MeasurableSet.univ) _),
      integral_dirac]
  rw [shiftedJumpReserve, shiftedJumpReserve, hint_eq]
  calc shiftedReserveHat p W s₀ x₀ v ω +
        discountBase p W v ω *
          ((discountBase p W r ω)⁻¹ * y +
            ∫ q in (Ioc r v ×ˢ (univ : Set ℝ)),
              (discountBase p W q.1 ω)⁻¹ * q.2 ∂(jumpChainMeasure rest))
      = (shiftedReserveHat p W s₀ x₀ v ω +
          (discountBase p W v ω / discountBase p W r ω) * y) +
          discountBase p W v ω *
            ∫ q in (Ioc r v ×ˢ (univ : Set ℝ)),
              (discountBase p W q.1 ω)⁻¹ * q.2 ∂(jumpChainMeasure rest) := by
          rw [div_eq_mul_inv]; ring
    _ = _ := by rw [hhat_semigroup]

/-! ### 2. Recursive Jump-Chain Evaluation and Pathwise Equivalence -/

/-- Recursive evaluation of the candidate survival function $G$ along a finite jump chain. -/
def evalJumpChain {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    ℝ≥0 → ℝ → List (ℝ≥0 × ℝ) → Ω → ℝ
  | s₀, x₀, [], ω =>
      survivalCandidate p hp hν hγ hu₀
        (stoppedProcess (shiftedReserveHat p W s₀ x₀)
          (stoppedDiffRuinTime p W s₀ x₀) T ω)
  | s₀, x₀, (r, y) :: rest, ω =>
      if (r : WithTop ℝ≥0) < stoppedDiffRuinTime p W s₀ x₀ ω then
        evalJumpChain hp hν hγ hu₀ W T r (shiftedReserveHat p W s₀ x₀ r ω + y) rest ω
      else 0

/-- Non-coincidence condition ensuring jump epochs do not hit diffusion ruin times on `ω`. -/
def ChainAvoidsHitting (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) :
    ℝ≥0 → ℝ → List (ℝ≥0 × ℝ) → Ω → Prop
  | _, _, [], _ => True
  | s₀, x₀, (r, y) :: rest, ω =>
      (r : WithTop ℝ≥0) ≠ stoppedDiffRuinTime p W s₀ x₀ ω ∧
        ChainAvoidsHitting p W r (shiftedReserveHat p W s₀ x₀ r ω + y) rest ω

private lemma continuous_shiftedReserveHat_path (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW : Continuous (fun t ↦ W t ω)) :
    Continuous (fun q : (ℝ≥0 × ℝ≥0) × ℝ ↦ shiftedReserveHat p W q.1.1 q.2 q.1.2 ω) := by
  have hZ_cont : Continuous (fun t ↦ discountBase p W t ω) := continuous_discountBase p hW
  have hI_cont : Continuous (fun t ↦ ∫ u in Ioc 0 t, (discountBase p W u ω)⁻¹ ∂nnvolume) :=
    continuous_integral_Ioc_of_forall_integrable (integrableOn_inv_discountBase p hW)
  have h1 : Continuous (fun q : (ℝ≥0 × ℝ≥0) × ℝ ↦ q.2) := continuous_snd
  have h2 : Continuous (fun q : (ℝ≥0 × ℝ≥0) × ℝ ↦
      (discountBase p W q.1.2 ω / discountBase p W q.1.1 ω) *
        (q.2 - p.c * discountBase p W q.1.1 ω *
          ((∫ u in Ioc 0 q.1.2, (discountBase p W u ω)⁻¹ ∂nnvolume) -
            ∫ u in Ioc 0 q.1.1, (discountBase p W u ω)⁻¹ ∂nnvolume))) := by
    refine ((hZ_cont.comp (continuous_snd.comp continuous_fst)).div
      (hZ_cont.comp (continuous_fst.comp continuous_fst))
      (fun q ↦ discountBase_ne_zero p W q.1.1 ω)).mul ?_
    refine continuous_snd.sub ((continuous_const.mul
      (hZ_cont.comp (continuous_fst.comp continuous_fst))).mul ?_)
    exact (hI_cont.comp (continuous_snd.comp continuous_fst)).sub
      (hI_cont.comp (continuous_fst.comp continuous_fst))
  have heq : (fun q : (ℝ≥0 × ℝ≥0) × ℝ ↦ shiftedReserveHat p W q.1.1 q.2 q.1.2 ω) =
      fun q ↦ if q.1.2 ≤ q.1.1 then q.2
        else (discountBase p W q.1.2 ω / discountBase p W q.1.1 ω) *
          (q.2 - p.c * discountBase p W q.1.1 ω *
            ((∫ u in Ioc 0 q.1.2, (discountBase p W u ω)⁻¹ ∂nnvolume) -
              ∫ u in Ioc 0 q.1.1, (discountBase p W u ω)⁻¹ ∂nnvolume)) := by
    ext ⟨⟨s₀, r⟩, x⟩
    split_ifs with hrs
    · exact shiftedReserveHat_of_le p W x hrs ω
    · rw [shiftedReserveHat_of_ge p W x (le_of_not_ge hrs) ω]
      have hZs₀ : discountBase p W s₀ ω ≠ 0 := discountBase_ne_zero p W s₀ ω
      have h1' : (∫ u in Ioc s₀ r, (discountBase p W u ω / discountBase p W s₀ ω)⁻¹
          ∂nnvolume) = discountBase p W s₀ ω *
            ∫ u in Ioc s₀ r, (discountBase p W u ω)⁻¹ ∂nnvolume := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        field_simp [hZs₀, discountBase_ne_zero p W u ω]
      rw [h1', ← eq_sub_of_add_eq'
        (integral_Ioc_split_nnreal (le_of_not_ge hrs) (integrableOn_inv_discountBase p hW r)).symm]
      ring
  rw [heq]
  refine Continuous.if_le h1 h2 (continuous_snd.comp continuous_fst)
    (continuous_fst.comp continuous_fst) fun q hqr ↦ ?_
  have hs₀r : q.1.1 = q.1.2 := hqr.symm
  simp [hs₀r]

private lemma measurableSet_le_and_lt_stoppedDiffRuinTime_path (p : AnnuityParams)
    {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hW : Continuous (fun t ↦ W t ω)) :
    MeasurableSet {q : (ℝ≥0 × ℝ≥0) × ℝ |
      q.1.1 ≤ q.1.2 ∧ (q.1.2 : WithTop ℝ≥0) < stoppedDiffRuinTime p W q.1.1 q.2 ω} := by
  have hY_meas := (continuous_shiftedReserveHat_path p hW).measurable
  have hiff (s₀ r : ℝ≥0) (x : ℝ) :
      s₀ ≤ r ∧ (r : WithTop ℝ≥0) < stoppedDiffRuinTime p W s₀ x ω ↔
        ∃ n : ℕ, s₀ ≤ r ∧
          (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p W s₀ x s₀ ω ∧
          (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p W s₀ x r ω ∧
          ∀ q : ℚ≥0, s₀ ≤ (q : ℝ≥0) → (q : ℝ≥0) ≤ r →
            (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p W s₀ x (q : ℝ≥0) ω := by
    have hcont : Continuous (fun v ↦ shiftedReserveHat p W s₀ x v ω) :=
      continuous_shiftedReserveHat p s₀ x hW
    constructor
    · rintro ⟨hsr, hlt⟩
      have hpos : ∀ v ∈ Icc s₀ r, 0 < shiftedReserveHat p W s₀ x v ω := by
        intro v hv
        by_contra hvle; push Not at hvle
        exact hlt.not_ge ((hittingAfter_le_of_mem hv.1 hvle).trans (WithTop.coe_le_coe.mpr hv.2))
      obtain ⟨v_min, hv_mem, hv_min⟩ :=
        isCompact_Icc.exists_isMinOn ⟨s₀, left_mem_Icc.mpr hsr⟩ hcont.continuousOn
      have hmin_pos : 0 < shiftedReserveHat p W s₀ x v_min ω := hpos v_min hv_mem
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / shiftedReserveHat p W s₀ x v_min ω)
      have hle_v : 1 / ((n : ℝ) + 1) ≤ shiftedReserveHat p W s₀ x v_min ω := by
        rw [div_le_iff₀ (by positivity)]
        have hn' := (div_lt_iff₀ hmin_pos).mp hn
        nlinarith
      exact ⟨n, hsr, hle_v.trans (hv_min (left_mem_Icc.mpr hsr)),
        hle_v.trans (hv_min (right_mem_Icc.mpr hsr)),
        fun q hsq hqr ↦ hle_v.trans (hv_min ⟨hsq, hqr⟩)⟩
    · rintro ⟨n, hsr, hs0, hr0, hrat⟩
      refine ⟨hsr, ?_⟩
      by_contra hle; push Not at hle
      obtain ⟨v₀, hv₀_eq, hv₀_ge, hv₀_mem⟩ :=
        isClosed_Iic.exists_hittingAfter_eq hcont
          (ne_top_of_lt (hle.trans_lt (WithTop.coe_lt_top r)))
      have hv₀_le_r : v₀ ≤ r := WithTop.coe_le_coe.mp (hv₀_eq.symm.trans_le hle)
      have hc_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hv₀_lt_c : shiftedReserveHat p W s₀ x v₀ ω < 1 / ((n : ℝ) + 1) :=
        lt_of_le_of_lt hv₀_mem hc_pos
      have hv₀_ne_s₀ : v₀ ≠ s₀ := fun heq ↦ hv₀_lt_c.not_ge (heq ▸ hs0)
      have hv₀_ne_r : v₀ ≠ r := fun heq ↦ hv₀_lt_c.not_ge (heq ▸ hr0)
      have hs₀_lt_v₀ : s₀ < v₀ := lt_of_le_of_ne hv₀_ge hv₀_ne_s₀.symm
      have hv₀_lt_r : v₀ < r := lt_of_le_of_ne hv₀_le_r hv₀_ne_r
      let U : Set ℝ≥0 := {v | shiftedReserveHat p W s₀ x v ω < 1 / ((n : ℝ) + 1)} ∩ Ioo s₀ r
      have hU_open : IsOpen U := (isOpen_lt hcont continuous_const).inter isOpen_Ioo
      obtain ⟨δ, _, hball⟩ := Metric.isOpen_iff.mp hU_open v₀ ⟨hv₀_lt_c, hs₀_lt_v₀, hv₀_lt_r⟩
      let b : ℝ≥0 := min r (v₀ + Real.toNNReal (δ / 2))
      have hv₀_lt_b : v₀ < b := lt_min hv₀_lt_r
        (lt_add_of_pos_right v₀ (Real.toNNReal_pos.mpr (by positivity)))
      obtain ⟨q, hq_btwn⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hv₀_lt_b)
      have hq_nn : 0 ≤ q := by exact_mod_cast (NNReal.coe_nonneg v₀).trans hq_btwn.1.le
      let q₀ : ℚ≥0 := ⟨q, hq_nn⟩
      have hv₀_lt_q₀ : v₀ < (q₀ : ℝ≥0) := NNReal.coe_lt_coe.mp hq_btwn.1
      have hq₀_lt_b : (q₀ : ℝ≥0) < b := NNReal.coe_lt_coe.mp hq_btwn.2
      have hq₀_mem_ball : (q₀ : ℝ≥0) ∈ Metric.ball v₀ δ := by
        rw [Metric.mem_ball, NNReal.dist_eq,
          abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hv₀_lt_q₀))]
        have h1 : ((q₀ : ℝ≥0) : ℝ) < (v₀ : ℝ) + δ / 2 := by
          have hb2 : (b : ℝ) ≤ (v₀ : ℝ) + δ / 2 := by
            have := NNReal.coe_le_coe.mpr (min_le_right r (v₀ + Real.toNNReal (δ / 2)))
            rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)] at this
            exact this
          exact (NNReal.coe_lt_coe.mpr hq₀_lt_b).trans_le hb2
        linarith
      have hq₀_U := hball hq₀_mem_ball
      exact hq₀_U.1.not_ge (hrat q₀ hq₀_U.2.1.le hq₀_U.2.2.le)
  have heq : {q : (ℝ≥0 × ℝ≥0) × ℝ |
      q.1.1 ≤ q.1.2 ∧ (q.1.2 : WithTop ℝ≥0) < stoppedDiffRuinTime p W q.1.1 q.2 ω} =
      ⋃ n : ℕ, {q : (ℝ≥0 × ℝ≥0) × ℝ | q.1.1 ≤ q.1.2} ∩
        {q | (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p W q.1.1 q.2 q.1.1 ω} ∩
        {q | (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p W q.1.1 q.2 q.1.2 ω} ∩
        ⋂ r : ℚ≥0, ({q : (ℝ≥0 × ℝ≥0) × ℝ | q.1.1 ≤ (r : ℝ≥0) ∧ (r : ℝ≥0) ≤ q.1.2}ᶜ ∪
          {q | (1 : ℝ) / ((n : ℝ) + 1) ≤ shiftedReserveHat p W q.1.1 q.2 (r : ℝ≥0) ω}) := by
    ext ⟨⟨s₀, r⟩, x⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    rw [hiff]
    refine exists_congr fun n ↦ ?_
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, fun q ↦ by
        by_cases hq : s₀ ≤ (q : ℝ≥0) ∧ (q : ℝ≥0) ≤ r
        · exact Or.inr (h4 q hq.1 hq.2)
        · exact Or.inl hq⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨h1, h2, h3, fun q hq1 hq2 ↦ ?_⟩
      rcases h4 q with hnot | hle
      · exact absurd ⟨hq1, hq2⟩ hnot
      · exact hle
  rw [heq]
  have : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
  refine MeasurableSet.iUnion fun n ↦ ?_
  refine (((measurableSet_le
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)).inter
    (measurableSet_le measurable_const (hY_meas.comp
      (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)))).inter
    (measurableSet_le measurable_const hY_meas)).inter
    (MeasurableSet.iInter fun r ↦ ?_)
  refine (((measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter
    (measurableSet_le measurable_const (measurable_snd.comp measurable_fst))).compl).union
    (measurableSet_le measurable_const (hY_meas.comp
      (((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd)))

private lemma measurableSet_le_and_ne_stoppedDiffRuinTime_path (p : AnnuityParams)
    {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hW : Continuous (fun t ↦ W t ω)) :
    MeasurableSet {q : (ℝ≥0 × ℝ≥0) × ℝ |
      q.1.1 ≤ q.1.2 ∧ (q.1.2 : WithTop ℝ≥0) ≠ stoppedDiffRuinTime p W q.1.1 q.2 ω} := by
  let S_lt := {q : (ℝ≥0 × ℝ≥0) × ℝ |
    q.1.1 ≤ q.1.2 ∧ (q.1.2 : WithTop ℝ≥0) < stoppedDiffRuinTime p W q.1.1 q.2 ω}
  have hS_lt : MeasurableSet S_lt := measurableSet_le_and_lt_stoppedDiffRuinTime_path p hW
  have hiff (s₀ r : ℝ≥0) (x : ℝ) (hsr : s₀ ≤ r) :
      (r : WithTop ℝ≥0) = stoppedDiffRuinTime p W s₀ x ω ↔
        ((s₀, r), x) ∉ S_lt ∧
          ∀ q : ℚ≥0, s₀ ≤ (q : ℝ≥0) → (q : ℝ≥0) < r → ((s₀, (q : ℝ≥0)), x) ∈ S_lt := by
    constructor
    · intro heq
      refine ⟨fun hmem ↦ (heq ▸ hmem.2).false, fun q hsq hqr ↦ ⟨hsq, ?_⟩⟩
      rw [← heq]; exact WithTop.coe_lt_coe.mpr hqr
    · rintro ⟨hnot, hrat⟩
      have hle : stoppedDiffRuinTime p W s₀ x ω ≤ (r : WithTop ℝ≥0) :=
        le_of_not_gt fun hgt ↦ hnot ⟨hsr, hgt⟩
      have hge : (r : WithTop ℝ≥0) ≤ stoppedDiffRuinTime p W s₀ x ω := by
        by_contra hlt; push Not at hlt
        cases hτ : stoppedDiffRuinTime p W s₀ x ω with
        | top => exact absurd (hτ ▸ hlt) (not_lt_of_gt (WithTop.coe_lt_top r))
        | coe u =>
          rw [hτ, WithTop.coe_lt_coe] at hlt
          have hsu : s₀ ≤ u := WithTop.coe_le_coe.mp (hτ ▸ stoppedDiffRuinTime_ge p W s₀ x ω)
          obtain ⟨q, hq_btwn⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hlt)
          have hq_nn : 0 ≤ q := by exact_mod_cast (NNReal.coe_nonneg u).trans hq_btwn.1.le
          let q₀ : ℚ≥0 := ⟨q, hq_nn⟩
          have hu_lt_q₀ : u < (q₀ : ℝ≥0) := NNReal.coe_lt_coe.mp hq_btwn.1
          have hq₀_lt_r : (q₀ : ℝ≥0) < r := NNReal.coe_lt_coe.mp hq_btwn.2
          have hmem := hrat q₀ (hsu.trans hu_lt_q₀.le) hq₀_lt_r
          dsimp only [S_lt] at hmem
          rw [mem_ofPred_eq, hτ, WithTop.coe_lt_coe] at hmem
          exact hu_lt_q₀.not_ge hmem.2.le
      exact le_antisymm hge hle
  have heq : {q : (ℝ≥0 × ℝ≥0) × ℝ |
      q.1.1 ≤ q.1.2 ∧ (q.1.2 : WithTop ℝ≥0) ≠ stoppedDiffRuinTime p W q.1.1 q.2 ω} =
      {q : (ℝ≥0 × ℝ≥0) × ℝ | q.1.1 ≤ q.1.2} ∩
        (S_lt ∪ ⋃ r : ℚ≥0,
          {q : (ℝ≥0 × ℝ≥0) × ℝ | q.1.1 ≤ (r : ℝ≥0) ∧ (r : ℝ≥0) < q.1.2} ∩
            {q | ((q.1.1, (r : ℝ≥0)), q.2) ∉ S_lt}) := by
    ext ⟨⟨s₀, r⟩, x⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_iUnion]
    refine and_congr_right fun hsr ↦ ?_
    rw [ne_iff_lt_or_gt]
    constructor
    · rintro (hlt | hgt)
      · exact Or.inl ⟨hsr, hlt⟩
      · exact Or.inr (by
          by_contra hall; push Not at hall
          have heq' : (r : WithTop ℝ≥0) = stoppedDiffRuinTime p W s₀ x ω :=
            (hiff s₀ r x hsr).mpr ⟨fun hmem ↦ (hgt.trans hmem.2).false,
              fun q hsq hqr ↦ hall q ⟨hsq, hqr⟩⟩
          exact (heq' ▸ hgt).false)
    · rintro (hmem | ⟨q, ⟨hsq, hqr⟩, hnot⟩)
      · exact Or.inl hmem.2
      · by_cases hmem : ((s₀, r), x) ∈ S_lt
        · exact Or.inl hmem.2
        · refine Or.inr ?_
          by_contra hge; push Not at hge
          have heq' : (r : WithTop ℝ≥0) = stoppedDiffRuinTime p W s₀ x ω :=
            le_antisymm hge (le_of_not_gt fun hlt ↦ hmem ⟨hsr, hlt⟩)
          exact hnot (((hiff s₀ r x hsr).mp heq').2 q hsq hqr)
  rw [heq]
  have : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
  refine (measurableSet_le (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst)).inter (hS_lt.union (MeasurableSet.iUnion fun r ↦ ?_))
  refine ((measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_snd.comp measurable_fst))).inter ?_
  have hproj : Measurable (fun q : (ℝ≥0 × ℝ≥0) × ℝ ↦ ((q.1.1, (r : ℝ≥0)), q.2)) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
  exact hproj hS_lt.compl

private lemma measurableSet_monotone_and_chainAvoidsHitting (p : AnnuityParams)
    {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hW : Continuous (fun t ↦ W t ω))
    (n : ℕ) (y : Fin n → ℝ) :
    MeasurableSet {q : (ℝ≥0 × ℝ) × (Fin n → ℝ≥0) |
      (∀ i : Fin n, q.1.1 ≤ q.2 i) ∧ Monotone q.2 ∧
        ChainAvoidsHitting p W q.1.1 q.1.2 (List.ofFn fun i : Fin n ↦ (q.2 i, y i)) ω} := by
  have hY_meas := (continuous_shiftedReserveHat_path p hW).measurable
  have hne_set := measurableSet_le_and_ne_stoppedDiffRuinTime_path p hW
  induction n with
  | zero =>
    have heq : {q : (ℝ≥0 × ℝ) × (Fin 0 → ℝ≥0) |
        (∀ i : Fin 0, q.1.1 ≤ q.2 i) ∧ Monotone q.2 ∧
          ChainAvoidsHitting p W q.1.1 q.1.2 (List.ofFn fun i : Fin 0 ↦ (q.2 i, y i)) ω} =
        univ := by
      ext q; simp [Monotone, ChainAvoidsHitting]
    rw [heq]; exact MeasurableSet.univ
  | succ n ih =>
    let step : (ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) → (ℝ≥0 × ℝ) × (Fin n → ℝ≥0) :=
      fun q ↦ ((q.2 0, shiftedReserveHat p W q.1.1 q.1.2 (q.2 0) ω + y 0),
        fun i : Fin n ↦ q.2 i.succ)
    have hstep_meas : Measurable step := by
      refine Measurable.prodMk ?_ (measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply i.succ).comp measurable_snd)
      refine Measurable.prodMk ((measurable_pi_apply 0).comp measurable_snd) ?_
      have hY0 : Measurable (fun q : (ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) ↦
          shiftedReserveHat p W q.1.1 q.1.2 (q.2 0) ω) :=
        Measurable.comp
          (g := fun q : (ℝ≥0 × ℝ≥0) × ℝ ↦ shiftedReserveHat p W q.1.1 q.2 q.1.2 ω)
          (f := fun q : (ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) ↦ ((q.1.1, q.2 0), q.1.2))
          hY_meas
          (((measurable_fst.comp measurable_fst).prodMk
            ((measurable_pi_apply 0).comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_fst))
      exact hY0.add measurable_const
    have heq : {q : (ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) |
        (∀ i : Fin (n + 1), q.1.1 ≤ q.2 i) ∧ Monotone q.2 ∧
          ChainAvoidsHitting p W q.1.1 q.1.2 (List.ofFn fun i : Fin (n + 1) ↦ (q.2 i, y i)) ω} =
        {q : (ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) |
          q.1.1 ≤ q.2 0 ∧ (q.2 0 : WithTop ℝ≥0) ≠ stoppedDiffRuinTime p W q.1.1 q.1.2 ω} ∩
          (step ⁻¹' {q' : (ℝ≥0 × ℝ) × (Fin n → ℝ≥0) |
            (∀ i : Fin n, q'.1.1 ≤ q'.2 i) ∧ Monotone q'.2 ∧
              ChainAvoidsHitting p W q'.1.1 q'.1.2
                (List.ofFn fun i : Fin n ↦ (q'.2 i, y i.succ)) ω}) := by
      ext q
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, List.ofFn_succ, ChainAvoidsHitting,
        step]
      constructor
      · rintro ⟨hall, hmono, hne, hch⟩
        refine ⟨⟨hall 0, hne⟩, fun i ↦ hmono (Fin.zero_le i.succ),
          fun i j hij ↦ hmono (Fin.succ_le_succ_iff.mpr hij), hch⟩
      · rintro ⟨⟨h0, hne⟩, hall', hmono', hch⟩
        refine ⟨fun i ↦ Fin.cases h0 (fun j ↦ h0.trans (hall' j)) i, ?_, hne, hch⟩
        intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · intro _
          exact Fin.cases le_rfl (fun j' ↦ hall' j') j
        · refine Fin.cases ?_ (fun j' hij ↦ hmono' (Fin.succ_le_succ_iff.mp hij)) j
          intro hij
          exact absurd hij (Nat.not_succ_le_zero _)
    rw [heq]
    refine MeasurableSet.inter ?_ (hstep_meas (ih (fun i ↦ y i.succ)))
    have hproj : Measurable (fun q : (ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) ↦
        ((q.1.1, q.2 0), q.1.2)) :=
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_pi_apply 0).comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst)
    exact hproj hne_set

/-- For any continuous sample path $\omega$ and jump sizes $y_0, \dots, y_{n-1}$, Lebesgue-almost
every nondecreasing tuple $(t_0, \dots, t_{n-1}) \in [s_0, \infty)^n$ avoids hitting diffusion ruin
times at every jump epoch. -/
theorem ae_chainAvoidsHitting (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW : Continuous (fun t ↦ W t ω)) (n : ℕ) (y : Fin n → ℝ) (s₀ : ℝ≥0) (x₀ : ℝ) :
    ∀ᵐ t : Fin n → ℝ≥0 ∂(Measure.pi fun _ : Fin n ↦ nnvolume),
      (∀ i : Fin n, s₀ ≤ t i) → Monotone t →
        ChainAvoidsHitting p W s₀ x₀ (List.ofFn fun i : Fin n ↦ (t i, y i)) ω := by
  induction n generalizing s₀ x₀ with
  | zero =>
    exact .of_forall fun _ _ _ ↦ trivial
  | succ n ih =>
    let mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ nnvolume) 0).symm
    have hae_r : ∀ᵐ r : ℝ≥0 ∂nnvolume,
        (r : WithTop ℝ≥0) ≠ stoppedDiffRuinTime p W s₀ x₀ ω := by
      cases hτ : stoppedDiffRuinTime p W s₀ x₀ ω with
      | top => exact .of_forall fun _ ↦ WithTop.coe_ne_top
      | coe u =>
        rw [ae_iff, show {r : ℝ≥0 | ¬ (r : WithTop ℝ≥0) ≠ (u : WithTop ℝ≥0)} = {u} by
          ext r
          simp only [mem_ofPred_eq, ne_eq, not_not, mem_singleton_iff]
          exact WithTop.coe_eq_coe]
        exact measure_singleton u
    let E : Set (ℝ≥0 × (Fin n → ℝ≥0)) :=
      {q : ℝ≥0 × (Fin n → ℝ≥0) |
        (∀ i : Fin (n + 1), s₀ ≤ (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ≥0) i) →
          Monotone (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ≥0) →
          ChainAvoidsHitting p W s₀ x₀
            (List.ofFn fun i : Fin (n + 1) ↦
              ((Fin.cons q.1 q.2 : Fin (n + 1) → ℝ≥0) i, y i)) ω}
    have hE_meas : MeasurableSet E := by
      let φ : ℝ≥0 × (Fin n → ℝ≥0) → (ℝ≥0 × ℝ) × (Fin (n + 1) → ℝ≥0) :=
        fun q ↦ ((s₀, x₀), Fin.cons q.1 q.2)
      have hφ : Measurable φ := measurable_const.prodMk
        (measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_fst
          (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i)
      have heq_E : E = (φ ⁻¹' {q' |
          (∀ i : Fin (n + 1), q'.1.1 ≤ q'.2 i) ∧ Monotone q'.2 ∧
            ChainAvoidsHitting p W q'.1.1 q'.1.2
              (List.ofFn fun i : Fin (n + 1) ↦ (q'.2 i, y i)) ω}) ∪
          {q : ℝ≥0 × (Fin n → ℝ≥0) |
            ¬ ((∀ i : Fin (n + 1), s₀ ≤ (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ≥0) i) ∧
              Monotone (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ≥0))} := by
        ext q
        simp only [E, mem_ofPred_eq, mem_union, mem_preimage, φ]
        tauto
      rw [heq_E]
      refine (hφ (measurableSet_monotone_and_chainAvoidsHitting p hW (n + 1) y)).union ?_
      have hcompl_eq : {q : ℝ≥0 × (Fin n → ℝ≥0) |
          ¬ ((∀ i : Fin (n + 1), s₀ ≤ (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ≥0) i) ∧
            Monotone (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ≥0))} =
          ((⋂ i : Fin (n + 1), {q : ℝ≥0 × (Fin n → ℝ≥0) |
            s₀ ≤ (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ≥0) i}) ∩
          {q : ℝ≥0 × (Fin n → ℝ≥0) | Monotone (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ≥0)})ᶜ := by
        ext q
        simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_iInter]
      rw [hcompl_eq]
      refine (MeasurableSet.inter ?_ ?_).compl
      · exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
          (Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i)
      · have hset_mono : {q : ℝ≥0 × (Fin n → ℝ≥0) |
            Monotone (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ≥0)} =
            ⋂ i : Fin (n + 1), ⋂ j : Fin (n + 1), ⋂ (_ : i ≤ j),
              {q : ℝ≥0 × (Fin n → ℝ≥0) |
                (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ≥0) i ≤
                  (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ≥0) j} := by
          ext q; simp [Monotone]
        rw [hset_mono]
        exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
          MeasurableSet.iInter fun _ ↦ measurableSet_le
            (Fin.cases measurable_fst (fun k ↦ (measurable_pi_apply k).comp measurable_snd) i)
            (Fin.cases measurable_fst (fun k ↦ (measurable_pi_apply k).comp measurable_snd) j)
    have hae_E : ∀ᵐ q ∂nnvolume.prod (Measure.pi fun _ : Fin n ↦ nnvolume), q ∈ E := by
      dsimp only [E, mem_ofPred_eq]
      rw [Measure.ae_prod_iff_ae_ae hE_meas]
      refine hae_r.mono fun r hr ↦ ?_
      refine (ih (fun i ↦ y i.succ) r (shiftedReserveHat p W s₀ x₀ r ω + y 0)).mono
        fun t' ht' hall hmono ↦ ?_
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, ChainAvoidsHitting]
      exact ⟨hr, ht' (fun i ↦ hmono (Fin.zero_le i.succ))
        (fun i j hij ↦ hmono (Fin.succ_le_succ_iff.mpr hij))⟩
    have hE_pull_eq : {t : Fin (n + 1) → ℝ≥0 |
        (∀ i : Fin (n + 1), s₀ ≤ t i) → Monotone t →
          ChainAvoidsHitting p W s₀ x₀ (List.ofFn fun i : Fin (n + 1) ↦ (t i, y i)) ω} =
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ≥0) 0) ⁻¹' E) := by
      ext t
      simp only [mem_ofPred_eq, mem_preimage, E]
      have hcons : (Fin.cons ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ≥0) 0) t).1
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ≥0) 0) t).2 :
          Fin (n + 1) → ℝ≥0) = t := by
        rw [← MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
          MeasurableEquiv.symm_apply_apply]
      rw [hcons]
    have hE_pull : MeasurableSet {t : Fin (n + 1) → ℝ≥0 |
        (∀ i : Fin (n + 1), s₀ ≤ t i) → Monotone t →
          ChainAvoidsHitting p W s₀ x₀ (List.ofFn fun i : Fin (n + 1) ↦ (t i, y i)) ω} := by
      rw [hE_pull_eq]
      exact mp.symm.measurable hE_meas
    rw [← mp.map_eq, ae_map_iff mp.measurable.aemeasurable hE_pull]
    exact hae_E.mono fun q hq ↦ by
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      exact hq

/-- Pathwise evaluation of $G$ applied to the stopped shifted jump-chain reserve process. -/
theorem survivalCandidate_stopped_shiftedJumpReserve_eq_evalJumpChain
    {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ω : Ω}
    (hW : Continuous (fun t ↦ W t ω)) :
    ∀ (jumps : List (ℝ≥0 × ℝ)) (s₀ : ℝ≥0) (x₀ : ℝ),
      IsStrictJumpChain s₀ T jumps →
      ChainAvoidsHitting p W s₀ x₀ jumps ω →
      survivalCandidate p hp hν hγ hu₀
          (stoppedProcess (shiftedJumpReserve p W s₀ x₀ jumps)
            (hittingAfter (shiftedJumpReserve p W s₀ x₀ jumps) (Iic 0) s₀) T ω) =
        evalJumpChain hp hν hγ hu₀ W T s₀ x₀ jumps ω
  | [], s₀, x₀, _, _ => by
    have hproc : shiftedJumpReserve p W s₀ x₀ [] = shiftedReserveHat p W s₀ x₀ := by
      ext v ω'; exact shiftedJumpReserve_nil p W s₀ x₀ v ω'
    simp only [hproc, evalJumpChain]
    rfl
  | (r, y) :: rest, s₀, x₀, hchain, havoid => by
    dsimp only [evalJumpChain]
    rcases le_or_gt x₀ 0 with hx₀ | hx₀
    · have hτ_hat : stoppedDiffRuinTime p W s₀ x₀ ω = s₀ :=
        stoppedDiffRuinTime_eq_of_nonpos p W s₀ hx₀ ω
      have hnot_lt : ¬ ((r : WithTop ℝ≥0) < stoppedDiffRuinTime p W s₀ x₀ ω) := by
        rw [hτ_hat, WithTop.coe_lt_coe]; exact not_lt.mpr hchain.1.le
      rw [ite_eq_right hnot_lt]
      have hτ_jump : hittingAfter (shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest)) (Iic 0) s₀ ω =
          s₀ := by
        refine le_antisymm (hittingAfter_le_of_mem le_rfl (by
          simp [shiftedJumpReserve_of_le p W x₀ ((r, y) :: rest) le_rfl ω, hx₀])) ?_
        simp only [hittingAfter_def]
        split_ifs with h
        · exact WithTop.coe_le_coe.mpr (le_csInf h fun _ hu ↦ hu.1)
        · exact le_top
      rw [stoppedProcess_eq_of_ge (by rw [hτ_jump, WithTop.coe_le_coe]; exact hchain.le_end)]
      have huntop : (hittingAfter (shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest))
          (Iic 0) s₀ ω).untopA = s₀ := by rw [hτ_jump]; rfl
      rw [huntop, shiftedJumpReserve_of_le p W x₀ ((r, y) :: rest) le_rfl ω]
      exact survivalCandidate_eq_zero_of_nonpos hp hν hγ hu₀ hx₀
    · by_cases hlt : (r : WithTop ℝ≥0) < stoppedDiffRuinTime p W s₀ x₀ ω
      · rw [ite_eq_left hlt]
        let x₁ : ℝ := shiftedReserveHat p W s₀ x₀ r ω + y
        have hτ_eq_ω :
            hittingAfter (shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest)) (Iic 0) s₀ ω =
              hittingAfter (shiftedJumpReserve p W r x₁ rest) (Iic 0) r ω := by
          have hpos_sr : ∀ v ∈ Ico s₀ r,
              0 < shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest) v ω := by
            intro v hv
            rw [shiftedJumpReserve_cons_of_lt p W hchain hv.2 ω]
            exact shiftedReserveHat_pos_of_lt_stoppedDiffRuinTime p W s₀ x₀ hv.1
              ((WithTop.coe_lt_coe.mpr hv.2).trans hlt)
          have hge_r : ∀ v : ℝ≥0, r ≤ v →
              shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest) v ω =
                shiftedJumpReserve p W r x₁ rest v ω := fun v hrv ↦
            shiftedJumpReserve_cons_of_ge p hchain hrv hW
          have hset_eq :
              {v : ℝ≥0 | s₀ ≤ v ∧ shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest) v ω ∈ Iic 0} =
                {v : ℝ≥0 | r ≤ v ∧ shiftedJumpReserve p W r x₁ rest v ω ∈ Iic 0} := by
            ext v
            simp only [mem_ofPred_eq, mem_Iic]
            constructor
            · rintro ⟨hsv, hvle⟩
              have hrv : r ≤ v := by
                by_contra hvr; push Not at hvr
                exact (hpos_sr v ⟨hsv, hvr⟩).not_ge hvle
              exact ⟨hrv, by rwa [← hge_r v hrv]⟩
            · rintro ⟨hrv, hvle⟩
              exact ⟨hchain.1.le.trans hrv, by rwa [hge_r v hrv]⟩
          have hex_eq :
              (∃ j, s₀ ≤ j ∧ shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest) j ω ∈ Iic 0) ↔
                (∃ j, r ≤ j ∧ shiftedJumpReserve p W r x₁ rest j ω ∈ Iic 0) := by
            simp only [Set.ext_iff, mem_ofPred_eq] at hset_eq
            exact exists_congr hset_eq
          simp only [hittingAfter_def, hset_eq]
          by_cases h1 : ∃ j, s₀ ≤ j ∧
              shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest) j ω ∈ Iic 0
          · rw [ite_eq_left h1, ite_eq_left (hex_eq.mp h1)]
          · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (hex_eq.mpr h2))]
        have hstop_eq :
            stoppedProcess (shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest))
              (hittingAfter (shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest)) (Iic 0) s₀) T ω =
              stoppedProcess (shiftedJumpReserve p W r x₁ rest)
                (hittingAfter (shiftedJumpReserve p W r x₁ rest) (Iic 0) r) T ω := by
          cases hτ' : hittingAfter (shiftedJumpReserve p W r x₁ rest) (Iic 0) r ω with
          | top =>
            have hτ_lhs : hittingAfter (shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest))
                (Iic 0) s₀ ω = ⊤ := hτ_eq_ω.trans hτ'
            rw [stoppedProcess_eq_of_le (hτ_lhs ▸ le_top), stoppedProcess_eq_of_le (hτ' ▸ le_top)]
            exact shiftedJumpReserve_cons_of_ge p hchain hchain.2.2.le_end hW
          | coe u' =>
            have hτ_lhs : hittingAfter (shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest))
                (Iic 0) s₀ ω = (u' : WithTop ℝ≥0) := hτ_eq_ω.trans hτ'
            have hru' : r ≤ u' := by
              have h1 : (r : WithTop ℝ≥0) ≤
                  hittingAfter (shiftedJumpReserve p W r x₁ rest) (Iic 0) r ω := by
                simp only [hittingAfter_def]
                split_ifs with h
                · exact WithTop.coe_le_coe.mpr (le_csInf h fun _ hu ↦ hu.1)
                · exact le_top
              rw [hτ', WithTop.coe_le_coe] at h1; exact h1
            rcases le_or_gt u' T with hu'T | hTu'
            · rw [stoppedProcess_eq_of_ge (hτ_lhs ▸ WithTop.coe_le_coe.mpr hu'T),
                stoppedProcess_eq_of_ge (hτ' ▸ WithTop.coe_le_coe.mpr hu'T)]
              have huntop1 : (hittingAfter (shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest))
                  (Iic 0) s₀ ω).untopA = u' := by rw [hτ_lhs]; rfl
              have huntop2 : (hittingAfter (shiftedJumpReserve p W r x₁ rest)
                  (Iic 0) r ω).untopA = u' := by rw [hτ']; rfl
              rw [huntop1, huntop2]
              exact shiftedJumpReserve_cons_of_ge p hchain hru' hW
            · rw [stoppedProcess_eq_of_le (hτ_lhs ▸ WithTop.coe_le_coe.mpr hTu'.le),
                stoppedProcess_eq_of_le (hτ' ▸ WithTop.coe_le_coe.mpr hTu'.le)]
              exact shiftedJumpReserve_cons_of_ge p hchain hchain.2.2.le_end hW
        rw [hstop_eq]
        exact survivalCandidate_stopped_shiftedJumpReserve_eq_evalJumpChain hp hν hγ hu₀ hW
          rest r x₁ hchain.2.2 havoid.2
      · rw [ite_eq_right hlt]
        have hτ_lt_r : stoppedDiffRuinTime p W s₀ x₀ ω < (r : WithTop ℝ≥0) :=
          lt_of_le_of_ne (le_of_not_gt hlt) havoid.1.symm
        obtain ⟨v₀, hv₀_eq, hsv₀, hv₀_mem⟩ := isClosed_Iic.exists_hittingAfter_eq
          (continuous_shiftedReserveHat p s₀ x₀ hW)
          (ne_top_of_lt (lt_of_lt_of_le hτ_lt_r le_top))
        have hv₀_lt_r : v₀ < r := WithTop.coe_lt_coe.mp (hv₀_eq.symm.trans_lt hτ_lt_r)
        have hv₀_le_T : v₀ ≤ T := hv₀_lt_r.le.trans hchain.2.2.le_end
        have hjump_v₀ : shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest) v₀ ω ≤ 0 := by
          rw [shiftedJumpReserve_cons_of_lt p W hchain hv₀_lt_r ω]
          exact hv₀_mem
        have hτ_le_v₀ : hittingAfter (shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest))
            (Iic 0) s₀ ω ≤ (v₀ : WithTop ℝ≥0) :=
          hittingAfter_le_of_mem hsv₀ hjump_v₀
        cases hτ_j : hittingAfter (shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest))
            (Iic 0) s₀ ω with
        | top => exact absurd (hτ_j ▸ hτ_le_v₀) (not_le_of_gt (WithTop.coe_lt_top v₀))
        | coe u_j =>
          have hu_j_le_v₀ : u_j ≤ v₀ := WithTop.coe_le_coe.mp (hτ_j ▸ hτ_le_v₀)
          have hu_j_lt_r : u_j < r := hu_j_le_v₀.trans_lt hv₀_lt_r
          have hu_j_le_T : u_j ≤ T := hu_j_le_v₀.trans hv₀_le_T
          have hval_nonpos : shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest) u_j ω ≤ 0 := by
            rw [shiftedJumpReserve_cons_of_lt p W hchain hu_j_lt_r ω]
            by_contra hpos; push Not at hpos
            have hcont := continuous_shiftedReserveHat p s₀ x₀ hW
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
              ((isOpen_lt continuous_const hcont).mem_nhds hpos)
            have hex_mem : ∃ s : ℝ≥0, s₀ ≤ s ∧
                shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest) s ω ∈ Iic 0 :=
              ⟨v₀, hsv₀, hjump_v₀⟩
            have hsInf_eq : sInf {s : ℝ≥0 | s₀ ≤ s ∧
                shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest) s ω ∈ Iic 0} = u_j := by
              have h1 : hittingAfter (shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest)) (Iic 0) s₀ ω =
                  ((sInf {s : ℝ≥0 | s₀ ≤ s ∧
                    shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest) s ω ∈ Iic 0} : ℝ≥0) :
                    WithTop ℝ≥0) := by
                simp only [hittingAfter_def, ite_eq_left hex_mem]
              rw [hτ_j] at h1; exact (WithTop.coe_injective h1).symm
            have hbdd : BddBelow {s : ℝ≥0 | s₀ ≤ s ∧
                shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest) s ω ∈ Iic 0} := ⟨s₀, fun _ h ↦ h.1⟩
            let b : ℝ≥0 := min r (u_j + Real.toNNReal (δ / 2))
            have hu_j_lt_b : u_j < b := lt_min hu_j_lt_r
              (lt_add_of_pos_right u_j (Real.toNNReal_pos.mpr (by positivity)))
            obtain ⟨w, hw_mem, hw_lt⟩ := (csInf_lt_iff hbdd hex_mem).mp
              (by rw [hsInf_eq]; exact hu_j_lt_b)
            have hw_lt_r : w < r := hw_lt.trans_le (min_le_left _ _)
            have hw_ball : w ∈ Metric.ball u_j δ := by
              rw [Metric.mem_ball, NNReal.dist_eq,
                abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
                  (by rw [← hsInf_eq]; exact csInf_le hbdd hw_mem)))]
              have h1 : (w : ℝ) < (u_j : ℝ) + δ / 2 := by
                have hb2 : (b : ℝ) ≤ (u_j : ℝ) + δ / 2 := by
                  have := NNReal.coe_le_coe.mpr (min_le_right r (u_j + Real.toNNReal (δ / 2)))
                  rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)] at this
                  exact this
                exact (NNReal.coe_lt_coe.mpr hw_lt).trans_le hb2
              linarith
            have hw_pos : 0 < shiftedReserveHat p W s₀ x₀ w ω := hδ hw_ball
            have hw_le0 := hw_mem.2
            rw [mem_Iic, shiftedJumpReserve_cons_of_lt p W hchain hw_lt_r ω] at hw_le0
            linarith
          rw [stoppedProcess_eq_of_ge (hτ_j ▸ WithTop.coe_le_coe.mpr hu_j_le_T)]
          have huntop : (hittingAfter (shiftedJumpReserve p W s₀ x₀ ((r, y) :: rest))
              (Iic 0) s₀ ω).untopA = u_j := by rw [hτ_j]; rfl
          rw [huntop]
          exact survivalCandidate_eq_zero_of_nonpos hp hν hγ hu₀ hval_nonpos

/-- Specialization to $s_0 = 0$, $x_0 = u$: $G(X^u_{T \wedge \tau^u})$ on an atomic jump measure
coincides with `evalJumpChain`. -/
theorem survivalCandidate_stopped_reserveProcess_jumpChain_eq
    {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {u : ℝ} {ω : Ω}
    (hW : Continuous (fun t ↦ W t ω)) (h0 : ∀ ω', W 0 ω' = 0)
    {jumps : List (ℝ≥0 × ℝ)} (hchain : IsStrictJumpChain 0 T jumps)
    (havoid : ChainAvoidsHitting p W 0 u jumps ω) :
    survivalCandidate p hp hν hγ hu₀
        (stoppedProcess (reserveProcess p W (fun _ ↦ jumpChainMeasure jumps) u)
          (ruinTime p W (fun _ ↦ jumpChainMeasure jumps) u) T ω) =
      evalJumpChain hp hν hγ hu₀ W T 0 u jumps ω := by
  have hproc : reserveProcess p W (fun _ ↦ jumpChainMeasure jumps) u =
      shiftedJumpReserve p W 0 u jumps := by
    ext v ω'; exact (shiftedJumpReserve_zero_left p W u jumps v (h0 ω')).symm
  have hruin : ruinTime p W (fun _ ↦ jumpChainMeasure jumps) u =
      hittingAfter (shiftedJumpReserve p W 0 u jumps) (Iic 0) 0 := by
    ext ω'; rw [ruinTime_apply, hproc]
  rw [hproc, hruin]
  exact survivalCandidate_stopped_shiftedJumpReserve_eq_evalJumpChain hp hν hγ hu₀ hW
    jumps 0 u hchain havoid

end FiniteJumpExpansion

end Papers.arxiv_2601_01447

end
