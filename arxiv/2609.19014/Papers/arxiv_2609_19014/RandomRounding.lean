module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Menezes, "A Direct Proof of the
   Locally Dense Graphon Inequality", arXiv:2609.19014, https://arxiv.org/abs/2609.19014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Papers.arxiv_2609_19014.KernelSetup

import Mathlib.Probability.Independence.Integration

/-!
# Randomized Bernoulli Rounding and Simple-Function Copositivity

This module formalizes the randomized Bernoulli rounding identity, diagonal rounding error bounds,
and nonnegativity of bounded kernel quadratic forms on `[0, 1]`-valued simple functions over
atomless finite measure spaces under standard Lean axioms.

Given a weighted sum of disjoint measurable indicators `f = ∑ i, a i * 1_{A i}` with `a i ∈ [0, 1]`
and measurable subdivisions `A i = ⊔ s, B i s` into `m` pieces, retaining each piece `B i s`
independently with probability `a i` produces a random measurable set `U` whose indicator satisfies
`𝔼[q(1_U)] = q(f) + Δ_m`, where `Δ_m` is the diagonal rounding correction. When each piece has
measure `μ(A i) / m`, `|Δ_m|` is bounded by `(‖K‖_∞ / (4 * m)) * ∑ i, μ(A i) ^ 2` (and by
`‖K‖_∞ / (4 * m)` on probability spaces). Combining equal-measure atomless splitting with `m → ∞`
yields `0 ≤ q(f)` whenever `q(1_U) ≥ 0` on all measurable sets `U`.

## Main declarations

- `Papers.arxiv_2609_19014.roundingDiagError`, `Papers.arxiv_2609_19014.roundedSet`,
  `Papers.arxiv_2609_19014.roundedBoolSet`: the diagonal rounding correction `Δ_m` and
  real/Boolean Bernoulli-rounded measurable unions.
- `Papers.arxiv_2609_19014.measurableSet_roundedSet`,
  `Papers.arxiv_2609_19014.measurableSet_roundedBoolSet`,
  `Papers.arxiv_2609_19014.indicator_roundedSet_one`,
  `Papers.arxiv_2609_19014.indicator_roundedBoolSet_one`: measurability of rounded unions and
  disjoint-piece indicator expansions.
- `Papers.arxiv_2609_19014.integrable_kernelQuadForm_roundedSet`,
  `Papers.arxiv_2609_19014.integral_kernelQuadForm_roundedSet_of_indep`,
  `Papers.arxiv_2609_19014.integral_kernelQuadForm_roundedSet_of_iIndepFun`,
  `Papers.arxiv_2609_19014.integrable_kernelQuadForm_roundedBoolSet`,
  `Papers.arxiv_2609_19014.integral_kernelQuadForm_roundedBoolSet_bernoulliProdMeasure`:
  Bochner integrability and expectation identity `𝔼[q(1_U)] = q(f) + Δ_m` for pairwise/mutually
  independent `{0, 1}` variables and under `ProbabilityTheory.bernoulliProdMeasure`.
- `Papers.arxiv_2609_19014.abs_roundingDiagError_le_sum_mul_sq`,
  `Papers.arxiv_2609_19014.sum_mul_one_sub_sq_le_quarter`,
  `Papers.arxiv_2609_19014.quarter_sum_measureReal_sq_le_mul_univ`,
  `Papers.arxiv_2609_19014.quarter_sum_measureReal_sq_le`,
  `Papers.arxiv_2609_19014.abs_roundingDiagError_le_quarter_sum_sq`,
  `Papers.arxiv_2609_19014.abs_roundingDiagError_le`,
  `Papers.arxiv_2609_19014.rounding_identity_and_error_bound`:
  the three-step chain of upper bounds on `|Δ_m|` under equal-measure subdivisions and the
  combined rounding proposition.
- `Papers.arxiv_2609_19014.neg_div_four_mul_sum_sq_le_kernelQuadForm_sum_indicator`,
  `Papers.arxiv_2609_19014.kernelQuadForm_sum_indicator_nonneg`,
  `Papers.arxiv_2609_19014.neg_div_four_mul_le_kernelQuadForm_simpleFunc`,
  `Papers.arxiv_2609_19014.kernelQuadForm_simpleFunc_nonneg`:
  quantitative finite-scale lower bounds and nonnegativity `0 ≤ q(f)` for `[0, 1]`-valued weighted
  disjoint indicator sums and `MeasureTheory.SimpleFunc Ω ℝ` on atomless spaces.

## Source correspondence

`locally_dense_graphon.tex` (`arXiv:2609.19014`):
- `\label{eq:random-U}` and disjoint-piece indicator expansion:
  `roundedSet`, `roundedSet_def`, `mem_roundedSet`, `roundedBoolSet`, `roundedBoolSet_def`,
  `mem_roundedBoolSet`, `roundedBoolSet_eq_roundedSet`, `measurableSet_roundedSet`,
  `measurableSet_roundedBoolSet`, `indicator_roundedSet_one`, `indicator_roundedBoolSet_one`
- `\label{prop:rounding}`:
  `roundingDiagError`, `roundingDiagError_def`, `integrable_kernelQuadForm_roundedSet`,
  `integral_kernelQuadForm_roundedSet_of_indep`, `integral_kernelQuadForm_roundedSet_of_iIndepFun`,
  `integrable_kernelQuadForm_roundedBoolSet`,
  `integral_kernelQuadForm_roundedBoolSet_bernoulliProdMeasure`,
  `rounding_identity_and_error_bound`
- `\label{prop:rounding}`:
  `abs_roundingDiagError_le_sum_mul_sq`, `sum_mul_one_sub_sq_le_quarter`,
  `quarter_sum_measureReal_sq_le_mul_univ`, `quarter_sum_measureReal_sq_le`,
  `abs_roundingDiagError_le_quarter_sum_sq`, `abs_roundingDiagError_le`
- `\label{cor:simple}`:
  `neg_div_four_mul_sum_sq_le_kernelQuadForm_sum_indicator`,
  `kernelQuadForm_sum_indicator_nonneg`,
  `neg_div_four_mul_le_kernelQuadForm_simpleFunc`,
  `kernelQuadForm_simpleFunc_nonneg`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19014

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

/-! ### Randomized rounding sets, diagonal correction, and disjoint-piece expansion -/

section RoundingDefs

/-- Diagonal rounding correction
`Δ_m = ∑ i, a i * (1 - a i) * ∑ s, kernelRectIntegral μ K (B i s) (B i s)` associated with level
weights `a : ι → ℝ` and measurable subdivisions `B : ι → Fin m → Set Ω`. -/
noncomputable def roundingDiagError {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) {ι : Type*} [Fintype ι] {m : ℕ} (a : ι → ℝ) (B : ι → Fin m → Set Ω) : ℝ :=
  ∑ i, a i * (1 - a i) * ∑ s, kernelRectIntegral μ K (B i s) (B i s)

/-- Defining finite sum of `roundingDiagError`. -/
theorem roundingDiagError_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) {ι : Type*} [Fintype ι] {m : ℕ} (a : ι → ℝ) (B : ι → Fin m → Set Ω) :
    roundingDiagError μ K a B =
      ∑ i, a i * (1 - a i) * ∑ s, kernelRectIntegral μ K (B i s) (B i s) := by
  rfl

/-- At the all-zero weight profile `a = 0`, `roundingDiagError` vanishes. -/
@[simp, grind =]
theorem roundingDiagError_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) {ι : Type*} [Fintype ι] {m : ℕ} (B : ι → Fin m → Set Ω) :
    roundingDiagError μ K (0 : ι → ℝ) B = 0 := by
  simp [roundingDiagError_def]

/-- At the all-one weight profile `a = 1`, `roundingDiagError` vanishes. -/
@[simp, grind =]
theorem roundingDiagError_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) {ι : Type*} [Fintype ι] {m : ℕ} (B : ι → Fin m → Set Ω) :
    roundingDiagError μ K (1 : ι → ℝ) B = 0 := by
  simp [roundingDiagError_def]

/-- Real-indexed rounded union `U = ⋃_{ξ p = 1} B p.1 p.2` retaining every piece `B i s` whose
selector satisfies `ξ (i, s) = 1`. -/
def roundedSet {Ω ι : Type*} {m : ℕ} (B : ι → Fin m → Set Ω) (ξ : ι × Fin m → ℝ) : Set Ω :=
  ⋃ (p : ι × Fin m) (_ : ξ p = 1), B p.1 p.2

/-- Defining indexed union of `roundedSet`. -/
theorem roundedSet_def {Ω ι : Type*} {m : ℕ} (B : ι → Fin m → Set Ω) (ξ : ι × Fin m → ℝ) :
    roundedSet B ξ = ⋃ (p : ι × Fin m) (_ : ξ p = 1), B p.1 p.2 := by
  rfl

/-- Membership characterization for `roundedSet`. -/
@[simp, grind =]
theorem mem_roundedSet {Ω ι : Type*} {m : ℕ} {B : ι → Fin m → Set Ω} {ξ : ι × Fin m → ℝ}
    {x : Ω} :
    x ∈ roundedSet B ξ ↔ ∃ p : ι × Fin m, ξ p = 1 ∧ x ∈ B p.1 p.2 := by
  simp [roundedSet_def]

/-- Boolean-indexed rounded union `U = ⋃_{ω p = true} B p.1 p.2` retaining every piece `B i s`
whose Boolean coordinate `ω (i, s)` is `true`. -/
def roundedBoolSet {Ω ι : Type*} {m : ℕ} (B : ι → Fin m → Set Ω) (ω : ι × Fin m → Bool) :
    Set Ω :=
  ⋃ (p : ι × Fin m) (_ : ω p = true), B p.1 p.2

/-- Defining indexed union of `roundedBoolSet`. -/
theorem roundedBoolSet_def {Ω ι : Type*} {m : ℕ} (B : ι → Fin m → Set Ω)
    (ω : ι × Fin m → Bool) :
    roundedBoolSet B ω = ⋃ (p : ι × Fin m) (_ : ω p = true), B p.1 p.2 := by
  rfl

/-- Membership characterization for `roundedBoolSet`. -/
@[simp, grind =]
theorem mem_roundedBoolSet {Ω ι : Type*} {m : ℕ} {B : ι → Fin m → Set Ω}
    {ω : ι × Fin m → Bool} {x : Ω} :
    x ∈ roundedBoolSet B ω ↔ ∃ p : ι × Fin m, ω p = true ∧ x ∈ B p.1 p.2 := by
  simp [roundedBoolSet_def]

/-- Identifies `roundedBoolSet B ω` with `roundedSet` applied to the `{0, 1}`-valued selector
`p ↦ if ω p then 1 else 0`. -/
theorem roundedBoolSet_eq_roundedSet {Ω ι : Type*} {m : ℕ} (B : ι → Fin m → Set Ω)
    (ω : ι × Fin m → Bool) :
    roundedBoolSet B ω = roundedSet B (fun p ↦ if ω p then 1 else 0) := by
  ext x
  simp only [mem_roundedBoolSet, mem_roundedSet]
  refine exists_congr fun p ↦ and_congr_left fun _ ↦ ?_
  cases ω p <;> simp

/-- For any countable index type `ι` and measurable pieces `B i s`, `roundedSet B ξ` is a
measurable set. -/
theorem measurableSet_roundedSet {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Countable ι]
    {m : ℕ} {B : ι → Fin m → Set Ω} (hB : ∀ i s, MeasurableSet (B i s))
    (ξ : ι × Fin m → ℝ) :
    MeasurableSet (roundedSet B ξ) := by
  rw [roundedSet_def]
  exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦ hB p.1 p.2

/-- For any countable index type `ι` and measurable pieces `B i s`, `roundedBoolSet B ω` is a
measurable set. -/
theorem measurableSet_roundedBoolSet {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Countable ι]
    {m : ℕ} {B : ι → Fin m → Set Ω} (hB : ∀ i s, MeasurableSet (B i s))
    (ω : ι × Fin m → Bool) :
    MeasurableSet (roundedBoolSet B ω) := by
  rw [roundedBoolSet_eq_roundedSet]
  exact measurableSet_roundedSet hB _

private lemma pairwise_disjoint_pieces {Ω ι : Type*} {m : ℕ} {A : ι → Set Ω}
    {B : ι → Fin m → Set Ω} (hA_disj : Pairwise (Disjoint on A))
    (hB_disj : ∀ i, Pairwise (Disjoint on B i)) (hB_union : ∀ i, (⋃ s, B i s) = A i) :
    Pairwise (Disjoint on fun p : ι × Fin m ↦ B p.1 p.2) := by
  intro p q hpq
  by_cases h1 : p.1 = q.1
  · rcases p with ⟨i, s⟩
    rcases q with ⟨j, t⟩
    dsimp only at h1
    subst h1
    have hst : s ≠ t := fun hst ↦ hpq (Prod.ext rfl hst)
    exact hB_disj i hst
  · have hpA : B p.1 p.2 ⊆ A p.1 := by
      rw [← hB_union p.1]
      exact subset_iUnion (B p.1) p.2
    have hqA : B q.1 q.2 ⊆ A q.1 := by
      rw [← hB_union q.1]
      exact subset_iUnion (B q.1) q.2
    exact (hA_disj h1).mono hpA hqA

/-- When `A` is pairwise disjoint and each `B i` partitions `A i` into pairwise disjoint pieces,
any `{0, 1}`-valued selector `ξ` expands the indicator of `roundedSet B ξ` as the linear
combination `∑ p, ξ p * 1_{B p.1 p.2}`. -/
theorem indicator_roundedSet_one {Ω ι : Type*} [Fintype ι] {m : ℕ} {A : ι → Set Ω}
    {B : ι → Fin m → Set Ω} (hA_disj : Pairwise (Disjoint on A))
    (hB_disj : ∀ i, Pairwise (Disjoint on B i)) (hB_union : ∀ i, (⋃ s, B i s) = A i)
    {ξ : ι × Fin m → ℝ} (hξ_01 : ∀ p, ξ p = 0 ∨ ξ p = 1) (x : Ω) :
    (roundedSet B ξ).indicator (1 : Ω → ℝ) x =
      ∑ p : ι × Fin m, ξ p * (B p.1 p.2).indicator 1 x := by
  classical
  have hdisj := pairwise_disjoint_pieces hA_disj hB_disj hB_union
  by_cases hx : x ∈ roundedSet B ξ
  · obtain ⟨p₀, hp₀_one, hxp₀⟩ := mem_roundedSet.mp hx
    rw [indicator_of_mem hx, Pi.one_apply,
      Finset.sum_eq_single p₀ (fun p _ hp ↦ ?_) (fun hp₀ ↦ (hp₀ (Finset.mem_univ p₀)).elim),
      hp₀_one, indicator_of_mem hxp₀, Pi.one_apply, mul_one]
    have hx_not : x ∉ B p.1 p.2 := Disjoint.notMem_of_mem_left (hdisj hp.symm) hxp₀
    simp [indicator_of_notMem hx_not]
  · rw [indicator_of_notMem hx]
    refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm
    rcases hξ_01 p with hp0 | hp1
    · simp [hp0]
    · have hx_not : x ∉ B p.1 p.2 := fun hxp ↦ hx (mem_roundedSet.mpr ⟨p, hp1, hxp⟩)
      simp [indicator_of_notMem hx_not]

/-- Boolean counterpart of `indicator_roundedSet_one`: under pairwise disjointness of `A` and
`B i`, the indicator of `roundedBoolSet B ω` expands as
`∑ p, (if ω p then 1 else 0) * 1_{B p.1 p.2}`. -/
theorem indicator_roundedBoolSet_one {Ω ι : Type*} [Fintype ι] {m : ℕ} {A : ι → Set Ω}
    {B : ι → Fin m → Set Ω} (hA_disj : Pairwise (Disjoint on A))
    (hB_disj : ∀ i, Pairwise (Disjoint on B i)) (hB_union : ∀ i, (⋃ s, B i s) = A i)
    (ω : ι × Fin m → Bool) (x : Ω) :
    (roundedBoolSet B ω).indicator (1 : Ω → ℝ) x =
      ∑ p : ι × Fin m, (if ω p then (1 : ℝ) else 0) * (B p.1 p.2).indicator 1 x := by
  rw [roundedBoolSet_eq_roundedSet]
  exact indicator_roundedSet_one hA_disj hB_disj hB_union (fun p ↦ by cases ω p <;> simp) x

end RoundingDefs

/-! ### Randomized rounding expectation identity -/

section RoundingIdentity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private lemma integrable_bernoulli01 {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsFiniteMeasure P] {X : Ξ → ℝ} (hX_meas : Measurable X)
    (hX_01 : ∀ ω, X ω = 0 ∨ X ω = 1) :
    Integrable X P := by
  refine Integrable.of_bound hX_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rcases hX_01 ω with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma integral_bernoulli01 {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    {X : Ξ → ℝ} (hX_meas : Measurable X)
    (hX_01 : ∀ ω, X ω = 0 ∨ X ω = 1) :
    ∫ ω, X ω ∂P = P.real {ω | X ω = 1} := by
  have hmeas_set : MeasurableSet {ω | X ω = 1} := (measurableSet_singleton (1 : ℝ)).preimage hX_meas
  have heq : X = {ω | X ω = 1}.indicator (1 : Ξ → ℝ) := by
    ext ω
    rcases hX_01 ω with h0 | h1
    · have hnot : ω ∉ {ω' | X ω' = 1} := by simp [h0]
      rw [h0, indicator_of_notMem hnot]
    · have hmem : ω ∈ {ω' | X ω' = 1} := by simp [h1]
      rw [h1, indicator_of_mem hmem, Pi.one_apply]
  nth_rw 1 [heq]
  rw [integral_indicator_one hmeas_set]

private lemma kernelQuadForm_roundedSet_eq_sum {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {ι : Type*} [Fintype ι] {m : ℕ}
    {A : ι → Set Ω} {B : ι → Fin m → Set Ω} (hB_meas : ∀ i s, MeasurableSet (B i s))
    (hA_disj : Pairwise (Disjoint on A)) (hB_disj : ∀ i, Pairwise (Disjoint on B i))
    (hB_union : ∀ i, (⋃ s, B i s) = A i) {ξ : ι × Fin m → ℝ}
    (hξ_01 : ∀ p, ξ p = 0 ∨ ξ p = 1) :
    kernelQuadForm μ K ((roundedSet B ξ).indicator 1) =
      ∑ p : ι × Fin m, ∑ q : ι × Fin m,
        (ξ p * ξ q) * kernelRectIntegral μ K (B p.1 p.2) (B q.1 q.2) := by
  have hind : (roundedSet B ξ).indicator (1 : Ω → ℝ) =
      fun x ↦ ∑ p : ι × Fin m, ξ p * (B p.1 p.2).indicator 1 x := by
    ext x
    exact indicator_roundedSet_one hA_disj hB_disj hB_union hξ_01 x
  rw [hind, kernelQuadForm_sum_univ_indicator hK ξ (fun p ↦ hB_meas p.1 p.2)]

/-- For any finite measure space `(Ξ, P)` and measurable `{0, 1}`-valued variables
`ξ : ι × Fin m → Ξ → ℝ`, the random quadratic evaluation
`ω ↦ kernelQuadForm μ K ((roundedSet B (fun p ↦ ξ p ω)).indicator 1)` is `P`-integrable. -/
theorem integrable_kernelQuadForm_roundedSet {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {ι : Type*} [Finite ι] {m : ℕ}
    {A : ι → Set Ω} {B : ι → Fin m → Set Ω} (hB_meas : ∀ i s, MeasurableSet (B i s))
    (hA_disj : Pairwise (Disjoint on A)) (hB_disj : ∀ i, Pairwise (Disjoint on B i))
    (hB_union : ∀ i, (⋃ s, B i s) = A i) {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsFiniteMeasure P] {ξ : ι × Fin m → Ξ → ℝ} (hξ_meas : ∀ p, Measurable (ξ p))
    (hξ_01 : ∀ p ω, ξ p ω = 0 ∨ ξ p ω = 1) :
    Integrable (fun ω ↦ kernelQuadForm μ K ((roundedSet B (fun p ↦ ξ p ω)).indicator 1)) P := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfun : (fun ω ↦ kernelQuadForm μ K ((roundedSet B (fun p ↦ ξ p ω)).indicator 1)) =
      fun ω ↦ ∑ p : ι × Fin m, ∑ q : ι × Fin m,
        (ξ p ω * ξ q ω) * kernelRectIntegral μ K (B p.1 p.2) (B q.1 q.2) := by
    ext ω
    exact kernelQuadForm_roundedSet_eq_sum hK hB_meas hA_disj hB_disj hB_union (fun p ↦ hξ_01 p ω)
  rw [hfun]
  refine integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ ?_
  have hprod_01 : ∀ ω, ξ p ω * ξ q ω = 0 ∨ ξ p ω * ξ q ω = 1 := by
    intro ω
    rcases hξ_01 p ω with hp | hp <;> rcases hξ_01 q ω with hq | hq <;> simp [hp, hq]
  exact (integrable_bernoulli01 ((hξ_meas p).mul (hξ_meas q)) hprod_01).mul_const _

/-- **Rounding identity** for pairwise independent `{0, 1}`-valued random variables: if each
`B i` partitions `A i` into measurable pieces among pairwise disjoint sets `A i`, and `ξ (i, s)`
are pairwise independent `{0, 1}`-valued variables on a probability space `(Ξ, P)` with
`P.real {ω | ξ (i, s) ω = 1} = a i`, then
`∫ ω, kernelQuadForm μ K ((roundedSet B (fun p ↦ ξ p ω)).indicator 1) ∂P` equals
`kernelQuadForm μ K (fun x ↦ ∑ i, a i * (A i).indicator 1 x) + roundingDiagError μ K a B`. -/
theorem integral_kernelQuadForm_roundedSet_of_indep {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {ι : Type*} [Fintype ι] {m : ℕ}
    {A : ι → Set Ω} {a : ι → ℝ} {B : ι → Fin m → Set Ω}
    (hB_meas : ∀ i s, MeasurableSet (B i s)) (hA_disj : Pairwise (Disjoint on A))
    (hB_disj : ∀ i, Pairwise (Disjoint on B i)) (hB_union : ∀ i, (⋃ s, B i s) = A i)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {ξ : ι × Fin m → Ξ → ℝ} (hξ_meas : ∀ p, Measurable (ξ p))
    (hξ_01 : ∀ p ω, ξ p ω = 0 ∨ ξ p ω = 1)
    (hξ_indep : Pairwise fun p q ↦ IndepFun (ξ p) (ξ q) P)
    (hξ_prob : ∀ i s, P.real {ω | ξ (i, s) ω = 1} = a i) :
    ∫ ω, kernelQuadForm μ K ((roundedSet B (fun p ↦ ξ p ω)).indicator 1) ∂P =
      kernelQuadForm μ K (fun x ↦ ∑ i, a i * (A i).indicator 1 x) +
        roundingDiagError μ K a B := by
  classical
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ by
    rw [← hB_union i]
    exact MeasurableSet.iUnion (hB_meas i)
  have hprod_int : ∀ p q : ι × Fin m, Integrable (fun ω ↦ ξ p ω * ξ q ω) P := fun p q ↦ by
    refine integrable_bernoulli01 ((hξ_meas p).mul (hξ_meas q)) fun ω ↦ ?_
    rcases hξ_01 p ω with hp | hp <;> rcases hξ_01 q ω with hq | hq <;> simp [hp, hq]
  have hexp_single : ∀ p : ι × Fin m, ∫ ω, ξ p ω ∂P = a p.1 := fun p ↦ by
    rw [integral_bernoulli01 (hξ_meas p) (hξ_01 p), hξ_prob p.1 p.2]
  have hexp_pair : ∀ p q : ι × Fin m,
      ∫ ω, ξ p ω * ξ q ω ∂P =
        a p.1 * a q.1 + if p = q then a p.1 * (1 - a p.1) else 0 := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      have hsq : (fun ω ↦ ξ p ω * ξ p ω) = ξ p := by
        ext ω
        rcases hξ_01 p ω with h0 | h1
        · simp [h0]
        · simp [h1]
      simp only [↓reduceIte, hsq, hexp_single p]
      ring
    · simp only [hpq, ↓reduceIte, add_zero]
      rw [(hξ_indep hpq).integral_fun_mul_eq_mul_integral
        (hξ_meas p).aestronglyMeasurable (hξ_meas q).aestronglyMeasurable,
        hexp_single p, hexp_single q]
  have hfun : (fun ω ↦ kernelQuadForm μ K ((roundedSet B (fun p ↦ ξ p ω)).indicator 1)) =
      fun ω ↦ ∑ p : ι × Fin m, ∑ q : ι × Fin m,
        (ξ p ω * ξ q ω) * kernelRectIntegral μ K (B p.1 p.2) (B q.1 q.2) := by
    ext ω
    exact kernelQuadForm_roundedSet_eq_sum hK hB_meas hA_disj hB_disj hB_union (fun p ↦ hξ_01 p ω)
  have hsum_int :
      (∫ ω, kernelQuadForm μ K ((roundedSet B (fun p ↦ ξ p ω)).indicator 1) ∂P) =
        ∑ p : ι × Fin m, ∑ q : ι × Fin m,
          ∫ ω, (ξ p ω * ξ q ω) * kernelRectIntegral μ K (B p.1 p.2) (B q.1 q.2) ∂P := by
    rw [hfun, integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦
      (hprod_int p q).mul_const _]
    exact Finset.sum_congr rfl fun p _ ↦
      integral_finsetSum _ fun q _ ↦ (hprod_int p q).mul_const _
  have hsplit :
      (∑ p : ι × Fin m, ∑ q : ι × Fin m,
        ∫ ω, (ξ p ω * ξ q ω) * kernelRectIntegral μ K (B p.1 p.2) (B q.1 q.2) ∂P) =
      (∑ p : ι × Fin m, ∑ q : ι × Fin m,
        a p.1 * a q.1 * kernelRectIntegral μ K (B p.1 p.2) (B q.1 q.2)) +
      (∑ p : ι × Fin m, ∑ q : ι × Fin m,
        if p = q then a p.1 * (1 - a p.1) * kernelRectIntegral μ K (B p.1 p.2) (B p.1 p.2)
        else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_mul_const, hexp_pair p q]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      ring
    · simp only [hpq, ↓reduceIte, add_zero]
  have hmain_sum :
      (∑ p : ι × Fin m, ∑ q : ι × Fin m,
        a p.1 * a q.1 * kernelRectIntegral μ K (B p.1 p.2) (B q.1 q.2)) =
      kernelQuadForm μ K (fun x ↦ ∑ i, a i * (A i).indicator 1 x) := by
    rw [kernelQuadForm_sum_univ_indicator hK a hA_meas]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner :
        (∑ s : Fin m, ∑ t : Fin m, a i * a j * kernelRectIntegral μ K (B i s) (B j t)) =
          a i * a j * ∑ s : Fin m, ∑ t : Fin m, kernelRectIntegral μ K (B i s) (B j t) := by
      simp_rw [← Finset.mul_sum]
    rw [hinner]
    congr 1
    have ht : ∀ s : Fin m,
        (∑ t : Fin m, kernelRectIntegral μ K (B i s) (B j t)) =
          kernelRectIntegral μ K (B i s) (A j) := fun s ↦ by
      rw [← kernelRectIntegral_iUnion_right hK (hB_meas j) (hB_disj j) (B i s), hB_union j]
    simp_rw [ht, ← kernelRectIntegral_iUnion_left hK (hB_meas i) (hB_disj i) (A j), hB_union i]
  have hdiag_sum :
      (∑ p : ι × Fin m, ∑ q : ι × Fin m,
        if p = q then a p.1 * (1 - a p.1) * kernelRectIntegral μ K (B p.1 p.2) (B p.1 p.2)
        else 0) =
      roundingDiagError μ K a B := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type,
      ← Finset.mul_sum, ← roundingDiagError_def]
  rw [hsum_int, hsplit, hmain_sum, hdiag_sum]

/-- Mutual-independence specialization of `integral_kernelQuadForm_roundedSet_of_indep` for
`ProbabilityTheory.iIndepFun ξ P`. -/
theorem integral_kernelQuadForm_roundedSet_of_iIndepFun {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {ι : Type*} [Fintype ι] {m : ℕ}
    {A : ι → Set Ω} {a : ι → ℝ} {B : ι → Fin m → Set Ω}
    (hB_meas : ∀ i s, MeasurableSet (B i s)) (hA_disj : Pairwise (Disjoint on A))
    (hB_disj : ∀ i, Pairwise (Disjoint on B i)) (hB_union : ∀ i, (⋃ s, B i s) = A i)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {ξ : ι × Fin m → Ξ → ℝ} (hξ_meas : ∀ p, Measurable (ξ p))
    (hξ_01 : ∀ p ω, ξ p ω = 0 ∨ ξ p ω = 1)
    (hξ_indep : iIndepFun ξ P)
    (hξ_prob : ∀ i s, P.real {ω | ξ (i, s) ω = 1} = a i) :
    ∫ ω, kernelQuadForm μ K ((roundedSet B (fun p ↦ ξ p ω)).indicator 1) ∂P =
      kernelQuadForm μ K (fun x ↦ ∑ i, a i * (A i).indicator 1 x) +
        roundingDiagError μ K a B :=
  integral_kernelQuadForm_roundedSet_of_indep hK hB_meas hA_disj hB_disj hB_union
    hξ_meas hξ_01 (fun _ _ hpq ↦ hξ_indep.indepFun hpq) hξ_prob

/-- Over any finite measure `P` on `(ι × Fin m → Bool)`, the Boolean-rounded quadratic evaluation
`ω ↦ kernelQuadForm μ K ((roundedBoolSet B ω).indicator 1)` is `P`-integrable. -/
theorem integrable_kernelQuadForm_roundedBoolSet {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {ι : Type*} [Finite ι] {m : ℕ}
    {A : ι → Set Ω} {B : ι → Fin m → Set Ω} (hB_meas : ∀ i s, MeasurableSet (B i s))
    (hA_disj : Pairwise (Disjoint on A)) (hB_disj : ∀ i, Pairwise (Disjoint on B i))
    (hB_union : ∀ i, (⋃ s, B i s) = A i)
    (P : Measure (ι × Fin m → Bool)) [IsFiniteMeasure P] :
    Integrable (fun ω ↦ kernelQuadForm μ K ((roundedBoolSet B ω).indicator 1)) P := by
  let g : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hg : Measurable g := measurable_of_countable g
  have hfun : (fun ω ↦ kernelQuadForm μ K ((roundedBoolSet B ω).indicator 1)) =
      fun ω ↦ kernelQuadForm μ K ((roundedSet B (fun p ↦ g (ω p))).indicator 1) := by
    ext ω
    rw [roundedBoolSet_eq_roundedSet]
  rw [hfun]
  exact integrable_kernelQuadForm_roundedSet hK hB_meas hA_disj hB_disj hB_union
    (fun p ↦ hg.comp (measurable_pi_apply p))
    (fun p ω ↦ by cases ω p <;> simp [g])

/-- **Canonical Bernoulli product rounding identity**: under the inhomogeneous Bernoulli product
measure `ProbabilityTheory.bernoulliProdMeasure (fun p : ι × Fin m ↦ ⟨a p.1, ha p.1⟩)`,
`∫ ω, kernelQuadForm μ K ((roundedBoolSet B ω).indicator 1)` equals
`kernelQuadForm μ K (fun x ↦ ∑ i, a i * (A i).indicator 1 x) + roundingDiagError μ K a B`. -/
theorem integral_kernelQuadForm_roundedBoolSet_bernoulliProdMeasure {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {ι : Type*} [Fintype ι] {m : ℕ}
    {A : ι → Set Ω} {a : ι → ℝ} (ha : ∀ i, a i ∈ Icc 0 1) {B : ι → Fin m → Set Ω}
    (hB_meas : ∀ i s, MeasurableSet (B i s)) (hA_disj : Pairwise (Disjoint on A))
    (hB_disj : ∀ i, Pairwise (Disjoint on B i)) (hB_union : ∀ i, (⋃ s, B i s) = A i) :
    ∫ ω, kernelQuadForm μ K ((roundedBoolSet B ω).indicator 1)
        ∂bernoulliProdMeasure (fun p : ι × Fin m ↦ ⟨a p.1, ha p.1⟩) =
      kernelQuadForm μ K (fun x ↦ ∑ i, a i * (A i).indicator 1 x) +
        roundingDiagError μ K a B := by
  let pParam : ι × Fin m → unitInterval := fun p ↦ ⟨a p.1, ha p.1⟩
  let g : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hg : Measurable g := measurable_of_countable g
  let ξ : ι × Fin m → (ι × Fin m → Bool) → ℝ := fun p ω ↦ g (ω p)
  have hfun : (fun ω ↦ kernelQuadForm μ K ((roundedBoolSet B ω).indicator 1)) =
      fun ω ↦ kernelQuadForm μ K ((roundedSet B (fun p ↦ ξ p ω)).indicator 1) := by
    ext ω
    rw [roundedBoolSet_eq_roundedSet]
  have hξ_meas : ∀ p, Measurable (ξ p) := fun p ↦ hg.comp (measurable_pi_apply p)
  have hξ_01 : ∀ p ω, ξ p ω = 0 ∨ ξ p ω = 1 := fun p ω ↦ by
    cases ω p <;> simp [ξ, g]
  have hξ_indep : iIndepFun ξ (bernoulliProdMeasure pParam) :=
    (iIndepFun_eval_bernoulliProdMeasure pParam).comp (fun _ ↦ g) (fun _ ↦ hg)
  have hξ_prob : ∀ i s, (bernoulliProdMeasure pParam).real {ω | ξ (i, s) ω = 1} = a i := by
    intro i s
    have hset : {ω : ι × Fin m → Bool | ξ (i, s) ω = 1} = {ω | ω (i, s) = true} := by
      ext ω
      cases ω (i, s) <;> simp [ξ, g]
    rw [hset, bernoulliProdMeasure_real_eval_true]
  rw [hfun]
  exact integral_kernelQuadForm_roundedSet_of_iIndepFun hK hB_meas hA_disj hB_disj hB_union
    hξ_meas hξ_01 hξ_indep hξ_prob

end RoundingIdentity

/-! ### Diagonal rounding error bounds -/

section ErrorBounds

/-- First inequality of the diagonal error bound: when `a i ∈ [0, 1]`, `m ≠ 0`, and every piece
satisfies `μ.real (B i s) = μ.real (A i) / m`,
`|roundingDiagError μ K a B| ≤ (‖K‖_∞ / m) * ∑ i, a i * (1 - a i) * μ.real (A i) ^ 2`. -/
theorem abs_roundingDiagError_le_sum_mul_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {K : Ω → Ω → ℝ} (hK : MemLp (uncurry K) ⊤ (μ.prod μ))
    {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, a i ∈ Icc 0 1) {m : ℕ} (hm : m ≠ 0)
    {A : ι → Set Ω} {B : ι → Fin m → Set Ω}
    (hB_eq : ∀ i s, μ.real (B i s) = μ.real (A i) / m) :
    |roundingDiagError μ K a B| ≤
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / m *
        ∑ i, a i * (1 - a i) * μ.real (A i) ^ 2 := by
  let M : ℝ := (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal
  have hm_real : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [roundingDiagError_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have ha_nonneg : 0 ≤ a i * (1 - a i) :=
    mul_nonneg (ha i).1 (sub_nonneg.mpr (ha i).2)
  have hsum_piece :
      |∑ s : Fin m, kernelRectIntegral μ K (B i s) (B i s)| ≤
        M / m * μ.real (A i) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle :
        (∑ s : Fin m, |kernelRectIntegral μ K (B i s) (B i s)|) ≤
          ∑ _s : Fin m, M * (μ.real (A i) / m) ^ 2 := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      simpa only [hB_eq i s] using abs_kernelRectIntegral_self_le hK (B i s)
    refine hle.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_real]
  rw [abs_mul, abs_of_nonneg ha_nonneg]
  calc
    a i * (1 - a i) * |∑ s : Fin m, kernelRectIntegral μ K (B i s) (B i s)| ≤
        a i * (1 - a i) * (M / m * μ.real (A i) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum_piece ha_nonneg
    _ = M / m * (a i * (1 - a i) * μ.real (A i) ^ 2) := by ring

/-- Second inequality of the diagonal error bound: using `a i * (1 - a i) ≤ 1 / 4`,
`(‖K‖_∞ / m) * ∑ i, a i * (1 - a i) * μ.real (A i) ^ 2` is bounded above by
`(‖K‖_∞ / (4 * m)) * ∑ i, μ.real (A i) ^ 2`. -/
theorem sum_mul_one_sub_sq_le_quarter {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) {ι : Type*} [Fintype ι] (a : ι → ℝ) (A : ι → Set Ω) (m : ℕ) :
    (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / m *
        ∑ i, a i * (1 - a i) * μ.real (A i) ^ 2 ≤
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) *
        ∑ i, μ.real (A i) ^ 2 := by
  let M : ℝ := (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal
  have hM_div : 0 ≤ M / m := div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg m)
  have hsum :
      (∑ i, a i * (1 - a i) * μ.real (A i) ^ 2) ≤
        (1 / 4 : ℝ) * ∑ i, μ.real (A i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hquarter : a i * (1 - a i) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (a i - 1 / 2)]
    exact mul_le_mul_of_nonneg_right hquarter (sq_nonneg (μ.real (A i)))
  have hrew : M / (4 * (m : ℝ)) = M / m * (1 / 4) := by
    rw [div_mul_eq_div_div, div_right_comm, div_eq_mul_one_div]
  rw [hrew, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum hM_div

/-- Third inequality of the diagonal error bound on a finite measure space: for pairwise disjoint
measurable sets `A i`,
`(‖K‖_∞ / (4 * m)) * ∑ i, μ.real (A i) ^ 2 ≤ (‖K‖_∞ / (4 * m)) * μ.real Set.univ ^ 2`. -/
theorem quarter_sum_measureReal_sq_le_mul_univ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (K : Ω → Ω → ℝ) {ι : Type*} [Fintype ι] {A : ι → Set Ω}
    (hA_meas : ∀ i, MeasurableSet (A i)) (hA_disj : Pairwise (Disjoint on A)) (m : ℕ) :
    (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) * ∑ i, μ.real (A i) ^ 2 ≤
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) * μ.real univ ^ 2 := by
  have hcoeff : 0 ≤ (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) :=
    div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hsq_sum : (∑ i, μ.real (A i) ^ 2) ≤ (∑ i, μ.real (A i)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j ↦ μ.real (A i) * μ.real (A j))
      (fun j _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg) (Finset.mem_univ i)
  have hsum_le_univ : (∑ i, μ.real (A i)) ≤ μ.real univ := by
    rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij) (fun i _ ↦ hA_meas i)]
    exact measureReal_mono (subset_univ _)
  have hsum_nonneg : 0 ≤ ∑ i, μ.real (A i) :=
    Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hsq_le_univ : (∑ i, μ.real (A i)) ^ 2 ≤ μ.real univ ^ 2 :=
    pow_le_pow_left₀ hsum_nonneg hsum_le_univ 2
  exact mul_le_mul_of_nonneg_left (hsq_sum.trans hsq_le_univ) hcoeff

/-- Probability-space specialization of `quarter_sum_measureReal_sq_le_mul_univ`: for pairwise
disjoint measurable sets `A i` on a probability space,
`(‖K‖_∞ / (4 * m)) * ∑ i, μ.real (A i) ^ 2 ≤ ‖K‖_∞ / (4 * m)`. -/
theorem quarter_sum_measureReal_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : Ω → Ω → ℝ) {ι : Type*} [Fintype ι] {A : ι → Set Ω}
    (hA_meas : ∀ i, MeasurableSet (A i)) (hA_disj : Pairwise (Disjoint on A)) (m : ℕ) :
    (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) * ∑ i, μ.real (A i) ^ 2 ≤
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) := by
  simpa using quarter_sum_measureReal_sq_le_mul_univ μ K hA_meas hA_disj m

/-- Composed finite-measure bound on `|roundingDiagError|`: when `a i ∈ [0, 1]`, `m ≠ 0`, and
`μ.real (B i s) = μ.real (A i) / m`,
`|roundingDiagError μ K a B| ≤ (‖K‖_∞ / (4 * m)) * ∑ i, μ.real (A i) ^ 2`. -/
theorem abs_roundingDiagError_le_quarter_sum_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {K : Ω → Ω → ℝ} (hK : MemLp (uncurry K) ⊤ (μ.prod μ))
    {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, a i ∈ Icc 0 1) {m : ℕ} (hm : m ≠ 0)
    {A : ι → Set Ω} {B : ι → Fin m → Set Ω}
    (hB_eq : ∀ i s, μ.real (B i s) = μ.real (A i) / m) :
    |roundingDiagError μ K a B| ≤
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) * ∑ i, μ.real (A i) ^ 2 :=
  (abs_roundingDiagError_le_sum_mul_sq hK ha hm hB_eq).trans
    (sum_mul_one_sub_sq_le_quarter μ K a A m)

/-- Composed probability-space bound on `|roundingDiagError|`: for pairwise disjoint measurable
sets `A i` with `a i ∈ [0, 1]`, `m ≠ 0`, and `μ.real (B i s) = μ.real (A i) / m`,
`|roundingDiagError μ K a B| ≤ ‖K‖_∞ / (4 * m)`. -/
theorem abs_roundingDiagError_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : Ω → Ω → ℝ} (hK : MemLp (uncurry K) ⊤ (μ.prod μ))
    {ι : Type*} [Fintype ι] {A : ι → Set Ω} (hA_meas : ∀ i, MeasurableSet (A i))
    (hA_disj : Pairwise (Disjoint on A)) {a : ι → ℝ} (ha : ∀ i, a i ∈ Icc 0 1)
    {m : ℕ} (hm : m ≠ 0) {B : ι → Fin m → Set Ω}
    (hB_eq : ∀ i s, μ.real (B i s) = μ.real (A i) / m) :
    |roundingDiagError μ K a B| ≤
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) :=
  (abs_roundingDiagError_le_quarter_sum_sq hK ha hm hB_eq).trans
    (quarter_sum_measureReal_sq_le μ K hA_meas hA_disj m)

/-- **Rounding identity and diagonal error chain**: combines the Bernoulli rounding expectation
identity with the three-step upper bound chain on `|roundingDiagError μ K a B|` for an
equal-measure subdivision of pairwise disjoint measurable level sets on a probability space. -/
theorem rounding_identity_and_error_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : Ω → Ω → ℝ} (hK : MemLp (uncurry K) ⊤ (μ.prod μ))
    {ι : Type*} [Fintype ι] {A : ι → Set Ω} (hA_disj : Pairwise (Disjoint on A))
    {a : ι → ℝ} (ha : ∀ i, a i ∈ Icc 0 1) {m : ℕ} (hm : m ≠ 0) {B : ι → Fin m → Set Ω}
    (hB_meas : ∀ i s, MeasurableSet (B i s)) (hB_disj : ∀ i, Pairwise (Disjoint on B i))
    (hB_union : ∀ i, (⋃ s, B i s) = A i) (hB_eq : ∀ i s, μ.real (B i s) = μ.real (A i) / m) :
    (∫ ω, kernelQuadForm μ K ((roundedBoolSet B ω).indicator 1)
        ∂bernoulliProdMeasure (fun p : ι × Fin m ↦ ⟨a p.1, ha p.1⟩) =
      kernelQuadForm μ K (fun x ↦ ∑ i, a i * (A i).indicator 1 x) +
        roundingDiagError μ K a B) ∧
    |roundingDiagError μ K a B| ≤
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / m *
        ∑ i, a i * (1 - a i) * μ.real (A i) ^ 2 ∧
    (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / m *
        ∑ i, a i * (1 - a i) * μ.real (A i) ^ 2 ≤
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) * ∑ i, μ.real (A i) ^ 2 ∧
    (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) * ∑ i, μ.real (A i) ^ 2 ≤
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) := by
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ by
    rw [← hB_union i]
    exact MeasurableSet.iUnion (hB_meas i)
  exact ⟨integral_kernelQuadForm_roundedBoolSet_bernoulliProdMeasure hK ha hB_meas hA_disj hB_disj
      hB_union,
    abs_roundingDiagError_le_sum_mul_sq hK ha hm hB_eq,
    sum_mul_one_sub_sq_le_quarter μ K a A m,
    quarter_sum_measureReal_sq_le μ K hA_meas hA_disj m⟩

end ErrorBounds

/-! ### Quantitative and asymptotic simple-function copositivity on atomless spaces -/

section SimpleFunctionCopositivity

/-- Finite-scale quantitative lower bound on `kernelQuadForm` for `[0, 1]`-weighted sums of
pairwise disjoint measurable indicators over an atomless finite measure space: if `q(1_U) ≥ 0`
for every measurable `U`, then for every `m ≠ 0`,
`-((‖K‖_∞ / (4 * m)) * ∑ i, μ.real (A i) ^ 2) ≤ q(∑ i, a i * 1_{A i})`. -/
theorem neg_div_four_mul_sum_sq_le_kernelQuadForm_sum_indicator {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ] {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ))
    (hind : ∀ U : Set Ω, MeasurableSet U → 0 ≤ kernelQuadForm μ K (U.indicator 1))
    {ι : Type*} [Fintype ι] {A : ι → Set Ω} (hA_meas : ∀ i, MeasurableSet (A i))
    (hA_disj : Pairwise (Disjoint on A)) {a : ι → ℝ} (ha : ∀ i, a i ∈ Icc 0 1)
    {m : ℕ} (hm : m ≠ 0) :
    -((eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) * ∑ i, μ.real (A i) ^ 2) ≤
      kernelQuadForm μ K (fun x ↦ ∑ i, a i * (A i).indicator 1 x) := by
  choose B hB_meas hB_disj hB_union _ hB_real using
    fun i ↦ exists_measurable_partition_eq_div (μ := μ) (hA_meas i) hm
  have hident := integral_kernelQuadForm_roundedBoolSet_bernoulliProdMeasure
    hK ha hB_meas hA_disj hB_disj hB_union
  have hexp_nonneg :
      0 ≤ ∫ ω, kernelQuadForm μ K ((roundedBoolSet B ω).indicator 1)
          ∂bernoulliProdMeasure (fun p : ι × Fin m ↦ ⟨a p.1, ha p.1⟩) :=
    integral_nonneg fun ω ↦ hind (roundedBoolSet B ω) (measurableSet_roundedBoolSet hB_meas ω)
  have herr_le :
      roundingDiagError μ K a B ≤
        (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) * ∑ i, μ.real (A i) ^ 2 :=
    (le_abs_self _).trans (abs_roundingDiagError_le_quarter_sum_sq hK ha hm hB_real)
  linarith

/-- On an atomless finite measure space, if `q(1_U) ≥ 0` for every measurable `U`, then
`0 ≤ q(∑ i, a i * 1_{A i})` for every `[0, 1]`-weighted sum of pairwise disjoint measurable
indicators. -/
theorem kernelQuadForm_sum_indicator_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ))
    (hind : ∀ U : Set Ω, MeasurableSet U → 0 ≤ kernelQuadForm μ K (U.indicator 1))
    {ι : Type*} [Fintype ι] {A : ι → Set Ω} (hA_meas : ∀ i, MeasurableSet (A i))
    (hA_disj : Pairwise (Disjoint on A)) {a : ι → ℝ} (ha : ∀ i, a i ∈ Icc 0 1) :
    0 ≤ kernelQuadForm μ K (fun x ↦ ∑ i, a i * (A i).indicator 1 x) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let C : ℝ := (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal * ∑ i, μ.real (A i) ^ 2
  obtain ⟨k, hk⟩ := exists_nat_gt (C / ε)
  let m : ℕ := k + 1
  have hm : m ≠ 0 := Nat.succ_ne_zero k
  have hm_pos : (0 : ℝ) < 4 * (m : ℝ) := by positivity
  have hC_lt : C < (4 * (m : ℝ)) * ε := by
    have hk' : C < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    have hkm : (k : ℝ) ≤ 4 * (m : ℝ) := by
      push_cast [m]
      linarith
    exact hk'.trans_le (mul_le_mul_of_nonneg_right hkm hε.le)
  have hdiv_le :
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) * ∑ i, μ.real (A i) ^ 2 ≤ ε := by
    have heq :
        (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) * ∑ i, μ.real (A i) ^ 2 =
          C / (4 * (m : ℝ)) := by
      dsimp only [C]
      ring
    rw [heq, div_le_iff₀ hm_pos]
    linarith
  have hq := neg_div_four_mul_sum_sq_le_kernelQuadForm_sum_indicator
    hK hind hA_meas hA_disj ha hm
  linarith

private lemma simpleFunc_eq_sum_range_indicator {Ω : Type*} [MeasurableSpace Ω]
    (f : SimpleFunc Ω ℝ) :
    (f : Ω → ℝ) = fun x ↦ ∑ y : f.range, (y : ℝ) * (f ⁻¹' {(y : ℝ)}).indicator 1 x := by
  classical
  ext x
  let y₀ : f.range := ⟨f x, f.mem_range_self x⟩
  rw [Finset.sum_eq_single y₀ (fun y _ hy ↦ ?_) (fun hy₀ ↦ (hy₀ (Finset.mem_univ y₀)).elim)]
  · have hx₀ : x ∈ f ⁻¹' {(y₀ : ℝ)} := rfl
    rw [indicator_of_mem hx₀, Pi.one_apply, mul_one]
  · have hne : (y : ℝ) ≠ f x := fun h ↦ hy (Subtype.ext h)
    have hx_not : x ∉ f ⁻¹' {(y : ℝ)} := fun hx ↦ hne hx.symm
    simp [indicator_of_notMem hx_not]

/-- Finite-scale quantitative lower bound on `kernelQuadForm` for any `[0, 1]`-valued simple
function `f : SimpleFunc Ω ℝ` on an atomless probability space: if `q(1_U) ≥ 0` for all
measurable `U`, then `-(‖K‖_∞ / (4 * m)) ≤ q(f)` for every `m ≠ 0`. -/
theorem neg_div_four_mul_le_kernelQuadForm_simpleFunc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [IsAtomless μ] {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ))
    (hind : ∀ U : Set Ω, MeasurableSet U → 0 ≤ kernelQuadForm μ K (U.indicator 1))
    {f : SimpleFunc Ω ℝ} (hf : ∀ x, f x ∈ Icc 0 1) {m : ℕ} (hm : m ≠ 0) :
    -((eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m)) ≤ kernelQuadForm μ K f := by
  have hA_meas : ∀ y : f.range, MeasurableSet (f ⁻¹' {(y : ℝ)}) :=
    fun y ↦ f.measurableSet_fiber (y : ℝ)
  have hA_disj : Pairwise (Disjoint on fun y : f.range ↦ f ⁻¹' {(y : ℝ)}) :=
    fun y₁ y₂ hy ↦ (disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hy)).preimage f
  have ha : ∀ y : f.range, (y : ℝ) ∈ Icc 0 1 := by
    intro y
    obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp y.2
    exact hx ▸ hf x
  have hq := neg_div_four_mul_sum_sq_le_kernelQuadForm_sum_indicator
    hK hind hA_meas hA_disj ha hm
  have hle := quarter_sum_measureReal_sq_le μ K hA_meas hA_disj m
  rw [simpleFunc_eq_sum_range_indicator f]
  linarith

/-- **Simple-function kernel copositivity**: on an atomless finite measure space, if
`K ∈ L^∞(μ.prod μ)` satisfies `0 ≤ kernelQuadForm μ K (U.indicator 1)` for every measurable set
`U`, then `0 ≤ kernelQuadForm μ K f` for every simple measurable function `f : SimpleFunc Ω ℝ`
taking values in `[0, 1]`. -/
theorem kernelQuadForm_simpleFunc_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ))
    (hind : ∀ U : Set Ω, MeasurableSet U → 0 ≤ kernelQuadForm μ K (U.indicator 1))
    {f : SimpleFunc Ω ℝ} (hf : ∀ x, f x ∈ Icc 0 1) :
    0 ≤ kernelQuadForm μ K f := by
  have hA_meas : ∀ y : f.range, MeasurableSet (f ⁻¹' {(y : ℝ)}) :=
    fun y ↦ f.measurableSet_fiber (y : ℝ)
  have hA_disj : Pairwise (Disjoint on fun y : f.range ↦ f ⁻¹' {(y : ℝ)}) :=
    fun y₁ y₂ hy ↦ (disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hy)).preimage f
  have ha : ∀ y : f.range, (y : ℝ) ∈ Icc 0 1 := by
    intro y
    obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp y.2
    exact hx ▸ hf x
  rw [simpleFunc_eq_sum_range_indicator f]
  exact kernelQuadForm_sum_indicator_nonneg hK hind hA_meas hA_disj ha

end SimpleFunctionCopositivity

end Papers.arxiv_2609_19014
