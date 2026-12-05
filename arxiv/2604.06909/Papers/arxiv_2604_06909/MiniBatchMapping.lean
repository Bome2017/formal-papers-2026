module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hideaki Iiduka, "Mini-Batch Stochastic Krasnosel'skiĭ-Mann Algorithm for Nonexpansive Fixed Point
Problems", arXiv:2604.06909 (v1), https://arxiv.org/abs/2604.06909. Original paper copyright (c)
2026 Hideaki Iiduka, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2604_06909.ProblemAndExamples

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Mini-Batch Stochastic Mapping and Variance/Approximation Properties

Formalizes the mini-batch stochastic mapping `T_ξ(x) = (1 / b) ∑_{i=1}^b T_{ξ_i}(x)` and
Proposition 1 from Section 2.2 of Hideaki Iiduka, *Mini-Batch Stochastic Krasnosel'skiĭ-Mann
Algorithm for Nonexpansive Fixed Point Problems* (`arXiv:2604.06909v1`), together with the
conditional-expectation disintegration bridge for finite-range `ℱ_k`-measurable iterates.

## Main declarations

- **Mini-batch stochastic mapping and i.i.d. sampling**:
  `Papers.arxiv_2604_06909.miniBatchMap`,
  `Papers.arxiv_2604_06909.miniBatchMap_def`,
  `Papers.arxiv_2604_06909.miniBatchMap_apply`,
  `Papers.arxiv_2604_06909.IsIIDWithWeights`.
- **Proposition 1 (unbiasedness, variance bound, and approximate nonexpansivity)**:
  `Papers.arxiv_2604_06909.integral_miniBatchMap`,
  `Papers.arxiv_2604_06909.integral_norm_miniBatchMap_sub_expectedMap_sq_le`,
  `Papers.arxiv_2604_06909.integral_norm_miniBatchMap_sub_expectedMap_of_ne_sq_le`,
  `Papers.arxiv_2604_06909.norm_sub_expectedMap_sq_le_integral_miniBatchMap`,
  `Papers.arxiv_2604_06909.integral_norm_sub_miniBatchMap_sq_le`,
  `Papers.arxiv_2604_06909.integral_norm_sub_miniBatchMap_le`.
- **Conditional expectation bridge**:
  `Papers.arxiv_2604_06909.condExp_comp_of_finiteRange_of_indep`.

## Source correspondence

Read against `iiduka2026_v1.tex` (`arXiv:2604.06909v1`):

- Mini-batch stochastic mapping `\label{mini_batch}` (lines 364–367):
  `miniBatchMap`.
- Proposition 1(i) (`\label{prop:1}`(i), line 373):
  `integral_miniBatchMap`.
- Proposition 1(ii) (`\label{prop:1}`(ii), line 374):
  `integral_norm_miniBatchMap_sub_expectedMap_sq_le`.
- Approximate nonexpansivity `\label{app_nonexp}` (lines 378–382):
  `integral_norm_miniBatchMap_sub_expectedMap_of_ne_sq_le`.
- Residual second-moment sandwich `\label{app_nonexp_1}` (lines 384–388):
  `norm_sub_expectedMap_sq_le_integral_miniBatchMap`,
  `integral_norm_sub_miniBatchMap_sq_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_06909

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace ENNReal

/-! ### 1. Mini-Batch Stochastic Mapping Definition -/

/-- Mini-batch stochastic mapping `T_ξ(x) = (1 / b) ∑_{j=0}^{b-1} T_{ξ_j}(x)`. -/
noncomputable def miniBatchMap {ι H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : ι → H → H) (b : ℕ) (ξ : Fin b → ι) (x : H) : H :=
  (1 / (b : ℝ)) • ∑ j : Fin b, T (ξ j) x

theorem miniBatchMap_def {ι H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : ι → H → H) (b : ℕ) (ξ : Fin b → ι) (x : H) :
    miniBatchMap T b ξ x = (1 / (b : ℝ)) • ∑ j : Fin b, T (ξ j) x := rfl

@[simp, grind =]
theorem miniBatchMap_apply {ι H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : ι → H → H) (b : ℕ) (ξ : Fin b → ι) (x : H) :
    miniBatchMap T b ξ x = (1 / (b : ℝ)) • ∑ j : Fin b, T (ξ j) x := rfl

/-- A tuple of `b` random variables `ξ : Fin b → Ω → ι` is i.i.d. with probability weight
function `p : ι → ℝ` if the coordinates are mutually independent, measurable, and each has law
`P.real {ω | ξ j ω = i} = p i`. -/
def IsIIDWithWeights {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    (P : Measure Ω) (p : ι → ℝ) {b : ℕ} (ξ : Fin b → Ω → ι) : Prop :=
  iIndepFun ξ P ∧ (∀ j, Measurable (ξ j)) ∧ ∀ j i, P.real {ω | ξ j ω = i} = p i

/-! ### 2. Internal Integrability and Finite-Sum Helpers -/

private lemma integrable_comp_fintype {Ω α E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Z : Ω → α} (hZ : Measurable Z) (g : α → E) :
    Integrable (fun ω ↦ g (Z ω)) P := by
  have := Fintype.ofFinite α
  let C : ℝ := ∑ a : α, ‖g a‖
  refine Integrable.of_bound ((measurable_of_countable g).comp hZ).aestronglyMeasurable C ?_
  filter_upwards with ω
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (Z ω))

private lemma integrable_finset_sum_apply {Ω α E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E]
    (s : Finset α) {f : α → Ω → E} (hf : ∀ a ∈ s, Integrable (f a) P) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_apply {Ω α E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) {f : α → Ω → E} (hf : ∀ a ∈ s, Integrable (f a) P) :
    ∫ ω, (∑ a ∈ s, f a ω) ∂P = ∑ a ∈ s, ∫ ω, f a ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_apply s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma sq_integral_le_integral_sq_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Integrable f P) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  set m : ℝ := ∫ ω, f ω ∂P
  have h1 : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) P := hf2.sub (hf.const_mul (2 * m))
  have hnonneg : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : ∫ ω, (f ω - m) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) - m ^ 2 := by
    have hfun : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * m * f ω) + m ^ 2 := by
      ext ω; ring
    rw [hfun, integral_add h1 (integrable_const _), integral_sub hf2 (hf.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp [m]
    ring
  linarith

/-! ### 3. Expectation and Variance of Discrete Random Variables -/

section DiscreteExpectation

variable {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
  [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Expectation of `φ ∘ Y` for a discrete random variable `Y : Ω → ι` with law `p`. -/
theorem integral_comp_of_law {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ι → ℝ} {Y : Ω → ι} (hY_meas : Measurable Y)
    (hY_law : ∀ i, P.real {ω | Y ω = i} = p i) (φ : ι → E) :
    ∫ ω, φ (Y ω) ∂P = ∑ i, p i • φ i := by
  have hdecomp : (fun ω ↦ φ (Y ω)) =
      fun ω ↦ ∑ i : ι, (Y ⁻¹' {i}).indicator (fun _ ↦ φ i) ω := by
    ext ω
    rw [Finset.sum_eq_single_of_mem (Y ω) (Finset.mem_univ _) (fun i _ hne ↦
      Set.indicator_of_notMem (by simp [hne.symm]) _),
      Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton (Y ω)))]
  have hint : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable ((Y ⁻¹' {i}).indicator (fun _ ↦ φ i)) P := fun i _ ↦
    (integrable_const (φ i)).indicator (hY_meas (measurableSet_singleton i))
  rw [hdecomp, integral_finset_sum_apply _ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const (φ i) (hY_meas (measurableSet_singleton i))]
  exact congrArg (· • φ i) (hY_law i)

/-- Second moment of `‖T (Y ω) x - expectedMap p T x‖` equals `varianceMap p T x`. -/
theorem integral_norm_sub_expectedMap_sq_of_law {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ι → ℝ} {Y : Ω → ι} (hY_meas : Measurable Y)
    (hY_law : ∀ i, P.real {ω | Y ω = i} = p i) (T : ι → H → H) (x : H) :
    ∫ ω, ‖T (Y ω) x - expectedMap p T x‖ ^ 2 ∂P = varianceMap p T x := by
  rw [integral_comp_of_law hY_meas hY_law (fun i ↦ ‖T i x - expectedMap p T x‖ ^ 2),
    varianceMap_apply]
  simp [smul_eq_mul]

end DiscreteExpectation

/-! ### 4. Proposition 1: Unbiasedness, Variance Bound, and Approximate Nonexpansivity -/

section Proposition1

variable {Ω ι H : Type*} [MeasurableSpace Ω] [Fintype ι]
  [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- **Proposition 1(i)** (`\label{prop:1}`(i)): for `b > 0` and i.i.d. samples `ξ_1, ..., ξ_b`
with weights `p`, `𝔼_ξ[T_ξ(x)] = T(x)`. -/
theorem integral_miniBatchMap {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ι → ℝ} {T : ι → H → H}
    {b : ℕ} (hb : 0 < b) {ξ : Fin b → Ω → ι} (hξ : IsIIDWithWeights P p ξ) (x : H) :
    ∫ ω, miniBatchMap T b (fun j ↦ ξ j ω) x ∂P = expectedMap p T x := by
  simp only [miniBatchMap_apply, integral_smul]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin b)),
      Integrable (fun ω ↦ T (ξ j ω) x) P := fun j _ ↦
    integrable_comp_fintype (hξ.2.1 j) (fun i ↦ T i x)
  rw [integral_finset_sum_apply _ hint]
  have hterm : ∀ j : Fin b, ∫ ω, T (ξ j ω) x ∂P = expectedMap p T x := fun j ↦ by
    rw [integral_comp_of_law (hξ.2.1 j) (hξ.2.2 j) (fun i ↦ T i x), expectedMap_apply]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have h1 : (1 / (b : ℝ)) * (b : ℝ) = 1 := by field_simp [hb_ne]
  rw [h1, one_smul]

/-- **Proposition 1(ii)** (`\label{prop:1}`(ii)): for `b > 0`, i.i.d. samples `ξ_1, ..., ξ_b`
with weights `p`, and variance bound `𝕍_ξ[T_ξ(x)] ≤ σ^2`,
`𝔼_ξ[‖T_ξ(x) - T(x)‖^2] ≤ σ^2 / b`. -/
theorem integral_norm_miniBatchMap_sub_expectedMap_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H}
    {b : ℕ} (hb : 0 < b) {ξ : Fin b → Ω → ι} (hξ : IsIIDWithWeights P p ξ)
    {σ : ℝ} {x : H} (hσ : varianceMap p T x ≤ σ ^ 2) :
    ∫ ω, ‖miniBatchMap T b (fun j ↦ ξ j ω) x - expectedMap p T x‖ ^ 2 ∂P ≤
      σ ^ 2 / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
  let U : Fin b → Ω → H := fun j ω ↦ T (ξ j ω) x - expectedMap p T x
  have hU_int : ∀ j, Integrable (U j) P := fun j ↦
    integrable_comp_fintype (hξ.2.1 j) (fun i ↦ T i x - expectedMap p T x)
  have hU_mean : ∀ j, ∫ ω, U j ω ∂P = 0 := fun j ↦ by
    change ∫ ω, (T (ξ j ω) x - expectedMap p T x) ∂P = 0
    rw [integral_comp_of_law (hξ.2.1 j) (hξ.2.2 j) (fun i ↦ T i x - expectedMap p T x)]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp.2, one_smul,
      expectedMap_apply, sub_self]
  have hdiff : ∀ ω, miniBatchMap T b (fun j ↦ ξ j ω) x - expectedMap p T x =
      (1 / (b : ℝ)) • ∑ j : Fin b, U j ω := fun ω ↦ by
    simp only [miniBatchMap_apply, U, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have h1 : (1 / (b : ℝ)) * (b : ℝ) = 1 := by field_simp [hb_ne]
    rw [h1, one_smul]
  have hsq : ∀ ω, ‖miniBatchMap T b (fun j ↦ ξ j ω) x - expectedMap p T x‖ ^ 2 =
      (1 / (b : ℝ) ^ 2) *
        ((∑ j : Fin b, ‖U j ω‖ ^ 2) +
          ∑ j : Fin b, ∑ k ∈ Finset.univ.erase j, ⟪U j ω, U k ω⟫_ℝ) := fun ω ↦ by
    rw [hdiff ω, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    · ring
    · have hrow : ∀ j : Fin b, ⟪U j ω, ∑ k : Fin b, U k ω⟫_ℝ =
          ‖U j ω‖ ^ 2 + ∑ k ∈ Finset.univ.erase j, ⟪U j ω, U k ω⟫_ℝ := fun j ↦ by
        rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
          real_inner_self_eq_norm_sq]
      simp_rw [hrow, Finset.sum_add_distrib]
  have hdiag_int : ∀ j ∈ (Finset.univ : Finset (Fin b)),
      Integrable (fun ω ↦ ‖U j ω‖ ^ 2) P := fun j _ ↦
    integrable_comp_fintype (hξ.2.1 j) (fun i ↦ ‖T i x - expectedMap p T x‖ ^ 2)
  have hoff_int : ∀ j ∈ (Finset.univ : Finset (Fin b)),
      ∀ k ∈ Finset.univ.erase j, Integrable (fun ω ↦ ⟪U j ω, U k ω⟫_ℝ) P := fun j _ k _ ↦
    integrable_comp_fintype ((hξ.2.1 j).prodMk (hξ.2.1 k))
      (fun q : ι × ι ↦ ⟪T q.1 x - expectedMap p T x, T q.2 x - expectedMap p T x⟫_ℝ)
  have hoff_zero : ∀ j : Fin b, ∀ k ∈ Finset.univ.erase j,
      ∫ ω, ⟪U j ω, U k ω⟫_ℝ ∂P = 0 := by
    intro j k hk
    have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    have hind : IndepFun (U j) (U k) P :=
      (hξ.1.indepFun hjk).comp (measurable_of_countable (fun i ↦ T i x - expectedMap p T x))
        (measurable_of_countable (fun i ↦ T i x - expectedMap p T x))
    have hbil := hind.integral_bilin (hU_int j) (hU_int k) (innerSL ℝ)
    rw [innerSL_apply_apply, hU_mean j, inner_zero_left] at hbil
    exact hbil
  have hsum_off_int : ∀ j ∈ (Finset.univ : Finset (Fin b)),
      Integrable (fun ω ↦ ∑ k ∈ Finset.univ.erase j, ⟪U j ω, U k ω⟫_ℝ) P := fun j hj ↦
    integrable_finset_sum_apply _ (hoff_int j hj)
  have hint_expand : ∫ ω, ‖miniBatchMap T b (fun j ↦ ξ j ω) x - expectedMap p T x‖ ^ 2 ∂P =
      (1 / (b : ℝ) ^ 2) * ∑ j : Fin b, varianceMap p T x := by
    simp_rw [hsq]
    have hdiag_sum_int : Integrable (fun ω ↦ ∑ j : Fin b, ‖U j ω‖ ^ 2) P :=
      integrable_finset_sum_apply _ hdiag_int
    have hoff_sum_int : Integrable
        (fun ω ↦ ∑ j : Fin b, ∑ k ∈ Finset.univ.erase j, ⟪U j ω, U k ω⟫_ℝ) P :=
      integrable_finset_sum_apply _ hsum_off_int
    rw [integral_const_mul, integral_add hdiag_sum_int hoff_sum_int,
      integral_finset_sum_apply _ hdiag_int, integral_finset_sum_apply _ hsum_off_int]
    have hoff_sum : ∑ j : Fin b, ∫ ω, ∑ k ∈ Finset.univ.erase j, ⟪U j ω, U k ω⟫_ℝ ∂P = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [integral_finset_sum_apply _ (hoff_int j hj)]
      exact Finset.sum_eq_zero fun k hk ↦ hoff_zero j k hk
    rw [hoff_sum, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact integral_norm_sub_expectedMap_sq_of_law (hξ.2.1 j) (hξ.2.2 j) T x
  rw [hint_expand, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    (1 / (b : ℝ) ^ 2) * ((b : ℝ) * varianceMap p T x)
        ≤ (1 / (b : ℝ) ^ 2) * ((b : ℝ) * σ ^ 2) := by
      gcongr
    _ = σ ^ 2 / (b : ℝ) := by field_simp [hb_ne]

/-- **Approximate nonexpansivity** (`\label{app_nonexp}`, lines 378–382):
`𝔼_ξ[‖T_ξ(x) - T(y)‖^2] ≤ ‖x - y‖^2 + σ^2 / b`. -/
theorem integral_norm_miniBatchMap_sub_expectedMap_of_ne_sq_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H} (hT : IsNonexpansiveFamily T)
    {b : ℕ} (hb : 0 < b) {ξ : Fin b → Ω → ι} (hξ : IsIIDWithWeights P p ξ)
    {σ : ℝ} {x : H} (hσ : varianceMap p T x ≤ σ ^ 2) (y : H) :
    ∫ ω, ‖miniBatchMap T b (fun j ↦ ξ j ω) x - expectedMap p T y‖ ^ 2 ∂P ≤
      ‖x - y‖ ^ 2 + σ ^ 2 / (b : ℝ) := by
  have hξ_tuple : Measurable (fun ω (j : Fin b) ↦ ξ j ω) := measurable_pi_iff.mpr hξ.2.1
  let M : Ω → H := fun ω ↦ miniBatchMap T b (fun j ↦ ξ j ω) x
  have hM_int : Integrable M P :=
    integrable_comp_fintype hξ_tuple (fun v : Fin b → ι ↦ miniBatchMap T b v x)
  have hM_sq_int : Integrable (fun ω ↦ ‖M ω - expectedMap p T x‖ ^ 2) P :=
    integrable_comp_fintype hξ_tuple
      (fun v : Fin b → ι ↦ ‖miniBatchMap T b v x - expectedMap p T x‖ ^ 2)
  have hcross_int : Integrable (fun ω ↦ ⟪M ω - expectedMap p T x,
      expectedMap p T x - expectedMap p T y⟫_ℝ) P :=
    integrable_comp_fintype hξ_tuple (fun v : Fin b → ι ↦
      ⟪miniBatchMap T b v x - expectedMap p T x, expectedMap p T x - expectedMap p T y⟫_ℝ)
  have h12_int : Integrable (fun ω ↦ ‖M ω - expectedMap p T x‖ ^ 2 +
      2 * ⟪M ω - expectedMap p T x, expectedMap p T x - expectedMap p T y⟫_ℝ) P :=
    hM_sq_int.add (hcross_int.const_mul 2)
  have hdecomp : ∀ ω, ‖M ω - expectedMap p T y‖ ^ 2 =
      (‖M ω - expectedMap p T x‖ ^ 2 +
        2 * ⟪M ω - expectedMap p T x, expectedMap p T x - expectedMap p T y⟫_ℝ) +
        ‖expectedMap p T x - expectedMap p T y‖ ^ 2 := fun ω ↦ by
    have hsplit : M ω - expectedMap p T y =
        (M ω - expectedMap p T x) + (expectedMap p T x - expectedMap p T y) := by abel
    rw [hsplit, norm_add_sq_real]
  have hcross_zero : ∫ ω, ⟪M ω - expectedMap p T x,
      expectedMap p T x - expectedMap p T y⟫_ℝ ∂P = 0 := by
    have hcomm : (fun ω ↦ ⟪M ω - expectedMap p T x, expectedMap p T x - expectedMap p T y⟫_ℝ) =
        fun ω ↦ ⟪expectedMap p T x - expectedMap p T y, M ω - expectedMap p T x⟫_ℝ :=
      funext fun _ ↦ real_inner_comm _ _
    have hdiff_int : Integrable (fun ω ↦ M ω - expectedMap p T x) P :=
      hM_int.sub (integrable_const _)
    rw [hcomm, integral_inner hdiff_int,
      integral_sub hM_int (integrable_const _), integral_const,
      probReal_univ, one_smul, integral_miniBatchMap hb hξ x, sub_self, inner_zero_right]
  have hT_nonexp : ‖expectedMap p T x - expectedMap p T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hlip := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_one_expectedMap hp hT)) x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
    exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
  calc
    ∫ ω, ‖M ω - expectedMap p T y‖ ^ 2 ∂P
        = ∫ ω, ((‖M ω - expectedMap p T x‖ ^ 2 +
            2 * ⟪M ω - expectedMap p T x, expectedMap p T x - expectedMap p T y⟫_ℝ) +
            ‖expectedMap p T x - expectedMap p T y‖ ^ 2) ∂P := by
          simp_rw [hdecomp]
    _ = (∫ ω, ‖M ω - expectedMap p T x‖ ^ 2 ∂P) +
          2 * (∫ ω, ⟪M ω - expectedMap p T x, expectedMap p T x - expectedMap p T y⟫_ℝ ∂P) +
          ‖expectedMap p T x - expectedMap p T y‖ ^ 2 := by
          rw [integral_add h12_int (integrable_const _),
            integral_add hM_sq_int (hcross_int.const_mul 2), integral_const_mul,
            integral_const, probReal_univ, one_smul]
    _ = (∫ ω, ‖M ω - expectedMap p T x‖ ^ 2 ∂P) +
          ‖expectedMap p T x - expectedMap p T y‖ ^ 2 := by
          rw [hcross_zero, mul_zero, add_zero]
    _ ≤ σ ^ 2 / (b : ℝ) + ‖x - y‖ ^ 2 :=
          add_le_add (integral_norm_miniBatchMap_sub_expectedMap_sq_le hp hb hξ hσ) hT_nonexp
    _ = ‖x - y‖ ^ 2 + σ ^ 2 / (b : ℝ) := add_comm _ _

/-- **Residual second-moment identity**:
`𝔼_ξ[‖x - T_ξ(x)‖^2] = ‖x - T(x)‖^2 + 𝔼_ξ[‖T_ξ(x) - T(x)‖^2]`. -/
theorem integral_norm_sub_miniBatchMap_sq_eq
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ι → ℝ} {T : ι → H → H}
    {b : ℕ} (hb : 0 < b) {ξ : Fin b → Ω → ι} (hξ : IsIIDWithWeights P p ξ) (x : H) :
    ∫ ω, ‖x - miniBatchMap T b (fun j ↦ ξ j ω) x‖ ^ 2 ∂P =
      ‖x - expectedMap p T x‖ ^ 2 +
        ∫ ω, ‖miniBatchMap T b (fun j ↦ ξ j ω) x - expectedMap p T x‖ ^ 2 ∂P := by
  have hξ_tuple : Measurable (fun ω (j : Fin b) ↦ ξ j ω) := measurable_pi_iff.mpr hξ.2.1
  let M : Ω → H := fun ω ↦ miniBatchMap T b (fun j ↦ ξ j ω) x
  have hM_int : Integrable M P :=
    integrable_comp_fintype hξ_tuple (fun v : Fin b → ι ↦ miniBatchMap T b v x)
  have hM_sq_int : Integrable (fun ω ↦ ‖expectedMap p T x - M ω‖ ^ 2) P :=
    integrable_comp_fintype hξ_tuple
      (fun v : Fin b → ι ↦ ‖expectedMap p T x - miniBatchMap T b v x‖ ^ 2)
  have hcross_int : Integrable (fun ω ↦ ⟪x - expectedMap p T x,
      expectedMap p T x - M ω⟫_ℝ) P :=
    integrable_comp_fintype hξ_tuple (fun v : Fin b → ι ↦
      ⟪x - expectedMap p T x, expectedMap p T x - miniBatchMap T b v x⟫_ℝ)
  have h12_int : Integrable (fun ω ↦ ‖x - expectedMap p T x‖ ^ 2 +
      2 * ⟪x - expectedMap p T x, expectedMap p T x - M ω⟫_ℝ) P :=
    (integrable_const _).add (hcross_int.const_mul 2)
  have hdecomp : ∀ ω, ‖x - M ω‖ ^ 2 =
      (‖x - expectedMap p T x‖ ^ 2 +
        2 * ⟪x - expectedMap p T x, expectedMap p T x - M ω⟫_ℝ) +
        ‖expectedMap p T x - M ω‖ ^ 2 := fun ω ↦ by
    have hsplit : x - M ω = (x - expectedMap p T x) + (expectedMap p T x - M ω) := by abel
    rw [hsplit, norm_add_sq_real]
  have hcross_zero : ∫ ω, ⟪x - expectedMap p T x, expectedMap p T x - M ω⟫_ℝ ∂P = 0 := by
    have hdiff_int : Integrable (fun ω ↦ expectedMap p T x - M ω) P :=
      (integrable_const _).sub hM_int
    rw [integral_inner hdiff_int,
      integral_sub (integrable_const _) hM_int, integral_const,
      probReal_univ, one_smul, integral_miniBatchMap hb hξ x, sub_self, inner_zero_right]
  have hnorm_symm : (fun ω ↦ ‖expectedMap p T x - M ω‖ ^ 2) =
      fun ω ↦ ‖M ω - expectedMap p T x‖ ^ 2 := funext fun ω ↦ by rw [norm_sub_rev]
  calc
    ∫ ω, ‖x - M ω‖ ^ 2 ∂P
        = ∫ ω, ((‖x - expectedMap p T x‖ ^ 2 +
            2 * ⟪x - expectedMap p T x, expectedMap p T x - M ω⟫_ℝ) +
            ‖expectedMap p T x - M ω‖ ^ 2) ∂P := by
          simp_rw [hdecomp]
    _ = ‖x - expectedMap p T x‖ ^ 2 +
          2 * (∫ ω, ⟪x - expectedMap p T x, expectedMap p T x - M ω⟫_ℝ ∂P) +
          ∫ ω, ‖expectedMap p T x - M ω‖ ^ 2 ∂P := by
          rw [integral_add h12_int hM_sq_int,
            integral_add (integrable_const _) (hcross_int.const_mul 2), integral_const_mul,
            integral_const, probReal_univ, one_smul]
    _ = ‖x - expectedMap p T x‖ ^ 2 + ∫ ω, ‖M ω - expectedMap p T x‖ ^ 2 ∂P := by
          rw [hcross_zero, mul_zero, add_zero, hnorm_symm]

/-- Lower bound in `\label{app_nonexp_1}`: `‖x - T(x)‖^2 ≤ 𝔼_ξ[‖x - T_ξ(x)‖^2]`. -/
theorem norm_sub_expectedMap_sq_le_integral_miniBatchMap
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ι → ℝ} {T : ι → H → H}
    {b : ℕ} (hb : 0 < b) {ξ : Fin b → Ω → ι} (hξ : IsIIDWithWeights P p ξ) (x : H) :
    ‖x - expectedMap p T x‖ ^ 2 ≤
      ∫ ω, ‖x - miniBatchMap T b (fun j ↦ ξ j ω) x‖ ^ 2 ∂P := by
  rw [integral_norm_sub_miniBatchMap_sq_eq hb hξ x]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Upper bound in `\label{app_nonexp_1}`:
`𝔼_ξ[‖x - T_ξ(x)‖^2] ≤ ‖x - T(x)‖^2 + σ^2 / b`. -/
theorem integral_norm_sub_miniBatchMap_sq_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H}
    {b : ℕ} (hb : 0 < b) {ξ : Fin b → Ω → ι} (hξ : IsIIDWithWeights P p ξ)
    {σ : ℝ} {x : H} (hσ : varianceMap p T x ≤ σ ^ 2) :
    ∫ ω, ‖x - miniBatchMap T b (fun j ↦ ξ j ω) x‖ ^ 2 ∂P ≤
      ‖x - expectedMap p T x‖ ^ 2 + σ ^ 2 / (b : ℝ) := by
  rw [integral_norm_sub_miniBatchMap_sq_eq hb hξ x]
  exact add_le_add_right
    (integral_norm_miniBatchMap_sub_expectedMap_sq_le hp hb hξ hσ) _

/-- First-moment residual bound used in Lemma 2:
`𝔼_ξ[‖x - T_ξ(x)‖] ≤ ‖x - T(x)‖ + σ / √b`. -/
theorem integral_norm_sub_miniBatchMap_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ι → ℝ} (hp : IsProbWeights p) {T : ι → H → H}
    {b : ℕ} (hb : 0 < b) {ξ : Fin b → Ω → ι} (hξ : IsIIDWithWeights P p ξ)
    {σ : ℝ} (hσ0 : 0 ≤ σ) {x : H} (hσ : varianceMap p T x ≤ σ ^ 2) :
    ∫ ω, ‖x - miniBatchMap T b (fun j ↦ ξ j ω) x‖ ∂P ≤
      ‖x - expectedMap p T x‖ + σ / Real.sqrt (b : ℝ) := by
  have hξ_tuple : Measurable (fun ω (j : Fin b) ↦ ξ j ω) := measurable_pi_iff.mpr hξ.2.1
  let M : Ω → H := fun ω ↦ miniBatchMap T b (fun j ↦ ξ j ω) x
  have hnorm_int : Integrable (fun ω ↦ ‖M ω - expectedMap p T x‖) P :=
    integrable_comp_fintype hξ_tuple
      (fun v : Fin b → ι ↦ ‖miniBatchMap T b v x - expectedMap p T x‖)
  have hsq_int : Integrable (fun ω ↦ ‖M ω - expectedMap p T x‖ ^ 2) P :=
    integrable_comp_fintype hξ_tuple
      (fun v : Fin b → ι ↦ ‖miniBatchMap T b v x - expectedMap p T x‖ ^ 2)
  have hjensen : (∫ ω, ‖M ω - expectedMap p T x‖ ∂P) ^ 2 ≤
      ∫ ω, ‖M ω - expectedMap p T x‖ ^ 2 ∂P :=
    sq_integral_le_integral_sq_prob hnorm_int hsq_int
  have hvar_bound : ∫ ω, ‖M ω - expectedMap p T x‖ ^ 2 ∂P ≤ (σ / Real.sqrt (b : ℝ)) ^ 2 := by
    have h1 := integral_norm_miniBatchMap_sub_expectedMap_sq_le hp hb hξ hσ
    have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    rwa [div_pow, Real.sq_sqrt hb_nonneg]
  have hsqrt : ∫ ω, ‖M ω - expectedMap p T x‖ ∂P ≤ σ / Real.sqrt (b : ℝ) := by
    have hnonneg_rhs : 0 ≤ σ / Real.sqrt (b : ℝ) := by positivity
    have hint_nonneg : 0 ≤ ∫ ω, ‖M ω - expectedMap p T x‖ ∂P :=
      integral_nonneg (fun ω ↦ norm_nonneg (M ω - expectedMap p T x))
    nlinarith
  have hsub_int : Integrable (fun ω ↦ ‖x - M ω‖) P :=
    integrable_comp_fintype hξ_tuple (fun v : Fin b → ι ↦ ‖x - miniBatchMap T b v x‖)
  calc
    ∫ ω, ‖x - M ω‖ ∂P
        ≤ ∫ ω, (‖x - expectedMap p T x‖ + ‖M ω - expectedMap p T x‖) ∂P := by
      refine integral_mono hsub_int ((integrable_const _).add hnorm_int) fun ω ↦ ?_
      have htri : x - M ω = (x - expectedMap p T x) + (expectedMap p T x - M ω) := by abel
      rw [htri]
      exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev (expectedMap p T x) (M ω)])
    _ = ‖x - expectedMap p T x‖ + ∫ ω, ‖M ω - expectedMap p T x‖ ∂P := by
      rw [integral_add (integrable_const _) hnorm_int, integral_const, probReal_univ, one_smul]
    _ ≤ ‖x - expectedMap p T x‖ + σ / Real.sqrt (b : ℝ) := add_le_add_right hsqrt _

end Proposition1

/-! ### 5. Conditional Expectation Bridge for Finite-Range Adapted Processes -/

section ConditionalExpectationBridge

/-- **Disintegration of conditional expectation for finite-range `m₀`-measurable `X` and
`m₀`-independent `Y`**: if `X : Ω → H` is `m₀`-strongly measurable with finite range,
`Y : Ω → β` is independent of `m₀`, and `Φ : H → β → ℝ` has `Y`-integrable slices `ω ↦ Φ v (Y ω)`,
then `P[fun ω ↦ Φ (X ω) (Y ω) | m₀] =ᵐ[P] fun ω ↦ ∫ ω', Φ (X ω) (Y ω') ∂P`. -/
theorem condExp_comp_of_finiteRange_of_indep
    {Ω H β : Type*} {m₀ mΩ : MeasurableSpace Ω} (hm₀ : m₀ ≤ mΩ)
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → H} (hX_meas : StronglyMeasurable[m₀] X) (hX_fin : (Set.range X).Finite)
    {Y : Ω → β} (hY_meas : Measurable Y)
    (hXY_indep : Indep (MeasurableSpace.comap Y inferInstance) m₀ P)
    {Φ : H → β → ℝ} (hΦ_meas : ∀ v : H, Measurable (Φ v))
    (hΦ_int : ∀ v : H, Integrable (fun ω ↦ Φ v (Y ω)) P) :
    P[fun ω ↦ Φ (X ω) (Y ω) | m₀] =ᵐ[P] fun ω ↦ ∫ ω', Φ (X ω) (Y ω') ∂P := by
  classical
  let S : Finset H := hX_fin.toFinset
  have hX_mem : ∀ ω, X ω ∈ S := fun ω ↦ hX_fin.mem_toFinset.mpr (Set.mem_range_self ω)
  have h_atom_meas : ∀ v : H, MeasurableSet[m₀] {ω : Ω | X ω = v} := fun v ↦
    hX_meas.measurable (measurableSet_singleton v)
  have hdecomp : (fun ω ↦ Φ (X ω) (Y ω)) =
      ∑ v ∈ S, ({ω : Ω | X ω = v}).indicator (fun ω ↦ Φ v (Y ω)) := by
    ext ω
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single_of_mem (X ω) (hX_mem ω) (fun v _ hne ↦
      Set.indicator_of_notMem (by simp [hne.symm]) _),
      Set.indicator_of_mem rfl]
  have hdecomp_rhs : (fun ω ↦ ∫ ω', Φ (X ω) (Y ω') ∂P) =
      ∑ v ∈ S, ({ω : Ω | X ω = v}).indicator (fun _ ↦ ∫ ω', Φ v (Y ω') ∂P) := by
    ext ω
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single_of_mem (X ω) (hX_mem ω) (fun v _ hne ↦
      Set.indicator_of_notMem (by simp [hne.symm]) _),
      Set.indicator_of_mem rfl]
  have h_ind_int : ∀ v ∈ S,
      Integrable (({ω : Ω | X ω = v}).indicator (fun ω ↦ Φ v (Y ω))) P := fun v _ ↦
    (hΦ_int v).indicator (hm₀ _ (h_atom_meas v))
  have hsum_condExp : ∀ s : Finset H,
      (∀ v ∈ s, Integrable (({ω : Ω | X ω = v}).indicator (fun ω ↦ Φ v (Y ω))) P) →
      P[∑ v ∈ s, ({ω : Ω | X ω = v}).indicator (fun ω ↦ Φ v (Y ω)) | m₀] =ᵐ[P]
        ∑ v ∈ s, P[({ω : Ω | X ω = v}).indicator (fun ω ↦ Φ v (Y ω)) | m₀] := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp [condExp_zero]
    | @insert v s hv ih =>
      intro hs
      simp only [Finset.sum_insert hv]
      have h1 := condExp_add (hs v (Finset.mem_insert_self v s))
        (integrable_finset_sum_apply s fun u hu ↦ hs u (Finset.mem_insert_of_mem hu)) m₀
      have hsum_eq : (fun ω ↦ ∑ a ∈ s, ({ω : Ω | X ω = a}).indicator (fun ω ↦ Φ a (Y ω)) ω) =
          ∑ a ∈ s, ({ω : Ω | X ω = a}).indicator (fun ω ↦ Φ a (Y ω)) := by
        ext ω; simp [Finset.sum_apply]
      rw [hsum_eq] at h1
      filter_upwards [h1, ih fun u hu ↦ hs u (Finset.mem_insert_of_mem hu)] with ω hω1 hω2
      simp only [Pi.add_apply] at hω1 ⊢
      exact hω1.trans (congrArg _ hω2)
  have hterm : ∀ v ∈ S,
      P[({ω : Ω | X ω = v}).indicator (fun ω ↦ Φ v (Y ω)) | m₀] =ᵐ[P]
        ({ω : Ω | X ω = v}).indicator (fun _ ↦ ∫ ω', Φ v (Y ω') ∂P) := by
    intro v _
    have h1 := condExp_indicator (hΦ_int v) (h_atom_meas v)
    have hsm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
        (fun ω ↦ Φ v (Y ω)) :=
      ((hΦ_meas v).comp (comap_measurable Y)).stronglyMeasurable
    have h2 : P[fun ω ↦ Φ v (Y ω) | m₀] =ᵐ[P] fun _ ↦ ∫ ω', Φ v (Y ω') ∂P :=
      condExp_indep_eq hY_meas.comap_le hm₀ hsm hXY_indep
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [hω1]
    by_cases hv : ω ∈ {ω' : Ω | X ω' = v}
    · simp [hv, hω2]
    · simp [hv]
  have hall : ∀ᵐ ω ∂P, ∀ v ∈ S,
      P[({ω : Ω | X ω = v}).indicator (fun ω ↦ Φ v (Y ω)) | m₀] ω =
        ({ω : Ω | X ω = v}).indicator (fun _ ↦ ∫ ω', Φ v (Y ω') ∂P) ω :=
    eventually_all_finset S |>.mpr hterm
  rw [hdecomp, hdecomp_rhs]
  filter_upwards [hsum_condExp S h_ind_int, hall] with ω hω_sum hω_all
  rw [hω_sum]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun v hv ↦ hω_all v hv

end ConditionalExpectationBridge

end Papers.arxiv_2604_06909
