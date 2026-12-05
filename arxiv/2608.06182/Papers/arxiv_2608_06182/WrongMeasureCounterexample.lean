module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "On Same-Sample and Independent-Sample Stochastic Extragradient
for Monotone Variational Inequalities", arXiv:2608.06182 (v1),
https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Wrong-Measure Gap Convergence and Almost-Sure Zero Expectation Blow-Up Counterexamples

This module formalizes the two probabilistic counterexamples illustrating the pitfalls of weak
expected-value convergence criteria in stochastic monotone variational inequalities from Yoon and
Loizou (*On Same-Sample and Independent-Sample Stochastic Extragradient for Monotone Variational
Inequalities*, arXiv:2608.06182v1):

1. **Expectation inside vs. outside the restricted gap function**: On `EuclideanSpace ℝ (Fin 2)`
   with the monotone skew-symmetric rotation operator `F(x₀, x₁) = (x₁, -x₀)`, the unique
   variational inequality solution is `0`. Under the fair-coin probability space `(Bool,
   wrongMeasureCoin)`, the random sequence `wrongMeasureSeq k` taking values `(k, k)` and
   `(-k, -k)` with equal probability `1 / 2` has norm `√2 * k → ∞` uniformly on `Bool`, yet its
   expectation is `0`, so the restricted Minty gap evaluated at `𝔼[x_k]` vanishes identically on
   every compact set `Z`. By contrast, the expected restricted gap `𝔼[Err_{B(0, D)}(x_k)]` over the
   closed ball of radius `D ≥ 0` equals `D * √2 * k`, diverging linearly in `k` for `D > 0`.
2. **Expectation blow-up under almost-sure convergence to zero**: On the unit-interval probability
   space `(Set.Icc (0 : ℝ) 1, volume.restrict (Set.Icc 0 1))`, the measurable sequence
   `X n ω = n² · 1_{(0, 1/n]}(ω)` converges pointwise to `0` at every `ω ∈ [0, 1]` (and hence
   almost surely), while satisfying `∫ ω in [0, 1], X n ω = n → ∞` for all `n ≥ 1`.

## Main declarations

- `Papers.arxiv_2608_06182.wrongMeasureOp`,
  `Papers.arxiv_2608_06182.wrongMeasureOp_def`,
  `Papers.arxiv_2608_06182.wrongMeasureOp_apply_zero`,
  `Papers.arxiv_2608_06182.wrongMeasureOp_apply_one`,
  `Papers.arxiv_2608_06182.wrongMeasureOp_zero`,
  `Papers.arxiv_2608_06182.inner_wrongMeasureOp_self`,
  `Papers.arxiv_2608_06182.norm_wrongMeasureOp`,
  `Papers.arxiv_2608_06182.continuous_wrongMeasureOp`,
  `Papers.arxiv_2608_06182.wrongMeasureOp_isMonotone`,
  `Papers.arxiv_2608_06182.wrongMeasureOp_unique_sol`,
  `Papers.arxiv_2608_06182.wrongMeasureOp_minty_iff`,
  `Papers.arxiv_2608_06182.existsUnique_wrongMeasureOp_sol`: planar skew-symmetric
  monotone operator and characterization of `0` as its unique variational inequality solution.
- `Papers.arxiv_2608_06182.wrongMeasureCoin`,
  `Papers.arxiv_2608_06182.wrongMeasureCoin_def`,
  `Papers.arxiv_2608_06182.instIsProbabilityMeasureWrongMeasureCoin`,
  `Papers.arxiv_2608_06182.wrongMeasureCoin_singleton`,
  `Papers.arxiv_2608_06182.integrable_wrongMeasureCoin`,
  `Papers.arxiv_2608_06182.integral_wrongMeasureCoin`,
  `Papers.arxiv_2608_06182.wrongMeasureSeq`,
  `Papers.arxiv_2608_06182.wrongMeasureSeq_def`,
  `Papers.arxiv_2608_06182.wrongMeasureSeq_true`,
  `Papers.arxiv_2608_06182.wrongMeasureSeq_false`,
  `Papers.arxiv_2608_06182.wrongMeasureSeq_false_eq_neg`,
  `Papers.arxiv_2608_06182.integrable_wrongMeasureSeq`,
  `Papers.arxiv_2608_06182.integral_wrongMeasureSeq_eq_zero`,
  `Papers.arxiv_2608_06182.norm_wrongMeasureSeq`,
  `Papers.arxiv_2608_06182.tendsto_norm_wrongMeasureSeq_atTop`,
  `Papers.arxiv_2608_06182.ae_tendsto_norm_wrongMeasureSeq_atTop`: fair-coin
  probability space and diverging zero-mean sequence `wrongMeasureSeq`.
- `Papers.arxiv_2608_06182.wrong_measure_convergence_example`,
  `Papers.arxiv_2608_06182.closedBallGap_wrongMeasureSeq`,
  `Papers.arxiv_2608_06182.integrable_closedBallGap_wrongMeasureSeq`,
  `Papers.arxiv_2608_06182.integral_closedBallGap_wrongMeasureSeq`,
  `Papers.arxiv_2608_06182.tendsto_integral_closedBallGap_wrongMeasureSeq_atTop`:
  vanishing of the gap at the expectation versus linear divergence of the expected closed-ball gap.
- `Papers.arxiv_2608_06182.unitInterval_isProbabilityMeasure`,
  `Papers.arxiv_2608_06182.blowupSampleSeq`,
  `Papers.arxiv_2608_06182.blowupSampleSeq_def`,
  `Papers.arxiv_2608_06182.blowupSampleSeq_apply`,
  `Papers.arxiv_2608_06182.measurable_blowupSampleSeq`,
  `Papers.arxiv_2608_06182.integrableOn_blowupSampleSeq`,
  `Papers.arxiv_2608_06182.tendsto_blowupSampleSeq_zero`,
  `Papers.arxiv_2608_06182.ae_tendsto_blowupSampleSeq_zero`,
  `Papers.arxiv_2608_06182.integral_blowupSampleSeq`,
  `Papers.arxiv_2608_06182.tendsto_integral_blowupSampleSeq_atTop`,
  `Papers.arxiv_2608_06182.exists_ae_tendsto_zero_integral_tendsto_atTop`:
  pointwise/almost-sure zero convergence on `[0, 1]` with linearly diverging integrals.

## Source correspondence

- Section 2.2 (`\label{proposition:wrong-measure-convergence}`, lines 658–670):
  `Papers.arxiv_2608_06182.wrongMeasureOp`,
  `Papers.arxiv_2608_06182.wrongMeasureOp_isMonotone`,
  `Papers.arxiv_2608_06182.wrongMeasureOp_unique_sol`,
  `Papers.arxiv_2608_06182.wrongMeasureOp_minty_iff`,
  `Papers.arxiv_2608_06182.existsUnique_wrongMeasureOp_sol`,
  `Papers.arxiv_2608_06182.wrongMeasureCoin`,
  `Papers.arxiv_2608_06182.wrongMeasureSeq`,
  `Papers.arxiv_2608_06182.integral_wrongMeasureSeq_eq_zero`,
  `Papers.arxiv_2608_06182.norm_wrongMeasureSeq`,
  `Papers.arxiv_2608_06182.tendsto_norm_wrongMeasureSeq_atTop`,
  `Papers.arxiv_2608_06182.ae_tendsto_norm_wrongMeasureSeq_atTop`,
  `Papers.arxiv_2608_06182.wrong_measure_convergence_example`.
- Section 2.2 interpretation (`\label{proposition:wrong-measure-convergence}`, lines 650–677):
  `Papers.arxiv_2608_06182.closedBallGap_wrongMeasureSeq`,
  `Papers.arxiv_2608_06182.integrable_closedBallGap_wrongMeasureSeq`,
  `Papers.arxiv_2608_06182.integral_closedBallGap_wrongMeasureSeq`,
  `Papers.arxiv_2608_06182.tendsto_integral_closedBallGap_wrongMeasureSeq_atTop`.
- Section 4.1 remark (line 1728):
  `Papers.arxiv_2608_06182.blowupSampleSeq`,
  `Papers.arxiv_2608_06182.exists_ae_tendsto_zero_integral_tendsto_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2608_06182

section WrongMeasureCounterexample

/-- The two-dimensional skew-symmetric linear operator `(x₀, x₁) ↦ (x₁, -x₀)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def wrongMeasureOp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, -x 0]

/-- Definitional unfolding of `wrongMeasureOp`. -/
lemma wrongMeasureOp_def (x : EuclideanSpace ℝ (Fin 2)) :
    wrongMeasureOp x = WithLp.toLp 2 ![x 1, -x 0] :=
  rfl

/-- First coordinate of `wrongMeasureOp x`. -/
@[simp, grind =]
lemma wrongMeasureOp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    wrongMeasureOp x 0 = x 1 :=
  rfl

/-- Second coordinate of `wrongMeasureOp x`. -/
@[simp, grind =]
lemma wrongMeasureOp_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    wrongMeasureOp x 1 = -x 0 :=
  rfl

/-- `wrongMeasureOp` fixes the origin `0`. -/
@[simp]
lemma wrongMeasureOp_zero : wrongMeasureOp 0 = 0 := by
  ext i
  fin_cases i <;> simp

private lemma wrongMeasureOp_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    wrongMeasureOp x - wrongMeasureOp y = wrongMeasureOp (x - y) := by
  ext i
  fin_cases i
  · rfl
  · change -x 0 - -y 0 = -(x 0 - y 0)
    ring

private lemma inner_wrongMeasureOp (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (wrongMeasureOp x) y = x 1 * y 0 - x 0 * y 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Fin.isValue, wrongMeasureOp_apply_zero, wrongMeasureOp_apply_one]
  ring

/-- `wrongMeasureOp x` is orthogonal to `x` for every `x : EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
lemma inner_wrongMeasureOp_self (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (wrongMeasureOp x) x = 0 := by
  rw [inner_wrongMeasureOp]
  ring

/-- `wrongMeasureOp` preserves Euclidean norms. -/
@[simp]
theorem norm_wrongMeasureOp (x : EuclideanSpace ℝ (Fin 2)) :
    ‖wrongMeasureOp x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.isValue, wrongMeasureOp_apply_zero,
    wrongMeasureOp_apply_one, Real.norm_eq_abs, sq_abs]
  congr 1
  ring

/-- `wrongMeasureOp` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_wrongMeasureOp : Continuous wrongMeasureOp := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun {y} hy ↦ ?_⟩
  simpa only [dist_eq_norm, wrongMeasureOp_sub, norm_wrongMeasureOp] using hy

/-- The skew-symmetric operator `wrongMeasureOp` is monotone on `Set.univ`. -/
theorem wrongMeasureOp_isMonotone :
    GameTheory.IsMonotoneOperatorOn Set.univ wrongMeasureOp := by
  rw [GameTheory.isMonotoneOperatorOn_iff]
  intro x _ y _
  rw [wrongMeasureOp_sub, inner_wrongMeasureOp_self]

/-- On `Set.univ : Set (EuclideanSpace ℝ (Fin 2))`, `x = 0` is the unique Stampacchia variational
inequality solution for `wrongMeasureOp`. -/
theorem wrongMeasureOp_unique_sol (x : EuclideanSpace ℝ (Fin 2)) :
    GameTheory.IsVariationalInequalitySol Set.univ wrongMeasureOp x ↔ x = 0 := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine ⟨fun ⟨_, hvi⟩ ↦ ?_, ?_⟩
  · have htest := hvi (x - wrongMeasureOp x) (Set.mem_univ _)
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at htest
    have hnorm : ‖wrongMeasureOp x‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (wrongMeasureOp x)]) (norm_nonneg _)
    rw [norm_wrongMeasureOp, norm_eq_zero] at hnorm
    exact hnorm
  · rintro rfl
    exact ⟨Set.mem_univ 0, fun y _ ↦ by simp⟩

/-- Minty variational inequality characterization: `x = 0` is also the unique point in
`EuclideanSpace ℝ (Fin 2)` satisfying `inner ℝ (wrongMeasureOp u) (x - u) ≤ 0` for all `u`. -/
theorem wrongMeasureOp_minty_iff (x : EuclideanSpace ℝ (Fin 2)) :
    (∀ u : EuclideanSpace ℝ (Fin 2), inner ℝ (wrongMeasureOp u) (x - u) ≤ 0) ↔ x = 0 := by
  rw [← wrongMeasureOp_unique_sol x,
    GameTheory.isVariationalInequalitySol_iff_minty convex_univ wrongMeasureOp_isMonotone
      continuous_wrongMeasureOp.continuousOn]
  refine ⟨fun h ↦ ⟨Set.mem_univ x, fun u _ ↦ ?_⟩, fun ⟨_, h⟩ u ↦ ?_⟩
  · have hu : u - x = -(x - u) := by abel
    rw [hu, inner_neg_right, neg_nonneg]
    exact h u
  · have hu : x - u = -(u - x) := by abel
    rw [hu, inner_neg_right, neg_nonpos]
    exact h u (Set.mem_univ u)

/-- Existence and uniqueness of the variational inequality solution `0` for `wrongMeasureOp` on
`Set.univ`. -/
theorem existsUnique_wrongMeasureOp_sol :
    ∃! x : EuclideanSpace ℝ (Fin 2),
      GameTheory.IsVariationalInequalitySol Set.univ wrongMeasureOp x :=
  ⟨0, (wrongMeasureOp_unique_sol 0).mpr rfl, fun y hy ↦ (wrongMeasureOp_unique_sol y).mp hy⟩

/-- Fair-coin probability measure on `Bool`, assigning mass `1 / 2` to `true` and `false`. -/
noncomputable def wrongMeasureCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

/-- Definitional unfolding of `wrongMeasureCoin`. -/
lemma wrongMeasureCoin_def :
    wrongMeasureCoin = (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false) :=
  rfl

/-- `wrongMeasureCoin` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureWrongMeasureCoin : IsProbabilityMeasure wrongMeasureCoin where
  measure_univ := by
    rw [wrongMeasureCoin_def, smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Both `true` and `false` have probability `1 / 2` under `wrongMeasureCoin`. -/
@[simp]
theorem wrongMeasureCoin_singleton (b : Bool) :
    wrongMeasureCoin {b} = (1 / 2 : ℝ≥0∞) := by
  rw [wrongMeasureCoin_def, smul_apply, add_apply]
  cases b <;> simp

/-- Every function `Bool → E` into a normed additive group is integrable under
`wrongMeasureCoin`. -/
theorem integrable_wrongMeasureCoin {E : Type*} [NormedAddCommGroup E] (f : Bool → E) :
    Integrable f wrongMeasureCoin := by
  rw [wrongMeasureCoin_def, integrable_smul_measure (by norm_num) (by norm_num),
    integrable_add_measure]
  exact ⟨integrable_dirac eNorm_lt_top, integrable_dirac eNorm_lt_top⟩

/-- Integration against `wrongMeasureCoin` averages the values at `true` and `false`. -/
theorem integral_wrongMeasureCoin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ ω, f ω ∂wrongMeasureCoin = (1 / 2 : ℝ) • (f true + f false) := by
  rw [wrongMeasureCoin_def, integral_smul_measure,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac]
  norm_num

/-- Random sequence on `Bool` taking `(k, k)` on `true` and `(-k, -k)` on `false`. -/
def wrongMeasureSeq (k : ℕ) (ω : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if ω then WithLp.toLp 2 ![(k : ℝ), (k : ℝ)] else WithLp.toLp 2 ![-(k : ℝ), -(k : ℝ)]

/-- Definitional unfolding of `wrongMeasureSeq`. -/
lemma wrongMeasureSeq_def (k : ℕ) (ω : Bool) :
    wrongMeasureSeq k ω =
      if ω then WithLp.toLp 2 ![(k : ℝ), (k : ℝ)] else WithLp.toLp 2 ![-(k : ℝ), -(k : ℝ)] :=
  rfl

/-- Evaluation of `wrongMeasureSeq k` at `true`. -/
@[simp, grind =]
lemma wrongMeasureSeq_true (k : ℕ) :
    wrongMeasureSeq k true = WithLp.toLp 2 ![(k : ℝ), (k : ℝ)] :=
  rfl

/-- Evaluation of `wrongMeasureSeq k` at `false`. -/
@[simp, grind =]
lemma wrongMeasureSeq_false (k : ℕ) :
    wrongMeasureSeq k false = WithLp.toLp 2 ![-(k : ℝ), -(k : ℝ)] :=
  rfl

/-- `wrongMeasureSeq k false` is the negation of `wrongMeasureSeq k true`. -/
lemma wrongMeasureSeq_false_eq_neg (k : ℕ) :
    wrongMeasureSeq k false = -wrongMeasureSeq k true := by
  ext i
  fin_cases i <;> rfl

/-- `wrongMeasureSeq k` is integrable under `wrongMeasureCoin` for every `k : ℕ`. -/
theorem integrable_wrongMeasureSeq (k : ℕ) :
    Integrable (wrongMeasureSeq k) wrongMeasureCoin :=
  integrable_wrongMeasureCoin (wrongMeasureSeq k)

/-- The expectation of `wrongMeasureSeq k` under `wrongMeasureCoin` is `0` for every `k : ℕ`. -/
@[simp]
theorem integral_wrongMeasureSeq_eq_zero (k : ℕ) :
    ∫ ω, wrongMeasureSeq k ω ∂wrongMeasureCoin = 0 := by
  rw [integral_wrongMeasureCoin, wrongMeasureSeq_false_eq_neg, add_neg_cancel, smul_zero]

/-- For every `k : ℕ` and `ω : Bool`, `‖wrongMeasureSeq k ω‖ = Real.sqrt 2 * (k : ℝ)`. -/
@[simp]
theorem norm_wrongMeasureSeq (k : ℕ) (ω : Bool) :
    ‖wrongMeasureSeq k ω‖ = Real.sqrt 2 * (k : ℝ) := by
  have htrue : ‖wrongMeasureSeq k true‖ = Real.sqrt 2 * (k : ℝ) := by
    rw [wrongMeasureSeq_true, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg k)]
  cases ω
  · rw [wrongMeasureSeq_false_eq_neg, norm_neg, htrue]
  · exact htrue

/-- For every outcome `ω : Bool`, the norm `‖wrongMeasureSeq k ω‖` diverges to `+∞` as `k → ∞`. -/
theorem tendsto_norm_wrongMeasureSeq_atTop (ω : Bool) :
    Tendsto (fun k ↦ ‖wrongMeasureSeq k ω‖) atTop atTop := by
  simp_rw [norm_wrongMeasureSeq]
  exact tendsto_natCast_atTop_atTop.const_mul_atTop (Real.sqrt_pos.mpr two_pos)

/-- Almost surely under `wrongMeasureCoin`, `‖wrongMeasureSeq k ω‖ → +∞` as `k → ∞`. -/
theorem ae_tendsto_norm_wrongMeasureSeq_atTop :
    ∀ᵐ ω ∂wrongMeasureCoin, Tendsto (fun k ↦ ‖wrongMeasureSeq k ω‖) atTop atTop :=
  Eventually.of_forall tendsto_norm_wrongMeasureSeq_atTop

/-- For every compact set `Z : Set (EuclideanSpace ℝ (Fin 2))` and every `k ≥ 1`, the restricted
Minty gap evaluated at the mean iterate `∫ ω, wrongMeasureSeq k ω ∂wrongMeasureCoin` vanishes. -/
theorem wrong_measure_convergence_example {Z : Set (EuclideanSpace ℝ (Fin 2))}
    (hZ : IsCompact Z) {k : ℕ} :
    1 ≤ k →
    sSup ((fun u ↦
      inner ℝ (wrongMeasureOp u) ((∫ ω, wrongMeasureSeq k ω ∂wrongMeasureCoin) - u)) '' Z) =
      0 := by
  intro _
  have hzero :
      (fun u ↦
        inner ℝ (wrongMeasureOp u) ((∫ ω, wrongMeasureSeq k ω ∂wrongMeasureCoin) - u)) =
        fun _ ↦ (0 : ℝ) := by
    ext u
    simp
  rw [hzero]
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hbdd : BddAbove ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) '' Z) :=
      (hZ.image continuous_const).bddAbove
    refine le_antisymm (csSup_le (hne.image _) ?_) (le_csSup hbdd ?_)
    · rintro _ ⟨_, _, rfl⟩
      exact le_rfl
    · obtain ⟨u₀, hu₀⟩ := hne
      exact ⟨u₀, hu₀, rfl⟩

private lemma inner_wrongMeasureOp_wrongMeasureSeq (k : ℕ) (ω : Bool)
    (u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (wrongMeasureOp u) (wrongMeasureSeq k ω - u) =
      (k : ℝ) * inner ℝ (if ω then WithLp.toLp 2 ![(-1 : ℝ), 1] else WithLp.toLp 2 ![(1 : ℝ), -1])
        u := by
  rw [inner_sub_right, inner_wrongMeasureOp_self, sub_zero, inner_wrongMeasureOp]
  cases ω
  · simp only [Bool.false_eq_true, ↓reduceIte, wrongMeasureSeq_false, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue]
    ring
  · simp only [↓reduceIte, wrongMeasureSeq_true, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, Fin.isValue]
    ring

/-- For every radius `D ≥ 0`, index `k : ℕ`, and outcome `ω : Bool`, the restricted gap of
`wrongMeasureSeq k ω` over `Metric.closedBall 0 D` equals `D * Real.sqrt 2 * (k : ℝ)`. -/
theorem closedBallGap_wrongMeasureSeq {D : ℝ} (hD : 0 ≤ D) (k : ℕ) (ω : Bool) :
    sSup ((fun u ↦ inner ℝ (wrongMeasureOp u) (wrongMeasureSeq k ω - u)) ''
      Metric.closedBall 0 D) = D * Real.sqrt 2 * (k : ℝ) := by
  let v : EuclideanSpace ℝ (Fin 2) :=
    if ω then WithLp.toLp 2 ![(-1 : ℝ), 1] else WithLp.toLp 2 ![(1 : ℝ), -1]
  have hv_norm : ‖v‖ = Real.sqrt 2 := by
    cases ω <;>
      simp [v, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, one_add_one_eq_two]
  have hrew :
      (fun u ↦ inner ℝ (wrongMeasureOp u) (wrongMeasureSeq k ω - u)) =
        fun u ↦ (k : ℝ) * inner ℝ v u := by
    ext u
    exact inner_wrongMeasureOp_wrongMeasureSeq k ω u
  rw [hrew]
  have hne : ((fun u ↦ (k : ℝ) * inner ℝ v u) '' Metric.closedBall 0 D).Nonempty :=
    ⟨0, 0, Metric.mem_closedBall_self hD, by simp⟩
  have hupper :
      ∀ y ∈ (fun u ↦ (k : ℝ) * inner ℝ v u) '' Metric.closedBall 0 D,
        y ≤ D * Real.sqrt 2 * (k : ℝ) := by
    rintro _ ⟨u, hu, rfl⟩
    have hu_norm : ‖u‖ ≤ D := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hcs : inner ℝ v u ≤ Real.sqrt 2 * D := by
      calc
        inner ℝ v u ≤ ‖v‖ * ‖u‖ := real_inner_le_norm v u
        _ = Real.sqrt 2 * ‖u‖ := by rw [hv_norm]
        _ ≤ Real.sqrt 2 * D := mul_le_mul_of_nonneg_left hu_norm (Real.sqrt_nonneg 2)
    calc
      (k : ℝ) * inner ℝ v u ≤ (k : ℝ) * (Real.sqrt 2 * D) :=
        mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg k)
      _ = D * Real.sqrt 2 * (k : ℝ) := by ring
  have hbdd : BddAbove ((fun u ↦ (k : ℝ) * inner ℝ v u) '' Metric.closedBall 0 D) :=
    ⟨D * Real.sqrt 2 * (k : ℝ), hupper⟩
  refine le_antisymm (csSup_le hne hupper) (le_csSup hbdd ?_)
  let u₀ : EuclideanSpace ℝ (Fin 2) := (D / Real.sqrt 2) • v
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hu₀_mem : u₀ ∈ Metric.closedBall 0 D := by
    simp only [Metric.mem_closedBall, dist_zero_right, u₀, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hD hsqrt2_pos.le), hv_norm]
    rw [div_mul_cancel₀ _ hsqrt2_pos.ne']
  refine ⟨u₀, hu₀_mem, ?_⟩
  have hv_sq : inner ℝ v v = 2 := by
    rw [real_inner_self_eq_norm_sq, hv_norm, Real.sq_sqrt two_pos.le]
  calc
    (k : ℝ) * inner ℝ v ((D / Real.sqrt 2) • v)
        = (k : ℝ) * ((D / Real.sqrt 2) * inner ℝ v v) := by rw [real_inner_smul_right]
    _ = (k : ℝ) * ((D / Real.sqrt 2) * 2) := by rw [hv_sq]
    _ = D * Real.sqrt 2 * (k : ℝ) := by
        field_simp [hsqrt2_pos.ne']
        rw [Real.sq_sqrt two_pos.le]

/-- The closed-ball restricted gap of `wrongMeasureSeq k` is integrable under `wrongMeasureCoin`. -/
theorem integrable_closedBallGap_wrongMeasureSeq (D : ℝ) (k : ℕ) :
    Integrable
      (fun ω ↦ sSup ((fun u ↦ inner ℝ (wrongMeasureOp u) (wrongMeasureSeq k ω - u)) ''
        Metric.closedBall 0 D))
      wrongMeasureCoin :=
  integrable_wrongMeasureCoin _

/-- Contrast with `wrong_measure_convergence_example`: placing the expectation outside the
closed-ball gap gives `D * Real.sqrt 2 * (k : ℝ)` for every `D ≥ 0` and `k : ℕ`. -/
theorem integral_closedBallGap_wrongMeasureSeq {D : ℝ} (hD : 0 ≤ D) (k : ℕ) :
    ∫ ω, sSup ((fun u ↦ inner ℝ (wrongMeasureOp u) (wrongMeasureSeq k ω - u)) ''
      Metric.closedBall 0 D) ∂wrongMeasureCoin = D * Real.sqrt 2 * (k : ℝ) := by
  simp_rw [closedBallGap_wrongMeasureSeq hD k]
  rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]

/-- For every positive radius `D > 0`, the expected closed-ball gap of `wrongMeasureSeq k` diverges
to `+∞` as `k → ∞`. -/
theorem tendsto_integral_closedBallGap_wrongMeasureSeq_atTop {D : ℝ} (hD : 0 < D) :
    Tendsto
      (fun k ↦ ∫ ω, sSup ((fun u ↦ inner ℝ (wrongMeasureOp u) (wrongMeasureSeq k ω - u)) ''
        Metric.closedBall 0 D) ∂wrongMeasureCoin)
      atTop atTop := by
  simp_rw [integral_closedBallGap_wrongMeasureSeq hD.le]
  have hpos : 0 < D * Real.sqrt 2 := mul_pos hD (Real.sqrt_pos.mpr two_pos)
  simpa only [mul_comm (D * Real.sqrt 2)] using
    tendsto_natCast_atTop_atTop.const_mul_atTop hpos

end WrongMeasureCounterexample

section ExpectationBlowup

/-- Restricted Lebesgue measure on `[0, 1]` is a probability measure. -/
theorem unitInterval_isProbabilityMeasure :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Random-variable sequence `X n ω = n² · 1_{(0, 1/n]}(ω)` on `ℝ`. -/
noncomputable def blowupSampleSeq (n : ℕ) (ω : ℝ) : ℝ :=
  (n : ℝ) ^ 2 * (Set.Ioc 0 ((n : ℝ)⁻¹)).indicator (fun _ ↦ (1 : ℝ)) ω

/-- Definitional unfolding of `blowupSampleSeq`. -/
lemma blowupSampleSeq_def (n : ℕ) (ω : ℝ) :
    blowupSampleSeq n ω =
      (n : ℝ) ^ 2 * (Set.Ioc 0 ((n : ℝ)⁻¹)).indicator (fun _ ↦ (1 : ℝ)) ω :=
  rfl

/-- Evaluation formula for `blowupSampleSeq`. -/
@[simp, grind =]
lemma blowupSampleSeq_apply (n : ℕ) (ω : ℝ) :
    blowupSampleSeq n ω =
      if ω ∈ Set.Ioc 0 ((n : ℝ)⁻¹) then (n : ℝ) ^ 2 else 0 := by
  rw [blowupSampleSeq_def, Set.indicator_apply]
  split_ifs <;> ring

/-- Each `blowupSampleSeq n` is Borel measurable on `ℝ`. -/
theorem measurable_blowupSampleSeq (n : ℕ) : Measurable (blowupSampleSeq n) :=
  measurable_const.mul (measurable_const.indicator measurableSet_Ioc)

/-- Each `blowupSampleSeq n` is integrable on `Set.Icc (0 : ℝ) 1` with respect to Lebesgue
measure. -/
theorem integrableOn_blowupSampleSeq (n : ℕ) :
    IntegrableOn (blowupSampleSeq n) (Set.Icc (0 : ℝ) 1) := by
  have hfin : volume (Set.Icc (0 : ℝ) 1) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
    integrableOn_const hfin
  exact (hconst.indicator measurableSet_Ioc).const_mul ((n : ℝ) ^ 2)

/-- For every `ω : ℝ`, `blowupSampleSeq n ω → 0` as `n → ∞`. -/
theorem tendsto_blowupSampleSeq_zero (ω : ℝ) :
    Tendsto (fun n ↦ blowupSampleSeq n ω) atTop (𝓝 0) := by
  rcases le_or_gt ω 0 with hω | hω
  · have hev : ∀ n : ℕ, blowupSampleSeq n ω = 0 := by
      intro n
      rw [blowupSampleSeq_def, Set.indicator_of_notMem, mul_zero]
      rintro ⟨h0, _⟩
      linarith
    simp_rw [hev]
    exact tendsto_const_nhds
  · obtain ⟨N, hN⟩ := exists_nat_gt ω⁻¹
    have hev : ∀ᶠ n in atTop, blowupSampleSeq n ω = 0 := by
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [blowupSampleSeq_def, Set.indicator_of_notMem, mul_zero]
      rintro ⟨_, hle⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (inv_nonneg.mpr hω.le) hN)
        (Nat.cast_le.mpr hn)
      have hinv : (n : ℝ)⁻¹ < ω := by
        rw [inv_lt_comm₀ hn_pos hω]
        exact lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      linarith
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hev)

/-- `blowupSampleSeq n` converges to `0` almost surely under `volume.restrict (Set.Icc 0 1)`. -/
theorem ae_tendsto_blowupSampleSeq_zero :
    ∀ᵐ ω ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Tendsto (fun n ↦ blowupSampleSeq n ω) atTop (𝓝 0) :=
  Eventually.of_forall tendsto_blowupSampleSeq_zero

/-- For every `n ≥ 1`, the integral of `blowupSampleSeq n` over `Set.Icc (0 : ℝ) 1` equals
`(n : ℝ)`. -/
theorem integral_blowupSampleSeq {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω in Set.Icc (0 : ℝ) 1, blowupSampleSeq n ω = (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Ioc 0 ((n : ℝ)⁻¹) = Set.Ioc 0 ((n : ℝ)⁻¹) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun h ↦ h.2, fun ⟨h0, hle⟩ ↦ ⟨⟨h0.le, le_trans hle hinv_le⟩, ⟨h0, hle⟩⟩⟩
  simp_rw [blowupSampleSeq_def]
  rw [integral_const_mul, setIntegral_indicator measurableSet_Ioc, hinter, setIntegral_const,
    smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hinv_pos.le, sq, mul_assoc, mul_inv_cancel₀ hn_pos.ne', mul_one]

/-- The integral of `blowupSampleSeq n` over `Set.Icc (0 : ℝ) 1` diverges to `+∞` as `n → ∞`. -/
theorem tendsto_integral_blowupSampleSeq_atTop :
    Tendsto (fun n ↦ ∫ ω in Set.Icc (0 : ℝ) 1, blowupSampleSeq n ω) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.congr' ?_
  rw [eventuallyEq_iff_exists_mem]
  exact ⟨Set.Ici 1, Filter.mem_atTop 1, fun n hn ↦ (integral_blowupSampleSeq hn).symm⟩

/-- There exists a measurable sequence `X : ℕ → ℝ → ℝ` on `[0, 1]` with probability measure
`volume.restrict (Set.Icc 0 1)` that converges to `0` everywhere on `[0, 1]` (hence almost surely),
is integrable on `[0, 1]` for every `n`, and has `∫ ω in [0, 1], X n ω = n → ∞` for `n ≥ 1`. -/
theorem exists_ae_tendsto_zero_integral_tendsto_atTop :
    ∃ X : ℕ → ℝ → ℝ,
      (∀ n, Measurable (X n)) ∧
      (∀ ω ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n ↦ X n ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        Tendsto (fun n ↦ X n ω) atTop (𝓝 0)) ∧
      (∀ n, IntegrableOn (X n) (Set.Icc (0 : ℝ) 1)) ∧
      (∀ n ≥ 1, ∫ ω in Set.Icc (0 : ℝ) 1, X n ω = (n : ℝ)) ∧
      Tendsto (fun n ↦ ∫ ω in Set.Icc (0 : ℝ) 1, X n ω) atTop atTop :=
  ⟨blowupSampleSeq, measurable_blowupSampleSeq, fun ω _ ↦ tendsto_blowupSampleSeq_zero ω,
    ae_tendsto_blowupSampleSeq_zero, integrableOn_blowupSampleSeq,
    fun _ hn ↦ integral_blowupSampleSeq hn, tendsto_integral_blowupSampleSeq_atTop⟩

end ExpectationBlowup

end Papers.arxiv_2608_06182

end
