module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mitsuki Nagai and Keisuke Yano, "A unified approach for estimation of unnormalized models via
Stein operators", arXiv:2610.29510 (v1), https://arxiv.org/abs/2610.29510v1. Original paper
Copyright (c) 2026 Mitsuki Nagai and Keisuke Yano, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Interval.Set.OrdConnected
public import Papers.arxiv_2610_29510.AsymptoticEfficiency
public import Papers.arxiv_2610_29510.DirichletForm
public import Papers.arxiv_2610_29510.ScoringRule
public import Papers.arxiv_2610_29510.SteinOperator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Density

/-!
# Shift Operator on Integer Subsets and Poisson Asymptotic Efficiency

Formalizes the forward and backward shift operators on subsets `X ⊆ ℤ`, the induced weighted
quadratic scoring rule, Stein operator, Fischer et al. (2025) discrete operator representation,
statistical divergence, Dirichlet form, integer-interval `D_θ`-kernel and Stein-pair contraction
criteria, and the Poisson distribution asymptotic efficiency example from Section 6.3 of
Nagai and Yano (2026), "A unified approach for estimation of unnormalized models via Stein
operators" (`arXiv:2610.29510v1`).

## Main declarations

- `Papers.arxiv_2610_29510.shiftL`, `Papers.arxiv_2610_29510.shiftLStar`,
  `Papers.arxiv_2610_29510.shift_isLinearOp`, `Papers.arxiv_2610_29510.shiftLStar_isLinearOp`,
  `Papers.arxiv_2610_29510.shift_isAEEqCongr`,
  `Papers.arxiv_2610_29510.shiftLStar_isAEEqCongr`,
  `Papers.arxiv_2610_29510.shift_isAdjointPair`: forward and backward shift operators on
  `(ℤ, Measure.count.restrict X)` with linearity, a.e. congruence, and adjointness.
- `Papers.arxiv_2610_29510.shiftH`, `Papers.arxiv_2610_29510.shift_scoringRule_eq`,
  `Papers.arxiv_2610_29510.shift_steinOp_eq`, `Papers.arxiv_2610_29510.fischer2025DiscreteOp`,
  `Papers.arxiv_2610_29510.shift_steinOp_eq_fischer2025Discrete`,
  `Papers.arxiv_2610_29510.shift_scoringDivergence_eq`,
  `Papers.arxiv_2610_29510.shift_dirichletForm_eq`: weighted quadratic generator, closed-form
  identities, and the Fischer et al. (2025) discrete Stein operator representation.
- `Papers.arxiv_2610_29510.hasDKernel_shift`,
  `Papers.arxiv_2610_29510.isSteinPair_shift_of_strictMono`: `D_θ`-kernel condition and
  strictly-increasing ratio Stein-pair contraction criterion on integer intervals
  `[X.OrdConnected]`.
- `Papers.arxiv_2610_29510.poissonSupport`, `Papers.arxiv_2610_29510.poissonDensity`,
  `Papers.arxiv_2610_29510.poissonWeight`, `Papers.arxiv_2610_29510.poissonWeight_pos`,
  `Papers.arxiv_2610_29510.poissonDensity_pos`,
  `Papers.arxiv_2610_29510.summable_poissonDensity`,
  `Papers.arxiv_2610_29510.poissonDensity_tsum_eq_one`,
  `Papers.arxiv_2610_29510.integrable_poissonDensity`,
  `Papers.arxiv_2610_29510.poissonDensity_integral_eq_one`,
  `Papers.arxiv_2610_29510.poisson_steinOp_eq`,
  `Papers.arxiv_2610_29510.poisson_steinOp_fisherScore_eq`,
  `Papers.arxiv_2610_29510.poisson_isSteinScore`,
  `Papers.arxiv_2610_29510.poisson_asymptoticEfficiency`: Poisson distribution Stein operator,
  eigenfunction action on the Fisher score, Stein score witness, and Cramér–Rao asymptotic
  variance equality.

## Source correspondence

- `main.tex` (`arXiv:2610.29510v1`):
  - Section 6.3 (`Shift operator`, lines 1366–1451):
    - Shift operators and weighted quadratic identities (`\eqref{eq:ShiftSteinOperator}`).
    - Remark (`Comparison with Fischer et al. (2025)`): `fischer2025DiscreteOp`,
      `shift_steinOp_eq_fischer2025Discrete`.
    - `\label{prp:DKernelShift}`: `hasDKernel_shift`.
    - `\label{prp:SteinFormContractionShift}`: `isSteinPair_shift_of_strictMono`.
    - Example (`Poisson distribution`): `poissonDensity`, `poisson_steinOp_eq`,
      `poisson_steinOp_fisherScore_eq`, `poisson_isSteinScore`, `poisson_asymptoticEfficiency`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2610_29510

/-! ### Discrete Measure and Coordinate Calculus Helpers -/

section Helpers

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private def e0 (a : ℝ) : E1 := EuclideanSpace.single (0 : Fin 1) a

private lemma fin1_ext {u v : E1} (h : u 0 = v 0) : u = v := by
  ext i; obtain rfl : i = 0 := Fin.eq_zero i; exact h

@[simp]
private lemma e0_apply (a : ℝ) (j : Fin 1) : e0 a j = a := by
  obtain rfl : j = 0 := Fin.eq_zero j
  simp [e0, EuclideanSpace.single]

@[simp]
private lemma inner_fin1 (u v : E1) : ⟪u, v⟫_ℝ = v 0 * u 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, star_trivial]

private lemma fin1_clm_apply (T : E1 →L[ℝ] E1) (v : E1) :
    T v = e0 (v 0 * ⟪T (e0 1), e0 1⟫_ℝ) := by
  have hv : v = v 0 • e0 1 := fin1_ext (by simp)
  apply fin1_ext
  nth_rw 1 [hv]
  rw [map_smul]
  simp

private lemma ae_eq_count_restrict_iff {α : Type*} {X : Set ℤ} {f g : ℤ → α} :
    (f =ᵐ[Measure.count.restrict X] g) ↔ Set.EqOn f g X := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ (ae_restrict_mem MeasurableSet.of_discrete).mono h⟩
  by_contra hne
  have hsub : ({x} : Set ℤ) ⊆ {y | f y ≠ g y} := Set.singleton_subset_iff.mpr hne
  have hle : (Measure.count.restrict X) ({x} : Set ℤ) ≤
      (Measure.count.restrict X) {y | f y ≠ g y} := measure_mono hsub
  have hsing : ({x} : Set ℤ) ∩ X = {x} :=
    Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hx)
  rw [ae_iff.mp h, Measure.restrict_apply MeasurableSet.of_discrete, hsing,
    Measure.count_singleton] at hle
  exact absurd hle (by simp)

private lemma integrable_count_restrict_iff {X : Set ℤ} {g : ℤ → ℝ} :
    Integrable g (Measure.count.restrict X) ↔ Summable (fun x : ℤ ↦ ‖X.indicator g x‖) :=
  (integrable_indicator_iff MeasurableSet.of_discrete).symm.trans integrable_count_iff

private lemma integral_count_restrict_eq_tsum {X : Set ℤ} {g : ℤ → ℝ}
    (hg : Integrable g (Measure.count.restrict X)) :
    ∫ x, g x ∂(Measure.count.restrict X) = ∑' x : ℤ, X.indicator g x := by
  have hind : Integrable (X.indicator g) Measure.count :=
    (integrable_indicator_iff MeasurableSet.of_discrete).mpr hg
  rw [← integral_indicator MeasurableSet.of_discrete, integral_countable hind]
  refine tsum_congr fun x ↦ ?_
  simp [measureReal_def]

private lemma hasGradientAt_proj0 {φ : ℝ → ℝ} {φ' : ℝ} {y : E1} (hφ : HasDerivAt φ φ' (y 0)) :
    HasGradientAt (fun w : E1 ↦ φ (w 0)) (e0 φ') y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hdual : (InnerProductSpace.toDual ℝ E1) (e0 φ') = φ' • p0 := by
    ext v; change ⟪e0 φ', v⟫_ℝ = φ' * v 0; simp [mul_comm]
  rw [hdual]
  exact hφ.comp_hasFDerivAt y p0.hasFDerivAt

private lemma partialDeriv_fin1_eq {g : ℝ → ℝ} {x g' : ℝ} (hg' : HasDerivAt g g' x) :
    partialDeriv (0 : Fin 1) (fun z : E1 ↦ g (z 0)) (e0 x) = g' := by
  let p0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  rw [partialDeriv_def, show (fun z : E1 ↦ g (z 0)) = g ∘ p0 from rfl,
    (hg'.comp_hasFDerivAt (e0 x) p0.hasFDerivAt).fderiv]
  simp [p0, EuclideanSpace.single]

end Helpers

/-! ### Forward and Backward Shift Operators on `X ⊆ ℤ` -/

section ShiftOperators

/-- Forward shift operator `(L f)(x) = f(x + 1) 1_X(x + 1)` on `ℤ` valued in
`EuclideanSpace ℝ (Fin 1)`. -/
def shiftL (X : Set ℤ) (f : ℤ → ℝ) (x : ℤ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) (X.indicator f (x + 1))

theorem shiftL_def (X : Set ℤ) :
    shiftL X = fun f x ↦ EuclideanSpace.single (0 : Fin 1) (X.indicator f (x + 1)) := by rfl

@[simp]
theorem shiftL_apply (X : Set ℤ) (f : ℤ → ℝ) (x : ℤ) (j : Fin 1) :
    shiftL X f x j = X.indicator f (x + 1) := by
  obtain rfl : j = 0 := Fin.eq_zero j
  simp [shiftL_def, EuclideanSpace.single]

/-- Backward shift operator `(L* V)(x) = V_0(x - 1) 1_X(x - 1)` on `ℤ`, formal adjoint to
`shiftL X` with respect to `Measure.count.restrict X`. -/
def shiftLStar (X : Set ℤ) (V : ℤ → EuclideanSpace ℝ (Fin 1)) (x : ℤ) : ℝ :=
  X.indicator (fun z ↦ V z 0) (x - 1)

theorem shiftLStar_def (X : Set ℤ) :
    shiftLStar X = fun V x ↦ X.indicator (fun z ↦ V z 0) (x - 1) := by rfl

@[simp]
theorem shiftLStar_apply (X : Set ℤ) (V : ℤ → EuclideanSpace ℝ (Fin 1)) (x : ℤ) :
    shiftLStar X V x = X.indicator (fun z ↦ V z 0) (x - 1) := by rfl

/-- Linearity of the forward shift operator `shiftL X` on `Set.univ`. -/
theorem shift_isLinearOp (X : Set ℤ) : IsLinearOp Set.univ (shiftL X) := by
  refine ⟨trivial, fun _ _ ↦ trivial, fun _ {_} _ ↦ trivial, fun _ _ ↦ ?_, fun _ {_} _ ↦ ?_⟩
  · ext x j
    by_cases hx1 : x + 1 ∈ X <;> simp [hx1]
  · ext x j
    by_cases hx1 : x + 1 ∈ X <;> simp [hx1]

/-- Linearity of the backward shift operator `shiftLStar X` on `Set.univ`. -/
theorem shiftLStar_isLinearOp (X : Set ℤ) : IsLinearOp Set.univ (shiftLStar X) := by
  refine ⟨trivial, fun _ _ ↦ trivial, fun _ {_} _ ↦ trivial, fun {V W} _ _ ↦ ?_,
    fun c {V} _ ↦ ?_⟩
  · ext x
    by_cases hx1 : x - 1 ∈ X <;> simp [hx1]
  · ext x
    by_cases hx1 : x - 1 ∈ X <;> simp [hx1]

/-- Almost-everywhere congruence of `shiftL X` under `Measure.count.restrict X`. -/
theorem shift_isAEEqCongr (X : Set ℤ) :
    IsAEEqCongr (Measure.count.restrict X) Set.univ (shiftL X) := by
  intro f g _ _ hfg
  have heq : Set.EqOn f g X := ae_eq_count_restrict_iff.mp hfg
  exact ae_eq_count_restrict_iff.mpr fun x _ ↦ fin1_ext (by
    simp only [shiftL_apply]
    exact congrFun (Set.indicator_congr heq) (x + 1))

/-- Almost-everywhere congruence of `shiftLStar X` under `Measure.count.restrict X`. -/
theorem shiftLStar_isAEEqCongr (X : Set ℤ) :
    IsAEEqCongr (Measure.count.restrict X) Set.univ (shiftLStar X) := by
  intro V W _ _ hVW
  have heq : Set.EqOn V W X := ae_eq_count_restrict_iff.mp hVW
  exact ae_eq_count_restrict_iff.mpr fun x _ ↦ by
    simp only [shiftLStar_apply]
    exact congrFun (Set.indicator_congr fun z hz ↦ congrArg (fun v : E1 ↦ v 0) (heq hz)) (x - 1)

private lemma shift_adjoint_integrand_eq (X : Set ℤ) (f : ℤ → ℝ) (V : ℤ → E1) (x : ℤ) :
    X.indicator (fun z ↦ f z * shiftLStar X V z) x =
      X.indicator (fun z ↦ ⟪V z, shiftL X f z⟫_ℝ) (x - 1) := by
  by_cases hx : x ∈ X <;> by_cases hx1 : x - 1 ∈ X
  · simp [hx, hx1, sub_add_cancel]
  · simp [hx, hx1]
  · simp [hx, hx1, sub_add_cancel]
  · simp [hx, hx1]

private lemma shift_integrable_cross_of_integrable_lstar {X : Set ℤ} {f : ℤ → ℝ} {V : ℤ → E1}
    (hInt : Integrable (fun x ↦ f x * shiftLStar X V x) (Measure.count.restrict X)) :
    Integrable (fun x ↦ ⟪V x, shiftL X f x⟫_ℝ) (Measure.count.restrict X) := by
  rw [integrable_count_restrict_iff] at hInt ⊢
  have hcomp : Summable (fun x : ℤ ↦
      ‖X.indicator (fun z ↦ ⟪V z, shiftL X f z⟫_ℝ) ((Equiv.subRight (1 : ℤ)) x)‖) := by
    refine hInt.congr fun x ↦ ?_
    change ‖X.indicator (fun z ↦ f z * shiftLStar X V z) x‖ =
      ‖X.indicator (fun z ↦ ⟪V z, shiftL X f z⟫_ℝ) (x - 1)‖
    rw [shift_adjoint_integrand_eq]
  exact ((Equiv.subRight (1 : ℤ)).summable_iff (f := fun z ↦
    ‖X.indicator (fun w ↦ ⟪V w, shiftL X f w⟫_ℝ) z‖)).mp hcomp

/-- Adjointness of `shiftL X` and `shiftLStar X` on `(ℤ, Measure.count.restrict X)`. -/
theorem shift_isAdjointPair (X : Set ℤ) :
    IsAdjointPair (Measure.count.restrict X) Set.univ (shiftL X) Set.univ (shiftLStar X) := by
  intro f _ V _ hf_int hV_int
  rw [integral_count_restrict_eq_tsum hf_int, integral_count_restrict_eq_tsum hV_int]
  simp_rw [shift_adjoint_integrand_eq]
  exact (Equiv.subRight (1 : ℤ)).tsum_eq (X.indicator fun z ↦ ⟪V z, shiftL X f z⟫_ℝ)

end ShiftOperators

/-! ### Weighted Quadratic Shift Formulas and Fischer et al. (2025) Representation -/

section ShiftFormulas

/-- Weighted quadratic concave generator `h(x, y) = -(1 / 2) w(x) y_0²` for the shift operator. -/
def shiftH (w : ℤ → ℝ) (x : ℤ) (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(1 / 2 : ℝ) * w x * (y 0) ^ 2

theorem shiftH_def (w : ℤ → ℝ) :
    shiftH w = fun x (y : EuclideanSpace ℝ (Fin 1)) ↦ -(1 / 2 : ℝ) * w x * (y 0) ^ 2 := by rfl

@[simp]
theorem shiftH_apply (w : ℤ → ℝ) (x : ℤ) (y : EuclideanSpace ℝ (Fin 1)) :
    shiftH w x y = -(1 / 2 : ℝ) * w x * (y 0) ^ 2 := by rfl

private lemma hasDerivAt_shiftH_scalar (w : ℤ → ℝ) (x : ℤ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ -(1 / 2 : ℝ) * w x * r ^ 2) (-w x * s) s :=
  ((hasDerivAt_pow 2 s).const_mul (-(1 / 2 : ℝ) * w x)).congr_deriv (by ring)

/-- Gradient `h_y(x, y) = -w(x) • y` of `shiftH w`. -/
theorem yGrad_shiftH (w : ℤ → ℝ) (x : ℤ) (y : EuclideanSpace ℝ (Fin 1)) :
    yGrad (shiftH w) x y = -w x • y := by
  rw [yGrad_def, show shiftH w x = fun u : E1 ↦ -(1 / 2 : ℝ) * w x * (u 0) ^ 2 by rfl,
    (hasGradientAt_proj0 (hasDerivAt_shiftH_scalar w x (y 0))).gradient]
  exact fin1_ext (by simp)

@[simp]
theorem yGrad_shiftH_apply (w : ℤ → ℝ) (x : ℤ) (y : EuclideanSpace ℝ (Fin 1)) (j : Fin 1) :
    yGrad (shiftH w) x y j = -w x * y j := by
  rw [yGrad_shiftH]
  simp

/-- Hessian `h_{yy}(x, y) = -w(x) • I` of `shiftH w`. -/
theorem yHess_shiftH (w : ℤ → ℝ) (x : ℤ) (y : EuclideanSpace ℝ (Fin 1)) :
    yHess (shiftH w) x y = -w x • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [yHess_def, show yGrad (shiftH w) x = fun u : E1 ↦ -w x • u from funext (yGrad_shiftH w x)]
  exact ((hasFDerivAt_id y).const_smul (-w x)).fderiv

@[simp]
theorem yHess_shiftH_apply (w : ℤ → ℝ) (x : ℤ) (y v : EuclideanSpace ℝ (Fin 1)) :
    yHess (shiftH w) x y v = -w x • v := by
  rw [yHess_shiftH, smul_apply, ContinuousLinearMap.id_apply]

/-- Pointwise negative definiteness of `shiftH w` whenever `0 < w x`. -/
theorem isNegDefAt_shiftH {w : ℤ → ℝ} {x : ℤ} (hw : 0 < w x) (y : EuclideanSpace ℝ (Fin 1)) :
    IsNegDefAt (shiftH w) x y := by
  intro v hv
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (fin1_ext (by simpa using h0))
  rw [yHess_shiftH_apply, real_inner_smul_left, inner_fin1]
  have hsq : 0 < v 0 * v 0 := mul_self_pos.mpr hv0
  nlinarith

/-- Global negative definiteness of `shiftH w` when `0 < w x` for all `x : ℤ`. -/
theorem isNegDef_shiftH {w : ℤ → ℝ} (hw : ∀ x, 0 < w x)
    (Y : Set (EuclideanSpace ℝ (Fin 1))) : IsNegDef (shiftH w) Y :=
  fun x y _ ↦ isNegDefAt_shiftH (hw x) y

/-- Closed-form scoring rule induced by `(shiftL X, shiftLStar X, shiftH w)` at `x ∈ X`. -/
theorem shift_scoringRule_eq (X : Set ℤ) (w : ℤ → ℝ) {q : ℤ → ℝ}
    (hq_pos : ∀ z ∈ X, 0 < q z) {x : ℤ} (hx : x ∈ X) :
    unifiedScoringRule (shiftL X) (shiftLStar X) (shiftH w) x q =
      (1 / 2 : ℝ) * w x * X.indicator (fun z ↦ q z ^ 2 / q x ^ 2) (x + 1) -
        X.indicator (fun z ↦ w z * (q x / q z)) (x - 1) := by
  rw [unifiedScoringRule_def]
  simp only [shiftH_apply, shiftLStar_apply, yGrad_shiftH_apply, inner_fin1, PiLp.smul_apply,
    shiftL_apply, smul_eq_mul]
  have hqx : q x ≠ 0 := (hq_pos x hx).ne'
  have h1 : -(1 / 2 : ℝ) * w x * ((q x)⁻¹ * X.indicator q (x + 1)) ^ 2 -
      (q x)⁻¹ * X.indicator q (x + 1) * (-w x * ((q x)⁻¹ * X.indicator q (x + 1))) =
      (1 / 2 : ℝ) * w x * X.indicator (fun z ↦ q z ^ 2 / q x ^ 2) (x + 1) := by
    by_cases hx1 : x + 1 ∈ X
    · simp only [hx1, Set.indicator_of_mem]
      field_simp [hqx]
      ring
    · simp [hx1]
  have h2 : X.indicator (fun z ↦ -w z * ((q z)⁻¹ * X.indicator q (z + 1))) (x - 1) =
      -X.indicator (fun z ↦ w z * (q x / q z)) (x - 1) := by
    by_cases hxm1 : x - 1 ∈ X
    · have hqxm1 : q (x - 1) ≠ 0 := (hq_pos (x - 1) hxm1).ne'
      simp only [hxm1, Set.indicator_of_mem, sub_add_cancel, hx]
      field_simp [hqxm1]
    · simp [hxm1]
  linarith

/-- Closed-form Stein operator induced by `(shiftL X, shiftLStar X, shiftH w)` at `x ∈ X`. -/
theorem shift_steinOp_eq {d : ℕ} (X : Set ℤ) (w : ℤ → ℝ)
    {p : EuclideanSpace ℝ (Fin d) → ℤ → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hp_pos : ∀ z ∈ X, 0 < p θ z) (f : ℤ → ℝ) {x : ℤ} (hx : x ∈ X) :
    steinOp (shiftL X) (shiftLStar X) (shiftH w) p θ f x =
      -X.indicator (fun z ↦ w z * (p θ x / p θ z) * (f x - f z)) (x - 1) +
        X.indicator (fun z ↦ w x * (p θ z ^ 2 / p θ x ^ 2) * (f z - f x)) (x + 1) := by
  rw [steinOp_def]
  simp only [shiftLStar_apply, yHess_shiftH_apply, inner_fin1, PiLp.smul_apply,
    steinDiff_def, PiLp.sub_apply, shiftL_apply, smul_eq_mul]
  have hpx : p θ x ≠ 0 := (hp_pos x hx).ne'
  have h1 : X.indicator (fun z ↦ -w z * ((p θ z)⁻¹ *
      (X.indicator (fun k ↦ f k * p θ k) (z + 1) - f z * X.indicator (p θ) (z + 1)))) (x - 1) =
      -X.indicator (fun z ↦ w z * (p θ x / p θ z) * (f x - f z)) (x - 1) := by
    by_cases hxm1 : x - 1 ∈ X
    · have hpxm1 : p θ (x - 1) ≠ 0 := (hp_pos (x - 1) hxm1).ne'
      simp only [hxm1, Set.indicator_of_mem, sub_add_cancel, hx]
      field_simp [hpxm1]
    · simp [hxm1]
  have h2 : -((p θ x)⁻¹ * X.indicator (p θ) (x + 1) *
      (-w x * ((p θ x)⁻¹ *
        (X.indicator (fun z ↦ f z * p θ z) (x + 1) - f x * X.indicator (p θ) (x + 1))))) =
      X.indicator (fun z ↦ w x * (p θ z ^ 2 / p θ x ^ 2) * (f z - f x)) (x + 1) := by
    by_cases hxp1 : x + 1 ∈ X
    · simp only [hxp1, Set.indicator_of_mem]
      field_simp [hpx]
    · simp [hxp1]
  linarith

/-- Discrete Stein operator `(T_q f)(x) = 1_X(x + 1) f(x + 1) q(x + 1) τ(x + 1) / q(x) - f(x) τ(x)`
of Fischer, Ebner, and Gaunt (2025). -/
def fischer2025DiscreteOp (X : Set ℤ) (q τ f : ℤ → ℝ) (x : ℤ) : ℝ :=
  X.indicator (fun z ↦ f z * q z * τ z / q x) (x + 1) - f x * τ x

theorem fischer2025DiscreteOp_def (X : Set ℤ) :
    fischer2025DiscreteOp X =
      fun q τ f x ↦ X.indicator (fun z ↦ f z * q z * τ z / q x) (x + 1) - f x * τ x := by rfl

@[simp]
theorem fischer2025DiscreteOp_apply (X : Set ℤ) (q τ f : ℤ → ℝ) (x : ℤ) :
    fischer2025DiscreteOp X q τ f x =
      X.indicator (fun z ↦ f z * q z * τ z / q x) (x + 1) - f x * τ x := by rfl

/-- Representation `A_θ f(x) = T_{p_θ, τ}(g_θ)(x)` of the shift Stein operator in terms of the
Fischer et al. (2025) discrete Stein operator with `τ(z) = 1_X(z - 1) w(z - 1)` and
`g_θ(z) = 1_X(z - 1) (p_θ(z) / p_θ(z - 1)) (f(z) - f(z - 1))`. -/
theorem shift_steinOp_eq_fischer2025Discrete {d : ℕ} (X : Set ℤ) (w : ℤ → ℝ)
    {p : EuclideanSpace ℝ (Fin d) → ℤ → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hp_pos : ∀ z ∈ X, 0 < p θ z) (f : ℤ → ℝ) {x : ℤ} (hx : x ∈ X) :
    let τ : ℤ → ℝ := fun z ↦ X.indicator w (z - 1)
    let gθ : ℤ → ℝ := fun z ↦ X.indicator (fun y ↦ (p θ z / p θ y) * (f z - f y)) (z - 1)
    steinOp (shiftL X) (shiftLStar X) (shiftH w) p θ f x =
      fischer2025DiscreteOp X (p θ) τ gθ x := by
  intro τ gθ
  rw [shift_steinOp_eq X w hp_pos f hx, fischer2025DiscreteOp_apply]
  have hpx : p θ x ≠ 0 := (hp_pos x hx).ne'
  have h1 : X.indicator (fun z ↦ gθ z * p θ z * τ z / p θ x) (x + 1) =
      X.indicator (fun z ↦ w x * (p θ z ^ 2 / p θ x ^ 2) * (f z - f x)) (x + 1) := by
    by_cases hxp1 : x + 1 ∈ X
    · simp only [hxp1, Set.indicator_of_mem, gθ, τ, add_sub_cancel_right, hx]
      field_simp [hpx]
    · simp [hxp1]
  have h2 : gθ x * τ x = X.indicator (fun z ↦ w z * (p θ x / p θ z) * (f x - f z)) (x - 1) := by
    by_cases hxm1 : x - 1 ∈ X
    · simp only [gθ, τ, hxm1, Set.indicator_of_mem]
      ring
    · simp [gθ, τ, hxm1]
  linarith

/-- Closed-form statistical divergence induced by `(shiftL X, shiftLStar X, shiftH w)` on
`Measure.count.restrict X`. -/
theorem shift_scoringDivergence_eq {d : ℕ} {X : Set ℤ} (w : ℤ → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → ℤ → ℝ}
    (hp_pos : ∀ ϑ ∈ Θ, ∀ z ∈ X, 0 < p ϑ z)
    (hReg : HasScoringRuleRegularity (Measure.count.restrict X) Θ p Set.univ
      Set.univ (shiftL X) Set.univ (shiftLStar X) (shiftH w))
    {θStar θ : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ) (hθ : θ ∈ Θ) :
    scoringDivergence (Measure.count.restrict X)
        (unifiedScoringRule (shiftL X) (shiftLStar X) (shiftH w)) (p θStar) (p θ) =
      (1 / 2 : ℝ) * densityExpect (Measure.count.restrict X) (p θStar) fun x ↦
        w x * X.indicator (fun z ↦ (p θ z / p θ x - p θStar z / p θStar x) ^ 2) (x + 1) := by
  let μ := Measure.count.restrict X
  let u := fun ϑ (z : ℤ) ↦ (p ϑ z)⁻¹ • shiftL X (p ϑ) z
  let V := fun ϑ (z : ℤ) ↦ yGrad (shiftH w) z (u ϑ z)
  obtain ⟨hpDom, _, h1Int, hVDom, h3Int, h4Int, h5Int⟩ := hReg
  have hInner_ae : ∀ ϑ, (fun z ↦ p θStar z * ⟪V ϑ z, u θStar z⟫_ℝ) =ᵐ[μ]
      fun z ↦ ⟪V ϑ z, shiftL X (p θStar) z⟫_ℝ := fun ϑ ↦
    ae_eq_count_restrict_iff.mpr fun z hz ↦ by
      dsimp only [u]
      rw [← real_inner_smul_right, smul_smul, mul_inv_cancel₀ (hp_pos θStar hθStar z hz).ne',
        one_smul]
  have hrule : ∀ ϑ ∈ Θ, densityExpect μ (p θStar)
      (fun x ↦ unifiedScoringRule (shiftL X) (shiftLStar X) (shiftH w) x (p ϑ)) =
      (∫ x, p θStar x * shiftH w x (u ϑ x) ∂μ) +
        (∫ x, p θStar x * ⟪V ϑ x, u θStar x⟫_ℝ ∂μ) -
        (∫ x, p θStar x * ⟪V ϑ x, u ϑ x⟫_ℝ ∂μ) := fun ϑ hϑ ↦ by
    simp only [densityExpect_def, unifiedScoringRule_def, mul_sub, mul_add]
    erw [integral_sub ((h1Int ϑ hϑ θStar hθStar).add (h3Int ϑ hϑ θStar hθStar))
      (h4Int ϑ hϑ θStar hθStar),
      integral_add (h1Int ϑ hϑ θStar hθStar) (h3Int ϑ hϑ θStar hθStar)]
    rw [shift_isAdjointPair X (p θStar) (hpDom θStar hθStar) (V ϑ) (hVDom ϑ hϑ)
      (h3Int ϑ hϑ θStar hθStar) ((h5Int ϑ hϑ θStar hθStar).congr (hInner_ae ϑ)),
      integral_congr_ae (hInner_ae ϑ).symm]
  have hae : (fun x ↦ p θStar x * ((1 / 2 : ℝ) *
      (w x * X.indicator (fun z ↦ (p θ z / p θ x - p θStar z / p θStar x) ^ 2) (x + 1)))) =ᵐ[μ]
      fun x ↦ (p θStar x * shiftH w x (u θ x) - p θStar x * shiftH w x (u θStar x)) -
        (p θStar x * ⟪V θ x, u θ x⟫_ℝ - p θStar x * ⟪V θ x, u θStar x⟫_ℝ) :=
    ae_eq_count_restrict_iff.mpr fun x _ ↦ by
      simp only [u, V, shiftH_apply, yGrad_shiftH_apply, inner_fin1, PiLp.smul_apply,
        shiftL_apply, smul_eq_mul]
      by_cases hx1 : x + 1 ∈ X
      · simp only [hx1, Set.indicator_of_mem, div_eq_mul_inv]
        ring
      · simp [hx1]
  rw [← densityExpect_const_mul μ (p θStar) (1 / 2 : ℝ), scoringDivergence_def,
    hrule θ hθ, hrule θStar hθStar, densityExpect_def, integral_congr_ae hae]
  erw [integral_sub ((h1Int θ hθ θStar hθStar).sub (h1Int θStar hθStar θStar hθStar))
      ((h4Int θ hθ θStar hθStar).sub (h5Int θ hθ θStar hθStar)),
    integral_sub (h1Int θ hθ θStar hθStar) (h1Int θStar hθStar θStar hθStar),
    integral_sub (h4Int θ hθ θStar hθStar) (h5Int θ hθ θStar hθStar)]
  ring

/-- Closed-form Dirichlet form induced by `(shiftL X, shiftH w)` on `Measure.count.restrict X`. -/
theorem shift_dirichletForm_eq {d : ℕ} (X : Set ℤ) (w : ℤ → ℝ)
    {p : EuclideanSpace ℝ (Fin d) → ℤ → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hp_pos : ∀ z ∈ X, 0 < p θ z) (f g : ℤ → ℝ) :
    dirichletForm (Measure.count.restrict X) (shiftL X) (shiftH w) p θ f g =
      densityExpect (Measure.count.restrict X) (p θ) fun x ↦
        w x * X.indicator
          (fun z ↦ (p θ z ^ 2 / p θ x ^ 2) * (f z - f x) * (g z - g x)) (x + 1) := by
  rw [dirichletForm_def, ← densityExpect_neg, densityExpect_def, densityExpect_def]
  refine integral_congr_ae (ae_eq_count_restrict_iff.mpr fun x hx ↦ ?_)
  congr 1
  simp only [yHess_shiftH_apply, inner_fin1, PiLp.smul_apply, steinDiff_def,
    PiLp.sub_apply, shiftL_apply, smul_eq_mul]
  by_cases hx1 : x + 1 ∈ X
  · have hpx : p θ x ≠ 0 := (hp_pos x hx).ne'
    simp only [hx1, Set.indicator_of_mem]
    field_simp [hpx]
  · simp [hx1]

end ShiftFormulas

/-! ### Integer-Interval `D_θ`-Kernel and Stein-Pair Contraction Criteria -/

section ShiftPropositions

private lemma eqOn_of_succ_eq_le {X : Set ℤ} [hX : X.OrdConnected] {f : ℤ → ℝ}
    (hstep : ∀ x ∈ X, x + 1 ∈ X → f (x + 1) = f x) :
    ∀ {a b : ℤ}, a ∈ X → b ∈ X → a ≤ b → f b = f a := by
  intro a b ha hb hab
  have hind : ∀ n : ℕ, a + (n : ℤ) ∈ X → f (a + (n : ℤ)) = f a := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn1
      have hn_mem : a + (n : ℤ) ∈ X :=
        hX.out ha hn1 ⟨by omega, by omega⟩
      have hsucc : a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 := by omega
      rw [hsucc, hstep (a + (n : ℤ)) hn_mem (hsucc ▸ hn1), ih hn_mem]
  have hb_eq : a + ((b - a).toNat : ℤ) = b := by omega
  rw [← hb_eq]
  exact hind (b - a).toNat (hb_eq.symm ▸ hb)

private lemma eqOn_const_of_succ_eq {X : Set ℤ} [hX : X.OrdConnected] {f : ℤ → ℝ}
    (hstep : ∀ x ∈ X, x + 1 ∈ X → f (x + 1) = f x) :
    ∃ c : ℝ, Set.EqOn f (fun _ ↦ c) X := by
  by_cases hne : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨f x₀, fun y hy ↦ ?_⟩
    rcases le_total x₀ y with hle | hle
    · exact eqOn_of_succ_eq_le hstep hx₀ hy hle
    · exact (eqOn_of_succ_eq_le hstep hy hx₀ hle).symm
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨0, fun _ hx ↦ False.elim hx⟩

/-- For any order-connected integer subset `X ⊆ ℤ` (an integer interval), the forward shift
operator `shiftL X` satisfies the `D_θ`-kernel condition on `Measure.count.restrict X`. -/
theorem hasDKernel_shift {d : ℕ} {X : Set ℤ} [hX : X.OrdConnected]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → ℤ → ℝ}
    (domL : Set (ℤ → ℝ)) (hp_pos : ∀ θ ∈ Θ, ∀ x ∈ X, 0 < p θ x) :
    HasDKernel (Measure.count.restrict X) Θ p domL (shiftL X) := by
  intro θ hθ f _ _
  refine ⟨fun hDf ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hDf_on : Set.EqOn (steinDiff (shiftL X) p θ f) 0 X :=
      ae_eq_count_restrict_iff.mp hDf
    obtain ⟨c, hc⟩ := eqOn_const_of_succ_eq (X := X) (f := f) fun x hx hx1 ↦ by
      have h0 : steinDiff (shiftL X) p θ f x 0 = 0 :=
        congrArg (fun v : E1 ↦ v 0) (hDf_on hx)
      simp only [steinDiff_def, PiLp.smul_apply, PiLp.sub_apply, shiftL_apply, smul_eq_mul,
        hx1, Set.indicator_of_mem] at h0
      have hsub : f (x + 1) * p θ (x + 1) - f x * p θ (x + 1) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (hp_pos θ hθ x hx).ne')
      have hmul : (f (x + 1) - f x) * p θ (x + 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (hp_pos θ hθ (x + 1) hx1).ne')
    exact ⟨c, ae_eq_count_restrict_iff.mpr hc⟩
  · have hc_on : Set.EqOn f (fun _ ↦ c) X := ae_eq_count_restrict_iff.mp hc
    refine ae_eq_count_restrict_iff.mpr fun x hx ↦ fin1_ext ?_
    simp only [steinDiff_def, PiLp.smul_apply, PiLp.sub_apply, shiftL_apply, smul_eq_mul,
      Pi.zero_apply, PiLp.zero_apply]
    by_cases hx1 : x + 1 ∈ X
    · simp only [hx1, Set.indicator_of_mem, hc_on hx, hc_on hx1, sub_self, mul_zero]
    · simp [hx1]

private lemma densityExpect_steinOp_shift_eq_zero {d : ℕ} {X : Set ℤ}
    {p : EuclideanSpace ℝ (Fin d) → ℤ → ℝ} {h : ℤ → E1 → ℝ}
    (θ : EuclideanSpace ℝ (Fin d)) (hp_pos : ∀ x ∈ X, 0 < p θ x)
    (hp_int : ∫ x, p θ x ∂(Measure.count.restrict X) = 1) {f : ℤ → ℝ}
    (hf : f ∈ domSteinOp (Measure.count.restrict X) p Set.univ (shiftL X)
      Set.univ (shiftLStar X) h θ) :
    densityExpect (Measure.count.restrict X) (p θ)
      (steinOp (shiftL X) (shiftLStar X) h p θ f) = 0 := by
  let μ := Measure.count.restrict X
  have hp_nn : 0 ≤ᵐ[μ] p θ :=
    (ae_restrict_mem MeasurableSet.of_discrete).mono fun z hz ↦ (hp_pos z hz).le
  have := isProbabilityMeasure_modelMeasure Measurable.of_discrete.aemeasurable hp_nn hp_int
  let u := fun z ↦ (p θ z)⁻¹ • shiftL X (p θ) z
  let V := fun z ↦ yHess h z (u z) (steinDiff (shiftL X) p θ f z)
  have h1 : Integrable (fun x ↦ p θ x * shiftLStar X V x) μ := by
    have hLp := hf.2.2.2.1.integrable one_le_two
    rw [modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      Measurable.of_discrete.aemeasurable hp_nn] at hLp
    exact hLp
  have h2 : Integrable (fun x ↦ p θ x * ⟪V x, u x⟫_ℝ) μ := by
    have hLp := hf.2.2.2.2.1.integrable one_le_two
    rw [modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      Measurable.of_discrete.aemeasurable hp_nn] at hLp
    exact hLp
  have hInner : (fun x ↦ ⟪V x, shiftL X (p θ) x⟫_ℝ) =ᵐ[μ] fun x ↦ p θ x * ⟪V x, u x⟫_ℝ :=
    ae_eq_count_restrict_iff.mpr fun x hx ↦ by
      dsimp only [u]
      rw [← real_inner_smul_right, smul_smul, mul_inv_cancel₀ (hp_pos x hx).ne', one_smul]
  simp only [densityExpect_def, steinOp_def, mul_sub]
  rw [integral_sub h1 h2,
    shift_isAdjointPair X (p θ) trivial V trivial h1 (h2.congr hInner.symm),
    integral_congr_ae hInner, sub_self]

/-- On an order-connected integer subset `X ⊆ ℤ`, if `h_{yy}(x, y) < 0` (`IsNegDefAt h x y` for
`x ∈ X` and `y ∈ Y`) and there exists a strictly increasing function `Ψ : (0, ∞) → ℝ` with
`Ψ(p_{θ*} / p_θ) ∈ F θ` for all `θ* ∈ Θ`, then `(A_θ, F θ)` is a Stein pair on
`Measure.count.restrict X`. -/
theorem isSteinPair_shift_of_strictMono {d : ℕ} {X : Set ℤ} [hX : X.OrdConnected]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → ℤ → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin 1))} {h : ℤ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hp_pos : ∀ ϑ ∈ Θ, ∀ x ∈ X, 0 < p ϑ x)
    (hp_int : ∀ ϑ ∈ Θ, ∫ x, p ϑ x ∂(Measure.count.restrict X) = 1)
    (hp_ident : ∀ ϑ ∈ Θ, ∀ ϑ' ∈ Θ,
      (p ϑ =ᵐ[Measure.count.restrict X] p ϑ') ↔ ϑ = ϑ')
    (huY : ∀ ϑ ∈ Θ, ∀ x ∈ X, (p ϑ x)⁻¹ • shiftL X (p ϑ) x ∈ Y)
    (hNegDef : ∀ x ∈ X, ∀ y ∈ Y, IsNegDefAt h x y)
    (F : EuclideanSpace ℝ (Fin d) → Set (ℤ → ℝ))
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    (hClass : IsSteinClass (Measure.count.restrict X) Θ p Set.univ (shiftL X)
      Set.univ (shiftLStar X) h θ (F θ))
    {Ψ : ℝ → ℝ} (hΨ : StrictMonoOn Ψ (Set.Ioi 0))
    (hΨMem : ∀ θStar ∈ Θ, (fun x ↦ Ψ (p θStar x / p θ x)) ∈ F θ) :
    IsSteinPair (Measure.count.restrict X) Θ (shiftL X) (shiftLStar X) h p θ (F θ) := by
  let μ := Measure.count.restrict X
  intro θStar hθStar
  refine ⟨fun hZero ↦ ?_, fun hEq f hf ↦ ?_⟩
  · let r : ℤ → ℝ := fun z ↦ p θStar z / p θ z
    let fθ : ℤ → ℝ := fun z ↦ Ψ (r z)
    let u : EuclideanSpace ℝ (Fin d) → ℤ → E1 := fun ϑ z ↦ (p ϑ z)⁻¹ • shiftL X (p ϑ) z
    let V : ℤ → E1 := fun z ↦ yHess h z (u θ z) (steinDiff (shiftL X) p θ fθ z)
    let hyy : ℤ → ℝ := fun z ↦ ⟪yHess h z (u θ z) (e0 1), e0 1⟫_ℝ
    have hyy_neg : ∀ z ∈ X, hyy z < 0 := fun z hz ↦ by
      have he0 : e0 1 ≠ 0 := fun h0 ↦ by
        have := congrArg (fun v : E1 ↦ v 0) h0; simp at this
      exact hNegDef z hz (u θ z) (huY θ hθ z hz) (e0 1) he0
    have hInt1 := hClass.2.1 fθ (hΨMem θStar hθStar) θStar hθStar
    have hInt2 := hClass.2.2 fθ (hΨMem θStar hθStar) θStar hθStar
    have hIntCross : Integrable (fun z ↦ ⟪V z, shiftL X (p θStar) z⟫_ℝ) μ :=
      shift_integrable_cross_of_integrable_lstar hInt1
    have hInnerStar : (fun z ↦ ⟪V z, shiftL X (p θStar) z⟫_ℝ) =ᵐ[μ]
        fun z ↦ p θStar z * ⟪V z, u θStar z⟫_ℝ :=
      ae_eq_count_restrict_iff.mpr fun z hz ↦ by
        dsimp only [u]
        rw [← real_inner_smul_right, smul_smul,
          mul_inv_cancel₀ (hp_pos θStar hθStar z hz).ne', one_smul]
    let term : ℤ → ℝ := fun x ↦
      -(p θ x * hyy x * X.indicator (fun z ↦
        (p θ z / p θ x) ^ 2 * (Ψ (r z) - Ψ (r x)) * (r z - r x)) (x + 1))
    have hterm_ae : (fun x ↦ -(p θStar x * ⟪V x, u θStar x - u θ x⟫_ℝ)) =ᵐ[μ] term :=
      ae_eq_count_restrict_iff.mpr fun x hx ↦ by
        have hVz : V x = e0 ((steinDiff (shiftL X) p θ fθ x) 0 * hyy x) :=
          fin1_clm_apply (yHess h x (u θ x)) (steinDiff (shiftL X) p θ fθ x)
        rw [hVz, inner_fin1]
        simp only [e0_apply, steinDiff_def, u, PiLp.sub_apply, PiLp.smul_apply, shiftL_apply,
          smul_eq_mul, term, fθ, r]
        by_cases hx1 : x + 1 ∈ X
        · have hpx : p θ x ≠ 0 := (hp_pos θ hθ x hx).ne'
          have hpx1 : p θ (x + 1) ≠ 0 := (hp_pos θ hθ (x + 1) hx1).ne'
          have hpsx : p θStar x ≠ 0 := (hp_pos θStar hθStar x hx).ne'
          simp only [hx1, Set.indicator_of_mem]
          field_simp [hpx, hpx1, hpsx]
        · simp [hx1]
    have hIntTerm : Integrable term μ :=
      (((hIntCross.congr hInnerStar).sub hInt2).neg.congr (ae_eq_count_restrict_iff.mpr fun x _ ↦ by
        dsimp only [Pi.neg_apply, Pi.sub_apply, V, u]
        rw [inner_sub_right, mul_sub])).congr hterm_ae
    have hIntZero : ∫ x, term x ∂μ = 0 := by
      rw [← integral_congr_ae hterm_ae]
      have hExp : densityExpect μ (p θStar) (steinOp (shiftL X) (shiftLStar X) h p θ fθ) =
          ∫ x, p θStar x * ⟪V x, u θStar x - u θ x⟫_ℝ ∂μ := by
        simp only [densityExpect_def, steinOp_def, mul_sub]
        rw [integral_sub hInt1 hInt2, shift_isAdjointPair X (p θStar) trivial V trivial hInt1
          hIntCross, integral_congr_ae hInnerStar,
          ← integral_sub (hIntCross.congr hInnerStar) hInt2]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [V, u]; rw [inner_sub_right, mul_sub])
      rw [integral_neg, ← hExp, hZero fθ (hΨMem θStar hθStar), neg_zero]
    have hterm_nn : ∀ᵐ x ∂μ, 0 ≤ term x :=
      (ae_restrict_mem MeasurableSet.of_discrete).mono fun x hx ↦ by
        dsimp only [term]
        by_cases hx1 : x + 1 ∈ X
        · simp only [hx1, Set.indicator_of_mem]
          have hr1 : 0 < r x := div_pos (hp_pos θStar hθStar x hx) (hp_pos θ hθ x hx)
          have hr2 : 0 < r (x + 1) :=
            div_pos (hp_pos θStar hθStar (x + 1) hx1) (hp_pos θ hθ (x + 1) hx1)
          have hmono : 0 ≤ (Ψ (r (x + 1)) - Ψ (r x)) * (r (x + 1) - r x) := by
            rcases lt_trichotomy (r x) (r (x + 1)) with hlt | heq | hgt
            · exact mul_nonneg (sub_nonneg.mpr (hΨ hr1 hr2 hlt).le) (sub_nonneg.mpr hlt.le)
            · simp [heq]
            · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hΨ hr2 hr1 hgt).le)
                (sub_nonpos.mpr hgt.le)
          have hfac : p θ x * hyy x * (p θ (x + 1) / p θ x) ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_neg_of_pos_of_neg (hp_pos θ hθ x hx) (hyy_neg x hx)).le (sq_nonneg _)
          nlinarith
        · simp [hx1]
    have hterm_zero : Set.EqOn term 0 X :=
      ae_eq_count_restrict_iff.mp
        ((integral_eq_zero_iff_of_nonneg_ae hterm_nn hIntTerm).mp hIntZero)
    obtain ⟨c, hc⟩ := eqOn_const_of_succ_eq (X := X) (f := r) fun x hx hx1 ↦ by
      have h0 : term x = 0 := hterm_zero hx
      dsimp only [term] at h0
      simp only [hx1, Set.indicator_of_mem, neg_eq_zero] at h0
      have hfac : p θ x * hyy x * (p θ (x + 1) / p θ x) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hp_pos θ hθ x hx).ne' (hyy_neg x hx).ne)
          (pow_ne_zero 2 (div_ne_zero (hp_pos θ hθ (x + 1) hx1).ne' (hp_pos θ hθ x hx).ne'))
      have hprod : (Ψ (r (x + 1)) - Ψ (r x)) * (r (x + 1) - r x) = 0 := by
        have hmul : (p θ x * hyy x * (p θ (x + 1) / p θ x) ^ 2) *
            ((Ψ (r (x + 1)) - Ψ (r x)) * (r (x + 1) - r x)) = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hfac
      by_contra hne
      have hr1 : 0 < r x := div_pos (hp_pos θStar hθStar x hx) (hp_pos θ hθ x hx)
      have hr2 : 0 < r (x + 1) :=
        div_pos (hp_pos θStar hθStar (x + 1) hx1) (hp_pos θ hθ (x + 1) hx1)
      rcases lt_trichotomy (r x) (r (x + 1)) with hlt | heq | hgt
      · exact absurd hprod (mul_ne_zero (sub_ne_zero.mpr (hΨ hr1 hr2 hlt).ne')
          (sub_ne_zero.mpr hlt.ne'))
      · exact hne heq.symm
      · exact absurd hprod (mul_ne_zero (sub_ne_zero.mpr (hΨ hr2 hr1 hgt).ne)
          (sub_ne_zero.mpr hgt.ne))
    have hp_mul : p θStar =ᵐ[μ] fun x ↦ c * p θ x :=
      ae_eq_count_restrict_iff.mpr fun x hx ↦
        (div_eq_iff (hp_pos θ hθ x hx).ne').mp (hc hx)
    have hc1 : c = 1 := by
      have h1 := hp_int θStar hθStar
      rw [integral_congr_ae hp_mul, integral_const_mul, hp_int θ hθ, mul_one] at h1
      exact h1
    exact ((hp_ident θStar hθStar θ hθ).mp
      (hp_mul.mono fun x hx ↦ by simpa [hc1] using hx)).symm
  · subst hEq
    exact densityExpect_steinOp_shift_eq_zero θ (hp_pos θ hθ) (hp_int θ hθ) (hClass.1 hf)

end ShiftPropositions

/-! ### Poisson Distribution Asymptotic Efficiency Example -/

section PoissonExample

/-- Nonnegative integer support `{0, 1, 2, ...} = Set.Ici (0 : ℤ)` of the Poisson distribution. -/
def poissonSupport : Set ℤ := Set.Ici (0 : ℤ)

theorem poissonSupport_def : poissonSupport = Set.Ici (0 : ℤ) := by rfl

@[simp]
theorem mem_poissonSupport (x : ℤ) : x ∈ poissonSupport ↔ 0 ≤ x := by rfl

/-- `poissonSupport = {0, 1, 2, ...}` is an order-connected integer interval. -/
instance instOrdConnectedPoissonSupport : poissonSupport.OrdConnected := Set.ordConnected_Ici

/-- Probability mass function `p_θ(x) = (θ^x / x!) exp(-θ)` for `x ≥ 0` (and `0` for `x < 0`) of
the Poisson distribution with rate `θ`. -/
def poissonDensity (θ : ℝ) (x : ℤ) : ℝ :=
  if 0 ≤ x then θ ^ x.toNat / (x.toNat.factorial : ℝ) * Real.exp (-θ) else 0

theorem poissonDensity_def (θ : ℝ) :
    poissonDensity θ =
      fun x : ℤ ↦ if 0 ≤ x then θ ^ x.toNat / (x.toNat.factorial : ℝ) * Real.exp (-θ) else 0 := by
  rfl

@[simp]
theorem poissonDensity_apply (θ : ℝ) (x : ℤ) :
    poissonDensity θ x =
      if 0 ≤ x then θ ^ x.toNat / (x.toNat.factorial : ℝ) * Real.exp (-θ) else 0 := by rfl

/-- Quadratic shift weight `w(x) = (x + 1)²` for the Poisson Stein operator. -/
def poissonWeight (x : ℤ) : ℝ := ((x : ℝ) + 1) ^ 2

theorem poissonWeight_def : poissonWeight = fun x : ℤ ↦ ((x : ℝ) + 1) ^ 2 := by rfl

@[simp]
theorem poissonWeight_apply (x : ℤ) : poissonWeight x = ((x : ℝ) + 1) ^ 2 := by rfl

/-- Strict positivity of `poissonWeight x = (x + 1)²` on `poissonSupport = {0, 1, 2, ...}`. -/
theorem poissonWeight_pos {x : ℤ} (hx : x ∈ poissonSupport) : 0 < poissonWeight x := by
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  rw [poissonWeight_apply]
  exact sq_pos_of_pos (by linarith)

/-- Strict positivity of `poissonDensity θ x` for `θ > 0` and `x ∈ poissonSupport`. -/
theorem poissonDensity_pos {θ : ℝ} (hθ : 0 < θ) {x : ℤ} (hx : x ∈ poissonSupport) :
    0 < poissonDensity θ x := by
  have hx0 : 0 ≤ x := hx
  simp only [poissonDensity_apply, hx0, ↓reduceIte]
  have hfac : (0 : ℝ) < (x.toNat.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

private lemma poissonDensity_natCast (θ : ℝ) (n : ℕ) :
    poissonDensity θ (n : ℤ) = θ ^ n / (n.factorial : ℝ) * Real.exp (-θ) := by
  simp [poissonDensity_apply]

private lemma summable_norm_poissonDensity (θ : ℝ) :
    Summable (fun n : ℕ ↦ ‖poissonDensity θ (n : ℤ)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ le_of_eq ?_)
    ((Real.summable_pow_div_factorial |θ|).mul_right (Real.exp (-θ)))
  rw [poissonDensity_natCast, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    Nat.abs_cast, abs_of_pos (Real.exp_pos _)]

/-- Summability of the Poisson probability mass function `n ↦ poissonDensity θ n`. -/
theorem summable_poissonDensity (θ : ℝ) :
    Summable (fun n : ℕ ↦ poissonDensity θ (n : ℤ)) :=
  Summable.of_norm (summable_norm_poissonDensity θ)

/-- Normalization `∑_{n=0}^∞ p_θ(n) = 1` of the Poisson probability mass function. -/
theorem poissonDensity_tsum_eq_one (θ : ℝ) :
    (∑' n : ℕ, poissonDensity θ (n : ℤ)) = 1 := by
  simp_rw [poissonDensity_natCast]
  rw [tsum_mul_right]
  have hexp : (∑' n : ℕ, θ ^ n / (n.factorial : ℝ)) = Real.exp θ := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma summable_poissonSupport_iff {g : ℤ → ℝ} :
    Summable (fun x : ℤ ↦ ‖poissonSupport.indicator g x‖) ↔
      Summable (fun n : ℕ ↦ ‖g (n : ℤ)‖) := by
  have hvanish : ∀ x : ℤ, x ∉ Set.range (Nat.cast : ℕ → ℤ) →
      ‖poissonSupport.indicator g x‖ = 0 := by
    intro x hx
    have hneg : ¬ (0 ≤ x) := fun h0 ↦ hx ⟨x.toNat, Int.toNat_of_nonneg h0⟩
    simp [poissonSupport_def, hneg]
  rw [← Nat.cast_injective.summable_iff hvanish]
  refine summable_congr fun n ↦ ?_
  simp [poissonSupport_def]

private lemma integrable_poissonSupport_iff {g : ℤ → ℝ} :
    Integrable g (Measure.count.restrict poissonSupport) ↔
      Summable (fun n : ℕ ↦ ‖g (n : ℤ)‖) :=
  integrable_count_restrict_iff.trans summable_poissonSupport_iff

private lemma integral_poissonSupport_eq_tsum {g : ℤ → ℝ}
    (hg : Summable (fun n : ℕ ↦ ‖g (n : ℤ)‖)) :
    ∫ x, g x ∂(Measure.count.restrict poissonSupport) = ∑' n : ℕ, g (n : ℤ) := by
  rw [integral_count_restrict_eq_tsum (integrable_poissonSupport_iff.mpr hg)]
  have hsupp : Function.support (poissonSupport.indicator g) ⊆ Set.range (Nat.cast : ℕ → ℤ) := by
    intro x hx
    have hx_mem : x ∈ poissonSupport := by
      by_contra hnot
      exact hx (Set.indicator_of_notMem hnot g)
    exact ⟨x.toNat, Int.toNat_of_nonneg hx_mem⟩
  rw [← Nat.cast_injective.tsum_eq hsupp]
  refine tsum_congr fun n ↦ ?_
  simp [poissonSupport_def]

/-- Integrability of `poissonDensity θ` with respect to `Measure.count.restrict poissonSupport`. -/
theorem integrable_poissonDensity (θ : ℝ) :
    Integrable (poissonDensity θ) (Measure.count.restrict poissonSupport) :=
  integrable_poissonSupport_iff.mpr (summable_norm_poissonDensity θ)

/-- Measure-theoretic normalization `∫ x, p_θ(x) d(Measure.count.restrict poissonSupport) = 1`. -/
theorem poissonDensity_integral_eq_one (θ : ℝ) :
    ∫ x, poissonDensity θ x ∂(Measure.count.restrict poissonSupport) = 1 := by
  rw [integral_poissonSupport_eq_tsum (summable_norm_poissonDensity θ), poissonDensity_tsum_eq_one]

private lemma summable_poisson_moment (θ : ℝ) (k : ℕ) :
    Summable (fun n : ℕ ↦ ‖poissonDensity θ (n : ℤ) * (n : ℝ) ^ k‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((Real.summable_pow_div_factorial (|θ| * (2 : ℝ) ^ k)).mul_right (Real.exp (-θ)))
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self.le
  have hnk : (n : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ n :=
    (pow_le_pow_left₀ (Nat.cast_nonneg n) hn2 k).trans_eq (by rw [← pow_mul, mul_comm, pow_mul])
  rw [poissonDensity_natCast, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_pow,
    Nat.abs_cast, abs_of_pos (Real.exp_pos _), Nat.abs_cast, mul_pow,
    show |θ| ^ n / (n.factorial : ℝ) * Real.exp (-θ) * (n : ℝ) ^ k =
      (|θ| ^ n * (n : ℝ) ^ k) / (n.factorial : ℝ) * Real.exp (-θ) by ring]
  gcongr

private lemma summable_poisson_quad (θ a₀ a₁ a₂ : ℝ) :
    Summable (fun n : ℕ ↦
      ‖poissonDensity θ (n : ℤ) * (a₀ + a₁ * (n : ℝ) + a₂ * (n : ℝ) ^ 2)‖) := by
  have h0 := (summable_poisson_moment θ 0).mul_left |a₀|
  have h1 := (summable_poisson_moment θ 1).mul_left |a₁|
  have h2 := (summable_poisson_moment θ 2).mul_left |a₂|
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ((h0.add h1).add h2)
  have hsplit : poissonDensity θ (n : ℤ) * (a₀ + a₁ * (n : ℝ) + a₂ * (n : ℝ) ^ 2) =
      a₀ * (poissonDensity θ (n : ℤ) * (n : ℝ) ^ 0) +
      a₁ * (poissonDensity θ (n : ℤ) * (n : ℝ) ^ 1) +
      a₂ * (poissonDensity θ (n : ℤ) * (n : ℝ) ^ 2) := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  gcongr
  · refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Real.norm_eq_abs, le_rfl]
  · simp only [norm_mul, Real.norm_eq_abs, le_rfl]

private lemma poisson_moment_one (θ : ℝ) :
    (∑' n : ℕ, poissonDensity θ (n : ℤ) * (n : ℝ)) = θ := by
  have hsum : Summable (fun n : ℕ ↦ poissonDensity θ (n : ℤ) * (n : ℝ)) :=
    Summable.of_norm (by simpa using summable_poisson_moment θ 1)
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  have hsucc : (fun n : ℕ ↦ poissonDensity θ ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ ↦ θ * poissonDensity θ (n : ℤ) := by
    ext n
    rw [poissonDensity_natCast, poissonDensity_natCast, pow_succ', Nat.factorial_succ,
      Nat.cast_mul]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hn1]
  rw [hsucc, tsum_mul_left, poissonDensity_tsum_eq_one, mul_one]

private lemma poisson_factorial_moment_two (θ : ℝ) :
    (∑' n : ℕ, poissonDensity θ (n : ℤ) * ((n : ℝ) * ((n : ℝ) - 1))) = θ ^ 2 := by
  have hsum : Summable (fun n : ℕ ↦ poissonDensity θ (n : ℤ) * ((n : ℝ) * ((n : ℝ) - 1))) :=
    Summable.of_norm ((summable_poisson_quad θ 0 (-1) 1).congr fun n ↦ by
      congr 1; ring)
  rw [hsum.tsum_eq_zero_add]
  have hsum1 : Summable (fun n : ℕ ↦
      poissonDensity θ ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1))) :=
    hsum.comp_injective Nat.succ_injective
  rw [hsum1.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.cast_one, sub_self]
  have hsucc2 : (fun n : ℕ ↦ poissonDensity θ ((n + 1 + 1 : ℕ) : ℤ) *
      (((n + 1 + 1 : ℕ) : ℝ) * (((n + 1 + 1 : ℕ) : ℝ) - 1))) =
      fun n : ℕ ↦ θ ^ 2 * poissonDensity θ (n : ℤ) := by
    ext n
    rw [poissonDensity_natCast, poissonDensity_natCast, pow_succ', pow_succ',
      Nat.factorial_succ, Nat.factorial_succ]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    push_cast
    rw [add_sub_cancel_right]
    field_simp [hn1, hn2]
  rw [hsucc2, tsum_mul_left, poissonDensity_tsum_eq_one, mul_one]

private lemma poisson_quad_expect (θ a₀ a₁ a₂ : ℝ) :
    densityExpect (Measure.count.restrict poissonSupport) (poissonDensity θ)
      (fun x : ℤ ↦ a₀ + a₁ * (x : ℝ) + a₂ * (x : ℝ) ^ 2) =
      a₀ + a₁ * θ + a₂ * (θ ^ 2 + θ) := by
  rw [densityExpect_def, integral_poissonSupport_eq_tsum (by
    simpa using summable_poisson_quad θ a₀ a₁ a₂)]
  have hs0 : Summable (fun n : ℕ ↦ poissonDensity θ (n : ℤ)) :=
    Summable.of_norm (by simpa using summable_poisson_moment θ 0)
  have hs1 : Summable (fun n : ℕ ↦ poissonDensity θ (n : ℤ) * (n : ℝ)) :=
    Summable.of_norm (by simpa using summable_poisson_moment θ 1)
  have hs2 : Summable (fun n : ℕ ↦ poissonDensity θ (n : ℤ) * ((n : ℝ) * ((n : ℝ) - 1))) :=
    Summable.of_norm ((summable_poisson_quad θ 0 (-1) 1).congr fun n ↦ by congr 1; ring)
  have hpt : (fun n : ℕ ↦ poissonDensity θ (n : ℤ) *
      (a₀ + a₁ * ((n : ℤ) : ℝ) + a₂ * ((n : ℤ) : ℝ) ^ 2)) =
      fun n : ℕ ↦ (a₀ * poissonDensity θ (n : ℤ) +
        (a₁ + a₂) * (poissonDensity θ (n : ℤ) * (n : ℝ))) +
        a₂ * (poissonDensity θ (n : ℤ) * ((n : ℝ) * ((n : ℝ) - 1))) := by
    ext n; simp only [Int.cast_natCast]; ring
  rw [hpt, ((hs0.mul_left a₀).add (hs1.mul_left (a₁ + a₂))).tsum_add (hs2.mul_left a₂),
    (hs0.mul_left a₀).tsum_add (hs1.mul_left (a₁ + a₂)),
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    poissonDensity_tsum_eq_one, poisson_moment_one, poisson_factorial_moment_two]
  ring

private lemma poissonDensity_succ_div {θ : ℝ} (hθ : 0 < θ) {z : ℤ} (hz : 0 ≤ z) :
    poissonDensity θ (z + 1) / poissonDensity θ z = θ / ((z : ℝ) + 1) := by
  set n := z.toNat
  have hz_eq : (n : ℤ) = z := Int.toNat_of_nonneg hz
  have hz_pos : poissonDensity θ z ≠ 0 := (poissonDensity_pos hθ hz).ne'
  rw [div_eq_iff hz_pos]
  rw [← hz_eq]
  have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, poissonDensity_natCast, poissonDensity_natCast, pow_succ', Nat.factorial_succ]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hn1]

/-- Closed-form Poisson Stein operator
`A_θ f(x) = -θ x (f(x) - f(x - 1)) + θ² (f(x + 1) - f(x))` for `x ∈ poissonSupport`. -/
theorem poisson_steinOp_eq {θ : ℝ} (hθ : 0 < θ) (f : ℤ → ℝ) {x : ℤ} (hx : x ∈ poissonSupport) :
    steinOp (shiftL poissonSupport) (shiftLStar poissonSupport) (shiftH poissonWeight)
      (fun ϑ z ↦ poissonDensity (ϑ 0) z) (EuclideanSpace.single (0 : Fin 1) θ) f x =
      -θ * (x : ℝ) * (f x - f (x - 1)) + θ ^ 2 * (f (x + 1) - f x) := by
  have hx0 : 0 ≤ x := hx
  have hxp1 : x + 1 ∈ poissonSupport := by simp; omega
  have htheta0 : (EuclideanSpace.single (0 : Fin 1) θ) 0 = θ := by simp [EuclideanSpace.single]
  rw [shift_steinOp_eq poissonSupport poissonWeight (p := fun ϑ z ↦ poissonDensity (ϑ 0) z)
    (θ := EuclideanSpace.single (0 : Fin 1) θ)
    (fun z hz ↦ by simpa [htheta0] using poissonDensity_pos hθ hz) f hx]
  simp only [htheta0]
  have hright : poissonSupport.indicator (fun z ↦ poissonWeight x *
      (poissonDensity θ z ^ 2 / poissonDensity θ x ^ 2) * (f z - f x)) (x + 1) =
      θ ^ 2 * (f (x + 1) - f x) := by
    simp only [hxp1, Set.indicator_of_mem, poissonWeight_apply, ← div_pow,
      poissonDensity_succ_div hθ hx0]
    have hx1_ne : (x : ℝ) + 1 ≠ 0 := by
      have : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
      linarith
    field_simp [hx1_ne]
  have hleft : -poissonSupport.indicator (fun z ↦ poissonWeight z *
      (poissonDensity θ x / poissonDensity θ z) * (f x - f z)) (x - 1) =
      -θ * (x : ℝ) * (f x - f (x - 1)) := by
    by_cases hxm1 : 0 ≤ x - 1
    · have hmem : x - 1 ∈ poissonSupport := hxm1
      have hx_ne : (x : ℝ) ≠ 0 := by
        have hx1 : 1 ≤ x := by omega
        have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
        linarith
      have hdiv : poissonDensity θ x / poissonDensity θ (x - 1) = θ / (x : ℝ) := by
        have h1 := poissonDensity_succ_div hθ hxm1
        rw [sub_add_cancel] at h1
        rw [h1]
        push_cast
        rw [sub_add_cancel]
      simp only [hmem, Set.indicator_of_mem, poissonWeight_apply, hdiv]
      push_cast
      rw [sub_add_cancel]
      field_simp [hx_ne]
    · have hx_eq0 : x = 0 := by omega
      subst hx_eq0
      have hnot : (-1 : ℤ) ∉ poissonSupport := by simp
      simp [hnot]
  rw [hleft, hright]

/-- Fisher score `∂_θ log p_θ(x) = x / θ - 1` of the Poisson distribution for `θ > 0` and
`x ∈ poissonSupport`. -/
theorem partialDeriv_log_poissonDensity {θ : ℝ} (hθ : 0 < θ) {x : ℤ} (hx : x ∈ poissonSupport) :
    partialDeriv (0 : Fin 1)
      (fun ϑ : EuclideanSpace ℝ (Fin 1) ↦ Real.log (poissonDensity (ϑ 0) x))
      (EuclideanSpace.single (0 : Fin 1) θ) = (x : ℝ) / θ - 1 := by
  have hx0 : 0 ≤ x := hx
  set n := x.toNat
  have hnx : (n : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx0
  let c₀ : ℝ := Real.log (n.factorial : ℝ)
  let g : ℝ → ℝ := fun r ↦ (n : ℝ) * Real.log r - c₀ - r
  have hg' : HasDerivAt g ((n : ℝ) / θ - 1) θ :=
    ((((Real.hasDerivAt_log hθ.ne').const_mul (n : ℝ)).sub_const c₀).sub
      (hasDerivAt_id θ)).congr_deriv (by simp [div_eq_mul_inv])
  have hev : (fun ϑ : E1 ↦ Real.log (poissonDensity (ϑ 0) x)) =ᶠ[𝓝 (e0 θ)] fun ϑ ↦ g (ϑ 0) := by
    filter_upwards [(isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).mem_nhds
      (by simpa [e0, EuclideanSpace.single] using hθ)] with ϑ (hϑ : 0 < ϑ 0)
    have hpow : 0 < (ϑ 0) ^ n := pow_pos hϑ n
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    simp only [poissonDensity_apply, hx0, ↓reduceIte]
    rw [Real.log_mul (div_pos hpow hfac).ne' (Real.exp_pos _).ne',
      Real.log_div hpow.ne' hfac.ne', Real.log_pow, Real.log_exp]
    simp only [g, c₀]
    ring
  change partialDeriv (0 : Fin 1) (fun ϑ : E1 ↦ Real.log (poissonDensity (ϑ 0) x)) (e0 θ) = _
  rw [partialDeriv_def, hev.fderiv_eq, ← partialDeriv_def, partialDeriv_fin1_eq hg', hnx]

/-- Eigenfunction action `A_θ (∂_θ log p_θ)(x) = -θ ∂_θ log p_θ(x)` of the Poisson Stein operator
on the Fisher score for `x ∈ poissonSupport`. -/
theorem poisson_steinOp_fisherScore_eq {θ : ℝ} (hθ : 0 < θ) {x : ℤ} (hx : x ∈ poissonSupport) :
    let θVec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) θ
    steinOp (shiftL poissonSupport) (shiftLStar poissonSupport) (shiftH poissonWeight)
      (fun ϑ z ↦ poissonDensity (ϑ 0) z) θVec
      (fun z ↦ partialDeriv 0 (fun ϑ ↦ Real.log (poissonDensity (ϑ 0) z)) θVec) x =
      -θ * partialDeriv 0 (fun ϑ ↦ Real.log (poissonDensity (ϑ 0) x)) θVec := by
  intro θVec
  have hx0 : 0 ≤ x := hx
  have hxp1 : x + 1 ∈ poissonSupport := by simp; omega
  rw [poisson_steinOp_eq hθ _ hx, partialDeriv_log_poissonDensity hθ hx,
    partialDeriv_log_poissonDensity hθ hxp1]
  push_cast
  by_cases hxm1 : 0 ≤ x - 1
  · rw [partialDeriv_log_poissonDensity hθ hxm1]
    push_cast
    field_simp [hθ.ne']
    ring
  · have hx_eq0 : x = 0 := by omega
    subst hx_eq0
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_add]
    field_simp [hθ.ne']
    ring

private lemma poisson_affine_mem_domSteinOp {θ : ℝ} (hθ : 0 < θ) (c₀ c₁ : ℝ)
    {φ : ℤ → ℝ} (hφ : Set.EqOn φ (fun z : ℤ ↦ c₀ + c₁ * (z : ℝ)) poissonSupport) :
    φ ∈ domSteinOp (Measure.count.restrict poissonSupport)
      (fun ϑ z ↦ poissonDensity (ϑ 0) z)
      Set.univ (shiftL poissonSupport) Set.univ (shiftLStar poissonSupport)
      (shiftH poissonWeight) (EuclideanSpace.single (0 : Fin 1) θ) := by
  let μ := Measure.count.restrict poissonSupport
  let p := fun (ϑ : E1) (z : ℤ) ↦ poissonDensity (ϑ 0) z
  let θVec : E1 := EuclideanSpace.single (0 : Fin 1) θ
  have hθ0 : θVec 0 = θ := by simp [θVec, EuclideanSpace.single]
  have hp_nn : 0 ≤ᵐ[μ] p θVec :=
    (ae_restrict_mem MeasurableSet.of_discrete).mono fun z hz ↦ by
      dsimp only [p]; rw [hθ0]; exact (poissonDensity_pos hθ hz).le
  have hp_int : ∫ z, p θVec z ∂μ = 1 := by
    simpa [p, hθ0] using poissonDensity_integral_eq_one θ
  have := isProbabilityMeasure_modelMeasure Measurable.of_discrete.aemeasurable hp_nn hp_int
  have hmemLp_aff : ∀ a₀ a₁ : ℝ, {g : ℤ → ℝ} →
      Set.EqOn g (fun z : ℤ ↦ a₀ + a₁ * (z : ℝ)) poissonSupport →
      MemLp g 2 (modelMeasure μ (p θVec)) := by
    intro a₀ a₁ g hg
    rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable,
      modelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
        Measurable.of_discrete.aemeasurable hp_nn, integrable_poissonSupport_iff]
    refine (summable_poisson_quad θ (a₀ ^ 2) (2 * a₀ * a₁) (a₁ ^ 2)).congr fun n ↦ ?_
    have hn : (n : ℤ) ∈ poissonSupport := by simp
    dsimp only [p, smul_eq_mul]
    rw [hθ0, hg hn]
    simp only [Int.cast_natCast]
    congr 1; ring
  let u := fun z ↦ (p θVec z)⁻¹ • shiftL poissonSupport (p θVec) z
  let df := steinDiff (shiftL poissonSupport) p θVec φ
  let V := fun z ↦ yHess (shiftH poissonWeight) z (u z) (df z)
  have hu_on : ∀ z ∈ poissonSupport, u z 0 = θ / ((z : ℝ) + 1) := fun z hz ↦ by
    have hz1 : z + 1 ∈ poissonSupport := by simp at hz ⊢; omega
    simp only [u, p, hθ0, PiLp.smul_apply, shiftL_apply, smul_eq_mul, hz1, Set.indicator_of_mem,
      ← div_eq_inv_mul, poissonDensity_succ_div hθ hz]
  have hdf_on : ∀ z ∈ poissonSupport, df z 0 = θ * c₁ / ((z : ℝ) + 1) := fun z hz ↦ by
    have hz1 : z + 1 ∈ poissonSupport := by simp at hz ⊢; omega
    simp only [df, steinDiff_def, p, hθ0, PiLp.smul_apply, PiLp.sub_apply, shiftL_apply,
      smul_eq_mul, hz1, Set.indicator_of_mem, hφ hz, hφ hz1]
    have hdiff : (c₀ + c₁ * ((z + 1 : ℤ) : ℝ)) * poissonDensity θ (z + 1) -
        (c₀ + c₁ * (z : ℝ)) * poissonDensity θ (z + 1) = c₁ * poissonDensity θ (z + 1) := by
      push_cast; ring
    rw [hdiff, show (poissonDensity θ z)⁻¹ * (c₁ * poissonDensity θ (z + 1)) =
      (poissonDensity θ (z + 1) / poissonDensity θ z) * c₁ by ring,
      poissonDensity_succ_div hθ hz]
    ring
  have hV_on : ∀ z ∈ poissonSupport, V z 0 = -θ * c₁ * ((z : ℝ) + 1) := fun z hz ↦ by
    simp only [V, yHess_shiftH_apply, poissonWeight_apply, PiLp.smul_apply,
      smul_eq_mul, hdf_on z hz]
    have hz1_ne : (z : ℝ) + 1 ≠ 0 := by
      have hx0 : 0 ≤ z := hz
      have : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hx0
      linarith
    field_simp [hz1_ne]
  refine ⟨hmemLp_aff c₀ c₁ hφ, trivial, trivial, ?_, ?_, ?_⟩
  · refine hmemLp_aff 0 (-θ * c₁) fun x hx ↦ ?_
    simp only [shiftLStar_apply, zero_add]
    by_cases hxm1 : 0 ≤ x - 1
    · have hmem : x - 1 ∈ poissonSupport := hxm1
      rw [Set.indicator_of_mem hmem, hV_on (x - 1) hmem]
      push_cast; ring
    · have hx_eq0 : x = 0 := by simp at hx; omega
      subst hx_eq0
      have hnot : (-1 : ℤ) ∉ poissonSupport := by simp
      simp [hnot]
  · refine hmemLp_aff (-θ ^ 2 * c₁) 0 fun z hz ↦ ?_
    rw [inner_fin1, hV_on z hz, hu_on z hz]
    have hz1_ne : (z : ℝ) + 1 ≠ 0 := by
      have hx0 : 0 ≤ z := hz
      have : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hx0
      linarith
    field_simp [hz1_ne]
    ring
  · change Integrable (fun z ↦ p θVec z * ⟪V z, df z⟫_ℝ) μ
    rw [integrable_poissonSupport_iff]
    refine (summable_poisson_quad θ (-θ ^ 2 * c₁ ^ 2) 0 0).congr fun n ↦ ?_
    have hn : (n : ℤ) ∈ poissonSupport := by simp
    have hn1_ne : ((n : ℤ) : ℝ) + 1 ≠ 0 := by rw [Int.cast_natCast]; positivity
    dsimp only [p]
    rw [hθ0, inner_fin1, hV_on (n : ℤ) hn, hdf_on (n : ℤ) hn]
    congr 2
    field_simp [hn1_ne]
    ring

/-- The rescaled Fisher score `ψ_θ(x) = θ⁻¹ ∂_θ log p_θ(x)` is a Stein score function
(`IsSteinScore`) for the Poisson distribution on `Measure.count.restrict poissonSupport`. -/
theorem poisson_isSteinScore {θ : ℝ} (hθ : 0 < θ) :
    let θVec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) θ
    IsSteinScore (Measure.count.restrict poissonSupport)
      (fun ϑ z ↦ poissonDensity (ϑ 0) z)
      Set.univ (shiftL poissonSupport) Set.univ (shiftLStar poissonSupport)
      (shiftH poissonWeight) θVec 0
      (fun z ↦ θ⁻¹ * partialDeriv 0 (fun ϑ ↦ Real.log (poissonDensity (ϑ 0) z)) θVec) := by
  intro θVec
  let μ := Measure.count.restrict poissonSupport
  let p := fun (ϑ : E1) (z : ℤ) ↦ poissonDensity (ϑ 0) z
  let ψ := fun z : ℤ ↦ θ⁻¹ * partialDeriv 0 (fun ϑ ↦ Real.log (p ϑ z)) θVec
  have hψ_on : Set.EqOn ψ (fun z : ℤ ↦ -θ⁻¹ + (1 / θ ^ 2) * (z : ℝ)) poissonSupport :=
    fun z hz ↦ by
      dsimp only [ψ, p, θVec]
      rw [partialDeriv_log_poissonDensity hθ hz]
      field_simp [hθ.ne']
      ring
  refine ⟨poisson_affine_mem_domSteinOp hθ (-θ⁻¹) (1 / θ ^ 2) hψ_on,
    ae_eq_count_restrict_iff.mpr fun x hx ↦ ?_, ?_⟩
  · dsimp only [ψ, p, θVec]
    rw [steinOp_smul (shift_isLinearOp poissonSupport) (shiftLStar_isLinearOp poissonSupport)
      θ⁻¹ trivial trivial x, poisson_steinOp_fisherScore_eq hθ hx]
    field_simp [hθ.ne']
  · have hcong : densityExpect μ (p θVec) ψ =
        densityExpect μ (poissonDensity θ)
          (fun z : ℤ ↦ (-θ⁻¹) + (1 / θ ^ 2) * (z : ℝ) + 0 * (z : ℝ) ^ 2) := by
      rw [densityExpect_def, densityExpect_def]
      refine integral_congr_ae (ae_eq_count_restrict_iff.mpr fun z hz ↦ ?_)
      dsimp only [p, θVec]
      simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, hψ_on hz]
      ring
    rw [hcong, poisson_quad_expect]
    field_simp [hθ.ne']
    ring

/-- Concrete Cramér–Rao asymptotic efficiency witness for the Poisson rate model:
`ψ_k = (θ*)⁻¹ ∂_θ log p_{θ*}` satisfies `IsSteinScore`, `AVar[θ̂] = AVar[θ̂_MLE] = [[θ*]]`, and the
nonsingular span matrix `Λ = [[θ*]]` satisfies `∂_θ log p_{θ*}(x) = ∑_k Λ_{0k} ψ_k(x)` a.e. on
`Measure.count.restrict poissonSupport`. -/
theorem poisson_asymptoticEfficiency {θStar : ℝ} (hθStar : 0 < θStar) :
    let μ := Measure.count.restrict poissonSupport
    let θStarVec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) θStar
    let p : EuclideanSpace ℝ (Fin 1) → ℤ → ℝ := fun ϑ x ↦ poissonDensity (ϑ 0) x
    let ψ : Fin 1 → ℤ → ℝ :=
      fun _ z ↦ θStar⁻¹ * partialDeriv 0 (fun ϑ ↦ Real.log (p ϑ z)) θStarVec
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ θStar
    (∀ k : Fin 1, IsSteinScore μ p Set.univ (shiftL poissonSupport) Set.univ
      (shiftLStar poissonSupport) (shiftH poissonWeight) θStarVec k (ψ k)) ∧
    estimatorAVar μ (shiftL poissonSupport) (shiftLStar poissonSupport) (shiftH poissonWeight)
      p θStarVec = mleAVar μ p θStarVec ∧
    estimatorAVar μ (shiftL poissonSupport) (shiftLStar poissonSupport) (shiftH poissonWeight)
      p θStarVec 0 0 = θStar ∧
    IsUnit Λ ∧
    ∀ j : Fin 1, (fun x ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θStarVec) =ᵐ[μ]
      fun x ↦ ∑ k : Fin 1, Λ j k * ψ k x := by
  intro μ θStarVec p ψ Λ
  have hθ0 : θStarVec 0 = θStar := by simp [θStarVec, EuclideanSpace.single]
  have hmat : ∀ A B : Matrix (Fin 1) (Fin 1) ℝ, A 0 0 = B 0 0 → A = B := fun A B h ↦ by
    ext j k; obtain rfl : j = 0 := Fin.eq_zero j; obtain rfl : k = 0 := Fin.eq_zero k; exact h
  have hI : fisherInfoMatrix μ p θStarVec = Matrix.of fun _ _ : Fin 1 ↦ 1 / θStar := by
    refine hmat _ _ ?_
    rw [fisherInfoMatrix_apply, Matrix.of_apply, densityExpect_def]
    have hcong : (fun x : ℤ ↦ p θStarVec x *
        (partialDeriv 0 (fun ϑ ↦ Real.log (p ϑ x)) θStarVec *
          partialDeriv 0 (fun ϑ ↦ Real.log (p ϑ x)) θStarVec)) =ᵐ[μ]
        fun x : ℤ ↦ poissonDensity θStar x *
          (1 + (-2 / θStar) * (x : ℝ) + (1 / θStar ^ 2) * (x : ℝ) ^ 2) :=
      ae_eq_count_restrict_iff.mpr fun x hx ↦ by
        dsimp only [p]; rw [hθ0, partialDeriv_log_poissonDensity hθStar hx]; ring
    rw [integral_congr_ae hcong, ← densityExpect_def, poisson_quad_expect]
    field_simp [hθStar.ne']
    ring
  have hSigma : scoreOpCovMatrix μ (shiftL poissonSupport) (shiftLStar poissonSupport)
      (shiftH poissonWeight) p θStarVec = Matrix.of fun _ _ : Fin 1 ↦ θStar := by
    refine hmat _ _ ?_
    rw [scoreOpCovMatrix_apply, Matrix.of_apply, densityExpect_def]
    have hcong : (fun x : ℤ ↦ p θStarVec x *
        (steinOp (shiftL poissonSupport) (shiftLStar poissonSupport) (shiftH poissonWeight)
          p θStarVec (fun z ↦ partialDeriv 0 (fun η ↦ Real.log (p η z)) θStarVec) x *
        steinOp (shiftL poissonSupport) (shiftLStar poissonSupport) (shiftH poissonWeight)
          p θStarVec (fun z ↦ partialDeriv 0 (fun η ↦ Real.log (p η z)) θStarVec) x)) =ᵐ[μ]
        fun x : ℤ ↦ poissonDensity θStar x *
          (θStar ^ 2 + (-2 * θStar) * (x : ℝ) + 1 * (x : ℝ) ^ 2) :=
      ae_eq_count_restrict_iff.mpr fun x hx ↦ by
        dsimp only [p]
        rw [hθ0, poisson_steinOp_fisherScore_eq hθStar hx,
          partialDeriv_log_poissonDensity hθStar hx]
        field_simp [hθStar.ne']
        ring
    rw [integral_congr_ae hcong, ← densityExpect_def, poisson_quad_expect]
    ring
  have hG : GMatrix μ (shiftL poissonSupport) (shiftLStar poissonSupport)
      (shiftH poissonWeight) p θStarVec = Matrix.of fun _ _ : Fin 1 ↦ 1 := by
    refine hmat _ _ ?_
    rw [GMatrix_apply, Matrix.of_apply, densityExpect_def]
    have hderiv : ∀ x ∈ poissonSupport, partialDeriv 0 (fun ϑ : E1 ↦
        steinOp (shiftL poissonSupport) (shiftLStar poissonSupport) (shiftH poissonWeight) p ϑ
          (fun z ↦ partialDeriv 0 (fun η ↦ Real.log (p η z)) ϑ) x) θStarVec = 1 := by
      intro x hx
      let g : ℝ → ℝ := fun r ↦ -(x : ℝ) + r
      have hg' : HasDerivAt g 1 θStar :=
        ((hasDerivAt_id θStar).const_add (-(x : ℝ))).congr_deriv (by ring)
      have hev : (fun ϑ : E1 ↦
          steinOp (shiftL poissonSupport) (shiftLStar poissonSupport) (shiftH poissonWeight) p ϑ
            (fun z ↦ partialDeriv 0 (fun η ↦ Real.log (p η z)) ϑ) x) =ᶠ[𝓝 (e0 θStar)]
          fun ϑ ↦ g (ϑ 0) := by
        filter_upwards [(isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).mem_nhds
          (by simpa [e0, EuclideanSpace.single] using hθStar)] with ϑ (hϑ : 0 < ϑ 0)
        have hϑ_eq : ϑ = EuclideanSpace.single (0 : Fin 1) (ϑ 0) :=
          fin1_ext (by simp [EuclideanSpace.single])
        nth_rw 1 [hϑ_eq]
        have hfn : (fun z ↦ partialDeriv 0 (fun η ↦ Real.log (p η z)) ϑ) =
            fun z ↦ partialDeriv 0 (fun η ↦ Real.log (poissonDensity (η 0) z))
              (EuclideanSpace.single (0 : Fin 1) (ϑ 0)) := by
          ext z; nth_rw 1 [hϑ_eq]
        rw [hfn, poisson_steinOp_fisherScore_eq hϑ hx, partialDeriv_log_poissonDensity hϑ hx]
        dsimp only [g]
        field_simp [hϑ.ne']
        ring
      change partialDeriv 0 _ (e0 θStar) = 1
      rw [partialDeriv_def, hev.fderiv_eq, ← partialDeriv_def, partialDeriv_fin1_eq hg']
    have hcong : (fun x : ℤ ↦ p θStarVec x * partialDeriv 0 (fun ϑ : E1 ↦
        steinOp (shiftL poissonSupport) (shiftLStar poissonSupport) (shiftH poissonWeight) p ϑ
          (fun z ↦ partialDeriv 0 (fun η ↦ Real.log (p η z)) ϑ) x) θStarVec) =ᵐ[μ]
        fun x : ℤ ↦ poissonDensity θStar x :=
      ae_eq_count_restrict_iff.mpr fun x hx ↦ by
        dsimp only [p]; rw [hθ0, hderiv x hx, mul_one]
    rw [integral_congr_ae hcong, poissonDensity_integral_eq_one]
  have hinv_fin1 : ∀ c : ℝ,
      (Matrix.of fun _ _ : Fin 1 ↦ c)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ c⁻¹ := fun c ↦
    hmat _ _ (by
      rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]; simp [smul_eq_mul])
  have hAVar : estimatorAVar μ (shiftL poissonSupport) (shiftLStar poissonSupport)
      (shiftH poissonWeight) p θStarVec = Matrix.of fun _ _ : Fin 1 ↦ θStar :=
    hmat _ _ (by
      rw [estimatorAVar_def, hG, hinv_fin1, hSigma]
      simp [Matrix.mul_apply, Finset.univ_unique])
  have hMLE : mleAVar μ p θStarVec = Matrix.of fun _ _ : Fin 1 ↦ θStar :=
    hmat _ _ (by rw [mleAVar_def, hI, hinv_fin1]; simp)
  have hUnit : Λ * (Matrix.of fun _ _ : Fin 1 ↦ θStar⁻¹) = 1 ∧
      (Matrix.of fun _ _ : Fin 1 ↦ θStar⁻¹) * Λ = 1 := by
    constructor <;>
    · refine hmat _ _ ?_
      simp [Matrix.mul_apply, Finset.univ_unique, Λ, hθStar.ne']
  refine ⟨fun k ↦ by obtain rfl : k = 0 := Fin.eq_zero k; exact poisson_isSteinScore hθStar,
    hAVar.trans hMLE.symm, by rw [hAVar]; simp,
    ⟨⟨Λ, Matrix.of fun _ _ : Fin 1 ↦ θStar⁻¹, hUnit.1, hUnit.2⟩, rfl⟩, fun j ↦ ?_⟩
  obtain rfl : j = 0 := Fin.eq_zero j
  refine ae_eq_count_restrict_iff.mpr fun x _ ↦ ?_
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Λ, ψ, Matrix.of_apply]
  field_simp [hθStar.ne']

end PoissonExample

end Papers.arxiv_2610_29510

end
