module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Cai, César Herrera, "Efficient
   Shallow Ritz Method: 1D Semi-Linear Diffusion-Reaction and Allen-Cahn Equations",
   arXiv:2610.17553, https://arxiv.org/abs/2610.17553. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.FreeKnotSpline
public import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
public import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Shallow Ritz Method for 1D Semi-Linear Diffusion-Reaction Problems (Section 1)

Variational Ritz formulation, shallow ReLU neural network spaces, weighted `H¹`/quartic norms,
Céa-type error functional, and basic quasi-optimality error estimate on `I = (0, 1)`.

## Main declarations (`namespace Papers.arxiv_2610_17553`)

* `H1Unit`, `h1Rep`, `h1Left`, `h1Right`, `memLp_value_four`: `H¹(0, 1)` space and traces.
* `ritzLinearForm`, `ritzFunctional`, `isRitzMinimizer`: Ritz functional and minimizer.
* `mkKnotVec`, `mkCoeffVec`, `shallowReLUH1`, `shallowReLUSet`, `shallowReLUDirichletSet`,
  `isShallowRitzMinimizer`: shallow ReLU spaces and discrete Ritz minimization.
* `weightedH1NormSq`, `weightedH1Norm`, `quarticWeightedNorm`, `ceaErrorSq`, `ceaError`:
  weighted energy norms and Céa error functional `E`.
* `weakEulerLagrange_of_isRitzMinimizer`, `quartic_convex_identity`, `ritzFunctional_sub_eq`,
  `weightedH1NormSq_le_two_sub`, `shallowRitz_error_estimate_le`, `shallowRitz_error_estimate`:
  first-order optimality and basic error bound.
* `quadraticRitzWitness_exists`, `linearShallowRitzWitness_exists`: non-vacuity witnesses.

## Source correspondence

`main.tex` (Section 1, lines 211–340): `\label{energy_functional}`, `\label{iden}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2610_17553

local instance : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by simp)
local instance : IsFiniteMeasure
    (volume.restrict ((⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) :=
  isFiniteMeasure_restrict.2 (by simp)
private abbrev μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

/-! ### 1. Sobolev Space `H¹(0, 1)`, Representatives, and Boundary Evaluation -/

/-- The Sobolev space `H¹(0, 1) = W^{1,2}((0, 1))` with restricted Lebesgue measure. -/
abbrev H1Unit : Type := TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2
/-- Definitional unfolding of `H1Unit`. -/
theorem H1Unit_def : H1Unit = TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by rfl

/-- Unique continuous representative of `v : H1Unit` on `[0, 1]`. -/
def h1Rep (v : H1Unit) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one v
/-- Definitional unfolding of `h1Rep`. -/
theorem h1Rep_def (v : H1Unit) :
    h1Rep v = TauCeti.W1p.intervalRepresentativeL zero_lt_one v := by rfl
@[simp, grind =] theorem h1Rep_zero : h1Rep 0 = 0 := by rw [h1Rep_def, map_zero]
@[simp, grind =] theorem h1Rep_add (u v : H1Unit) : h1Rep (u + v) = h1Rep u + h1Rep v := by
  rw [h1Rep_def, h1Rep_def, h1Rep_def, map_add]
@[simp, grind =] theorem h1Rep_sub (u v : H1Unit) : h1Rep (u - v) = h1Rep u - h1Rep v := by
  rw [h1Rep_def, h1Rep_def, h1Rep_def, map_sub]
@[simp, grind =] theorem h1Rep_neg (v : H1Unit) : h1Rep (-v) = -h1Rep v := by
  rw [h1Rep_def, h1Rep_def, map_neg]
@[simp, grind =] theorem h1Rep_smul (t : ℝ) (v : H1Unit) : h1Rep (t • v) = t • h1Rep v := by
  rw [h1Rep_def, h1Rep_def, map_smul]

/-- Left endpoint trace `v(0)` of `v : H1Unit`. -/
def h1Left (v : H1Unit) : ℝ := h1Rep v ⟨0, left_mem_Icc.mpr zero_le_one⟩
/-- Definitional unfolding of `h1Left`. -/
theorem h1Left_def (v : H1Unit) :
    h1Left v = h1Rep v ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by rfl
@[simp, grind =] theorem h1Left_zero : h1Left 0 = 0 := by simp [h1Left_def]
@[simp, grind =] theorem h1Left_add (u v : H1Unit) :
    h1Left (u + v) = h1Left u + h1Left v := by simp [h1Left_def]
@[simp, grind =] theorem h1Left_sub (u v : H1Unit) :
    h1Left (u - v) = h1Left u - h1Left v := by simp [h1Left_def]
@[simp, grind =] theorem h1Left_neg (v : H1Unit) : h1Left (-v) = -h1Left v := by simp [h1Left_def]
@[simp, grind =] theorem h1Left_smul (t : ℝ) (v : H1Unit) :
    h1Left (t • v) = t * h1Left v := by simp [h1Left_def, smul_eq_mul]

/-- Right endpoint trace `v(1)` of `v : H1Unit`. -/
def h1Right (v : H1Unit) : ℝ := h1Rep v ⟨1, right_mem_Icc.mpr zero_le_one⟩
/-- Definitional unfolding of `h1Right`. -/
theorem h1Right_def (v : H1Unit) :
    h1Right v = h1Rep v ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by rfl
@[simp, grind =] theorem h1Right_zero : h1Right 0 = 0 := by simp [h1Right_def]
@[simp, grind =] theorem h1Right_add (u v : H1Unit) :
    h1Right (u + v) = h1Right u + h1Right v := by simp [h1Right_def]
@[simp, grind =] theorem h1Right_sub (u v : H1Unit) :
    h1Right (u - v) = h1Right u - h1Right v := by simp [h1Right_def]
@[simp, grind =] theorem h1Right_neg (v : H1Unit) :
    h1Right (-v) = -h1Right v := by simp [h1Right_def]
@[simp, grind =] theorem h1Right_smul (t : ℝ) (v : H1Unit) :
    h1Right (t • v) = t * h1Right v := by simp [h1Right_def, smul_eq_mul]

private lemma ae_abs_value_le (v : H1Unit) : ∀ᵐ x ∂μ₀, |TauCeti.W1p.value v x| ≤ ‖h1Rep v‖ := by
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v] with x hx
  rw [hx, ← h1Rep_def]; exact (h1Rep v).norm_coe_le_norm _
/-- Every `v ∈ H¹(0, 1)` belongs to `L^∞(0, 1)` via its bounded continuous representative. -/
theorem memLp_value_top (v : H1Unit) :
    MemLp (TauCeti.W1p.value v) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  MemLp.of_bound (Lp.memLp (TauCeti.W1p.value v)).aestronglyMeasurable ‖h1Rep v‖ (ae_abs_value_le v)
/-- Every `v ∈ H¹(0, 1)` belongs to `L⁴(0, 1)` via its bounded continuous representative. -/
theorem memLp_value_four (v : H1Unit) :
    MemLp (TauCeti.W1p.value v) 4 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (memLp_value_top v).mono_exponent le_top

/-! ### 2. Ritz Energy Functional and Variational Minimization -/

/-- Linear boundary-and-source functional `v ↦ ∫₀¹ f(x) v(x) dx + β v(1)`. -/
def ritzLinearForm (f : ℝ → ℝ) (β : ℝ) (v : H1Unit) : ℝ :=
  (∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.value v x) + β * h1Right v
/-- Definitional unfolding of `ritzLinearForm`. -/
theorem ritzLinearForm_def (f : ℝ → ℝ) (β : ℝ) (v : H1Unit) : ritzLinearForm f β v =
    (∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.value v x) + β * h1Right v := by rfl

/-- Ritz energy functional for the 1D semi-linear diffusion-reaction equation. -/
def ritzFunctional (a r₁ r₂ f : ℝ → ℝ) (β : ℝ) (v : H1Unit) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (a x * (TauCeti.W1p.gradient v x) ^ 2 +
    (1 / 2 : ℝ) * r₁ x * (TauCeti.W1p.value v x) ^ 4 +
    r₂ x * (TauCeti.W1p.value v x) ^ 2)) - ritzLinearForm f β v
/-- Definitional unfolding of `ritzFunctional`. -/
theorem ritzFunctional_def (a r₁ r₂ f : ℝ → ℝ) (β : ℝ) (v : H1Unit) :
    ritzFunctional a r₁ r₂ f β v = (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1,
      (a x * (TauCeti.W1p.gradient v x) ^ 2 + (1 / 2 : ℝ) * r₁ x * (TauCeti.W1p.value v x) ^ 4 +
        r₂ x * (TauCeti.W1p.value v x) ^ 2)) - ritzLinearForm f β v := by rfl

/-- Predicate asserting that `u : H1Unit` minimizes `ritzFunctional a r₁ r₂ f β` among all
`v ∈ H¹(0, 1)` with `v(0) = α`. -/
def isRitzMinimizer (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (u : H1Unit) : Prop :=
  h1Left u = α ∧ ∀ v : H1Unit, h1Left v = α →
    ritzFunctional a r₁ r₂ f β u ≤ ritzFunctional a r₁ r₂ f β v
/-- Definitional unfolding of `isRitzMinimizer`. -/
theorem isRitzMinimizer_def (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (u : H1Unit) :
    isRitzMinimizer a r₁ r₂ f α β u = (h1Left u = α ∧ ∀ v : H1Unit, h1Left v = α →
      ritzFunctional a r₁ r₂ f β u ≤ ritzFunctional a r₁ r₂ f β v) := by rfl
/-- Characterization of `isRitzMinimizer`. -/
theorem isRitzMinimizer_iff (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (u : H1Unit) :
    isRitzMinimizer a r₁ r₂ f α β u ↔ h1Left u = α ∧ ∀ v : H1Unit, h1Left v = α →
      ritzFunctional a r₁ r₂ f β u ≤ ritzFunctional a r₁ r₂ f β v := by rfl

/-! ### 3. Shallow ReLU Neural Network Spaces in `H¹(0, 1)` -/

/-- Append boundary knots `0` and `1` to an `n`-vector of interior knots `b : Fin n → ℝ`. -/
def mkKnotVec {n : ℕ} (b : Fin n → ℝ) : Fin (n + 2) → ℝ := Fin.cons 0 (Fin.snoc b 1)
/-- Definitional unfolding of `mkKnotVec`. -/
theorem mkKnotVec_def {n : ℕ} (b : Fin n → ℝ) : mkKnotVec b = Fin.cons 0 (Fin.snoc b 1) := by rfl
@[simp, grind =] theorem mkKnotVec_zero {n : ℕ} (b : Fin n → ℝ) : mkKnotVec b 0 = 0 := by rfl
@[simp, grind =] theorem mkKnotVec_last {n : ℕ} (b : Fin n → ℝ) :
    mkKnotVec b (Fin.last (n + 1)) = 1 := by
  rw [mkKnotVec_def, ← Fin.succ_last n, Fin.cons_succ, Fin.snoc_last]
@[simp, grind =] theorem mkKnotVec_interior {n : ℕ} (b : Fin n → ℝ) (i : Fin n) :
    mkKnotVec b i.castSucc.succ = b i := by rw [mkKnotVec_def, Fin.cons_succ, Fin.snoc_castSucc]

/-- Prepend bias `c₀` to `n + 1` ReLU slope weights `c : Fin (n + 1) → ℝ`. -/
def mkCoeffVec {n : ℕ} (c₀ : ℝ) (c : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ := Fin.cons c₀ c
/-- Definitional unfolding of `mkCoeffVec`. -/
theorem mkCoeffVec_def {n : ℕ} (c₀ : ℝ) (c : Fin (n + 1) → ℝ) :
    mkCoeffVec c₀ c = Fin.cons c₀ c := by rfl
@[simp, grind =] theorem mkCoeffVec_zero {n : ℕ} (c₀ : ℝ) (c : Fin (n + 1) → ℝ) :
    mkCoeffVec c₀ c 0 = c₀ := by rfl
@[simp, grind =] theorem mkCoeffVec_succ {n : ℕ} (c₀ : ℝ) (c : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : mkCoeffVec c₀ c j.succ = c j := by rfl

private lemma lipschitzWith_relu : LipschitzWith 1 FreeKnotSpline.relu := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, FreeKnotSpline.relu_def]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
    exact le_trans (by linarith) (le_abs_self (x - y))
  · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
    exact le_trans (by linarith) (neg_le_abs (x - y))
  · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _

/-- Global Lipschitz bound for `FreeKnotSpline.reluExpansion b c`. -/
theorem lipschitzWith_reluExpansion {n : ℕ} (b c : Fin (n + 2) → ℝ) :
    LipschitzWith (∑ j : Fin (n + 1), ‖c j.succ‖₊) (FreeKnotSpline.reluExpansion b c) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Real.dist_eq, FreeKnotSpline.reluExpansion_eq_add_sum, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [← mul_sub, abs_mul]
  have hlip := lipschitzWith_relu.dist_le_mul (x - b j.castSucc) (y - b j.castSucc)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_right] at hlip
  exact mul_le_mul_of_nonneg_left hlip (abs_nonneg _)

/-- Every global ReLU spline expansion is absolutely continuous on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_reluExpansion {n : ℕ} (b c : Fin (n + 2) → ℝ) :
    AbsolutelyContinuousOnInterval (FreeKnotSpline.reluExpansion b c) 0 1 :=
  (lipschitzWith_reluExpansion b c).lipschitzOnWith.absolutelyContinuousOnInterval

/-- The classical derivative of `FreeKnotSpline.reluExpansion b c` belongs to `L²(0, 1)`. -/
theorem memLp_deriv_reluExpansion {n : ℕ} (b c : Fin (n + 2) → ℝ) :
    MemLp (deriv (FreeKnotSpline.reluExpansion b c)) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hmeas : AEStronglyMeasurable (deriv (FreeKnotSpline.reluExpansion b c)) μ₀ := by
    rw [μ₀, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (absolutelyContinuousOnInterval_reluExpansion b
      c).intervalIntegrable_deriv_of_finiteDimensional.1.aestronglyMeasurable
  refine MemLp.of_bound hmeas (↑(∑ j : Fin (n + 1), ‖c j.succ‖₊) : ℝ)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : DifferentiableAt ℝ (FreeKnotSpline.reluExpansion b c) x
  · refine le_of_tendsto hx.hasDerivAt.tendsto_slope.abs
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_)
    rw [slope_def_field, abs_div, ← Real.dist_eq, ← Real.dist_eq]
    exact (div_le_iff₀ (dist_pos.mpr hy)).mpr ((lipschitzWith_reluExpansion b c).dist_le_mul y x)
  · rw [deriv_zero_of_not_differentiableAt hx, abs_zero]; positivity

/-- Canonical embedding of `FreeKnotSpline.reluExpansion b c` into `H1Unit`. -/
def shallowReLUH1 {n : ℕ} (b c : Fin (n + 2) → ℝ) : H1Unit :=
  Classical.choose (TauCeti.W1p.existsUnique_intervalRepresentativeL_eq (p := (2 : ENNReal))
    zero_lt_one (absolutelyContinuousOnInterval_reluExpansion b c)
    (memLp_deriv_reluExpansion b c)).exists
/-- Definitional unfolding of `shallowReLUH1`. -/
theorem shallowReLUH1_def {n : ℕ} (b c : Fin (n + 2) → ℝ) :
    shallowReLUH1 b c = Classical.choose (TauCeti.W1p.existsUnique_intervalRepresentativeL_eq
      (p := (2 : ENNReal)) zero_lt_one (absolutelyContinuousOnInterval_reluExpansion b c)
      (memLp_deriv_reluExpansion b c)).exists := by rfl

/-- Evaluation of `h1Rep (shallowReLUH1 b c)` everywhere on `[0, 1]`. -/
@[simp, grind =] theorem h1Rep_shallowReLUH1 {n : ℕ} (b c : Fin (n + 2) → ℝ)
    (x : Set.Icc (0 : ℝ) 1) :
    h1Rep (shallowReLUH1 b c) x = FreeKnotSpline.reluExpansion b c x.1 :=
  Classical.choose_spec (TauCeti.W1p.existsUnique_intervalRepresentativeL_eq (p := (2 : ENNReal))
    zero_lt_one (absolutelyContinuousOnInterval_reluExpansion b c)
    (memLp_deriv_reluExpansion b c)).exists x

/-- Left endpoint value of `shallowReLUH1 b c` when `b` is monotone with `b 0 = 0`. -/
theorem h1Left_shallowReLUH1 {n : ℕ} {b : Fin (n + 2) → ℝ} (hb : Monotone b) (hb0 : b 0 = 0)
    (c : Fin (n + 2) → ℝ) : h1Left (shallowReLUH1 b c) = c 0 := by
  rw [h1Left_def, h1Rep_shallowReLUH1]; change FreeKnotSpline.reluExpansion b c 0 = c 0
  rw [← hb0, FreeKnotSpline.reluExpansion_apply_zero hb c]

/-- Almost-everywhere equality of `TauCeti.W1p.value (shallowReLUH1 b c)` on `(0, 1)`. -/
theorem value_ae_eq_shallowReLUH1 {n : ℕ} (b c : Fin (n + 2) → ℝ) :
    TauCeti.W1p.value (shallowReLUH1 b c) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      FreeKnotSpline.reluExpansion b c := by
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (shallowReLUH1 b c),
    ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  rw [hx, Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hxIoo), ← h1Rep_def,
    h1Rep_shallowReLUH1]

/-- Almost-everywhere equality of `TauCeti.W1p.gradient (shallowReLUH1 b c)` on `(0, 1)`. -/
theorem gradient_ae_eq_deriv_shallowReLUH1 {n : ℕ} (b c : Fin (n + 2) → ℝ) :
    TauCeti.W1p.gradient (shallowReLUH1 b c) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      deriv (FreeKnotSpline.reluExpansion b c) := by
  have hae := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one (shallowReLUH1 b c)
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  have hxIoc : x ∈ Set.uIoc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioo_subset_Ioc_self hxIoo
  have hev : (fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one (shallowReLUH1 b c)
      (Set.projIcc 0 1 zero_le_one t)) =ᶠ[nhds x] FreeKnotSpline.reluExpansion b c :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxIoo) fun t ht ↦ by
      rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self ht), ← h1Rep_def,
        h1Rep_shallowReLUH1]
  exact ((hx hxIoc).congr_of_eventuallyEq hev.symm).deriv.symm

/-- Shallow ReLU neural network subset `M_n(I) ⊆ H¹(0, 1)` with `n` interior breakpoints. -/
def shallowReLUSet (n : ℕ) : Set H1Unit := {u | ∃ (b c : Fin (n + 2) → ℝ),
  Order.IsStrictIntervalSubdivision b 0 1 ∧ u = shallowReLUH1 b c}
/-- Definitional unfolding of `shallowReLUSet`. -/
theorem shallowReLUSet_def (n : ℕ) : shallowReLUSet n = {u | ∃ (b c : Fin (n + 2) → ℝ),
    Order.IsStrictIntervalSubdivision b 0 1 ∧ u = shallowReLUH1 b c} := by rfl
@[simp, grind =] theorem mem_shallowReLUSet_iff {n : ℕ} {u : H1Unit} :
    u ∈ shallowReLUSet n ↔ ∃ (b c : Fin (n + 2) → ℝ),
      Order.IsStrictIntervalSubdivision b 0 1 ∧ u = shallowReLUH1 b c := by rfl

/-- Shallow ReLU neural network subset `M_n^α(I) = M_n(I) ∩ {u(0) = α}`. -/
def shallowReLUDirichletSet (n : ℕ) (α : ℝ) : Set H1Unit :=
  {u | ∃ (b : Fin n → ℝ) (c : Fin (n + 1) → ℝ), Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1
    ∧ u = shallowReLUH1 (mkKnotVec b) (mkCoeffVec α c)}
/-- Definitional unfolding of `shallowReLUDirichletSet`. -/
theorem shallowReLUDirichletSet_def (n : ℕ) (α : ℝ) :
    shallowReLUDirichletSet n α = {u | ∃ (b : Fin n → ℝ) (c : Fin (n + 1) → ℝ),
      Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1 ∧
        u = shallowReLUH1 (mkKnotVec b) (mkCoeffVec α c)} := by rfl
@[simp, grind =] theorem mem_shallowReLUDirichletSet_iff {n : ℕ} {α : ℝ} {u : H1Unit} :
    u ∈ shallowReLUDirichletSet n α ↔ ∃ (b : Fin n → ℝ) (c : Fin (n + 1) → ℝ),
      Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1 ∧
        u = shallowReLUH1 (mkKnotVec b) (mkCoeffVec α c) := by rfl

private lemma mkKnotVec_eq_of_endpoints {n : ℕ} {b' : Fin (n + 2) → ℝ} (h0 : b' 0 = 0)
    (h1 : b' (Fin.last (n + 1)) = 1) :
    mkKnotVec (fun i : Fin n ↦ b' i.castSucc.succ) = b' := by
  ext k; refine Fin.cases ((mkKnotVec_zero _).trans h0.symm) (fun j ↦ ?_) k
  exact Fin.lastCases (by rw [Fin.succ_last]; exact (mkKnotVec_last _).trans h1.symm)
    (fun i ↦ mkKnotVec_interior _ i) j

/-- Exact identification `M_n^α(I) = M_n(I) ∩ {u ∈ H¹(0, 1) | u(0) = α}`. -/
theorem shallowReLUDirichletSet_eq_inter (n : ℕ) (α : ℝ) :
    shallowReLUDirichletSet n α = {u ∈ shallowReLUSet n | h1Left u = α} := by
  ext u; constructor
  · rintro ⟨b, c, hsub, rfl⟩
    refine ⟨⟨mkKnotVec b, mkCoeffVec α c, hsub, rfl⟩, ?_⟩
    rw [h1Left_shallowReLUH1 hsub.isIntervalSubdivision.monotone (mkKnotVec_zero b),
      mkCoeffVec_zero]
  · rintro ⟨⟨b', c', hsub, rfl⟩, hu⟩
    have hb_eq := mkKnotVec_eq_of_endpoints hsub.isIntervalSubdivision.apply_zero
      hsub.isIntervalSubdivision.apply_last
    have hc0 : c' 0 = α := by
      rw [← h1Left_shallowReLUH1 hsub.isIntervalSubdivision.monotone
        hsub.isIntervalSubdivision.apply_zero c', hu]
    have hc_eq : mkCoeffVec α (fun j ↦ c' j.succ) = c' := by
      ext k; exact Fin.cases ((mkCoeffVec_zero α _).trans hc0.symm) (mkCoeffVec_succ α _) k
    exact ⟨_, _, hb_eq ▸ hsub, by rw [hb_eq, hc_eq]⟩

/-- Every element of `shallowReLUDirichletSet n α` satisfies `u(0) = α`. -/
theorem shallowReLUDirichletSet_subset_dirichlet (n : ℕ) (α : ℝ) :
    shallowReLUDirichletSet n α ⊆ {u : H1Unit | h1Left u = α} := fun _ hu ↦ by
  rw [shallowReLUDirichletSet_eq_inter] at hu; exact hu.2

/-- For every width `n` and Dirichlet value `α`, `shallowReLUDirichletSet n α` is nonempty. -/
theorem shallowReLUDirichletSet_nonempty (n : ℕ) (α : ℝ) :
    (shallowReLUDirichletSet n α).Nonempty := by
  let b : Fin n → ℝ := fun i ↦ FreeKnotSpline.uniformKnots 0 1 n i.castSucc.succ
  have hb_eq := mkKnotVec_eq_of_endpoints (FreeKnotSpline.uniformKnots_zero 0 1 n)
    (FreeKnotSpline.uniformKnots_last 0 1 n)
  exact ⟨shallowReLUH1 (mkKnotVec b) (mkCoeffVec α 0), b, 0,
    hb_eq ▸ FreeKnotSpline.isStrictIntervalSubdivision_uniformKnots zero_lt_one n, rfl⟩

/-- Predicate asserting that `u_n` is a shallow Ritz minimizer in `M_n^α(I)`. -/
def isShallowRitzMinimizer (n : ℕ) (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (u_n : H1Unit) : Prop :=
  u_n ∈ shallowReLUDirichletSet n α ∧ ∀ v ∈ shallowReLUDirichletSet n α,
    ritzFunctional a r₁ r₂ f β u_n ≤ ritzFunctional a r₁ r₂ f β v
/-- Definitional unfolding of `isShallowRitzMinimizer`. -/
theorem isShallowRitzMinimizer_def (n : ℕ) (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (u_n : H1Unit) :
    isShallowRitzMinimizer n a r₁ r₂ f α β u_n = (u_n ∈ shallowReLUDirichletSet n α ∧
      ∀ v ∈ shallowReLUDirichletSet n α,
        ritzFunctional a r₁ r₂ f β u_n ≤ ritzFunctional a r₁ r₂ f β v) := by rfl
/-- Characterization of `isShallowRitzMinimizer`. -/
theorem isShallowRitzMinimizer_iff (n : ℕ) (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (u_n : H1Unit) :
    isShallowRitzMinimizer n a r₁ r₂ f α β u_n ↔ u_n ∈ shallowReLUDirichletSet n α ∧
      ∀ v ∈ shallowReLUDirichletSet n α,
        ritzFunctional a r₁ r₂ f β u_n ≤ ritzFunctional a r₁ r₂ f β v := by rfl

/-! ### 4. Weighted Energy Norms, Céa-Type Error Functional, and Basic Error Estimate -/

private lemma iInt_eq (g : ℝ → ℝ) : ∫ x in (0 : ℝ)..1, g x = ∫ x, g x ∂μ₀ := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
private lemma iInt_congr_ae {g h : ℝ → ℝ} (hgh : g =ᵐ[μ₀] h) :
    ∫ x in (0 : ℝ)..1, g x = ∫ x in (0 : ℝ)..1, h x := by
  rw [iInt_eq, iInt_eq]; exact integral_congr_ae hgh
private lemma iInt_nonneg {g : ℝ → ℝ} (hg : ∀ᵐ x ∂μ₀, 0 ≤ g x) :
    0 ≤ ∫ x in (0 : ℝ)..1, g x := by rw [iInt_eq]; exact integral_nonneg_of_ae hg
private lemma ii_Ioo {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume) :
    IntervalIntegrable g volume 0 1 := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hg
private lemma iInt_mono_ae {g h : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hh : IntervalIntegrable h volume 0 1) (hgh : ∀ᵐ x ∂μ₀, g x ≤ h x) :
    ∫ x in (0 : ℝ)..1, g x ≤ ∫ x in (0 : ℝ)..1, h x := by
  rw [iInt_eq, iInt_eq]; refine integral_mono_ae ?_ ?_ hgh <;>
    · rw [Integrable, μ₀, Measure.restrict_congr_set Ioo_ae_eq_Ioc]; first | exact hg.1 | exact hh.1

/-- Squared weighted `H¹(0, 1)` energy norm `∫₀¹ (a(x) v'(x)² + r₂(x) v(x)²) dx`. -/
def weightedH1NormSq (a r₂ : ℝ → ℝ) (v : H1Unit) : ℝ :=
  ∫ x in (0 : ℝ)..1, (a x * (TauCeti.W1p.gradient v x) ^ 2 + r₂ x * (TauCeti.W1p.value v x) ^ 2)
/-- Definitional unfolding of `weightedH1NormSq`. -/
theorem weightedH1NormSq_def (a r₂ : ℝ → ℝ) (v : H1Unit) : weightedH1NormSq a r₂ v =
    ∫ x in (0 : ℝ)..1, (a x * (TauCeti.W1p.gradient v x) ^ 2 +
      r₂ x * (TauCeti.W1p.value v x) ^ 2) := by rfl
/-- Nonnegativity of `weightedH1NormSq` when `a, r₂ ≥ 0` almost everywhere on `(0, 1)`. -/
theorem weightedH1NormSq_nonneg {a r₂ : ℝ → ℝ}
    (ha_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ a x)
    (hr₂_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ r₂ x) (v : H1Unit) :
    0 ≤ weightedH1NormSq a r₂ v := iInt_nonneg <| ha_nn.mp <| hr₂_nn.mono fun _ hr₂ ha ↦
  add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hr₂ (sq_nonneg _))

/-- Weighted `H¹(0, 1)` energy norm `√(weightedH1NormSq a r₂ v)`. -/
def weightedH1Norm (a r₂ : ℝ → ℝ) (v : H1Unit) : ℝ := Real.sqrt (weightedH1NormSq a r₂ v)
/-- Definitional unfolding of `weightedH1Norm`. -/
theorem weightedH1Norm_def (a r₂ : ℝ → ℝ) (v : H1Unit) :
    weightedH1Norm a r₂ v = Real.sqrt (weightedH1NormSq a r₂ v) := by rfl
/-- Nonnegativity of `weightedH1Norm`. -/
theorem weightedH1Norm_nonneg (a r₂ : ℝ → ℝ) (v : H1Unit) : 0 ≤ weightedH1Norm a r₂ v :=
  Real.sqrt_nonneg _

/-- Quartic weighted `L⁴(0, 1)` norm `(∫₀¹ r₁(x) v(x)⁴ dx)^{1/4}`. -/
def quarticWeightedNorm (r₁ : ℝ → ℝ) (v : H1Unit) : ℝ :=
  (∫ x in (0 : ℝ)..1, r₁ x * (TauCeti.W1p.value v x) ^ 4) ^ ((1 : ℝ) / 4)
/-- Definitional unfolding of `quarticWeightedNorm`. -/
theorem quarticWeightedNorm_def (r₁ : ℝ → ℝ) (v : H1Unit) : quarticWeightedNorm r₁ v =
    (∫ x in (0 : ℝ)..1, r₁ x * (TauCeti.W1p.value v x) ^ 4) ^ ((1 : ℝ) / 4) := by rfl

/-- Squared Céa-type error functional `E²(w; a, r₁, r₂)` centered at `u`. -/
def ceaErrorSq (a r₁ r₂ : ℝ → ℝ) (u w : H1Unit) : ℝ :=
  weightedH1NormSq a r₂ w + (quarticWeightedNorm r₁ w) ^ 4 +
    5 * (quarticWeightedNorm r₁ u) ^ 2 * (quarticWeightedNorm r₁ w) ^ 2
/-- Definitional unfolding of `ceaErrorSq`. -/
theorem ceaErrorSq_def (a r₁ r₂ : ℝ → ℝ) (u w : H1Unit) : ceaErrorSq a r₁ r₂ u w =
    weightedH1NormSq a r₂ w + (quarticWeightedNorm r₁ w) ^ 4 +
      5 * (quarticWeightedNorm r₁ u) ^ 2 * (quarticWeightedNorm r₁ w) ^ 2 := by rfl
/-- Nonnegativity of `ceaErrorSq` when `a, r₁, r₂ ≥ 0` almost everywhere on `(0, 1)`. -/
theorem ceaErrorSq_nonneg {a r₁ r₂ : ℝ → ℝ}
    (ha_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ a x)
    (hr₁_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ r₁ x)
    (hr₂_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ r₂ x) (u w : H1Unit) :
    0 ≤ ceaErrorSq a r₁ r₂ u w := by
  have hw4 := iInt_nonneg (hr₁_nn.mono fun x hx ↦ mul_nonneg hx (by positivity :
    0 ≤ (TauCeti.W1p.value w x) ^ 4))
  rw [ceaErrorSq_def]; exact add_nonneg (add_nonneg (weightedH1NormSq_nonneg ha_nn hr₂_nn w)
    (pow_nonneg (Real.rpow_nonneg hw4 _) 4)) (by positivity)

/-- Céa-type error functional `E(w; a, r₁, r₂) = √(ceaErrorSq a r₁ r₂ u w)`. -/
def ceaError (a r₁ r₂ : ℝ → ℝ) (u w : H1Unit) : ℝ := Real.sqrt (ceaErrorSq a r₁ r₂ u w)
/-- Definitional unfolding of `ceaError`. -/
theorem ceaError_def (a r₁ r₂ : ℝ → ℝ) (u w : H1Unit) :
    ceaError a r₁ r₂ u w = Real.sqrt (ceaErrorSq a r₁ r₂ u w) := by rfl
/-- Nonnegativity of `ceaError`. -/
theorem ceaError_nonneg (a r₁ r₂ : ℝ → ℝ) (u w : H1Unit) : 0 ≤ ceaError a r₁ r₂ u w :=
  Real.sqrt_nonneg _

private lemma memLp_top_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hh : MemLp h ⊤ μ₀) :
    MemLp (fun x ↦ g x * h x) ⊤ μ₀ := by
  refine MemLp.of_bound (hg.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (‖hg.toLp g‖ * ‖hh.toLp h‖) ?_
  filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp, Lp.ae_norm_le_norm_top (hg.toLp g),
    Lp.ae_norm_le_norm_top (hh.toLp h)] with x hgx hhx hg_le hh_le
  rw [hgx, Real.norm_eq_abs] at hg_le; rw [hhx, Real.norm_eq_abs] at hh_le
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hg_le hh_le (abs_nonneg _) (norm_nonneg _)

private lemma memLp_top_pow {g : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) :
    ∀ k : ℕ, MemLp (fun x ↦ g x ^ k) ⊤ μ₀
  | 0 => by simpa only [pow_zero] using memLp_const (1 : ℝ)
  | k + 1 => by simpa only [pow_succ'] using memLp_top_mul hg (memLp_top_pow hg k)

private lemma ii_top_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀)
    (hh : IntegrableOn h (Set.Ioo (0 : ℝ) 1) volume) :
    IntervalIntegrable (fun x ↦ g x * h x) volume 0 1 := by
  refine ii_Ioo (hh.bdd_mul hg.aestronglyMeasurable (c := ‖hg.toLp g‖) ?_)
  filter_upwards [hg.coeFn_toLp, Lp.ae_norm_le_norm_top (hg.toLp g)] with x hgx hle
  rwa [← hgx]

private lemma ii_val_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hh : MemLp h ⊤ μ₀) :
    IntervalIntegrable (fun x ↦ g x * h x) volume 0 1 :=
  ii_Ioo ((memLp_top_mul hg hh).integrable le_top)

private lemma ii_grad_mul {g : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (u v : H1Unit) :
    IntervalIntegrable (fun x ↦ g x * (TauCeti.W1p.gradient u x * TauCeti.W1p.gradient v x))
      volume 0 1 := ii_top_mul hg
  ((Lp.memLp (TauCeti.W1p.gradient u)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient v)))

private lemma ii_grad_sq {g : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (z : H1Unit) :
    IntervalIntegrable (fun x ↦ g x * (TauCeti.W1p.gradient z x) ^ 2) volume 0 1 := by
  simpa only [sq] using ii_grad_mul hg z z

private lemma ii_ritzEnergy {a r₁ r₂ : ℝ → ℝ} (ha : MemLp a ⊤ μ₀) (hr₁ : MemLp r₁ ⊤ μ₀)
    (hr₂ : MemLp r₂ ⊤ μ₀) (z : H1Unit) :
    IntervalIntegrable (fun x ↦ a x * (TauCeti.W1p.gradient z x) ^ 2 +
      (1 / 2 : ℝ) * r₁ x * (TauCeti.W1p.value z x) ^ 4 +
      r₂ x * (TauCeti.W1p.value z x) ^ 2) volume 0 1 :=
  ((ii_grad_sq ha z).add (by simpa only [mul_assoc] using
    (ii_val_mul hr₁ (memLp_top_pow (memLp_value_top z) 4)).const_mul (1 / 2 : ℝ))).add
    (ii_val_mul hr₂ (memLp_top_pow (memLp_value_top z) 2))

private lemma ii_ritzPair {a r₁ r₂ : ℝ → ℝ} (ha : MemLp a ⊤ μ₀) (hr₁ : MemLp r₁ ⊤ μ₀)
    (hr₂ : MemLp r₂ ⊤ μ₀) (u w : H1Unit) :
    IntervalIntegrable (fun x ↦ a x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient w x +
      r₁ x * (TauCeti.W1p.value u x) ^ 3 * TauCeti.W1p.value w x +
      r₂ x * TauCeti.W1p.value u x * TauCeti.W1p.value w x) volume 0 1 := by
  have h1 : IntervalIntegrable (fun x ↦
      a x * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient w x) volume 0 1 := by
    simpa only [mul_assoc] using ii_grad_mul ha u w
  have h2 : IntervalIntegrable (fun x ↦
      r₁ x * (TauCeti.W1p.value u x) ^ 3 * TauCeti.W1p.value w x) volume 0 1 := by
    simpa only [mul_assoc] using ii_val_mul hr₁
      (memLp_top_mul (memLp_top_pow (memLp_value_top u) 3) (memLp_value_top w))
  have h3 : IntervalIntegrable (fun x ↦
      r₂ x * TauCeti.W1p.value u x * TauCeti.W1p.value w x) volume 0 1 := by
    simpa only [mul_assoc] using ii_val_mul hr₂
      (memLp_top_mul (memLp_value_top u) (memLp_value_top w))
  exact (h1.add h2).add h3

private lemma ii_quartic_diff {r₁ : ℝ → ℝ} (hr₁ : MemLp r₁ ⊤ μ₀) (u v : H1Unit) :
    IntervalIntegrable (fun x ↦ r₁ x * ((TauCeti.W1p.value v x) ^ 4 +
      4 * (TauCeti.W1p.value u x) ^ 3 * (TauCeti.W1p.value u x - TauCeti.W1p.value v x) -
      (TauCeti.W1p.value u x) ^ 4)) volume 0 1 := by
  have hu := memLp_value_top u; have hv := memLp_value_top v
  simpa only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] using
    ii_val_mul hr₁ (((memLp_top_pow hv 4).add
      (((memLp_top_pow hu 3).const_mul 4).mul (hu.sub hv))).sub (memLp_top_pow hu 4))

private lemma gradient_sub_ae (u v : H1Unit) : (TauCeti.W1p.gradient (u - v) : ℝ → ℝ) =ᵐ[μ₀]
    fun x ↦ TauCeti.W1p.gradient u x - TauCeti.W1p.gradient v x := by
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)] with x hx
  rw [TauCeti.W1p.gradient_sub, hx, Pi.sub_apply]

private lemma value_sub_ae' (u v : H1Unit) : (TauCeti.W1p.value (u - v) : ℝ → ℝ) =ᵐ[μ₀]
    fun x ↦ TauCeti.W1p.value u x - TauCeti.W1p.value v x := by
  filter_upwards [TauCeti.W1p.value_sub_ae u v] with x hx; rw [hx, Pi.sub_apply]

private lemma gradient_add_smul_ae (u w : H1Unit) (t : ℝ) :
    (TauCeti.W1p.gradient (u + t • w) : ℝ → ℝ) =ᵐ[μ₀]
      fun x ↦ TauCeti.W1p.gradient u x + t * TauCeti.W1p.gradient w x := by
  have hs : TauCeti.W1p.gradient (t • w) = t • TauCeti.W1p.gradient w := by
    rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply, map_smul]
  filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient (t • w)),
    Lp.coeFn_smul t (TauCeti.W1p.gradient w)] with x hadd hsmul
  rw [TauCeti.W1p.gradient_add, hadd, Pi.add_apply, hs, hsmul, Pi.smul_apply, smul_eq_mul]

private lemma value_add_smul_ae (u w : H1Unit) (t : ℝ) :
    (TauCeti.W1p.value (u + t • w) : ℝ → ℝ) =ᵐ[μ₀]
      fun x ↦ TauCeti.W1p.value u x + t * TauCeti.W1p.value w x := by
  filter_upwards [TauCeti.W1p.value_add_ae u (t • w), TauCeti.W1p.value_smul_ae t w] with x h1 h2
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]

private lemma ritzLinearForm_add_smul {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (β : ℝ) (u w : H1Unit) (t : ℝ) :
    ritzLinearForm f β (u + t • w) = ritzLinearForm f β u + t * ritzLinearForm f β w := by
  rw [ritzLinearForm_def, ritzLinearForm_def, ritzLinearForm_def, h1Right_add, h1Right_smul]
  have hf_int : ∀ z : H1Unit, IntervalIntegrable (fun x ↦ f x * TauCeti.W1p.value z x)
      volume 0 1 := fun z ↦ by simpa only [mul_comm] using ii_top_mul (memLp_value_top z) hf
  have heq : ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.value (u + t • w) x =
      (∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.value u x) +
        t * ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.value w x := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hf_int u) ((hf_int w).const_mul t)]
    exact iInt_congr_ae ((value_add_smul_ae u w t).mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx]; ring)
  linarith

private lemma ritzLinearForm_sub_eq {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (β : ℝ) (v u : H1Unit) :
    ritzLinearForm f β v - ritzLinearForm f β u = ritzLinearForm f β (v - u) := by
  have h := ritzLinearForm_add_smul hf β u (v - u) 1; rw [one_smul, add_sub_cancel] at h; linarith

private lemma nonneg_of_nonneg_quartic {A B C D : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t * A + t ^ 2 * B + t ^ 3 * C + t ^ 4 * D) : 0 ≤ A := by
  have hc : ContinuousAt (fun t : ℝ ↦ A + t * B + t ^ 2 * C + t ^ 3 * D) 0 := by fun_prop
  have htend : Filter.Tendsto (fun t : ℝ ↦ A + t * B + t ^ 2 * C + t ^ 3 * D)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds A) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦
    le_of_mul_le_mul_left ?_ ht)
  calc t * 0 = 0 := mul_zero t
    _ ≤ t * A + t ^ 2 * B + t ^ 3 * C + t ^ 4 * D := h t
    _ = t * (A + t * B + t ^ 2 * C + t ^ 3 * D) := by ring

private lemma eq_zero_of_nonneg_quartic {A B C D : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t * A + t ^ 2 * B + t ^ 3 * C + t ^ 4 * D) : A = 0 := by
  refine le_antisymm (neg_nonneg.mp <|
    nonneg_of_nonneg_quartic (B := B) (C := -C) (D := D) fun t ↦ ?_) (nonneg_of_nonneg_quartic h)
  have ht := h (-t); linarith [ht, show (-t) * A + (-t) ^ 2 * B + (-t) ^ 3 * C + (-t) ^ 4 * D =
    t * (-A) + t ^ 2 * B + t ^ 3 * (-C) + t ^ 4 * D by ring]

private lemma quarticWeightedNorm_pow_four {r₁ : ℝ → ℝ} (hr₁_nn : ∀ᵐ x ∂μ₀, 0 ≤ r₁ x)
    (z : H1Unit) :
    (quarticWeightedNorm r₁ z) ^ 4 = ∫ x in (0 : ℝ)..1, r₁ x * (TauCeti.W1p.value z x) ^ 4 := by
  have hnn := iInt_nonneg (hr₁_nn.mono fun x hx ↦ mul_nonneg hx (by positivity :
    0 ≤ (TauCeti.W1p.value z x) ^ 4))
  rw [quarticWeightedNorm_def, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn]; norm_num

/-- Equivalence of `quarticWeightedNorm r₁ v` with the `L⁴(0, 1)` norm of `r₁^{1/4} v` when
`0 ≤ r₁` almost everywhere and `r₁ ∈ L^∞(0, 1)`. -/
theorem quarticWeightedNorm_eq_toReal_eLpNorm {r₁ : ℝ → ℝ}
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₁_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ r₁ x) (v : H1Unit) :
    quarticWeightedNorm r₁ v = ENNReal.toReal (eLpNorm
      (fun x ↦ (r₁ x) ^ ((1 : ℝ) / 4) * TauCeti.W1p.value v x) 4
      (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  set g : ℝ → ℝ := fun x ↦ (r₁ x) ^ ((1 : ℝ) / 4) * TauCeti.W1p.value v x
  have hgm : AEStronglyMeasurable g μ₀ :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).comp_aestronglyMeasurable
      hr₁.aestronglyMeasurable).mul (Lp.memLp (TauCeti.W1p.value v)).aestronglyMeasurable
  have hg_mem : MemLp g 4 μ₀ := by
    refine MemLp.of_bound hgm (‖hr₁.toLp r₁‖ ^ ((1 : ℝ) / 4) * ‖h1Rep v‖) ?_
    filter_upwards [hr₁.coeFn_toLp, Lp.ae_norm_le_norm_top (hr₁.toLp r₁),
      ae_abs_value_le v, hr₁_nn] with x hrx hrle hval hnn
    rw [hrx, Real.norm_eq_abs] at hrle
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hnn _)]
    exact mul_le_mul (Real.rpow_le_rpow hnn (le_of_abs_le hrle) (by norm_num)) hval
      (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hae4 : ∀ᵐ x ∂μ₀, ‖g x‖ ^ (4 : ℝ) = r₁ x * (TauCeti.W1p.value v x) ^ 4 := by
    filter_upwards [hr₁_nn] with x hnn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hnn _), Real.mul_rpow
      (Real.rpow_nonneg hnn _) (abs_nonneg _), ← Real.rpow_mul hnn,
      show ((1 : ℝ) / 4) * 4 = 1 by norm_num, Real.rpow_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show |TauCeti.W1p.value v x| ^ 4 = (TauCeti.W1p.value v x) ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
  rw [quarticWeightedNorm_def, hg_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) _), ENNReal.toReal_ofNat, iInt_eq, one_div]
  congr 1; exact (integral_congr_ae hae4).symm

/-- Weak Euler–Lagrange equation satisfied by any Ritz minimizer `u`: for every `v ∈ H¹(0, 1)`
with `v(0) = α`, the first variation of `ritzFunctional` in direction `v - u` vanishes. -/
theorem weakEulerLagrange_of_isRitzMinimizer {a r₁ r₂ f : ℝ → ℝ} {α β : ℝ} {u : H1Unit}
    (ha : MemLp a ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (hu : isRitzMinimizer a r₁ r₂ f α β u) {v : H1Unit} (hv : h1Left v = α) :
    ritzLinearForm f β v - ritzLinearForm f β u =
      ∫ x in (0 : ℝ)..1,
        (a x * TauCeti.W1p.gradient u x * (TauCeti.W1p.gradient v x - TauCeti.W1p.gradient u x) +
          r₁ x * (TauCeti.W1p.value u x) ^ 3 * (TauCeti.W1p.value v x - TauCeti.W1p.value u x) +
          r₂ x * TauCeti.W1p.value u x * (TauCeti.W1p.value v x - TauCeti.W1p.value u x)) := by
  let w : H1Unit := v - u
  let V (z : H1Unit) := TauCeti.W1p.value z; let G (z : H1Unit) := TauCeti.W1p.gradient z
  have hu_top := memLp_value_top u; have hw_top := memLp_value_top w
  have hvu_rhs : ∫ x in (0 : ℝ)..1, (a x * G u x * (G v x - G u x) +
        r₁ x * (V u x) ^ 3 * (V v x - V u x) + r₂ x * V u x * (V v x - V u x)) =
      ∫ x in (0 : ℝ)..1, (a x * G u x * G w x +
        r₁ x * (V u x) ^ 3 * V w x + r₂ x * V u x * V w x) :=
    iInt_congr_ae <| (gradient_sub_ae v u).mp <| (value_sub_ae' v u).mono fun x hv' hg ↦ by
      dsimp only [V, G] at hv' hg ⊢; rw [hg, hv']
  rw [ritzLinearForm_sub_eq hf β v u, hvu_rhs]
  let gA x := a x * G u x * G w x + r₁ x * (V u x) ^ 3 * V w x + r₂ x * V u x * V w x
  let gB x := (1 / 2 : ℝ) * a x * (G w x) ^ 2 +
    (3 / 2 : ℝ) * r₁ x * (V u x) ^ 2 * (V w x) ^ 2 + (1 / 2 : ℝ) * r₂ x * (V w x) ^ 2
  let gC x := r₁ x * V u x * (V w x) ^ 3
  let gD x := (1 / 4 : ℝ) * r₁ x * (V w x) ^ 4
  have iA := ii_ritzPair ha hr₁ hr₂ u w
  have iB : IntervalIntegrable gB volume 0 1 := IntervalIntegrable.add (IntervalIntegrable.add
    (by simpa only [gB, mul_assoc] using (ii_grad_sq ha w).const_mul (1 / 2 : ℝ))
    (by simpa only [gB, mul_assoc] using (ii_val_mul hr₁ (memLp_top_mul
      (memLp_top_pow hu_top 2) (memLp_top_pow hw_top 2))).const_mul (3 / 2 : ℝ)))
    (by simpa only [gB, mul_assoc] using
      (ii_val_mul hr₂ (memLp_top_pow hw_top 2)).const_mul (1 / 2 : ℝ))
  have iC : IntervalIntegrable gC volume 0 1 := by
    simpa only [gC, mul_assoc] using ii_val_mul hr₁ (memLp_top_mul hu_top (memLp_top_pow hw_top 3))
  have iD : IntervalIntegrable gD volume 0 1 := by
    simpa only [gD, mul_assoc] using (ii_val_mul hr₁ (memLp_top_pow hw_top 4)).const_mul (1 / 4 : ℝ)
  have hpoly : ∀ t : ℝ, 0 ≤ t * ((∫ x in (0 : ℝ)..1, gA x) - ritzLinearForm f β w) +
      t ^ 2 * (∫ x in (0 : ℝ)..1, gB x) + t ^ 3 * (∫ x in (0 : ℝ)..1, gC x) +
      t ^ 4 * (∫ x in (0 : ℝ)..1, gD x) := fun t ↦ by
    have hmin := sub_nonneg.mpr (hu.2 (u + t • w) (by simp [w, hv, hu.1]))
    have hlin := ritzLinearForm_add_smul hf β u w t
    have heq_E : (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (a x * (G (u + t • w) x) ^ 2 +
          (1 / 2 : ℝ) * r₁ x * (V (u + t • w) x) ^ 4 + r₂ x * (V (u + t • w) x) ^ 2)) -
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (a x * (G u x) ^ 2 +
          (1 / 2 : ℝ) * r₁ x * (V u x) ^ 4 + r₂ x * (V u x) ^ 2)) =
        t * (∫ x in (0 : ℝ)..1, gA x) + t ^ 2 * (∫ x in (0 : ℝ)..1, gB x) +
          t ^ 3 * (∫ x in (0 : ℝ)..1, gC x) + t ^ 4 * (∫ x in (0 : ℝ)..1, gD x) := by
      rw [← mul_sub, ← intervalIntegral.integral_sub (ii_ritzEnergy ha hr₁ hr₂ (u + t • w))
          (ii_ritzEnergy ha hr₁ hr₂ u), ← intervalIntegral.integral_const_mul]
      simp_rw [← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_add (iA.const_mul t) (iB.const_mul (t ^ 2)),
        ← intervalIntegral.integral_add ((iA.const_mul t).add (iB.const_mul (t ^ 2)))
          (iC.const_mul (t ^ 3)),
        ← intervalIntegral.integral_add (((iA.const_mul t).add (iB.const_mul (t ^ 2))).add
          (iC.const_mul (t ^ 3))) (iD.const_mul (t ^ 4))]
      refine iInt_congr_ae <| (gradient_add_smul_ae u w t).mp <|
        (value_add_smul_ae u w t).mono fun x hv' hg ↦ by
          dsimp only [gA, gB, gC, gD, V, G] at hv' hg ⊢; rw [hg, hv']; ring
    rw [ritzFunctional_def, ritzFunctional_def] at hmin; linarith
  linarith [eq_zero_of_nonneg_quartic hpoly]

/-- Exact quartic algebraic convexity identity
`v⁴ + 4 u³ (u - v) - u⁴ = (u - v)² ((u + v)² + 2 u²)` and nonnegativity. -/
theorem quartic_convex_identity (u v : ℝ) :
    v ^ 4 + 4 * u ^ 3 * (u - v) - u ^ 4 = (u - v) ^ 2 * ((u + v) ^ 2 + 2 * u ^ 2) ∧
      0 ≤ (u - v) ^ 2 * ((u + v) ^ 2 + 2 * u ^ 2) := ⟨by ring, by positivity⟩

private lemma quartic_convex_upper (u v : ℝ) :
    v ^ 4 + 4 * u ^ 3 * (u - v) - u ^ 4 ≤ 2 * (u - v) ^ 4 + 10 * u ^ 2 * (u - v) ^ 2 := by
  rw [(quartic_convex_identity u v).1]
  have h : (u + v) ^ 2 + 2 * u ^ 2 ≤ 2 * (u - v) ^ 2 + 10 * u ^ 2 := by
    nlinarith [sq_nonneg (3 * u - v)]
  calc (u - v) ^ 2 * ((u + v) ^ 2 + 2 * u ^ 2)
      ≤ (u - v) ^ 2 * (2 * (u - v) ^ 2 + 10 * u ^ 2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = 2 * (u - v) ^ 4 + 10 * u ^ 2 * (u - v) ^ 2 := by ring

private lemma integral_quartic_diff_nonneg {r₁ : ℝ → ℝ} (hr₁_nn : ∀ᵐ x ∂μ₀, 0 ≤ r₁ x)
    (u v : H1Unit) :
    0 ≤ ∫ x in (0 : ℝ)..1, r₁ x * ((TauCeti.W1p.value v x) ^ 4 +
      4 * (TauCeti.W1p.value u x) ^ 3 * (TauCeti.W1p.value u x - TauCeti.W1p.value v x) -
      (TauCeti.W1p.value u x) ^ 4) := iInt_nonneg <| hr₁_nn.mono fun _ hx ↦ by
  rw [(quartic_convex_identity _ _).1]; exact mul_nonneg hx (quartic_convex_identity _ _).2

private lemma ritzFunctional_sub_eq_of_el {a r₁ r₂ f : ℝ → ℝ} {β : ℝ} {u v : H1Unit}
    (ha : MemLp a ⊤ μ₀) (hr₁ : MemLp r₁ ⊤ μ₀) (hr₂ : MemLp r₂ ⊤ μ₀)
    (hel : ritzLinearForm f β v - ritzLinearForm f β u =
      ∫ x in (0 : ℝ)..1,
        (a x * TauCeti.W1p.gradient u x * (TauCeti.W1p.gradient v x - TauCeti.W1p.gradient u x) +
          r₁ x * (TauCeti.W1p.value u x) ^ 3 * (TauCeti.W1p.value v x - TauCeti.W1p.value u x) +
          r₂ x * TauCeti.W1p.value u x * (TauCeti.W1p.value v x - TauCeti.W1p.value u x))) :
    2 * (ritzFunctional a r₁ r₂ f β v - ritzFunctional a r₁ r₂ f β u) =
      weightedH1NormSq a r₂ (u - v) + (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, r₁ x *
        ((TauCeti.W1p.value v x) ^ 4 + 4 * (TauCeti.W1p.value u x) ^ 3 *
          (TauCeti.W1p.value u x - TauCeti.W1p.value v x) - (TauCeti.W1p.value u x) ^ 4) := by
  let V (z : H1Unit) := TauCeti.W1p.value z; let G (z : H1Unit) := TauCeti.W1p.gradient z
  have iEL : IntervalIntegrable (fun x ↦ a x * G u x * (G v x - G u x) +
      r₁ x * (V u x) ^ 3 * (V v x - V u x) + r₂ x * V u x * (V v x - V u x)) volume 0 1 := by
    refine (ii_ritzPair ha hr₁ hr₂ u (v - u)).congr_ae ?_
    rw [Set.uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [gradient_sub_ae v u, value_sub_ae' v u] with x hg hv'
    dsimp only [V, G] at hg hv' ⊢; rw [hg, hv']
  have iW : IntervalIntegrable (fun x ↦ a x * (G (u - v) x) ^ 2 + r₂ x * (V (u - v) x) ^ 2)
      volume 0 1 :=
    (ii_grad_sq ha (u - v)).add (ii_val_mul hr₂ (memLp_top_pow (memLp_value_top (u - v)) 2))
  have h1 : 2 * (ritzFunctional a r₁ r₂ f β v - ritzFunctional a r₁ r₂ f β u) =
      ∫ x in (0 : ℝ)..1, ((a x * (G v x) ^ 2 + (1 / 2 : ℝ) * r₁ x * (V v x) ^ 4 +
        r₂ x * (V v x) ^ 2) - (a x * (G u x) ^ 2 + (1 / 2 : ℝ) * r₁ x * (V u x) ^ 4 +
        r₂ x * (V u x) ^ 2) - 2 * (a x * G u x * (G v x - G u x) +
        r₁ x * (V u x) ^ 3 * (V v x - V u x) + r₂ x * V u x * (V v x - V u x))) := by
    rw [ritzFunctional_def, ritzFunctional_def,
      intervalIntegral.integral_sub ((ii_ritzEnergy ha hr₁ hr₂ v).sub
        (ii_ritzEnergy ha hr₁ hr₂ u)) (iEL.const_mul 2),
      intervalIntegral.integral_sub (ii_ritzEnergy ha hr₁ hr₂ v) (ii_ritzEnergy ha hr₁ hr₂ u),
      intervalIntegral.integral_const_mul, ← hel]; ring
  rw [h1, weightedH1NormSq_def, ← intervalIntegral.integral_const_mul (1 / 2 : ℝ),
    ← intervalIntegral.integral_add iW ((ii_quartic_diff hr₁ u v).const_mul (1 / 2 : ℝ))]
  exact iInt_congr_ae <| (gradient_sub_ae u v).mp <| (value_sub_ae' u v).mono fun x hv' hg ↦ by
    dsimp only [V, G] at hv' hg ⊢; rw [hg, hv']; ring

/-- Exact energy difference identity `2 (J(v) - J(u))` around a Ritz minimizer `u` for any
admissible `v` with `v(0) = α`. -/
theorem ritzFunctional_sub_eq {a r₁ r₂ f : ℝ → ℝ} {α β : ℝ} {u v : H1Unit}
    (ha : MemLp a ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (hu : isRitzMinimizer a r₁ r₂ f α β u) (hv : h1Left v = α) :
    2 * (ritzFunctional a r₁ r₂ f β v - ritzFunctional a r₁ r₂ f β u) =
      weightedH1NormSq a r₂ (u - v) +
        (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, r₁ x *
          ((TauCeti.W1p.value v x) ^ 4 +
            4 * (TauCeti.W1p.value u x) ^ 3 * (TauCeti.W1p.value u x - TauCeti.W1p.value v x) -
            (TauCeti.W1p.value u x) ^ 4) :=
  ritzFunctional_sub_eq_of_el ha hr₁ hr₂
    (weakEulerLagrange_of_isRitzMinimizer ha hr₁ hr₂ hf hu hv)

/-- Coercivity lower bound `|||u - v|||²_{a, r₂} ≤ 2 (J(v) - J(u))` around a Ritz minimizer `u`
when `r₁ ≥ 0` almost everywhere on `(0, 1)`. -/
theorem weightedH1NormSq_le_two_sub {a r₁ r₂ f : ℝ → ℝ} {α β : ℝ} {u v : H1Unit}
    (ha : MemLp a ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (hr₁_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ r₁ x)
    (hu : isRitzMinimizer a r₁ r₂ f α β u) (hv : h1Left v = α) :
    weightedH1NormSq a r₂ (u - v) ≤
      2 * (ritzFunctional a r₁ r₂ f β v - ritzFunctional a r₁ r₂ f β u) := by
  rw [ritzFunctional_sub_eq ha hr₁ hr₂ hf hu hv]; linarith [integral_quartic_diff_nonneg hr₁_nn u v]

private lemma integral_r₁_sq_mul_sq_le {r₁ : ℝ → ℝ} (hr₁ : MemLp r₁ ⊤ μ₀)
    (hr₁_nn : ∀ᵐ x ∂μ₀, 0 ≤ r₁ x) (u w : H1Unit) :
    ∫ x in (0 : ℝ)..1, r₁ x * (TauCeti.W1p.value u x) ^ 2 * (TauCeti.W1p.value w x) ^ 2 ≤
      (quarticWeightedNorm r₁ u) ^ 2 * (quarticWeightedNorm r₁ w) ^ 2 := by
  have hmem : ∀ z : H1Unit, MemLp (fun x ↦ Real.sqrt (r₁ x) * (TauCeti.W1p.value z x) ^ 2)
      (ENNReal.ofReal 2) μ₀ := fun z ↦ by
    rw [ENNReal.ofReal_ofNat]
    refine MemLp.of_bound ((Real.continuous_sqrt.comp_aestronglyMeasurable
        hr₁.aestronglyMeasurable).mul ((Lp.memLp (TauCeti.W1p.value z)).aestronglyMeasurable.pow
        2)) (Real.sqrt ‖hr₁.toLp r₁‖ * ‖h1Rep z‖ ^ 2) ?_
    filter_upwards [hr₁.coeFn_toLp, Lp.ae_norm_le_norm_top (hr₁.toLp r₁),
      ae_abs_value_le z] with x hrx hrle hval
    rw [hrx, Real.norm_eq_abs] at hrle
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_pow]
    exact mul_le_mul (Real.sqrt_le_sqrt (le_trans (le_abs_self _) hrle))
      (pow_le_pow_left₀ (abs_nonneg _) hval 2) (sq_nonneg _) (Real.sqrt_nonneg _)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    (hmem u) (hmem w)
  have hprod : ∫ x, (Real.sqrt (r₁ x) * (TauCeti.W1p.value u x) ^ 2) *
        (Real.sqrt (r₁ x) * (TauCeti.W1p.value w x) ^ 2) ∂μ₀ =
      ∫ x in (0 : ℝ)..1, r₁ x * (TauCeti.W1p.value u x) ^ 2 * (TauCeti.W1p.value w x) ^ 2 := by
    rw [iInt_eq]; refine integral_congr_ae (hr₁_nn.mono fun x hx ↦ ?_); dsimp only
    calc (Real.sqrt (r₁ x) * (TauCeti.W1p.value u x) ^ 2) *
          (Real.sqrt (r₁ x) * (TauCeti.W1p.value w x) ^ 2)
        = (Real.sqrt (r₁ x) * Real.sqrt (r₁ x)) * (TauCeti.W1p.value u x) ^ 2 *
            (TauCeti.W1p.value w x) ^ 2 := by ring
      _ = r₁ x * (TauCeti.W1p.value u x) ^ 2 * (TauCeti.W1p.value w x) ^ 2 := by
          rw [Real.mul_self_sqrt hx]
  have hsq_eq : ∀ z : H1Unit,
      (∫ x, (Real.sqrt (r₁ x) * (TauCeti.W1p.value z x) ^ 2) ^ (2 : ℝ) ∂μ₀) ^ (1 / 2 : ℝ) =
        (quarticWeightedNorm r₁ z) ^ 2 := fun z ↦ by
    have hI : ∫ x, (Real.sqrt (r₁ x) * (TauCeti.W1p.value z x) ^ 2) ^ (2 : ℝ) ∂μ₀ =
        ∫ x in (0 : ℝ)..1, r₁ x * (TauCeti.W1p.value z x) ^ 4 := by
      rw [iInt_eq]; exact integral_congr_ae (hr₁_nn.mono fun x hx ↦ by
        dsimp only; rw [Real.rpow_two, mul_pow, Real.sq_sqrt hx, ← pow_mul])
    rw [hI, ← quarticWeightedNorm_pow_four hr₁_nn z, show (quarticWeightedNorm r₁ z) ^ 4 =
      ((quarticWeightedNorm r₁ z) ^ 2) ^ 2 by ring, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (sq_nonneg _)]; norm_num
  rw [hprod, hsq_eq u, hsq_eq w] at hcs; exact hcs

/-- Pointwise Céa-type error estimate: for every `v ∈ shallowReLUDirichletSet n α`,
`weightedH1Norm a r₂ (u - u_n) ≤ ceaError a r₁ r₂ u (u - v)`. -/
theorem shallowRitz_error_estimate_le {n : ℕ} {a r₁ r₂ f : ℝ → ℝ} {α β : ℝ} {u u_n : H1Unit}
    (ha : MemLp a ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (ha_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ a x)
    (hr₁_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ r₁ x)
    (hr₂_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ r₂ x)
    (hu : isRitzMinimizer a r₁ r₂ f α β u) (hun : isShallowRitzMinimizer n a r₁ r₂ f α β u_n)
    {v : H1Unit} (hv : v ∈ shallowReLUDirichletSet n α) :
    weightedH1Norm a r₂ (u - u_n) ≤ ceaError a r₁ r₂ u (u - v) := by
  let w : H1Unit := u - v; let V (z : H1Unit) := TauCeti.W1p.value z
  have h1 := weightedH1NormSq_le_two_sub ha hr₁ hr₂ hf hr₁_nn hu
    (shallowReLUDirichletSet_subset_dirichlet n α hun.1)
  have h2 : 2 * (ritzFunctional a r₁ r₂ f β u_n - ritzFunctional a r₁ r₂ f β u) ≤
      2 * (ritzFunctional a r₁ r₂ f β v - ritzFunctional a r₁ r₂ f β u) := by linarith [hun.2 v hv]
  have h3 := ritzFunctional_sub_eq ha hr₁ hr₂ hf hu
    (shallowReLUDirichletSet_subset_dirichlet n α hv)
  have h4 := quarticWeightedNorm_pow_four hr₁_nn w
  have hint_w4 := ii_val_mul hr₁ (memLp_top_pow (memLp_value_top w) 4)
  have hint_u2w2 : IntervalIntegrable (fun x ↦ r₁ x * (V u x) ^ 2 * (V w x) ^ 2) volume 0 1 := by
    simpa only [mul_assoc] using ii_val_mul hr₁ (memLp_top_mul (memLp_top_pow (memLp_value_top u) 2)
      (memLp_top_pow (memLp_value_top w) 2))
  have hmono : ∫ x in (0 : ℝ)..1, r₁ x * ((V v x) ^ 4 + 4 * (V u x) ^ 3 * (V u x - V v x) -
        (V u x) ^ 4) ≤ 2 * (quarticWeightedNorm r₁ w) ^ 4 +
      10 * (∫ x in (0 : ℝ)..1, r₁ x * (V u x) ^ 2 * (V w x) ^ 2) := by
    rw [h4, ← intervalIntegral.integral_const_mul (2 : ℝ),
      ← intervalIntegral.integral_const_mul (10 : ℝ),
      ← intervalIntegral.integral_add (hint_w4.const_mul 2) (hint_u2w2.const_mul 10)]
    refine iInt_mono_ae (ii_quartic_diff hr₁ u v)
      ((hint_w4.const_mul 2).add (hint_u2w2.const_mul 10)) ?_
    filter_upwards [hr₁_nn, value_sub_ae' u v] with x hnn hsub
    dsimp only [w, V] at hsub ⊢; rw [hsub]
    calc r₁ x * ((V v x) ^ 4 + 4 * (V u x) ^ 3 * (V u x - V v x) - (V u x) ^ 4)
        ≤ r₁ x * (2 * (V u x - V v x) ^ 4 + 10 * (V u x) ^ 2 * (V u x - V v x) ^ 2) :=
          mul_le_mul_of_nonneg_left (quartic_convex_upper _ _) hnn
      _ = 2 * (r₁ x * (V u x - V v x) ^ 4) + 10 * (r₁ x * (V u x) ^ 2 * (V u x - V v x) ^ 2) := by
          ring
  have hcs := integral_r₁_sq_mul_sq_le hr₁ hr₁_nn u w
  have hsq : (weightedH1Norm a r₂ (u - u_n)) ^ 2 ≤ (ceaError a r₁ r₂ u w) ^ 2 := by
    rw [weightedH1Norm_def, ceaError_def, Real.sq_sqrt (weightedH1NormSq_nonneg ha_nn hr₂_nn _),
      Real.sq_sqrt (ceaErrorSq_nonneg ha_nn hr₁_nn hr₂_nn u w), ceaErrorSq_def]
    linarith [h4]
  exact (sq_le_sq₀ (weightedH1Norm_nonneg _ _ _) (ceaError_nonneg _ _ _ _ _)).mp hsq

/-- Basic Céa-type error estimate:
`|||u - u_n|||_{a, r₂} ≤ inf_{v ∈ M_n^α(I)} E(u - v; a, r₁, r₂)`. -/
theorem shallowRitz_error_estimate {n : ℕ} {a r₁ r₂ f : ℝ → ℝ} {α β : ℝ} {u u_n : H1Unit}
    (ha : MemLp a ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (ha_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ a x)
    (hr₁_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ r₁ x)
    (hr₂_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ r₂ x)
    (hu : isRitzMinimizer a r₁ r₂ f α β u)
    (hun : isShallowRitzMinimizer n a r₁ r₂ f α β u_n) :
    weightedH1Norm a r₂ (u - u_n) ≤
      sInf {e : ℝ | ∃ v ∈ shallowReLUDirichletSet n α, e = ceaError a r₁ r₂ u (u - v)} := by
  obtain ⟨v₀, hv₀⟩ := shallowReLUDirichletSet_nonempty n α
  refine le_csInf ⟨ceaError a r₁ r₂ u (u - v₀), v₀, hv₀, rfl⟩ ?_
  rintro e ⟨v, hv, rfl⟩
  exact shallowRitz_error_estimate_le ha hr₁ hr₂ hf ha_nn hr₁_nn hr₂_nn hu hun hv

/-! ### 5. Non-Vacuity Witnesses -/

/-- Sufficient condition for Ritz minimization: if `a, r₁, r₂ ≥ 0` almost everywhere on `(0, 1)`,
`h1Left u = α`, and `u` satisfies the weak Euler–Lagrange equation against all `v` with
`h1Left v = α`, then `isRitzMinimizer a r₁ r₂ f α β u`. -/
theorem isRitzMinimizer_of_weakEulerLagrange {a r₁ r₂ f : ℝ → ℝ} {α β : ℝ} {u : H1Unit}
    (ha : MemLp a ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (ha_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ a x)
    (hr₁_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ r₁ x)
    (hr₂_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ r₂ x)
    (hu_dir : h1Left u = α)
    (hel : ∀ v : H1Unit, h1Left v = α → ritzLinearForm f β v - ritzLinearForm f β u =
      ∫ x in (0 : ℝ)..1,
        (a x * TauCeti.W1p.gradient u x * (TauCeti.W1p.gradient v x - TauCeti.W1p.gradient u x) +
          r₁ x * (TauCeti.W1p.value u x) ^ 3 * (TauCeti.W1p.value v x - TauCeti.W1p.value u x) +
          r₂ x * TauCeti.W1p.value u x * (TauCeti.W1p.value v x - TauCeti.W1p.value u x))) :
    isRitzMinimizer a r₁ r₂ f α β u := by
  refine ⟨hu_dir, fun v hv ↦ ?_⟩
  have hsub := ritzFunctional_sub_eq_of_el ha hr₁ hr₂ (hel v hv)
  linarith [weightedH1NormSq_nonneg ha_nn hr₂_nn (u - v), integral_quartic_diff_nonneg hr₁_nn u v]

private lemma ibp_zero_left {p w : H1Unit} (hw0 : h1Left w = 0) :
    ∫ x in (0 : ℝ)..1, h1Rep p (Set.projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient w x =
      h1Right p * h1Right w -
        ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient p x * TauCeti.W1p.value w x := by
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one p w
  have hw0' : TauCeti.W1p.intervalRepresentativeL zero_lt_one w
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by simpa [h1Left_def, h1Rep_def] using hw0
  have hR : ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient p x *
        TauCeti.W1p.intervalRepresentativeL zero_lt_one w (Set.projIcc 0 1 zero_le_one x) =
      ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient p x * TauCeti.W1p.value w x :=
    iInt_congr_ae <| (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one w).mono
      fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
  rw [h1Rep_def, hibp, TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply,
    hw0', mul_zero, sub_zero, hR]; rfl

private lemma continuous_memLp_top {g : ℝ → ℝ} (hg : Continuous g) : MemLp g ⊤ μ₀ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg.norm.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C <| (ae_restrict_mem measurableSet_Ioo).mono
    fun _ hx ↦ hC ⟨_, Set.Ioo_subset_Icc_self hx, rfl⟩

/-- Non-vacuity witness for `isRitzMinimizer`: for any `α : ℝ`, the non-constant smooth quadratic
`u(x) = α + x - x² / 2` minimizes the Ritz functional for `a = r₁ = r₂ = 1`, `β = 0`, and
`f(x) = 1 + u(x)³ + u(x)`. -/
theorem quadraticRitzWitness_exists (α : ℝ) :
    let u₀ : ℝ → ℝ := fun x ↦ α + x - x ^ 2 / 2
    let f : ℝ → ℝ := fun x ↦ 1 + (u₀ x) ^ 3 + u₀ x
    ∃ u : H1Unit, h1Left u = α ∧ h1Right u = α + 1 / 2 ∧
      isRitzMinimizer (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) f α 0 u := by
  intro u₀ f
  have hcont : ContDiff ℝ 1 u₀ := by fun_prop
  obtain ⟨(u : H1Unit), hu_val, hu_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (p := (2 : ENNReal))
      (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) isOpen_univ hcont.contDiffOn
      isCompact_Icc Set.Ioo_subset_Icc_self (Set.subset_univ _)
  let uRep : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ u₀ x.1, hcont.continuous.comp continuous_subtype_val⟩
  have hu_rep : h1Rep u = uRep := by
    rw [h1Rep_def, TauCeti.W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [hu_val, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    rw [hx, Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hxIoo)]; rfl
  have hu_left : h1Left u = α := by rw [h1Left_def, hu_rep]; change α + 0 - 0 ^ 2 / 2 = α; ring
  have hu_right : h1Right u = α + 1 / 2 := by
    rw [h1Right_def, hu_rep]; change α + 1 - 1 ^ 2 / 2 = α + 1 / 2; ring
  have hgrad_ae : (TauCeti.W1p.gradient u : ℝ → ℝ) =ᵐ[μ₀] fun x ↦ 1 - x := by
    filter_upwards [hu_grad] with x hx; rw [hx, gradient_eq_deriv']
    have h1 := (hasDerivAt_id x).const_add α
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2)
    have h12 : HasDerivAt u₀ (1 - x) x := by
      convert h1.sub h2 using 1
      funext y; dsimp [u₀]
    exact h12.deriv
  refine ⟨u, hu_left, hu_right, isRitzMinimizer_of_weakEulerLagrange (memLp_const 1)
    (memLp_const 1) (memLp_const 1) (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hu_left fun v hv ↦ ?_⟩
  let p : H1Unit := (TauCeti.W1p.const 1 : H1Unit) - (TauCeti.W1p.intervalCoord : H1Unit)
  have hp_eval : ∀ x : Set.Icc (0 : ℝ) 1, h1Rep p x = 1 - x.1 := fun x ↦ by
    dsimp only [p]; rw [h1Rep_sub, h1Rep_def, h1Rep_def, ContinuousMap.sub_apply,
      TauCeti.W1p.intervalRepresentativeL_const, ContinuousMap.const_apply,
      TauCeti.W1p.intervalRepresentativeL_intervalCoord]
  have hp_grad : TauCeti.W1p.gradient p =ᵐ[μ₀] fun _ ↦ -1 := by
    filter_upwards [TauCeti.W1p.gradient_intervalCoord (p := (2 : ENNReal)),
      Lp.coeFn_sub (TauCeti.W1p.gradient (TauCeti.W1p.const 1 : H1Unit))
        (TauCeti.W1p.gradient (TauCeti.W1p.intervalCoord : H1Unit)),
      Lp.coeFn_zero ℝ 2 μ₀] with x hx hsub h0
    dsimp only [p]; rw [TauCeti.W1p.gradient_sub, hsub, Pi.sub_apply,
      TauCeti.W1p.gradient_const, h0, hx, Pi.zero_apply, zero_sub]
  have h1x_grad : ∫ x in (0 : ℝ)..1, (1 - x) * TauCeti.W1p.gradient (v - u) x =
      ∫ x in (0 : ℝ)..1, TauCeti.W1p.value (v - u) x := by
    have hibp := ibp_zero_left (p := p) (by simp [hv, hu_left] : h1Left (v - u) = 0)
    have hL : ∫ x in (0 : ℝ)..1, (1 - x) * TauCeti.W1p.gradient (v - u) x =
        ∫ x in (0 : ℝ)..1, h1Rep p (Set.projIcc 0 1 zero_le_one x) *
          TauCeti.W1p.gradient (v - u) x := intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx; rw [hp_eval, Set.projIcc_of_mem zero_le_one hx]
    have hR : -∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient p x * TauCeti.W1p.value (v - u) x =
        ∫ x in (0 : ℝ)..1, TauCeti.W1p.value (v - u) x := by
      rw [← intervalIntegral.integral_neg]
      exact iInt_congr_ae <| hp_grad.mono fun x hpx ↦ by dsimp only at hpx ⊢; rw [hpx]; ring
    rw [hL, hibp, show h1Right p = 0 by rw [h1Right_def, hp_eval]; norm_num, zero_mul, zero_sub, hR]
  have hf_int := (continuous_memLp_top (by fun_prop : Continuous f)).integrable le_top
  rw [ritzLinearForm_sub_eq hf_int 0 v u, ritzLinearForm_def, zero_mul, add_zero]
  have i1 := ii_top_mul (continuous_memLp_top (by fun_prop : Continuous fun x : ℝ ↦ 1 - x))
    ((Lp.memLp (TauCeti.W1p.gradient (v - u))).integrable (by norm_num))
  have i2 : IntervalIntegrable (fun x ↦ ((u₀ x) ^ 3 + u₀ x) * TauCeti.W1p.value (v - u) x)
      volume 0 1 := by
    simpa only [mul_comm] using ii_top_mul (memLp_value_top (v - u))
      ((continuous_memLp_top (by fun_prop : Continuous fun x ↦ (u₀ x) ^ 3 + u₀ x)).integrable
        le_top)
  rw [show ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.value (v - u) x =
      ∫ x in (0 : ℝ)..1, ((1 - x) * TauCeti.W1p.gradient (v - u) x +
        ((u₀ x) ^ 3 + u₀ x) * TauCeti.W1p.value (v - u) x) by
    rw [intervalIntegral.integral_add i1 i2, h1x_grad, ← intervalIntegral.integral_add
      (by simpa only [one_mul] using ii_val_mul (memLp_const 1) (memLp_value_top (v - u))) i2]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [f]; ring]
  exact iInt_congr_ae <| (hgrad_ae).mp <| (hu_val).mp <| (gradient_sub_ae v u).mp <|
    (value_sub_ae' v u).mono fun x hv' hg hval hgrad ↦ by
      dsimp only at hv' hg hval hgrad ⊢; rw [hg, hv', hgrad, hval]; ring

/-- Joint non-vacuity witness for `isRitzMinimizer` and `isShallowRitzMinimizer`: for every width
`n` and boundary value `α`, `u(x) = α + x` lies in `M_n^α(I)` and minimizes the Ritz functional
for `a = r₁ = r₂ = 1`, `β = 1`, and `f(x) = (α + x)³ + (α + x)`. -/
theorem linearShallowRitzWitness_exists (n : ℕ) (α : ℝ) :
    let f : ℝ → ℝ := fun x ↦ (α + x) ^ 3 + (α + x)
    ∃ u : H1Unit, isRitzMinimizer (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) f α 1 u ∧
      isShallowRitzMinimizer n (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) f α 1 u := by
  intro f
  let b : Fin n → ℝ := fun i ↦ FreeKnotSpline.uniformKnots 0 1 n i.castSucc.succ
  let c : Fin (n + 1) → ℝ := fun j ↦ if j = 0 then 1 else 0
  let u : H1Unit := shallowReLUH1 (mkKnotVec b) (mkCoeffVec α c)
  have hsub : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1 := by
    have hb_eq := mkKnotVec_eq_of_endpoints (FreeKnotSpline.uniformKnots_zero 0 1 n)
      (FreeKnotSpline.uniformKnots_last 0 1 n)
    exact hb_eq ▸ FreeKnotSpline.isStrictIntervalSubdivision_uniformKnots zero_lt_one n
  have hexp : ∀ x, 0 ≤ x →
      FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x = α + x := fun x hx ↦ by
    rw [FreeKnotSpline.reluExpansion_eq_add_sum, mkCoeffVec_zero,
      Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [c, hj]) (by simp)]
    have hc1 : mkCoeffVec α c (0 : Fin (n + 1)).succ = 1 := by rw [mkCoeffVec_succ]; simp [c]
    rw [hc1, Fin.castSucc_zero, mkKnotVec_zero, sub_zero, FreeKnotSpline.relu_of_nonneg hx, one_mul]
  have hu_val : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[μ₀] fun x ↦ α + x := by
    filter_upwards [value_ae_eq_shallowReLUH1 (mkKnotVec b) (mkCoeffVec α c),
      ae_restrict_mem measurableSet_Ioo] with x hx hxIoo; rw [hx, hexp x hxIoo.1.le]
  have hu_grad : (TauCeti.W1p.gradient u : ℝ → ℝ) =ᵐ[μ₀] fun _ ↦ 1 := by
    filter_upwards [gradient_ae_eq_deriv_shallowReLUH1 (mkKnotVec b) (mkCoeffVec α c),
      ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    have hev : FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) =ᶠ[nhds x]
        fun t ↦ α + t :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxIoo) fun t ht ↦ hexp t ht.1.le
    rw [hx, hev.deriv_eq]; exact ((hasDerivAt_id x).const_add α).deriv
  have hu_left : h1Left u = α :=
    h1Left_shallowReLUH1 hsub.isIntervalSubdivision.monotone (mkKnotVec_zero b) (mkCoeffVec α c)
  have hu_ritz : isRitzMinimizer (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) f α 1 u := by
    refine isRitzMinimizer_of_weakEulerLagrange (memLp_const 1) (memLp_const 1) (memLp_const 1)
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hu_left fun v hv ↦ ?_
    have hf_int := (continuous_memLp_top (by fun_prop : Continuous f)).integrable le_top
    have hgrad_1 : ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient (v - u) x = h1Right (v - u) := by
      have hibp := ibp_zero_left (p := (TauCeti.W1p.const 1 : H1Unit))
        (by simp [hv, hu_left] : h1Left (v - u) = 0)
      have hL : ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient (v - u) x =
          ∫ x in (0 : ℝ)..1, h1Rep (TauCeti.W1p.const 1 : H1Unit)
            (Set.projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient (v - u) x :=
        intervalIntegral.integral_congr fun x _ ↦ by
          rw [h1Rep_def, TauCeti.W1p.intervalRepresentativeL_const]; simp
      have hR : ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient (TauCeti.W1p.const 1 : H1Unit) x *
            TauCeti.W1p.value (v - u) x = 0 := by
        trans ∫ x in (0 : ℝ)..1, (0 : ℝ)
        · exact iInt_congr_ae <| (Lp.coeFn_zero ℝ 2 μ₀).mono fun x h0 ↦ by
            dsimp only at h0 ⊢; rw [TauCeti.W1p.gradient_const, h0, Pi.zero_apply, zero_mul]
        · exact intervalIntegral.integral_zero
      have hpr : h1Right (TauCeti.W1p.const 1 : H1Unit) = 1 := by
        rw [h1Right_def, h1Rep_def, TauCeti.W1p.intervalRepresentativeL_const]; rfl
      rw [hL, hibp, hpr, one_mul, hR, sub_zero]
    have i1' := ii_Ioo ((Lp.memLp (TauCeti.W1p.gradient (v - u))).integrable (by norm_num))
    have i2 : IntervalIntegrable (fun x ↦ f x * TauCeti.W1p.value (v - u) x) volume 0 1 := by
      simpa only [mul_comm] using ii_top_mul (memLp_value_top (v - u)) hf_int
    rw [ritzLinearForm_sub_eq hf_int 1 v u, ritzLinearForm_def, one_mul, ← hgrad_1, add_comm,
      ← intervalIntegral.integral_add i1' i2]
    exact iInt_congr_ae <| (hu_grad).mp <| (hu_val).mp <| (gradient_sub_ae v u).mp <|
      (value_sub_ae' v u).mono fun x hv' hg hval hgrad ↦ by
        dsimp only [f] at hv' hg hval hgrad ⊢; rw [hg, hv', hgrad, hval]; ring
  exact ⟨u, hu_ritz, ⟨b, c, hsub, rfl⟩, fun v hv ↦
    hu_ritz.2 v (shallowReLUDirichletSet_subset_dirichlet n α hv)⟩

end Papers.arxiv_2610_17553
