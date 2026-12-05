module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Vorticity-Response
   Blowup in Axisymmetric Models", arXiv:2604.09949, https://arxiv.org/abs/2604.09949. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09949.WholeLineReduction
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine

/-!
# Fujita Blowup Criterion, Explicit Upper Bound, and Parabolic Comparison

Formalizes the Fujita comparison equation, backward-heat-kernel blowup criterion, explicit upper
bound on the blowup time, and whole-line parabolic comparison principle from Section 4 of Rishad
Shahmurov, *"Vorticity-Response Blowup in Axisymmetric Models"* (`arXiv:2604.09949`):

1. One-dimensional heat kernel `K_T(x) = (4 \pi \nu T)^{-1/2} \exp(-x^2 / (4 \nu T))` and
   backward heat kernel `K(t, x) = K_{T - t}(x)` expressed via `TauCeti.heatKernel`, together
   with the backward heat equation `K_t + \nu K_{xx} = 0`.
2. Pointwise predicates `IsFujitaSolution` and `IsFujitaSupersolution` for the scalar Fujita
   equation `g_t = \nu g_{xx} + g^2`.
3. Backward-heat-kernel Riccati bound `Y(t)^{-1} \le Y(0)^{-1} - t`, strict finite-time blowup
   criterion `T \int g_0 K_T > 1`, asymptotic scaling
   `\sqrt{T} \int g_0 K_T \to (\int g_0) / \sqrt{4 \pi \nu}`, and existence of an admissible
   blowup time `T > 0`.
4. Explicit upper bound `T > \max\{R^2 / (4 \nu), 4 \pi e^2 \nu / M_R^2\}` implying the Fujita
   criterion.
5. Whole-line parabolic comparison between a bounded classical Fujita solution and a bounded
   classical Fujita supersolution, plus uniqueness for bounded classical Fujita solutions.

## Main declarations

* `Papers.arxiv_2604_09949.fujitaKernel`,
  `Papers.arxiv_2604_09949.backwardHeatKernel`,
  `Papers.arxiv_2604_09949.timeDeriv_backwardHeatKernel_add_mul_spaceDeriv2`:
  one-dimensional heat kernel bridge and backward heat equation.
* `Papers.arxiv_2604_09949.IsFujitaSolution`,
  `Papers.arxiv_2604_09949.IsFujitaSupersolution`: Fujita equation and supersolution predicates.
* `Papers.arxiv_2604_09949.inv_backwardHeatKernel_weightedMean_le`,
  `Papers.arxiv_2604_09949.fujita_supersolution_blowup_before`,
  `Papers.arxiv_2604_09949.fujita_no_classical_solution_on_Ico`:
  backward-heat-kernel Riccati estimate and blowup criteria.
* `Papers.arxiv_2604_09949.tendsto_sqrt_mul_integral_fujitaKernel`,
  `Papers.arxiv_2604_09949.exists_fujita_blowup_time`,
  `Papers.arxiv_2604_09949.exists_fujita_blowup_time_of_continuous_nonzero`:
  large-time asymptotics and existence of an admissible blowup time.
* `Papers.arxiv_2604_09949.fujita_criterion_of_explicit_upper`,
  `Papers.arxiv_2604_09949.fujita_criterion_of_explicit_upper_intervalIntegral`:
  explicit upper bound on the blowup time.
* `Papers.arxiv_2604_09949.fujita_comparison_ge`,
  `Papers.arxiv_2604_09949.fujita_solution_eq_of_initial_eq`:
  whole-line parabolic comparison and uniqueness for the Fujita equation.

## Source correspondence

* Source: `arXiv:2604.09949` (`main.tex`).
* `(eq:fujita)` -- `IsFujitaSolution`, `IsFujitaSupersolution`.
* `lem:fujita` (`(eq:fujita-criterion)`) -- `fujitaKernel`, `backwardHeatKernel`,
  `timeDeriv_backwardHeatKernel_add_mul_spaceDeriv2`,
  `inv_backwardHeatKernel_weightedMean_le`, `fujita_supersolution_blowup_before`,
  `fujita_no_classical_solution_on_Ico`, `tendsto_sqrt_mul_integral_fujitaKernel`,
  `exists_fujita_blowup_time`, `exists_fujita_blowup_time_of_continuous_nonzero`.
* `cor:explicit-upper` (`(eq:explicit-upper)`) -- `fujita_criterion_of_explicit_upper`,
  `fujita_criterion_of_explicit_upper_intervalIntegral`.
* Parabolic comparison in the proof of `thm:main` -- `fujita_comparison_ge`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_09949

open Filter MeasureTheory Set Topology
open scoped Interval

section HeatKernel

/-- One-dimensional heat kernel with viscosity `ν` at time `T`:
`K_T(x) = (4 \pi \nu T)^{-1/2} \exp(-x^2 / (4 \nu T))`, defined via `TauCeti.heatKernel`. -/
def fujitaKernel (ν T : ℝ) (x : ℝ) : ℝ :=
  TauCeti.heatKernel (ν * T) x

/-- Definitional formula for `fujitaKernel`. -/
theorem fujitaKernel_def (ν T x : ℝ) :
    fujitaKernel ν T x = TauCeti.heatKernel (ν * T) x := by rfl

/-- Explicit Gaussian formula for `fujitaKernel` when `ν > 0` and `T > 0`. -/
theorem fujitaKernel_eq {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) (x : ℝ) :
    fujitaKernel ν T x =
      (Real.sqrt (4 * Real.pi * ν * T))⁻¹ * Real.exp (-(x ^ 2) / (4 * ν * T)) := by
  have hpos : 0 ≤ 4 * Real.pi * ν * T := by positivity
  rw [fujitaKernel_def, TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one,
    Real.norm_eq_abs, sq_abs, show 4 * Real.pi * (ν * T) = 4 * Real.pi * ν * T by ring,
    show 4 * (ν * T) = 4 * ν * T by ring, neg_div, Real.rpow_neg hpos, ← Real.sqrt_eq_rpow]

/-- `fujitaKernel ν T x` is strictly positive for `ν > 0` and `T > 0`. -/
theorem fujitaKernel_pos {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) (x : ℝ) :
    0 < fujitaKernel ν T x :=
  TauCeti.heatKernel_pos (mul_pos hν hT) x

/-- `fujitaKernel ν T` has unit total mass on `ℝ` for `ν > 0` and `T > 0`. -/
theorem integral_fujitaKernel_eq_one {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    ∫ x, fujitaKernel ν T x = 1 :=
  TauCeti.integral_heatKernel (E := ℝ) (mul_pos hν hT)

/-- `fujitaKernel ν T` is integrable on `ℝ` for `ν > 0` and `T > 0`. -/
theorem integrable_fujitaKernel {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    Integrable (fujitaKernel ν T) :=
  TauCeti.integrable_heatKernel (E := ℝ) (mul_pos hν hT)

/-- Backward 1D heat kernel with viscosity `ν` and terminal time `T`:
`K(t, x) = (4 \pi \nu (T - t))^{-1/2} \exp(-x^2 / (4 \nu (T - t)))` for `t < T`. -/
def backwardHeatKernel (ν T t x : ℝ) : ℝ :=
  TauCeti.heatKernel (ν * (T - t)) x

/-- Definitional formula for `backwardHeatKernel`. -/
theorem backwardHeatKernel_def (ν T t x : ℝ) :
    backwardHeatKernel ν T t x = TauCeti.heatKernel (ν * (T - t)) x := by rfl

/-- Explicit Gaussian formula for `backwardHeatKernel` when `ν > 0` and `t < T`. -/
theorem backwardHeatKernel_eq {ν T t : ℝ} (hν : 0 < ν) (ht : t < T) (x : ℝ) :
    backwardHeatKernel ν T t x =
      (Real.sqrt (4 * Real.pi * ν * (T - t)))⁻¹ * Real.exp (-(x ^ 2) / (4 * ν * (T - t))) :=
  fujitaKernel_eq hν (sub_pos.mpr ht) x

/-- At `t = 0`, the backward heat kernel reduces to `fujitaKernel ν T`. -/
@[simp]
theorem backwardHeatKernel_zero (ν T x : ℝ) :
    backwardHeatKernel ν T 0 x = fujitaKernel ν T x := by
  rw [backwardHeatKernel_def, sub_zero, fujitaKernel_def]

/-- `backwardHeatKernel ν T t x` is strictly positive for `ν > 0` and `t < T`. -/
theorem backwardHeatKernel_pos {ν T t : ℝ} (hν : 0 < ν) (ht : t < T) (x : ℝ) :
    0 < backwardHeatKernel ν T t x :=
  TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr ht)) x

/-- `backwardHeatKernel ν T t` has unit total mass on `ℝ` for `ν > 0` and `t < T`. -/
theorem integral_backwardHeatKernel_eq_one {ν T t : ℝ} (hν : 0 < ν) (ht : t < T) :
    ∫ x, backwardHeatKernel ν T t x = 1 :=
  TauCeti.integral_heatKernel (E := ℝ) (mul_pos hν (sub_pos.mpr ht))

/-- `backwardHeatKernel ν T t` is integrable on `ℝ` for `ν > 0` and `t < T`. -/
theorem integrable_backwardHeatKernel {ν T t : ℝ} (hν : 0 < ν) (ht : t < T) :
    Integrable (backwardHeatKernel ν T t) :=
  TauCeti.integrable_heatKernel (E := ℝ) (mul_pos hν (sub_pos.mpr ht))

/-- Closed-form second spatial derivative of `backwardHeatKernel`. -/
theorem backwardHeatKernel_spaceDeriv2_eq (ν T t x : ℝ) :
    spaceDeriv2 (backwardHeatKernel ν T) t x =
      (x ^ 2 / (4 * (ν * (T - t)) ^ 2) - 1 / (2 * (ν * (T - t)))) *
        backwardHeatKernel ν T t x := by
  have hlap := TauCeti.laplacian_heatKernel (E := ℝ) (ν * (T - t)) x
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one,
    Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs] at hlap
  rw [spaceDeriv2_def, backwardHeatKernel_def]
  exact hlap

/-- Time derivative of `backwardHeatKernel ν T · x` for `ν > 0` and `t < T`. -/
theorem hasDerivAt_backwardHeatKernel_time {ν T t : ℝ} (hν : 0 < ν) (ht : t < T) (x : ℝ) :
    HasDerivAt (fun s ↦ backwardHeatKernel ν T s x)
      (-(ν * spaceDeriv2 (backwardHeatKernel ν T) t x)) t := by
  have hK := TauCeti.hasDerivAt_heatKernel (E := ℝ) (mul_pos hν (sub_pos.mpr ht)) x
  have hlin : HasDerivAt (fun s : ℝ ↦ ν * (T - s)) (-ν) t := by
    simpa using ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul ν
  have hcomp : HasDerivAt (fun s ↦ backwardHeatKernel ν T s x)
      (Laplacian.laplacian (TauCeti.heatKernel (ν * (T - t)) : ℝ → ℝ) x * (-ν)) t := by
    simpa only [Function.comp_def, backwardHeatKernel_def] using hK.comp t hlin
  refine hcomp.congr_deriv ?_
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one,
    spaceDeriv2_def]
  have hfun : backwardHeatKernel ν T t = TauCeti.heatKernel (ν * (T - t)) := rfl
  rw [hfun]; ring

/-- Backward heat equation `K_t + \nu K_{xx} = 0` for `backwardHeatKernel` when `ν > 0` and
`t < T`. -/
theorem timeDeriv_backwardHeatKernel_add_mul_spaceDeriv2 {ν T t : ℝ} (hν : 0 < ν) (ht : t < T)
    (x : ℝ) :
    timeDeriv (backwardHeatKernel ν T) t x + ν * spaceDeriv2 (backwardHeatKernel ν T) t x = 0 := by
  rw [timeDeriv_def, (hasDerivAt_backwardHeatKernel_time hν ht x).deriv]
  ring

end HeatKernel

section FujitaEquation

/-- Classical pointwise Fujita equation `g_t = \nu g_{xx} + g^2` on a time set `T`. -/
def IsFujitaSolution (ν : ℝ) (T : Set ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ T, ∀ x, timeDeriv g t x = ν * spaceDeriv2 g t x + g t x ^ 2

/-- Classical pointwise Fujita supersolution inequality `g_t - \nu g_{xx} \ge g^2` on a time
set `T`. -/
def IsFujitaSupersolution (ν : ℝ) (T : Set ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ T, ∀ x, g t x ^ 2 ≤ timeDeriv g t x - ν * spaceDeriv2 g t x

/-- Unfolding equivalence for `IsFujitaSolution`. -/
@[simp]
theorem isFujitaSolution_iff (ν : ℝ) (T : Set ℝ) (g : ℝ → ℝ → ℝ) :
    IsFujitaSolution ν T g ↔
      ∀ t ∈ T, ∀ x, timeDeriv g t x = ν * spaceDeriv2 g t x + g t x ^ 2 := by rfl

/-- Unfolding equivalence for `IsFujitaSupersolution`. -/
@[simp]
theorem isFujitaSupersolution_iff (ν : ℝ) (T : Set ℝ) (g : ℝ → ℝ → ℝ) :
    IsFujitaSupersolution ν T g ↔
      ∀ t ∈ T, ∀ x, g t x ^ 2 ≤ timeDeriv g t x - ν * spaceDeriv2 g t x := by rfl

/-- Every Fujita solution is in particular a Fujita supersolution. -/
theorem IsFujitaSolution.isFujitaSupersolution {ν : ℝ} {T : Set ℝ} {g : ℝ → ℝ → ℝ}
    (hg : IsFujitaSolution ν T g) : IsFujitaSupersolution ν T g := fun t ht x ↦ by
  linarith [hg t ht x]

end FujitaEquation

section BlowupCriterion

private lemma continuous_slice {T : ℝ} {g : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry g) (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Continuous (g t) :=
  hcont.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩

private lemma spaceDeriv_eq_deriv (g : ℝ → ℝ → ℝ) (t : ℝ) :
    spaceDeriv g t = deriv (g t) :=
  funext (spaceDeriv_def g t)

private lemma spaceDeriv2_eq_deriv_deriv (g : ℝ → ℝ → ℝ) (t : ℝ) :
    spaceDeriv2 g t = deriv (deriv (g t)) :=
  funext (spaceDeriv2_def g t)

private lemma backwardHeatKernel_le_mul_fujitaKernel {ν T b t : ℝ} (hν : 0 < ν)
    (ht0 : 0 ≤ t) (htb : t ≤ b) (hbT : b < T) (x : ℝ) :
    backwardHeatKernel ν T t x ≤
      ((ν * T) / (ν * (T - b))) ^ ((1 : ℝ) / 2) * TauCeti.heatKernel (ν * T) x := by
  have htT : t < T := htb.trans_lt hbT
  have hτ : 0 < ν * (T - t) := mul_pos hν (sub_pos.mpr htT)
  have hs0 : 0 < ν * (T - b) := mul_pos hν (sub_pos.mpr hbT)
  have hs1 : 0 < ν * T := mul_pos hν (ht0.trans_lt htT)
  have h1 := TauCeti.heatKernel_le_mul_heatKernel (E := ℝ) hτ
    (mul_le_mul_of_nonneg_left (by linarith) hν.le) x
  rw [Module.finrank_self, Nat.cast_one] at h1
  have hratio : (ν * T) / (ν * (T - t)) ≤ (ν * T) / (ν * (T - b)) :=
    div_le_div_of_nonneg_left hs1.le hs0 (mul_le_mul_of_nonneg_left (by linarith) hν.le)
  rw [backwardHeatKernel_def]
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hratio (by norm_num)) (TauCeti.heatKernel_pos hs1 x).le)

private lemma hasDerivAt_backwardHeatKernel_space {ν T t : ℝ} (hν : 0 < ν) (ht : t < T) (x : ℝ) :
    HasDerivAt (backwardHeatKernel ν T t)
      (-(x / (2 * (ν * (T - t)))) * backwardHeatKernel ν T t x) x := by
  set τ : ℝ := ν * (T - t)
  have hτ : 0 < τ := mul_pos hν (sub_pos.mpr ht)
  set c : ℝ := (4 * Real.pi * τ) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2)
  have hfun : backwardHeatKernel ν T t = fun y : ℝ ↦ c * Real.exp (-(y ^ 2) / (4 * τ)) := by
    funext y
    rw [backwardHeatKernel_def, TauCeti.heatKernel_apply, Real.norm_eq_abs, sq_abs]
  have hsq : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / (4 * τ)) (-(2 * x) / (4 * τ)) x := by
    simpa [pow_one] using (((hasDerivAt_id x).pow 2).neg).div_const (4 * τ)
  rw [hfun]
  refine (hsq.exp.const_mul c).congr_deriv ?_
  have hτne : τ ≠ 0 := hτ.ne'
  field_simp; ring

private lemma spaceDeriv_backwardHeatKernel_eq {ν T t : ℝ} (hν : 0 < ν) (ht : t < T) (x : ℝ) :
    spaceDeriv (backwardHeatKernel ν T) t x =
      -(x / (2 * (ν * (T - t)))) * backwardHeatKernel ν T t x := by
  rw [spaceDeriv_def, (hasDerivAt_backwardHeatKernel_space hν ht x).deriv]

private lemma integrable_mul_of_bdd_of_integrable {f k : ℝ → ℝ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ x, |f x| ≤ M)
    (hk : Integrable k volume) :
    Integrable (fun x ↦ f x * k x) volume := by
  refine (hk.norm.const_mul M).mono' (hf_meas.mul hk.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hf_bdd x) (abs_nonneg _)

private lemma integrable_spaceDeriv_backwardHeatKernel {ν T t : ℝ} (hν : 0 < ν) (ht : t < T) :
    Integrable (spaceDeriv (backwardHeatKernel ν T) t) := by
  have hτ : 0 < ν * (T - t) := mul_pos hν (sub_pos.mpr ht)
  have h1 := TauCeti.integrable_norm_rpow_mul_heatKernel (E := ℝ) hτ (α := 1) (by norm_num)
  have hcont : Continuous (spaceDeriv (backwardHeatKernel ν T) t) := by
    rw [show spaceDeriv (backwardHeatKernel ν T) t =
        fun x ↦ -(x / (2 * (ν * (T - t)))) * backwardHeatKernel ν T t x from
      funext (spaceDeriv_backwardHeatKernel_eq hν ht)]
    exact (continuous_id.div_const _).neg.mul (TauCeti.contDiff_heatKernel (k := ⊤) _).continuous
  refine (h1.const_mul (2 * (ν * (T - t)))⁻¹).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [spaceDeriv_backwardHeatKernel_eq hν ht x, Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
    abs_of_pos (by positivity : 0 < 2 * (ν * (T - t))),
    abs_of_pos (backwardHeatKernel_pos hν ht x), Real.rpow_one, Real.norm_eq_abs,
    backwardHeatKernel_def]
  exact le_of_eq (by ring)

private lemma integrable_spaceDeriv2_backwardHeatKernel {ν T t : ℝ} (hν : 0 < ν) (ht : t < T) :
    Integrable (spaceDeriv2 (backwardHeatKernel ν T) t) := by
  have hτ : 0 < ν * (T - t) := mul_pos hν (sub_pos.mpr ht)
  have hdom : Integrable (fun x : ℝ ↦
      (4 * (ν * (T - t)) ^ 2)⁻¹ * (‖x‖ ^ (2 : ℝ) * TauCeti.heatKernel (ν * (T - t)) x) +
        (2 * (ν * (T - t)))⁻¹ * TauCeti.heatKernel (ν * (T - t)) x) :=
    ((TauCeti.integrable_norm_rpow_mul_heatKernel (E := ℝ) hτ (by norm_num)).const_mul _).add
      ((TauCeti.integrable_heatKernel (E := ℝ) hτ).const_mul _)
  have hcont : Continuous (spaceDeriv2 (backwardHeatKernel ν T) t) := by
    rw [show spaceDeriv2 (backwardHeatKernel ν T) t =
        fun x ↦ (x ^ 2 / (4 * (ν * (T - t)) ^ 2) - 1 / (2 * (ν * (T - t)))) *
          backwardHeatKernel ν T t x from funext (backwardHeatKernel_spaceDeriv2_eq ν T t)]
    exact (((continuous_pow 2).div_const _).sub continuous_const).mul
      (TauCeti.contDiff_heatKernel (k := ⊤) _).continuous
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [backwardHeatKernel_spaceDeriv2_eq, Real.norm_eq_abs, abs_mul,
    abs_of_pos (backwardHeatKernel_pos hν ht x), backwardHeatKernel_def,
    show ‖x‖ ^ (2 : ℝ) = x ^ 2 by rw [Real.norm_eq_abs]; norm_cast; exact sq_abs x]
  have habs : |x ^ 2 / (4 * (ν * (T - t)) ^ 2) - 1 / (2 * (ν * (T - t)))| ≤
      x ^ 2 / (4 * (ν * (T - t)) ^ 2) + 1 / (2 * (ν * (T - t))) :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)])
  calc _ ≤ (x ^ 2 / (4 * (ν * (T - t)) ^ 2) + 1 / (2 * (ν * (T - t)))) *
        TauCeti.heatKernel (ν * (T - t)) x :=
      mul_le_mul_of_nonneg_right habs (TauCeti.heatKernel_pos hτ x).le
    _ = _ := by ring

private lemma integral_mul_spaceDeriv2_backwardHeatKernel {ν T t : ℝ} (hν : 0 < ν) (ht : t < T)
    {g : ℝ → ℝ → ℝ} (hu : Differentiable ℝ (g t)) (hu' : Differentiable ℝ (spaceDeriv g t))
    (hbdd : ∃ M, ∀ x, |g t x| ≤ M) (hbdd' : ∃ M, ∀ x, |spaceDeriv g t x| ≤ M)
    (hbdd'' : ∃ M, ∀ x, |spaceDeriv2 g t x| ≤ M) :
    ∫ x, g t x * spaceDeriv2 (backwardHeatKernel ν T) t x =
      ∫ x, spaceDeriv2 g t x * backwardHeatKernel ν T t x := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  obtain ⟨M₁, hM₁⟩ := hbdd'
  obtain ⟨M₂, hM₂⟩ := hbdd''
  set K : ℝ → ℝ := backwardHeatKernel ν T t
  set K' : ℝ → ℝ := spaceDeriv (backwardHeatKernel ν T) t
  set K'' : ℝ → ℝ := spaceDeriv2 (backwardHeatKernel ν T) t
  have hK_diff : ∀ x, HasDerivAt K (K' x) x := fun x ↦ by
    simpa only [K, K', spaceDeriv_backwardHeatKernel_eq hν ht x] using
      hasDerivAt_backwardHeatKernel_space hν ht x
  have hK'_diff : ∀ x, HasDerivAt K' (K'' x) x := fun x ↦ by
    have hsmooth : ContDiff ℝ 2 K := TauCeti.contDiff_heatKernel (k := 2) (ν * (T - t))
    have hdiff : DifferentiableAt ℝ (deriv K) x :=
      ((hsmooth.contDiffAt.fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt one_ne_zero
    rw [show K' = deriv K from spaceDeriv_eq_deriv (backwardHeatKernel ν T) t]
    simpa only [K'', spaceDeriv2_def] using hdiff.hasDerivAt
  have hK_int : Integrable K := integrable_backwardHeatKernel hν ht
  have hK'_int : Integrable K' := integrable_spaceDeriv_backwardHeatKernel hν ht
  have hK''_int : Integrable K'' := integrable_spaceDeriv2_backwardHeatKernel hν ht
  have hu_meas : AEStronglyMeasurable (g t) volume := hu.continuous.aestronglyMeasurable
  have hu'_meas : AEStronglyMeasurable (spaceDeriv g t) volume :=
    hu'.continuous.aestronglyMeasurable
  have hu''_meas : AEStronglyMeasurable (spaceDeriv2 g t) volume := by
    rw [spaceDeriv2_eq_deriv_deriv]; exact aestronglyMeasurable_deriv (deriv (g t)) volume
  have h1 : ∫ x, g t x * K'' x = -∫ x, spaceDeriv g t x * K' x :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ by simpa only [spaceDeriv_def] using (hu x).hasDerivAt) (fun x _ ↦ hK'_diff x)
      (integrable_mul_of_bdd_of_integrable hu_meas hM₀ hK''_int)
      (integrable_mul_of_bdd_of_integrable hu'_meas hM₁ hK'_int)
      (integrable_mul_of_bdd_of_integrable hu_meas hM₀ hK'_int)
  have h2 : ∫ x, spaceDeriv g t x * K' x = -∫ x, spaceDeriv2 g t x * K x :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ by
        simpa only [spaceDeriv2_def, ← spaceDeriv_eq_deriv g t] using (hu' x).hasDerivAt)
      (fun x _ ↦ hK_diff x)
      (integrable_mul_of_bdd_of_integrable hu'_meas hM₁ hK'_int)
      (integrable_mul_of_bdd_of_integrable hu''_meas hM₂ hK_int)
      (integrable_mul_of_bdd_of_integrable hu'_meas hM₁ hK_int)
  rw [h1, h2, neg_neg]

private lemma aestronglyMeasurable_timeDeriv_of_continuousOn {T : ℝ} {g : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry g) (Ico 0 T ×ˢ univ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    (hdiff : ∀ x, DifferentiableAt ℝ (fun s ↦ g s x) t₀) :
    AEStronglyMeasurable (timeDeriv g t₀) volume := by
  let δ : ℕ → ℝ := fun n ↦ (T - t₀) / (2 * (n + 1 : ℝ))
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by
    have : 0 < T - t₀ := sub_pos.mpr ht₀.2
    positivity
  have hδ_lt : ∀ n, t₀ + δ n < T := fun n ↦ by
    have h2 : δ n ≤ (T - t₀) / 2 := div_le_div_of_nonneg_left (sub_nonneg.mpr ht₀.2.le)
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [ht₀.2]
  have hδ_tendsto : Tendsto δ atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hδ_pos n).ne'⟩
    have h2 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [δ] using tendsto_const_nhds.div_atTop h2
  have hmeas : ∀ n, AEStronglyMeasurable (fun x ↦ (δ n)⁻¹ * (g (t₀ + δ n) x - g t₀ x)) volume :=
    fun n ↦ (continuous_const.mul ((continuous_slice hcont ⟨by linarith [ht₀.1, hδ_pos n],
      hδ_lt n⟩).sub (continuous_slice hcont ⟨ht₀.1.le, ht₀.2⟩))).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas (ae_of_all _ fun x ↦ ?_)
  simpa only [Function.comp_def, timeDeriv_def, smul_eq_mul] using
    (hasDerivAt_iff_tendsto_slope_zero.mp (hdiff x).hasDerivAt).comp hδ_tendsto

private lemma continuousOn_backwardHeatKernel_weightedMean {ν T T₁ : ℝ} (hν : 0 < ν)
    (hT₁ : T₁ ∈ Ioo 0 T) {g : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry g) (Ico 0 T ×ˢ univ))
    (hbdd : ∃ M, ∀ t ∈ Icc 0 T₁, ∀ x, |g t x| ≤ M) :
    ContinuousOn (fun t ↦ ∫ x, g t x * backwardHeatKernel ν T t x) (Icc 0 T₁) := by
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (abs_nonneg (g 0 0)).trans (hM 0 ⟨le_rfl, hT₁.1.le⟩ 0)
  have hs1 : 0 < ν * T := mul_pos hν (hT₁.1.trans hT₁.2)
  let C : ℝ := M * ((ν * T) / (ν * (T - T₁))) ^ ((1 : ℝ) / 2)
  refine continuousOn_of_dominated (bound := fun x : ℝ ↦ C * TauCeti.heatKernel (ν * T) x)
    (fun t ht ↦ ((continuous_slice hcont ⟨ht.1, ht.2.trans_lt hT₁.2⟩).mul
      (TauCeti.contDiff_heatKernel (k := ⊤) _).continuous).aestronglyMeasurable)
    (fun t ht ↦ ae_of_all _ fun x ↦ by
      have htT : t < T := ht.2.trans_lt hT₁.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (backwardHeatKernel_pos hν htT x)]
      calc |g t x| * backwardHeatKernel ν T t x
          ≤ M * (((ν * T) / (ν * (T - T₁))) ^ ((1 : ℝ) / 2) * TauCeti.heatKernel (ν * T) x) :=
            mul_le_mul (hM t ht x) (backwardHeatKernel_le_mul_fujitaKernel hν ht.1 ht.2 hT₁.2 x)
              (backwardHeatKernel_pos hν htT x).le hM0
        _ = C * TauCeti.heatKernel (ν * T) x := by ring)
    ((TauCeti.integrable_heatKernel (E := ℝ) hs1).const_mul C)
    (ae_of_all _ fun x ↦
      (hcont.comp (continuousOn_id.prodMk continuousOn_const) fun t (ht : t ∈ Icc 0 T₁) ↦
        ⟨⟨ht.1, ht.2.trans_lt hT₁.2⟩, mem_univ x⟩).mul
      (fun t ht ↦ (hasDerivAt_backwardHeatKernel_time hν (ht.2.trans_lt hT₁.2) x).continuousAt
        |>.continuousWithinAt))

private lemma hasDerivAt_backwardHeatKernel_weightedMean {ν T : ℝ} (hν : 0 < ν) {g : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry g) (Ico 0 T ×ˢ univ))
    (hdiff_t : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ g s x) t)
    (hdiff_x : ∀ t ∈ Ioo 0 T, Differentiable ℝ (g t))
    (hdiff_xx : ∀ t ∈ Ioo 0 T, Differentiable ℝ (spaceDeriv g t))
    (hbdd : ∀ T₁ ∈ Ioo 0 T, ∃ M, ∀ t ∈ Icc 0 T₁, ∀ x, |g t x| ≤ M)
    (hbdd_t : ∀ a b, 0 < a → a ≤ b → b < T → ∃ M, ∀ t ∈ Icc a b, ∀ x, |timeDeriv g t x| ≤ M)
    (hbdd_x : ∀ t ∈ Ioo 0 T, ∃ M, ∀ x, |spaceDeriv g t x| ≤ M)
    (hbdd_xx : ∀ t ∈ Ioo 0 T, ∃ M, ∀ x, |spaceDeriv2 g t x| ≤ M)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) :
    Integrable (fun x ↦ (timeDeriv g t₀ x - ν * spaceDeriv2 g t₀ x) *
        backwardHeatKernel ν T t₀ x) ∧
      HasDerivAt (fun t ↦ ∫ x, g t x * backwardHeatKernel ν T t x)
        (∫ x, (timeDeriv g t₀ x - ν * spaceDeriv2 g t₀ x) * backwardHeatKernel ν T t₀ x) t₀ := by
  let a : ℝ := t₀ / 2
  let b : ℝ := (t₀ + T) / 2
  have ha_pos : 0 < a := by simp only [a]; linarith [ht₀.1]
  have hab : a ≤ b := by simp only [a, b]; linarith [ht₀.1, ht₀.2]
  have hb_lt : b < T := by simp only [b]; linarith [ht₀.2]
  have ht₀_mem : t₀ ∈ Ioo a b := ⟨by simp only [a]; linarith [ht₀.1],
    by simp only [b]; linarith [ht₀.2]⟩
  have hs_nhds : Ioo a b ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀_mem
  obtain ⟨M, hM⟩ := hbdd b ⟨ha_pos.trans_le hab, hb_lt⟩
  obtain ⟨Mt, hMt⟩ := hbdd_t a b ha_pos hab hb_lt
  have hM0 : 0 ≤ M := (abs_nonneg (g 0 0)).trans (hM 0 ⟨le_rfl, (ha_pos.trans_le hab).le⟩ 0)
  have hMt0 : 0 ≤ Mt := (abs_nonneg (timeDeriv g a 0)).trans (hMt a ⟨le_rfl, hab⟩ 0)
  have hs0 : 0 < ν * (T - b) := mul_pos hν (sub_pos.mpr hb_lt)
  have hs1 : 0 < ν * T := mul_pos hν (ht₀.1.trans ht₀.2)
  let C_K : ℝ := ((ν * T) / (ν * (T - b))) ^ ((1 : ℝ) / 2)
  let bound : ℝ → ℝ := fun x ↦
    (Mt * C_K + M * ν * C_K / (2 * (ν * (T - b)))) * TauCeti.heatKernel (ν * T) x +
      (M * ν * C_K / (4 * (ν * (T - b)) ^ 2)) * (‖x‖ ^ (2 : ℝ) * TauCeti.heatKernel (ν * T) x)
  let F : ℝ → ℝ → ℝ := fun t x ↦ g t x * backwardHeatKernel ν T t x
  let F' : ℝ → ℝ → ℝ := fun t x ↦
    timeDeriv g t x * backwardHeatKernel ν T t x +
      g t x * (-(ν * spaceDeriv2 (backwardHeatKernel ν T) t x))
  have hgt₀_meas : AEStronglyMeasurable (g t₀) volume :=
    (continuous_slice hcont ⟨ht₀.1.le, ht₀.2⟩).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, ∀ t ∈ Ioo a b, ‖F' t x‖ ≤ bound x := by
    refine ae_of_all _ fun x t ht ↦ ?_
    have ht_0b : t ∈ Icc 0 b := ⟨(ha_pos.trans ht.1).le, ht.2.le⟩
    have htT : t < T := ht.2.trans hb_lt
    have hK_le := backwardHeatKernel_le_mul_fujitaKernel hν ht_0b.1 ht.2.le hb_lt x
    have hKxx_abs : |spaceDeriv2 (backwardHeatKernel ν T) t x| ≤
        (x ^ 2 / (4 * (ν * (T - b)) ^ 2) + 1 / (2 * (ν * (T - b)))) *
          backwardHeatKernel ν T t x := by
      rw [backwardHeatKernel_spaceDeriv2_eq, abs_mul,
        abs_of_pos (backwardHeatKernel_pos hν htT x)]
      refine mul_le_mul_of_nonneg_right ?_ (backwardHeatKernel_pos hν htT x).le
      have hτ : 0 < ν * (T - t) := mul_pos hν (sub_pos.mpr htT)
      have hτ_ge : ν * (T - b) ≤ ν * (T - t) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.2]) hν.le
      calc |x ^ 2 / (4 * (ν * (T - t)) ^ 2) - 1 / (2 * (ν * (T - t)))|
          ≤ x ^ 2 / (4 * (ν * (T - t)) ^ 2) + 1 / (2 * (ν * (T - t))) :=
            (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)])
        _ ≤ x ^ 2 / (4 * (ν * (T - b)) ^ 2) + 1 / (2 * (ν * (T - b))) := by gcongr
    have hsq : ‖x‖ ^ (2 : ℝ) = x ^ 2 := by
      rw [Real.norm_eq_abs]; norm_cast; exact sq_abs x
    have hterm1 : |timeDeriv g t x * backwardHeatKernel ν T t x| ≤
        Mt * (C_K * TauCeti.heatKernel (ν * T) x) := by
      rw [abs_mul, abs_of_pos (backwardHeatKernel_pos hν htT x)]
      exact mul_le_mul (hMt t ⟨ht.1.le, ht.2.le⟩ x) hK_le
        (backwardHeatKernel_pos hν htT x).le hMt0
    have hterm2 : |g t x * (-(ν * spaceDeriv2 (backwardHeatKernel ν T) t x))| ≤
        M * (ν * ((x ^ 2 / (4 * (ν * (T - b)) ^ 2) + 1 / (2 * (ν * (T - b)))) *
          (C_K * TauCeti.heatKernel (ν * T) x))) := by
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos hν]
      exact mul_le_mul (hM t ht_0b x) (mul_le_mul_of_nonneg_left
        (hKxx_abs.trans (mul_le_mul_of_nonneg_left hK_le (by positivity))) hν.le)
        (by positivity) hM0
    rw [Real.norm_eq_abs]
    calc |F' t x|
        ≤ |timeDeriv g t x * backwardHeatKernel ν T t x| +
            |g t x * (-(ν * spaceDeriv2 (backwardHeatKernel ν T) t x))| := abs_add_le _ _
      _ ≤ _ := add_le_add hterm1 hterm2
      _ = bound x := by simp only [bound, hsq]; ring
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume := by
    filter_upwards [hs_nhds] with t ht
    exact ((continuous_slice hcont ⟨(ha_pos.trans ht.1).le, ht.2.trans hb_lt⟩).mul
      (TauCeti.contDiff_heatKernel (k := ⊤) _).continuous).aestronglyMeasurable
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hs_nhds
    hF_meas
    (integrable_mul_of_bdd_of_integrable hgt₀_meas
      (fun x ↦ hM t₀ ⟨ht₀.1.le, ht₀_mem.2.le⟩ x) (integrable_backwardHeatKernel hν ht₀.2))
    (((aestronglyMeasurable_timeDeriv_of_continuousOn hcont ht₀ (hdiff_t t₀ ht₀)).mul
      (TauCeti.contDiff_heatKernel (k := ⊤) _).continuous.aestronglyMeasurable).add
      (hgt₀_meas.mul ((integrable_spaceDeriv2_backwardHeatKernel hν
        ht₀.2).aestronglyMeasurable.const_mul ν).neg))
    h_bound
    (((TauCeti.integrable_heatKernel (E := ℝ) hs1).const_mul _).add
      ((TauCeti.integrable_norm_rpow_mul_heatKernel (E := ℝ) hs1 (by norm_num)).const_mul _))
    (ae_of_all _ fun x t ht ↦ by
      have ht_mem : t ∈ Ioo 0 T := ⟨ha_pos.trans ht.1, ht.2.trans hb_lt⟩
      simpa only [F, F', timeDeriv_def] using
        ((hdiff_t t ht_mem x).hasDerivAt).fun_mul
          (hasDerivAt_backwardHeatKernel_time hν ht_mem.2 x))).2
  have hint1 : Integrable (fun x ↦ timeDeriv g t₀ x * backwardHeatKernel ν T t₀ x) volume :=
    integrable_mul_of_bdd_of_integrable
      (aestronglyMeasurable_timeDeriv_of_continuousOn hcont ht₀ (hdiff_t t₀ ht₀))
      (fun x ↦ hMt t₀ ⟨ht₀_mem.1.le, ht₀_mem.2.le⟩ x)
      (integrable_backwardHeatKernel hν ht₀.2)
  have hint2 : Integrable (fun x ↦ g t₀ x * spaceDeriv2 (backwardHeatKernel ν T) t₀ x) volume :=
    integrable_mul_of_bdd_of_integrable hgt₀_meas (fun x ↦ hM t₀ ⟨ht₀.1.le, ht₀_mem.2.le⟩ x)
      (integrable_spaceDeriv2_backwardHeatKernel hν ht₀.2)
  obtain ⟨M₂, hM₂⟩ := hbdd_xx t₀ ht₀
  have hint3 : Integrable (fun x ↦ spaceDeriv2 g t₀ x * backwardHeatKernel ν T t₀ x) volume :=
    integrable_mul_of_bdd_of_integrable
      (by rw [spaceDeriv2_eq_deriv_deriv]; exact aestronglyMeasurable_deriv (deriv (g t₀)) volume)
      hM₂ (integrable_backwardHeatKernel hν ht₀.2)
  have hibp := integral_mul_spaceDeriv2_backwardHeatKernel hν ht₀.2 (hdiff_x t₀ ht₀)
    (hdiff_xx t₀ ht₀) ⟨M, fun x ↦ hM t₀ ⟨ht₀.1.le, ht₀_mem.2.le⟩ x⟩ (hbdd_x t₀ ht₀) ⟨M₂, hM₂⟩
  refine ⟨?_, hderiv.congr_deriv ?_⟩
  · have hfun : (fun x ↦ (timeDeriv g t₀ x - ν * spaceDeriv2 g t₀ x) *
        backwardHeatKernel ν T t₀ x) =
        fun x ↦ timeDeriv g t₀ x * backwardHeatKernel ν T t₀ x -
          ν * (spaceDeriv2 g t₀ x * backwardHeatKernel ν T t₀ x) := funext fun x ↦ by ring
    rw [hfun]
    exact hint1.sub (hint3.const_mul ν)
  · have hfun : F' t₀ = fun x ↦
        timeDeriv g t₀ x * backwardHeatKernel ν T t₀ x -
          ν * (g t₀ x * spaceDeriv2 (backwardHeatKernel ν T) t₀ x) :=
      funext fun x ↦ by simp only [F']; ring
    rw [hfun, integral_sub hint1 (hint2.const_mul ν), integral_const_mul, hibp,
      ← integral_const_mul, ← integral_sub hint1 (hint3.const_mul ν)]
    congr 1; funext x; ring

private lemma sq_integral_mul_le_integral_sq_mul {f K : ℝ → ℝ}
    (hK_nonneg : ∀ x, 0 ≤ K x) (hK_int : Integrable K) (hK_one : ∫ x, K x = 1)
    (hfK : Integrable (fun x ↦ f x * K x)) (hf2K : Integrable (fun x ↦ f x ^ 2 * K x)) :
    (∫ x, f x * K x) ^ 2 ≤ ∫ x, f x ^ 2 * K x := by
  set y : ℝ := ∫ x, f x * K x
  have hnonneg : 0 ≤ ∫ x, (f x - y) ^ 2 * K x :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hK_nonneg x)
  have hexp : (fun x ↦ (f x - y) ^ 2 * K x) =
      fun x ↦ (f x ^ 2 * K x - 2 * y * (f x * K x)) + y ^ 2 * K x :=
    funext fun x ↦ by ring
  have hsub : Integrable (fun x ↦ f x ^ 2 * K x - 2 * y * (f x * K x)) :=
    hf2K.sub (hfK.const_mul (2 * y))
  rw [hexp, integral_add hsub (hK_int.const_mul (y ^ 2)),
    integral_sub hf2K (hfK.const_mul (2 * y)), integral_const_mul, integral_const_mul,
    hK_one] at hnonneg
  linarith

/-- **Backward-heat-kernel Riccati bound**: Along a classical Fujita supersolution on `[0, T)`
with positive initial weighted mean `Y(0) = \int g(0, x) K_T(x)\,dx > 0`, the weighted mean
`Y(t) = \int g(t, x) K(t, x)\,dx` stays strictly positive on every compact subinterval
`[0, T₁] \subset [0, T)` and satisfies `Y(t)^{-1} \le Y(0)^{-1} - t`. -/
theorem inv_backwardHeatKernel_weightedMean_le {ν T T₁ : ℝ} (hν : 0 < ν) (hT₁ : T₁ ∈ Ioo 0 T)
    {g : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry g) (Ico 0 T ×ˢ univ))
    (hdiff_t : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ g s x) t)
    (hdiff_x : ∀ t ∈ Ioo 0 T, Differentiable ℝ (g t))
    (hdiff_xx : ∀ t ∈ Ioo 0 T, Differentiable ℝ (spaceDeriv g t))
    (hbdd : ∀ T' ∈ Ioo 0 T, ∃ M, ∀ t ∈ Icc 0 T', ∀ x, |g t x| ≤ M)
    (hbdd_t : ∀ a b, 0 < a → a ≤ b → b < T → ∃ M, ∀ t ∈ Icc a b, ∀ x, |timeDeriv g t x| ≤ M)
    (hbdd_x : ∀ t ∈ Ioo 0 T, ∃ M, ∀ x, |spaceDeriv g t x| ≤ M)
    (hbdd_xx : ∀ t ∈ Ioo 0 T, ∃ M, ∀ x, |spaceDeriv2 g t x| ≤ M)
    (hsuper : IsFujitaSupersolution ν (Ioo 0 T) g)
    (hY0 : 0 < ∫ x, g 0 x * fujitaKernel ν T x) :
    ∀ t ∈ Icc 0 T₁,
      0 < ∫ x, g t x * backwardHeatKernel ν T t x ∧
      (∫ x, g t x * backwardHeatKernel ν T t x)⁻¹ ≤
        (∫ x, g 0 x * fujitaKernel ν T x)⁻¹ - t := by
  let Y : ℝ → ℝ := fun t ↦ ∫ x, g t x * backwardHeatKernel ν T t x
  have hY_cont : ContinuousOn Y (Icc 0 T₁) :=
    continuousOn_backwardHeatKernel_weightedMean hν hT₁ hcont (hbdd T₁ hT₁)
  obtain ⟨M, hM⟩ := hbdd T₁ hT₁
  have hY_info : ∀ t ∈ Ioo 0 T₁,
      Integrable (fun x ↦ (timeDeriv g t x - ν * spaceDeriv2 g t x) *
          backwardHeatKernel ν T t x) ∧
        HasDerivAt Y
          (∫ x, (timeDeriv g t x - ν * spaceDeriv2 g t x) * backwardHeatKernel ν T t x) t :=
    fun t ht ↦ hasDerivAt_backwardHeatKernel_weightedMean hν hcont hdiff_t hdiff_x hdiff_xx
      hbdd hbdd_t hbdd_x hbdd_xx ⟨ht.1, ht.2.trans hT₁.2⟩
  have hY_riccati : ∀ t ∈ Ioo 0 T₁, Y t ^ 2 ≤ deriv Y t := by
    intro t ht
    have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hT₁.2⟩
    have hK_int := integrable_backwardHeatKernel hν htT.2
    have hgt_meas : AEStronglyMeasurable (g t) volume :=
      (continuous_slice hcont ⟨htT.1.le, htT.2⟩).aestronglyMeasurable
    have hfg : Integrable (fun x ↦ g t x * backwardHeatKernel ν T t x) :=
      integrable_mul_of_bdd_of_integrable hgt_meas (fun x ↦ hM t ⟨ht.1.le, ht.2.le⟩ x) hK_int
    have hfg2 : Integrable (fun x ↦ g t x ^ 2 * backwardHeatKernel ν T t x) :=
      integrable_mul_of_bdd_of_integrable (hgt_meas.pow 2) (fun x ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM t ⟨ht.1.le, ht.2.le⟩ x) 2) hK_int
    have hjensen := sq_integral_mul_le_integral_sq_mul
      (fun x ↦ (backwardHeatKernel_pos hν htT.2 x).le) hK_int
      (integral_backwardHeatKernel_eq_one hν htT.2) hfg hfg2
    have hmono : ∫ x, g t x ^ 2 * backwardHeatKernel ν T t x ≤
        ∫ x, (timeDeriv g t x - ν * spaceDeriv2 g t x) * backwardHeatKernel ν T t x :=
      integral_mono hfg2 (hY_info t ht).1 fun x ↦
        mul_le_mul_of_nonneg_right (hsuper t htT x) (backwardHeatKernel_pos hν htT.2 x).le
    rw [(hY_info t ht).2.deriv]
    exact hjensen.trans hmono
  have hY_mono : MonotoneOn Y (Icc 0 T₁) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T₁) hY_cont
      (by
        rw [interior_Icc]
        exact fun t ht ↦ (hY_info t ht).2.differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; exact fun t ht ↦ (sq_nonneg (Y t)).trans (hY_riccati t ht))
  have hY_zero : Y 0 = ∫ x, g 0 x * fujitaKernel ν T x := by
    simp only [Y, backwardHeatKernel_zero]
  have hY_pos : ∀ t ∈ Icc 0 T₁, 0 < Y t := fun t ht ↦
    hY0.trans_le (hY_zero ▸ hY_mono ⟨le_rfl, hT₁.1.le⟩ ht ht.1)
  let Z : ℝ → ℝ := fun t ↦ -(Y t)⁻¹ - t
  have hZ_cont : ContinuousOn Z (Icc 0 T₁) :=
    ((hY_cont.inv₀ fun t ht ↦ (hY_pos t ht).ne').neg).sub continuousOn_id
  have hZ_deriv : ∀ t ∈ Ioo 0 T₁, HasDerivAt Z (deriv Y t / Y t ^ 2 - 1) t := by
    intro t ht
    have hYt : HasDerivAt Y (deriv Y t) t := (hY_info t ht).2.differentiableAt.hasDerivAt
    have hinv : HasDerivAt (fun s ↦ -(Y s)⁻¹) (deriv Y t / Y t ^ 2) t := by
      refine ((hYt.inv (hY_pos t ⟨ht.1.le, ht.2.le⟩).ne').neg).congr_deriv ?_
      ring
    exact hinv.sub (hasDerivAt_id t)
  have hZ_mono : MonotoneOn Z (Icc 0 T₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T₁) hZ_cont
      (by
        rw [interior_Icc]
        exact fun t ht ↦ (hZ_deriv t ht).differentiableAt.differentiableWithinAt)
      ?_
    rw [interior_Icc]
    intro t ht
    rw [(hZ_deriv t ht).deriv, sub_nonneg,
      one_le_div (sq_pos_of_pos (hY_pos t ⟨ht.1.le, ht.2.le⟩))]
    exact hY_riccati t ht
  intro t ht
  refine ⟨hY_pos t ht, ?_⟩
  have hZ_le : Z 0 ≤ Z t := hZ_mono ⟨le_rfl, hT₁.1.le⟩ ht ht.1
  dsimp only [Z] at hZ_le
  rw [hY_zero] at hZ_le
  linarith

/-- **Fujita supersolution blowup criterion**: If `\nu > 0`, `T > 0`, and
`T \int g(0, x) K_T(x)\,dx > 1`, then no classical Fujita supersolution `g` bounded on compact
subintervals of `[0, T)` (with derivatives bounded on compact subsets of `(0, T)`) can exist on
`[0, T)`. -/
theorem fujita_supersolution_blowup_before {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {g : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry g) (Ico 0 T ×ˢ univ))
    (hdiff_t : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ g s x) t)
    (hdiff_x : ∀ t ∈ Ioo 0 T, Differentiable ℝ (g t))
    (hdiff_xx : ∀ t ∈ Ioo 0 T, Differentiable ℝ (spaceDeriv g t))
    (hbdd : ∀ T₁ ∈ Ioo 0 T, ∃ M, ∀ t ∈ Icc 0 T₁, ∀ x, |g t x| ≤ M)
    (hbdd_t : ∀ a b, 0 < a → a ≤ b → b < T → ∃ M, ∀ t ∈ Icc a b, ∀ x, |timeDeriv g t x| ≤ M)
    (hbdd_x : ∀ t ∈ Ioo 0 T, ∃ M, ∀ x, |spaceDeriv g t x| ≤ M)
    (hbdd_xx : ∀ t ∈ Ioo 0 T, ∃ M, ∀ x, |spaceDeriv2 g t x| ≤ M)
    (hsuper : IsFujitaSupersolution ν (Ioo 0 T) g)
    (hcrit : 1 < T * ∫ x, g 0 x * fujitaKernel ν T x) : False := by
  set Y₀ : ℝ := ∫ x, g 0 x * fujitaKernel ν T x
  have hY₀_pos : 0 < Y₀ := by nlinarith
  have hinv_lt : Y₀⁻¹ < T := by
    rw [inv_lt_iff_one_lt_mul₀ hY₀_pos]; linarith
  let T₁ : ℝ := (Y₀⁻¹ + T) / 2
  have hT₁ : T₁ ∈ Ioo 0 T := ⟨by simp only [T₁]; linarith [inv_pos.mpr hY₀_pos, hinv_lt],
    by simp only [T₁]; linarith [hinv_lt]⟩
  obtain ⟨hpos, hle⟩ := inv_backwardHeatKernel_weightedMean_le hν hT₁ hcont hdiff_t hdiff_x
    hdiff_xx hbdd hbdd_t hbdd_x hbdd_xx hsuper hY₀_pos T₁ ⟨hT₁.1.le, le_rfl⟩
  have hinv_pos : 0 < (∫ x, g T₁ x * backwardHeatKernel ν T T₁ x)⁻¹ := inv_pos.mpr hpos
  have hneg : Y₀⁻¹ - T₁ < 0 := by simp only [T₁]; linarith [hinv_lt]
  linarith

/-- **Fujita blowup criterion for classical solutions**: If `\nu > 0`, `T > 0`, and
`T \int g(0, x) K_T(x)\,dx > 1`, then no classical solution `g` of the Fujita equation
`g_t = \nu g_{xx} + g^2` can exist on `[0, T)`. -/
theorem fujita_no_classical_solution_on_Ico {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {g : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry g) (Ico 0 T ×ˢ univ))
    (hdiff_t : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ g s x) t)
    (hdiff_x : ∀ t ∈ Ioo 0 T, Differentiable ℝ (g t))
    (hdiff_xx : ∀ t ∈ Ioo 0 T, Differentiable ℝ (spaceDeriv g t))
    (hbdd : ∀ T₁ ∈ Ioo 0 T, ∃ M, ∀ t ∈ Icc 0 T₁, ∀ x, |g t x| ≤ M)
    (hbdd_t : ∀ a b, 0 < a → a ≤ b → b < T → ∃ M, ∀ t ∈ Icc a b, ∀ x, |timeDeriv g t x| ≤ M)
    (hbdd_x : ∀ t ∈ Ioo 0 T, ∃ M, ∀ x, |spaceDeriv g t x| ≤ M)
    (hbdd_xx : ∀ t ∈ Ioo 0 T, ∃ M, ∀ x, |spaceDeriv2 g t x| ≤ M)
    (hsol : IsFujitaSolution ν (Ioo 0 T) g)
    (hcrit : 1 < T * ∫ x, g 0 x * fujitaKernel ν T x) : False :=
  fujita_supersolution_blowup_before hν hT hcont hdiff_t hdiff_x hdiff_xx hbdd hbdd_t hbdd_x
    hbdd_xx hsol.isFujitaSupersolution hcrit

/-- **Large-time heat-kernel asymptotics**: For `\nu > 0` and `g_0 \in L^1(\mathbb{R})`,
`\sqrt{T} \int g_0(x) K_T(x)\,dx \to (\int g_0) / \sqrt{4 \pi \nu}` as `T \to \infty`. -/
theorem tendsto_sqrt_mul_integral_fujitaKernel {ν : ℝ} (hν : 0 < ν) {g₀ : ℝ → ℝ}
    (hg₀ : Integrable g₀) :
    Tendsto (fun T ↦ Real.sqrt T * ∫ x, g₀ x * fujitaKernel ν T x) atTop
      (𝓝 ((∫ x, g₀ x) / Real.sqrt (4 * Real.pi * ν))) := by
  let c : ℝ := (Real.sqrt (4 * Real.pi * ν))⁻¹
  have hc_pos : 0 < c := by positivity
  let F : ℝ → ℝ → ℝ := fun T x ↦ g₀ x * c * Real.exp (-(x ^ 2) / (4 * ν * T))
  have hF_lim : Tendsto (fun T ↦ ∫ x, F T x) atTop (𝓝 (∫ x, g₀ x * c)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g₀ x‖ * c) ?_ ?_
      (hg₀.norm.mul_const c) ?_
    · refine Eventually.of_forall fun T ↦ ?_
      have hexp : Continuous fun x : ℝ ↦ Real.exp (-(x ^ 2) / (4 * ν * T)) :=
        Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _)
      exact (hg₀.aestronglyMeasurable.mul_const c).mul hexp.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      refine ae_of_all _ fun x ↦ ?_
      have hexp_le : Real.exp (-(x ^ 2) / (4 * ν * T)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
          (by positivity))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hc_pos,
        abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      exact mul_le_of_le_one_right (by positivity) hexp_le
    · refine ae_of_all _ fun x ↦ ?_
      have harg : Tendsto (fun T : ℝ ↦ -(x ^ 2) / (4 * ν * T)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity) tendsto_id)
      simpa only [F, Function.comp_def, Real.exp_zero, mul_one] using
        (Real.continuous_exp.tendsto 0 |>.comp harg).const_mul (g₀ x * c)
  rw [integral_mul_const, ← div_eq_mul_inv] at hF_lim
  refine hF_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [← integral_const_mul]
  congr 1; funext x
  rw [fujitaKernel_eq hν hT x, Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi * ν), mul_inv]
  have hsqT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  simp only [F, c]
  field_simp

/-- **Existence of an admissible blowup time**: For `\nu > 0` and any integrable initial datum
`g_0` with `\int g_0 > 0`, there exists `T > 0` satisfying `T \int g_0 K_T > 1`. -/
theorem exists_fujita_blowup_time {ν : ℝ} (hν : 0 < ν) {g₀ : ℝ → ℝ}
    (hg₀ : Integrable g₀) (hpos : 0 < ∫ x, g₀ x) :
    ∃ T > 0, 1 < T * ∫ x, g₀ x * fujitaKernel ν T x := by
  let L : ℝ := (∫ x, g₀ x) / Real.sqrt (4 * Real.pi * ν)
  have hL : 0 < L := div_pos hpos (Real.sqrt_pos.mpr (by positivity))
  have h1 : ∀ᶠ T in atTop, L / 2 < Real.sqrt T * ∫ x, g₀ x * fujitaKernel ν T x :=
    (tendsto_sqrt_mul_integral_fujitaKernel hν hg₀).eventually (Ioi_mem_nhds (by linarith))
  have h2 : ∀ᶠ T in atTop, 2 / L < Real.sqrt T :=
    Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop (2 / L))
  obtain ⟨T, ⟨hT1, hT2⟩, hT0⟩ := (h1.and h2 |>.and (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨T, hT0, ?_⟩
  have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
  have hmul : (2 / L) * (L / 2) <
      Real.sqrt T * (Real.sqrt T * ∫ x, g₀ x * fujitaKernel ν T x) :=
    mul_lt_mul'' hT2 hT1 (by positivity) (by linarith)
  have hcancel : (2 / L) * (L / 2) = 1 := by field_simp
  have hrew : Real.sqrt T * (Real.sqrt T * ∫ x, g₀ x * fujitaKernel ν T x) =
      T * ∫ x, g₀ x * fujitaKernel ν T x := by rw [← mul_assoc, hsq]
  linarith

/-- Convenience form of `exists_fujita_blowup_time` for continuous, integrable, nonnegative,
nonzero initial data `g_0`. -/
theorem exists_fujita_blowup_time_of_continuous_nonzero {ν : ℝ} (hν : 0 < ν) {g₀ : ℝ → ℝ}
    (hcont : Continuous g₀) (hg₀ : Integrable g₀) (hnonneg : ∀ x, 0 ≤ g₀ x)
    (hne : ∃ x, g₀ x ≠ 0) :
    ∃ T > 0, 1 < T * ∫ x, g₀ x * fujitaKernel ν T x := by
  have hpos : 0 < ∫ x, g₀ x := by
    rw [integral_pos_iff_support_of_nonneg hnonneg hg₀]
    exact (isOpen_ne.preimage hcont).measure_pos volume hne
  exact exists_fujita_blowup_time hν hg₀ hpos

end BlowupCriterion

section ExplicitUpperBound

/-- **Explicit upper bound on the Fujita blowup time**: Let `\nu > 0` and let
`g_0 \in L^1(\mathbb{R})` be nonnegative with positive localized mass
`M_R = \int_{-R}^R g_0(x)\,dx > 0`. Then every
`T > \max\{R^2 / (4 \nu), 4 \pi e^2 \nu / M_R^2\}` is strictly positive and satisfies the Fujita
blowup criterion `T \int g_0 K_T > 1`. -/
theorem fujita_criterion_of_explicit_upper {ν R T : ℝ} (hν : 0 < ν) {g₀ : ℝ → ℝ}
    (hg₀ : Integrable g₀) (hnonneg : ∀ x, 0 ≤ g₀ x)
    (hMR : 0 < ∫ x in Icc (-R) R, g₀ x)
    (hT_gt : max (R ^ 2 / (4 * ν))
        (4 * Real.pi * Real.exp 1 ^ 2 * ν / (∫ x in Icc (-R) R, g₀ x) ^ 2) < T) :
    0 < T ∧ 1 < T * ∫ x, g₀ x * fujitaKernel ν T x := by
  set M_R : ℝ := ∫ x in Icc (-R) R, g₀ x
  have hT1 : R ^ 2 / (4 * ν) < T := (le_max_left _ _).trans_lt hT_gt
  have hT2 : 4 * Real.pi * Real.exp 1 ^ 2 * ν / M_R ^ 2 < T := (le_max_right _ _).trans_lt hT_gt
  have hT : 0 < T := (by positivity : 0 < 4 * Real.pi * Real.exp 1 ^ 2 * ν / M_R ^ 2).trans hT2
  refine ⟨hT, ?_⟩
  have hK_int : Integrable (fun x ↦ g₀ x * fujitaKernel ν T x) := by
    have hbdd : ∀ x, |fujitaKernel ν T x| ≤ (4 * Real.pi * (ν * T)) ^ (-(1 : ℝ) / 2) := fun x ↦ by
      rw [abs_of_pos (fujitaKernel_pos hν hT x), fujitaKernel_def]
      simpa [Module.finrank_self] using TauCeti.heatKernel_le (E := ℝ) (mul_pos hν hT) x
    simpa only [mul_comm, fujitaKernel_def] using integrable_mul_of_bdd_of_integrable
      (TauCeti.contDiff_heatKernel (k := ⊤) (ν * T)).continuous.aestronglyMeasurable hbdd hg₀
  have hlower_pt : ∀ x ∈ Icc (-R) R,
      g₀ x * ((Real.sqrt (4 * Real.pi * ν * T))⁻¹ * Real.exp (-1)) ≤
        g₀ x * fujitaKernel ν T x := by
    intro x hx
    refine mul_le_mul_of_nonneg_left ?_ (hnonneg x)
    rw [fujitaKernel_eq hν hT x]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hx2 : x ^ 2 ≤ R ^ 2 := by
      have habs : |x| ≤ R := abs_le.mpr hx
      nlinarith [sq_abs x, abs_nonneg x]
    have hR2 : R ^ 2 ≤ 4 * ν * T := by
      linarith [(div_lt_iff₀ (by positivity : 0 < 4 * ν)).mp hT1]
    have hdiv : x ^ 2 / (4 * ν * T) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    rw [neg_div]; linarith
  have hset_le : M_R * ((Real.sqrt (4 * Real.pi * ν * T))⁻¹ * Real.exp (-1)) ≤
      ∫ x in Icc (-R) R, g₀ x * fujitaKernel ν T x := by
    rw [← integral_mul_const]
    exact setIntegral_mono_on (hg₀.integrableOn.mul_const _) hK_int.integrableOn
      measurableSet_Icc hlower_pt
  have hfull_le : ∫ x in Icc (-R) R, g₀ x * fujitaKernel ν T x ≤
      ∫ x, g₀ x * fujitaKernel ν T x :=
    setIntegral_le_integral hK_int
      (ae_of_all _ fun x ↦ mul_nonneg (hnonneg x) (fujitaKernel_pos hν hT x).le)
  have hlhs_gt : 1 < T * (M_R * ((Real.sqrt (4 * Real.pi * ν * T))⁻¹ * Real.exp (-1))) := by
    have hsq_lt : (Real.exp 1 * Real.sqrt (4 * Real.pi * ν)) ^ 2 < (M_R * Real.sqrt T) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hT.le]
      nlinarith [(div_lt_iff₀ (sq_pos_of_pos hMR)).mp hT2]
    have hlin_lt : Real.exp 1 * Real.sqrt (4 * Real.pi * ν) < M_R * Real.sqrt T := by
      nlinarith [sq_nonneg (M_R * Real.sqrt T - Real.exp 1 * Real.sqrt (4 * Real.pi * ν)),
        show 0 < Real.exp 1 * Real.sqrt (4 * Real.pi * ν) by positivity,
        show 0 < M_R * Real.sqrt T by positivity]
    have hrew : T * (M_R * ((Real.sqrt (4 * Real.pi * ν * T))⁻¹ * Real.exp (-1))) =
        (M_R * Real.sqrt T) / (Real.exp 1 * Real.sqrt (4 * Real.pi * ν)) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi * ν), Real.exp_neg]
      have hsqT : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.le
      have h1 : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
      have h2 : Real.sqrt (4 * Real.pi * ν) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have h3 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp; nlinarith [hsqT]
    rw [hrew, one_lt_div (by positivity)]
    exact hlin_lt
  exact hlhs_gt.trans_le (mul_le_mul_of_nonneg_left (hset_le.trans hfull_le) hT.le)

/-- Interval-integral form of `fujita_criterion_of_explicit_upper` for `R \ge 0`. -/
theorem fujita_criterion_of_explicit_upper_intervalIntegral {ν R T : ℝ} (hν : 0 < ν) (hR : 0 ≤ R)
    {g₀ : ℝ → ℝ} (hg₀ : Integrable g₀) (hnonneg : ∀ x, 0 ≤ g₀ x)
    (hMR : 0 < ∫ x in (-R)..R, g₀ x)
    (hT_gt : max (R ^ 2 / (4 * ν))
        (4 * Real.pi * Real.exp 1 ^ 2 * ν / (∫ x in (-R)..R, g₀ x) ^ 2) < T) :
    0 < T ∧ 1 < T * ∫ x, g₀ x * fujitaKernel ν T x := by
  have hEq : ∫ x in (-R)..R, g₀ x = ∫ x in Icc (-R) R, g₀ x := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  rw [hEq] at hMR hT_gt
  exact fujita_criterion_of_explicit_upper hν hg₀ hnonneg hMR hT_gt

end ExplicitUpperBound

section ParabolicComparison

/-- **Whole-line parabolic comparison for the Fujita equation**: If `\nu \ge 0`, `g` is a bounded
classical Fujita solution on `[0, T] \times \mathbb{R}`, `a` is a bounded classical Fujita
supersolution on `[0, T] \times \mathbb{R}`, and `g(0, x) \le a(0, x)` for all `x`, then
`g(t, x) \le a(t, x)` on `[0, T] \times \mathbb{R}`. -/
theorem fujita_comparison_ge {ν T : ℝ} (hν : 0 ≤ ν) {g a : ℝ → ℝ → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ univ))
    (ha_cont : ContinuousOn (Function.uncurry a) (Icc 0 T ×ˢ univ))
    (hg_bdd : ∃ M, ∀ t ∈ Icc 0 T, ∀ x, |g t x| ≤ M)
    (ha_bdd : ∃ M, ∀ t ∈ Icc 0 T, ∀ x, |a t x| ≤ M)
    (hg_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (g t) x)
    (ha_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (a t) x)
    (hg_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ g s x) t)
    (ha_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ a s x) t)
    (hg_sol : IsFujitaSolution ν (Ioo 0 T) g)
    (ha_super : IsFujitaSupersolution ν (Ioo 0 T) a)
    (hinit : ∀ x, g 0 x ≤ a 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x, g t x ≤ a t x := by
  obtain ⟨Mg, hMg⟩ := hg_bdd
  obtain ⟨Ma, hMa⟩ := ha_bdd
  have hbdd_sub : BddAbove (Function.uncurry (g - a) '' (Icc 0 T ×ˢ univ)) := by
    refine ⟨Mg + Ma, ?_⟩
    rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, Pi.sub_apply]
    linarith [(abs_le.mp (hMg t ht x)).2, (abs_le.mp (hMa t ht x)).1]
  have hcomp := TauCeti.PDE.le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ ν) (b := fun _ _ ↦ 0) (c := fun t x ↦ g t x + a t x)
    (u := g) (v := a) (T := T) (Lam := ν) (β := 0) (γ := Mg + Ma)
    (fun _ _ _ ↦ hν)
    (fun _ _ x ↦ by nlinarith [sq_nonneg x])
    (fun _ _ _ ↦ by simp)
    (fun t ht x ↦ by
      linarith [(abs_le.mp (hMg t (Ioo_subset_Icc_self ht) x)).2,
        (abs_le.mp (hMa t (Ioo_subset_Icc_self ht) x)).2])
    hg_cont ha_cont hbdd_sub hg_cd ha_cd hg_diff ha_diff
    (fun t ht x ↦ by
      have hsol := hg_sol t ht x
      have hsup := ha_super t ht x
      rw [timeDeriv_def, spaceDeriv2_def] at hsol hsup
      nlinarith)
    hinit
  exact fun t ht x ↦ hcomp ht x

/-- **Uniqueness for bounded classical Fujita solutions**: Two bounded classical solutions of the
Fujita equation on `[0, T] \times \mathbb{R}` with the same initial datum coincide everywhere on
`[0, T] \times \mathbb{R}`. -/
theorem fujita_solution_eq_of_initial_eq {ν T : ℝ} (hν : 0 ≤ ν) {g₁ g₂ : ℝ → ℝ → ℝ}
    (hg₁_cont : ContinuousOn (Function.uncurry g₁) (Icc 0 T ×ˢ univ))
    (hg₂_cont : ContinuousOn (Function.uncurry g₂) (Icc 0 T ×ˢ univ))
    (hg₁_bdd : ∃ M, ∀ t ∈ Icc 0 T, ∀ x, |g₁ t x| ≤ M)
    (hg₂_bdd : ∃ M, ∀ t ∈ Icc 0 T, ∀ x, |g₂ t x| ≤ M)
    (hg₁_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (g₁ t) x)
    (hg₂_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (g₂ t) x)
    (hg₁_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ g₁ s x) t)
    (hg₂_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ g₂ s x) t)
    (hg₁_sol : IsFujitaSolution ν (Ioo 0 T) g₁)
    (hg₂_sol : IsFujitaSolution ν (Ioo 0 T) g₂)
    (hinit : ∀ x, g₁ 0 x = g₂ 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x, g₁ t x = g₂ t x := fun t ht x ↦
  le_antisymm
    (fujita_comparison_ge hν hg₁_cont hg₂_cont hg₁_bdd hg₂_bdd hg₁_cd hg₂_cd hg₁_diff hg₂_diff
      hg₁_sol hg₂_sol.isFujitaSupersolution (fun y ↦ (hinit y).le) t ht x)
    (fujita_comparison_ge hν hg₂_cont hg₁_cont hg₂_bdd hg₁_bdd hg₂_cd hg₁_cd hg₂_diff hg₁_diff
      hg₂_sol hg₁_sol.isFujitaSupersolution (fun y ↦ (hinit y).ge) t ht x)

end ParabolicComparison

end Papers.arxiv_2604_09949

end
