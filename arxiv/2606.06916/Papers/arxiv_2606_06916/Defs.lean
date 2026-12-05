module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Gismondi, Kunyi, Ma, Mandon
   Pathak, Alexandru F. Radu, "Non-unique solutions to the periodic gKdV equation",
   arXiv:2606.06916, https://arxiv.org/abs/2606.06916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PeriodicGkdv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Analysis.Sobolev.Circle.Basic

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Core Definitions for Non-Unique Periodic gKdV Solutions

Defines the canonical spaces, Fourier coefficient representations, absolute Fourier summability of
nonlinear products, weak singular solutions for periodic $k$-gKdV and general dispersive variants,
relaxed convex-integration solutions, stationary weak and weak singular solutions, and Christ
Fourier cutoff sequences used throughout the formalization of `arXiv:2606.06916`.

## Main declarations

* `Papers.arxiv_2606_06916.UnitCircle`, `TimeIcc`, `circleMeasure`, `TimeCoeff`:
  canonical spatial circle `AddCircle 1`, time interval `[0, 1]`, normalized Haar measure, and
  continuous-in-time Fourier coefficient families.
* `Papers.arxiv_2606_06916.SmoothSpacetimeFun`, `SmoothPeriodicFun`:
  smooth `1`-periodic spacetime and spatial real-valued functions with derivatives and Fourier
  coefficients.
* `Papers.arxiv_2606_06916.MemDotSobolev`, `dotSobolevNormSq`, `dotSobolevNorm`:
  homogeneous Sobolev space $\dot{H}^s(\mathbb{T})$.
* `Papers.arxiv_2606_06916.IsAbsSummableProduct`, `nonZeroFourierProdCoeff`,
  `nonZeroFourierProd`: absolute Fourier summability and well-defined nonzero-mode $k$-fold
  product in $C_t^0 \dot{H}^s([0, 1] \times \mathbb{T})$.
* `Papers.arxiv_2606_06916.IsWeakSingularGKdVSol`, `IsWeakSingularDispersiveSol`,
  `gkdvSymbol`, `gboSymbol`: weak singular solutions to periodic $k$-gKdV, generalized
  Benjamin–Ono, and general skew-adjoint dispersive
  variants.
* `Papers.arxiv_2606_06916.IsRelaxedGKdVSol`, `IsWeakStationaryGKdVSol`,
  `IsWeakSingularStationaryGKdVSol`, `IsChristCutoffSeq`:
  relaxed convex-integration equations, stationary formulations, and Christ cutoff sequences.

## Source correspondence

* `gkdv.tex` (`arXiv:2606.06916`):
  * `\label{eq:gkdv}` (L260–265), `\label{def:paras}` (L376–386),
    `\label{def:weak_para_soln}` (L390–398),
    $\dot{H}^s$ Sobolev spaces (L540–543), Fourier coefficients (L545–552),
    `\label{eq:relaxed}` (L859–861), `\label{thm:stat-gkdv-rig}` (L3432–3448),
    `\label{thm:stat-gkdv-flex}` (L3491–3522), `\label{eq:gBO}` (L3785–3788),
    Section 6.3 dispersive operators (L3890–3916),
    `\label{lem:absolute-implies-christ-cutoff}` (L4252–4280).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex MeasureTheory AddCircle Set Filter Topology TauCeti PeriodicGKdV
open scoped ContDiff ENNReal

namespace Papers.arxiv_2606_06916

/-! ### 1. Canonical Domain and Measure Aliases -/

/-- The unit spatial circle $\mathbb{T} = \mathbb{R}/\mathbb{Z}$. -/
abbrev UnitCircle : Type := AddCircle (1 : ℝ)

/-- The unit time interval $[0, 1]$ as a subtype. -/
abbrev TimeIcc : Type := Set.Icc (0 : ℝ) 1

/-- Normalized Haar probability measure on $\mathbb{T} = \mathrm{AddCircle}\ 1$. -/
abbrev circleMeasure : Measure UnitCircle := AddCircle.haarAddCircle (T := (1 : ℝ))

/-- Continuous-in-time spatial Fourier coefficient family
$\xi \mapsto \hat{u}(\cdot, \xi) \in C([0, 1], \mathbb{C})$. -/
abbrev TimeCoeff : Type := ℤ → C(TimeIcc, ℂ)

/-! ### 2. Fourier Coefficients of Real-Valued Functions and Curves -/

/-- The $\xi$-th Fourier coefficient $\hat{f}(\xi) = \int_{\mathbb{T}} f(x) e^{-2\pi i \xi x}\,dx$
of a real-valued function `f : UnitCircle → ℝ`. -/
def realFourierCoeff (f : UnitCircle → ℝ) (ξ : ℤ) : ℂ :=
  fourierCoeff (fun x : UnitCircle ↦ (f x : ℂ)) ξ

/-- Definitional unfolding of `realFourierCoeff`. -/
theorem realFourierCoeff_def (f : UnitCircle → ℝ) :
    realFourierCoeff f = fun ξ ↦ fourierCoeff (fun x : UnitCircle ↦ (f x : ℂ)) ξ := by
  rfl

theorem realFourierCoeff_apply (f : UnitCircle → ℝ) (ξ : ℤ) :
    realFourierCoeff f ξ = fourierCoeff (fun x : UnitCircle ↦ (f x : ℂ)) ξ := by
  rfl

/-- Real-valued functions have Hermitian-symmetric Fourier coefficients
$\hat{f}(-\xi) = \overline{\hat{f}(\xi)}$. -/
theorem realFourierCoeff_neg (f : UnitCircle → ℝ) (ξ : ℤ) :
    realFourierCoeff f (-ξ) = starRingEnd ℂ (realFourierCoeff f ξ) := by
  simp only [realFourierCoeff_apply, fourierCoeff]
  rw [← integral_conj]
  congr 1 with x
  simp

/-- Fourier coefficients of a real-valued function are bounded by its $L^1$ integral. -/
theorem norm_realFourierCoeff_le (f : UnitCircle → ℝ) (ξ : ℤ) :
    ‖realFourierCoeff f ξ‖ ≤ ∫ x : UnitCircle, |f x| ∂circleMeasure := by
  simp only [realFourierCoeff_apply, fourierCoeff]
  calc ‖∫ x : UnitCircle, fourier (-ξ) x • (f x : ℂ) ∂circleMeasure‖
      ≤ ∫ x : UnitCircle, ‖fourier (-ξ) x • (f x : ℂ)‖ ∂circleMeasure :=
        norm_integral_le_integral_norm _
    _ = ∫ x : UnitCircle, |f x| ∂circleMeasure := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show ‖fourier (-ξ) x‖ = 1 by simp [fourier_apply]]
        ring

/-- Equality of `realFourierCoeff` for almost-everywhere equal functions. -/
theorem realFourierCoeff_congr_ae {f g : UnitCircle → ℝ} (h : f =ᵐ[circleMeasure] g) (ξ : ℤ) :
    realFourierCoeff f ξ = realFourierCoeff g ξ := by
  simp only [realFourierCoeff_apply, fourierCoeff]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  simp [hx]

/-- The $0$-th Fourier coefficient of a real-valued function is its spatial integral. -/
@[simp]
theorem realFourierCoeff_zero_freq (f : UnitCircle → ℝ) :
    realFourierCoeff f 0 = ((∫ x : UnitCircle, f x ∂circleMeasure : ℝ) : ℂ) := by
  simp only [realFourierCoeff_apply, fourierCoeff]
  simp only [neg_zero, fourier_zero, one_smul]
  exact _root_.integral_ofReal

/-- The Fourier coefficient of a real constant `c` vanishes on nonzero modes and equals `c`
at `0`. -/
@[simp]
theorem realFourierCoeff_const (c : ℝ) (ξ : ℤ) :
    realFourierCoeff (fun _ ↦ c) ξ = if ξ = 0 then (c : ℂ) else 0 := by
  rw [realFourierCoeff_apply]
  have h := congrFun (fourierCoeff_const (T := (1 : ℝ)) (c := (c : ℂ))) ξ
  simpa [Pi.single_apply, eq_comm] using h

/-- Linearity of `realFourierCoeff` in addition. -/
theorem realFourierCoeff_add {f g : UnitCircle → ℝ} (hf : Integrable f circleMeasure)
    (hg : Integrable g circleMeasure) (ξ : ℤ) :
    realFourierCoeff (fun x ↦ f x + g x) ξ = realFourierCoeff f ξ + realFourierCoeff g ξ := by
  simp only [realFourierCoeff_apply, fourierCoeff]
  have h1 : Integrable (fun x : UnitCircle ↦ fourier (-ξ) x • (f x : ℂ)) circleMeasure := by
    refine Integrable.mono' hf.norm ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((fourier (-ξ)).continuous.aestronglyMeasurable).smul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    · rw [smul_eq_mul, norm_mul, Complex.norm_real]
      simp [fourier_apply]
  have h2 : Integrable (fun x : UnitCircle ↦ fourier (-ξ) x • (g x : ℂ)) circleMeasure := by
    refine Integrable.mono' hg.norm ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((fourier (-ξ)).continuous.aestronglyMeasurable).smul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    · rw [smul_eq_mul, norm_mul, Complex.norm_real]
      simp [fourier_apply]
  have hfun : (fun x : UnitCircle ↦ fourier (-ξ) x • ((f x + g x : ℝ) : ℂ)) =
      fun x : UnitCircle ↦
        fourier (-ξ) x • (f x : ℂ) + fourier (-ξ) x • (g x : ℂ) := by
    ext x
    simp [Complex.ofReal_add, mul_add]
  rw [hfun]
  exact integral_add h1 h2

/-- Linearity of `realFourierCoeff` in scalar multiplication. -/
theorem realFourierCoeff_smul (c : ℝ) (f : UnitCircle → ℝ) (ξ : ℤ) :
    realFourierCoeff (fun x ↦ c * f x) ξ = (c : ℂ) * realFourierCoeff f ξ := by
  simp only [realFourierCoeff_apply, fourierCoeff]
  rw [← integral_const_mul]
  congr 1 with x
  simp [smul_eq_mul]
  ring

/-- The Fourier coefficient map `Lp ℝ 1 circleMeasure → ℂ` is bounded by the $L^1$ norm. -/
theorem norm_realFourierCoeff_lp_le (f : Lp ℝ 1 circleMeasure) (ξ : ℤ) :
    ‖realFourierCoeff (f : UnitCircle → ℝ) ξ‖ ≤ ‖f‖ := by
  calc ‖realFourierCoeff (f : UnitCircle → ℝ) ξ‖
      ≤ ∫ x : UnitCircle, |(f : UnitCircle → ℝ) x| ∂circleMeasure :=
        norm_realFourierCoeff_le (f : UnitCircle → ℝ) ξ
    _ = ‖f‖ := by
        rw [L1.norm_eq_integral_norm]
        simp [Real.norm_eq_abs]

/-- Continuous linear map extracting the $\xi$-th Fourier coefficient from
`Lp ℝ 1 circleMeasure`. -/
def lpOneFourierCLM (ξ : ℤ) : Lp ℝ 1 circleMeasure →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ realFourierCoeff (f : UnitCircle → ℝ) ξ
      map_add' := fun f g ↦ by
        rw [realFourierCoeff_congr_ae (Lp.coeFn_add f g)]
        exact realFourierCoeff_add (L1.integrable_coeFn f) (L1.integrable_coeFn g) ξ
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, Complex.real_smul]
        rw [realFourierCoeff_congr_ae (Lp.coeFn_smul c f)]
        exact realFourierCoeff_smul c f ξ }
    1
    (fun f ↦ by simpa using norm_realFourierCoeff_lp_le f ξ)

@[simp]
theorem lpOneFourierCLM_apply (ξ : ℤ) (f : Lp ℝ 1 circleMeasure) :
    lpOneFourierCLM ξ f = realFourierCoeff (f : UnitCircle → ℝ) ξ := by
  rfl

/-- Time-dependent Fourier coefficients of a curve `u ∈ C([0, 1], Lp ℝ 1 circleMeasure)`. -/
def lpOneFourierCoeff (u : C(TimeIcc, Lp ℝ 1 circleMeasure)) : TimeCoeff :=
  fun ξ ↦ ⟨fun t ↦ lpOneFourierCLM ξ (u t), (lpOneFourierCLM ξ).continuous.comp u.continuous⟩

@[simp]
theorem lpOneFourierCoeff_apply (u : C(TimeIcc, Lp ℝ 1 circleMeasure)) (ξ : ℤ) (t : TimeIcc) :
    lpOneFourierCoeff u ξ t = realFourierCoeff (u t : UnitCircle → ℝ) ξ := by
  rfl

/-- Time-dependent Fourier coefficients of a curve `u ∈ C([0, 1], RealCircleSobolev s)`. -/
def sobolevFourierCoeff {s : ℝ} (u : C(TimeIcc, RealCircleSobolev s)) : TimeCoeff :=
  fun ξ ↦
    { toFun := fun t ↦ (u t).toCircleSobolev.coeff ξ
      continuous_toFun := by
        have h1 : Continuous (RealCircleSobolev.toCircleSobolev :
            RealCircleSobolev s → CircleSobolev s ℂ) :=
          continuous_induced_dom
        have h2 : Continuous (fun t : TimeIcc ↦
            CircleSobolev.coeffCLM (s := s) (E := ℂ) ξ (u t).toCircleSobolev) :=
          (CircleSobolev.coeffCLM (s := s) (E := ℂ) ξ).continuous.comp (h1.comp u.continuous)
        exact h2.congr fun t ↦ CircleSobolev.coeffCLM_apply (s := s) (E := ℂ) ξ _ }

@[simp]
theorem sobolevFourierCoeff_apply {s : ℝ} (u : C(TimeIcc, RealCircleSobolev s))
    (ξ : ℤ) (t : TimeIcc) :
    sobolevFourierCoeff u ξ t = (u t).toCircleSobolev.coeff ξ := by
  rfl

/-- Canonical continuous embedding of `Lp ℝ 1 circleMeasure` into `RealCircleSobolev (-1)`. -/
def lpOneToRealCircleSobolev (f : Lp ℝ 1 circleMeasure) : RealCircleSobolev (-1) where
  toCircleSobolev :=
    { coeff := fun n ↦ realFourierCoeff (f : UnitCircle → ℝ) n
      memℓp_weight_smul_coeff := by
        rw [CircleSobolev.memℓp_weight_smul_iff]
        have hsum : Summable (fun n : ℤ ↦ CircleSobolev.weight (-2 : ℝ) n * ‖f‖ ^ 2) :=
          (CircleSobolev.summable_weight (r := -2) (by norm_num)).mul_right (‖f‖ ^ 2)
        refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsum
        rw [mul_pow, sq (CircleSobolev.weight (-1 : ℝ) n), ← CircleSobolev.weight_add]
        have h2 : (-1 : ℝ) + (-1 : ℝ) = -2 := by norm_num
        rw [h2]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_realFourierCoeff_lp_le f n) 2)
          (CircleSobolev.weight_nonneg (-2) n) }
  hermitian n := realFourierCoeff_neg (f : UnitCircle → ℝ) n

@[simp]
theorem lpOneToRealCircleSobolev_coeff (f : Lp ℝ 1 circleMeasure) (n : ℤ) :
    (lpOneToRealCircleSobolev f).toCircleSobolev.coeff n =
      realFourierCoeff (f : UnitCircle → ℝ) n := by
  rfl

/-- Continuity of the canonical embedding `L¹(𝕋) → RealCircleSobolev (-1)`. -/
theorem continuous_lpOneToRealCircleSobolev : Continuous lpOneToRealCircleSobolev := by
  have hS_sum : Summable (CircleSobolev.weight (-2 : ℝ)) :=
    CircleSobolev.summable_weight (r := -2) (by norm_num)
  have hS : (0 : ℝ) ≤ ∑' n : ℤ, CircleSobolev.weight (-2 : ℝ) n :=
    tsum_nonneg fun n ↦ CircleSobolev.weight_nonneg (-2) n
  rw [Metric.continuous_iff]
  intro f ε hε
  let C : ℝ := Real.sqrt (∑' n : ℤ, CircleSobolev.weight (-2 : ℝ) n) + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun g hfg ↦ ?_⟩
  rw [RealCircleSobolev.dist_def, dist_eq_norm]
  have hsq : ‖(lpOneToRealCircleSobolev g).toCircleSobolev -
      (lpOneToRealCircleSobolev f).toCircleSobolev‖ ^ 2 ≤
      (∑' n : ℤ, CircleSobolev.weight (-2 : ℝ) n) * ‖g - f‖ ^ 2 := by
    rw [CircleSobolev.norm_sq_eq_tsum, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (CircleSobolev.hasSum_norm_sq _).summable
      (hS_sum.mul_right _)
    have h2 : (2 * (-1 : ℝ)) = -2 := by norm_num
    rw [h2]
    have hsub : ((lpOneToRealCircleSobolev g).toCircleSobolev -
        (lpOneToRealCircleSobolev f).toCircleSobolev).coeff n =
        lpOneFourierCLM n (g - f) := by
      rw [CircleSobolev.coeff_sub, Pi.sub_apply, lpOneToRealCircleSobolev_coeff,
        lpOneToRealCircleSobolev_coeff, map_sub, lpOneFourierCLM_apply, lpOneFourierCLM_apply]
    rw [hsub, lpOneFourierCLM_apply]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_realFourierCoeff_lp_le (g - f) n) 2)
      (CircleSobolev.weight_nonneg (-2) n)
  have hnorm : ‖(lpOneToRealCircleSobolev g).toCircleSobolev -
      (lpOneToRealCircleSobolev f).toCircleSobolev‖ ≤
      Real.sqrt (∑' n : ℤ, CircleSobolev.weight (-2 : ℝ) n) * ‖g - f‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (g - f)),
      ← Real.sqrt_mul hS]
    exact Real.sqrt_le_sqrt hsq
  have hdist : ‖g - f‖ < ε / C := by simpa [dist_eq_norm] using hfg
  calc ‖(lpOneToRealCircleSobolev g).toCircleSobolev -
        (lpOneToRealCircleSobolev f).toCircleSobolev‖
      ≤ Real.sqrt (∑' n : ℤ, CircleSobolev.weight (-2 : ℝ) n) * ‖g - f‖ := hnorm
    _ ≤ C * ‖g - f‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        dsimp [C]; linarith
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Canonical lift of a continuous `L¹(𝕋)` curve into `C([0, 1], RealCircleSobolev (-1))`. -/
def lpOneCurveToSobolev (u : C(TimeIcc, Lp ℝ 1 circleMeasure)) :
    C(TimeIcc, RealCircleSobolev (-1)) :=
  ⟨fun t ↦ lpOneToRealCircleSobolev (u t), continuous_lpOneToRealCircleSobolev.comp u.continuous⟩

@[simp]
theorem lpOneCurveToSobolev_coeff (u : C(TimeIcc, Lp ℝ 1 circleMeasure)) (ξ : ℤ) (t : TimeIcc) :
    (lpOneCurveToSobolev u t).toCircleSobolev.coeff ξ = lpOneFourierCoeff u ξ t := by
  rfl

/-! ### 3. Smooth Periodic and Spacetime Functions -/

/-- Smooth real-valued function on the unit circle $\mathbb{T} = \mathrm{AddCircle}\ 1$. -/
@[ext]
structure SmoothPeriodicFun where
  /-- Smooth `1`-periodic lift on `ℝ`. -/
  liftFun : ℝ → ℝ
  /-- Smoothness `C^∞`. -/
  smooth : ContDiff ℝ ∞ liftFun
  /-- `1`-periodicity `liftFun (x + 1) = liftFun x`. -/
  periodic : Function.Periodic liftFun 1

namespace SmoothPeriodicFun

/-- Evaluation on `UnitCircle`. -/
def eval (f : SmoothPeriodicFun) : UnitCircle → ℝ :=
  Function.Periodic.lift f.periodic

@[simp]
theorem eval_coe (f : SmoothPeriodicFun) (x : ℝ) :
    f.eval (x : UnitCircle) = f.liftFun x :=
  f.periodic.lift_coe x

/-- Continuity of `f.eval` on `UnitCircle`. -/
theorem continuous_eval (f : SmoothPeriodicFun) : Continuous f.eval := by
  refine (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 ?_
  have hcomp : f.eval ∘ QuotientAddGroup.mk = f.liftFun := funext f.eval_coe
  rw [hcomp]
  exact f.smooth.continuous

/-- The `n`-th derivative `∂_x^n f` as a `SmoothPeriodicFun`. -/
def derivN (f : SmoothPeriodicFun) (n : ℕ) : SmoothPeriodicFun where
  liftFun := iteratedDeriv n f.liftFun
  smooth := by
    have hcomp : ∀ m : ℕ, iteratedDeriv m (iteratedDeriv n f.liftFun) =
        iteratedDeriv (m + n) f.liftFun := by
      intro m
      induction m with
      | zero => simp
      | succ k ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, ← iteratedDeriv_succ]
    refine contDiff_of_differentiable_iteratedDeriv (n := (⊤ : ℕ∞)) fun m _ ↦ ?_
    rw [hcomp m]
    exact f.smooth.differentiable_iteratedDeriv (m + n)
      (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top (m + n)))
  periodic := Function.Periodic.iteratedDeriv f.periodic n

@[simp]
theorem derivN_liftFun (f : SmoothPeriodicFun) (n : ℕ) (x : ℝ) :
    (f.derivN n).liftFun x = iteratedDeriv n f.liftFun x := by
  rfl

theorem derivN_eval_coe (f : SmoothPeriodicFun) (n : ℕ) (x : ℝ) :
    (f.derivN n).eval (x : UnitCircle) = iteratedDeriv n f.liftFun x :=
  (f.derivN n).eval_coe x

/-- Fourier coefficient of the `n`-th spatial derivative:
$\widehat{f^{(n)}}(\xi) = (2\pi i \xi)^n \hat{f}(\xi)$. -/
theorem realFourierCoeff_derivN (f : SmoothPeriodicFun) (n : ℕ) (ξ : ℤ) :
    realFourierCoeff (f.derivN n).eval ξ = (2 * Real.pi * I * (ξ : ℂ)) ^ n *
      realFourierCoeff f.eval ξ := by
  rw [realFourierCoeff_apply, realFourierCoeff_apply,
    TauCeti.fourierCoeff_eq_fourierCoeffOn 0, TauCeti.fourierCoeff_eq_fourierCoeffOn 0]
  have hiter : ∀ (m : ℕ) (x : ℝ), ((iteratedDeriv m f.liftFun x : ℝ) : ℂ) =
      iteratedDeriv m (fun y : ℝ ↦ (f.liftFun y : ℂ)) x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have heq : iteratedDeriv k (fun y : ℝ ↦ (f.liftFun y : ℂ)) =
          fun y : ℝ ↦ ((iteratedDeriv k f.liftFun y : ℝ) : ℂ) :=
        funext fun y ↦ (ih y).symm
      rw [heq]
      have hd : DifferentiableAt ℝ (iteratedDeriv k f.liftFun) x :=
        (f.smooth.differentiable_iteratedDeriv k
          (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k))).differentiableAt
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv.symm
  have hf_c : ContDiff ℝ (n : WithTop ℕ∞) (fun x : ℝ ↦ (f.liftFun x : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp f.smooth).of_le (by simp)
  have hper_c : Function.Periodic (fun x : ℝ ↦ (f.liftFun x : ℂ)) 1 := fun x ↦ by
    simp [f.periodic x]
  have hfn : (fun x : ℝ ↦ ((f.derivN n).eval (x : UnitCircle) : ℂ)) =
      iteratedDeriv n (fun y : ℝ ↦ (f.liftFun y : ℂ)) :=
    funext fun x ↦ by rw [derivN_eval_coe, hiter n x]
  have hfn0 : (fun x : ℝ ↦ (f.eval (x : UnitCircle) : ℂ)) =
      fun y : ℝ ↦ (f.liftFun y : ℂ) := funext fun x ↦ by simp [f.eval_coe]
  rw [hfn, hfn0]
  simpa using TauCeti.fourierCoeffOn_iteratedDeriv (T := (1 : ℝ)) hf_c hper_c 0 ξ le_rfl

end SmoothPeriodicFun

/-- Smooth real-valued `1`-periodic spacetime function on `ℝ × UnitCircle`. -/
@[ext]
structure SmoothSpacetimeFun where
  /-- Smooth lift `u(t, x)` on `ℝ × ℝ`. -/
  liftFun : ℝ → ℝ → ℝ
  /-- Joint `C^∞` smoothness in `(t, x)`. -/
  smooth : ContDiff ℝ ∞ (Function.uncurry liftFun)
  /-- Spatial `1`-periodicity `u(t, x + 1) = u(t, x)`. -/
  periodic_x : ∀ t x : ℝ, liftFun t (x + 1) = liftFun t x

namespace SmoothSpacetimeFun

/-- Evaluation of `u` on `ℝ × UnitCircle`. -/
def eval (u : SmoothSpacetimeFun) (t : ℝ) : UnitCircle → ℝ :=
  Function.Periodic.lift (u.periodic_x t)

@[simp]
theorem eval_coe (u : SmoothSpacetimeFun) (t x : ℝ) :
    u.eval t (x : UnitCircle) = u.liftFun t x :=
  Function.Periodic.lift_coe (u.periodic_x t) x

/-- Slice at fixed time `t` as a `SmoothPeriodicFun`. -/
def slice (u : SmoothSpacetimeFun) (t : ℝ) : SmoothPeriodicFun where
  liftFun := u.liftFun t
  smooth := u.smooth.comp (contDiff_const.prodMk contDiff_id)
  periodic := u.periodic_x t

@[simp]
theorem slice_eval (u : SmoothSpacetimeFun) (t : ℝ) : (u.slice t).eval = u.eval t := by
  rfl

private theorem periodic_dt (u : SmoothSpacetimeFun) (t : ℝ) :
    Function.Periodic (fun x ↦ deriv (fun s ↦ u.liftFun s x) t) 1 := fun x ↦ by
  dsimp only
  have heq : (fun s ↦ u.liftFun s (x + 1)) = (fun s ↦ u.liftFun s x) :=
    funext fun s ↦ u.periodic_x s x
  rw [heq]

/-- Time derivative `∂_t u` evaluated on `ℝ × UnitCircle`. -/
def dt (u : SmoothSpacetimeFun) (t : ℝ) : UnitCircle → ℝ :=
  Function.Periodic.lift (u.periodic_dt t)

@[simp]
theorem dt_coe (u : SmoothSpacetimeFun) (t x : ℝ) :
    u.dt t (x : UnitCircle) = deriv (fun s ↦ u.liftFun s x) t :=
  (u.periodic_dt t).lift_coe x

/-- `n`-th spatial derivative `∂_x^n u` evaluated on `ℝ × UnitCircle`. -/
def dx (u : SmoothSpacetimeFun) (n : ℕ) (t : ℝ) : UnitCircle → ℝ :=
  (u.slice t).derivN n |>.eval

@[simp]
theorem dx_coe (u : SmoothSpacetimeFun) (n : ℕ) (t x : ℝ) :
    u.dx n t (x : UnitCircle) = iteratedDeriv n (u.liftFun t) x :=
  (u.slice t).derivN_eval_coe n x

/-- Joint continuity of `u.liftFun`. -/
theorem continuous_liftFun (u : SmoothSpacetimeFun) :
    Continuous (Function.uncurry u.liftFun) :=
  u.smooth.continuous

/-- Joint continuity of `(t, x) ↦ u.eval t x`. -/
theorem continuous_eval_uncurry (u : SmoothSpacetimeFun) :
    Continuous (Function.uncurry fun t (x : UnitCircle) ↦ u.eval t x) := by
  have hq : Topology.IsQuotientMap (fun p : ℝ × ℝ ↦ (p.1, (p.2 : UnitCircle))) :=
    (IsOpenMap.id.prodMap
      (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)))).isQuotientMap
      (continuous_id.prodMap QuotientAddGroup.continuous_mk)
      (Function.surjective_id.prodMap QuotientAddGroup.mk_surjective)
  exact hq.continuous_iff.2 (u.continuous_liftFun.congr fun p ↦ (u.eval_coe p.1 p.2).symm)

/-- Continuous-in-time Fourier coefficient family of a `SmoothSpacetimeFun`. -/
def toTimeCoeff (u : SmoothSpacetimeFun) : TimeCoeff :=
  fun ξ ↦
    { toFun := fun t ↦ realFourierCoeff (u.eval t.1) ξ
      continuous_toFun := by
        have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set UnitCircle)) :=
          isCompact_Icc.prod isCompact_univ
        obtain ⟨B, hB⟩ := hcomp.bddAbove_image u.continuous_eval_uncurry.norm.continuousOn
        have hcont : Continuous fun t : TimeIcc ↦
            ∫ x : UnitCircle, fourier (-ξ) x • (u.eval t.1 x : ℂ) ∂circleMeasure := by
          refine continuous_of_dominated
            (bound := fun _ ↦ B)
            (fun t ↦ ((fourier (-ξ)).continuous.aestronglyMeasurable).smul
              (Complex.continuous_ofReal.comp_aestronglyMeasurable
                ((u.slice t.1).continuous_eval.aestronglyMeasurable)))
            (fun t ↦ Eventually.of_forall fun x ↦ ?_)
            (integrable_const B)
            (Eventually.of_forall fun x ↦ ?_)
          · rw [smul_eq_mul, norm_mul, Complex.norm_real]
            have h1 : ‖fourier (-ξ) x‖ = 1 := by
              simp [fourier_apply]
            rw [h1, one_mul]
            exact hB ⟨(t.1, x), ⟨t.2, Set.mem_univ x⟩, rfl⟩
          · have hev : Continuous (fun t : TimeIcc ↦ u.eval t.1 x) :=
              u.continuous_eval_uncurry.comp (continuous_subtype_val.prodMk continuous_const)
            exact (continuous_const (y := fourier (-ξ) x)).smul
              (Complex.continuous_ofReal.comp hev)
        have heq : (fun t : TimeIcc ↦ realFourierCoeff (u.eval t.1) ξ) =
            fun t : TimeIcc ↦
              ∫ x : UnitCircle, fourier (-ξ) x • (u.eval t.1 x : ℂ) ∂circleMeasure :=
          funext fun t ↦ by simp only [realFourierCoeff_apply, fourierCoeff]
        rw [heq]
        exact hcont }

@[simp]
theorem toTimeCoeff_apply (u : SmoothSpacetimeFun) (ξ : ℤ) (t : TimeIcc) :
    u.toTimeCoeff ξ t = realFourierCoeff (u.eval t.1) ξ := by
  rfl

end SmoothSpacetimeFun

/-- Coercion from `SmoothPeriodicTimeTestFun 1` to `SmoothSpacetimeFun`. -/
def testFunToSmoothSpacetime (φ : SmoothPeriodicTimeTestFun 1) : SmoothSpacetimeFun where
  liftFun := φ.liftFun
  smooth := φ.smooth
  periodic_x := φ.periodic_x

@[simp]
theorem testFunToSmoothSpacetime_eval (φ : SmoothPeriodicTimeTestFun 1) (t : ℝ) :
    (testFunToSmoothSpacetime φ).eval t = φ.eval t := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [SmoothSpacetimeFun.eval_coe, SmoothPeriodicTimeTestFun.eval_coe]
    rfl

@[simp]
theorem testFunToSmoothSpacetime_dt (φ : SmoothPeriodicTimeTestFun 1) (t : ℝ) :
    (testFunToSmoothSpacetime φ).dt t = φ.dt t := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [SmoothSpacetimeFun.dt_coe, SmoothPeriodicTimeTestFun.dt_coe]
    rfl

@[simp]
theorem testFunToSmoothSpacetime_dx (φ : SmoothPeriodicTimeTestFun 1) (n : ℕ) (t : ℝ) :
    (testFunToSmoothSpacetime φ).dx n t = φ.dx n t := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [SmoothSpacetimeFun.dx_coe, SmoothPeriodicTimeTestFun.dx_coe]
    rfl

/-! ### 4. Homogeneous Sobolev Space $\dot{H}^s(\mathbb{T})$ -/

/-- Membership of a Fourier coefficient sequence `c : ℤ → ℂ` in the homogeneous Sobolev space
$\dot{H}^s(\mathbb{T})$: $\sum_{\xi \neq 0} |\xi|^{2s} |\hat{f}(\xi)|^2 < \infty$. -/
def MemDotSobolev (s : ℝ) (c : ℤ → ℂ) : Prop :=
  Summable fun ξ : ℤ ↦ if ξ = 0 then 0 else |(ξ : ℝ)| ^ (2 * s) * ‖c ξ‖ ^ 2

/-- Squared homogeneous Sobolev seminorm $\|f\|_{\dot{H}^s}^2 = \sum_{\xi \neq 0} |\xi|^{2s}
|\hat{f}(\xi)|^2$. -/
def dotSobolevNormSq (s : ℝ) (c : ℤ → ℂ) : ℝ :=
  ∑' ξ : ℤ, if ξ = 0 then 0 else |(ξ : ℝ)| ^ (2 * s) * ‖c ξ‖ ^ 2

/-- Homogeneous Sobolev seminorm $\|f\|_{\dot{H}^s} = \left(\sum_{\xi \neq 0} |\xi|^{2s}
|\hat{f}(\xi)|^2\right)^{1/2}$. -/
def dotSobolevNorm (s : ℝ) (c : ℤ → ℂ) : ℝ :=
  Real.sqrt (dotSobolevNormSq s c)

theorem memDotSobolev_def (s : ℝ) (c : ℤ → ℂ) :
    MemDotSobolev s c ↔
      Summable fun ξ : ℤ ↦ if ξ = 0 then 0 else |(ξ : ℝ)| ^ (2 * s) * ‖c ξ‖ ^ 2 :=
  Iff.rfl

theorem dotSobolevNormSq_def (s : ℝ) (c : ℤ → ℂ) :
    dotSobolevNormSq s c =
      ∑' ξ : ℤ, if ξ = 0 then 0 else |(ξ : ℝ)| ^ (2 * s) * ‖c ξ‖ ^ 2 := by
  rfl

theorem dotSobolevNorm_def (s : ℝ) (c : ℤ → ℂ) :
    dotSobolevNorm s c = Real.sqrt (dotSobolevNormSq s c) := by
  rfl

theorem dotSobolevNormSq_nonneg (s : ℝ) (c : ℤ → ℂ) : 0 ≤ dotSobolevNormSq s c :=
  tsum_nonneg fun ξ ↦ by split_ifs <;> positivity

theorem dotSobolevNorm_nonneg (s : ℝ) (c : ℤ → ℂ) : 0 ≤ dotSobolevNorm s c :=
  Real.sqrt_nonneg _

theorem dotSobolevNorm_sq (s : ℝ) (c : ℤ → ℂ) :
    dotSobolevNorm s c ^ 2 = dotSobolevNormSq s c :=
  Real.sq_sqrt (dotSobolevNormSq_nonneg s c)

/-- Monotonicity of `dotSobolevNorm` in the regularity exponent `s₁ ≤ s₂`. -/
theorem dotSobolevNorm_mono {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {c : ℤ → ℂ} (hc : MemDotSobolev s₂ c) :
    dotSobolevNorm s₁ c ≤ dotSobolevNorm s₂ c := by
  refine Real.sqrt_le_sqrt ?_
  have hle : ∀ ξ : ℤ,
      (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (2 * s₁) * ‖c ξ‖ ^ 2) ≤
      (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (2 * s₂) * ‖c ξ‖ ^ 2) := by
    intro ξ
    split_ifs with hξ
    · exact le_rfl
    · have h1 : (1 : ℝ) ≤ |(ξ : ℝ)| := by
        exact_mod_cast Int.one_le_abs hξ
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
        (sq_nonneg _)
  have hc₁ : MemDotSobolev s₁ c :=
    Summable.of_nonneg_of_le (fun ξ ↦ by split_ifs <;> positivity) hle hc
  exact Summable.tsum_le_tsum hle hc₁ hc

/-! ### 5. Absolute Fourier Summability (`def:paras`) -/

/-- Absolute Fourier summability of the nonzero-mode $k$-fold product in
$C_t^0 \dot{H}^s([0, 1] \times \mathbb{T})$:
$$\sum_{\xi_1 + \cdots + \xi_k \neq 0}
  \|\hat{u}_1(\cdot, \xi_1) \cdots \hat{u}_k(\cdot, \xi_k)\|_{C_t^0}
  |\xi_1 + \cdots + \xi_k|^s < \infty.$$ -/
def IsAbsSummableProduct (k : ℕ) (s : ℝ) (u : Fin k → TimeCoeff) : Prop :=
  Summable fun ξ : Fin k → ℤ ↦
    if (∑ i, ξ i) = 0 then (0 : ℝ)
    else ‖∏ i, u i (ξ i)‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ s

/-- The value of the absolute Fourier summability series for `u : Fin k → TimeCoeff`. -/
def absSummableProductSum (k : ℕ) (s : ℝ) (u : Fin k → TimeCoeff) : ℝ :=
  ∑' ξ : Fin k → ℤ,
    if (∑ i, ξ i) = 0 then (0 : ℝ)
    else ‖∏ i, u i (ξ i)‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ s

/-- The $\eta$-th Fourier coefficient of $\mathbb{P}_{\neq 0}(u_1 \cdots u_k)(t, \cdot)$ defined
by summing over all tuples $\xi_1 + \cdots + \xi_k = \eta$ for $\eta \neq 0$ and setting the zero
mode to `0`. -/
def nonZeroFourierProdCoeff (k : ℕ) (u : Fin k → TimeCoeff) (η : ℤ) (t : TimeIcc) : ℂ :=
  if η = 0 then 0
  else ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, ∏ i, u i (ξ.1 i) t

theorem isAbsSummableProduct_def (k : ℕ) (s : ℝ) (u : Fin k → TimeCoeff) :
    IsAbsSummableProduct k s u ↔
      Summable fun ξ : Fin k → ℤ ↦
        if (∑ i, ξ i) = 0 then (0 : ℝ)
        else ‖∏ i, u i (ξ i)‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ s :=
  Iff.rfl

theorem absSummableProductSum_def (k : ℕ) (s : ℝ) (u : Fin k → TimeCoeff) :
    absSummableProductSum k s u =
      ∑' ξ : Fin k → ℤ,
        if (∑ i, ξ i) = 0 then (0 : ℝ)
        else ‖∏ i, u i (ξ i)‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ s := by
  rfl

theorem nonZeroFourierProdCoeff_zero (k : ℕ) (u : Fin k → TimeCoeff) (t : TimeIcc) :
    nonZeroFourierProdCoeff k u 0 t = 0 := by
  simp [nonZeroFourierProdCoeff]

theorem nonZeroFourierProdCoeff_of_ne_zero (k : ℕ) (u : Fin k → TimeCoeff) {η : ℤ} (hη : η ≠ 0)
    (t : TimeIcc) :
    nonZeroFourierProdCoeff k u η t =
      ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, ∏ i, u i (ξ.1 i) t := by
  simp [nonZeroFourierProdCoeff, hη]

/-- Under absolute summability, each nonzero mode $\eta$ of $\mathbb{P}_{\neq 0}(u_1 \cdots u_k)$
is continuous on `[0, 1]`. -/
theorem continuous_nonZeroFourierProdCoeff {k : ℕ} {s : ℝ} {u : Fin k → TimeCoeff}
    (hu : IsAbsSummableProduct k s u) (η : ℤ) :
    Continuous (nonZeroFourierProdCoeff k u η) := by
  by_cases hη : η = 0
  · subst hη
    have heq : nonZeroFourierProdCoeff k u 0 = fun _ ↦ (0 : ℂ) :=
      funext fun t ↦ nonZeroFourierProdCoeff_zero k u t
    rw [heq]
    exact continuous_const
  · have heq : nonZeroFourierProdCoeff k u η =
        fun t ↦ ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, ∏ i, u i (ξ.1 i) t :=
      funext fun t ↦ nonZeroFourierProdCoeff_of_ne_zero k u hη t
    rw [heq]
    have hη_pos : (0 : ℝ) < |(η : ℝ)| ^ s := by
      have : (0 : ℝ) < |(η : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hη)
      exact Real.rpow_pos_of_pos this s
    have hfib : Summable fun ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦
        ‖∏ i, u i (ξ.1 i)‖ := by
      have hsub := hu.subtype (fun ξ : Fin k → ℤ ↦ ∑ i, ξ i = η)
      have hmul := hsub.mul_right (|(η : ℝ)| ^ s)⁻¹
      refine hmul.congr fun ξ ↦ ?_
      have hsum : ∑ i, ξ.1 i = η := ξ.2
      change (if ∑ i, ξ.1 i = 0 then (0 : ℝ) else
          ‖∏ i, u i (ξ.1 i)‖ * |((∑ i, ξ.1 i : ℤ) : ℝ)| ^ s) * (|(η : ℝ)| ^ s)⁻¹ =
        ‖∏ i, u i (ξ.1 i)‖
      rw [hsum]
      simp only [hη, ↓reduceIte, mul_inv_cancel_right₀ hη_pos.ne']
    refine continuous_tsum (fun ξ ↦ ?_) hfib (fun ξ t ↦ ?_)
    · fun_prop
    · have hval : (∏ i, u i (ξ.1 i)) t = ∏ i, u i (ξ.1 i) t := by
        simp [Finset.prod_apply]
      rw [← hval]
      exact ContinuousMap.norm_coe_le_norm (∏ i, u i (ξ.1 i)) t

/-- Bundled continuous-in-time Fourier coefficient family of $\mathbb{P}_{\neq 0}(u_1 \cdots u_k)$
under `IsAbsSummableProduct`. -/
def nonZeroFourierProd {k : ℕ} {s : ℝ} {u : Fin k → TimeCoeff}
    (hu : IsAbsSummableProduct k s u) : TimeCoeff :=
  fun η ↦ ⟨nonZeroFourierProdCoeff k u η, continuous_nonZeroFourierProdCoeff hu η⟩

@[simp]
theorem nonZeroFourierProd_apply {k : ℕ} {s : ℝ} {u : Fin k → TimeCoeff}
    (hu : IsAbsSummableProduct k s u) (η : ℤ) (t : TimeIcc) :
    nonZeroFourierProd hu η t = nonZeroFourierProdCoeff k u η t := by
  rfl

/-- Stationary (time-independent) version of absolute Fourier summability (`\label{def:paras}`,
used in `\label{lem:absolute-implies-paraproduct}` and `\label{thm:stat-gkdv-flex}`). -/
def IsAbsSummableStationaryProduct (k : ℕ) (s : ℝ) (f : Fin k → ℤ → ℂ) : Prop :=
  Summable fun ξ : Fin k → ℤ ↦
    if (∑ i, ξ i) = 0 then (0 : ℝ)
    else (∏ i, ‖f i (ξ i)‖) * |((∑ i, ξ i : ℤ) : ℝ)| ^ s

/-- Stationary nonzero-mode $k$-fold Fourier product coefficient at frequency `η`. -/
def nonZeroStationaryProdCoeff (k : ℕ) (f : Fin k → ℤ → ℂ) (η : ℤ) : ℂ :=
  if η = 0 then 0
  else ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, ∏ i, f i (ξ.1 i)

theorem isAbsSummableStationaryProduct_def (k : ℕ) (s : ℝ) (f : Fin k → ℤ → ℂ) :
    IsAbsSummableStationaryProduct k s f ↔
      Summable fun ξ : Fin k → ℤ ↦
        if (∑ i, ξ i) = 0 then (0 : ℝ)
        else (∏ i, ‖f i (ξ i)‖) * |((∑ i, ξ i : ℤ) : ℝ)| ^ s :=
  Iff.rfl

theorem nonZeroStationaryProdCoeff_zero (k : ℕ) (f : Fin k → ℤ → ℂ) :
    nonZeroStationaryProdCoeff k f 0 = 0 := by
  simp [nonZeroStationaryProdCoeff]

theorem nonZeroStationaryProdCoeff_of_ne_zero (k : ℕ) (f : Fin k → ℤ → ℂ) {η : ℤ} (hη : η ≠ 0) :
    nonZeroStationaryProdCoeff k f η =
      ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, ∏ i, f i (ξ.1 i) := by
  simp [nonZeroStationaryProdCoeff, hη]

/-! ### 6. Weak Singular Solutions and Dispersive Variants -/

/-- Real Parseval pairing $\langle a, b \rangle = \mathrm{Re} \sum_{\xi \in \mathbb{Z}}
\hat{a}(\xi) \overline{\hat{b}(\xi)}$ on Fourier coefficients. -/
def fourierPairing (a b : ℤ → ℂ) : ℝ :=
  (∑' ξ : ℤ, a ξ * starRingEnd ℂ (b ξ)).re

/-- Homogeneous Parseval pairing $\langle a, b \rangle_{\dot{H}} = \mathrm{Re}
\sum_{\xi \neq 0} \hat{a}(\xi) \overline{\hat{b}(\xi)}$. -/
def dotFourierPairing (a b : ℤ → ℂ) : ℝ :=
  (∑' ξ : ℤ, if ξ = 0 then (0 : ℂ) else a ξ * starRingEnd ℂ (b ξ)).re

theorem fourierPairing_def (a b : ℤ → ℂ) :
    fourierPairing a b = (∑' ξ : ℤ, a ξ * starRingEnd ℂ (b ξ)).re := by
  rfl

theorem dotFourierPairing_def (a b : ℤ → ℂ) :
    dotFourierPairing a b =
      (∑' ξ : ℤ, if ξ = 0 then (0 : ℂ) else a ξ * starRingEnd ℂ (b ξ)).re := by
  rfl

/-- Odd real Fourier symbol of the Airy operator $\partial_x^3$:
$\widehat{\partial_x^3 f}(\xi) = i \ell_{\mathrm{gKdV}}(\xi) \hat{f}(\xi)$ with
$\ell_{\mathrm{gKdV}}(\xi) = -(2\pi \xi)^3$. -/
def gkdvSymbol (ξ : ℤ) : ℝ :=
  -((2 * Real.pi * (ξ : ℝ)) ^ 3)

/-- Odd real Fourier symbol of the periodic Benjamin–Ono operator $-\mathcal{H}\partial_x^2$:
$\ell_{\mathrm{gBO}}(\xi) = -(2\pi)^2 \xi |\xi|$. -/
def gboSymbol (ξ : ℤ) : ℝ :=
  -((2 * Real.pi) ^ 2 * (ξ : ℝ) * |(ξ : ℝ)|)

theorem gkdvSymbol_apply (ξ : ℤ) : gkdvSymbol ξ = -((2 * Real.pi * (ξ : ℝ)) ^ 3) := by
  rfl

theorem gboSymbol_apply (ξ : ℤ) : gboSymbol ξ = -((2 * Real.pi) ^ 2 * (ξ : ℝ) * |(ξ : ℝ)|) := by
  rfl

theorem gkdvSymbol_odd (ξ : ℤ) : gkdvSymbol (-ξ) = -gkdvSymbol ξ := by
  simp only [gkdvSymbol, Int.cast_neg]
  ring

theorem gboSymbol_odd (ξ : ℤ) : gboSymbol (-ξ) = -gboSymbol ξ := by
  simp only [gboSymbol, Int.cast_neg, abs_neg]
  ring

/-- Weak singular solution of periodic $k$-gKdV:
$u \in C([0, 1], H^s(\mathbb{T}))$ satisfies `IsAbsSummableProduct k s' (fun _ ↦ û)` for some
`s' : ℝ` and solves the weak singular identity against every smooth test function
$\phi \in C_c^\infty([0, 1) \times \mathbb{T})$. -/
def IsWeakSingularGKdVSol (k : ℕ) (σ : ℝ) (s : ℝ) (u₀ : RealCircleSobolev s)
    (u : C(TimeIcc, RealCircleSobolev s)) : Prop :=
  ∃ s' : ℝ, IsAbsSummableProduct k s' (fun _ ↦ sobolevFourierCoeff u) ∧
    ∀ φ : SmoothPeriodicTimeTestFun 1,
      (∫ t in (0 : ℝ)..1,
        if ht : t ∈ Set.Icc (0 : ℝ) 1 then
          fourierPairing (fun ξ ↦ (u ⟨t, ht⟩).toCircleSobolev.coeff ξ)
            (realFourierCoeff (φ.dt t)) +
          dotFourierPairing (fun ξ ↦ (u ⟨t, ht⟩).toCircleSobolev.coeff ξ)
            (realFourierCoeff (φ.dx 3 t)) +
          σ * dotFourierPairing
            (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ sobolevFourierCoeff u) η ⟨t, ht⟩)
            (realFourierCoeff (φ.dx 1 t))
        else 0) =
      - fourierPairing (fun ξ ↦ u₀.toCircleSobolev.coeff ξ) (realFourierCoeff (φ.eval 0))

/-- Weak singular solution of the generalized dispersive equation
$\partial_t u + \mathcal{L} u + \sigma \partial_x(u^k) = 0$ where
$\widehat{\mathcal{L} f}(\xi) = i \ell(\xi) \hat{f}(\xi)$. -/
def IsWeakSingularDispersiveSol (k : ℕ) (σ : ℝ) (ℓ : ℤ → ℝ) (s : ℝ)
    (u₀ : RealCircleSobolev s) (u : C(TimeIcc, RealCircleSobolev s)) : Prop :=
  ∃ s' : ℝ, IsAbsSummableProduct k s' (fun _ ↦ sobolevFourierCoeff u) ∧
    ∀ φ : SmoothPeriodicTimeTestFun 1,
      (∫ t in (0 : ℝ)..1,
        if ht : t ∈ Set.Icc (0 : ℝ) 1 then
          fourierPairing (fun ξ ↦ (u ⟨t, ht⟩).toCircleSobolev.coeff ξ)
            (realFourierCoeff (φ.dt t)) +
          dotFourierPairing (fun ξ ↦ (u ⟨t, ht⟩).toCircleSobolev.coeff ξ)
            (fun ξ ↦ I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t) ξ) +
          σ * dotFourierPairing
            (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ sobolevFourierCoeff u) η ⟨t, ht⟩)
            (realFourierCoeff (φ.dx 1 t))
        else 0) =
      - fourierPairing (fun ξ ↦ u₀.toCircleSobolev.coeff ξ) (realFourierCoeff (φ.eval 0))

/-- Equivalence between `IsWeakSingularDispersiveSol` with `gkdvSymbol` and
`IsWeakSingularGKdVSol`. -/
theorem isWeakSingularDispersiveSol_gkdvSymbol_iff (k : ℕ) (σ s : ℝ)
    (u₀ : RealCircleSobolev s) (u : C(TimeIcc, RealCircleSobolev s)) :
    IsWeakSingularDispersiveSol k σ gkdvSymbol s u₀ u ↔
      IsWeakSingularGKdVSol k σ s u₀ u := by
  have hdx3 : ∀ (φ : SmoothPeriodicTimeTestFun 1) (t : ℝ) (ξ : ℤ),
      realFourierCoeff (φ.dx 3 t) ξ =
        I * (gkdvSymbol ξ : ℂ) * realFourierCoeff (φ.eval t) ξ := by
    intro φ t ξ
    have h := ((testFunToSmoothSpacetime φ).slice t).realFourierCoeff_derivN 3 ξ
    have hcoeff : ((2 * Real.pi * I * (ξ : ℂ)) ^ 3) = I * (gkdvSymbol ξ : ℂ) := by
      simp only [gkdvSymbol, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_intCast]
      have hI3 : (I : ℂ) ^ 3 = -I := by
        rw [pow_succ, Complex.I_sq]
        ring
      calc (2 * (Real.pi : ℂ) * I * (ξ : ℂ)) ^ 3
          = (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 3 * (I : ℂ) ^ 3 := by ring
        _ = (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 3 * (-I) := by rw [hI3]
        _ = I * -((2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 3) := by ring
    have hev : ((testFunToSmoothSpacetime φ).slice t).eval = φ.eval t :=
      testFunToSmoothSpacetime_eval φ t
    have hdx : (((testFunToSmoothSpacetime φ).slice t).derivN 3).eval = φ.dx 3 t :=
      testFunToSmoothSpacetime_dx φ 3 t
    rw [hdx, hev, hcoeff] at h
    exact h
  simp only [IsWeakSingularDispersiveSol, IsWeakSingularGKdVSol]
  constructor <;> rintro ⟨s', hsum, hweak⟩ <;> refine ⟨s', hsum, fun φ ↦ ?_⟩
  · convert hweak φ using 2
    ext t
    split_ifs with ht
    · congr 2
      exact congrArg (dotFourierPairing _) (funext fun ξ ↦ hdx3 φ t ξ)
    · rfl
  · convert hweak φ using 2
    ext t
    split_ifs with ht
    · congr 2
      exact congrArg (dotFourierPairing _) (funext fun ξ ↦ (hdx3 φ t ξ).symm)
    · rfl

/-! ### 7. Relaxed Equation, Stationary Formulations & Christ Cutoffs -/

/-- Relaxed periodic $k$-gKdV equation $\partial_t u + \partial_{xxx} u + \sigma \partial_x(u^k)
= \partial_x E$ for smooth periodic spacetime functions `(u, E)`. -/
def IsRelaxedGKdVSol (k : ℕ) (σ : ℝ) (u E : SmoothSpacetimeFun) : Prop :=
  ∀ t x : ℝ,
    u.dt t (x : UnitCircle) + u.dx 3 t (x : UnitCircle) +
      σ * (k : ℝ) * (u.liftFun t x) ^ (k - 1) * u.dx 1 t (x : UnitCircle) =
    E.dx 1 t (x : UnitCircle)

/-- Classical distributional weak solution of stationary $k$-gKdV
$a u^{(3)} + b (u^k)' = 0$ for `u ∈ L^k(𝕋)`. -/
def IsWeakStationaryGKdVSol (k : ℕ) (a b : ℝ)
    (u : Lp ℝ (k : ℝ≥0∞) circleMeasure) : Prop :=
  ∀ ψ : SmoothPeriodicFun,
    -a * ∫ x : UnitCircle, (u : UnitCircle → ℝ) x * (ψ.derivN 3).eval x ∂circleMeasure -
      b * ∫ x : UnitCircle, ((u : UnitCircle → ℝ) x) ^ k * (ψ.derivN 1).eval x ∂circleMeasure =
    0

/-- Weak singular solution of stationary $k$-gKdV $a u^{(3)} + b (u^k)' = 0$
for a real-valued periodic distribution `u ∈ RealCircleSobolev s`. -/
def IsWeakSingularStationaryGKdVSol (k : ℕ) (a b s : ℝ) (u : RealCircleSobolev s) : Prop :=
  (∃ s₀ : ℝ, ∀ s' : ℝ, s₀ ≤ s' →
    IsAbsSummableStationaryProduct k (-s') (fun _ ↦ u.toCircleSobolev.coeff)) ∧
  ∀ ψ : SmoothPeriodicFun,
    -a * fourierPairing u.toCircleSobolev.coeff (realFourierCoeff (ψ.derivN 3).eval) -
      b * dotFourierPairing
        (nonZeroStationaryProdCoeff k (fun _ ↦ u.toCircleSobolev.coeff))
        (realFourierCoeff (ψ.derivN 1).eval) = 0

/-- A Christ Fourier cutoff sequence:
finite-support Fourier multipliers `m N : ℤ → ℂ` that are uniformly bounded and converge
pointwise to `1` as `N → ∞`. -/
def IsChristCutoffSeq (m : ℕ → ℤ → ℂ) : Prop :=
  (∀ N : ℕ, (Function.support (m N)).Finite) ∧
  (∃ M : ℝ, ∀ N : ℕ, ∀ ξ : ℤ, ‖m N ξ‖ ≤ M) ∧
  (∀ ξ : ℤ, Tendsto (fun N ↦ m N ξ) atTop (𝓝 (1 : ℂ)))

theorem isChristCutoffSeq_def (m : ℕ → ℤ → ℂ) :
    IsChristCutoffSeq m ↔
      (∀ N : ℕ, (Function.support (m N)).Finite) ∧
      (∃ M : ℝ, ∀ N : ℕ, ∀ ξ : ℤ, ‖m N ξ‖ ≤ M) ∧
      (∀ ξ : ℤ, Tendsto (fun N ↦ m N ξ) atTop (𝓝 (1 : ℂ))) :=
  Iff.rfl

/-- Definitional unfolding of `IsWeakSingularGKdVSol`. -/
theorem isWeakSingularGKdVSol_def (k : ℕ) (σ : ℝ) (s : ℝ) (u₀ : RealCircleSobolev s)
    (u : C(TimeIcc, RealCircleSobolev s)) :
    IsWeakSingularGKdVSol k σ s u₀ u ↔
      ∃ s' : ℝ, IsAbsSummableProduct k s' (fun _ ↦ sobolevFourierCoeff u) ∧
        ∀ φ : SmoothPeriodicTimeTestFun 1,
          (∫ t in (0 : ℝ)..1,
            if ht : t ∈ Set.Icc (0 : ℝ) 1 then
              fourierPairing (fun ξ ↦ (u ⟨t, ht⟩).toCircleSobolev.coeff ξ)
                (realFourierCoeff (φ.dt t)) +
              dotFourierPairing (fun ξ ↦ (u ⟨t, ht⟩).toCircleSobolev.coeff ξ)
                (realFourierCoeff (φ.dx 3 t)) +
              σ * dotFourierPairing
                (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ sobolevFourierCoeff u) η ⟨t, ht⟩)
                (realFourierCoeff (φ.dx 1 t))
            else 0) =
          - fourierPairing (fun ξ ↦ u₀.toCircleSobolev.coeff ξ) (realFourierCoeff (φ.eval 0)) :=
  Iff.rfl

/-- Definitional unfolding of `IsWeakSingularDispersiveSol`. -/
theorem isWeakSingularDispersiveSol_def (k : ℕ) (σ : ℝ) (ℓ : ℤ → ℝ) (s : ℝ)
    (u₀ : RealCircleSobolev s) (u : C(TimeIcc, RealCircleSobolev s)) :
    IsWeakSingularDispersiveSol k σ ℓ s u₀ u ↔
      ∃ s' : ℝ, IsAbsSummableProduct k s' (fun _ ↦ sobolevFourierCoeff u) ∧
        ∀ φ : SmoothPeriodicTimeTestFun 1,
          (∫ t in (0 : ℝ)..1,
            if ht : t ∈ Set.Icc (0 : ℝ) 1 then
              fourierPairing (fun ξ ↦ (u ⟨t, ht⟩).toCircleSobolev.coeff ξ)
                (realFourierCoeff (φ.dt t)) +
              dotFourierPairing (fun ξ ↦ (u ⟨t, ht⟩).toCircleSobolev.coeff ξ)
                (fun ξ ↦ I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t) ξ) +
              σ * dotFourierPairing
                (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ sobolevFourierCoeff u) η ⟨t, ht⟩)
                (realFourierCoeff (φ.dx 1 t))
            else 0) =
          - fourierPairing (fun ξ ↦ u₀.toCircleSobolev.coeff ξ) (realFourierCoeff (φ.eval 0)) :=
  Iff.rfl

/-- Definitional unfolding of `IsRelaxedGKdVSol`. -/
theorem isRelaxedGKdVSol_def (k : ℕ) (σ : ℝ) (u E : SmoothSpacetimeFun) :
    IsRelaxedGKdVSol k σ u E ↔
      ∀ t x : ℝ,
        u.dt t (x : UnitCircle) + u.dx 3 t (x : UnitCircle) +
          σ * (k : ℝ) * (u.liftFun t x) ^ (k - 1) * u.dx 1 t (x : UnitCircle) =
        E.dx 1 t (x : UnitCircle) :=
  Iff.rfl

/-- Definitional unfolding of `IsWeakStationaryGKdVSol`. -/
theorem isWeakStationaryGKdVSol_def (k : ℕ) (a b : ℝ)
    (u : Lp ℝ (k : ℝ≥0∞) circleMeasure) :
    IsWeakStationaryGKdVSol k a b u ↔
      ∀ ψ : SmoothPeriodicFun,
        -a * ∫ x : UnitCircle, (u : UnitCircle → ℝ) x * (ψ.derivN 3).eval x ∂circleMeasure -
          b * ∫ x : UnitCircle,
            ((u : UnitCircle → ℝ) x) ^ k * (ψ.derivN 1).eval x ∂circleMeasure =
        0 :=
  Iff.rfl

/-- Definitional unfolding of `IsWeakSingularStationaryGKdVSol`. -/
theorem isWeakSingularStationaryGKdVSol_def (k : ℕ) (a b s : ℝ) (u : RealCircleSobolev s) :
    IsWeakSingularStationaryGKdVSol k a b s u ↔
      (∃ s₀ : ℝ, ∀ s' : ℝ, s₀ ≤ s' →
        IsAbsSummableStationaryProduct k (-s') (fun _ ↦ u.toCircleSobolev.coeff)) ∧
      ∀ ψ : SmoothPeriodicFun,
        -a * fourierPairing u.toCircleSobolev.coeff (realFourierCoeff (ψ.derivN 3).eval) -
          b * dotFourierPairing
            (nonZeroStationaryProdCoeff k (fun _ ↦ u.toCircleSobolev.coeff))
            (realFourierCoeff (ψ.derivN 1).eval) = 0 :=
  Iff.rfl

end Papers.arxiv_2606_06916
