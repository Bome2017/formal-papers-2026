module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boumediene Hamzi, Houman Owhadi, Umesh Vaidya, "Kernel Methods for Some Transport Equations with
Application to Learning Kernels for the Approximation of Koopman Eigenfunctions: A Unified Approach
via Variational Methods, Green's Functions and the Method of Characteristics", arXiv:2603.06872
(2026-03-06, v1), https://arxiv.org/abs/2603.06872v1. Original paper copyright (c) 2026 Boumediene
Hamzi, Houman Owhadi, Umesh Vaidya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
proofs, and formalization notes translated into Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2603_06872.PathIntegralKernel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Complex-Parameter Characteristic Coordinate Kernels and Forward Path Integrals

Formalization under standard Lean axioms of complex-eigenvalue (`lam : ℂ`, `0 < lam.re`)
characteristic-coordinate reproducing kernels, complex rank-one Kolmogorov RKHS geometry,
refutation of unconjugated complex product kernels, backward Laplace coordinates, repaired forward
Deka–Vaidya complex path-integral eigenfunctions, and a 2D nonlinear spiral-source witness for
`arXiv:2603.06872v1` (`namespace Papers.arxiv_2603_06872`).

## Source correspondence and errata

* `main_koopman.tex` (`arXiv:2603.06872v1`, lines 1337–1547): complex-parameter (`lam ∈ ℂ`, `0 <
  lam.re`)
  statements in `\label{thm:char-kernel}` and `\label{thm:truncated-characteristic-kernel}`, plus
  repaired forward Deka–Vaidya complex eigenfunctions and a 2D spiral-source witness.
* For complex `lam ∈ ℂ` (`0 < lam.re`) with `(ξ x₀).im ≠ 0`, the literal unconjugated product
  `K(x, y) = ξ(x) ξ(y)` (lines 1345 & 1450) fails `Matrix.PosSemidef`
  (`unconjugatedRankOne_not_posSemidef`, `spiralSource2d_complex_pathIntegral_witness`), whereas
  `rankOneKernel ξ x y = ξ x * conj(ξ y)` is Hermitian and positive semidefinite.
-/

public section
noncomputable section
namespace Papers.arxiv_2603_06872
open ComplexConjugate Dynamics.Semigroup Filter InnerProductSpace MeasureTheory RKHS Set Topology
open scoped BigOperators ComplexOrder InnerProductSpace Interval NNReal

private lemma hasDerivAt_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {f' g' : F} {x : ℝ} (hf : HasDerivAt f f' x)
    (hfg : ∀ t, f t = g t) (hd : f' = g') : HasDerivAt g g' x := by
  rw [← hd]; exact hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ (hfg t).symm)
private lemma setIntegral_Ioi_add_right_complex (g : ℝ → ℂ) (t : ℝ) :
    (∫ s in Ioi (0 : ℝ), g (s + t)) = ∫ u in Ioi t, g u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_sub_right_eq_self _ t,
    ← integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [indicator_apply, sub_pos])
private lemma setIntegral_Iic_add_right_complex (g : ℝ → ℂ) (t : ℝ) :
    (∫ s in Iic (0 : ℝ), g (s + t)) = ∫ u in Iic t, g u := by
  rw [← integral_indicator measurableSet_Iic, ← integral_sub_right_eq_self _ t,
    ← integral_indicator measurableSet_Iic]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
    simp [indicator_apply])
private lemma setIntegral_Ioi_neg_complex (g : ℝ → ℂ) :
    (∫ t in Ioi (0 : ℝ), g (-t)) = ∫ s in Iic (0 : ℝ), g s := by
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Ioi,
    ← integral_neg_eq_self, ← integral_indicator measurableSet_Iio]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by simp [indicator_apply])
private lemma norm_complexExp_mul_ofReal (z : ℂ) (s : ℝ) :
    ‖Complex.exp (z * s)‖ = Real.exp (z.re * s) := by rw [Complex.norm_exp]; simp [Complex.mul_re]
private lemma continuous_complexExp_mul_ofReal (z : ℂ) :
    Continuous (fun s : ℝ ↦ Complex.exp (z * s)) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
private lemma hasDerivAt_complexExp_mul_ofReal (c : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (c * r)) (c * Complex.exp (c * t)) t := by
  have hlin : HasDerivAt (fun r : ℝ ↦ c * (r : ℂ)) c t := hasDerivAt_congr
    ((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul c) (fun _ ↦ rfl) (by simp)
  exact hasDerivAt_congr (((Complex.hasDerivAt_exp (c * t)).hasFDerivAt.restrictScalars
    ℝ).comp_hasDerivAt t hlin) (fun _ ↦ rfl) (by simp)
private lemma tendsto_const_mul_exp_neg_atTop {r : ℝ} (hr : 0 < r) (C : ℝ) :
    Tendsto (fun T : ℝ ↦ C * Real.exp (-r * T)) atTop (𝓝 0) := by
  have hc := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))).const_mul C
  rw [mul_zero] at hc; exact hc.congr fun _ ↦ rfl

/-! ### 1. Complex Rank-One Kolmogorov RKHS and Unconjugated Product Counterexample -/

section ComplexRankOneRKHS
private abbrev Kolm {X : Type*} (ξ : X → ℂ) :=
  Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)

/-- Hermitian symmetry of `rankOneKernel`: `rankOneKernel ξ x y = star (rankOneKernel ξ y x)`. -/
theorem rankOneKernel_hermitian {X 𝕜 : Type*} [RCLike 𝕜] (ξ : X → 𝕜) (x y : X) :
    rankOneKernel ξ x y = star (rankOneKernel ξ y x) := by
  rw [rankOneKernel_apply, rankOneKernel_apply, star_mul', RCLike.star_def,
    RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
private lemma kerFun_rankOneKernel_complex_apply {X : Type*} (ξ : X → ℂ) (y x : X) :
    kerFun (Kolm ξ) y 1 x = ξ x * star (ξ y) := by
  rw [kerFun_apply, thm1_forward (posSemidef_rankOneKernel ξ) x y, rankOneKernel_apply,
    RCLike.star_def]
private lemma smul_inv_star_kerFun_apply {X : Type*} {ξ : X → ℂ} {x₀ : X} (hx₀ : ξ x₀ ≠ 0)
    (c : ℂ) (x : X) : (c • ((star (ξ x₀))⁻¹ • kerFun (Kolm ξ) x₀ 1)) x = c * ξ x := by
  rw [coe_smul, coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    kerFun_rankOneKernel_complex_apply]
  have hstar : star (ξ x₀) ≠ 0 := star_ne_zero.mpr hx₀; field_simp [hstar]

/-- Every `f` in the complex Kolmogorov RKHS of `rankOneKernel ξ` (`ξ x₀ ≠ 0`) is a multiple of
`kerFun _ x₀ 1` and evaluates pointwise to `x ↦ (f x₀ / ξ x₀) * ξ x`. -/
theorem kolmogorovSpace_rankOneKernel_complex_eq_smul {X : Type*} {ξ : X → ℂ} {x₀ : X}
    (hx₀ : ξ x₀ ≠ 0) (f : Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)) :
    let H := Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)
    f = ((f x₀ / ξ x₀) * (star (ξ x₀))⁻¹) • kerFun H x₀ 1 ∧
      ∀ x : X, f x = (f x₀ / ξ x₀) * ξ x := by
  intro H; have hstar : star (ξ x₀) ≠ 0 := star_ne_zero.mpr hx₀
  have hker (y : X) : kerFun H y 1 = (star (ξ y) / star (ξ x₀)) • kerFun H x₀ 1 := RKHS.ext
    fun x ↦ by rw [coe_smul, Pi.smul_apply, smul_eq_mul, kerFun_rankOneKernel_complex_apply,
      kerFun_rankOneKernel_complex_apply]; field_simp [hstar]
  have hrep (y : X) : ⟪kerFun H y 1, f⟫_ℂ = f y := by simp [kerFun_inner]
  have hval (x : X) : f x = (f x₀ / ξ x₀) * ξ x := by
    rw [← hrep x, hker x, inner_smul_left, ← RCLike.star_def, star_div₀, star_star, star_star,
      hrep x₀]; field_simp [hx₀]
  exact ⟨RKHS.ext fun x ↦ by rw [hval x, ← smul_smul, smul_inv_star_kerFun_apply hx₀], hval⟩
private lemma norm_inv_star_smul_kerFun_complex {X : Type*} {ξ : X → ℂ} {x₀ : X} (hx₀ : ξ x₀ ≠ 0) :
    ‖(star (ξ x₀))⁻¹ • kerFun (Kolm ξ) x₀ 1‖ = 1 := by
  have hk : ‖kerFun (Kolm ξ) x₀ 1‖ = ‖ξ x₀‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_kerFun_one,
      thm1_forward (posSemidef_rankOneKernel ξ) x₀ x₀, rankOneKernel_apply, RCLike.mul_conj,
      ← RCLike.ofReal_pow, RCLike.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_smul, norm_inv, norm_star, hk, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]

/-- Complex linear isometric equivalence `ℂ ≃ₗᵢ[ℂ] KolmogorovSpace (posSemidef_rankOneKernel ξ)`
sending `c` to `c • ((star (ξ x₀))⁻¹ • kerFun _ x₀ 1)` (evaluating pointwise to `x ↦ c * ξ x`). -/
def kolmogorovSpaceRankOneComplexEquiv {X : Type*} {ξ : X → ℂ} {x₀ : X} (hx₀ : ξ x₀ ≠ 0) :
    ℂ ≃ₗᵢ[ℂ] Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun c : ℂ ↦ c • ((star (ξ x₀))⁻¹ • kerFun (Kolm ξ) x₀ 1)
      invFun := fun f ↦ f x₀ / ξ x₀
      map_add' := fun a b ↦ add_smul a b _
      map_smul' := fun a b ↦ by simp [mul_smul]
      left_inv := fun c ↦ by dsimp only; rw [smul_inv_star_kerFun_apply hx₀,
        mul_div_cancel_right₀ _ hx₀]
      right_inv := fun f ↦ by dsimp only; rw [smul_smul]; exact
        (kolmogorovSpace_rankOneKernel_complex_eq_smul hx₀ f).1.symm }
    (fun c ↦ by rw [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, norm_smul,
      norm_inv_star_smul_kerFun_complex hx₀, mul_one])
    (fun f ↦ by
      change ‖f x₀ / ξ x₀‖ ≤ ‖f‖
      have heq : (f x₀ / ξ x₀) • ((star (ξ x₀))⁻¹ • kerFun (Kolm ξ) x₀ 1) = f := by
        rw [smul_smul]; exact (kolmogorovSpace_rankOneKernel_complex_eq_smul hx₀ f).1.symm
      conv_rhs => rw [← heq, norm_smul, norm_inv_star_smul_kerFun_complex hx₀, mul_one])
@[simp, grind =] theorem kolmogorovSpaceRankOneComplexEquiv_apply {X : Type*} {ξ : X → ℂ} {x₀ : X}
    (hx₀ : ξ x₀ ≠ 0) (c : ℂ) (x : X) : kolmogorovSpaceRankOneComplexEquiv hx₀ c x = c * ξ x :=
  smul_inv_star_kerFun_apply hx₀ c x
/-- Exact Hermitian RKHS inner product `⟪c₁ • φ_ξ, c₂ • φ_ξ⟫_ℂ = star c₁ * c₂`. -/
theorem inner_kolmogorovSpaceRankOneComplexEquiv_smul {X : Type*} {ξ : X → ℂ} {x₀ : X}
    (hx₀ : ξ x₀ ≠ 0) (c₁ c₂ : ℂ) :
    let φξ := kolmogorovSpaceRankOneComplexEquiv hx₀ 1
    ⟪c₁ • φξ, c₂ • φξ⟫_ℂ = star c₁ * c₂ := by
  intro φξ
  have h1 : c₁ • φξ = kolmogorovSpaceRankOneComplexEquiv hx₀ c₁ := by
    rw [← (kolmogorovSpaceRankOneComplexEquiv hx₀).map_smul, smul_eq_mul, mul_one]
  have h2 : c₂ • φξ = kolmogorovSpaceRankOneComplexEquiv hx₀ c₂ := by
    rw [← (kolmogorovSpaceRankOneComplexEquiv hx₀).map_smul, smul_eq_mul, mul_one]
  rw [h1, h2, (kolmogorovSpaceRankOneComplexEquiv hx₀).inner_map_map, RCLike.inner_apply,
    ← RCLike.star_def, mul_comm]
/-- For any nonzero `ξ : X → ℂ`, the Kolmogorov RKHS of `rankOneKernel ξ` has `ℂ`-finrank `1`. -/
theorem finrank_kolmogorovSpace_rankOneKernel_complex {X : Type*} {ξ : X → ℂ}
    (hξ : ∃ x₀ : X, ξ x₀ ≠ 0) :
    Module.finrank ℂ (Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)) = 1 := by
  obtain ⟨x₀, hx₀⟩ := hξ
  rw [← (kolmogorovSpaceRankOneComplexEquiv hx₀).toLinearEquiv.finrank_eq, Module.finrank_self]
/-- Continuity of every element of `KolmogorovSpace (posSemidef_rankOneKernel ξ)` when `ξ` is
continuous. -/
theorem continuous_of_mem_kolmogorovSpace_rankOneKernel_complex {X : Type*} [TopologicalSpace X]
    {ξ : X → ℂ} (hξ : Continuous ξ)
    (f : Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξ)) : Continuous f := by
  by_cases h : ∃ x₀ : X, ξ x₀ ≠ 0
  · obtain ⟨x₀, hx₀⟩ := h
    exact (funext (kolmogorovSpace_rankOneKernel_complex_eq_smul hx₀ f).2) ▸
      (continuous_const.mul hξ)
  · push Not at h
    have hzero : (f : X → ℂ) = 0 := funext fun x ↦ by
      have hk0 : kerFun (Kolm ξ) x 1 = 0 := RKHS.ext fun y ↦ by
        rw [kerFun_rankOneKernel_complex_apply, h y, zero_mul, coe_zero, Pi.zero_apply]
      rw [← show ⟪kerFun (Kolm ξ) x 1, f⟫_ℂ = f x by simp [kerFun_inner], hk0, inner_zero_left,
        Pi.zero_apply]
    exact hzero ▸ continuous_const
/-- Refutation of the unconjugated complex product kernel `K(x, y) = ξ x * ξ y` whenever
`(ξ x₀).im ≠ 0`. -/
theorem unconjugatedRankOne_not_posSemidef {X : Type*} {ξ : X → ℂ} {x₀ : X}
    (him : (ξ x₀).im ≠ 0) : ¬ Matrix.PosSemidef (fun x y : X ↦ ξ x * ξ y) := by
  intro hpsd
  have h1 := (TauCeti.posSemidef_iff_finite_sum.{0, _, 0}.mp hpsd).2 (![x₀] : Fin 1 → X) ![1]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, star_one, one_mul, mul_one,
    Complex.nonneg_iff, Complex.mul_re, Complex.mul_im] at h1
  nlinarith [h1.1, h1.2, sq_pos_of_ne_zero him]
end ComplexRankOneRKHS

/-! ### 2. Complex Backward Laplace Coordinates, Truncation Bounds, and Orbit Discrepancy -/

section ComplexCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℂ} {fnl : E → E} {φ : ℝ → E → E} {lam : ℂ}

private lemma rankOneKernel_complex_props {X : Type*} [TopologicalSpace X] {ξ : X → ℂ}
    (hξ : Continuous ξ) : (∀ x y : X, rankOneKernel ξ x y = star (rankOneKernel ξ y x)) ∧
      Continuous (Function.uncurry (rankOneKernel ξ)) ∧ Matrix.PosSemidef (rankOneKernel ξ) :=
  ⟨rankOneKernel_hermitian ξ, continuous_rankOneKernel hξ, posSemidef_rankOneKernel ξ⟩
private lemma hasDerivAt_w_orbit {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_ode : HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ 0 x)) 0) :
    HasDerivAt (fun t : ℝ ↦ w (φ t x)) (lam * w x + w (fnl x)) 0 := by
  have hwE : w (E_lin x) = lam * w x := by simpa [smul_eq_mul] using DFunLike.congr_fun hw x
  refine hasDerivAt_congr (w.hasFDerivAt.comp_hasDerivAt 0 hφ_ode) (fun _ ↦ rfl) ?_
  rw [hφ0, show F x = E_lin x + fnl x by rw [hfnl]; abel, map_add, hwE]
private lemma hasDerivAt_orbit_fderiv {ξ : E → ℂ} {x : E} (hφ0 : φ 0 x = x)
    (hφ_ode : HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ 0 x)) 0) (hdiff : DifferentiableAt ℝ ξ x) :
    HasDerivAt (fun t : ℝ ↦ ξ (φ t x)) (fderiv ℝ ξ x (F x)) 0 := by
  have hfd : HasFDerivAt ξ (fderiv ℝ ξ x) (φ 0 x) := by rw [hφ0]; exact hdiff.hasFDerivAt
  exact hasDerivAt_congr (hfd.comp_hasDerivAt 0 (hasDerivAt_congr hφ_ode (fun _ ↦ rfl)
    (by rw [hφ0]))) (fun _ ↦ rfl) rfl
private lemma hasDerivAt_w_add_exp_neg_mul {x : E} {J : ℝ → ℂ} {J' : ℂ}
    (hw : w.comp E_lin = lam • w) (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_ode : HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ 0 x)) 0) (hJ : HasDerivAt J J' 0) :
    HasDerivAt (fun t : ℝ ↦ w (φ t x) + Complex.exp (-lam * t) * J t)
      (lam * (w x + J 0) + J' + w (fnl x) - 2 * lam * J 0) 0 := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-lam * t)) (-lam) 0 :=
    hasDerivAt_congr (hasDerivAt_complexExp_mul_ofReal (-lam) 0) (fun _ ↦ rfl) (by simp)
  refine hasDerivAt_congr ((hasDerivAt_w_orbit hw hfnl hφ0 hφ_ode).add (hexp.mul hJ))
    (fun _ ↦ rfl) ?_
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]; ring

/-- Infinite-horizon complex backward Laplace coordinate on `(-∞, 0]`. -/
def paperCharCoordComplex (w : E →L[ℝ] ℂ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℂ) (x : E) : ℂ :=
  w x + ∫ s in Iic (0 : ℝ), Complex.exp (lam * s) * w (fnl (φ s x))
theorem paperCharCoordComplex_def (w : E →L[ℝ] ℂ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℂ) (x : E) :
    paperCharCoordComplex w fnl φ lam x =
      w x + ∫ s in Iic (0 : ℝ), Complex.exp (lam * s) * w (fnl (φ s x)) := by rfl
@[simp, grind =] theorem paperCharCoordComplex_apply (w : E →L[ℝ] ℂ) (fnl : E → E) (φ : ℝ → E → E)
    (lam : ℂ) (x : E) : paperCharCoordComplex w fnl φ lam x =
      w x + ∫ s in Iic (0 : ℝ), Complex.exp (lam * s) * w (fnl (φ s x)) := by rfl
/-- Finite-horizon complex backward Laplace coordinate on `[-T, 0]`. -/
def paperTruncCharCoordComplex (w : E →L[ℝ] ℂ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℂ) (T : ℝ)
    (x : E) : ℂ := w x + ∫ s in Icc (-T) (0 : ℝ), Complex.exp (lam * s) * w (fnl (φ s x))
theorem paperTruncCharCoordComplex_def (w : E →L[ℝ] ℂ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℂ)
    (T : ℝ) (x : E) : paperTruncCharCoordComplex w fnl φ lam T x =
      w x + ∫ s in Icc (-T) (0 : ℝ), Complex.exp (lam * s) * w (fnl (φ s x)) := by rfl
@[simp, grind =] theorem paperTruncCharCoordComplex_apply (w : E →L[ℝ] ℂ) (fnl : E → E)
    (φ : ℝ → E → E) (lam : ℂ) (T : ℝ) (x : E) : paperTruncCharCoordComplex w fnl φ lam T x =
      w x + ∫ s in Icc (-T) (0 : ℝ), Complex.exp (lam * s) * w (fnl (φ s x)) := by rfl

private lemma integrableOn_exp_mul_Iic_real {a r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (r * s)) (Iic a) :=
  (((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    (exp_neg_integrableOn_Ioi (-a) hr)).comp_neg_Iic (c := a)).congr_fun
    (fun s _ ↦ by simp [mul_neg]) measurableSet_Iic
private lemma integral_exp_mul_Iic_real {a r : ℝ} (hr : 0 < r) :
    ∫ s in Iic a, Real.exp (r * s) = Real.exp (r * a) / r := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (r * s) / r
  have hderiv : ∀ s ∈ Iic a, HasDerivAt g (Real.exp (r * s)) s := fun s _ ↦ hasDerivAt_congr
    (((Real.hasDerivAt_exp (r * s)).comp s ((hasDerivAt_id s).const_mul r)).div_const r)
    (fun _ ↦ rfl) (by field_simp [hr.ne'])
  have htend : Tendsto g atBot (𝓝 0) := by
    rw [show (0 : ℝ) = 0 / r by simp]
    exact ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hr)).div_const r).congr
      fun _ ↦ rfl
  simpa only [g, sub_zero] using
    integral_Iic_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_mul_Iic_real hr) htend

/-- Integrability on `(-∞, 0]` of `s ↦ Complex.exp (lam * s) * w (fnl (φ s x))` (`0 < lam.re`). -/
theorem integrableOn_paperCharCoordComplex {M : ℝ} {x : E} (hlam : 0 < lam.re)
    (hcont : ContinuousOn (fun s : ℝ ↦ w (fnl (φ s x))) (Iic (0 : ℝ)))
    (hbound : ∀ s ≤ (0 : ℝ), ‖w (fnl (φ s x))‖ ≤ M) :
    IntegrableOn (fun s : ℝ ↦ Complex.exp (lam * s) * w (fnl (φ s x))) (Iic (0 : ℝ)) := by
  refine ((integrableOn_exp_mul_Iic_real (a := 0) hlam).const_mul M).mono'
    (((continuous_complexExp_mul_ofReal lam).continuousOn.mul hcont).aestronglyMeasurable
      measurableSet_Iic) ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ ?_)
  rw [norm_mul, norm_complexExp_mul_ofReal, mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound s hs) (Real.exp_pos _).le

private lemma continuousOn_setIntegral_complexExp_mul {M : ℝ} {Ω : Set E} {S : Set ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Iic (0 : ℝ)) (hlam : 0 < lam.re)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ w (fnl (φ p.1 p.2))) (Iic (0 : ℝ) ×ˢ Ω))
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), ‖w (fnl (φ s x))‖ ≤ M) :
    ContinuousOn (fun x : E ↦ ∫ s in S, Complex.exp (lam * s) * w (fnl (φ s x))) Ω := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]; intro x₀
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict S)
    (fun s : ℝ ↦ M * Real.exp (lam.re * s)) (Filter.Eventually.of_forall fun x ↦
      ((continuous_complexExp_mul_ofReal lam).continuousOn.mul
        (hcont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦
          ⟨hsub hs, x.2⟩)).aestronglyMeasurable hS)
    (Filter.Eventually.of_forall fun x ↦ (ae_restrict_mem hS).mono fun s hs ↦ by
      rw [norm_mul, norm_complexExp_mul_ofReal, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound x.1 x.2 s (hsub hs)) (Real.exp_pos _).le)
    (((integrableOn_exp_mul_Iic_real (a := 0) hlam).mono_set hsub).const_mul M)
    ((ae_restrict_mem hS).mono fun s hs ↦
      (continuous_const.mul (hcont.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun x ↦ ⟨hsub hs, x.2⟩)).tendsto x₀)

/-- Continuity of `paperCharCoordComplex` on `Ω` when `0 < lam.re`. -/
theorem continuousOn_paperCharCoordComplex {M : ℝ} {Ω : Set E} (hlam : 0 < lam.re)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ w (fnl (φ p.1 p.2))) (Iic (0 : ℝ) ×ˢ Ω))
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), ‖w (fnl (φ s x))‖ ≤ M) :
    ContinuousOn (paperCharCoordComplex w fnl φ lam) Ω :=
  w.continuous.continuousOn.add
    (continuousOn_setIntegral_complexExp_mul measurableSet_Iic Subset.rfl hlam hcont hbound)
/-- Continuity of `paperTruncCharCoordComplex` on `Ω` when `0 < lam.re`. -/
theorem continuousOn_paperTruncCharCoordComplex {T M : ℝ} {Ω : Set E} (hlam : 0 < lam.re)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ w (fnl (φ p.1 p.2))) (Iic (0 : ℝ) ×ˢ Ω))
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), ‖w (fnl (φ s x))‖ ≤ M) :
    ContinuousOn (paperTruncCharCoordComplex w fnl φ lam T) Ω :=
  w.continuous.continuousOn.add
    (continuousOn_setIntegral_complexExp_mul measurableSet_Icc Icc_subset_Iic_self hlam hcont
      hbound)
/-- Hermitian symmetry, continuity, and positive semidefiniteness of `rankOneKernel` built from
`paperCharCoordComplex` on `Ω`. -/
theorem paperCharKernelComplex_properties {M : ℝ} {Ω : Set E} (hlam : 0 < lam.re)
    (hfnl : Continuous fnl) (hφ : Continuous (Function.uncurry φ))
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), ‖w (fnl (φ s x))‖ ≤ M) :
    let ξ : Ω → ℂ := fun x ↦ paperCharCoordComplex w fnl φ lam x.1
    (∀ x y : Ω, rankOneKernel ξ x y = star (rankOneKernel ξ y x)) ∧
      Continuous (Function.uncurry (rankOneKernel ξ)) ∧ Matrix.PosSemidef (rankOneKernel ξ) :=
  rankOneKernel_complex_props (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_paperCharCoordComplex hlam (w.continuous.comp (hfnl.comp hφ)).continuousOn
      hbound))
/-- Hermitian symmetry, continuity, and positive semidefiniteness of `rankOneKernel` built from
`paperTruncCharCoordComplex` on `Ω`. -/
theorem paperTruncCharKernelComplex_properties {T M : ℝ} {Ω : Set E} (hlam : 0 < lam.re)
    (hfnl : Continuous fnl) (hφ : Continuous (Function.uncurry φ))
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), ‖w (fnl (φ s x))‖ ≤ M) :
    let ξT : Ω → ℂ := fun x ↦ paperTruncCharCoordComplex w fnl φ lam T x.1
    (∀ x y : Ω, rankOneKernel ξT x y = star (rankOneKernel ξT y x)) ∧
      Continuous (Function.uncurry (rankOneKernel ξT)) ∧ Matrix.PosSemidef (rankOneKernel ξT) :=
  rankOneKernel_complex_props (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_paperTruncCharCoordComplex (T := T) hlam
      (w.continuous.comp (hfnl.comp hφ)).continuousOn hbound))
/-- Exponential truncation error bound for `paperTruncCharCoordComplex` (`0 < lam.re`, `0 ≤ T`). -/
theorem norm_paperTruncCharCoordComplex_sub_le {T M : ℝ} {x : E} (hlam : 0 < lam.re) (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun s : ℝ ↦ w (fnl (φ s x))) (Iic (0 : ℝ)))
    (hbound : ∀ s ≤ (0 : ℝ), ‖w (fnl (φ s x))‖ ≤ M) :
    ‖paperTruncCharCoordComplex w fnl φ lam T x - paperCharCoordComplex w fnl φ lam x‖ ≤
      (M / lam.re) * Real.exp (-lam.re * T) := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (lam * s) * w (fnl (φ s x))
  have hint := integrableOn_paperCharCoordComplex hlam hcont hbound
  have hsplit : ∫ s in Iic (0 : ℝ), g s = (∫ s in Iic (-T), g s) + ∫ s in Ioc (-T) 0, g s := by
    rw [← Iic_union_Ioc_eq_Iic (neg_nonpos.mpr hT), setIntegral_union (Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc (hint.mono_set (Iic_subset_Iic.mpr (neg_nonpos.mpr hT)))
      (hint.mono_set Ioc_subset_Iic_self)]
  have hdiff : paperTruncCharCoordComplex w fnl φ lam T x - paperCharCoordComplex w fnl φ lam x =
      -∫ s in Iic (-T), g s := by
    rw [paperTruncCharCoordComplex_def, paperCharCoordComplex_def, integral_Icc_eq_integral_Ioc,
      hsplit]; ring
  rw [hdiff, norm_neg]
  refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic_real (a := -T) hlam).const_mul M)
    ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ ?_)).trans_eq ?_
  · dsimp only [g]; rw [norm_mul, norm_complexExp_mul_ofReal, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound s (hs.trans (neg_nonpos.mpr hT))) (Real.exp_pos _).le
  · rw [integral_const_mul, integral_exp_mul_Iic_real hlam, mul_neg, ← neg_mul]; ring
/-- Exponential decay bound on `-Complex.exp (-lam * T) * w (fnl (φ (-T) x))` (`0 ≤ T`). -/
theorem norm_paperTruncResidualComplex_le {T M : ℝ} {x : E} (hT : 0 ≤ T)
    (hbound : ∀ s ≤ (0 : ℝ), ‖w (fnl (φ s x))‖ ≤ M) :
    ‖-Complex.exp (-lam * (T : ℂ)) * w (fnl (φ (-T) x))‖ ≤ M * Real.exp (-lam.re * T) := by
  rw [neg_mul, norm_neg, norm_mul, norm_complexExp_mul_ofReal, Complex.neg_re, mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound (-T) (neg_nonpos.mpr hT)) (Real.exp_pos _).le
/-- Uniform convergence on `Ω` of `paperTruncCharCoordComplex` to `paperCharCoordComplex`. -/
theorem tendstoUniformlyOn_paperTruncCharCoordComplex {M : ℝ} {Ω : Set E} (hlam : 0 < lam.re)
    (hcont : ∀ x ∈ Ω, ContinuousOn (fun s : ℝ ↦ w (fnl (φ s x))) (Iic (0 : ℝ)))
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), ‖w (fnl (φ s x))‖ ≤ M) :
    TendstoUniformlyOn (fun T x ↦ paperTruncCharCoordComplex w fnl φ lam T x)
      (paperCharCoordComplex w fnl φ lam) atTop Ω := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [eventually_ge_atTop (0 : ℝ), (tendsto_const_mul_exp_neg_atTop hlam
    (max M 0 / lam.re)).eventually (gt_mem_nhds hε)] with T hT hTε x hx
  rw [dist_comm, dist_eq_norm]
  exact (norm_paperTruncCharCoordComplex_sub_le hlam hT (hcont x hx) fun s hs ↦
    (hbound x hx s hs).trans (le_max_left M 0)).trans_lt hTε
/-- Uniform convergence to `0` on `Ω` of `-Complex.exp (-lam * T) * w (fnl (φ (-T) x))`. -/
theorem tendstoUniformlyOn_paperTruncResidualComplex {M : ℝ} {Ω : Set E} (hlam : 0 < lam.re)
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), ‖w (fnl (φ s x))‖ ≤ M) :
    TendstoUniformlyOn (fun (T : ℝ) x ↦ -Complex.exp (-lam * (T : ℂ)) * w (fnl (φ (-T) x)))
      0 atTop Ω := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [eventually_ge_atTop (0 : ℝ), (tendsto_const_mul_exp_neg_atTop hlam
    (max M 0)).eventually (gt_mem_nhds hε)] with T hT hTε x hx
  rw [Pi.zero_apply, dist_zero_left]
  exact (norm_paperTruncResidualComplex_le hT fun s hs ↦
    (hbound x hx s hs).trans (le_max_left M 0)).trans_lt hTε
/-- Exact orbit-derivative discrepancy at `t = 0` for `paperTruncCharCoordComplex` (`0 ≤ T`). -/
theorem hasDerivAt_paperTruncCharCoordComplex_orbit {T : ℝ} {x : E} (hT : 0 ≤ T)
    (hw : w.comp E_lin = lam • w) (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x)))) :
    HasDerivAt (fun t : ℝ ↦ paperTruncCharCoordComplex w fnl φ lam T (φ t x))
      (lam * paperTruncCharCoordComplex w fnl φ lam T x -
        Complex.exp (-lam * (T : ℂ)) * w (fnl (φ (-T) x)) +
        2 * (w (fnl x) -
          lam * ∫ s in Icc (-T) (0 : ℝ), Complex.exp (lam * s) * w (fnl (φ s x)))) 0 := by
  let g : ℝ → ℂ := fun u ↦ Complex.exp (lam * u) * w (fnl (φ u x))
  have hg : Continuous g := (continuous_complexExp_mul_ofReal lam).mul hcont
  have horb (t : ℝ) : paperTruncCharCoordComplex w fnl φ lam T (φ t x) = w (φ t x) +
      Complex.exp (-lam * t) * ((∫ u in (-T + t)..(0 : ℝ), g u) + ∫ u in (0 : ℝ)..t, g u) := by
    rw [paperTruncCharCoordComplex_def, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (neg_nonpos.mpr hT)]
    have hcongr : (fun s : ℝ ↦ Complex.exp (lam * s) * w (fnl (φ s (φ t x)))) =
        fun s : ℝ ↦ Complex.exp (-lam * t) • g (s + t) := funext fun s ↦ by
      dsimp only [g]; rw [smul_eq_mul, ← hφ_add s t, ← mul_assoc, ← Complex.exp_add,
        Complex.ofReal_add, show -lam * (t : ℂ) + lam * ((s : ℂ) + (t : ℂ)) = lam * (s : ℂ) by ring]
    rw [hcongr, intervalIntegral.integral_smul, smul_eq_mul,
      intervalIntegral.integral_comp_add_right, zero_add,
      ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _)]
  have hl : HasDerivAt (fun a : ℝ ↦ ∫ u in a..(0 : ℝ), g u) (-g (-T + 0)) (-T + 0) := by
    simpa only [add_zero] using intervalIntegral.integral_hasDerivAt_left
      (hg.intervalIntegrable (μ := volume) (-T) 0)
      (hg.stronglyMeasurableAtFilter volume (𝓝 (-T))) hg.continuousAt
  have hI1 : HasDerivAt (fun t : ℝ ↦ ∫ u in (-T + t)..(0 : ℝ), g u) (-g (-T)) 0 :=
    hasDerivAt_congr (HasDerivAt.scomp (g₁ := fun a : ℝ ↦ ∫ u in a..(0 : ℝ), g u) (0 : ℝ) hl
      ((hasDerivAt_const (0 : ℝ) (-T)).add (hasDerivAt_id (0 : ℝ))))
      (fun _ ↦ rfl) (by simp)
  have hI2 : HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, g u) (g 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (μ := volume) 0 0)
      (hg.stronglyMeasurableAtFilter volume (𝓝 0)) hg.continuousAt
  refine hasDerivAt_congr (hasDerivAt_w_add_exp_neg_mul hw hfnl hφ0 (hφ_ode 0) (hI1.add hI2))
    (fun t ↦ (horb t).symm) ?_
  simp only [Pi.add_apply, add_zero, intervalIntegral.integral_same,
    intervalIntegral.integral_of_le (neg_nonpos.mpr hT), integral_Icc_eq_integral_Ioc,
    paperTruncCharCoordComplex_def, g, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    hφ0, Complex.ofReal_neg, mul_neg, neg_mul]; ring
/-- Exact orbit-derivative discrepancy at `t = 0` for `paperCharCoordComplex`. -/
theorem hasDerivAt_paperCharCoordComplex_orbit {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hint : IntegrableOn (fun s : ℝ ↦ Complex.exp (lam * s) * w (fnl (φ s x))) (Iic (0 : ℝ)))
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x)))) :
    HasDerivAt (fun t : ℝ ↦ paperCharCoordComplex w fnl φ lam (φ t x))
      (lam * paperCharCoordComplex w fnl φ lam x +
        2 * (w (fnl x) - lam * ∫ s in Iic (0 : ℝ), Complex.exp (lam * s) * w (fnl (φ s x)))) 0 := by
  let g : ℝ → ℂ := fun u ↦ Complex.exp (lam * u) * w (fnl (φ u x))
  let I₀ : ℂ := ∫ s in Iic (0 : ℝ), g s
  have hg : Continuous g := (continuous_complexExp_mul_ofReal lam).mul hcont
  have horb (t : ℝ) : paperCharCoordComplex w fnl φ lam (φ t x) =
      w (φ t x) + Complex.exp (-lam * t) * (I₀ + ∫ u in (0 : ℝ)..t, g u) := by
    have hint_t : IntegrableOn g (Iic t) := by
      rcases le_total t 0 with ht | ht
      · exact hint.mono_set (Iic_subset_Iic.mpr ht)
      · rw [← Iic_union_Ioc_eq_Iic ht]
        exact hint.union (hg.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    have hcongr : (fun s : ℝ ↦ Complex.exp (lam * s) * w (fnl (φ s (φ t x)))) =
        fun s : ℝ ↦ Complex.exp (-lam * t) * g (s + t) := funext fun s ↦ by
      dsimp only [g]; rw [← hφ_add s t, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_add,
        show -lam * (t : ℂ) + lam * ((s : ℂ) + (t : ℂ)) = lam * (s : ℂ) by ring]
    have hsub : (∫ u in Iic t, g u) - I₀ = ∫ u in (0 : ℝ)..t, g u :=
      intervalIntegral.integral_Iic_sub_Iic hint hint_t
    rw [paperCharCoordComplex_def, hcongr, integral_const_mul, setIntegral_Iic_add_right_complex,
      eq_add_of_sub_eq' hsub]
  have hI : HasDerivAt (fun t : ℝ ↦ I₀ + ∫ u in (0 : ℝ)..t, g u) (g 0) 0 := hasDerivAt_congr
    ((hasDerivAt_const (0 : ℝ) I₀).add (intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable (μ := volume) 0 0)
      (hg.stronglyMeasurableAtFilter volume (𝓝 0)) hg.continuousAt))
    (fun _ ↦ rfl) (zero_add (g 0))
  refine hasDerivAt_congr (hasDerivAt_w_add_exp_neg_mul hw hfnl hφ0 (hφ_ode 0) hI)
    (fun t ↦ (horb t).symm) ?_
  rw [intervalIntegral.integral_same, add_zero, paperCharCoordComplex_def]
  dsimp only [g, I₀]; rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hφ0]; ring

/-! ### 3. Repaired Complex Forward Deka–Vaidya Coordinates and 2D Spiral-Source Witness -/

private lemma hasDerivAt_complexExp_neg_mul_apply {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y)
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (-lam * r) * w (φ r x))
      (Complex.exp (-lam * s) * w (fnl (φ s x))) s := by
  have hwφ : HasDerivAt (fun r : ℝ ↦ w (φ r x)) (w (F (φ s x))) s :=
    hasDerivAt_congr (w.hasFDerivAt.comp_hasDerivAt s (hφ_ode s)) (fun _ ↦ rfl) rfl
  have hwE : w (E_lin (φ s x)) = lam * w (φ s x) := by
    simpa [smul_eq_mul] using DFunLike.congr_fun hw (φ s x)
  exact hasDerivAt_congr ((hasDerivAt_complexExp_mul_ofReal (-lam) s).mul hwφ) (fun _ ↦ rfl)
    (by rw [hfnl (φ s x), map_sub, hwE]; ring)
/-- Fundamental complex path-integral identity along any trajectory solving `γ' = F ∘ γ`. -/
theorem integral_complexExp_neg_mul_fnl_eq_sub {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y)
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t) {a b : ℝ}
    (hint : IntervalIntegrable
      (fun s : ℝ ↦ Complex.exp (-lam * s) * w (fnl (φ s x))) volume a b) :
    ∫ s in a..b, Complex.exp (-lam * s) * w (fnl (φ s x)) =
      Complex.exp (-lam * b) * w (φ b x) - Complex.exp (-lam * a) * w (φ a x) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_complexExp_neg_mul_apply hw hfnl hφ_ode s) hint
/-- Forward-time truncated complex path-integral coordinate (`0 < lam.re`). -/
def unstableTruncCharCoordComplex (w : E →L[ℝ] ℂ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℂ) (T : ℝ)
    (x : E) : ℂ := w x + ∫ s in (0 : ℝ)..T, Complex.exp (-lam * s) * w (fnl (φ s x))
theorem unstableTruncCharCoordComplex_def (w : E →L[ℝ] ℂ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℂ)
    (T : ℝ) (x : E) : unstableTruncCharCoordComplex w fnl φ lam T x =
      w x + ∫ s in (0 : ℝ)..T, Complex.exp (-lam * s) * w (fnl (φ s x)) := by rfl
@[simp, grind =] theorem unstableTruncCharCoordComplex_apply (w : E →L[ℝ] ℂ) (fnl : E → E)
    (φ : ℝ → E → E) (lam : ℂ) (T : ℝ) (x : E) : unstableTruncCharCoordComplex w fnl φ lam T x =
      w x + ∫ s in (0 : ℝ)..T, Complex.exp (-lam * s) * w (fnl (φ s x)) := by rfl
/-- Exact telescoping `unstableTruncCharCoordComplex` to `Complex.exp (-lam * T) * w (φ T x)`. -/
theorem unstableTruncCharCoordComplex_eq_exp_mul {T : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x)))) :
    unstableTruncCharCoordComplex w fnl φ lam T x = Complex.exp (-lam * T) * w (φ T x) := by
  have hint := ((continuous_complexExp_mul_ofReal (-lam)).mul hcont).intervalIntegrable
    (μ := volume) 0 T
  rw [unstableTruncCharCoordComplex_def, integral_complexExp_neg_mul_fnl_eq_sub hw hfnl hφ_ode
    hint, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hφ0]; ring
/-- Exact orbit derivative of `unstableTruncCharCoordComplex` at `t = 0`. -/
theorem hasDerivAt_unstableTruncCharCoordComplex_orbit {T : ℝ} {x : E}
    (hw : w.comp E_lin = lam • w) (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x)))) :
    HasDerivAt (fun t : ℝ ↦ unstableTruncCharCoordComplex w fnl φ lam T (φ t x))
      (lam * unstableTruncCharCoordComplex w fnl φ lam T x +
        Complex.exp (-lam * (T : ℂ)) * w (fnl (φ T x))) 0 := by
  have horb (t : ℝ) : unstableTruncCharCoordComplex w fnl φ lam T (φ t x) =
      Complex.exp (-lam * (T : ℂ)) * w (φ (T + t) x) := by
    have h0' : φ 0 (φ t x) = φ t x := by rw [← hφ_add 0 t, zero_add]
    have hode' (u : ℝ) : HasDerivAt (fun r : ℝ ↦ φ r (φ t x)) (F (φ u (φ t x))) u :=
      hasDerivAt_congr (HasDerivAt.scomp (g₁ := fun r : ℝ ↦ φ r x) u (hφ_ode (u + t))
        ((hasDerivAt_id u).add_const t)) (fun r ↦ hφ_add r t) (by rw [one_smul, hφ_add u t])
    have hcont' := (hcont.comp (continuous_id.add continuous_const)).congr fun s ↦
      congrArg (w ∘ fnl) (hφ_add s t)
    rw [unstableTruncCharCoordComplex_eq_exp_mul hw hfnl h0' hode' hcont', ← hφ_add T t]
  have hshift : HasDerivAt (fun t : ℝ ↦ φ (T + t) x) (F (φ T x)) 0 :=
    hasDerivAt_congr (HasDerivAt.scomp (g₁ := fun r : ℝ ↦ φ r x) (0 : ℝ) (hφ_ode (T + 0))
      ((hasDerivAt_const (0 : ℝ) T).add (hasDerivAt_id (0 : ℝ))))
      (fun _ ↦ rfl) (by rw [zero_add, one_smul, add_zero])
  have hwE : w (E_lin (φ T x)) = lam * w (φ T x) := by
    simpa [smul_eq_mul] using DFunLike.congr_fun hw (φ T x)
  refine hasDerivAt_congr ((w.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hshift).const_mul
    (Complex.exp (-lam * (T : ℂ)))) (fun t ↦ (horb t).symm) ?_
  rw [unstableTruncCharCoordComplex_eq_exp_mul hw hfnl hφ0 hφ_ode hcont,
    show F (φ T x) = E_lin (φ T x) + fnl (φ T x) by rw [hfnl]; abel, map_add, hwE]; ring
/-- Exact truncated complex Koopman residual equation along `F`. -/
theorem unstableTruncCharCoordComplex_koopman_residual {T : ℝ} {x : E}
    (hw : w.comp E_lin = lam • w) (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x)))) :
    deriv (fun t : ℝ ↦ unstableTruncCharCoordComplex w fnl φ lam T (φ t x)) 0 =
      lam * unstableTruncCharCoordComplex w fnl φ lam T x +
        Complex.exp (-lam * (T : ℂ)) * w (fnl (φ T x)) :=
  (hasDerivAt_unstableTruncCharCoordComplex_orbit hw hfnl hφ0 hφ_add hφ_ode hcont).deriv
/-- Fréchet-derivative form of the truncated complex Koopman PDE. -/
theorem unstableTruncCharCoordComplex_fderiv_pde {T : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x))))
    (hdiff : DifferentiableAt ℝ (unstableTruncCharCoordComplex w fnl φ lam T) x) :
    fderiv ℝ (unstableTruncCharCoordComplex w fnl φ lam T) x (F x) =
      lam * unstableTruncCharCoordComplex w fnl φ lam T x +
        Complex.exp (-lam * (T : ℂ)) * w (fnl (φ T x)) :=
  (hasDerivAt_orbit_fderiv hφ0 (hφ_ode 0) hdiff).deriv.symm.trans
    (unstableTruncCharCoordComplex_koopman_residual hw hfnl hφ0 hφ_add hφ_ode hcont)
/-- Infinite-horizon forward complex path-integral coordinate (`0 < lam.re`). -/
def unstableCharCoordComplex (w : E →L[ℝ] ℂ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℂ) (x : E) : ℂ :=
  w x + ∫ s in Ioi (0 : ℝ), Complex.exp (-lam * s) * w (fnl (φ s x))
theorem unstableCharCoordComplex_def (w : E →L[ℝ] ℂ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℂ)
    (x : E) : unstableCharCoordComplex w fnl φ lam x =
      w x + ∫ s in Ioi (0 : ℝ), Complex.exp (-lam * s) * w (fnl (φ s x)) := by rfl
@[simp, grind =] theorem unstableCharCoordComplex_apply (w : E →L[ℝ] ℂ) (fnl : E → E)
    (φ : ℝ → E → E) (lam : ℂ) (x : E) : unstableCharCoordComplex w fnl φ lam x =
      w x + ∫ s in Ioi (0 : ℝ), Complex.exp (-lam * s) * w (fnl (φ s x)) := by rfl
private lemma unstableCharCoordComplex_eq_paper (w : E →L[ℝ] ℂ) (fnl : E → E) (φ : ℝ → E → E)
    (lam : ℂ) (x : E) : unstableCharCoordComplex w fnl φ lam x =
      paperCharCoordComplex w fnl (fun s y ↦ φ (-s) y) lam x := by
  rw [unstableCharCoordComplex_def, paperCharCoordComplex_apply,
    ← setIntegral_Ioi_neg_complex (fun s : ℝ ↦ Complex.exp (lam * s) * w (fnl (φ (-s) x)))]
  exact congrArg (w x + ·) (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    rw [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg])
private lemma unstableTruncCharCoordComplex_eq_paper {T : ℝ} (hT : 0 ≤ T) (w : E →L[ℝ] ℂ)
    (fnl : E → E) (φ : ℝ → E → E) (lam : ℂ) (x : E) :
    unstableTruncCharCoordComplex w fnl φ lam T x =
      paperTruncCharCoordComplex w fnl (fun s y ↦ φ (-s) y) lam T x := by
  rw [unstableTruncCharCoordComplex_def, paperTruncCharCoordComplex_apply,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_nonpos.mpr hT)]
  have hcomp := intervalIntegral.integral_comp_neg
    (fun u : ℝ ↦ Complex.exp (lam * u) * w (fnl (φ (-u) x))) (a := 0) (b := T)
  rw [neg_zero] at hcomp; rw [← hcomp]
  exact congrArg (w x + ·) (intervalIntegral.integral_congr fun _ _ ↦ by
    rw [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg])
/-- Integrability on `(0, ∞)` of `s ↦ Complex.exp (-lam * s) * w (fnl (φ s x))` (`0 < lam.re`). -/
theorem integrableOn_unstableCharCoordComplex {M : ℝ} {x : E} (hlam : 0 < lam.re)
    (hcont : ContinuousOn (fun s : ℝ ↦ w (fnl (φ s x))) (Ici (0 : ℝ)))
    (hbound : ∀ s ≥ (0 : ℝ), ‖w (fnl (φ s x))‖ ≤ M) :
    IntegrableOn (fun s : ℝ ↦ Complex.exp (-lam * s) * w (fnl (φ s x))) (Ioi (0 : ℝ)) := by
  refine ((exp_neg_integrableOn_Ioi 0 hlam).const_mul M).mono'
    (((continuous_complexExp_mul_ofReal (-lam)).continuousOn.mul
      (hcont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)
  rw [norm_mul, norm_complexExp_mul_ofReal, Complex.neg_re, mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound s (le_of_lt hs)) (Real.exp_pos _).le
/-- Continuity of `unstableCharCoordComplex` on `Ω` when `0 < lam.re`. -/
theorem continuousOn_unstableCharCoordComplex {M : ℝ} {Ω : Set E} (hlam : 0 < lam.re)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ w (fnl (φ p.1 p.2))) (Ici (0 : ℝ) ×ˢ Ω))
    (hbound : ∀ x ∈ Ω, ∀ s ≥ (0 : ℝ), ‖w (fnl (φ s x))‖ ≤ M) :
    ContinuousOn (unstableCharCoordComplex w fnl φ lam) Ω := by
  rw [show unstableCharCoordComplex w fnl φ lam =
    paperCharCoordComplex w fnl (fun s y ↦ φ (-s) y) lam from
      funext (unstableCharCoordComplex_eq_paper w fnl φ lam)]
  exact continuousOn_paperCharCoordComplex hlam
    (hcont.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
      fun p hp ↦ ⟨neg_nonneg.mpr hp.1, hp.2⟩)
    fun x hx s hs ↦ hbound x hx (-s) (neg_nonneg.mpr hs)
/-- Hermitian symmetry, continuity, and positive semidefiniteness of `rankOneKernel` built from
`unstableCharCoordComplex` on `Ω`. -/
theorem unstableCharKernelComplex_properties {M : ℝ} {Ω : Set E} (hlam : 0 < lam.re)
    (hfnl : Continuous fnl) (hφ : Continuous (Function.uncurry φ))
    (hbound : ∀ x ∈ Ω, ∀ s ≥ (0 : ℝ), ‖w (fnl (φ s x))‖ ≤ M) :
    let ξ : Ω → ℂ := fun x ↦ unstableCharCoordComplex w fnl φ lam x.1
    (∀ x y : Ω, rankOneKernel ξ x y = star (rankOneKernel ξ y x)) ∧
      Continuous (Function.uncurry (rankOneKernel ξ)) ∧ Matrix.PosSemidef (rankOneKernel ξ) :=
  rankOneKernel_complex_props (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_unstableCharCoordComplex hlam (w.continuous.comp (hfnl.comp hφ)).continuousOn
      hbound))
/-- Exponential truncation error bound for `unstableTruncCharCoordComplex` (`0 < lam.re`). -/
theorem norm_unstableTruncCharCoordComplex_sub_le {T M : ℝ} {x : E} (hlam : 0 < lam.re) (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun s : ℝ ↦ w (fnl (φ s x))) (Ici (0 : ℝ)))
    (hbound : ∀ s ≥ (0 : ℝ), ‖w (fnl (φ s x))‖ ≤ M) :
    ‖unstableTruncCharCoordComplex w fnl φ lam T x - unstableCharCoordComplex w fnl φ lam x‖ ≤
      (M / lam.re) * Real.exp (-lam.re * T) := by
  rw [unstableTruncCharCoordComplex_eq_paper hT, unstableCharCoordComplex_eq_paper]
  exact norm_paperTruncCharCoordComplex_sub_le hlam hT
    (hcont.comp continuous_neg.continuousOn fun _ hs ↦ neg_nonneg.mpr hs)
    fun s hs ↦ hbound (-s) (neg_nonneg.mpr hs)
/-- Uniform convergence on `Ω` of `unstableTruncCharCoordComplex` to `unstableCharCoordComplex`. -/
theorem tendstoUniformlyOn_unstableTruncCharCoordComplex {M : ℝ} {Ω : Set E} (hlam : 0 < lam.re)
    (hcont : ∀ x ∈ Ω, ContinuousOn (fun s : ℝ ↦ w (fnl (φ s x))) (Ici (0 : ℝ)))
    (hbound : ∀ x ∈ Ω, ∀ s ≥ (0 : ℝ), ‖w (fnl (φ s x))‖ ≤ M) :
    TendstoUniformlyOn (fun T x ↦ unstableTruncCharCoordComplex w fnl φ lam T x)
      (unstableCharCoordComplex w fnl φ lam) atTop Ω := by
  rw [show unstableCharCoordComplex w fnl φ lam =
    paperCharCoordComplex w fnl (fun s y ↦ φ (-s) y) lam from
      funext (unstableCharCoordComplex_eq_paper w fnl φ lam)]
  refine (tendstoUniformlyOn_paperTruncCharCoordComplex (φ := fun s y ↦ φ (-s) y) hlam
    (fun x hx ↦ (hcont x hx).comp continuous_neg.continuousOn fun _ hs ↦ neg_nonneg.mpr hs)
    fun x hx s hs ↦ hbound x hx (-s) (neg_nonneg.mpr hs)).congr ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT x _
  exact (unstableTruncCharCoordComplex_eq_paper hT w fnl φ lam x).symm
/-- Uniform convergence to `0` on `Ω` of `Complex.exp (-lam * T) * w (fnl (φ T x))`. -/
theorem tendstoUniformlyOn_unstableTruncResidualComplex {M : ℝ} {Ω : Set E} (hlam : 0 < lam.re)
    (hbound : ∀ x ∈ Ω, ∀ s ≥ (0 : ℝ), ‖w (fnl (φ s x))‖ ≤ M) :
    TendstoUniformlyOn (fun (T : ℝ) x ↦ Complex.exp (-lam * (T : ℂ)) * w (fnl (φ T x)))
      0 atTop Ω := by
  have h := tendstoUniformlyOn_paperTruncResidualComplex (w := -w) (φ := fun s y ↦ φ (-s) y) hlam
    fun x hx s hs ↦ by simpa using hbound x hx (-s) (neg_nonneg.mpr hs)
  exact h.congr (Filter.Eventually.of_forall fun _ _ _ ↦ by simp [neg_neg])
/-- Exact complex Koopman semiflow evolution for `unstableCharCoordComplex` (`0 ≤ t`). -/
theorem unstableCharCoordComplex_koopman_orbit {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hint : IntegrableOn (fun s : ℝ ↦ Complex.exp (-lam * s) * w (fnl (φ s x))) (Ioi (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    unstableCharCoordComplex w fnl φ lam (φ t x) =
      Complex.exp (lam * t) * unstableCharCoordComplex w fnl φ lam x := by
  let g : ℝ → ℂ := fun u ↦ Complex.exp (-lam * u) * w (fnl (φ u x))
  have hshift : (∫ s in Ioi (0 : ℝ), Complex.exp (-lam * s) * w (fnl (φ s (φ t x)))) =
      Complex.exp (lam * t) * ∫ u in Ioi t, g u := by
    have hcongr : (fun s : ℝ ↦ Complex.exp (-lam * s) * w (fnl (φ s (φ t x)))) =
        fun s : ℝ ↦ Complex.exp (lam * t) * g (s + t) := funext fun s ↦ by
      dsimp only [g]; rw [← hφ_add s t, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_add,
        show lam * (t : ℂ) + -lam * ((s : ℂ) + (t : ℂ)) = -lam * (s : ℂ) by ring]
    rw [hcongr, integral_const_mul, setIntegral_Ioi_add_right_complex]
  have hiv := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (hint.mono_set Ioc_subset_Ioi_self)
  have hsplit := intervalIntegral.integral_interval_add_Ioi hint (hint.mono_set (Ioi_subset_Ioi ht))
  have hftc := integral_complexExp_neg_mul_fnl_eq_sub hw hfnl hφ_ode hiv
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hφ0] at hftc
  rw [unstableCharCoordComplex_def, unstableCharCoordComplex_def, hshift]
  change w (φ t x) + Complex.exp (lam * t) * ∫ u in Ioi t, g u =
    Complex.exp (lam * t) * (w x + ∫ u in Ioi (0 : ℝ), g u)
  rw [← hsplit, hftc, mul_add, mul_add, mul_sub, ← mul_assoc, ← Complex.exp_add,
    show lam * (t : ℂ) + -lam * (t : ℂ) = 0 by ring, Complex.exp_zero, one_mul]; ring
/-- Exact first-order complex Koopman transport PDE for `unstableCharCoordComplex`. -/
theorem unstableCharCoordComplex_koopman_pde {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hint : IntegrableOn (fun s : ℝ ↦ Complex.exp (-lam * s) * w (fnl (φ s x))) (Ioi (0 : ℝ)))
    (hdiff : DifferentiableAt ℝ (unstableCharCoordComplex w fnl φ lam) x) :
    fderiv ℝ (unstableCharCoordComplex w fnl φ lam) x (F x) =
      lam * unstableCharCoordComplex w fnl φ lam x := by
  have hexp0 : HasDerivAt (fun t : ℝ ↦ Complex.exp (lam * t) *
      unstableCharCoordComplex w fnl φ lam x) (lam * unstableCharCoordComplex w fnl φ lam x) 0 :=
    hasDerivAt_congr ((hasDerivAt_complexExp_mul_ofReal lam 0).mul_const _) (fun _ ↦ rfl) (by simp)
  have hR : HasDerivWithinAt (fun t : ℝ ↦ unstableCharCoordComplex w fnl φ lam (φ t x))
      (lam * unstableCharCoordComplex w fnl φ lam x) (Ici (0 : ℝ)) 0 :=
    hexp0.hasDerivWithinAt.congr
      (fun t ht ↦ unstableCharCoordComplex_koopman_orbit hw hfnl hφ0 hφ_add hφ_ode hint ht)
      (by rw [hφ0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul])
  exact ((hasDerivAt_orbit_fderiv hφ0 (hφ_ode 0) hdiff).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans (hR.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
end ComplexCoordinates

section SpiralSource2dWitness
private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private lemma ext_fin2 {x y : R2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  refine PiLp.ext ?_; rw [Fin.forall_fin_two]; exact ⟨h0, h1⟩
/-- Smooth 2D nonlinear spiral source `spiralSource2d x = (x₀ - x₁ + sin² x₀, x₀ + x₁)`. -/
def spiralSource2d (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0 - x 1 + Real.sin (x 0) ^ 2, x 0 + x 1]
@[simp, grind =] theorem spiralSource2d_apply (x : EuclideanSpace ℝ (Fin 2)) :
    spiralSource2d x = !₂[x 0 - x 1 + Real.sin (x 0) ^ 2, x 0 + x 1] := by rfl
private def eSpiral : R2 →L[ℝ] R2 :=
  ContinuousLinearMap.smulRight
      (EuclideanSpace.proj (0 : Fin 2) - EuclideanSpace.proj (1 : Fin 2))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    ContinuousLinearMap.smulRight
      (EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
private def fnlSpiral (x : R2) : R2 := !₂[Real.sin (x 0) ^ 2, 0]
private def wSpiral : R2 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2)) +
    Complex.I • (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2)))
private lemma wSpiral_eig : wSpiral.comp eSpiral = (1 + Complex.I) • wSpiral := by
  ext v
  have hlhs : (wSpiral.comp eSpiral) v =
      ((v 0 : ℂ) - v 1) + Complex.I * ((v 0 : ℂ) + v 1) := by
    simp [eSpiral, wSpiral, EuclideanSpace.single]
  have hrhs : ((1 + Complex.I) • wSpiral) v =
      (1 + Complex.I) * ((v 0 : ℂ) + Complex.I * v 1) := by
    simp [wSpiral]; ring
  rw [hlhs, hrhs]
  calc ((v 0 : ℂ) - v 1) + Complex.I * ((v 0 : ℂ) + v 1)
      = (v 0 : ℂ) + Complex.I * v 0 + Complex.I * v 1 + Complex.I ^ 2 * v 1 := by
          rw [Complex.I_sq]; ring
    _ = (1 + Complex.I) * ((v 0 : ℂ) + Complex.I * v 1) := by ring
private lemma fnlSpiral_eq_sub (y : R2) : fnlSpiral y = spiralSource2d y - eSpiral y := by
  refine ext_fin2 ?_ ?_ <;> simp [fnlSpiral, eSpiral]
private lemma wSpiral_fnl (y : R2) : wSpiral (fnlSpiral y) = ((Real.sin (y 0) ^ 2 : ℝ) : ℂ) := by
  simp [wSpiral, fnlSpiral]
private lemma norm_wSpiral_fnl_le (y : R2) : ‖wSpiral (fnlSpiral y)‖ ≤ 1 := by
  rw [wSpiral_fnl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact Real.sin_sq_le_one (y 0)
/-- Global Lipschitz regularity `LipschitzWith 5 spiralSource2d` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_spiralSource2d : LipschitzWith 5 spiralSource2d := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  have hc0 : |x 0 - y 0| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hc1 : |x 1 - y 1| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  have hsin : |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (x 0) (y 0)
  have hd0 : |(spiralSource2d x - spiralSource2d y) 0| ≤ 4 * ‖x - y‖ := by
    let sSum := Real.sin (x 0) + Real.sin (y 0); let sDiff := Real.sin (x 0) - Real.sin (y 0)
    have hsum : |sSum| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one (x 0), Real.abs_sin_le_one (y 0)])
    have h1 : |(x 0 - y 0) - (x 1 - y 1)| ≤ 2 * ‖x - y‖ :=
      (abs_sub _ _).trans (by linarith [hc0, hc1])
    have h2 : |sSum * sDiff| ≤ 2 * ‖x - y‖ := by
      rw [abs_mul]; exact mul_le_mul hsum (hsin.trans hc0) (abs_nonneg _) zero_le_two
    rw [show (spiralSource2d x - spiralSource2d y) 0 = (x 0 - y 0) - (x 1 - y 1) + sSum * sDiff by
      simp [spiralSource2d_apply, sSum, sDiff]; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hd1 : |(spiralSource2d x - spiralSource2d y) 1| ≤ 2 * ‖x - y‖ := by
    rw [show (spiralSource2d x - spiralSource2d y) 1 = (x 0 - y 0) + (x 1 - y 1) by
      simp [spiralSource2d_apply]; ring]
    exact (abs_add_le _ _).trans (by linarith [hc0, hc1])
  rw [← Real.sqrt_sq (norm_nonneg (spiralSource2d x - spiralSource2d y)),
    ← Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (norm_nonneg (x - y))),
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]; refine Real.sqrt_le_sqrt ?_
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) hd0 2, pow_le_pow_left₀ (abs_nonneg _) hd1 2,
    sq_nonneg ‖x - y‖]
/-- Global two-sided smooth flow `flowSpiralSource2d` of `spiralSource2d`. -/
def flowSpiralSource2d (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  globalFlow spiralSource2d lipschitzWith_spiralSource2d t x
@[simp, grind =] theorem flowSpiralSource2d_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    flowSpiralSource2d t x = globalFlow spiralSource2d lipschitzWith_spiralSource2d t x := by rfl
private lemma continuous_fnlSpiral : Continuous fnlSpiral :=
  (funext fnlSpiral_eq_sub) ▸ (lipschitzWith_spiralSource2d.continuous.sub eSpiral.continuous)
private lemma cont_wSpiral_orbit (x : R2) :
    Continuous (fun s : ℝ ↦ wSpiral (fnlSpiral (flowSpiralSource2d s x))) :=
  wSpiral.continuous.comp (continuous_fnlSpiral.comp
    (continuous_globalFlow_apply spiralSource2d lipschitzWith_spiralSource2d x))
/-- Complete complex-parameter instantiation on `spiralSource2d` (`lam = 1 + Complex.I`,
`Ω = Metric.closedBall 0 2`): `unstableCharCoordComplex` evolves by `Complex.exp ((1 + i) * t)`, is
strictly nonlinear, its truncations converge uniformly on `Ω`, its conjugated `rankOneKernel` is
Hermitian, continuous, and `PosSemidef`, while unconjugated `ξ * ξ` fails `Matrix.PosSemidef`. -/
theorem spiralSource2d_complex_pathIntegral_witness :
    let lam : ℂ := 1 + Complex.I
    let w : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2)) +
        Complex.I • (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2)))
    let fnl : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[Real.sin (x 0) ^ 2, 0]
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let ξ := unstableCharCoordComplex w fnl flowSpiralSource2d lam
    let ξΩ : Ω → ℂ := fun z ↦ ξ z.1
    lam.re = 1 ∧ lam.im = 1 ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ}, 0 ≤ t →
        ξ (flowSpiralSource2d t x) = Complex.exp (lam * t) * ξ x) ∧
      TendstoUniformlyOn (fun T x ↦
        unstableTruncCharCoordComplex w fnl flowSpiralSource2d lam T x) ξ atTop Ω ∧
      ξ ≠ w ∧
      (∀ x y : Ω, rankOneKernel ξΩ x y = star (rankOneKernel ξΩ y x)) ∧
      Continuous (Function.uncurry (rankOneKernel ξΩ)) ∧
      Matrix.PosSemidef (rankOneKernel ξΩ) ∧
      Module.finrank ℂ (Matrix.PosSemidef.KolmogorovSpace (posSemidef_rankOneKernel ξΩ)) = 1 ∧
      ¬ Matrix.PosSemidef (fun x y : Ω ↦ ξΩ x * ξΩ y) := by
  intro lam w fnl Ω ξ ξΩ
  have hre : lam.re = 1 := by simp [lam]
  have him : lam.im = 1 := by simp [lam]
  have hre_pos : 0 < lam.re := by rw [hre]; exact zero_lt_one
  have hint (x : R2) := integrableOn_unstableCharCoordComplex hre_pos
    (cont_wSpiral_orbit x).continuousOn fun s _ ↦ norm_wSpiral_fnl_le (flowSpiralSource2d s x)
  have horb : ∀ (x : R2) {t : ℝ}, 0 ≤ t →
      ξ (flowSpiralSource2d t x) = Complex.exp (lam * t) * ξ x := fun x _ ht ↦
    unstableCharCoordComplex_koopman_orbit wSpiral_eig fnlSpiral_eq_sub
      (globalFlow_zero spiralSource2d lipschitzWith_spiralSource2d x)
      (fun s r ↦ globalFlow_add spiralSource2d lipschitzWith_spiralSource2d s r x)
      (hasDerivAt_globalFlow spiralSource2d lipschitzWith_spiralSource2d x) (hint x) ht
  have hne : ξ ≠ w := fun heq ↦ by
    let p : R2 := !₂[Real.pi / 2, 0]
    have hfp : wSpiral (fnlSpiral p) = 1 := by
      rw [wSpiral_fnl]
      have hp0 : p 0 = Real.pi / 2 := by simp [p]
      rw [hp0, Real.sin_pi_div_two, one_pow, Complex.ofReal_one]
    have hd_w : HasDerivAt (fun t : ℝ ↦ w (flowSpiralSource2d t p)) (lam * w p + 1) 0 :=
      hasDerivAt_congr (hasDerivAt_w_orbit wSpiral_eig fnlSpiral_eq_sub
        (globalFlow_zero spiralSource2d lipschitzWith_spiralSource2d p)
        (hasDerivAt_globalFlow spiralSource2d lipschitzWith_spiralSource2d p 0))
        (fun _ ↦ rfl) (by rw [hfp]; rfl)
    have hd_ξ : HasDerivWithinAt (fun t : ℝ ↦ ξ (flowSpiralSource2d t p))
        (lam * ξ p) (Ici (0 : ℝ)) 0 :=
      (hasDerivAt_congr ((hasDerivAt_complexExp_mul_ofReal lam 0).mul_const (ξ p))
        (fun _ ↦ rfl) (by simp)).hasDerivWithinAt.congr (fun t ht ↦ horb p ht)
        (by rw [flowSpiralSource2d_apply, globalFlow_zero, Complex.ofReal_zero, mul_zero,
          Complex.exp_zero, one_mul])
    rw [heq] at hd_ξ
    exact one_ne_zero (add_eq_left.mp
      ((hd_w.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
        (hd_ξ.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))))
  have hker := unstableCharKernelComplex_properties (Ω := Ω) hre_pos continuous_fnlSpiral
    ((ODE.continuous_globalSolution spiralSource2d lipschitzWith_spiralSource2d).congr
      fun ⟨_, _⟩ ↦ rfl) fun x _ s _ ↦ norm_wSpiral_fnl_le (flowSpiralSource2d s x)
  let x₀ : R2 := !₂[0, 2]
  have hx₀_mem : x₀ ∈ Ω := by
    rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x₀),
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have h0 : x₀ 0 = 0 := by simp [x₀]
    have h1 : x₀ 1 = 2 := by simp [x₀]
    rw [h0, h1]; exact Real.sqrt_le_sqrt (by norm_num)
  have hx₀_im : 0 < (ξ x₀).im := by
    have hbd := norm_unstableTruncCharCoordComplex_sub_le hre_pos le_rfl
      (cont_wSpiral_orbit x₀).continuousOn fun s _ ↦ norm_wSpiral_fnl_le (flowSpiralSource2d s x₀)
    have ht0 : unstableTruncCharCoordComplex w fnl flowSpiralSource2d lam 0 x₀ = w x₀ := by simp
    change ‖unstableTruncCharCoordComplex w fnl flowSpiralSource2d lam 0 x₀ - ξ x₀‖ ≤ _ at hbd
    rw [ht0, hre, div_one, mul_zero, Real.exp_zero, mul_one] at hbd
    have him_le : |(w x₀).im - (ξ x₀).im| ≤ 1 := by
      rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hbd
    have hw0 : (w x₀).im = 2 := by simp [w, x₀]
    linarith [(abs_le.mp him_le).2, hw0]
  let z₀ : Ω := ⟨x₀, hx₀_mem⟩
  exact ⟨hre, him, horb,
    tendstoUniformlyOn_unstableTruncCharCoordComplex (Ω := Ω) hre_pos
      (fun x _ ↦ (cont_wSpiral_orbit x).continuousOn)
      (fun x _ s _ ↦ norm_wSpiral_fnl_le (flowSpiralSource2d s x)),
    hne, hker.1, hker.2.1, hker.2.2,
    finrank_kolmogorovSpace_rankOneKernel_complex ⟨z₀, fun h0 ↦ hx₀_im.ne' (by simp [ξΩ, z₀, h0])⟩,
    unconjugatedRankOne_not_posSemidef (x₀ := z₀) hx₀_im.ne'⟩
end SpiralSource2dWitness
end Papers.arxiv_2603_06872
