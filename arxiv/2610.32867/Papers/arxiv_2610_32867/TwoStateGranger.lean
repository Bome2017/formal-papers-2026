module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Cattafesta, Scott T. M. Dawson, Ankit
   Srivastava, "Correlation-induced suppression of Granger causality and Gaussian transfer
   entropy", arXiv:2610.32867 (v1), https://arxiv.org/abs/2610.32867. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32867.LinearOperatorCausality
public import PaperLib.Statistics.Dependence.Correlation
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Moments.Covariance

/-!
# Two-State Granger Causality and the Scalar Correlation Penalty

Formalizes the two-dimensional discrete-time linear system analysis of Cattafesta, Dawson, and
Srivastava (`arXiv:2610.32867v1`), Section "Granger causality for a two-state system" and
Appendix C (`\label{si:2d_derivation}`): propagator Schur stability, stationary moments and
Stein series, finite-sample and population restricted least-squares (`ã`), the scalar penalty
identity `F^{GC}_{y→x} = F^{op}_{y→x} (1 - ρ²)`, Geweke log-ratio, Barnett–Seth equivalence,
and a non-vacuous stationary witness with `0 < F^{GC} < F^{op}`.

## Source correspondence

- `main.tex` lines 76–142, 302–358.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace Topology ProbabilityTheory

namespace Papers.arxiv_2610_32867

section TwoStatePropagator

/-- Upper-triangular two-state propagator `[[a, c], [0, b]]` coupling `y` to `x`. -/
def twoStateProp (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, c], ![0, b]]

/-- Definitional unfolding of `twoStateProp`. -/
theorem twoStateProp_def (a b c : ℝ) :
    twoStateProp a b c = Matrix.of ![![a, c], ![0, b]] := by rw [twoStateProp.eq_1]

/-- Entry `(0, 0)` of `twoStateProp a b c` is `a`. -/
@[simp] theorem twoStateProp_zero_zero (a b c : ℝ) : twoStateProp a b c 0 0 = a := by
  simp [twoStateProp_def]

/-- Entry `(0, 1)` of `twoStateProp a b c` is `c`. -/
@[simp] theorem twoStateProp_zero_one (a b c : ℝ) : twoStateProp a b c 0 1 = c := by
  simp [twoStateProp_def]

/-- Entry `(1, 0)` of `twoStateProp a b c` is `0`. -/
@[simp] theorem twoStateProp_one_zero (a b c : ℝ) : twoStateProp a b c 1 0 = 0 := by
  simp [twoStateProp_def]

/-- Entry `(1, 1)` of `twoStateProp a b c` is `b`. -/
@[simp] theorem twoStateProp_one_one (a b c : ℝ) : twoStateProp a b c 1 1 = b := by
  simp [twoStateProp_def]

/-- Matrix-vector action of `twoStateProp a b c` on `[x, y]`. -/
theorem twoStateProp_mulVec (a b c x y : ℝ) :
    twoStateProp a b c *ᵥ ![x, y] = ![a * x + c * y, b * y] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mem_spectrum_twoStateProp_iff (a b c : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((twoStateProp a b c).map Complex.ofRealHom) ↔
      μ = (a : ℂ) ∨ μ = (b : ℂ) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not,
    show (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (twoStateProp a b c).map Complex.ofRealHom).det = (μ - a) * (μ - b) by
      rw [Matrix.det_fin_two]; simp [twoStateProp_def],
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- `twoStateProp a b c` is Schur-stable iff `|a| < 1` and `|b| < 1`. -/
theorem isSchurStable_twoStateProp_iff (a b c : ℝ) :
    (twoStateProp a b c).IsSchurStable ↔ |a| < 1 ∧ |b| < 1 := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  simp_rw [mem_spectrum_twoStateProp_iff]
  refine ⟨fun h ↦ ⟨by simpa [Complex.norm_real] using h (a : ℂ) (.inl rfl),
    by simpa [Complex.norm_real] using h (b : ℂ) (.inr rfl)⟩, ?_⟩
  rintro ⟨ha, hb⟩ μ (rfl | rfl) <;> simpa [Complex.norm_real]

/-- `twoStateProp a b c` is Schur-stable whenever `|a| < 1` and `|b| < 1`. -/
theorem isSchurStable_twoStateProp {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) (c : ℝ) :
    (twoStateProp a b c).IsSchurStable := (isSchurStable_twoStateProp_iff a b c).mpr ⟨ha, hb⟩

end TwoStatePropagator

section GrangerDefinitionsAndBarnett

/-- Normalized variance-increment Granger causality `(σ̃_{ε,x}² - σ_{ε,x}²) / σ_{ε,x}²`. -/
def scalarGranger (σ_tilde_sq σ_ε_sq : ℝ) : ℝ := (σ_tilde_sq - σ_ε_sq) / σ_ε_sq

/-- Definitional unfolding of `scalarGranger`. -/
theorem scalarGranger_def (σ_tilde_sq σ_ε_sq : ℝ) :
    scalarGranger σ_tilde_sq σ_ε_sq = (σ_tilde_sq - σ_ε_sq) / σ_ε_sq := by rw [scalarGranger.eq_1]

/-- Nonnegativity of `scalarGranger` when `σ_ε_sq ≤ σ_tilde_sq` and `0 ≤ σ_ε_sq`. -/
theorem scalarGranger_nonneg {σ_tilde_sq σ_ε_sq : ℝ} (hle : σ_ε_sq ≤ σ_tilde_sq)
    (hε : 0 ≤ σ_ε_sq) : 0 ≤ scalarGranger σ_tilde_sq σ_ε_sq := by
  rw [scalarGranger_def]; exact div_nonneg (sub_nonneg.mpr hle) hε

/-- Ratio form `1 + scalarGranger σ_tilde_sq σ_ε_sq = σ_tilde_sq / σ_ε_sq`. -/
theorem one_add_scalarGranger {σ_tilde_sq σ_ε_sq : ℝ} (hε : σ_ε_sq ≠ 0) :
    1 + scalarGranger σ_tilde_sq σ_ε_sq = σ_tilde_sq / σ_ε_sq := by
  rw [scalarGranger_def]; field_simp [hε]; ring

/-- Biased restricted self-coupling coefficient `ã = a + c * (cov(x, y) / var(x))`. -/
def twoStateRestrictedCoeff (a c covXY varX : ℝ) : ℝ := a + c * (covXY / varX)

/-- Definitional unfolding of `twoStateRestrictedCoeff`. -/
theorem twoStateRestrictedCoeff_def (a c covXY varX : ℝ) :
    twoStateRestrictedCoeff a c covXY varX = a + c * (covXY / varX) := by
  rw [twoStateRestrictedCoeff.eq_1]

/-- Barnett–Seth coupling ratio `δ = c² / ((1 - a * b) * (1 - b²)) * (σ_{ε,y}² / σ_{ε,x}²)`. -/
def barnettDelta (a b c σ_εx_sq σ_εy_sq : ℝ) : ℝ :=
  c ^ 2 / ((1 - a * b) * (1 - b ^ 2)) * (σ_εy_sq / σ_εx_sq)

/-- Definitional unfolding of `barnettDelta`. -/
theorem barnettDelta_def (a b c σ_εx_sq σ_εy_sq : ℝ) : barnettDelta a b c σ_εx_sq σ_εy_sq =
    c ^ 2 / ((1 - a * b) * (1 - b ^ 2)) * (σ_εy_sq / σ_εx_sq) := by rw [barnettDelta.eq_1]

/-- Barnett–Seth lag-0 variance `γ₀ = (1 + (1 + a * b) * δ) / (1 - a²) * σ_{ε,x}²`. -/
def barnettGamma0 (a b c σ_εx_sq σ_εy_sq : ℝ) : ℝ :=
  (1 + (1 + a * b) * barnettDelta a b c σ_εx_sq σ_εy_sq) / (1 - a ^ 2) * σ_εx_sq

/-- Definitional unfolding of `barnettGamma0`. -/
theorem barnettGamma0_def (a b c σ_εx_sq σ_εy_sq : ℝ) : barnettGamma0 a b c σ_εx_sq σ_εy_sq =
    (1 + (1 + a * b) * barnettDelta a b c σ_εx_sq σ_εy_sq) / (1 - a ^ 2) * σ_εx_sq := by
  rw [barnettGamma0.eq_1]

/-- Barnett–Seth lag-1 autocovariance `γ₁ = (a + (a + b) * δ) / (1 - a²) * σ_{ε,x}²`. -/
def barnettGamma1 (a b c σ_εx_sq σ_εy_sq : ℝ) : ℝ :=
  (a + (a + b) * barnettDelta a b c σ_εx_sq σ_εy_sq) / (1 - a ^ 2) * σ_εx_sq

/-- Definitional unfolding of `barnettGamma1`. -/
theorem barnettGamma1_def (a b c σ_εx_sq σ_εy_sq : ℝ) : barnettGamma1 a b c σ_εx_sq σ_εy_sq =
    (a + (a + b) * barnettDelta a b c σ_εx_sq σ_εy_sq) / (1 - a ^ 2) * σ_εx_sq := by
  rw [barnettGamma1.eq_1]

/-- Barnett–Seth Granger causality `(γ₀² - γ₁² - σ_{ε,x}² * γ₀) / (σ_{ε,x}² * γ₀)`. -/
def barnettGranger (a b c σ_εx_sq σ_εy_sq : ℝ) : ℝ :=
  let γ₀ := barnettGamma0 a b c σ_εx_sq σ_εy_sq
  let γ₁ := barnettGamma1 a b c σ_εx_sq σ_εy_sq
  (γ₀ ^ 2 - γ₁ ^ 2 - σ_εx_sq * γ₀) / (σ_εx_sq * γ₀)

/-- Definitional unfolding of `barnettGranger`. -/
theorem barnettGranger_def (a b c σ_εx_sq σ_εy_sq : ℝ) : barnettGranger a b c σ_εx_sq σ_εy_sq =
    (barnettGamma0 a b c σ_εx_sq σ_εy_sq ^ 2 - barnettGamma1 a b c σ_εx_sq σ_εy_sq ^ 2 -
        σ_εx_sq * barnettGamma0 a b c σ_εx_sq σ_εy_sq) /
      (σ_εx_sq * barnettGamma0 a b c σ_εx_sq σ_εy_sq) := by rw [barnettGranger.eq_1]

private lemma one_sub_sq_pos {r : ℝ} (hr : |r| < 1) : 0 < 1 - r ^ 2 := by
  rw [← sq_abs r]; nlinarith [abs_nonneg r]

private lemma one_sub_add_mul_pos {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    0 < 1 - a * b ∧ 0 < 1 + a * b := by
  have : |a * b| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  exact ⟨by linarith [le_abs_self (a * b)], by linarith [neg_abs_le (a * b)]⟩

/-- Nonnegativity of `barnettDelta` for `|a| < 1`, `|b| < 1` and nonnegative variances. -/
theorem barnettDelta_nonneg {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) (c : ℝ)
    {σ_εx_sq σ_εy_sq : ℝ} (hx : 0 ≤ σ_εx_sq) (hy : 0 ≤ σ_εy_sq) :
    0 ≤ barnettDelta a b c σ_εx_sq σ_εy_sq := by
  rw [barnettDelta_def]
  have := (one_sub_add_mul_pos ha hb).1; have := one_sub_sq_pos hb; positivity

/-- Positivity of `barnettGamma0` for `|a| < 1`, `|b| < 1`, `0 < σ_{ε,x}²`, `0 ≤ σ_{ε,y}²`. -/
theorem barnettGamma0_pos {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) (c : ℝ)
    {σ_εx_sq σ_εy_sq : ℝ} (hx : 0 < σ_εx_sq) (hy : 0 ≤ σ_εy_sq) :
    0 < barnettGamma0 a b c σ_εx_sq σ_εy_sq := by
  rw [barnettGamma0_def]; have := one_sub_sq_pos ha; have := (one_sub_add_mul_pos ha hb).2
  have := barnettDelta_nonneg ha hb c hx.le hy; positivity

end GrangerDefinitionsAndBarnett

section StationaryCovariances

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Stationary AR(1) variance identity `Var[y_cur; P] = Var[εy; P] / (1 - b²)`. -/
theorem stationary_variance_ar1 {b : ℝ} (hb : |b| < 1) {y_cur y_next εy : Ω → ℝ}
    (hy : MemLp y_cur 2 P) (hεy : MemLp εy 2 P) (hrec : y_next =ᵐ[P] fun ω ↦ b * y_cur ω + εy ω)
    (huncorr : cov[y_cur, εy; P] = 0) (hstat : Var[y_next; P] = Var[y_cur; P]) :
    Var[y_cur; P] = Var[εy; P] / (1 - b ^ 2) := by
  have hvar : Var[y_next; P] = b ^ 2 * Var[y_cur; P] + Var[εy; P] := by
    rw [variance_congr hrec]; change Var[b • y_cur + εy; P] = _
    rw [variance_add (hy.const_smul b) hεy, variance_smul, covariance_smul_left, huncorr]; ring
  rw [hstat] at hvar; exact (eq_div_iff (one_sub_sq_pos hb).ne').mpr (by linarith)

/-- Covariance-form variant of `stationary_variance_ar1`. -/
theorem stationary_variance_ar1_of_cov {b : ℝ} (hb : |b| < 1) {y_cur y_next εy : Ω → ℝ}
    (hy : MemLp y_cur 2 P) (hεy : MemLp εy 2 P) (hrec : y_next =ᵐ[P] fun ω ↦ b * y_cur ω + εy ω)
    (huncorr : cov[y_cur, εy; P] = 0) (hstat : cov[y_next, y_next; P] = cov[y_cur, y_cur; P]) :
    Var[y_cur; P] = Var[εy; P] / (1 - b ^ 2) := by
  have hy_next : MemLp y_next 2 P := ((hy.const_mul b).add hεy).ae_eq hrec.symm
  rw [covariance_self hy_next.aemeasurable, covariance_self hy.aemeasurable] at hstat
  exact stationary_variance_ar1 hb hy hεy hrec huncorr hstat

/-- Stationary two-state scalar LOCA `F^{op}_{y→x} = c² / (1 - b²) * (Var[εy] / Var[εx])`. -/
theorem scalarLoca_twoState_eq_of_stationary {b c : ℝ} (hb : |b| < 1) {y_cur y_next εx εy : Ω → ℝ}
    (hy : MemLp y_cur 2 P) (hεy : MemLp εy 2 P) (hrec : y_next =ᵐ[P] fun ω ↦ b * y_cur ω + εy ω)
    (huncorr : cov[y_cur, εy; P] = 0) (hstat : Var[y_next; P] = Var[y_cur; P]) :
    scalarLoca c Var[y_cur; P] Var[εx; P] = c ^ 2 / (1 - b ^ 2) * (Var[εy; P] / Var[εx; P]) := by
  rw [scalarLoca_def, stationary_variance_ar1 hb hy hεy hrec huncorr hstat]; ring

/-- Stationary cross-covariance `cov[x_cur, y_cur; P] = c * b * Var[y_cur; P] / (1 - a * b)`. -/
theorem twoState_stationary_covariance {a b c : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    {x_cur y_cur x_next y_next εx εy : Ω → ℝ} (hx : MemLp x_cur 2 P) (hy : MemLp y_cur 2 P)
    (hεx : MemLp εx 2 P) (hεy : MemLp εy 2 P)
    (hx_rec : x_next =ᵐ[P] fun ω ↦ a * x_cur ω + c * y_cur ω + εx ω)
    (hy_rec : y_next =ᵐ[P] fun ω ↦ b * y_cur ω + εy ω) (hyεx : cov[y_cur, εx; P] = 0)
    (hxεy : cov[x_cur, εy; P] = 0) (hyεy : cov[y_cur, εy; P] = 0) (hεxy : cov[εx, εy; P] = 0)
    (hstat_xy : cov[x_next, y_next; P] = cov[x_cur, y_cur; P]) :
    cov[x_cur, y_cur; P] = c * b * Var[y_cur; P] / (1 - a * b) := by
  have hax := hx.const_smul a; have hcy := hy.const_smul c; have hby := hy.const_smul b
  have hcov_eq :
      cov[x_next, y_next; P] = a * b * cov[x_cur, y_cur; P] + c * b * Var[y_cur; P] := by
    rw [TauCeti.covariance_congr_ae hx_rec hy_rec]
    change cov[a • x_cur + c • y_cur + εx, b • y_cur + εy; P] = _
    rw [covariance_add_left (hax.add hcy) hεx (hby.add hεy),
      covariance_add_left hax hcy (hby.add hεy), covariance_add_right hax hby hεy,
      covariance_add_right hcy hby hεy, covariance_add_right hεx hby hεy]
    simp only [covariance_smul_left, covariance_smul_right, covariance_self hy.aemeasurable,
      hxεy, hyεy, hεxy, covariance_comm εx y_cur, hyεx]; ring
  rw [hstat_xy] at hcov_eq; exact (eq_div_iff (one_sub_add_mul_pos ha hb).1.ne').mpr (by linarith)

/-- Stationary receiver variance `Var[x_cur; P] = barnettGamma0 a b c Var[εx; P] Var[εy; P]`. -/
theorem twoState_stationary_variance_x {a b c : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    {x_cur y_cur x_next y_next εx εy : Ω → ℝ} (hx : MemLp x_cur 2 P) (hy : MemLp y_cur 2 P)
    (hεx : MemLp εx 2 P) (hεy : MemLp εy 2 P)
    (hx_rec : x_next =ᵐ[P] fun ω ↦ a * x_cur ω + c * y_cur ω + εx ω)
    (hy_rec : y_next =ᵐ[P] fun ω ↦ b * y_cur ω + εy ω) (hxεx : cov[x_cur, εx; P] = 0)
    (hyεx : cov[y_cur, εx; P] = 0) (hxεy : cov[x_cur, εy; P] = 0) (hyεy : cov[y_cur, εy; P] = 0)
    (hεxy : cov[εx, εy; P] = 0) (hstat_x : Var[x_next; P] = Var[x_cur; P])
    (hstat_y : Var[y_next; P] = Var[y_cur; P])
    (hstat_xy : cov[x_next, y_next; P] = cov[x_cur, y_cur; P]) (hVεx : Var[εx; P] ≠ 0) :
    Var[x_cur; P] = barnettGamma0 a b c Var[εx; P] Var[εy; P] := by
  have hax := hx.const_smul a; have hcy := hy.const_smul c
  have hvar_x : Var[x_next; P] = a ^ 2 * Var[x_cur; P] + 2 * a * c * cov[x_cur, y_cur; P] +
      c ^ 2 * Var[y_cur; P] + Var[εx; P] := by
    rw [variance_congr hx_rec]; change Var[a • x_cur + c • y_cur + εx; P] = _
    rw [variance_add (hax.add hcy) hεx, variance_add hax hcy, variance_smul, variance_smul,
      covariance_add_left hax hcy hεx]
    simp only [covariance_smul_left, covariance_smul_right, hxεx, hyεx]; ring
  rw [hstat_x, twoState_stationary_covariance ha hb hx hy hεx hεy hx_rec hy_rec hyεx hxεy hyεy
    hεxy hstat_xy, stationary_variance_ar1 hb hy hεy hy_rec hyεy hstat_y] at hvar_x
  rw [barnettGamma0_def, barnettDelta_def]
  field_simp [(one_sub_sq_pos ha).ne', (one_sub_sq_pos hb).ne', (one_sub_add_mul_pos ha hb).1.ne',
    hVεx] at hvar_x ⊢; linarith

/-- Stationary lag-1 autocovariance `cov[x_next, x_cur; P] = barnettGamma1 ...`. -/
theorem twoState_stationary_lagOneCov_x {a b c : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    {x_cur y_cur x_next y_next εx εy : Ω → ℝ} (hx : MemLp x_cur 2 P) (hy : MemLp y_cur 2 P)
    (hεx : MemLp εx 2 P) (hεy : MemLp εy 2 P)
    (hx_rec : x_next =ᵐ[P] fun ω ↦ a * x_cur ω + c * y_cur ω + εx ω)
    (hy_rec : y_next =ᵐ[P] fun ω ↦ b * y_cur ω + εy ω) (hxεx : cov[x_cur, εx; P] = 0)
    (hyεx : cov[y_cur, εx; P] = 0) (hxεy : cov[x_cur, εy; P] = 0) (hyεy : cov[y_cur, εy; P] = 0)
    (hεxy : cov[εx, εy; P] = 0) (hstat_x : Var[x_next; P] = Var[x_cur; P])
    (hstat_y : Var[y_next; P] = Var[y_cur; P])
    (hstat_xy : cov[x_next, y_next; P] = cov[x_cur, y_cur; P]) (hVεx : Var[εx; P] ≠ 0) :
    cov[x_next, x_cur; P] = barnettGamma1 a b c Var[εx; P] Var[εy; P] := by
  have hax := hx.const_smul a; have hcy := hy.const_smul c
  have hlag : cov[x_next, x_cur; P] = a * Var[x_cur; P] + c * cov[x_cur, y_cur; P] := by
    rw [TauCeti.covariance_congr_ae hx_rec .rfl]
    change cov[a • x_cur + c • y_cur + εx, x_cur; P] = _
    rw [covariance_add_left (hax.add hcy) hεx hx, covariance_add_left hax hcy hx]
    simp only [covariance_smul_left, covariance_self hx.aemeasurable,
      covariance_comm y_cur x_cur, covariance_comm εx x_cur, hxεx, add_zero]
  rw [hlag, twoState_stationary_variance_x ha hb hx hy hεx hεy hx_rec hy_rec hxεx hyεx hxεy hyεy
      hεxy hstat_x hstat_y hstat_xy hVεx,
    twoState_stationary_covariance ha hb hx hy hεx hεy hx_rec hy_rec hyεx hxεy hyεy hεxy hstat_xy,
    stationary_variance_ar1 hb hy hεy hy_rec hyεy hstat_y,
    barnettGamma0_def, barnettGamma1_def, barnettDelta_def]
  field_simp [(one_sub_sq_pos ha).ne', (one_sub_sq_pos hb).ne', (one_sub_add_mul_pos ha hb).1.ne',
    hVεx]; ring

omit [IsProbabilityMeasure P] in
/-- Closed-form Stein series solution of `Σ = A Σ Aᵀ + Q` for uncorrelated noise covariance
`Q = diag(σ_{ε,x}², σ_{ε,y}²)`. -/
theorem twoState_steinSeries_eq {a b c σ_εx_sq σ_εy_sq : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (hx : σ_εx_sq ≠ 0) :
    let varY := σ_εy_sq / (1 - b ^ 2); let covXY := c * b * varY / (1 - a * b)
    Matrix.steinSeries (twoStateProp a b c)ᵀ (Matrix.of ![![σ_εx_sq, 0], ![0, σ_εy_sq]]) =
      Matrix.of ![![barnettGamma0 a b c σ_εx_sq σ_εy_sq, covXY], ![covXY, varY]] := by
  intro varY covXY
  have h1ab := (one_sub_add_mul_pos ha hb).1.ne'
  refine ((isSchurStable_twoStateProp ha hb c).transpose.eq_steinSeries_of_steinLinearMap_eq
    ?_).symm
  ext i j
  simp only [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
    covXY, varY, barnettGamma0_def, barnettDelta_def]
  fin_cases i <;> fin_cases j <;> simp <;>
    field_simp [(one_sub_sq_pos ha).ne', (one_sub_sq_pos hb).ne', h1ab,
      (mul_comm b a ▸ h1ab : 1 - b * a ≠ 0), hx] <;> ring

end StationaryCovariances

section FiniteSampleOLS

variable {n : Type*} [Fintype n]

omit [Fintype n] in
private lemma singleCol_mulVec_injective {x₁ : EuclideanSpace ℝ n} (hx₁ : x₁ ≠ 0) :
    Function.Injective (Matrix.of fun i (_ : Fin 1) ↦ x₁ i).mulVec := by
  intro u v huv
  obtain ⟨i, hi⟩ : ∃ i : n, x₁ i ≠ 0 := by
    by_contra h; push Not at h; exact hx₁ (WithLp.ofLp_injective 2 (funext h))
  have hrow : x₁ i * u 0 = x₁ i * v 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun huv i
  ext j; fin_cases j; exact mul_left_cancel₀ hi hrow

omit [Fintype n] in
private lemma singleRow_vecMul_injective {x₁ : EuclideanSpace ℝ n} (hx₁ : x₁ ≠ 0) :
    Function.Injective (Matrix.of fun (_ : Fin 1) j ↦ x₁ j).vecMul := fun _ _ huv ↦
  singleCol_mulVec_injective hx₁ (funext fun i ↦ by
    simpa [Matrix.vecMul, Matrix.mulVec, dotProduct] using congrFun huv i)

private lemma dotProduct_self_pos {x₁ : EuclideanSpace ℝ n} (hx₁ : x₁ ≠ 0) :
    0 < x₁.ofLp ⬝ᵥ x₁.ofLp := by
  have : x₁.ofLp ⬝ᵥ x₁.ofLp = ‖x₁‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  rw [this]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx₁)

/-- Single-predictor OLS: `WithLp.toLp 2 ![α]` is a least-squares solution iff
`α = (x₂.ofLp ⬝ᵥ x₁.ofLp) / (x₁.ofLp ⬝ᵥ x₁.ofLp)`. -/
theorem ols_single_isLeastSquaresSol_iff {x₁ x₂ : EuclideanSpace ℝ n} (hx₁ : x₁ ≠ 0) (α : ℝ) :
    (Matrix.of fun i (_ : Fin 1) ↦ x₁ i).IsLeastSquaresSol x₂ (WithLp.toLp 2 ![α]) ↔
      α = (x₂.ofLp ⬝ᵥ x₁.ofLp) / (x₁.ofLp ⬝ᵥ x₁.ofLp) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec,
    show (WithLp.toLp 2 ![α]).ofLp = ![α] from rfl, funext_iff, Fin.forall_fin_one]
  simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
    Matrix.cons_val_zero]
  rw [mul_comm (∑ i : n, x₁ i * x₁ i) α, show (∑ i : n, x₁ i * x₂ i) = ∑ i : n, x₂ i * x₁ i from
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  exact (eq_div_iff (dotProduct_self_pos hx₁).ne').symm

/-- Norm-minimization form of single-predictor OLS. -/
theorem ols_single_norm_sq_min_iff {x₁ x₂ : EuclideanSpace ℝ n} (hx₁ : x₁ ≠ 0) (α : ℝ) :
    (∀ β : ℝ, ‖x₂ - α • x₁‖ ^ 2 ≤ ‖x₂ - β • x₁‖ ^ 2) ↔
      α = (x₂.ofLp ⬝ᵥ x₁.ofLp) / (x₁.ofLp ⬝ᵥ x₁.ofLp) := by
  let A : Matrix n (Fin 1) ℝ := Matrix.of fun i _ ↦ x₁ i
  have hlin : ∀ γ : ℝ, A.toEuclideanLin (WithLp.toLp 2 ![γ]) - x₂ = γ • x₁ - x₂ := fun γ ↦ by
    ext i; change (∑ j : Fin 1, A i j * ![γ] j) - x₂ i = γ * x₁ i - x₂ i; simp [A, mul_comm]
  rw [← ols_single_isLeastSquaresSol_iff hx₁ α, Matrix.isLeastSquaresSol_iff]
  refine ⟨fun h y ↦ ?_, fun h β ↦ ?_⟩
  · have hy : y = WithLp.toLp 2 ![y 0] := by ext i; fin_cases i; rfl
    rw [hy, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hlin α, hlin (y 0),
      norm_sub_rev (α • x₁) x₂, norm_sub_rev (y 0 • x₁) x₂]; exact h (y 0)
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (by
      rw [norm_sub_rev x₂ (α • x₁), norm_sub_rev x₂ (β • x₁), ← hlin α, ← hlin β]
      exact h (WithLp.toLp 2 ![β]))

/-- Moore–Penrose pseudoinverse `X₁.pinv = X₁ᵀ * (X₁ * X₁ᵀ)⁻¹` and OLS ratio. -/
theorem ols_single_pinv_eq_row_mul_inv [DecidableEq n] {x₁ x₂ : EuclideanSpace ℝ n}
    (hx₁ : x₁ ≠ 0) :
    let X₁ : Matrix (Fin 1) n ℝ := Matrix.of fun _ j ↦ x₁ j
    let X₂ : Matrix (Fin 1) n ℝ := Matrix.of fun _ j ↦ x₂ j
    X₁.pinv = X₁ᵀ * (X₁ * X₁ᵀ)⁻¹ ∧ (X₂ * X₁.pinv) 0 0 = (X₂ * X₁ᵀ * (X₁ * X₁ᵀ)⁻¹) 0 0 ∧
      (X₂ * X₁.pinv) 0 0 = (x₂.ofLp ⬝ᵥ x₁.ofLp) / (x₁.ofLp ⬝ᵥ x₁.ofLp) ∧
      X₁ᵀ.pinv.toEuclideanLin x₂ =
        WithLp.toLp 2 ![(x₂.ofLp ⬝ᵥ x₁.ofLp) / (x₁.ofLp ⬝ᵥ x₁.ofLp)] := by
  intro X₁ X₂
  have hpinv : X₁.pinv = X₁ᵀ * (X₁ * X₁ᵀ)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective (singleRow_vecMul_injective hx₁)
  have hvec : X₁ᵀ.pinv.toEuclideanLin x₂ = WithLp.toLp 2 ![X₁ᵀ.pinv.toEuclideanLin x₂ 0] := by
    ext i; fin_cases i; rfl
  have h0 : X₁ᵀ.pinv.toEuclideanLin x₂ 0 = (x₂.ofLp ⬝ᵥ x₁.ofLp) / (x₁.ofLp ⬝ᵥ x₁.ofLp) :=
    (ols_single_isLeastSquaresSol_iff hx₁ _).mp (hvec ▸ Matrix.isLeastSquaresSol_pinv X₁ᵀ x₂)
  have hrow : (X₂ * X₁.pinv) 0 0 = (x₂.ofLp ⬝ᵥ x₁.ofLp) / (x₁.ofLp ⬝ᵥ x₁.ofLp) := by
    rw [← h0, ← Matrix.conjTranspose_eq_transpose_of_trivial X₁, Matrix.pinv_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [X₂, Matrix.mul_apply, Matrix.of_apply, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact ⟨hpinv, by rw [hpinv, Matrix.mul_assoc], hrow, by rw [hvec, h0]⟩

/-- Two-predictor OLS characterization: `(a, c)` minimizes `‖x₂ - a • x₁ - c • y₁‖` iff the
normal equations hold for `[x₁, y₁]`. -/
theorem ols_two_isLeastSquaresSol_iff_normal (x₁ y₁ x₂ : EuclideanSpace ℝ n) (a c : ℝ) :
    let Z : Matrix n (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then x₁ i else y₁ i
    (Z.IsLeastSquaresSol x₂ (WithLp.toLp 2 ![a, c]) ↔
        ∀ α γ : ℝ, ‖x₂ - a • x₁ - c • y₁‖ ≤ ‖x₂ - α • x₁ - γ • y₁‖) ∧
      (Z.IsLeastSquaresSol x₂ (WithLp.toLp 2 ![a, c]) ↔
        a * (x₁.ofLp ⬝ᵥ x₁.ofLp) + c * (x₁.ofLp ⬝ᵥ y₁.ofLp) = x₁.ofLp ⬝ᵥ x₂.ofLp ∧
        a * (y₁.ofLp ⬝ᵥ x₁.ofLp) + c * (y₁.ofLp ⬝ᵥ y₁.ofLp) = y₁.ofLp ⬝ᵥ x₂.ofLp) := by
  intro Z
  have hlin : ∀ α γ : ℝ, Z.toEuclideanLin (WithLp.toLp 2 ![α, γ]) - x₂ =
      α • x₁ + γ • y₁ - x₂ := fun α γ ↦ by
    ext i; change (∑ j : Fin 2, Z i j * ![α, γ] j) - x₂ i = α * x₁ i + γ * y₁ i - x₂ i
    rw [Fin.sum_univ_two]; simp [Z]; ring
  refine ⟨?_, ?_⟩
  · rw [Matrix.isLeastSquaresSol_iff]; refine ⟨fun h α γ ↦ ?_, fun h y ↦ ?_⟩
    · simpa only [hlin a c, hlin α γ, norm_sub_rev (a • x₁ + c • y₁) x₂,
        norm_sub_rev (α • x₁ + γ • y₁) x₂, ← sub_sub] using h (WithLp.toLp 2 ![α, γ])
    · have hy : y = WithLp.toLp 2 ![y 0, y 1] := by ext i; fin_cases i <;> rfl
      have hle := h (y 0) (y 1); rwa [hy, hlin a c, hlin (y 0) (y 1),
        norm_sub_rev (a • x₁ + c • y₁) x₂, norm_sub_rev (y 0 • x₁ + y 1 • y₁) x₂,
        ← sub_sub, ← sub_sub]
  · rw [Matrix.isLeastSquaresSol_iff_normal_mulVec,
      show (WithLp.toLp 2 ![a, c]).ofLp = ![a, c] from rfl, funext_iff, Fin.forall_fin_two]
    have hLHS : ∀ k : Fin 2, ((Zᴴ * Z) *ᵥ ![a, c]) k =
        a * (∑ i : n, Z i k * x₁ i) + c * (∑ i : n, Z i k * y₁ i) := fun k ↦ by
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [Z, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
        dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        ite_true, h10, ite_false, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hLHS 0, hLHS 1]; simp [Z, dotProduct, Matrix.mulVec]

/-- Full-rank two-predictor OLS recovery and biased restricted OLS coefficient when
`x₂ = a • x₁ + c • y₁ + ε` with `ε` orthogonal to `[x₁, y₁]`. -/
theorem ols_two_and_restricted_of_orthog [DecidableEq n] {x₁ y₁ x₂ ε : EuclideanSpace ℝ n}
    {a c : ℝ} (hx₁ : x₁ ≠ 0)
    (hZ : Function.Injective (Matrix.of fun i (j : Fin 2) ↦ if j = 0 then x₁ i else y₁ i).mulVec)
    (hx₂ : x₂ = a • x₁ + c • y₁ + ε)
    (hεx : x₁.ofLp ⬝ᵥ ε.ofLp = 0) (hεy : y₁.ofLp ⬝ᵥ ε.ofLp = 0) :
    let Z : Matrix n (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then x₁ i else y₁ i
    let X₁ : Matrix (Fin 1) n ℝ := Matrix.of fun _ j ↦ x₁ j
    let X₂ : Matrix (Fin 1) n ℝ := Matrix.of fun _ j ↦ x₂ j
    Z.pinv = (Zᵀ * Z)⁻¹ * Zᵀ ∧ Z.pinv.toEuclideanLin x₂ = WithLp.toLp 2 ![a, c] ∧
      (X₂ * X₁.pinv) 0 0 =
        twoStateRestrictedCoeff a c (x₁.ofLp ⬝ᵥ y₁.ofLp) (x₁.ofLp ⬝ᵥ x₁.ofLp) := by
  intro Z X₁ X₂
  have hdot : ∀ w : EuclideanSpace ℝ n, w.ofLp ⬝ᵥ ε.ofLp = 0 →
      w.ofLp ⬝ᵥ x₂.ofLp = a * (w.ofLp ⬝ᵥ x₁.ofLp) + c * (w.ofLp ⬝ᵥ y₁.ofLp) := fun w hw ↦ by
    rw [hx₂]; change w.ofLp ⬝ᵥ (a • x₁.ofLp + c • y₁.ofLp + ε.ofLp) = _
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hw, add_zero]
  have hsol : Z.IsLeastSquaresSol x₂ (WithLp.toLp 2 ![a, c]) :=
    (ols_two_isLeastSquaresSol_iff_normal x₁ y₁ x₂ a c).2.mpr
      ⟨(hdot x₁ hεx).symm, (hdot y₁ hεy).symm⟩
  refine ⟨by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hZ, ?_, ?_⟩
  · have hmul : Z *ᵥ (WithLp.toLp 2 ![a, c]).ofLp = Z *ᵥ (Z.pinv.toEuclideanLin x₂).ofLp := by
      simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using congrArg
        (fun v : EuclideanSpace ℝ n ↦ v.ofLp)
        (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hsol)
    exact (WithLp.ofLp_injective 2 (hZ hmul)).symm
  · rw [(ols_single_pinv_eq_row_mul_inv hx₁).2.2.1, twoStateRestrictedCoeff_def,
      dotProduct_comm x₂.ofLp, hdot x₁ hεx]; field_simp [(dotProduct_self_pos hx₁).ne']

end FiniteSampleOLS

section PopulationRestrictedRegression

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Population normal equation
`cov[x, x_next; P] / Var[x; P] = a + c * (cov[x, y; P] / Var[x; P])`. -/
theorem population_restrictedCoeff_eq {a c : ℝ} {x y εx x_next : Ω → ℝ}
    (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hεx : MemLp εx 2 P)
    (hrec : x_next =ᵐ[P] fun ω ↦ a * x ω + c * y ω + εx ω)
    (hcov_xε : cov[x, εx; P] = 0) (hVx : Var[x; P] ≠ 0) :
    cov[x, x_next; P] / Var[x; P] = twoStateRestrictedCoeff a c cov[x, y; P] Var[x; P] := by
  have hax := hx.const_smul a; have hcy := hy.const_smul c
  have hcov : cov[x, x_next; P] = a * Var[x; P] + c * cov[x, y; P] := by
    rw [TauCeti.covariance_congr_ae .rfl hrec]; change cov[x, a • x + c • y + εx; P] = _
    rw [covariance_add_right hx (hax.add hcy) hεx, covariance_add_right hx hax hcy]
    simp only [covariance_smul_right, covariance_self hx.aemeasurable, hcov_xε, add_zero]
  rw [hcov, twoStateRestrictedCoeff_def]; field_simp [hVx]

/-- Pythagorean variance decomposition for restricted prediction of `x_next` from `x`. -/
theorem variance_restricted_residual_decomposition {a c : ℝ} {x y εx x_next : Ω → ℝ}
    (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hεx : MemLp εx 2 P)
    (hrec : x_next =ᵐ[P] fun ω ↦ a * x ω + c * y ω + εx ω)
    (hcov_xε : cov[x, εx; P] = 0) (hVx : Var[x; P] ≠ 0) (α : ℝ) :
    let a_tilde := twoStateRestrictedCoeff a c cov[x, y; P] Var[x; P]
    Var[fun ω ↦ x_next ω - α * x ω; P] =
      Var[fun ω ↦ x_next ω - a_tilde * x ω; P] + (α - a_tilde) ^ 2 * Var[x; P] := by
  intro a_tilde
  have hx_next : MemLp x_next 2 P :=
    (((hx.const_mul a).add (hy.const_mul c)).add hεx).ae_eq hrec.symm
  have hres : MemLp (fun ω ↦ x_next ω - a_tilde * x ω) 2 P := hx_next.sub (hx.const_mul a_tilde)
  have horth : cov[fun ω ↦ x_next ω - a_tilde * x ω, x; P] = 0 := by
    rw [covariance_comm]; change cov[x, x_next - a_tilde • x; P] = 0
    rw [covariance_sub_right hx hx_next (hx.const_smul a_tilde), covariance_smul_right,
      covariance_self hx.aemeasurable]
    have hcoeff : cov[x, x_next; P] / Var[x; P] = a_tilde :=
      population_restrictedCoeff_eq hx hy hεx hrec hcov_xε hVx
    rw [← hcoeff]; field_simp [hVx]; ring
  rw [show (fun ω ↦ x_next ω - α * x ω) =
        (fun ω ↦ x_next ω - a_tilde * x ω) + (a_tilde - α) • x by
      ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
    variance_add hres (hx.const_smul (a_tilde - α)), variance_smul,
    covariance_smul_right, horth]; ring

/-- Unique variance optimality of the biased restricted coefficient `ã`. -/
theorem variance_restricted_residual_min_iff {a c : ℝ} {x y εx x_next : Ω → ℝ}
    (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hεx : MemLp εx 2 P)
    (hrec : x_next =ᵐ[P] fun ω ↦ a * x ω + c * y ω + εx ω)
    (hcov_xε : cov[x, εx; P] = 0) (hVx : 0 < Var[x; P]) (α : ℝ) :
    let a_tilde := twoStateRestrictedCoeff a c cov[x, y; P] Var[x; P]
    Var[fun ω ↦ x_next ω - a_tilde * x ω; P] ≤ Var[fun ω ↦ x_next ω - α * x ω; P] ∧
      (Var[fun ω ↦ x_next ω - α * x ω; P] = Var[fun ω ↦ x_next ω - a_tilde * x ω; P] ↔
        α = a_tilde) := by
  intro a_tilde
  have hdec := variance_restricted_residual_decomposition hx hy hεx hrec hcov_xε hVx.ne' α
  refine ⟨by rw [hdec]; exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hVx.le), ?_⟩
  rw [hdec, add_eq_left, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hVx.ne', Or.inl⟩

omit [IsProbabilityMeasure P] in
/-- Almost-everywhere decomposition `ε̃ = εx + c * (y - (cov(x, y) / Var(x)) * x)`. -/
theorem restricted_residual_ae_eq {a c : ℝ} {x y εx x_next : Ω → ℝ}
    (hrec : x_next =ᵐ[P] fun ω ↦ a * x ω + c * y ω + εx ω) :
    let a_tilde := twoStateRestrictedCoeff a c cov[x, y; P] Var[x; P]
    (fun ω ↦ x_next ω - a_tilde * x ω) =ᵐ[P]
      fun ω ↦ εx ω + c * (y ω - cov[x, y; P] / Var[x; P] * x ω) := by
  intro a_tilde; dsimp only [a_tilde]; filter_upwards [hrec] with ω hω
  rw [hω, twoStateRestrictedCoeff_def]; ring

/-- Restricted residual variance formula `Var[ε̃; P]`. -/
theorem variance_restricted_residual_eq {a c : ℝ} {x y εx x_next : Ω → ℝ}
    (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hεx : MemLp εx 2 P)
    (hrec : x_next =ᵐ[P] fun ω ↦ a * x ω + c * y ω + εx ω)
    (hcov_xε : cov[x, εx; P] = 0) (hcov_yε : cov[y, εx; P] = 0) (hVx : Var[x; P] ≠ 0) :
    let a_tilde := twoStateRestrictedCoeff a c cov[x, y; P] Var[x; P]
    Var[fun ω ↦ x_next ω - a_tilde * x ω; P] =
      Var[εx; P] + c ^ 2 * (Var[y; P] - cov[x, y; P] ^ 2 / Var[x; P]) := by
  intro a_tilde
  set β := cov[x, y; P] / Var[x; P]; let r : Ω → ℝ := fun ω ↦ y ω - β * x ω
  have hr : MemLp r 2 P := hy.sub (hx.const_mul β)
  have horth : cov[εx, r; P] = 0 := by
    change cov[εx, y - β • x; P] = 0
    rw [covariance_sub_right hεx hy (hx.const_smul β), covariance_smul_right,
      covariance_comm εx y, hcov_yε, covariance_comm εx x, hcov_xε]; ring
  have hVr : Var[r; P] = Var[y; P] - cov[x, y; P] ^ 2 / Var[x; P] := by
    change Var[y - β • x; P] = _
    rw [variance_sub hy (hx.const_smul β), variance_smul, covariance_smul_right,
      covariance_comm y x]; dsimp [β]; field_simp [hVx]; ring
  rw [variance_congr (restricted_residual_ae_eq hrec)]; change Var[εx + c • r; P] = _
  rw [variance_add hεx (hr.const_smul c), variance_smul, covariance_smul_right, horth, hVr]; ring

/-- For zero-mean `x`, `y`, and `εx`, `𝔼[ε̃²] = Var[ε̃; P]`. -/
theorem integral_sq_restricted_residual_eq_variance {a c : ℝ} {x y εx x_next : Ω → ℝ}
    (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hεx : MemLp εx 2 P)
    (hrec : x_next =ᵐ[P] fun ω ↦ a * x ω + c * y ω + εx ω)
    (hmx : ∫ ω, x ω ∂P = 0) (hmy : ∫ ω, y ω ∂P = 0) (hmε : ∫ ω, εx ω ∂P = 0) :
    let a_tilde := twoStateRestrictedCoeff a c cov[x, y; P] Var[x; P]
    let ε_tilde : Ω → ℝ := fun ω ↦ x_next ω - a_tilde * x ω
    ∫ ω, ε_tilde ω ^ 2 ∂P = Var[ε_tilde; P] := by
  intro a_tilde ε_tilde
  have hx_next : MemLp x_next 2 P :=
    (((hx.const_mul a).add (hy.const_mul c)).add hεx).ae_eq hrec.symm
  have hε_mem : MemLp ε_tilde 2 P := hx_next.sub (hx.const_mul a_tilde)
  have hm_tilde : ∫ ω, ε_tilde ω ∂P = 0 := by
    have hyx : Integrable (fun ω ↦ y ω - cov[x, y; P] / Var[x; P] * x ω) P :=
      (hy.integrable one_le_two).sub ((hx.integrable one_le_two).const_mul _)
    rw [integral_congr_ae (restricted_residual_ae_eq hrec),
      integral_add (hεx.integrable one_le_two) (hyx.const_mul c), integral_const_mul,
      integral_sub (hy.integrable one_le_two) ((hx.integrable one_le_two).const_mul _),
      integral_const_mul, hmε, hmy, hmx]; ring
  rw [variance_eq_integral hε_mem.aemeasurable, hm_tilde]; simp

end PopulationRestrictedRegression

section ScalarPenaltyAndBarnettEquivalence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- General two-state Granger formula `F^{GC} = (c² / Var[εx]) * (Var[y] - cov² / Var[x])`. -/
theorem scalarGranger_twoState_eq {a c : ℝ} {x y εx x_next : Ω → ℝ}
    (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hεx : MemLp εx 2 P)
    (hrec : x_next =ᵐ[P] fun ω ↦ a * x ω + c * y ω + εx ω)
    (hcov_xε : cov[x, εx; P] = 0) (hcov_yε : cov[y, εx; P] = 0)
    (hVx : Var[x; P] ≠ 0) (hVε : Var[εx; P] ≠ 0) :
    let a_tilde := twoStateRestrictedCoeff a c cov[x, y; P] Var[x; P]
    scalarGranger Var[fun ω ↦ x_next ω - a_tilde * x ω; P] Var[εx; P] =
      c ^ 2 / Var[εx; P] * (Var[y; P] - cov[x, y; P] ^ 2 / Var[x; P]) := by
  intro a_tilde; dsimp only [a_tilde]; rw [scalarGranger_def,
    variance_restricted_residual_eq hx hy hεx hrec hcov_xε hcov_yε hVx]
  field_simp [hVx, hVε]; ring

/-- **Central scalar penalty identity**: `F^{GC}_{y → x} = F^{op}_{y → x} * (1 - ρ(x, y)²)`. -/
theorem scalarGranger_eq_scalarLoca_mul_one_sub_pearsonCorr_sq {a c : ℝ}
    {x y εx x_next : Ω → ℝ} (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hεx : MemLp εx 2 P)
    (hrec : x_next =ᵐ[P] fun ω ↦ a * x ω + c * y ω + εx ω)
    (hcov_xε : cov[x, εx; P] = 0) (hcov_yε : cov[y, εx; P] = 0)
    (hVx : 0 < Var[x; P]) (hVy : 0 < Var[y; P]) (hVε : 0 < Var[εx; P]) :
    let a_tilde := twoStateRestrictedCoeff a c cov[x, y; P] Var[x; P]
    scalarGranger Var[fun ω ↦ x_next ω - a_tilde * x ω; P] Var[εx; P] =
      scalarLoca c Var[y; P] Var[εx; P] * (1 - pearsonCorr x y P ^ 2) := by
  intro a_tilde; dsimp only [a_tilde]
  rw [scalarGranger_twoState_eq hx hy hεx hrec hcov_xε hcov_yε hVx.ne' hVε.ne', scalarLoca_def,
    pearsonCorr_def, div_pow, mul_pow, Real.sq_sqrt (variance_nonneg x P),
    Real.sq_sqrt (variance_nonneg y P)]
  field_simp [hVx.ne', hVy.ne', hVε.ne']

/-- Squared Pearson correlation lies in `[0, 1]`. -/
theorem pearsonCorr_sq_mem_Icc {x y : Ω → ℝ} (hx : MemLp x 2 P) (hy : MemLp y 2 P) :
    0 ≤ pearsonCorr x y P ^ 2 ∧ pearsonCorr x y P ^ 2 ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  have := abs_pearsonCorr_le_one hx hy
  rw [← sq_abs (pearsonCorr x y P)]; nlinarith [abs_nonneg (pearsonCorr x y P)]

/-- Nonnegativity, LOCA upper bound `0 ≤ F^{GC} ≤ F^{op}`, equality iff `ρ = 0` (`c ≠ 0`),
vanishing at `|ρ| = 1`, and inverse recovery `F^{op} = F^{GC} / (1 - ρ²)` (`|ρ| < 1`). -/
theorem scalarGranger_twoState_penalty_corollaries {a c : ℝ} {x y εx x_next : Ω → ℝ}
    (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hεx : MemLp εx 2 P)
    (hrec : x_next =ᵐ[P] fun ω ↦ a * x ω + c * y ω + εx ω)
    (hcov_xε : cov[x, εx; P] = 0) (hcov_yε : cov[y, εx; P] = 0)
    (hVx : 0 < Var[x; P]) (hVy : 0 < Var[y; P]) (hVε : 0 < Var[εx; P]) :
    let a_tilde := twoStateRestrictedCoeff a c cov[x, y; P] Var[x; P]
    let fGC := scalarGranger Var[fun ω ↦ x_next ω - a_tilde * x ω; P] Var[εx; P]
    let fOp := scalarLoca c Var[y; P] Var[εx; P]
    let ρ := pearsonCorr x y P
    (0 ≤ fGC ∧ fGC ≤ fOp) ∧ (c ≠ 0 → (fGC = fOp ↔ ρ = 0)) ∧
      (|ρ| = 1 → fGC = 0) ∧ (c ≠ 0 → (fGC = 0 ↔ |ρ| = 1)) ∧
      (|ρ| < 1 → fOp = fGC / (1 - ρ ^ 2)) := by
  intro a_tilde fGC fOp ρ
  have hmain : fGC = fOp * (1 - ρ ^ 2) := scalarGranger_eq_scalarLoca_mul_one_sub_pearsonCorr_sq
    hx hy hεx hrec hcov_xε hcov_yε hVx hVy hVε
  obtain ⟨hρ0, hρ1⟩ := pearsonCorr_sq_mem_Icc hx hy
  have hloca_pos : c ≠ 0 → 0 < fOp := fun hc ↦ by
    dsimp [fOp]; rw [scalarLoca_def]; exact div_pos (mul_pos (sq_pos_of_ne_zero hc) hVy) hVε
  refine ⟨⟨hmain ▸ mul_nonneg (scalarLoca_nonneg c hVy.le hVε.le) (sub_nonneg.mpr hρ1),
      hmain ▸ by nlinarith [scalarLoca_nonneg c hVy.le hVε.le]⟩, fun hc ↦ ?_,
    fun h1 ↦ by rw [hmain, ← sq_abs ρ, h1]; ring, fun hc ↦ ?_, fun hlt ↦ ?_⟩
  · rw [hmain]; refine ⟨fun h ↦ ?_, fun h0 ↦ by simp [h0]⟩
    exact sq_eq_zero_iff.mp (by linarith [mul_left_cancel₀ (hloca_pos hc).ne' (by simpa using h :
      fOp * (1 - ρ ^ 2) = fOp * 1)])
  · rw [hmain, mul_eq_zero, or_iff_right (hloca_pos hc).ne', sub_eq_zero, eq_comm, ← sq_abs]
    exact ⟨fun h ↦ by nlinarith [abs_nonneg ρ], fun h ↦ by rw [h, one_pow]⟩
  · rw [hmain]; field_simp [(one_sub_sq_pos hlt).ne']

/-- Geweke log variance-ratio `ln(σ̃_{ε,x}² / σ_{ε,x}²) = ln(1 + F^{GC}) ≤ ln(1 + F^{op})`. -/
theorem geweke_log_ratio_eq_log_one_add_scalarGranger {a c : ℝ} {x y εx x_next : Ω → ℝ}
    (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hεx : MemLp εx 2 P)
    (hrec : x_next =ᵐ[P] fun ω ↦ a * x ω + c * y ω + εx ω)
    (hcov_xε : cov[x, εx; P] = 0) (hcov_yε : cov[y, εx; P] = 0)
    (hVx : 0 < Var[x; P]) (hVy : 0 < Var[y; P]) (hVε : 0 < Var[εx; P]) :
    let a_tilde := twoStateRestrictedCoeff a c cov[x, y; P] Var[x; P]
    let σ_tilde_sq := Var[fun ω ↦ x_next ω - a_tilde * x ω; P]
    Real.log (σ_tilde_sq / Var[εx; P]) = Real.log (1 + scalarGranger σ_tilde_sq Var[εx; P]) ∧
      Real.log (σ_tilde_sq / Var[εx; P]) ≤ Real.log (1 + scalarLoca c Var[y; P] Var[εx; P]) := by
  intro a_tilde σ_tilde_sq
  obtain ⟨⟨hgc_nn, hgc_le⟩, -⟩ :=
    scalarGranger_twoState_penalty_corollaries hx hy hεx hrec hcov_xε hcov_yε hVx hVy hVε
  have h1 := one_add_scalarGranger (σ_tilde_sq := σ_tilde_sq) hVε.ne'
  exact ⟨congrArg Real.log h1.symm, h1 ▸ Real.log_le_log (by linarith) (by linarith)⟩

/-- Algebraic Barnett–Seth penalty identity for `|a| < 1`, `|b| < 1`, `0 < σ_{ε,x}²`,
`0 < σ_{ε,y}²`. -/
theorem barnettGranger_eq_scalarLoca_mul {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) (c : ℝ)
    {σ_εx_sq σ_εy_sq : ℝ} (hx : 0 < σ_εx_sq) (hy : 0 < σ_εy_sq) :
    let varY := σ_εy_sq / (1 - b ^ 2); let varX := barnettGamma0 a b c σ_εx_sq σ_εy_sq
    let covXY := c * b * varY / (1 - a * b); let rho_sq := covXY ^ 2 / (varX * varY)
    barnettGranger a b c σ_εx_sq σ_εy_sq = scalarLoca c varY σ_εx_sq * (1 - rho_sq) := by
  intro varY varX covXY rho_sq
  have h1a := (one_sub_sq_pos ha).ne'; have h1b := (one_sub_sq_pos hb).ne'
  have h1ab := (one_sub_add_mul_pos ha hb).1.ne'
  have hvarY_pos : 0 < varY := div_pos hy (one_sub_sq_pos hb)
  have hvarX_pos : 0 < varX := barnettGamma0_pos ha hb c hx hy.le
  have ⟨hvarX_rel, hγ1_rel⟩ :
      (varX = a ^ 2 * varX + 2 * a * (c * covXY) + c ^ 2 * varY + σ_εx_sq) ∧
        (barnettGamma1 a b c σ_εx_sq σ_εy_sq = a * varX + c * covXY) := by
    dsimp [varX, covXY, varY]; rw [barnettGamma0_def, barnettGamma1_def, barnettDelta_def]
    constructor <;> (field_simp [h1a, h1b, h1ab, hx.ne']; ring)
  rw [barnettGranger_def, hγ1_rel, scalarLoca_def]
  change (varX ^ 2 - (a * varX + c * covXY) ^ 2 - σ_εx_sq * varX) / (σ_εx_sq * varX) = _
  rw [show varX ^ 2 - (a * varX + c * covXY) ^ 2 - σ_εx_sq * varX =
      c ^ 2 * (varX * varY - covXY ^ 2) by linear_combination varX * hvarX_rel]
  dsimp [rho_sq]; field_simp [hx.ne', hvarX_pos.ne', hvarY_pos.ne']

/-- Equivalence between the Barnett–Seth formula, `scalarGranger`, and the correlation penalty
identity under stationary uncorrelated noise. -/
theorem barnettGranger_eq_scalarGranger_stationary {a b c : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    {x_cur y_cur x_next y_next εx εy : Ω → ℝ} (hx : MemLp x_cur 2 P) (hy : MemLp y_cur 2 P)
    (hεx : MemLp εx 2 P) (hεy : MemLp εy 2 P)
    (hx_rec : x_next =ᵐ[P] fun ω ↦ a * x_cur ω + c * y_cur ω + εx ω)
    (hy_rec : y_next =ᵐ[P] fun ω ↦ b * y_cur ω + εy ω) (hxεx : cov[x_cur, εx; P] = 0)
    (hyεx : cov[y_cur, εx; P] = 0) (hxεy : cov[x_cur, εy; P] = 0) (hyεy : cov[y_cur, εy; P] = 0)
    (hεxy : cov[εx, εy; P] = 0) (hstat_x : Var[x_next; P] = Var[x_cur; P])
    (hstat_y : Var[y_next; P] = Var[y_cur; P])
    (hstat_xy : cov[x_next, y_next; P] = cov[x_cur, y_cur; P])
    (hVεx : 0 < Var[εx; P]) (hVεy : 0 < Var[εy; P]) :
    let a_tilde := twoStateRestrictedCoeff a c cov[x_cur, y_cur; P] Var[x_cur; P]
    barnettGranger a b c Var[εx; P] Var[εy; P] =
        scalarGranger Var[fun ω ↦ x_next ω - a_tilde * x_cur ω; P] Var[εx; P] ∧
      barnettGranger a b c Var[εx; P] Var[εy; P] =
        scalarLoca c (Var[εy; P] / (1 - b ^ 2)) Var[εx; P] *
          (1 - pearsonCorr x_cur y_cur P ^ 2) := by
  intro a_tilde
  have hVy := stationary_variance_ar1 hb hy hεy hy_rec hyεy hstat_y
  have hVy_pos : 0 < Var[y_cur; P] := hVy ▸ div_pos hVεy (one_sub_sq_pos hb)
  have hVx := twoState_stationary_variance_x ha hb hx hy hεx hεy hx_rec hy_rec
    hxεx hyεx hxεy hyεy hεxy hstat_x hstat_y hstat_xy hVεx.ne'
  have hVx_pos : 0 < Var[x_cur; P] := hVx ▸ barnettGamma0_pos ha hb c hVεx hVεy.le
  have hρ_eq : pearsonCorr x_cur y_cur P ^ 2 =
      (c * b * (Var[εy; P] / (1 - b ^ 2)) / (1 - a * b)) ^ 2 /
        (barnettGamma0 a b c Var[εx; P] Var[εy; P] * (Var[εy; P] / (1 - b ^ 2))) := by
    rw [pearsonCorr_def, div_pow, mul_pow, Real.sq_sqrt hVx_pos.le, Real.sq_sqrt hVy_pos.le,
      ← hVy, ← hVx, twoState_stationary_covariance ha hb hx hy hεx hεy hx_rec hy_rec
        hyεx hxεy hyεy hεxy hstat_xy]
  have h2 : barnettGranger a b c Var[εx; P] Var[εy; P] =
      scalarLoca c (Var[εy; P] / (1 - b ^ 2)) Var[εx; P] *
        (1 - pearsonCorr x_cur y_cur P ^ 2) := by
    simpa [hρ_eq] using barnettGranger_eq_scalarLoca_mul ha hb c hVεx hVεy
  exact ⟨by rw [h2, ← hVy, scalarGranger_eq_scalarLoca_mul_one_sub_pearsonCorr_sq hx hy hεx
    hx_rec hxεx hyεx hVx_pos hVy_pos hVεx], h2⟩

end ScalarPenaltyAndBarnettEquivalence

section NonVacuousWitness

private abbrev BoolProd4 := (Bool × Bool) × (Bool × Bool)
private abbrev fairBool2 : Measure (Bool × Bool) := fairBoolMeasure.prod fairBoolMeasure
private abbrev fairBool4 : Measure BoolProd4 := fairBool2.prod fairBool2

private def radFactor (i k : Fin 4) (b : Bool) : ℝ := if i = k then rademacherBool b else 1
private def witnessBasis (i : Fin 4) (p : BoolProd4) : ℝ :=
  (radFactor i 0 p.1.1 * radFactor i 1 p.1.2) * (radFactor i 2 p.2.1 * radFactor i 3 p.2.2)

private lemma memLp_discrete_four (f : BoolProd4 → ℝ) : MemLp f 2 fairBool4 :=
  let ⟨C, hC⟩ := Finite.exists_le (fun p : BoolProd4 ↦ ‖f p‖)
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable C (.of_forall hC)

private lemma integral_prod4_mul (f₁ f₂ g₁ g₂ : Bool → ℝ) :
    ∫ p : BoolProd4, (f₁ p.1.1 * f₂ p.1.2) * (g₁ p.2.1 * g₂ p.2.2) ∂fairBool4 =
      ((∫ b, f₁ b ∂fairBoolMeasure) * (∫ b, f₂ b ∂fairBoolMeasure)) *
        ((∫ b, g₁ b ∂fairBoolMeasure) * (∫ b, g₂ b ∂fairBoolMeasure)) := by
  rw [integral_prod_mul (fun q : Bool × Bool ↦ f₁ q.1 * f₂ q.2)
    (fun q : Bool × Bool ↦ g₁ q.1 * g₂ q.2), integral_prod_mul f₁ f₂, integral_prod_mul g₁ g₂]

private lemma integral_witnessBasis (i : Fin 4) : ∫ p, witnessBasis i p ∂fairBool4 = 0 := by
  have h1 : ∫ _ : Bool, (1 : ℝ) ∂fairBoolMeasure = 1 := by rw [integral_fairBoolMeasure]; norm_num
  simp only [witnessBasis, integral_prod4_mul]; fin_cases i <;> simp [radFactor, h1]

private lemma cov_witnessBasis (i j : Fin 4) :
    cov[witnessBasis i, witnessBasis j; fairBool4] = if i = j then 1 else 0 := by
  rw [covariance_eq_sub (memLp_discrete_four _) (memLp_discrete_four _),
    integral_witnessBasis i, integral_witnessBasis j, mul_zero, sub_zero,
    show ∫ p, (witnessBasis i * witnessBasis j) p ∂fairBool4 = ∫ p,
        ((radFactor i 0 p.1.1 * radFactor j 0 p.1.1) *
          (radFactor i 1 p.1.2 * radFactor j 1 p.1.2)) *
        ((radFactor i 2 p.2.1 * radFactor j 2 p.2.1) *
          (radFactor i 3 p.2.2 * radFactor j 3 p.2.2)) ∂fairBool4 by
      congr 1; ext p; simp only [Pi.mul_apply, witnessBasis]; ring,
    integral_prod4_mul (fun b ↦ radFactor i 0 b * radFactor j 0 b)
      (fun b ↦ radFactor i 1 b * radFactor j 1 b)
      (fun b ↦ radFactor i 2 b * radFactor j 2 b)
      (fun b ↦ radFactor i 3 b * radFactor j 3 b)]
  fin_cases i <;> fin_cases j <;> simp [radFactor, integral_fairBoolMeasure, -integral_const]

private def witnessLin (c₀ c₁ c₂ c₃ : ℝ) (p : BoolProd4) : ℝ :=
  c₀ * witnessBasis 0 p + c₁ * witnessBasis 1 p + c₂ * witnessBasis 2 p + c₃ * witnessBasis 3 p

private lemma cov_witnessLin (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    cov[witnessLin a₀ a₁ a₂ a₃, witnessLin b₀ b₁ b₂ b₃; fairBool4] =
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by
  have hm (u : Fin 4 → ℝ) i : MemLp (fun p ↦ u i * witnessBasis i p) 2 fairBool4 :=
    (memLp_discrete_four _).const_mul _
  have hsum (c₀ c₁ c₂ c₃ : ℝ) : witnessLin c₀ c₁ c₂ c₃ =
      fun p ↦ ∑ i : Fin 4, ![c₀, c₁, c₂, c₃] i * witnessBasis i p := by
    ext p; simp [witnessLin, Fin.sum_univ_four]
  rw [hsum a₀ a₁ a₂ a₃, hsum b₀ b₁ b₂ b₃, covariance_fun_sum_left (hm _) (memLp_discrete_four _)]
  simp_rw [covariance_fun_sum_right (hm _) (hm _ _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, cov_witnessBasis, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma var_witnessLin (a₀ a₁ a₂ a₃ : ℝ) :
    Var[witnessLin a₀ a₁ a₂ a₃; fairBool4] = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 := by
  rw [← covariance_self (memLp_discrete_four _).aemeasurable, cov_witnessLin]; ring

/-- Non-vacuous stationary probability-space witness for `a = 1/4, b = 1/2, c = 1/2` exhibiting
`0 < ρ² < 1` and strict suppression `0 < F^{GC}_{y→x} < F^{op}_{y→x}`. -/
theorem exists_twoState_stationary_strict_suppression :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ x_cur y_cur x_next y_next εx εy : Ω → ℝ,
        let a : ℝ := 1 / 4; let b : ℝ := 1 / 2; let c : ℝ := 1 / 2
        let a_tilde := twoStateRestrictedCoeff a c cov[x_cur, y_cur; P] Var[x_cur; P]
        let ε_tilde : Ω → ℝ := fun ω ↦ x_next ω - a_tilde * x_cur ω
        MemLp x_cur 2 P ∧ MemLp y_cur 2 P ∧ MemLp εx 2 P ∧ MemLp εy 2 P ∧
          (x_next =ᵐ[P] fun ω ↦ a * x_cur ω + c * y_cur ω + εx ω) ∧
          (y_next =ᵐ[P] fun ω ↦ b * y_cur ω + εy ω) ∧
          cov[x_cur, εx; P] = 0 ∧ cov[y_cur, εx; P] = 0 ∧
          cov[x_cur, εy; P] = 0 ∧ cov[y_cur, εy; P] = 0 ∧ cov[εx, εy; P] = 0 ∧
          Var[x_next; P] = Var[x_cur; P] ∧ Var[y_next; P] = Var[y_cur; P] ∧
          cov[x_next, y_next; P] = cov[x_cur, y_cur; P] ∧
          0 < Var[x_cur; P] ∧ 0 < Var[y_cur; P] ∧ 0 < Var[εx; P] ∧ 0 < Var[εy; P] ∧
          cov[x_cur, y_cur; P] ≠ 0 ∧
          0 < pearsonCorr x_cur y_cur P ^ 2 ∧ pearsonCorr x_cur y_cur P ^ 2 < 1 ∧
          0 < scalarGranger Var[ε_tilde; P] Var[εx; P] ∧
          scalarGranger Var[ε_tilde; P] Var[εx; P] < scalarLoca c Var[y_cur; P] Var[εx; P] := by
  let β : ℝ := √(1552 / 735); let σy : ℝ := √3
  let x_cur := witnessLin β (4 / 7) 0 0; let y_cur := witnessLin 0 2 0 0
  let εx := witnessLin 0 0 1 0; let εy := witnessLin 0 0 0 σy
  let x_next := witnessLin ((1 / 4) * β) (8 / 7) 1 0; let y_next := witnessLin 0 1 0 σy
  refine ⟨BoolProd4, _, fairBool4, inferInstance, x_cur, y_cur, x_next, y_next, εx, εy, ?_⟩
  have hβ_sq : β ^ 2 = 1552 / 735 := Real.sq_sqrt (by norm_num)
  have hσ_sq : σy ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx_rec : x_next =ᵐ[fairBool4] fun ω ↦ 1 / 4 * x_cur ω + 1 / 2 * y_cur ω + εx ω :=
    .of_forall fun ω ↦ by simp only [x_next, x_cur, y_cur, εx, witnessLin]; ring
  have hy_rec : y_next =ᵐ[fairBool4] fun ω ↦ (1 / 2 : ℝ) * y_cur ω + εy ω :=
    .of_forall fun ω ↦ by simp only [y_next, y_cur, εy, witnessLin]; ring
  have hxεx : cov[x_cur, εx; fairBool4] = 0 := by rw [cov_witnessLin]; ring
  have hyεx : cov[y_cur, εx; fairBool4] = 0 := by rw [cov_witnessLin]; ring
  have hVx_val : Var[x_cur; fairBool4] = 256 / 105 := by rw [var_witnessLin, hβ_sq]; norm_num
  have hVy_val : Var[y_cur; fairBool4] = 4 := by rw [var_witnessLin]; norm_num
  have hVεx_val : Var[εx; fairBool4] = 1 := by rw [var_witnessLin]; norm_num
  have hcxy_val : cov[x_cur, y_cur; fairBool4] = 8 / 7 := by rw [cov_witnessLin]; norm_num
  have hρ_sq : pearsonCorr x_cur y_cur fairBool4 ^ 2 = 15 / 112 := by
    rw [pearsonCorr_def, div_pow, mul_pow, Real.sq_sqrt (hVx_val ▸ by norm_num),
      Real.sq_sqrt (hVy_val ▸ by norm_num), hcxy_val, hVx_val, hVy_val]; norm_num
  have hloca_val : scalarLoca (1 / 2) Var[y_cur; fairBool4] Var[εx; fairBool4] = 1 := by
    rw [scalarLoca_def, hVy_val, hVεx_val]; norm_num
  have hgc_val := scalarGranger_eq_scalarLoca_mul_one_sub_pearsonCorr_sq
    (memLp_discrete_four x_cur) (memLp_discrete_four y_cur) (memLp_discrete_four εx)
    hx_rec hxεx hyεx (hVx_val ▸ by norm_num) (hVy_val ▸ by norm_num) (hVεx_val ▸ by norm_num)
  dsimp only at hgc_val; rw [hloca_val, hρ_sq] at hgc_val; norm_num at hgc_val
  refine ⟨memLp_discrete_four _, memLp_discrete_four _, memLp_discrete_four _,
    memLp_discrete_four _, hx_rec, hy_rec, hxεx, hyεx, by rw [cov_witnessLin]; ring,
    by rw [cov_witnessLin]; ring, by rw [cov_witnessLin]; ring,
    by rw [var_witnessLin, hVx_val, mul_pow, hβ_sq]; norm_num,
    by rw [var_witnessLin, hVy_val, hσ_sq]; norm_num,
    by rw [cov_witnessLin, hcxy_val]; norm_num, hVx_val ▸ by norm_num,
    hVy_val ▸ by norm_num, hVεx_val ▸ by norm_num, by rw [var_witnessLin, hσ_sq]; norm_num,
    by rw [hcxy_val]; norm_num, by rw [hρ_sq]; norm_num, by rw [hρ_sq]; norm_num,
    by rw [hgc_val]; norm_num, by rw [hgc_val, hloca_val]; norm_num⟩

end NonVacuousWitness

end Papers.arxiv_2610_32867
