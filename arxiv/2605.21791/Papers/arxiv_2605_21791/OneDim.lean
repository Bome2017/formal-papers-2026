module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Hernández, "Completeness of the
   Klein-Gordon oscillator eigenfunctions via Hermite and Laguerre polynomials",
   arXiv:2605.21791 (v1), https://arxiv.org/abs/2605.21791. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2605_21791.Defs
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Lp
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.CompMul
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# One-Dimensional Klein--Gordon Oscillator: Spectral ODE and Completeness

Formalizes Section 2 (`\label{sec:1D}`) of `arXiv:2605.21791v1`.

## Main declarations

* `contDiff_kgoEigenfun1D`, `tendsto_kgoEigenfun1D_cocompact`, `exists_abs_kgoEigenfun1D_le`,
  `kgoEigenfun1D_ode`, `harmonicForm_hermiteFunction`, `energySq1D_sub_sq_div`,
  `sq_neg_energy1D`, `energy1D_branch_symmetry`.
* `feshbachVillars_branch_cancellation`, `feshbachVillars_l2_charge_norm`,
  `tendsto_energy1D_sub_mass_atTop`, `isBigO_energy1D_sub_mass_sub_atTop`.
* `scaleL2Equiv1D`, `coeFn_scaleL2Equiv1D`, `coeFn_scaleL2Equiv1D_symm`, `memLp_kgoEigenfun1D`,
  `kgoEigenfun1DLp`, `inner_kgoEigenfun1DLp`, `integral_kgoEigenfun1D_mul`,
  `orthonormal_kgoEigenfun1DLp`, `kgoHilbertBasis1D`.
* `hasSum_kgoEigenfun1DLp_expansion`, `tsum_inner_mul_inner_kgoEigenfun1DLp`,
  `tsum_norm_sq_inner_kgoEigenfun1DLp`, `tsum_integral_hermite_closure`,
  `delta_scaling`, `delta_scaling_apply`, `integral_comp_scale_mul`,
  `toTemperedDistributionCLM_comp_scale`, `tsum_integral_kgoEigenfun1D_closure`,
  `kgoEigenfun1D_closure_schwartz`, `hasSum_kgoEigenfun1DLp_temperedDistribution`,
  `tendsto_sum_kgoEigenfun1DLp_temperedDistribution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_21791

open Filter MeasureTheory Topology
open scoped ENNReal Real SchwartzMap

/-! ### 1. Regularity, Decay, and 1D KGO Eigenvalue Equation -/

/-- Each 1D Klein--Gordon oscillator eigenfunction `\psi_n` is `C^∞` (`ContDiff ℝ ⊤`). -/
theorem contDiff_kgoEigenfun1D (m ω : ℝ) (n : ℕ) : ContDiff ℝ ⊤ (kgoEigenfun1D m ω n) := by
  have hfun : kgoEigenfun1D m ω n =
      fun x ↦ Real.sqrt (lambda m ω) * TauCeti.hermiteFunction n (lambda m ω * x) :=
    funext (kgoEigenfun1D_eq_sqrt_mul_hermiteFunction m ω n)
  rw [hfun]
  exact contDiff_const.mul
    ((TauCeti.contDiff_hermiteFunction n).comp (contDiff_const.mul contDiff_id))

/-- Each 1D Klein--Gordon oscillator eigenfunction `\psi_n` is continuous. -/
theorem continuous_kgoEigenfun1D (m ω : ℝ) (n : ℕ) : Continuous (kgoEigenfun1D m ω n) :=
  (contDiff_kgoEigenfun1D m ω n).continuous

/-- Each 1D Klein--Gordon oscillator eigenfunction `\psi_n` vanishes at infinity (`cocompact ℝ`)
for `0 < m` and `0 < ω`. -/
theorem tendsto_kgoEigenfun1D_cocompact {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Tendsto (kgoEigenfun1D m ω n) (cocompact ℝ) (𝓝 0) := by
  have hfun : kgoEigenfun1D m ω n =
      fun x ↦ Real.sqrt (lambda m ω) * TauCeti.hermiteFunction n (lambda m ω * x) :=
    funext (kgoEigenfun1D_eq_sqrt_mul_hermiteFunction m ω n)
  have hmul : Tendsto (fun x : ℝ ↦ lambda m ω * x) (cocompact ℝ) (cocompact ℝ) :=
    Filter.tendsto_cocompact_mul_left₀ (lambda_ne_zero hm hω)
  have hherm : Tendsto (TauCeti.hermiteFunction n) (cocompact ℝ) (𝓝 0) := by
    simpa only [TauCeti.coe_hermiteSchwartzMap] using
      (TauCeti.hermiteSchwartzMap n).tendsto_cocompact
  rw [hfun, ← mul_zero (Real.sqrt (lambda m ω))]
  exact tendsto_const_nhds.mul (hherm.comp hmul)

/-- Global uniform boundedness of `kgoEigenfun1D m ω n` on `ℝ`. -/
theorem exists_abs_kgoEigenfun1D_le (m ω : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, |kgoEigenfun1D m ω n x| ≤ C := by
  obtain ⟨C₀, -, hC₀⟩ := (TauCeti.hermiteSchwartzMap n).decay 0 0
  refine ⟨Real.sqrt (lambda m ω) * C₀, fun x ↦ ?_⟩
  have hx := hC₀ (lambda m ω * x)
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
    TauCeti.hermiteSchwartzMap_apply] at hx
  rw [kgoEigenfun1D_eq_sqrt_mul_hermiteFunction, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)

/-- **1D KGO differential equation** (`\eqref{eq:KGO-1D-expanded}`):
`(-d²/dx² + m² ω² x² - m ω) \psi_n(x) = (E_n² - m²) \psi_n(x)`. -/
theorem kgoEigenfun1D_ode {m ω : ℝ} (hm : 0 ≤ m) (hω : 0 ≤ ω) (n : ℕ) (x : ℝ) :
    -deriv (deriv (kgoEigenfun1D m ω n)) x +
        m ^ 2 * ω ^ 2 * x ^ 2 * kgoEigenfun1D m ω n x -
        m * ω * kgoEigenfun1D m ω n x =
      (energySq1D m ω n - m ^ 2) * kgoEigenfun1D m ω n x := by
  have hfun : kgoEigenfun1D m ω n =
      fun y ↦ Real.sqrt (lambda m ω) * TauCeti.hermiteFunction n (lambda m ω * y) :=
    funext (kgoEigenfun1D_eq_sqrt_mul_hermiteFunction m ω n)
  have hd1 : deriv (kgoEigenfun1D m ω n) =
      fun y ↦ Real.sqrt (lambda m ω) *
        deriv (fun z ↦ TauCeti.hermiteFunction n (lambda m ω * z)) y := by
    funext y
    rw [hfun]
    exact deriv_const_mul_field (Real.sqrt (lambda m ω))
  have hd2 : deriv (deriv (kgoEigenfun1D m ω n)) x =
      Real.sqrt (lambda m ω) *
        (lambda m ω ^ 2 * ((lambda m ω * x) ^ 2 - (2 * n + 1)) *
          TauCeti.hermiteFunction n (lambda m ω * x)) := by
    rw [hd1, deriv_const_mul_field (Real.sqrt (lambda m ω)),
      TauCeti.deriv_deriv_hermiteFunction_comp_mul]
  rw [hd2, kgoEigenfun1D_eq_sqrt_mul_hermiteFunction, energySq1D_def]
  have hlam2 : lambda m ω ^ 2 = m * ω := sq_lambda hm hω
  linear_combination
    -(Real.sqrt (lambda m ω) * TauCeti.hermiteFunction n (lambda m ω * x) *
      (lambda m ω ^ 2 * x ^ 2 - (2 * (n : ℝ) + 1))) * hlam2 -
    Real.sqrt (lambda m ω) * TauCeti.hermiteFunction n (lambda m ω * x) * m * ω * x ^ 2 * hlam2

/-- Exact algebraic eigenvalue quotient `(E_n² - m²) / (m ω) = 2 n` (`\eqref{eq:harmonic-form}`,
`\eqref{eq:spectrum-1D}`). -/
theorem energySq1D_sub_sq_div {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) (n : ℕ) :
    (energySq1D m ω n - m ^ 2) / (m * ω) = 2 * (n : ℝ) := by
  rw [energySq1D_def]
  field_simp [hm, hω]
  ring

/-- **Harmonic-oscillator rescaled equation** (`\eqref{eq:harmonic-form}`): in the dimensionless
coordinate `\xi = \lambda x`,
`(-d²/d\xi² + \xi² - 1) h_n(\xi) = ((E_n² - m²) / (m ω)) h_n(\xi)`. -/
theorem harmonicForm_hermiteFunction {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n : ℕ) (ξ : ℝ) :
    -deriv (deriv (TauCeti.hermiteFunction n)) ξ +
        ξ ^ 2 * TauCeti.hermiteFunction n ξ - TauCeti.hermiteFunction n ξ =
      ((energySq1D m ω n - m ^ 2) / (m * ω)) * TauCeti.hermiteFunction n ξ := by
  rw [energySq1D_sub_sq_div hm.ne' hω.ne' n]
  have hosc := TauCeti.hermiteFunction_oscillator n ξ
  linarith

/-- Squared negative branch `(-energy1D m ω n)^2 = energySq1D m ω n`. -/
theorem sq_neg_energy1D {m ω : ℝ} (hm : 0 ≤ m) (hω : 0 ≤ ω) (n : ℕ) :
    (-energy1D m ω n) ^ 2 = energySq1D m ω n := by
  rw [neg_sq, sq_energy1D hm hω n]

/-- **Double branch symmetry**: both signs `± energy1D m ω n` share the squared energy
`energySq1D m ω n`. -/
theorem energy1D_branch_symmetry {m ω : ℝ} (hm : 0 ≤ m) (hω : 0 ≤ ω) (n : ℕ) :
    energy1D m ω n ^ 2 = energySq1D m ω n ∧ (-energy1D m ω n) ^ 2 = energySq1D m ω n :=
  ⟨sq_energy1D hm hω n, sq_neg_energy1D hm hω n⟩

/-! ### 2. Feshbach--Villars Branch Symmetry and Non-Relativistic Limit -/

/-- Branch cancellation of the Feshbach--Villars charge difference `\phi_n - \chi_n` across the
positive and negative energy branches `± E_n`. -/
theorem feshbachVillars_branch_cancellation (m ω : ℝ) (n : ℕ) (x : ℝ) :
    feshbachVillarsPhi m ω n (energy1D m ω n) x -
        feshbachVillarsChi m ω n (energy1D m ω n) x +
      (feshbachVillarsPhi m ω n (-energy1D m ω n) x -
        feshbachVillarsChi m ω n (-energy1D m ω n) x) = 0 := by
  simp only [feshbachVillarsPhi_sub_chi, inv_neg]
  ring

/-- **Non-relativistic limit** (`m → ∞`, `ω` fixed): `E_n(m) - m → n ω`. -/
theorem tendsto_energy1D_sub_mass_atTop {ω : ℝ} (hω : 0 ≤ ω) (n : ℕ) :
    Tendsto (fun m ↦ energy1D m ω n - m) atTop (𝓝 ((n : ℝ) * ω)) := by
  have hden : Tendsto (fun m : ℝ ↦ Real.sqrt (1 + 2 * (n : ℝ) * ω / m) + 1)
      atTop (𝓝 (Real.sqrt (1 + 0) + 1)) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    exact (Real.continuous_sqrt.tendsto _).comp
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))
  have hlim :
      Tendsto (fun m : ℝ ↦ (2 * (n : ℝ) * ω) / (Real.sqrt (1 + 2 * (n : ℝ) * ω / m) + 1))
        atTop (𝓝 ((2 * (n : ℝ) * ω) / (Real.sqrt (1 + 0) + 1))) :=
    tendsto_const_nhds.div hden (by norm_num)
  have hval : (2 * (n : ℝ) * ω) / (Real.sqrt (1 + 0) + 1) = (n : ℝ) * ω := by
    norm_num; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have hE : 0 < energy1D m ω n := energy1D_pos hm hω n
  have hsq : energy1D m ω n ^ 2 = m ^ 2 + 2 * (n : ℝ) * m * ω := by
    rw [sq_energy1D hm.le hω n, energySq1D_def]
  have hfactor : energy1D m ω n = m * Real.sqrt (1 + 2 * (n : ℝ) * ω / m) := by
    rw [energy1D_def, energySq1D_def]
    calc
      Real.sqrt (m ^ 2 + 2 * (n : ℝ) * m * ω)
        = Real.sqrt (m ^ 2 * (1 + 2 * (n : ℝ) * ω / m)) := by
            congr 1; field_simp [hm.ne']
      _ = Real.sqrt (m ^ 2) * Real.sqrt (1 + 2 * (n : ℝ) * ω / m) :=
            Real.sqrt_mul (sq_nonneg m) _
      _ = m * Real.sqrt (1 + 2 * (n : ℝ) * ω / m) := by rw [Real.sqrt_sq hm.le]
  have hne : energy1D m ω n + m ≠ 0 := by linarith
  calc
    (2 * (n : ℝ) * ω) / (Real.sqrt (1 + 2 * (n : ℝ) * ω / m) + 1)
      = (2 * (n : ℝ) * m * ω) / (m * (Real.sqrt (1 + 2 * (n : ℝ) * ω / m) + 1)) := by
          field_simp [hm.ne']
    _ = (energy1D m ω n ^ 2 - m ^ 2) / (energy1D m ω n + m) := by
          rw [hsq, mul_add, ← hfactor, mul_one]; ring
    _ = energy1D m ω n - m := by field_simp [hne]; ring

/-- **Non-relativistic asymptotic remainder** (`m → ∞`, `ω` fixed):
`E_n(m) - (m + n ω) = O(m⁻¹)`. -/
theorem isBigO_energy1D_sub_mass_sub_atTop (ω : ℝ) (n : ℕ) :
    (fun m ↦ energy1D m ω n - (m + (n : ℝ) * ω)) =O[atTop] (fun m ↦ m⁻¹) := by
  set a : ℝ := (n : ℝ) * ω
  refine Asymptotics.IsBigO.of_bound (2 * a ^ 2) ?_
  filter_upwards [eventually_ge_atTop (max 1 (2 * |a| + 1))] with m hm
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : 0 < m := by linarith
  have hm_abs : 2 * |a| + 1 ≤ m := le_trans (le_max_right _ _) hm
  have h2a_pos : 0 < m + 2 * a := by have := neg_abs_le a; linarith
  have ha_ge : m / 2 ≤ m + a := by have := neg_abs_le a; linarith
  have hrad_pos : 0 < energySq1D m ω n := by
    rw [energySq1D_def]; nlinarith [hm_pos, h2a_pos]
  have hE_nonneg : 0 ≤ energy1D m ω n := by rw [energy1D_def]; exact Real.sqrt_nonneg _
  have hE_sq : energy1D m ω n ^ 2 = m ^ 2 + 2 * a * m := by
    rw [energy1D_def, Real.sq_sqrt hrad_pos.le, energySq1D_def]; dsimp only [a]; ring
  have hden_ge : m / 2 ≤ energy1D m ω n + (m + a) := by linarith
  have hden_pos : 0 < energy1D m ω n + (m + a) := by linarith
  have hid : energy1D m ω n - (m + a) = (-a ^ 2) / (energy1D m ω n + (m + a)) := by
    field_simp [hden_pos.ne']; nlinarith [hE_sq]
  rw [hid, Real.norm_eq_abs, abs_div, abs_neg, abs_pow, abs_of_pos hden_pos,
    Real.norm_eq_abs, abs_inv, abs_of_pos hm_pos]
  calc
    |a| ^ 2 / (energy1D m ω n + (m + a))
      ≤ |a| ^ 2 / (m / 2) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_ge
    _ = 2 * a ^ 2 * m⁻¹ := by rw [sq_abs]; ring

/-! ### 3. Unitary Scaling Operator, `L²(ℝ)` Orthonormality, and Hilbert Basis -/

section L2AndHilbertBasis

variable (𝕜 : Type*) [RCLike 𝕜]

private lemma scale_precomp_norm {c : ℝ} (hc : 0 < c)
    (P : Lp 𝕜 2 (volume : Measure ℝ) ≃L[𝕜] Lp 𝕜 2 (volume : Measure ℝ))
    (hae : ∀ f : Lp 𝕜 2 (volume : Measure ℝ), ⇑(P f) =ᵐ[volume] fun x ↦ f (c * x))
    (f : Lp 𝕜 2 (volume : Measure ℝ)) :
    ‖P f‖ = (Real.sqrt c)⁻¹ * ‖f‖ := by
  have hcov : eLpNorm (fun x : ℝ ↦ f ((c⁻¹)⁻¹ • x)) 2 (volume : Measure ℝ) =
      ENNReal.ofReal (|c⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / (2 : ℝ≥0∞).toReal)) *
        eLpNorm f 2 (volume : Measure ℝ) :=
    Measure.eLpNorm_comp_inv_smul volume (⇑f) (inv_ne_zero hc.ne') 2
  have hscale : (fun x : ℝ ↦ f (c * x)) = fun x : ℝ ↦ f ((c⁻¹)⁻¹ • x) := by
    ext x; rw [inv_inv, smul_eq_mul]
  have hexp : |c⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / (2 : ℝ≥0∞).toReal) = (Real.sqrt c)⁻¹ := by
    rw [Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat, abs_of_pos (inv_pos.mpr hc),
      ← Real.sqrt_inv, Real.sqrt_eq_rpow, one_div]
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hae f), hscale, hcov, hexp,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg c))]

/-- **Unitary 1D dilation on `L²(ℝ; 𝕜)`**: `f ↦ (x ↦ √c • f (c * x))` for `0 < c`, as a
`𝕜`-linear isometric equivalence. -/
def scaleL2Equiv1D {c : ℝ} (hc : 0 < c) :
    Lp 𝕜 2 (volume : Measure ℝ) ≃ₗᵢ[𝕜] Lp 𝕜 2 (volume : Measure ℝ) :=
  let P : Lp 𝕜 2 (volume : Measure ℝ) ≃L[𝕜] Lp 𝕜 2 (volume : Measure ℝ) :=
    Lp.compEquivOfMapLeSmul 𝕜
      (measurable_const_smul c) ENNReal.ofReal_ne_top
      (Measure.map_addHaar_smul volume hc.ne').le
      (measurable_const_smul c⁻¹) ENNReal.ofReal_ne_top
      (Measure.map_addHaar_smul volume (inv_ne_zero hc.ne')).le
      (fun x ↦ inv_smul_smul₀ hc.ne' x) (fun x ↦ smul_inv_smul₀ hc.ne' x)
  have hα : (algebraMap ℝ 𝕜 (Real.sqrt c)) ≠ 0 := by
    rw [RCLike.algebraMap_eq_ofReal]
    exact RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  { (P.toLinearEquiv.trans (LinearEquiv.smulOfNeZero 𝕜 _ _ hα)) with
    norm_map' f := by
      have hae : ∀ g : Lp 𝕜 2 (volume : Measure ℝ), ⇑(P g) =ᵐ[volume] fun x ↦ g (c * x) := by
        intro g
        dsimp only [P]
        rw [Lp.compEquivOfMapLeSmul_apply]
        filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := 𝕜) (measurable_const_smul c)
          ENNReal.ofReal_ne_top (Measure.map_addHaar_smul volume hc.ne').le g] with x hx
        simpa [smul_eq_mul] using hx
      have hP := scale_precomp_norm 𝕜 hc P hae f
      have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
      rw [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        LinearEquiv.smulOfNeZero_apply, norm_smul, RCLike.algebraMap_eq_ofReal,
        RCLike.norm_ofReal, abs_of_pos hs, hP, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] }

/-- Pointwise a.e. action of `scaleL2Equiv1D`: `(scaleL2Equiv1D 𝕜 hc f) x = √c • f (c * x)`. -/
theorem coeFn_scaleL2Equiv1D {c : ℝ} (hc : 0 < c) (f : Lp 𝕜 2 (volume : Measure ℝ)) :
    ⇑(scaleL2Equiv1D 𝕜 hc f) =ᵐ[volume] fun x ↦ Real.sqrt c • f (c * x) := by
  have h : scaleL2Equiv1D 𝕜 hc f = (algebraMap ℝ 𝕜 (Real.sqrt c)) •
      Lp.compOfMapLeSmul 𝕜 (measurable_const_smul c) ENNReal.ofReal_ne_top
        (Measure.map_addHaar_smul volume hc.ne').le f := by
    simp only [scaleL2Equiv1D, LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, Lp.compEquivOfMapLeSmul_apply,
      LinearEquiv.smulOfNeZero_apply]
  rw [h]
  filter_upwards [Lp.coeFn_smul (algebraMap ℝ 𝕜 (Real.sqrt c))
      (Lp.compOfMapLeSmul 𝕜 (measurable_const_smul c) ENNReal.ofReal_ne_top
        (Measure.map_addHaar_smul volume hc.ne').le f),
    Lp.coeFn_compOfMapLeSmul (𝕜 := 𝕜) (measurable_const_smul c) ENNReal.ofReal_ne_top
      (Measure.map_addHaar_smul volume hc.ne').le f] with x hx hy
  rw [hx, Pi.smul_apply, hy, Function.comp_apply, smul_eq_mul, smul_eq_mul, Algebra.smul_def]

/-- Scaling by `1` is the identity on `L²(ℝ; 𝕜)`. -/
@[simp]
theorem scaleL2Equiv1D_one (f : Lp 𝕜 2 (volume : Measure ℝ)) :
    scaleL2Equiv1D 𝕜 one_pos f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_scaleL2Equiv1D 𝕜 one_pos f] with x hx
  rw [hx, Real.sqrt_one, one_smul, one_mul]

/-- Multiplicativity of `scaleL2Equiv1D`: scaling by `c * d` equals scaling by `d` then `c`. -/
theorem scaleL2Equiv1D_mul {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    scaleL2Equiv1D 𝕜 (mul_pos hc hd) =
      (scaleL2Equiv1D 𝕜 hd).trans (scaleL2Equiv1D 𝕜 hc) := by
  refine LinearIsometryEquiv.ext fun f ↦ Lp.ext ?_
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ c * x) volume volume :=
    QuasiMeasurePreserving.of_map_le_smul (measurable_const_smul c)
      (Measure.map_addHaar_smul volume hc.ne').le
  filter_upwards [coeFn_scaleL2Equiv1D 𝕜 (mul_pos hc hd) f,
    coeFn_scaleL2Equiv1D 𝕜 hc (scaleL2Equiv1D 𝕜 hd f),
    hqmp.ae_eq_comp (coeFn_scaleL2Equiv1D 𝕜 hd f)] with x hx hy hz
  simp only [Function.comp_apply] at hz
  rw [hx, LinearIsometryEquiv.trans_apply, hy, hz, smul_smul, ← Real.sqrt_mul hc.le,
    mul_comm c d, mul_assoc]

/-- The inverse of `scaleL2Equiv1D 𝕜 hc` is `scaleL2Equiv1D 𝕜 (inv_pos.mpr hc)`. -/
@[simp]
theorem scaleL2Equiv1D_symm {c : ℝ} (hc : 0 < c) :
    (scaleL2Equiv1D 𝕜 hc).symm = scaleL2Equiv1D 𝕜 (inv_pos.mpr hc) := by
  refine LinearIsometryEquiv.ext fun f ↦ (scaleL2Equiv1D 𝕜 hc).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.trans_apply,
    ← scaleL2Equiv1D_mul 𝕜 hc (inv_pos.mpr hc)]
  simp only [mul_inv_cancel₀ hc.ne', scaleL2Equiv1D_one]

/-- Pointwise a.e. action of `(scaleL2Equiv1D 𝕜 hc).symm`:
`((scaleL2Equiv1D 𝕜 hc).symm f) x = √(c⁻¹) • f (c⁻¹ * x)`. -/
theorem coeFn_scaleL2Equiv1D_symm {c : ℝ} (hc : 0 < c) (f : Lp 𝕜 2 (volume : Measure ℝ)) :
    ⇑((scaleL2Equiv1D 𝕜 hc).symm f) =ᵐ[volume] fun x ↦ Real.sqrt c⁻¹ • f (c⁻¹ * x) := by
  rw [scaleL2Equiv1D_symm]
  exact coeFn_scaleL2Equiv1D 𝕜 (inv_pos.mpr hc) f

/-- `L²(ℝ; 𝕜)` membership of the scalar-cast 1D KGO eigenfunction `kgoEigenfun1D m ω n`. -/
theorem memLp_kgoEigenfun1D {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    MemLp (fun x ↦ algebraMap ℝ 𝕜 (kgoEigenfun1D m ω n x)) 2 volume := by
  let v := scaleL2Equiv1D 𝕜 (lambda_pos hm hω) (TauCeti.hermiteFunctionLp 𝕜 n)
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ lambda m ω * x) volume volume :=
    QuasiMeasurePreserving.of_map_le_smul (measurable_const_smul (lambda m ω))
      (Measure.map_addHaar_smul volume (lambda_ne_zero hm hω)).le
  refine (Lp.memLp v).ae_eq ?_
  filter_upwards [coeFn_scaleL2Equiv1D 𝕜 (lambda_pos hm hω) (TauCeti.hermiteFunctionLp 𝕜 n),
    hqmp.ae_eq_comp (TauCeti.coeFn_hermiteFunctionLp (𝕜 := 𝕜) n)] with x hx hy
  simp only [Function.comp_apply] at hy
  rw [hx, hy, Algebra.smul_def, ← map_mul, kgoEigenfun1D_eq_sqrt_mul_hermiteFunction]

/-- The `n`-th 1D KGO eigenfunction `\psi_n` packaged as a vector in `Lp 𝕜 2 volume`. -/
def kgoEigenfun1DLp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Lp 𝕜 2 (volume : Measure ℝ) :=
  (memLp_kgoEigenfun1D 𝕜 hm hω n).toLp _

/-- Definitional unfolding of `kgoEigenfun1DLp`. -/
theorem kgoEigenfun1DLp_def {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    kgoEigenfun1DLp 𝕜 hm hω n = (memLp_kgoEigenfun1D 𝕜 hm hω n).toLp _ := by
  unfold kgoEigenfun1DLp
  rfl

/-- A.e. representative of `kgoEigenfun1DLp`. -/
theorem coeFn_kgoEigenfun1DLp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    ⇑(kgoEigenfun1DLp 𝕜 hm hω n) =ᵐ[volume] fun x ↦ algebraMap ℝ 𝕜 (kgoEigenfun1D m ω n x) :=
  MemLp.coeFn_toLp _

/-- Real-scalar a.e. representative of `kgoEigenfun1DLp ℝ`. -/
theorem coeFn_kgoEigenfun1DLp_real {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    ⇑(kgoEigenfun1DLp ℝ hm hω n) =ᵐ[volume] kgoEigenfun1D m ω n := by
  filter_upwards [coeFn_kgoEigenfun1DLp ℝ hm hω n] with x hx
  simpa using hx

/-- Unitary transport relation: `kgoEigenfun1DLp` is the image of `TauCeti.hermiteFunctionLp`
under `scaleL2Equiv1D`. -/
theorem kgoEigenfun1DLp_eq_scaleL2Equiv1D {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    kgoEigenfun1DLp 𝕜 hm hω n =
      scaleL2Equiv1D 𝕜 (lambda_pos hm hω) (TauCeti.hermiteFunctionLp 𝕜 n) := by
  refine Lp.ext ?_
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ lambda m ω * x) volume volume :=
    QuasiMeasurePreserving.of_map_le_smul (measurable_const_smul (lambda m ω))
      (Measure.map_addHaar_smul volume (lambda_ne_zero hm hω)).le
  filter_upwards [coeFn_kgoEigenfun1DLp 𝕜 hm hω n,
    coeFn_scaleL2Equiv1D 𝕜 (lambda_pos hm hω) (TauCeti.hermiteFunctionLp 𝕜 n),
    hqmp.ae_eq_comp (TauCeti.coeFn_hermiteFunctionLp (𝕜 := 𝕜) n)] with x hx hy hz
  simp only [Function.comp_apply] at hz
  rw [hx, hy, hz, Algebra.smul_def, ← map_mul, kgoEigenfun1D_eq_sqrt_mul_hermiteFunction]

/-- Inner-product orthonormality of `kgoEigenfun1DLp` in `L²(ℝ; 𝕜)`. -/
theorem inner_kgoEigenfun1DLp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (j k : ℕ) :
    inner 𝕜 (kgoEigenfun1DLp 𝕜 hm hω j) (kgoEigenfun1DLp 𝕜 hm hω k) =
      if j = k then (1 : 𝕜) else 0 := by
  rw [kgoEigenfun1DLp_eq_scaleL2Equiv1D, kgoEigenfun1DLp_eq_scaleL2Equiv1D,
    LinearIsometryEquiv.inner_map_map, TauCeti.inner_hermiteFunctionLp]

/-- Orthonormality of the 1D KGO eigenfunctions as a family in `L²(ℝ; 𝕜)`. -/
theorem orthonormal_kgoEigenfun1DLp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) :
    Orthonormal 𝕜 (kgoEigenfun1DLp 𝕜 hm hω) :=
  orthonormal_iff_ite.mpr (inner_kgoEigenfun1DLp 𝕜 hm hω)

/-- Unit norm of each `kgoEigenfun1DLp`. -/
@[simp]
theorem norm_kgoEigenfun1DLp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    ‖kgoEigenfun1DLp 𝕜 hm hω n‖ = 1 :=
  (orthonormal_kgoEigenfun1DLp 𝕜 hm hω).norm_eq_one n

/-- **1D KGO Hilbert basis of `L²(ℝ; 𝕜)`**, obtained by transporting `TauCeti.hermiteHilbertBasis`
through the unitary dilation `scaleL2Equiv1D`. -/
def kgoHilbertBasis1D {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume : Measure ℝ)) :=
  (TauCeti.hermiteHilbertBasis 𝕜).mapₗᵢ (scaleL2Equiv1D 𝕜 (lambda_pos hm hω))

/-- Function-level identification of `kgoHilbertBasis1D` with `kgoEigenfun1DLp`. -/
@[simp]
theorem coe_kgoHilbertBasis1D {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) :
    ⇑(kgoHilbertBasis1D 𝕜 hm hω) = kgoEigenfun1DLp 𝕜 hm hω := by
  funext n
  rw [kgoHilbertBasis1D, HilbertBasis.mapₗᵢ_apply, TauCeti.coe_hermiteHilbertBasis,
    kgoEigenfun1DLp_eq_scaleL2Equiv1D]

/-- The `n`-th basis vector of `kgoHilbertBasis1D` is `kgoEigenfun1DLp 𝕜 hm hω n`. -/
theorem kgoHilbertBasis1D_apply {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    kgoHilbertBasis1D 𝕜 hm hω n = kgoEigenfun1DLp 𝕜 hm hω n := by
  simp

/-- A.e. representative of the `n`-th vector of `kgoHilbertBasis1D`. -/
theorem coeFn_kgoHilbertBasis1D {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    ⇑(kgoHilbertBasis1D 𝕜 hm hω n) =ᵐ[volume]
      fun x ↦ algebraMap ℝ 𝕜 (kgoEigenfun1D m ω n x) := by
  rw [kgoHilbertBasis1D_apply]
  exact coeFn_kgoEigenfun1DLp 𝕜 hm hω n

/-- Coordinate functional of `kgoHilbertBasis1D`. -/
@[simp]
theorem kgoHilbertBasis1D_repr_apply {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (f : Lp 𝕜 2 (volume : Measure ℝ)) (n : ℕ) :
    (kgoHilbertBasis1D 𝕜 hm hω).repr f n = inner 𝕜 (kgoEigenfun1DLp 𝕜 hm hω n) f := by
  simpa using (kgoHilbertBasis1D 𝕜 hm hω).repr_apply_apply f n

end L2AndHilbertBasis

/-- **1D pointwise orthonormality** (`\eqref{eq:orthonorm-1D}`):
`∫ ψ_j(x) ψ_k(x) dx = δ_{jk}`. -/
theorem integral_kgoEigenfun1D_mul {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (j k : ℕ) :
    ∫ x : ℝ, kgoEigenfun1D m ω j x * kgoEigenfun1D m ω k x = if j = k then 1 else 0 := by
  have h : inner ℝ (kgoEigenfun1DLp ℝ hm hω j) (kgoEigenfun1DLp ℝ hm hω k) =
      ∫ x : ℝ, kgoEigenfun1D m ω j x * kgoEigenfun1D m ω k x := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_kgoEigenfun1DLp_real hm hω j,
      coeFn_kgoEigenfun1DLp_real hm hω k] with x hj hk
    rw [hj, hk, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  rw [← h, inner_kgoEigenfun1DLp]

/-- **Feshbach--Villars charge-norm pairing** (`L200-208`):
`∫ φ_j φ_k - ∫ χ_j χ_k = E⁻¹ δ_{jk}` for `0 < m`, `0 < ω`, and `E ≠ 0`. -/
theorem feshbachVillars_l2_charge_norm {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (j k : ℕ) {E : ℝ} (hE : E ≠ 0) :
    (∫ x : ℝ, feshbachVillarsPhi m ω j E x * feshbachVillarsPhi m ω k E x) -
        (∫ x : ℝ, feshbachVillarsChi m ω j E x * feshbachVillarsChi m ω k E x) =
      if j = k then E⁻¹ else 0 := by
  have hphi : (fun x : ℝ ↦ feshbachVillarsPhi m ω j E x * feshbachVillarsPhi m ω k E x) =
      fun x ↦ ((1 + E⁻¹) / 2) ^ 2 * (kgoEigenfun1D m ω j x * kgoEigenfun1D m ω k x) := by
    ext x; rw [feshbachVillarsPhi_def, feshbachVillarsPhi_def]; ring
  have hchi : (fun x : ℝ ↦ feshbachVillarsChi m ω j E x * feshbachVillarsChi m ω k E x) =
      fun x ↦ ((1 - E⁻¹) / 2) ^ 2 * (kgoEigenfun1D m ω j x * kgoEigenfun1D m ω k x) := by
    ext x; rw [feshbachVillarsChi_def, feshbachVillarsChi_def]; ring
  rw [hphi, hchi, integral_const_mul, integral_const_mul, integral_kgoEigenfun1D_mul hm hω j k]
  have hcoeff : ((1 + E⁻¹) / 2) ^ 2 - ((1 - E⁻¹) / 2) ^ 2 = E⁻¹ := by
    field_simp [hE]; ring
  split_ifs
  · linarith
  · ring

/-! ### 4. Completeness, Parseval, Hermite Closure, Delta Scaling, and 1D Closure -/

section Completeness

variable (𝕜 : Type*) [RCLike 𝕜]

/-- **Completeness expansion in `L²(ℝ; 𝕜)`**: `f = ∑' n, ⟪ψ_n, f⟫ ψ_n`. -/
theorem hasSum_kgoEigenfun1DLp_expansion {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (f : Lp 𝕜 2 (volume : Measure ℝ)) :
    HasSum (fun n : ℕ ↦ inner 𝕜 (kgoEigenfun1DLp 𝕜 hm hω n) f • kgoEigenfun1DLp 𝕜 hm hω n) f := by
  simpa [kgoHilbertBasis1D_repr_apply] using (kgoHilbertBasis1D 𝕜 hm hω).hasSum_repr f

/-- **Polarized Parseval identity**: `∑' n, ⟪f, ψ_n⟫ ⟪ψ_n, g⟫ = ⟪f, g⟫`. -/
theorem tsum_inner_mul_inner_kgoEigenfun1DLp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (f g : Lp 𝕜 2 (volume : Measure ℝ)) :
    ∑' n : ℕ, inner 𝕜 f (kgoEigenfun1DLp 𝕜 hm hω n) * inner 𝕜 (kgoEigenfun1DLp 𝕜 hm hω n) g =
      inner 𝕜 f g := by
  simpa using (kgoHilbertBasis1D 𝕜 hm hω).tsum_inner_mul_inner f g

/-- **Norm-square Parseval identity**: `∑' n, ‖⟪ψ_n, f⟫‖² = ‖f‖²`. -/
theorem tsum_norm_sq_inner_kgoEigenfun1DLp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (f : Lp 𝕜 2 (volume : Measure ℝ)) :
    ∑' n : ℕ, ‖inner 𝕜 (kgoEigenfun1DLp 𝕜 hm hω n) f‖ ^ 2 = ‖f‖ ^ 2 := by
  simpa using (kgoHilbertBasis1D 𝕜 hm hω).tsum_norm_sq_inner f

/-- Summability of squared coordinates in `kgoHilbertBasis1D`. -/
theorem summable_norm_sq_inner_kgoEigenfun1DLp {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (f : Lp 𝕜 2 (volume : Measure ℝ)) :
    Summable fun n : ℕ ↦ ‖inner 𝕜 (kgoEigenfun1DLp 𝕜 hm hω n) f‖ ^ 2 := by
  simpa using (kgoHilbertBasis1D 𝕜 hm hω).summable_norm_sq_inner f

end Completeness

/-- **Explicit integral form of the Hermite closure relation** (`\eqref{eq:hermite-closure}`):
for `f, g ∈ L²(ℝ; 𝕜)`,
`∑' n, (∫ ξ, star (f ξ) * h_n(ξ)) * (∫ ξ', h_n(ξ') * g(ξ')) = ∫ ξ, star (f ξ) * g(ξ)`. -/
theorem tsum_integral_hermite_closure {𝕜 : Type*} [RCLike 𝕜] {f g : ℝ → 𝕜}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∑' n : ℕ,
        (∫ ξ : ℝ, star (f ξ) * algebraMap ℝ 𝕜 (TauCeti.hermiteFunction n ξ)) *
        (∫ ξ' : ℝ, algebraMap ℝ 𝕜 (TauCeti.hermiteFunction n ξ') * g ξ') =
      ∫ ξ : ℝ, star (f ξ) * g ξ := by
  have h1 (n : ℕ) :
      inner 𝕜 (hf.toLp f) (TauCeti.hermiteFunctionLp 𝕜 n) =
        ∫ ξ : ℝ, star (f ξ) * algebraMap ℝ 𝕜 (TauCeti.hermiteFunction n ξ) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, TauCeti.coeFn_hermiteFunctionLp (𝕜 := 𝕜) n] with ξ hξf hξh
    rw [hξf, hξh, RCLike.inner_apply, mul_comm]
    simp [RCLike.star_def]
  have h2 (n : ℕ) :
      inner 𝕜 (TauCeti.hermiteFunctionLp 𝕜 n) (hg.toLp g) =
        ∫ ξ' : ℝ, algebraMap ℝ 𝕜 (TauCeti.hermiteFunction n ξ') * g ξ' := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_hermiteFunctionLp (𝕜 := 𝕜) n, hg.coeFn_toLp] with ξ' hξh hξg
    rw [hξh, hξg, RCLike.inner_apply, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, mul_comm]
  have hfg :
      inner 𝕜 (hf.toLp f) (hg.toLp g) = ∫ ξ : ℝ, star (f ξ) * g ξ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ξ hξf hξg
    rw [hξf, hξg, RCLike.inner_apply, mul_comm]
    simp [RCLike.star_def]
  simpa only [h1, h2, hfg] using
    TauCeti.tsum_inner_mul_inner_hermiteFunctionLp (hf.toLp f) (hg.toLp g)

/-- **Dirac delta scaling identity** (`\eqref{eq:delta-scaling}`) in `𝓢'(ℝ, ℂ)`:
for `c > 0` and `x' : ℝ`, pulling `TemperedDistribution.delta (c * x')` back along the
dilation `ξ ↦ c⁻¹ • ξ` with Jacobian `c⁻¹` yields `c⁻¹ • TemperedDistribution.delta x'`,
representing `\delta(c(x - x')) = c⁻¹ \delta(x - x')`. -/
theorem delta_scaling {c : ℝ} (hc : 0 < c) (x' : ℝ) :
    (c⁻¹ : ℂ) • PointwiseConvergenceCLM.precomp ℂ
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft (Units.mk0 c⁻¹ (inv_ne_zero hc.ne'))))
        (TemperedDistribution.delta (c * x')) =
      (c⁻¹ : ℂ) • TemperedDistribution.delta x' := by
  ext φ
  change (c⁻¹ : ℂ) * TemperedDistribution.delta (c * x')
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c⁻¹ (inv_ne_zero hc.ne'))) φ) =
    (c⁻¹ : ℂ) * TemperedDistribution.delta x' φ
  simp [inv_mul_cancel_left₀ hc.ne']

/-- Pointwise test-function evaluation of `delta_scaling` (`\eqref{eq:delta-scaling}`). -/
theorem delta_scaling_apply {c : ℝ} (hc : 0 < c) (x' : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    ((c⁻¹ : ℂ) • TemperedDistribution.delta (c * x'))
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft (Units.mk0 c⁻¹ (inv_ne_zero hc.ne'))) φ) =
      (c⁻¹ : ℂ) * φ x' := by
  have h : (c⁻¹ : ℂ) * TemperedDistribution.delta (c * x')
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c⁻¹ (inv_ne_zero hc.ne'))) φ) =
      (c⁻¹ : ℂ) * TemperedDistribution.delta x' φ :=
    congrArg (fun T : 𝓢'(ℝ, ℂ) ↦ T φ) (delta_scaling hc x')
  simpa only [smul_apply, smul_eq_mul, TemperedDistribution.delta_apply] using h

/-- **Integral scaling law** underlying `\eqref{eq:delta-scaling}`:
`c⁻¹ * ∫ ξ, f (c⁻¹ * ξ) * g (c⁻¹ * ξ) = ∫ x, f x * g x` for `0 < c`. -/
theorem integral_comp_scale_mul {𝕜 : Type*} [RCLike 𝕜] {c : ℝ} (hc : 0 < c) (f g : ℝ → 𝕜) :
    (c⁻¹ : 𝕜) * ∫ ξ : ℝ, f (c⁻¹ * ξ) * g (c⁻¹ * ξ) = ∫ x : ℝ, f x * g x := by
  have hcov : (∫ ξ : ℝ, f (c⁻¹ * ξ) * g (c⁻¹ * ξ)) = c • ∫ x : ℝ, f x * g x := by
    simpa only [abs_of_pos hc] using
      Measure.integral_comp_inv_mul_left (fun x : ℝ ↦ f x * g x) c
  rw [hcov, ← algebraMap_smul 𝕜 c, smul_eq_mul, ← mul_assoc, RCLike.algebraMap_eq_ofReal,
    ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, inv_mul_cancel₀ hc.ne', RCLike.ofReal_one, one_mul]

/-- Distributional scaling of a Schwartz function `f : 𝓢(ℝ, ℂ)` pulled back by `x ↦ c * x`. -/
theorem toTemperedDistributionCLM_comp_scale {c : ℝ} (hc : 0 < c) (f : 𝓢(ℝ, ℂ)) :
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) f : 𝓢'(ℝ, ℂ)) =
      (c⁻¹ : ℂ) • PointwiseConvergenceCLM.precomp ℂ
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft (Units.mk0 c⁻¹ (inv_ne_zero hc.ne'))))
        (f : 𝓢'(ℝ, ℂ)) := by
  ext φ
  change (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')) f : 𝓢'(ℝ, ℂ)) φ =
      (c⁻¹ : ℂ) * (f : 𝓢'(ℝ, ℂ)) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c⁻¹ (inv_ne_zero hc.ne'))) φ)
  rw [SchwartzMap.coe_apply, SchwartzMap.coe_apply]
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
  rw [← integral_comp_scale_mul hc (fun x ↦ φ x) (fun x ↦ f (c * x))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [mul_inv_cancel_left₀ hc.ne']

private lemma memLp_comp_inv_mul {𝕜 : Type*} [RCLike 𝕜] {c : ℝ} (hc : 0 < c)
    {f : ℝ → 𝕜} (hf : MemLp f 2 volume) :
    MemLp (fun ξ : ℝ ↦ f (c⁻¹ * ξ)) 2 volume := by
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ c⁻¹ * ξ) volume volume :=
    QuasiMeasurePreserving.of_map_le_smul (measurable_const_smul c⁻¹)
      (Measure.map_addHaar_smul volume (inv_ne_zero hc.ne')).le
  let h := scaleL2Equiv1D 𝕜 (inv_pos.mpr hc) (hf.toLp f)
  have hae : ⇑h =ᵐ[volume] fun ξ ↦ Real.sqrt c⁻¹ • f (c⁻¹ * ξ) := by
    filter_upwards [coeFn_scaleL2Equiv1D 𝕜 (inv_pos.mpr hc) (hf.toLp f),
      hqmp.ae_eq_comp hf.coeFn_toLp] with ξ hξ1 hξ2
    simpa [Function.comp_apply] using hξ1.trans (congrArg (Real.sqrt c⁻¹ • ·) hξ2)
  have hmem : MemLp (fun ξ ↦ Real.sqrt c⁻¹ • f (c⁻¹ * ξ)) 2 volume := (Lp.memLp h).ae_eq hae
  have hs0 : Real.sqrt c⁻¹ ≠ 0 := (Real.sqrt_pos.mpr (inv_pos.mpr hc)).ne'
  have hfun : (fun ξ : ℝ ↦ f (c⁻¹ * ξ)) =
      fun ξ ↦ (Real.sqrt c⁻¹)⁻¹ • (Real.sqrt c⁻¹ • f (c⁻¹ * ξ)) := by
    ext ξ; rw [inv_smul_smul₀ hs0]
  rw [hfun]
  exact hmem.const_smul (Real.sqrt c⁻¹)⁻¹

private lemma integral_mul_kgoEigenfun1D_eq {𝕜 : Type*} [RCLike 𝕜] {m ω : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (n : ℕ) (u : ℝ → 𝕜) :
    ∫ x : ℝ, u x * algebraMap ℝ 𝕜 (kgoEigenfun1D m ω n x) =
      algebraMap ℝ 𝕜 (Real.sqrt (lambda m ω) * (lambda m ω)⁻¹) *
        ∫ ξ : ℝ, u ((lambda m ω)⁻¹ * ξ) * algebraMap ℝ 𝕜 (TauCeti.hermiteFunction n ξ) := by
  have hlam : 0 < lambda m ω := lambda_pos hm hω
  have hcov := Measure.integral_comp_inv_mul_left
    (fun x : ℝ ↦ u x * algebraMap ℝ 𝕜 (kgoEigenfun1D m ω n x)) (lambda m ω)
  have hinv : (∫ x : ℝ, u x * algebraMap ℝ 𝕜 (kgoEigenfun1D m ω n x)) =
      (lambda m ω)⁻¹ • ∫ ξ : ℝ, u ((lambda m ω)⁻¹ * ξ) *
        algebraMap ℝ 𝕜 (kgoEigenfun1D m ω n ((lambda m ω)⁻¹ * ξ)) := by
    rw [hcov, abs_of_pos hlam, inv_smul_smul₀ hlam.ne']
  rw [hinv, ← algebraMap_smul 𝕜 (lambda m ω)⁻¹, smul_eq_mul]
  have hpt : (fun ξ : ℝ ↦ u ((lambda m ω)⁻¹ * ξ) *
        algebraMap ℝ 𝕜 (kgoEigenfun1D m ω n ((lambda m ω)⁻¹ * ξ))) =
      fun ξ ↦ algebraMap ℝ 𝕜 (Real.sqrt (lambda m ω)) *
        (u ((lambda m ω)⁻¹ * ξ) * algebraMap ℝ 𝕜 (TauCeti.hermiteFunction n ξ)) := by
    ext ξ
    rw [kgoEigenfun1D_eq_sqrt_mul_hermiteFunction, mul_inv_cancel_left₀ hlam.ne', map_mul]
    ring
  rw [hpt, integral_const_mul, map_mul]
  ring

/-- Termwise rescaling identity (`\eqref{eq:sum-1D}`): substituting `\xi = \lambda x` expresses
the 1D KGO closure summand as `\lambda⁻¹` times the Hermite closure summand on rescaled
functions. -/
theorem integral_kgoEigenfun1D_mul_eq_rescaled {𝕜 : Type*} [RCLike 𝕜] {m ω : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (n : ℕ) (f g : ℝ → 𝕜) :
    (∫ x : ℝ, star (f x) * algebraMap ℝ 𝕜 (kgoEigenfun1D m ω n x)) *
        (∫ x' : ℝ, algebraMap ℝ 𝕜 (kgoEigenfun1D m ω n x') * g x') =
      (algebraMap ℝ 𝕜 (lambda m ω)⁻¹) *
        ((∫ ξ : ℝ, star (f ((lambda m ω)⁻¹ * ξ)) *
            algebraMap ℝ 𝕜 (TauCeti.hermiteFunction n ξ)) *
          (∫ ξ' : ℝ, algebraMap ℝ 𝕜 (TauCeti.hermiteFunction n ξ') *
            g ((lambda m ω)⁻¹ * ξ'))) := by
  have hlam : 0 < lambda m ω := lambda_pos hm hω
  have h1 := integral_mul_kgoEigenfun1D_eq hm hω n (fun x ↦ star (f x))
  have h2 : (∫ x' : ℝ, algebraMap ℝ 𝕜 (kgoEigenfun1D m ω n x') * g x') =
      algebraMap ℝ 𝕜 (Real.sqrt (lambda m ω) * (lambda m ω)⁻¹) *
        ∫ ξ' : ℝ, algebraMap ℝ 𝕜 (TauCeti.hermiteFunction n ξ') *
          g ((lambda m ω)⁻¹ * ξ') := by
    simpa only [mul_comm] using integral_mul_kgoEigenfun1D_eq hm hω n g
  have hsq : Real.sqrt (lambda m ω) * (lambda m ω)⁻¹ *
      (Real.sqrt (lambda m ω) * (lambda m ω)⁻¹) = (lambda m ω)⁻¹ := by
    calc
      Real.sqrt (lambda m ω) * (lambda m ω)⁻¹ * (Real.sqrt (lambda m ω) * (lambda m ω)⁻¹)
        = (Real.sqrt (lambda m ω) * Real.sqrt (lambda m ω)) *
            ((lambda m ω)⁻¹ * (lambda m ω)⁻¹) := by ring
      _ = lambda m ω * ((lambda m ω)⁻¹ * (lambda m ω)⁻¹) := by rw [Real.mul_self_sqrt hlam.le]
      _ = (lambda m ω)⁻¹ := by field_simp [hlam.ne']
  have hmul :
      algebraMap ℝ 𝕜 (Real.sqrt (lambda m ω) * (lambda m ω)⁻¹) *
        algebraMap ℝ 𝕜 (Real.sqrt (lambda m ω) * (lambda m ω)⁻¹) =
      algebraMap ℝ 𝕜 (lambda m ω)⁻¹ := by
    rw [← map_mul, hsq]
  rw [h1, h2, ← hmul]
  ring

/-- **1D KGO closure relation (`L²` integral pairing)** (`\eqref{eq:closure-1D}`):
derived by `\lambda`-rescaling via `\eqref{eq:sum-1D}`, `\eqref{eq:hermite-closure}`, and
`\eqref{eq:delta-scaling}`. -/
theorem tsum_integral_kgoEigenfun1D_closure {𝕜 : Type*} [RCLike 𝕜] {m ω : ℝ}
    (hm : 0 < m) (hω : 0 < ω) {f g : ℝ → 𝕜} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∑' n : ℕ,
        (∫ x : ℝ, star (f x) * algebraMap ℝ 𝕜 (kgoEigenfun1D m ω n x)) *
        (∫ x' : ℝ, algebraMap ℝ 𝕜 (kgoEigenfun1D m ω n x') * g x') =
      ∫ x : ℝ, star (f x) * g x := by
  have hlam : 0 < lambda m ω := lambda_pos hm hω
  simp_rw [integral_kgoEigenfun1D_mul_eq_rescaled hm hω _ f g, tsum_mul_left]
  rw [tsum_integral_hermite_closure (memLp_comp_inv_mul hlam hf) (memLp_comp_inv_mul hlam hg)]
  have hscale := integral_comp_scale_mul hlam (fun x ↦ star (f x)) g
  simpa only [RCLike.algebraMap_eq_ofReal, RCLike.ofReal_inv] using hscale

/-- **1D KGO closure relation on Schwartz test functions** (`\eqref{eq:closure-1D}`):
for `φ χ : 𝓢(ℝ, ℂ)`,
`∑' n, (∫ x, φ x * \psi_n(x)) * (∫ x', \psi_n(x') * χ x') = ∫ x, φ x * χ x`. -/
theorem kgoEigenfun1D_closure_schwartz {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (φ χ : 𝓢(ℝ, ℂ)) :
    ∑' n : ℕ,
        (∫ x : ℝ, φ x * (kgoEigenfun1D m ω n x : ℂ)) *
        (∫ x' : ℝ, (kgoEigenfun1D m ω n x' : ℂ) * χ x') =
      ∫ x : ℝ, φ x * χ x := by
  let φc : 𝓢(ℝ, ℂ) := φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have h := tsum_integral_kgoEigenfun1D_closure (𝕜 := ℂ) hm hω (φc.memLp 2) (χ.memLp 2)
  have hstar : ∀ x : ℝ, star (φc x) = φ x := fun x ↦ by simp [φc]
  simpa only [hstar, RCLike.algebraMap_eq_ofReal, Complex.coe_algebraMap] using h

/-- **Weak-* completeness in `TemperedDistribution` (`𝓢'(ℝ, ℂ)`)**:
the `L²` eigenfunction expansion converges unconditionally in `𝓢'(ℝ, ℂ)`. -/
theorem hasSum_kgoEigenfun1DLp_temperedDistribution {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum
      (fun n : ℕ ↦
        inner ℂ (kgoEigenfun1DLp ℂ hm hω n) f • (kgoEigenfun1DLp ℂ hm hω n : 𝓢'(ℝ, ℂ)))
      (f : 𝓢'(ℝ, ℂ)) := by
  have h := (MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2).hasSum
    (hasSum_kgoEigenfun1DLp_expansion ℂ hm hω f)
  simpa only [MeasureTheory.Lp.toTemperedDistributionCLM_apply, map_smul] using h

/-- **Weak-* partial-sum convergence in `TemperedDistribution` (`𝓢'(ℝ, ℂ)`)**:
`∑ n ∈ range N, ⟪\psi_n, f⟫ \psi_n → f` in `𝓢'(ℝ, ℂ)`. -/
theorem tendsto_sum_kgoEigenfun1DLp_temperedDistribution {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        inner ℂ (kgoEigenfun1DLp ℂ hm hω n) f • (kgoEigenfun1DLp ℂ hm hω n : 𝓢'(ℝ, ℂ)))
      atTop (𝓝 (f : 𝓢'(ℝ, ℂ))) :=
  (hasSum_kgoEigenfun1DLp_temperedDistribution hm hω f).tendsto_sum_nat

end Papers.arxiv_2605_21791
