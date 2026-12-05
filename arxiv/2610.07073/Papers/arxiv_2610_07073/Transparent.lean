module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Kaptsov, "Inverse construction of
   exact atmospheric models and the 3.7--4.4\,mHz acoustic resonances", arXiv:2610.07073 (v1),
   https://arxiv.org/abs/2610.07073v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_07073/README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2610_07073.Inverse

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exactly Transparent Atmospheres via Darboux–Crum Transformations

Formalizes Section 4 of O. V. Kaptsov, *"Inverse construction of exact
atmospheric models and the 3.7--4.4\,mHz acoustic resonances"* (`arXiv:2610.07073v1`):

1. **Iterated Darboux–Crum reflectionless potentials**: starting from the constant isothermal
   potential `Q_0 = ω_a^2` and seed eigenfunctions `f_j'' = κ_j^2 f_j` (`0 < κ_j < ω_a`), the
   Crum potential `Q = ω_a^2 - 2 ∂_τ^2 ln |W(f_1, ..., f_n)|` admits the explicit zero-energy
   solution `ψ = W(f_1, ..., f_n, e^{-ω_a τ}) / W(f_1, ..., f_n)`.
2. **Exact single-soliton (`n = 1`, `f_1 = cosh(κ τ)`, `C = 0`) profile**: quadrature yields
   `z(τ) = c_∞ (τ - (ω_a + κ tanh(κ τ))⁻¹)` and
   `c(τ) / c_∞ = 1 + κ^2 sech^2(κ τ) / (ω_a + κ tanh(κ τ))^2` (`c_∞ = γ g / (2 ω_a)`).
3. **Maximum temperature ratio**: the warm layer peaks at `tanh(κ τ) = -κ / ω_a` with
   `T_max / T_∞ = (1 - κ^2 / ω_a^2)^{-2}`.
4. **Trapped mode below cut-off and exact transparency above cut-off**: the single-soliton
   potential `Q_1(τ) = ω_a^2 - 2 κ^2 sech^2(κ τ)` supports the exponentially localised trapped
   mode `u_0(τ) = sech(κ τ)` at `ω^2 = ω_a^2 - κ^2`, and for every `ω > ω_a` (`k = √(ω^2 - ω_a^2)`)
   the Darboux-transformed wave `(i k - κ tanh(κ τ)) e^{i k τ}` solves `-φ'' + Q_1 φ = ω^2 φ`
   with unit transmission `|(i k - κ) / (i k + κ)|^2 = 1` and zero reflection.

## Main declarations

* `Papers.arxiv_2610_07073.darbouxCrumTransparentPotential`,
  `Papers.arxiv_2610_07073.darbouxCrumZeroEnergy`,
  `Papers.arxiv_2610_07073.darbouxCrumZeroEnergy_solves`.
* `Papers.arxiv_2610_07073.singleSolitonSoundSpeed`,
  `Papers.arxiv_2610_07073.singleSolitonHeight`,
  `Papers.arxiv_2610_07073.singleSolitonTempRatio`,
  `Papers.arxiv_2610_07073.singleSoliton_darboux_formulas`,
  `Papers.arxiv_2610_07073.singleSoliton_profile_exact`,
  `Papers.arxiv_2610_07073.singleSoliton_max_tempRatio`.
* `Papers.arxiv_2610_07073.singleSolitonTrappedMode`,
  `Papers.arxiv_2610_07073.singleSolitonJostWave`,
  `Papers.arxiv_2610_07073.singleSoliton_trapped_mode`,
  `Papers.arxiv_2610_07073.singleSoliton_exact_transparency`.

## Source correspondence

* `resonances.tex`, `\label{sec:transparent}`:
  - Darboux–Crum potential and zero-energy solution: `darbouxCrumTransparentPotential`,
    `darbouxCrumZeroEnergy`, `darbouxCrumZeroEnergy_solves`.
  - `n = 1` quadrature formulas (equation 5): `singleSolitonSoundSpeed`,
    `singleSolitonHeight`, `singleSoliton_darboux_formulas`, `singleSoliton_profile_exact`.
  - Warm-layer temperature peak `T_max / T_∞ = (1 - κ^2 / ω_a^2)^{-2}`:
    `singleSolitonTempRatio`, `singleSoliton_max_tempRatio`.
  - Trapped mode `sech(κ τ)` at `ω^2 = ω_a^2 - κ^2` and transparency above `ω_a`:
    `singleSolitonTrappedMode`, `singleSoliton_trapped_mode`, `singleSolitonJostWave`,
    `singleSoliton_exact_transparency`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2610_07073

/-! ### 1. Darboux–Crum Reflectionless Potentials and Zero-Energy Solutions -/

/-- `n`-step Darboux–Crum reflectionless potential
`Q(τ) = ω_a^2 - 2 ∂_τ^2 ln |W(f_1, ..., f_n)(τ)|` generated from the isothermal cut-off
potential `Q_0 = ω_a^2`. -/
noncomputable def darbouxCrumTransparentPotential {n : ℕ} (ω_a : ℝ)
    (f : Fin n → ℝ → ℝ) (τ : ℝ) : ℝ :=
  ODE.crumPotential (fun _ ↦ ω_a ^ 2) f τ

/-- Definitional formula for `darbouxCrumTransparentPotential`. -/
theorem darbouxCrumTransparentPotential_def {n : ℕ} (ω_a : ℝ)
    (f : Fin n → ℝ → ℝ) (τ : ℝ) :
    darbouxCrumTransparentPotential ω_a f τ =
      ODE.crumPotential (fun _ ↦ ω_a ^ 2) f τ := rfl

/-- Explicit zero-energy solution
`ψ(τ) = W(f_1, ..., f_n, e^{-ω_a τ})(τ) / W(f_1, ..., f_n)(τ)` of the `n`-step Darboux–Crum
reflectionless potential. -/
noncomputable def darbouxCrumZeroEnergy {n : ℕ} (ω_a : ℝ)
    (f : Fin n → ℝ → ℝ) (τ : ℝ) : ℝ :=
  ODE.crumTransform f (fun s ↦ Real.exp (-ω_a * s)) τ

/-- Definitional formula for `darbouxCrumZeroEnergy`. -/
theorem darbouxCrumZeroEnergy_def {n : ℕ} (ω_a : ℝ)
    (f : Fin n → ℝ → ℝ) (τ : ℝ) :
    darbouxCrumZeroEnergy ω_a f τ =
      ODE.crumTransform f (fun s ↦ Real.exp (-ω_a * s)) τ := rfl

private lemma exp_neg_mul_contDiff (ω_a : ℝ) (m : ℕ) :
    ContDiff ℝ m (fun s : ℝ ↦ Real.exp (-ω_a * s)) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

private lemma exp_neg_mul_schrodingerOp (ω_a τ : ℝ) :
    ODE.schrodingerOp (fun _ ↦ ω_a ^ 2) (fun s ↦ Real.exp (-ω_a * s)) τ = 0 := by
  have hd1 : deriv (fun s : ℝ ↦ Real.exp (-ω_a * s)) =
      fun s ↦ -ω_a * Real.exp (-ω_a * s) := by
    ext s
    have h := (((hasDerivAt_id' s).const_mul (-ω_a)).exp).deriv
    simpa [mul_comm] using h
  have hd2 : deriv (deriv (fun s : ℝ ↦ Real.exp (-ω_a * s))) τ =
      ω_a ^ 2 * Real.exp (-ω_a * τ) := by
    rw [hd1]
    have h := (((hasDerivAt_id' τ).const_mul (-ω_a)).exp.const_mul (-ω_a)).deriv
    calc
      deriv (fun s ↦ -ω_a * Real.exp (-ω_a * s)) τ =
          -ω_a * (Real.exp (-ω_a * τ) * (-ω_a * 1)) := h
      _ = ω_a ^ 2 * Real.exp (-ω_a * τ) := by ring
  rw [ODE.schrodingerOp_def, hd2]; ring

/-- **Darboux–Crum zero-energy solution theorem**: if `f_j` (`0 ≤ j < n`) are `C^(n + 2)`
seed solutions of `f_j'' = κ_j^2 f_j` near `τ` with nonvanishing prefix Wronskians
`W(f_0, ..., f_{k-1})(τ) ≠ 0` (`k ≤ n`), then `ψ = darbouxCrumZeroEnergy ω_a f` satisfies
`\ddot{\psi}(τ) = Q(τ) \psi(τ)` for `Q = darbouxCrumTransparentPotential ω_a f`. -/
theorem darbouxCrumZeroEnergy_solves {n : ℕ} (ω_a : ℝ) (κ : Fin n → ℝ)
    {f : Fin n → ℝ → ℝ} {τ : ℝ}
    (hf_cd : ∀ j, ContDiffAt ℝ (n + 2 : ℕ) (f j) τ)
    (hf_ode : ∀ j, deriv (deriv (f j)) =ᶠ[𝓝 τ] fun s ↦ (κ j) ^ 2 * f j s)
    (hW : ∀ (k : ℕ) (hk : k ≤ n),
      ODE.analyticWronskian (fun i : Fin k ↦ f (Fin.castLE hk i)) τ ≠ 0) :
    deriv (deriv (darbouxCrumZeroEnergy ω_a f)) τ =
      darbouxCrumTransparentPotential ω_a f τ * darbouxCrumZeroEnergy ω_a f τ := by
  have heig_f : ∀ j,
      ODE.schrodingerOp (fun _ ↦ ω_a ^ 2) (f j) =ᶠ[𝓝 τ]
        fun s ↦ (ω_a ^ 2 - (κ j) ^ 2) * f j s := by
    intro j
    filter_upwards [hf_ode j] with s hs
    rw [ODE.schrodingerOp_def, hs]; ring
  have heig_φ :
      ODE.schrodingerOp (fun _ ↦ ω_a ^ 2) (fun s ↦ Real.exp (-ω_a * s)) =ᶠ[𝓝 τ]
        fun s ↦ 0 * Real.exp (-ω_a * s) :=
    Filter.Eventually.of_forall fun s ↦ by
      dsimp only
      rw [exp_neg_mul_schrodingerOp ω_a s, zero_mul]
  have hcr := ODE.schrodingerOp_crumTransform hf_cd ((exp_neg_mul_contDiff ω_a (n + 2)).contDiffAt)
    heig_f heig_φ hW
  rw [ODE.schrodingerOp_def, zero_mul] at hcr
  change -deriv (deriv (darbouxCrumZeroEnergy ω_a f)) τ +
    darbouxCrumTransparentPotential ω_a f τ * darbouxCrumZeroEnergy ω_a f τ = 0 at hcr
  linarith

/-! ### 2. Single-Soliton (`n = 1`) Transparent Atmosphere Profile -/

/-- Exact sound-speed profile of the `n = 1` Darboux–Crum atmosphere (`f_1 = cosh(κ τ)`, `C = 0`):
`c(τ) = c_∞ (1 + κ^2 sech^2(κ τ) / (ω_a + κ tanh(κ τ))^2)`. -/
noncomputable def singleSolitonSoundSpeed (c_inf ω_a κ τ : ℝ) : ℝ :=
  c_inf * (1 + κ ^ 2 * (Real.cosh (κ * τ))⁻¹ ^ 2 / (ω_a + κ * Real.tanh (κ * τ)) ^ 2)

/-- Definitional formula for `singleSolitonSoundSpeed`. -/
theorem singleSolitonSoundSpeed_def (c_inf ω_a κ τ : ℝ) :
    singleSolitonSoundSpeed c_inf ω_a κ τ =
      c_inf * (1 + κ ^ 2 * (Real.cosh (κ * τ))⁻¹ ^ 2 / (ω_a + κ * Real.tanh (κ * τ)) ^ 2) := rfl

/-- Exact height profile `z(τ) = c_∞ (τ - (ω_a + κ tanh(κ τ))⁻¹)` of the `n = 1` Darboux–Crum
atmosphere (equation (5) of Section 4). -/
noncomputable def singleSolitonHeight (c_inf ω_a κ τ : ℝ) : ℝ :=
  c_inf * (τ - (ω_a + κ * Real.tanh (κ * τ))⁻¹)

/-- Definitional formula for `singleSolitonHeight`. -/
theorem singleSolitonHeight_def (c_inf ω_a κ τ : ℝ) :
    singleSolitonHeight c_inf ω_a κ τ =
      c_inf * (τ - (ω_a + κ * Real.tanh (κ * τ))⁻¹) := rfl

/-- Temperature ratio `T(τ) / T_∞ = (c(τ) / c_∞)^2` in an ideal gas with uniform mean
molecular mass. -/
noncomputable def singleSolitonTempRatio (ω_a κ τ : ℝ) : ℝ :=
  (singleSolitonSoundSpeed 1 ω_a κ τ) ^ 2

/-- Definitional formula for `singleSolitonTempRatio`. -/
theorem singleSolitonTempRatio_def (ω_a κ τ : ℝ) :
    singleSolitonTempRatio ω_a κ τ = (singleSolitonSoundSpeed 1 ω_a κ τ) ^ 2 := rfl

private lemma tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x)]
  exact Real.sinh_lt_cosh x

private lemma neg_one_lt_tanh (x : ℝ) : -1 < Real.tanh x := by
  have h := tanh_lt_one (-x)
  rw [Real.tanh_neg] at h
  linarith

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 :=
  abs_lt.mpr ⟨neg_one_lt_tanh x, tanh_lt_one x⟩

private lemma continuous_tanh : Continuous Real.tanh := by
  have hfun : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma tendsto_cosh_atTop : Tendsto Real.cosh atTop atTop := by
  have hfun : Real.cosh = fun x ↦ (Real.exp x + Real.exp (-x)) / 2 := funext Real.cosh_eq
  rw [hfun]
  have h1 : Tendsto (fun x : ℝ ↦ Real.exp x + Real.exp (-x)) atTop atTop :=
    tendsto_atTop_mono (fun x ↦ le_add_of_nonneg_right (Real.exp_pos (-x)).le)
      Real.tendsto_exp_atTop
  exact Filter.Tendsto.atTop_div_const (by norm_num) h1

private lemma tendsto_cosh_atBot : Tendsto Real.cosh atBot atTop := by
  have hfun : Real.cosh = fun x ↦ Real.cosh (-x) := funext fun x ↦ (Real.cosh_neg x).symm
  rw [hfun]
  exact tendsto_cosh_atTop.comp tendsto_neg_atBot_atTop

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have hfun : Real.tanh = fun x ↦ 1 - 2 * Real.exp (-2 * x) / (1 + Real.exp (-2 * x)) := by
    ext x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hexp_ne : Real.exp x ≠ 0 := hexp_pos.ne'
    have hmul : Real.exp (-2 * x) = (Real.exp (-x)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    have hden1 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
    have hden2 : 1 + ((Real.exp x)⁻¹) ^ 2 ≠ 0 := by positivity
    rw [hmul, hneg]
    field
  rw [hfun]
  have hlin : Tendsto (fun x : ℝ ↦ -2 * x) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
  have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-2 * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hfrac : Tendsto (fun x : ℝ ↦ 2 * Real.exp (-2 * x) / (1 + Real.exp (-2 * x))) atTop
      (𝓝 (2 * 0 / (1 + 0))) :=
    (hexp0.const_mul 2).div (tendsto_const_nhds.add hexp0) (by norm_num)
  simpa using tendsto_const_nhds.sub hfrac

private lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have hfun : Real.tanh = fun x ↦ -Real.tanh (-x) := funext fun x ↦ by rw [Real.tanh_neg, neg_neg]
  rw [hfun]
  simpa using (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg

private lemma omega_add_kappa_tanh_pos {ω_a κ : ℝ} (hκ_pos : 0 < κ) (hκ_lt : κ < ω_a) (τ : ℝ) :
    0 < ω_a + κ * Real.tanh (κ * τ) := by
  have ht := neg_one_lt_tanh (κ * τ)
  nlinarith

private lemma hasDerivAt_tanh_pointwise (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have hfun : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hc_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  refine ((Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) hc_ne).congr_deriv ?_
  have hid := Real.cosh_sq_sub_sinh_sq x
  field_simp [hc_ne]; linarith

private lemma hasDerivAt_tanh_mul (κ τ : ℝ) :
    HasDerivAt (fun s ↦ Real.tanh (κ * s)) (κ * (Real.cosh (κ * τ))⁻¹ ^ 2) τ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ κ * s) κ τ := by
    simpa using (hasDerivAt_id' τ).const_mul κ
  have h2 := (hasDerivAt_tanh_pointwise (κ * τ)).comp τ h1
  simpa [Function.comp_def, sq, mul_comm, mul_left_comm, mul_assoc] using h2

private lemma cosh_sq_sub_sinh_sq_div (x : ℝ) :
    1 - (Real.tanh x) ^ 2 = (Real.cosh x)⁻¹ ^ 2 := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  have hid := Real.cosh_sq_sub_sinh_sq x
  field_simp [hc]
  linarith

/-- **Single-soliton Darboux potential and zero-energy solution**: for `f_1(τ) = cosh(κ τ)`,
the `n = 1` Darboux–Crum potential equals `Q_1(τ) = ω_a^2 - 2 κ^2 sech^2(κ τ)` and its
zero-energy solution equals `ψ(τ) = -e^{-ω_a τ} (ω_a + κ tanh(κ τ))`. -/
theorem singleSoliton_darboux_formulas (ω_a κ τ : ℝ) :
    darbouxCrumTransparentPotential ω_a ![fun s ↦ Real.cosh (κ * s)] τ =
      ω_a ^ 2 - 2 * κ ^ 2 * (Real.cosh (κ * τ))⁻¹ ^ 2 ∧
    darbouxCrumZeroEnergy ω_a ![fun s ↦ Real.cosh (κ * s)] τ =
      -Real.exp (-ω_a * τ) * (ω_a + κ * Real.tanh (κ * τ)) := by
  let f₁ : ℝ → ℝ := fun s ↦ Real.cosh (κ * s)
  have hf₁_d1 : deriv f₁ = fun s ↦ κ * Real.sinh (κ * s) := by
    ext s
    have h := ((Real.hasDerivAt_cosh (κ * s)).comp s
      (by simpa using (hasDerivAt_id' s).const_mul κ)).deriv
    simpa [Function.comp_def, f₁, mul_comm] using h
  have hf₁_d2 : deriv (deriv f₁) = fun s ↦ κ ^ 2 * Real.cosh (κ * s) := by
    ext s; rw [hf₁_d1]
    have h := (((Real.hasDerivAt_sinh (κ * s)).comp s
      (by simpa using (hasDerivAt_id' s).const_mul κ)).const_mul κ).deriv
    simpa [Function.comp_def, sq, mul_comm, mul_left_comm, mul_assoc] using h
  have hf₁_cd : ContDiffAt ℝ 2 f₁ τ :=
    (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hQ : darbouxCrumTransparentPotential ω_a ![f₁] τ =
      ω_a ^ 2 - 2 * κ ^ 2 * (Real.cosh (κ * τ))⁻¹ ^ 2 := by
    rw [darbouxCrumTransparentPotential_def, ODE.crumPotential_one, ODE.darbouxPotential_def,
      ODE.deriv_deriv_log_abs hf₁_cd (Real.cosh_pos _).ne', congrFun hf₁_d2 τ, congrFun hf₁_d1 τ]
    dsimp only [f₁]
    have hc_ne : Real.cosh (κ * τ) ≠ 0 := (Real.cosh_pos (κ * τ)).ne'
    have hid := Real.cosh_sq_sub_sinh_sq (κ * τ)
    field_simp [hc_ne]
    linear_combination -2 * κ ^ 2 * hid
  have hψ : darbouxCrumZeroEnergy ω_a ![f₁] τ =
      -Real.exp (-ω_a * τ) * (ω_a + κ * Real.tanh (κ * τ)) := by
    rw [darbouxCrumZeroEnergy_def, ODE.crumTransform_one, ODE.darbouxTransform_def,
      ODE.analyticWronskian_pair, congrFun hf₁_d1 τ]
    have hφ_d : deriv (fun s ↦ Real.exp (-ω_a * s)) τ = -ω_a * Real.exp (-ω_a * τ) := by
      have h := (((hasDerivAt_id' τ).const_mul (-ω_a)).exp).deriv
      simpa [mul_comm] using h
    rw [hφ_d, Real.tanh_eq_sinh_div_cosh]
    dsimp only [f₁]
    have hc_ne : Real.cosh (κ * τ) ≠ 0 := (Real.cosh_pos (κ * τ)).ne'
    field_simp [hc_ne]; ring
  exact ⟨hQ, hψ⟩

/-- **Exact single-soliton atmosphere quadrature (equation (5) of Section 4)**:
for `0 < κ < ω_a` and `c_∞ = γ g / (2 ω_a)`, the improper quadrature (`C = 0`, `τ_* → ∞`) of
`ψ(τ) = darbouxCrumZeroEnergy ω_a ![cosh(κ ·)](τ)` gives
`c(τ) = singleSolitonSoundSpeed c_∞ ω_a κ τ`, and `dz/dτ = c(τ)` for
`z(τ) = singleSolitonHeight c_∞ ω_a κ τ`. -/
theorem singleSoliton_profile_exact {γ g ω_a κ : ℝ}
    (hκ_pos : 0 < κ) (hκ_lt : κ < ω_a) (τ : ℝ) :
    let ψ := darbouxCrumZeroEnergy ω_a ![fun s ↦ Real.cosh (κ * s)]
    let c_inf := γ * g / (2 * ω_a)
    Tendsto (fun τStar ↦ reconstructSoundSpeed γ g ψ τStar 0 τ) atTop
        (𝓝 (singleSolitonSoundSpeed c_inf ω_a κ τ)) ∧
      HasDerivAt (singleSolitonHeight c_inf ω_a κ)
        (singleSolitonSoundSpeed c_inf ω_a κ τ) τ := by
  intro ψ c_inf
  have hω_pos : 0 < ω_a := lt_trans hκ_pos hκ_lt
  have hω_ne : ω_a ≠ 0 := hω_pos.ne'
  have hψ_eq : ∀ s : ℝ, ψ s = -Real.exp (-ω_a * s) * (ω_a + κ * Real.tanh (κ * s)) :=
    fun s ↦ (singleSoliton_darboux_formulas ω_a κ s).2
  let H : ℝ → ℝ := fun s ↦
    -Real.exp (-2 * ω_a * s) * ((ω_a ^ 2 + κ ^ 2) / (2 * ω_a) + κ * Real.tanh (κ * s))
  have hH_deriv : ∀ s : ℝ, HasDerivAt H ((ψ s) ^ 2) s := by
    intro s
    have hd_exp : HasDerivAt (fun r ↦ -Real.exp (-2 * ω_a * r))
        (2 * ω_a * Real.exp (-2 * ω_a * s)) s :=
      (((hasDerivAt_id' s).const_mul (-2 * ω_a)).exp.neg).congr_deriv (by ring)
    have hd_br : HasDerivAt (fun r ↦ (ω_a ^ 2 + κ ^ 2) / (2 * ω_a) + κ * Real.tanh (κ * r))
        (κ ^ 2 * (Real.cosh (κ * s))⁻¹ ^ 2) s := by
      simpa [pow_two, mul_assoc] using
        ((hasDerivAt_tanh_mul κ s).const_mul κ).const_add ((ω_a ^ 2 + κ ^ 2) / (2 * ω_a))
    refine (hd_exp.fun_mul hd_br).congr_deriv ?_
    rw [hψ_eq s, ← cosh_sq_sub_sinh_sq_div (κ * s)]
    have hexp_sq : (Real.exp (-ω_a * s)) ^ 2 = Real.exp (-2 * ω_a * s) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc
      2 * ω_a * Real.exp (-2 * ω_a * s) *
          ((ω_a ^ 2 + κ ^ 2) / (2 * ω_a) + κ * Real.tanh (κ * s)) +
        -Real.exp (-2 * ω_a * s) * (κ ^ 2 * (1 - (Real.tanh (κ * s)) ^ 2))
        = Real.exp (-2 * ω_a * s) * (ω_a + κ * Real.tanh (κ * s)) ^ 2 := by
          field_simp [hω_ne]; ring
      _ = (-Real.exp (-ω_a * s) * (ω_a + κ * Real.tanh (κ * s))) ^ 2 := by
          rw [← hexp_sq]; ring
  have hint_eq : ∀ τStar : ℝ, ∫ s in τ..τStar, (ψ s) ^ 2 = H τStar - H τ := by
    intro τStar
    have hcont : Continuous (fun s ↦ (ψ s) ^ 2) := by
      have hfun : (fun s ↦ (ψ s) ^ 2) = fun s ↦
          (-Real.exp (-ω_a * s) * (ω_a + κ * Real.tanh (κ * s))) ^ 2 := funext fun s ↦ by
        rw [hψ_eq s]
      rw [hfun]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.mul
        (continuous_const.add (continuous_const.mul
          (continuous_tanh.comp (continuous_const.mul continuous_id))))).pow 2
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hH_deriv x)
      (hcont.intervalIntegrable τ τStar)
  have hH_tendsto : Tendsto H atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun s : ℝ ↦ Real.exp (-2 * ω_a * s)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun s : ℝ ↦ -2 * ω_a * s) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      exact Real.tendsto_exp_atBot.comp hlin
    let M : ℝ := |(ω_a ^ 2 + κ ^ 2) / (2 * ω_a)| + κ
    have hsand : ∀ s : ℝ, -M * Real.exp (-2 * ω_a * s) ≤ H s ∧
        H s ≤ M * Real.exp (-2 * ω_a * s) := by
      intro s
      have ht : |Real.tanh (κ * s)| ≤ 1 := (abs_tanh_lt_one (κ * s)).le
      have habs : |(ω_a ^ 2 + κ ^ 2) / (2 * ω_a) + κ * Real.tanh (κ * s)| ≤ M := by
        calc
          |(ω_a ^ 2 + κ ^ 2) / (2 * ω_a) + κ * Real.tanh (κ * s)|
            ≤ |(ω_a ^ 2 + κ ^ 2) / (2 * ω_a)| + |κ * Real.tanh (κ * s)| := abs_add_le _ _
          _ = |(ω_a ^ 2 + κ ^ 2) / (2 * ω_a)| + κ * |Real.tanh (κ * s)| := by
            rw [abs_mul, abs_of_pos hκ_pos]
          _ ≤ M := by dsimp only [M]; nlinarith
      have hbounds := abs_le.mp habs
      have he_nonneg : 0 ≤ Real.exp (-2 * ω_a * s) := (Real.exp_pos _).le
      dsimp only [H]
      exact ⟨by nlinarith, by nlinarith⟩
    have hlow : Tendsto (fun s : ℝ ↦ -M * Real.exp (-2 * ω_a * s)) atTop (𝓝 0) := by
      simpa using hexp0.const_mul (-M)
    have hhigh : Tendsto (fun s : ℝ ↦ M * Real.exp (-2 * ω_a * s)) atTop (𝓝 0) := by
      simpa using hexp0.const_mul M
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
      (fun s ↦ (hsand s).1) (fun s ↦ (hsand s).2)
  have hc_lim : Tendsto (fun τStar ↦ reconstructSoundSpeed γ g ψ τStar 0 τ) atTop
      (𝓝 (singleSolitonSoundSpeed c_inf ω_a κ τ)) := by
    have hrew : (fun τStar ↦ reconstructSoundSpeed γ g ψ τStar 0 τ) =
        fun τStar ↦ (γ * g * (H τStar - H τ)) / (ψ τ) ^ 2 := by
      ext τStar; simp [reconstructSoundSpeed_def, hint_eq τStar]
    rw [hrew]
    have hlim_val : (γ * g * (0 - H τ)) / (ψ τ) ^ 2 =
        singleSolitonSoundSpeed c_inf ω_a κ τ := by
      dsimp only [H, c_inf]
      rw [hψ_eq τ, singleSolitonSoundSpeed_def, ← cosh_sq_sub_sinh_sq_div (κ * τ)]
      have hexp_sq : (Real.exp (-ω_a * τ)) ^ 2 = Real.exp (-2 * ω_a * τ) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp_ne : Real.exp (-2 * ω_a * τ) ≠ 0 := Real.exp_ne_zero _
      have hden_ne : ω_a + κ * Real.tanh (κ * τ) ≠ 0 :=
        (omega_add_kappa_tanh_pos hκ_pos hκ_lt τ).ne'
      rw [show (-Real.exp (-ω_a * τ) * (ω_a + κ * Real.tanh (κ * τ))) ^ 2 =
        Real.exp (-2 * ω_a * τ) * (ω_a + κ * Real.tanh (κ * τ)) ^ 2 by rw [← hexp_sq]; ring]
      field
    rw [← hlim_val]
    exact ((hH_tendsto.sub_const (H τ)).const_mul (γ * g)).div_const ((ψ τ) ^ 2)
  have hz_deriv : HasDerivAt (singleSolitonHeight c_inf ω_a κ)
      (singleSolitonSoundSpeed c_inf ω_a κ τ) τ := by
    have hden_ne : ω_a + κ * Real.tanh (κ * τ) ≠ 0 :=
      (omega_add_kappa_tanh_pos hκ_pos hκ_lt τ).ne'
    have hd_den : HasDerivAt (fun s ↦ ω_a + κ * Real.tanh (κ * s))
        (κ ^ 2 * (Real.cosh (κ * τ))⁻¹ ^ 2) τ := by
      simpa [pow_two, mul_assoc] using ((hasDerivAt_tanh_mul κ τ).const_mul κ).const_add ω_a
    have hd_inv : HasDerivAt (fun s ↦ (ω_a + κ * Real.tanh (κ * s))⁻¹)
        (-(κ ^ 2 * (Real.cosh (κ * τ))⁻¹ ^ 2) / (ω_a + κ * Real.tanh (κ * τ)) ^ 2) τ :=
      hd_den.inv hden_ne
    have hd_tot := ((hasDerivAt_id' τ).fun_sub hd_inv).const_mul c_inf
    refine hd_tot.congr_deriv ?_
    rw [singleSolitonSoundSpeed_def]; ring
  exact ⟨hc_lim, hz_deriv⟩

/-- **Maximum temperature ratio of the single-soliton warm layer**: for `0 < κ < ω_a`,
the temperature ratio `T(τ) / T_∞ = (c(τ) / c_∞)^2` satisfies
`T(τ) / T_∞ ≤ (1 - κ^2 / ω_a^2)^{-2}` for all `τ ∈ ℝ`, and attains this maximum at the
unique warm-layer peak where `tanh(κ τ) = -κ / ω_a`. -/
theorem singleSoliton_max_tempRatio {ω_a κ : ℝ} (hκ_pos : 0 < κ) (hκ_lt : κ < ω_a) :
    (∀ τ : ℝ, singleSolitonTempRatio ω_a κ τ ≤ (1 - κ ^ 2 / ω_a ^ 2)⁻¹ ^ 2) ∧
      ∃ τ_max : ℝ,
        Real.tanh (κ * τ_max) = -(κ / ω_a) ∧
        singleSolitonTempRatio ω_a κ τ_max = (1 - κ ^ 2 / ω_a ^ 2)⁻¹ ^ 2 := by
  have hω_pos : 0 < ω_a := lt_trans hκ_pos hκ_lt
  have hω_ne : ω_a ≠ 0 := hω_pos.ne'
  have hκ_ne : κ ≠ 0 := hκ_pos.ne'
  have hgap_pos : 0 < ω_a ^ 2 - κ ^ 2 := by nlinarith
  have hgap_ne : ω_a ^ 2 - κ ^ 2 ≠ 0 := hgap_pos.ne'
  have hbase_pos : 0 < 1 - κ ^ 2 / ω_a ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hω_pos)]
    nlinarith
  have hbound : ∀ τ : ℝ, singleSolitonTempRatio ω_a κ τ ≤ (1 - κ ^ 2 / ω_a ^ 2)⁻¹ ^ 2 := by
    intro τ
    rw [singleSolitonTempRatio_def, singleSolitonSoundSpeed_def, one_mul,
      ← cosh_sq_sub_sinh_sq_div (κ * τ)]
    set t := Real.tanh (κ * τ)
    have hden_pos : 0 < ω_a + κ * t := omega_add_kappa_tanh_pos hκ_pos hκ_lt τ
    have hden_ne : ω_a + κ * t ≠ 0 := hden_pos.ne'
    have hle_c : 1 + κ ^ 2 * (1 - t ^ 2) / (ω_a + κ * t) ^ 2 ≤ (1 - κ ^ 2 / ω_a ^ 2)⁻¹ := by
      have h1m_eq : 1 - κ ^ 2 / ω_a ^ 2 = (ω_a ^ 2 - κ ^ 2) / ω_a ^ 2 := by
        field_simp [hω_ne]
      rw [h1m_eq, inv_div]
      have hdiff : ω_a ^ 2 / (ω_a ^ 2 - κ ^ 2) -
          (1 + κ ^ 2 * (1 - t ^ 2) / (ω_a + κ * t) ^ 2) =
          κ ^ 2 * (ω_a * t + κ) ^ 2 / ((ω_a ^ 2 - κ ^ 2) * (ω_a + κ * t) ^ 2) := by
        have hden2 : (ω_a ^ 2 - κ ^ 2) * (ω_a + κ * t) ^ 2 ≠ 0 :=
          mul_ne_zero hgap_ne (pow_ne_zero 2 hden_ne)
        rw [eq_div_iff hden2]
        have hterm1 : ω_a ^ 2 / (ω_a ^ 2 - κ ^ 2) * ((ω_a ^ 2 - κ ^ 2) * (ω_a + κ * t) ^ 2) =
            ω_a ^ 2 * (ω_a + κ * t) ^ 2 := by
          rw [← mul_assoc, div_mul_cancel₀ _ hgap_ne]
        have hterm2 : (1 + κ ^ 2 * (1 - t ^ 2) / (ω_a + κ * t) ^ 2) *
            ((ω_a ^ 2 - κ ^ 2) * (ω_a + κ * t) ^ 2) =
            (ω_a ^ 2 - κ ^ 2) * (ω_a + κ * t) ^ 2 +
              κ ^ 2 * (1 - t ^ 2) * (ω_a ^ 2 - κ ^ 2) := by
          rw [add_mul, one_mul, mul_comm (ω_a ^ 2 - κ ^ 2), ← mul_assoc,
            div_mul_cancel₀ _ (pow_ne_zero 2 hden_ne)]
        calc
          (ω_a ^ 2 / (ω_a ^ 2 - κ ^ 2) - (1 + κ ^ 2 * (1 - t ^ 2) / (ω_a + κ * t) ^ 2)) *
              ((ω_a ^ 2 - κ ^ 2) * (ω_a + κ * t) ^ 2)
            = ω_a ^ 2 / (ω_a ^ 2 - κ ^ 2) * ((ω_a ^ 2 - κ ^ 2) * (ω_a + κ * t) ^ 2) -
                (1 + κ ^ 2 * (1 - t ^ 2) / (ω_a + κ * t) ^ 2) *
                  ((ω_a ^ 2 - κ ^ 2) * (ω_a + κ * t) ^ 2) := sub_mul _ _ _
          _ = ω_a ^ 2 * (ω_a + κ * t) ^ 2 -
                ((ω_a ^ 2 - κ ^ 2) * (ω_a + κ * t) ^ 2 +
                  κ ^ 2 * (1 - t ^ 2) * (ω_a ^ 2 - κ ^ 2)) := by rw [hterm1, hterm2]
          _ = κ ^ 2 * (ω_a * t + κ) ^ 2 := by ring
      have hnonneg : 0 ≤ κ ^ 2 * (ω_a * t + κ) ^ 2 / ((ω_a ^ 2 - κ ^ 2) * (ω_a + κ * t) ^ 2) :=
        div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hgap_pos.le (sq_nonneg _))
      linarith
    have hc_pos : 0 ≤ 1 + κ ^ 2 * (1 - t ^ 2) / (ω_a + κ * t) ^ 2 := by
      have ht2 : t ^ 2 ≤ 1 := by
        have := abs_tanh_lt_one (κ * τ)
        nlinarith [abs_lt.mp this]
      have : 0 ≤ κ ^ 2 * (1 - t ^ 2) / (ω_a + κ * t) ^ 2 :=
        div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
      linarith
    exact sq_le_sq.mpr
      (by rw [abs_of_nonneg hc_pos, abs_of_pos (inv_pos.mpr hbase_pos)]; exact hle_c)
  refine ⟨hbound, ?_⟩
  let r : ℝ := -(κ / ω_a)
  have hr_gt : -1 < r := by
    dsimp only [r]; rw [neg_lt_neg_iff, div_lt_one hω_pos]; exact hκ_lt
  have hr_lt : r < 1 := by
    have : 0 < κ / ω_a := div_pos hκ_pos hω_pos
    dsimp only [r]; linarith
  let τ_max : ℝ := (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) / κ
  have ht_max : Real.tanh (κ * τ_max) = r := by
    have hkt : κ * τ_max = (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) := by
      dsimp only [τ_max]; field_simp [hκ_ne]
    rw [hkt, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos1 : 0 < 1 + r := by linarith
    have hpos2 : 0 < 1 - r := by linarith
    have hratio_pos : 0 < (1 + r) / (1 - r) := div_pos hpos1 hpos2
    have hexp_pos : Real.exp ((1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))) =
        Real.sqrt ((1 + r) / (1 - r)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hratio_pos, ← Real.sqrt_eq_rpow]
    have hexp_neg : Real.exp (-((1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)))) =
        (Real.sqrt ((1 + r) / (1 - r)))⁻¹ := by
      rw [Real.exp_neg, hexp_pos]
    rw [hexp_pos, hexp_neg]
    have hmul_self : Real.sqrt ((1 + r) / (1 - r)) * Real.sqrt ((1 + r) / (1 - r)) =
        (1 + r) / (1 - r) := Real.mul_self_sqrt hratio_pos.le
    have hsqrt_ne : Real.sqrt ((1 + r) / (1 - r)) ≠ 0 := (Real.sqrt_pos.mpr hratio_pos).ne'
    have h1mr : 1 - r ≠ 0 := hpos2.ne'
    have hden_ne :
        Real.sqrt ((1 + r) / (1 - r)) + (Real.sqrt ((1 + r) / (1 - r)))⁻¹ ≠ 0 := by
      positivity
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_iff hden_ne]
    have hsq_elim : (Real.sqrt ((1 + r) / (1 - r)) - (Real.sqrt ((1 + r) / (1 - r)))⁻¹) *
        Real.sqrt ((1 + r) / (1 - r)) =
        r * ((Real.sqrt ((1 + r) / (1 - r)) + (Real.sqrt ((1 + r) / (1 - r)))⁻¹) *
          Real.sqrt ((1 + r) / (1 - r))) := by
      rw [sub_mul, add_mul, inv_mul_cancel₀ hsqrt_ne, hmul_self]
      field_simp [h1mr]; ring
    exact mul_right_cancel₀ hsqrt_ne (by linarith)
  refine ⟨τ_max, ht_max, ?_⟩
  rw [singleSolitonTempRatio_def, singleSolitonSoundSpeed_def, one_mul,
    ← cosh_sq_sub_sinh_sq_div (κ * τ_max), ht_max]
  congr 1
  dsimp only [r]
  have h1m_eq : 1 - κ ^ 2 / ω_a ^ 2 = (ω_a ^ 2 - κ ^ 2) / ω_a ^ 2 := by field_simp [hω_ne]
  have hden_eq : ω_a + κ * -(κ / ω_a) = (ω_a ^ 2 - κ ^ 2) / ω_a := by field_simp [hω_ne]; ring
  have hnum_eq : 1 - (-(κ / ω_a)) ^ 2 = (ω_a ^ 2 - κ ^ 2) / ω_a ^ 2 := by field_simp [hω_ne]
  rw [h1m_eq, inv_div, hden_eq, hnum_eq]
  have hden_ne : (ω_a ^ 2 - κ ^ 2) / ω_a ≠ 0 := div_ne_zero hgap_ne hω_ne
  rw [eq_div_iff hgap_ne]
  have hdiv2 : κ ^ 2 * ((ω_a ^ 2 - κ ^ 2) / ω_a ^ 2) / ((ω_a ^ 2 - κ ^ 2) / ω_a) ^ 2 =
      κ ^ 2 / (ω_a ^ 2 - κ ^ 2) := by
    rw [div_eq_iff (pow_ne_zero 2 hden_ne)]
    field_simp [hω_ne]
  rw [hdiv2, add_mul, one_mul, div_mul_cancel₀ _ hgap_ne]
  ring

/-! ### 3. Trapped Mode Below Cut-Off and Exact Transparency Above Cut-Off -/

/-- Ground-confined trapped mode `u_0(τ) = sech(κ τ)` of the single-soliton potential
`Q_1(τ) = ω_a^2 - 2 κ^2 sech^2(κ τ)` at frequency `ω^2 = ω_a^2 - κ^2`. -/
noncomputable def singleSolitonTrappedMode (κ τ : ℝ) : ℝ :=
  (Real.cosh (κ * τ))⁻¹

/-- Definitional formula for `singleSolitonTrappedMode`. -/
theorem singleSolitonTrappedMode_def (κ τ : ℝ) :
    singleSolitonTrappedMode κ τ = (Real.cosh (κ * τ))⁻¹ := rfl

/-- Complex Darboux-transformed Jost wave
`φ(τ) = (i k - κ tanh(κ τ)) exp(i k τ)` (`k = √(ω^2 - ω_a^2) > 0`) for frequencies above the
isothermal cut-off `ω_a`. -/
noncomputable def singleSolitonJostWave (κ k τ : ℝ) : ℂ :=
  (Complex.I * (k : ℂ) - (κ : ℂ) * (Real.tanh (κ * τ) : ℂ)) *
    Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ))

/-- Definitional formula for `singleSolitonJostWave`. -/
theorem singleSolitonJostWave_def (κ k τ : ℝ) :
    singleSolitonJostWave κ k τ =
      (Complex.I * (k : ℂ) - (κ : ℂ) * (Real.tanh (κ * τ) : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) := rfl

/-- **Trapped mode below cut-off**: for `0 < κ < ω_a`, `u_0(τ) = sech(κ τ)` is positive,
bounded by `1`, decays exponentially as `|τ| → ∞`, and solves the stationary Klein–Gordon
equation `-u_0''(τ) + Q_1(τ) u_0(τ) = (ω_a^2 - κ^2) u_0(τ)`. -/
theorem singleSoliton_trapped_mode {ω_a κ : ℝ} (hκ_pos : 0 < κ) (_hκ_lt : κ < ω_a) :
    let Q₁ := darbouxCrumTransparentPotential ω_a ![fun s ↦ Real.cosh (κ * s)]
    let u₀ := singleSolitonTrappedMode κ
    (∀ τ : ℝ, 0 < u₀ τ ∧ u₀ τ ≤ 1) ∧
      (∀ τ : ℝ, -deriv (deriv u₀) τ + Q₁ τ * u₀ τ = (ω_a ^ 2 - κ ^ 2) * u₀ τ) ∧
      Tendsto u₀ atTop (𝓝 0) ∧ Tendsto u₀ atBot (𝓝 0) := by
  intro Q₁ u₀
  have hpos_le : ∀ τ : ℝ, 0 < u₀ τ ∧ u₀ τ ≤ 1 := fun τ ↦
    ⟨inv_pos.mpr (Real.cosh_pos _), inv_le_one_of_one_le₀ (Real.one_le_cosh _)⟩
  have hu₀_d1 : deriv u₀ = fun s ↦ -κ * Real.tanh (κ * s) * (Real.cosh (κ * s))⁻¹ := by
    ext s
    have hc_ne : Real.cosh (κ * s) ≠ 0 := (Real.cosh_pos _).ne'
    have h1 : HasDerivAt (fun r ↦ (Real.cosh (κ * r))⁻¹)
        (-(Real.sinh (κ * s) * κ) / Real.cosh (κ * s) ^ 2) s :=
      ((Real.hasDerivAt_cosh (κ * s)).comp s
        (by simpa using (hasDerivAt_id' s).const_mul κ)).inv hc_ne
    have hfun : u₀ = fun r ↦ (Real.cosh (κ * r))⁻¹ := rfl
    rw [hfun, h1.deriv, Real.tanh_eq_sinh_div_cosh]
    field_simp [hc_ne]
  have hu₀_d2 : deriv (deriv u₀) = fun s ↦
      κ ^ 2 * (1 - 2 * (Real.cosh (κ * s))⁻¹ ^ 2) * (Real.cosh (κ * s))⁻¹ := by
    ext s; rw [hu₀_d1]
    have hc_ne : Real.cosh (κ * s) ≠ 0 := (Real.cosh_pos _).ne'
    have h1 := hasDerivAt_tanh_mul κ s
    have h2 : HasDerivAt (fun r ↦ (Real.cosh (κ * r))⁻¹)
        (-κ * Real.sinh (κ * s) / Real.cosh (κ * s) ^ 2) s := by
      refine (((Real.hasDerivAt_cosh (κ * s)).comp s
        (by simpa using (hasDerivAt_id' s).const_mul κ)).inv hc_ne).congr_deriv ?_
      simp only [Function.comp_def]; ring
    have hprod := ((h1.const_mul (-κ)).fun_mul h2).deriv
    calc
      deriv (fun r ↦ -κ * Real.tanh (κ * r) * (Real.cosh (κ * r))⁻¹) s
        = -κ * (κ * (Real.cosh (κ * s))⁻¹ ^ 2) * (Real.cosh (κ * s))⁻¹ +
            -κ * Real.tanh (κ * s) *
              (-κ * Real.sinh (κ * s) / Real.cosh (κ * s) ^ 2) := hprod
      _ = κ ^ 2 * (1 - 2 * (Real.cosh (κ * s))⁻¹ ^ 2) * (Real.cosh (κ * s))⁻¹ := by
        rw [Real.tanh_eq_sinh_div_cosh, ← cosh_sq_sub_sinh_sq_div (κ * s),
          Real.tanh_eq_sinh_div_cosh]
        field_simp [hc_ne]; ring
  have hode : ∀ τ : ℝ, -deriv (deriv u₀) τ + Q₁ τ * u₀ τ = (ω_a ^ 2 - κ ^ 2) * u₀ τ := by
    intro τ
    rw [congrFun hu₀_d2 τ]
    dsimp only [u₀, Q₁]
    rw [singleSolitonTrappedMode_def, (singleSoliton_darboux_formulas ω_a κ τ).1]
    ring
  have htop : Tendsto u₀ atTop (𝓝 0) := by
    have hcosh_top : Tendsto (fun s : ℝ ↦ Real.cosh (κ * s)) atTop atTop :=
      tendsto_cosh_atTop.comp (Tendsto.const_mul_atTop hκ_pos tendsto_id)
    exact tendsto_inv_atTop_zero.comp hcosh_top
  have hbot : Tendsto u₀ atBot (𝓝 0) := by
    have hcosh_bot : Tendsto (fun s : ℝ ↦ Real.cosh (κ * s)) atBot atTop :=
      tendsto_cosh_atBot.comp (Tendsto.const_mul_atBot hκ_pos tendsto_id)
    exact tendsto_inv_atTop_zero.comp hcosh_bot
  exact ⟨hpos_le, hode, htop, hbot⟩

private lemma hasDerivAt_complex_exp_ik (k τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)))
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ))) τ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) * (s : ℂ)) (Complex.I * (k : ℂ)) τ := by
    simpa using ((hasDerivAt_id' τ).ofReal_comp).const_mul (Complex.I * (k : ℂ))
  refine ((Complex.hasDerivAt_exp (Complex.I * (k : ℂ) * (τ : ℂ))).comp τ h1).congr_deriv ?_
  ring

private lemma hasDerivAt_complex_tanh_mul (κ τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.tanh (κ * s) : ℂ))
      ((κ * (Real.cosh (κ * τ))⁻¹ ^ 2 : ℝ) : ℂ) τ :=
  (hasDerivAt_tanh_mul κ τ).ofReal_comp

/-- **Exact transparency above cut-off**: for every `ω > ω_a` (`k = √(ω^2 - ω_a^2)`),
the Darboux-transformed wave `φ(τ) = singleSolitonJostWave κ k τ` solves
`-φ''(τ) + Q_1(τ) φ(τ) = ω^2 φ(τ)`, approaches `(i k - κ) e^{i k τ}` as `τ → +∞` and
`(i k + κ) e^{i k τ}` as `τ → -∞` (zero reflected wave), and has unit transmission
`‖(i k - κ) / (i k + κ)‖^2 = 1`. -/
theorem singleSoliton_exact_transparency {ω_a κ ω : ℝ}
    (hκ_pos : 0 < κ) (hω_pos : 0 < ω_a) (hω_gt : ω_a < ω) :
    let k := Real.sqrt (ω ^ 2 - ω_a ^ 2)
    let Q₁ := darbouxCrumTransparentPotential ω_a ![fun s ↦ Real.cosh (κ * s)]
    let φ := singleSolitonJostWave κ k
    (∀ τ : ℝ, -deriv (deriv φ) τ + (Q₁ τ : ℂ) * φ τ = (ω ^ 2 : ℂ) * φ τ) ∧
      Tendsto (fun τ ↦ φ τ * Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ))) atTop
        (𝓝 (Complex.I * (k : ℂ) - (κ : ℂ))) ∧
      Tendsto (fun τ ↦ φ τ * Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ))) atBot
        (𝓝 (Complex.I * (k : ℂ) + (κ : ℂ))) ∧
      ‖(Complex.I * (k : ℂ) - (κ : ℂ)) / (Complex.I * (k : ℂ) + (κ : ℂ))‖ ^ 2 = 1 := by
  intro k Q₁ φ
  have hk_sq : k ^ 2 = ω ^ 2 - ω_a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by nlinarith)
  have hφ_d1 : deriv φ = fun s ↦
      ((-(κ ^ 2 * (Real.cosh (κ * s))⁻¹ ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) +
        (Complex.I * (k : ℂ) - (κ : ℂ) * (Real.tanh (κ * s) : ℂ)) *
          (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ))) := by
    ext s
    have hd_pref : HasDerivAt
        (fun r : ℝ ↦ Complex.I * (k : ℂ) - (κ : ℂ) * (Real.tanh (κ * r) : ℂ))
        ((-(κ ^ 2 * (Real.cosh (κ * s))⁻¹ ^ 2) : ℝ) : ℂ) s := by
      have h := ((hasDerivAt_complex_tanh_mul κ s).const_mul (κ : ℂ)).const_sub
        (Complex.I * (k : ℂ))
      refine h.congr_deriv ?_
      push_cast; ring
    exact (hd_pref.fun_mul (hasDerivAt_complex_exp_ik k s)).deriv
  have hφ_d2 : ∀ τ : ℝ, deriv (deriv φ) τ =
      ((2 * κ ^ 3 * Real.tanh (κ * τ) * (Real.cosh (κ * τ))⁻¹ ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) +
        2 * ((-(κ ^ 2 * (Real.cosh (κ * τ))⁻¹ ^ 2) : ℝ) : ℂ) *
          (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ))) +
        (Complex.I * (k : ℂ) - (κ : ℂ) * (Real.tanh (κ * τ) : ℂ)) *
          ((Complex.I * (k : ℂ)) ^ 2 * Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ))) := by
    intro τ
    rw [hφ_d1]
    have hc_ne : Real.cosh (κ * τ) ≠ 0 := (Real.cosh_pos _).ne'
    have hd_sech2 : HasDerivAt
        (fun r : ℝ ↦ ((-(κ ^ 2 * (Real.cosh (κ * r))⁻¹ ^ 2) : ℝ) : ℂ))
        ((2 * κ ^ 3 * Real.tanh (κ * τ) * (Real.cosh (κ * τ))⁻¹ ^ 2 : ℝ) : ℂ) τ := by
      have hreal : HasDerivAt (fun r : ℝ ↦ -(κ ^ 2 * (Real.cosh (κ * r))⁻¹ ^ 2))
          (2 * κ ^ 3 * Real.tanh (κ * τ) * (Real.cosh (κ * τ))⁻¹ ^ 2) τ := by
        have hcosh : HasDerivAt (fun r : ℝ ↦ Real.cosh (κ * r)) (κ * Real.sinh (κ * τ)) τ := by
          refine ((Real.hasDerivAt_cosh (κ * τ)).comp τ
            (by simpa using (hasDerivAt_id' τ).const_mul κ)).congr_deriv ?_
          ring
        have hinv : HasDerivAt (fun r : ℝ ↦ (Real.cosh (κ * r))⁻¹)
            (-(κ * Real.sinh (κ * τ)) / Real.cosh (κ * τ) ^ 2) τ :=
          hcosh.inv hc_ne
        have hsq : HasDerivAt (fun r : ℝ ↦ (Real.cosh (κ * r))⁻¹ ^ 2)
            (2 * (Real.cosh (κ * τ))⁻¹ * (-(κ * Real.sinh (κ * τ)) / Real.cosh (κ * τ) ^ 2)) τ := by
          simpa only [sq] using (hinv.fun_mul hinv).congr_deriv (by ring)
        refine (hsq.const_mul (κ ^ 2)).neg.congr_deriv ?_
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp [hc_ne]
      exact hreal.ofReal_comp
    have hd_t1 := hd_sech2.fun_mul (hasDerivAt_complex_exp_ik k τ)
    have hd_pref : HasDerivAt
        (fun r : ℝ ↦ Complex.I * (k : ℂ) - (κ : ℂ) * (Real.tanh (κ * r) : ℂ))
        ((-(κ ^ 2 * (Real.cosh (κ * τ))⁻¹ ^ 2) : ℝ) : ℂ) τ := by
      refine (((hasDerivAt_complex_tanh_mul κ τ).const_mul (κ : ℂ)).const_sub
        (Complex.I * (k : ℂ))).congr_deriv ?_
      push_cast; ring
    have hd_e2 : HasDerivAt
        (fun r : ℝ ↦ Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)))
        ((Complex.I * (k : ℂ)) ^ 2 * Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ))) τ := by
      simpa [sq, mul_assoc] using (hasDerivAt_complex_exp_ik k τ).const_mul (Complex.I * (k : ℂ))
    have hd_t2 := hd_pref.fun_mul hd_e2
    rw [(hd_t1.fun_add hd_t2).deriv]; ring
  have hode : ∀ τ : ℝ, -deriv (deriv φ) τ + (Q₁ τ : ℂ) * φ τ = (ω ^ 2 : ℂ) * φ τ := by
    intro τ
    rw [hφ_d2 τ]
    dsimp only [φ, Q₁]
    rw [singleSolitonJostWave_def, (singleSoliton_darboux_formulas ω_a κ τ).1,
      ← cosh_sq_sub_sinh_sq_div (κ * τ)]
    have hk_c : (k : ℂ) ^ 2 = (ω : ℂ) ^ 2 - (ω_a : ℂ) ^ 2 := by exact_mod_cast hk_sq
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
      calc
        (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [hI2]; ring
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one]
    ring_nf
    rw [hI2, hI3]
    linear_combination
      (Complex.I * (k : ℂ) - (κ : ℂ) * (Real.tanh (κ * τ) : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) * hk_c
  have hcancel : (fun τ : ℝ ↦ φ τ * Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ))) =
      fun τ ↦ Complex.I * (k : ℂ) - (κ : ℂ) * (Real.tanh (κ * τ) : ℂ) := by
    ext τ
    dsimp only [φ]
    rw [singleSolitonJostWave_def, mul_assoc, ← Complex.exp_add]
    have hzero : Complex.I * (k : ℂ) * (τ : ℂ) + -Complex.I * (k : ℂ) * (τ : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero, mul_one]
  have htanh_top : Tendsto (fun τ : ℝ ↦ Real.tanh (κ * τ)) atTop (𝓝 1) :=
    tendsto_tanh_atTop.comp (Tendsto.const_mul_atTop hκ_pos tendsto_id)
  have htanh_bot : Tendsto (fun τ : ℝ ↦ Real.tanh (κ * τ)) atBot (𝓝 (-1)) :=
    tendsto_tanh_atBot.comp (Tendsto.const_mul_atBot hκ_pos tendsto_id)
  have hlim_top : Tendsto (fun τ ↦ φ τ * Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ))) atTop
      (𝓝 (Complex.I * (k : ℂ) - (κ : ℂ))) := by
    rw [hcancel]
    have ht_c : Tendsto (fun τ : ℝ ↦ (Real.tanh (κ * τ) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp htanh_top
    simpa using tendsto_const_nhds.sub (ht_c.const_mul (κ : ℂ))
  have hlim_bot : Tendsto (fun τ ↦ φ τ * Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ))) atBot
      (𝓝 (Complex.I * (k : ℂ) + (κ : ℂ))) := by
    rw [hcancel]
    have ht_c : Tendsto (fun τ : ℝ ↦ (Real.tanh (κ * τ) : ℂ)) atBot (𝓝 ((-1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto (-1)).comp htanh_bot
    simpa [sub_eq_add_neg] using tendsto_const_nhds.sub (ht_c.const_mul (κ : ℂ))
  have htrans : ‖(Complex.I * (k : ℂ) - (κ : ℂ)) / (Complex.I * (k : ℂ) + (κ : ℂ))‖ ^ 2 = 1 := by
    rw [norm_div, div_pow]
    have hnsq1 : ‖Complex.I * (k : ℂ) - (κ : ℂ)‖ ^ 2 = k ^ 2 + κ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have hnsq2 : ‖Complex.I * (k : ℂ) + (κ : ℂ)‖ ^ 2 = k ^ 2 + κ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    rw [hnsq1, hnsq2, div_self (by positivity)]
  exact ⟨hode, hlim_top, hlim_bot, htrans⟩

end Papers.arxiv_2610_07073
