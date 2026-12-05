module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xuan Zhang, Jing-Ling Chen, "Systematic
   Extraction of Exact Yang-Mills Solutions via Algebraic Tensor Ring Decomposition",
   arXiv:2605.06379 (v1), https://arxiv.org/abs/2605.06379. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
public import Papers.arxiv_2605_06379.ColorWaves
public import Papers.arxiv_2605_06379.HelicalFluxTubes
public import Papers.arxiv_2605_06379.LieSu2
public import Papers.arxiv_2605_06379.LieSu3
public import Papers.arxiv_2605_06379.SemiclassicalStability
public import Papers.arxiv_2605_06379.Su3Dynamics
public import Papers.arxiv_2605_06379.TensorRingAlgebra
public import Papers.arxiv_2605_06379.YangMillsDefs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Source Discrepancy Counterexamples for `arXiv:2605.06379v1`

Explicit counterexamples proved under standard Lean axioms on canonical Yang-Mills carriers
(`LieAlgebra.Unitary.su`, `ymFieldStrength`, `ymCurrent`, `ymEnergyMomentum`, `cylFieldStrength`,
`cylYmCurrent`, `effectiveMassSq`, and `Matrix`) refuting every typographic and analytical
discrepancy identified in `Ring-Method-v4.tex` and `R-M-SM-v2.tex`
(`arXiv:2605.06379v1`):

1. **Section III.A (`SU(2)` color waves)**: swapped `F_{yz}` / `F_{zx}` formula
   (`su2Wave_Fyz_not_swapped`), opposite `F_{0x}` sign convention (`su2Wave_F01_sign_opposite`),
   and the `f²` exponent typo in the SM Branch B energy-density expansion
   (`su2Wave_sm_f2_typo_counterexample`).
2. **Section IV (helical flux tubes)**: `F_{tr}` sign convention
   (`helical_F01_sign_counterexample`), Branch C `+c₁² Ω` ODE sign
   (`helical_branchC_printed_omega_ode_counterexample`), Branch C `-(Ω² - W̃²) c₁` ODE sign
   (`helical_branchC_printed_c1_ode_counterexample`), Branch D `+W̃² c₁` ODE sign
   (`helical_branchD_printed_c1_ode_counterexample`), non-cancelling `O(1)` core Taylor
   residual of `Ω₀ - (1/4) β² Ω₀ r²` (`helical_core_printed_taylor_residual`), and failure of
   the Bessel tail `K₁(M r)` under the printed temporal dominance condition
   `M² = Ω_∞² - W̃_∞² > 0` (`helical_branchC_temporal_dominance_bessel_fails`).
3. **Section V.B.2 (`SU(3)` Branch B charge)**: explicit global Jacobi elliptic Yang-Mills
   solution with non-constant `Q(t) = R_V(t)² θ̇_V(t)`
   (`su3BranchB_exists_ymSolution_nonconst_charge`).
4. **Section V.B.4 (`SU(3)` Branch D coupling and SM signs)**: omission of the `[A_x, A_y]`
   I-spin commutator terms `+(1/4) R_U² R_V`, `+(1/4) R_V² R_U`, and `+(1/8) R_V² R_U²`
   (`su3BranchD_printed_odes_counterexample`), and the inverted `K₁'', K₂''` source signs in
   the SM (`su3BranchD_sm_cartan_sign_counterexample`).
5. **Section VI.A & SM Section V.B–C (dispersion, amplitude scaling, and fluctuation operators)**:
   refutation of the printed inverse scalings `m_eff ~ (ω² - k²)^{-1/2}` and
   `f⁴ ∝ (ω² - k²)⁻¹` on genuine timelike Branch B waves (`branchB_inverse_scaling_counterexample`),
   non-vanishing period average of `S_{tx}^{34} = -g Ṙ_V sin θ_V` despite `⟨Ṙ_V⟩ = 0` when `θ_V`
   varies (`su3_spinMagnetic_periodAvg_nonzero_of_varying_theta`), and positive characteristic
   polynomial `λ² + 4 g² d²` (no real eigenvalues) for the `(2,3)` block `fluxTubeColorBlock` of
   `S_{rφ}` (`fluxTube_color2x2_det_no_real_eigenvalues`).

## Main declarations

* `Papers.«arxiv-2605.06379».su2Wave_Fyz_not_swapped`
* `Papers.«arxiv-2605.06379».su2Wave_F01_sign_opposite`
* `Papers.«arxiv-2605.06379».su2Wave_sm_f2_typo_counterexample`
* `Papers.«arxiv-2605.06379».helical_F01_sign_counterexample`
* `Papers.«arxiv-2605.06379».helical_branchC_printed_omega_ode_counterexample`
* `Papers.«arxiv-2605.06379».helical_branchC_printed_c1_ode_counterexample`
* `Papers.«arxiv-2605.06379».helical_branchD_printed_c1_ode_counterexample`
* `Papers.«arxiv-2605.06379».helical_core_printed_taylor_residual`
* `Papers.«arxiv-2605.06379».helical_branchC_temporal_dominance_bessel_fails`
* `Papers.«arxiv-2605.06379».su3BranchB_exists_ymSolution_nonconst_charge`
* `Papers.«arxiv-2605.06379».su3BranchD_printed_odes_counterexample`
* `Papers.«arxiv-2605.06379».su3BranchD_sm_cartan_sign_counterexample`
* `Papers.«arxiv-2605.06379».branchB_inverse_scaling_counterexample`
* `Papers.«arxiv-2605.06379».su3_spinMagnetic_periodAvg_nonzero_of_varying_theta`
* `Papers.«arxiv-2605.06379».fluxTubeColorBlock`
* `Papers.«arxiv-2605.06379».fluxTube_color2x2_det_no_real_eigenvalues`

## Source correspondence

`Ring-Method-v4.tex` (`arXiv:2605.06379v1`):

* Section III.A (`\label{sec:color_waves}`, lines 125–129) and `R-M-SM-v2.tex` Section I
  (lines 68, 78, 87, 190, 200).
* Section IV (`\label{sec:static_flux_tubes}`, lines 224, 235, 269, 271, 275, 279–283, 294) and
  `R-M-SM-v2.tex` Section II (lines 339, 347, 355–357).
* Section V.B.2 (`\label{sec:su3_dynamics}`, line 352) and Section V.B.4 (lines 366–369);
  `R-M-SM-v2.tex` Section III (lines 481–482).
* Section VI.A (`\label{sec:discussion}`, lines 396, 407) and `R-M-SM-v2.tex` Section V.B–C
  (lines 585–587, 593–597).
-/

public section

namespace Papers.arxiv_2605_06379

open Matrix LieAlgebra.Unitary Filter Set Topology
open scoped Matrix Papers.arxiv_2605_06379

/-! ### Private basis-nonvanishing and derivative helpers -/

private lemma su2Gen_ne_zero (a : Fin 3) : (su2Gen a : su (Fin 2)) ≠ 0 :=
  linearIndependent_su2Gen.ne_zero a

private lemma neg_su2Gen_ne_self (a : Fin 3) : (-su2Gen a : su (Fin 2)) ≠ su2Gen a := by
  intro h
  have h2 : (2 : ℝ) • su2Gen a = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h.symm
  rcases smul_eq_zero.mp h2 with h0 | ha
  · norm_num at h0
  · exact su2Gen_ne_zero a ha

private lemma smul_su3Gen_ne_zero {c : ℝ} (hc : c ≠ 0) (a : Fin 8) :
    c • (su3Gen a : su (Fin 3)) ≠ 0 := by
  intro h
  rcases smul_eq_zero.mp h with h0 | ha
  · exact hc h0
  · exact linearIndependent_su3Gen.ne_zero a ha

private lemma deriv_five_sub_sq :
    deriv (fun r : ℝ ↦ 5 - r ^ 2) = fun r ↦ -2 * r := by
  ext r
  exact (((hasDerivAt_const r (5 : ℝ)).sub (hasDerivAt_pow 2 r)).deriv).trans (by ring)

private lemma deriv_sq_fun :
    deriv (fun r : ℝ ↦ r ^ 2) = fun r ↦ 2 * r := by
  ext r
  exact (hasDerivAt_pow 2 r).deriv.trans (by ring)

private lemma deriv_printed_core_omega (Ω0 β : ℝ) :
    deriv (fun r : ℝ ↦ Ω0 - (1 / 4 : ℝ) * β ^ 2 * Ω0 * r ^ 2) =
      fun r ↦ -(1 / 2 : ℝ) * β ^ 2 * Ω0 * r := by
  ext r
  exact ((hasDerivAt_const r Ω0).sub
    ((hasDerivAt_pow 2 r).const_mul ((1 / 4 : ℝ) * β ^ 2 * Ω0))).deriv.trans (by ring)

private lemma deriv_two_add_half_sq :
    deriv (fun t : ℝ ↦ 2 + (1 / 2 : ℝ) * t ^ 2) = fun t ↦ t := by
  ext t
  exact ((hasDerivAt_const t (2 : ℝ)).add
    ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).deriv.trans (by ring)

private lemma deriv_two_add_cos :
    deriv (fun t : ℝ ↦ 2 + Real.cos t) = fun t ↦ -Real.sin t := by
  ext t
  exact ((hasDerivAt_const t (2 : ℝ)).add (Real.hasDerivAt_cos t)).deriv.trans (by ring)

private lemma sin_mul_sin_sin_nonneg (t : ℝ) : 0 ≤ Real.sin t * Real.sin (Real.sin t) := by
  by_cases hs : 0 ≤ Real.sin t
  · have hpi : Real.sin t ≤ Real.pi := by linarith [Real.sin_le_one t, Real.pi_gt_three]
    exact mul_nonneg hs (Real.sin_nonneg_of_nonneg_of_le_pi hs hpi)
  · push Not at hs
    have hneg : 0 ≤ -Real.sin t := neg_nonneg.mpr hs.le
    have hpi : -Real.sin t ≤ Real.pi := by linarith [Real.neg_one_le_sin t, Real.pi_gt_three]
    have hsin : 0 ≤ -Real.sin (Real.sin t) := by
      rw [← Real.sin_neg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi hneg hpi
    nlinarith

/-! ### Section 1: `SU(2)` color-wave field-strength signs, label swap, and SM typo -/

/-- Counterexample refuting the swapped `F_{yz}` formula `k c₁' T₁(v) + K c₁ T₂(v)`: for
`ω = 1`, `k = 1`, `c₀ = 0`, `c₁ = id`, `c₂ = 0`, `c₃ = 0` at `x = 0`, the covariant field
strength `ymFieldStrength ... 2 3 0` vanishes while the swapped formula equals `su2Gen 0 ≠ 0`. -/
theorem su2Wave_Fyz_not_swapped :
    let ω : ℝ := 1; let k : ℝ := 1
    let c0 : ℝ → ℝ := 0; let c1 : ℝ → ℝ := id; let c2 : ℝ → ℝ := 0; let c3 : ℝ → ℝ := 0
    let v : ℝ := su2WavePhase ω k 0
    ymFieldStrength (su2WaveAnsatz ω k c0 c1 c2 c3) 2 3 0 = 0 ∧
      (k * deriv c1 v) • su2RotT1 v + (su2WaveK k c3 v * c1 v) • su2RotT2 v = su2Gen 0 ∧
      (su2Gen 0 : su (Fin 2)) ≠ 0 := by
  dsimp only
  have hv : su2WavePhase 1 1 0 = 0 := by simp [su2WavePhase_apply]
  have hf23 : ymFieldStrength (su2WaveAnsatz 1 1 0 id 0 0) 2 3 0 = 0 := by
    rw [ymFieldStrength_su2WaveAnsatz_23 1 1 0 id 0 0 0 (differentiableAt_const 0)]
    simp
  have hswap : (1 * deriv (id : ℝ → ℝ) (su2WavePhase 1 1 0)) • su2RotT1 (su2WavePhase 1 1 0) +
      (su2WaveK 1 0 (su2WavePhase 1 1 0) * (id : ℝ → ℝ) (su2WavePhase 1 1 0)) •
        su2RotT2 (su2WavePhase 1 1 0) = su2Gen 0 := by
    rw [hv, su2RotT1_def]
    simp
  exact ⟨hf23, hswap, su2Gen_ne_zero 0⟩

/-- Counterexample comparing `ymFieldStrength ... 0 1 0` against the printed `F_{0x}` sign
convention `ω c₁' T₁(v) - Ω c₁ T₂(v)`: at `ω = 1`, `k = 1`, `c₀ = 0`, `c₁ = id`, `c₂ = 0`,
`c₃ = 0`, `x = 0`, the covariant tensor gives `-su2Gen 0` while the printed expression gives
`+su2Gen 0` (the two are negatives of one another). -/
theorem su2Wave_F01_sign_opposite :
    let ω : ℝ := 1; let k : ℝ := 1
    let c0 : ℝ → ℝ := 0; let c1 : ℝ → ℝ := id; let c2 : ℝ → ℝ := 0; let c3 : ℝ → ℝ := 0
    let v : ℝ := su2WavePhase ω k 0
    ymFieldStrength (su2WaveAnsatz ω k c0 c1 c2 c3) 0 1 0 = -su2Gen 0 ∧
      (ω * deriv c1 v) • su2RotT1 v - (su2WaveOmega ω c0 v * c1 v) • su2RotT2 v = su2Gen 0 ∧
      (-su2Gen 0 : su (Fin 2)) ≠ su2Gen 0 := by
  dsimp only
  have hv : su2WavePhase 1 1 0 = 0 := by simp [su2WavePhase_apply]
  have hf01 : ymFieldStrength (su2WaveAnsatz 1 1 0 id 0 0) 0 1 0 = -su2Gen 0 := by
    rw [ymFieldStrength_su2WaveAnsatz_01 1 1 0 id 0 0 0 differentiableAt_id, hv, su2RotT1_def]
    simp
  have hprinted : (1 * deriv (id : ℝ → ℝ) (su2WavePhase 1 1 0)) • su2RotT1 (su2WavePhase 1 1 0) -
      (su2WaveOmega 1 0 (su2WavePhase 1 1 0) * (id : ℝ → ℝ) (su2WavePhase 1 1 0)) •
        su2RotT2 (su2WavePhase 1 1 0) = su2Gen 0 := by
    rw [hv, su2RotT1_def]
    simp
  exact ⟨hf01, hprinted, neg_su2Gen_ne_self 0⟩

/-- Counterexample refuting the intermediate `f²` exponent typo in the Branch B energy-density
expansion: for `ω = 2`, `k = 1`, `A_B = 2` at `x = 0`, the exact energy density
`ymEnergyMomentum (su2WaveBranchBAnsatz 2 1 2) 0 0 0` equals `104 / 3`, whereas the intermediate
formula written with `f(v)²` evaluates to `44 / 3 ≠ 104 / 3`. -/
theorem su2Wave_sm_f2_typo_counterexample :
    let ω : ℝ := 2; let k : ℝ := 1; let A_B : ℝ := 2
    let lamB : ℝ := 2 / (ω ^ 2 - k ^ 2)
    let f : ℝ → ℝ := ellipticWaveProfile lamB A_B
    let v : ℝ := su2WavePhase ω k 0
    let rhoSMPrinted : ℝ := (1 / 2) * (2 * (ω ^ 2 + k ^ 2) * deriv f v ^ 2 +
      (ω ^ 2 - k ^ 2) * deriv f v ^ 2 +
      2 * ((ω ^ 2 + k ^ 2) / (ω ^ 2 - k ^ 2)) * f v ^ 2 + f v ^ 4)
    ymEnergyMomentum (su2WaveBranchBAnsatz ω k A_B) 0 0 0 = 104 / 3 ∧
      rhoSMPrinted = 44 / 3 ∧
      rhoSMPrinted ≠ ymEnergyMomentum (su2WaveBranchBAnsatz ω k A_B) 0 0 0 := by
  dsimp only
  have hv : su2WavePhase (2 : ℝ) 1 0 = 0 := by simp [su2WavePhase_apply]
  have hT00 : ymEnergyMomentum (su2WaveBranchBAnsatz 2 1 2) 0 0 0 = 104 / 3 := by
    rw [ymEnergyMomentum_00_branchB (by norm_num) (by norm_num) 0]
    norm_num
  have hlam : (0 : ℝ) ≤ 2 / ((2 : ℝ) ^ 2 - 1 ^ 2) := by norm_num
  have hf0 : ellipticWaveProfile (2 / ((2 : ℝ) ^ 2 - 1 ^ 2)) 2 0 = 2 :=
    ellipticWaveProfile_zero _ 2
  have hsq := deriv_sq_ellipticWaveProfile_eq hlam 2 0
  rw [hf0] at hsq
  have hdf0 : deriv (ellipticWaveProfile (2 / ((2 : ℝ) ^ 2 - 1 ^ 2)) 2) 0 = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  have hprinted : (1 / 2 : ℝ) * (2 * (2 ^ 2 + 1 ^ 2) *
      deriv (ellipticWaveProfile (2 / ((2 : ℝ) ^ 2 - 1 ^ 2)) 2) (su2WavePhase 2 1 0) ^ 2 +
      (2 ^ 2 - 1 ^ 2) *
      deriv (ellipticWaveProfile (2 / ((2 : ℝ) ^ 2 - 1 ^ 2)) 2) (su2WavePhase 2 1 0) ^ 2 +
      2 * ((2 ^ 2 + 1 ^ 2) / (2 ^ 2 - 1 ^ 2)) *
      ellipticWaveProfile (2 / ((2 : ℝ) ^ 2 - 1 ^ 2)) 2 (su2WavePhase 2 1 0) ^ 2 +
      ellipticWaveProfile (2 / ((2 : ℝ) ^ 2 - 1 ^ 2)) 2 (su2WavePhase 2 1 0) ^ 4) = 44 / 3 := by
    rw [hv, hf0, hdf0]
    norm_num
  refine ⟨hT00, hprinted, ?_⟩
  rw [hT00, hprinted]
  norm_num

/-! ### Section 2: Helical flux-tube signs, core Taylor profile, and asymptotic Bessel tail -/

/-- Counterexample correcting the printed `F_{tr} = +Ω'(r) T₃` sign: for `ω = 0`, `n = 0`,
`k = 0`, `K = id`, `Φ = W = c₁ = c₂ = 0` at `x = ![0, 1, 0, 0]`, `cylFieldStrength A 0 1 x =
-su2Gen 2`, opposite to `+deriv (helicalOmega ω K) (x 1) • su2Gen 2 = +su2Gen 2`. -/
theorem helical_F01_sign_counterexample :
    let ω : ℝ := 0; let n : ℝ := 0; let k : ℝ := 0
    let A := helicalFluxAnsatz n k ω id 0 0 0 0
    let x : Fin 4 → ℝ := ![0, 1, 0, 0]
    cylFieldStrength A 0 1 x = -su2Gen 2 ∧
      deriv (helicalOmega ω id) (x 1) • su2Gen 2 = su2Gen 2 ∧
      cylFieldStrength A 0 1 x ≠ deriv (helicalOmega ω id) (x 1) • su2Gen 2 := by
  dsimp only
  have hx1 : (![0, 1, 0, 0] : Fin 4 → ℝ) 1 = 1 := rfl
  have hd : deriv (helicalOmega 0 id) 1 = 1 := by
    rw [helicalOmega_def]
    exact ((hasDerivAt_id (1 : ℝ)).add_const 0).deriv
  have hf01 : cylFieldStrength (helicalFluxAnsatz 0 0 0 id 0 0 0 0) 0 1 ![0, 1, 0, 0] =
      -su2Gen 2 := by
    rw [cylFieldStrength_helicalFluxAnsatz_01, hx1, hd, neg_one_smul]
  have hpr : deriv (helicalOmega 0 id) ((![0, 1, 0, 0] : Fin 4 → ℝ) 1) • su2Gen 2 = su2Gen 2 := by
    rw [hx1, hd, one_smul]
  refine ⟨hf01, hpr, ?_⟩
  rw [hf01, hpr]
  exact neg_su2Gen_ne_self 2

/-- Counterexample refuting the `+c₁² Ω` sign in the printed Branch C `Ω` ODE: for
`n = k = ω = 0`, `K(r) = 5 - r²`, `Φ = 0`, `W = 0`, `c₁ = 1`, `c₂ = 0`, at `x = ![0, 1, 0, 0]`
(`r = 1`), both `helicalGaussIdeal` and `Ω'' + r⁻¹ Ω' + c₁² Ω = 0` hold, yet
`cylYmCurrent A 0 x ≠ 0` (so `¬ IsCylYangMillsSolution A`). -/
theorem helical_branchC_printed_omega_ode_counterexample :
    let ω : ℝ := 0; let n : ℝ := 0; let k : ℝ := 0
    let K : ℝ → ℝ := fun r ↦ 5 - r ^ 2
    let c1 : ℝ → ℝ := fun _ ↦ 1
    let A := helicalFluxAnsatz n k ω K 0 0 c1 0
    let x : Fin 4 → ℝ := ![0, 1, 0, 0]
    let Ω := helicalOmega ω K
    helicalGaussIdeal ω n k K 0 0 c1 0 (x 1) ∧
      deriv (deriv Ω) (x 1) + (x 1)⁻¹ * deriv Ω (x 1) + c1 (x 1) ^ 2 * Ω (x 1) = 0 ∧
      cylYmCurrent A 0 x ≠ 0 ∧ ¬ IsCylYangMillsSolution A := by
  dsimp only
  let K : ℝ → ℝ := fun r ↦ 5 - r ^ 2
  have hx : (0 : ℝ) < (![0, 1, 0, 0] : Fin 4 → ℝ) 1 := by norm_num
  have hx1 : (![0, 1, 0, 0] : Fin 4 → ℝ) 1 = 1 := rfl
  have hdK : deriv K = fun r ↦ -2 * r := deriv_five_sub_sq
  have hK2 : DifferentiableAt ℝ (deriv K) 1 := by
    rw [hdK]
    exact (hasDerivAt_id (1 : ℝ)).const_mul (-2 : ℝ) |>.differentiableAt
  have hOm : helicalOmega 0 K = K := funext fun r ↦ by simp [helicalOmega_apply]
  have hddOm : deriv (deriv (helicalOmega 0 K)) 1 = -2 := by
    rw [hOm, hdK]
    exact ((hasDerivAt_id (1 : ℝ)).const_mul (-2 : ℝ)).deriv.trans (by ring)
  have hdOm1 : deriv (helicalOmega 0 K) 1 = -2 := by
    rw [hOm, hdK]
    ring
  have hgauss : helicalGaussIdeal 0 0 0 K 0 0 (fun _ ↦ 1) 0 1 := by simp
  have hode : deriv (deriv (helicalOmega 0 K)) 1 + (1 : ℝ)⁻¹ * deriv (helicalOmega 0 K) 1 +
      (1 : ℝ) ^ 2 * helicalOmega 0 K 1 = 0 := by
    rw [hddOm, hdOm1, helicalOmega_apply]
    norm_num [K]
  have hcur : cylYmCurrent (helicalFluxAnsatz 0 0 0 K 0 0 (fun _ ↦ 1) 0) 0 ![0, 1, 0, 0] ≠ 0 := by
    intro h0
    have hiff := (cylYmCurrent_zero_eq_zero_iff 0 0 0 hx (by rw [hx1]; exact hK2)).mp h0
    have hbad := hiff.1
    rw [hx1, hddOm, hdOm1, helicalOmega_apply] at hbad
    norm_num [K] at hbad
  have hnot : ¬ IsCylYangMillsSolution (helicalFluxAnsatz 0 0 0 K 0 0 (fun _ ↦ 1) 0) :=
    fun hsol ↦ hcur ((isCylYangMillsSolution_iff _).mp hsol ![0, 1, 0, 0] hx 0)
  exact ⟨by rw [hx1]; exact hgauss, by rw [hx1]; exact hode, hcur, hnot⟩

/-- Counterexample refuting the `-(Ω² - W̃²) c₁` sign in the printed Branch C `c₁` ODE: for
`n = k = ω = 0`, `K = 2`, `Φ = 0`, `W = 1`, `c₁(r) = r²`, `c₂ = 0`, at `x = ![0, 1, 0, 0]`
(`r = 1`), the printed ODE `c₁'' + r⁻¹ c₁' - r⁻² c₁ - (Ω² - W̃²) c₁ = 0` holds, yet
`cylYmCurrent A 2 x ≠ 0` (so `¬ IsCylYangMillsSolution A`). -/
theorem helical_branchC_printed_c1_ode_counterexample :
    let ω : ℝ := 0; let n : ℝ := 0; let k : ℝ := 0
    let K : ℝ → ℝ := fun _ ↦ 2; let W : ℝ → ℝ := fun _ ↦ 1; let c1 : ℝ → ℝ := fun r ↦ r ^ 2
    let A := helicalFluxAnsatz n k ω K 0 W c1 0
    let x : Fin 4 → ℝ := ![0, 1, 0, 0]
    let Ω := helicalOmega ω K; let Wt := helicalWTilde k W
    deriv (deriv c1) (x 1) + (x 1)⁻¹ * deriv c1 (x 1) - (x 1 ^ 2)⁻¹ * c1 (x 1) -
        (Ω (x 1) ^ 2 - Wt (x 1) ^ 2) * c1 (x 1) = 0 ∧
      cylYmCurrent A 2 x ≠ 0 ∧ ¬ IsCylYangMillsSolution A := by
  dsimp only
  let c1 : ℝ → ℝ := fun r ↦ r ^ 2
  have hx : (0 : ℝ) < (![0, 1, 0, 0] : Fin 4 → ℝ) 1 := by norm_num
  have hx1 : (![0, 1, 0, 0] : Fin 4 → ℝ) 1 = 1 := rfl
  have hdc1 : deriv c1 = fun r ↦ 2 * r := deriv_sq_fun
  have hddc1 : deriv (deriv c1) 1 = 2 := by
    rw [hdc1]
    exact ((hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ)).deriv.trans (by ring)
  have hdc1_1 : deriv c1 1 = 2 := by rw [hdc1]; ring
  have hode : deriv (deriv c1) 1 + (1 : ℝ)⁻¹ * deriv c1 1 - ((1 : ℝ) ^ 2)⁻¹ * c1 1 -
      (helicalOmega 0 (fun _ ↦ 2) 1 ^ 2 - helicalWTilde 0 (fun _ ↦ 1) 1 ^ 2) * c1 1 = 0 := by
    rw [hddc1, hdc1_1, helicalOmega_apply, helicalWTilde_apply]
    norm_num [c1]
  have hc1_diff : ∀ s, 0 < s → DifferentiableAt ℝ c1 s :=
    fun s _ ↦ (hasDerivAt_pow 2 s).differentiableAt
  have hc1_2 : DifferentiableAt ℝ (deriv c1) 1 := by
    rw [hdc1]
    exact (hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ) |>.differentiableAt
  have hcur : cylYmCurrent (helicalFluxAnsatz 0 0 0 (fun _ ↦ 2) 0 (fun _ ↦ 1) c1 0) 2
      ![0, 1, 0, 0] ≠ 0 := by
    have hphi0 : helicalPhiTilde 0 0 = 0 := funext fun _ ↦ by simp
    rw [cylYmCurrent_helicalFluxAnsatz_two 0 0 0 (Φ := 0) (c2 := 0) hx
      (fun _ _ ↦ differentiableAt_const 0) (by simp) hc1_diff (by rw [hx1]; exact hc1_2),
      hphi0]
    rw [hx1, hddc1, hdc1_1, helicalOmega_apply, helicalWTilde_apply]
    simp only [Pi.zero_apply, deriv_zero, sub_zero, add_zero, mul_zero, zero_mul]
    have hcoeff : (1 : ℝ)⁻¹ * (2 + 1⁻¹ * 2 - (1 ^ 2)⁻¹ * c1 1 + (2 ^ 2 - 1 ^ 2) * c1 1) = 6 := by
      norm_num [c1]
    rw [hcoeff]
    intro h0
    have hlin := (su2Rot_combo_eq_zero_iff (helicalPhase 0 0 0 ![0, 1, 0, 0]) 6 0 0).mp
      (by rw [← h0]; module)
    norm_num at hlin
  have hnot : ¬ IsCylYangMillsSolution
      (helicalFluxAnsatz 0 0 0 (fun _ ↦ 2) 0 (fun _ ↦ 1) c1 0) :=
    fun hsol ↦ hcur ((isCylYangMillsSolution_iff _).mp hsol ![0, 1, 0, 0] hx 2)
  exact ⟨by rw [hx1]; exact hode, hcur, hnot⟩

/-- Counterexample refuting the `+W̃² c₁` sign in the printed Branch D `c₁` ODE: for
`n = k = ω = 0`, `K = 0`, `Φ = 0`, `W = 1`, `c₁ = 1`, `c₂ = 0`, at `x = ![0, 1, 0, 0]` (`r = 1`),
both `helicalGaussIdeal` and `c₁'' + r⁻¹ c₁' - r⁻² c₁ + W̃² c₁ = 0` hold, yet
`cylYmCurrent A 2 x ≠ 0` (so `¬ IsCylYangMillsSolution A`). -/
theorem helical_branchD_printed_c1_ode_counterexample :
    let ω : ℝ := 0; let n : ℝ := 0; let k : ℝ := 0
    let W : ℝ → ℝ := fun _ ↦ 1; let c1 : ℝ → ℝ := fun _ ↦ 1
    let A := helicalFluxAnsatz n k ω 0 0 W c1 0
    let x : Fin 4 → ℝ := ![0, 1, 0, 0]
    let Wt := helicalWTilde k W
    helicalGaussIdeal ω n k 0 0 W c1 0 (x 1) ∧
      deriv (deriv c1) (x 1) + (x 1)⁻¹ * deriv c1 (x 1) - (x 1 ^ 2)⁻¹ * c1 (x 1) +
        Wt (x 1) ^ 2 * c1 (x 1) = 0 ∧
      cylYmCurrent A 2 x ≠ 0 ∧ ¬ IsCylYangMillsSolution A := by
  dsimp only
  let c1 : ℝ → ℝ := fun _ ↦ 1
  have hx : (0 : ℝ) < (![0, 1, 0, 0] : Fin 4 → ℝ) 1 := by norm_num
  have hx1 : (![0, 1, 0, 0] : Fin 4 → ℝ) 1 = 1 := rfl
  have hdc1 : deriv c1 = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ (1 : ℝ)
  have hddc1 : deriv (deriv c1) 1 = 0 := by rw [hdc1]; exact deriv_const 1 (0 : ℝ)
  have hgauss : helicalGaussIdeal 0 0 0 0 0 (fun _ ↦ 1) c1 0 1 := by simp
  have hode : deriv (deriv c1) 1 + (1 : ℝ)⁻¹ * deriv c1 1 - ((1 : ℝ) ^ 2)⁻¹ * c1 1 +
      helicalWTilde 0 (fun _ ↦ 1) 1 ^ 2 * c1 1 = 0 := by
    rw [hddc1, hdc1, helicalWTilde_apply]
    norm_num [c1]
  have hc1_diff : ∀ s, 0 < s → DifferentiableAt ℝ c1 s := fun _ _ ↦ differentiableAt_const 1
  have hc1_2 : DifferentiableAt ℝ (deriv c1) 1 := by rw [hdc1]; exact differentiableAt_const 0
  have hcur : cylYmCurrent (helicalFluxAnsatz 0 0 0 0 0 (fun _ ↦ 1) c1 0) 2
      ![0, 1, 0, 0] ≠ 0 := by
    have hphi0 : helicalPhiTilde 0 0 = 0 := funext fun _ ↦ by simp
    rw [cylYmCurrent_helicalFluxAnsatz_two 0 0 0 (Φ := 0) (c2 := 0) hx
      (fun _ _ ↦ differentiableAt_const 0) (by simp) hc1_diff (by rw [hx1]; exact hc1_2),
      hphi0]
    rw [hx1, hddc1, hdc1, helicalOmega_apply, helicalWTilde_apply]
    simp only [Pi.zero_apply, deriv_zero, sub_zero, add_zero, mul_zero, zero_mul]
    have hcoeff : (1 : ℝ)⁻¹ * (0 - (1 ^ 2)⁻¹ * c1 1 + (0 ^ 2 - 1 ^ 2) * c1 1) = -2 := by
      norm_num [c1]
    rw [hcoeff]
    intro h0
    have hlin := (su2Rot_combo_eq_zero_iff (helicalPhase 0 0 0 ![0, 1, 0, 0]) (-2) 0 0).mp
      (by rw [← h0]; module)
    norm_num at hlin
  have hnot : ¬ IsCylYangMillsSolution (helicalFluxAnsatz 0 0 0 0 0 (fun _ ↦ 1) c1 0) :=
    fun hsol ↦ hcur ((isCylYangMillsSolution_iff _).mp hsol ![0, 1, 0, 0] hx 2)
  exact ⟨by rw [hx1]; exact hgauss, by rw [hx1]; exact hode, hcur, hnot⟩

/-- Exact ODE residuals of the printed quadratic core ansatz
`Ω_printed(r) = Ω₀ - (1/4) β² Ω₀ r²` with `c₁(r) = β r`: both the exact Branch C `Ω` residual
(`-(β r)² Ω`) and the printed `+ (β r)² Ω` residual carry a non-cancelling `O(1)` leading term
`-β² Ω₀ ≠ 0` as `r → 0` whenever `β ≠ 0` and `Ω₀ ≠ 0`. -/
theorem helical_core_printed_taylor_residual (Ω0 β : ℝ) :
    let Ω_printed : ℝ → ℝ := fun r ↦ Ω0 - (1 / 4 : ℝ) * β ^ 2 * Ω0 * r ^ 2
    (∀ {r : ℝ}, r ≠ 0 →
      deriv (deriv Ω_printed) r + r⁻¹ * deriv Ω_printed r - (β * r) ^ 2 * Ω_printed r =
        -(β ^ 2 * Ω0) - β ^ 2 * Ω0 * r ^ 2 + (1 / 4 : ℝ) * β ^ 4 * Ω0 * r ^ 4) ∧
    (∀ {r : ℝ}, r ≠ 0 →
      deriv (deriv Ω_printed) r + r⁻¹ * deriv Ω_printed r + (β * r) ^ 2 * Ω_printed r =
        -(β ^ 2 * Ω0) + β ^ 2 * Ω0 * r ^ 2 - (1 / 4 : ℝ) * β ^ 4 * Ω0 * r ^ 4) ∧
    (β ≠ 0 → Ω0 ≠ 0 →
      -(β ^ 2 * Ω0) ≠ 0 ∧
      Tendsto (fun r ↦ deriv (deriv Ω_printed) r + r⁻¹ * deriv Ω_printed r -
        (β * r) ^ 2 * Ω_printed r) (𝓝[≠] 0) (𝓝 (-(β ^ 2 * Ω0))) ∧
      Tendsto (fun r ↦ deriv (deriv Ω_printed) r + r⁻¹ * deriv Ω_printed r +
        (β * r) ^ 2 * Ω_printed r) (𝓝[≠] 0) (𝓝 (-(β ^ 2 * Ω0)))) := by
  dsimp only
  let Ωp : ℝ → ℝ := fun r ↦ Ω0 - (1 / 4 : ℝ) * β ^ 2 * Ω0 * r ^ 2
  have hd : deriv Ωp = fun r ↦ -(1 / 2 : ℝ) * β ^ 2 * Ω0 * r := deriv_printed_core_omega Ω0 β
  have hdd : ∀ r : ℝ, deriv (deriv Ωp) r = -(1 / 2 : ℝ) * β ^ 2 * Ω0 := fun r ↦ by
    rw [hd]
    exact ((hasDerivAt_id r).const_mul (-(1 / 2 : ℝ) * β ^ 2 * Ω0)).deriv.trans (by ring)
  have hsub : ∀ {r : ℝ}, r ≠ 0 → deriv (deriv Ωp) r + r⁻¹ * deriv Ωp r - (β * r) ^ 2 * Ωp r =
      -(β ^ 2 * Ω0) - β ^ 2 * Ω0 * r ^ 2 + (1 / 4 : ℝ) * β ^ 4 * Ω0 * r ^ 4 := by
    intro r hr
    rw [hdd r, hd]
    field_simp [hr]
    ring
  have hadd : ∀ {r : ℝ}, r ≠ 0 → deriv (deriv Ωp) r + r⁻¹ * deriv Ωp r + (β * r) ^ 2 * Ωp r =
      -(β ^ 2 * Ω0) + β ^ 2 * Ω0 * r ^ 2 - (1 / 4 : ℝ) * β ^ 4 * Ω0 * r ^ 4 := by
    intro r hr
    rw [hdd r, hd]
    field_simp [hr]
    ring
  refine ⟨hsub, hadd, fun hβ hΩ0 ↦ ?_⟩
  have hne : -(β ^ 2 * Ω0) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hβ) hΩ0)
  have hlim1 : Tendsto (fun r : ℝ ↦ -(β ^ 2 * Ω0) - β ^ 2 * Ω0 * r ^ 2 +
      (1 / 4 : ℝ) * β ^ 4 * Ω0 * r ^ 4) (𝓝[≠] 0) (𝓝 (-(β ^ 2 * Ω0))) := by
    have hc : Continuous (fun r : ℝ ↦ -(β ^ 2 * Ω0) - β ^ 2 * Ω0 * r ^ 2 +
        (1 / 4 : ℝ) * β ^ 4 * Ω0 * r ^ 4) := by continuity
    exact (hc.tendsto' 0 _ (by ring)).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun r : ℝ ↦ -(β ^ 2 * Ω0) + β ^ 2 * Ω0 * r ^ 2 -
      (1 / 4 : ℝ) * β ^ 4 * Ω0 * r ^ 4) (𝓝[≠] 0) (𝓝 (-(β ^ 2 * Ω0))) := by
    have hc : Continuous (fun r : ℝ ↦ -(β ^ 2 * Ω0) + β ^ 2 * Ω0 * r ^ 2 -
        (1 / 4 : ℝ) * β ^ 4 * Ω0 * r ^ 4) := by continuity
    exact (hc.tendsto' 0 _ (by ring)).mono_left nhdsWithin_le_nhds
  exact ⟨hne,
    hlim1.congr' ((eventually_mem_nhdsWithin).mono fun r (hr : r ≠ 0) ↦ (hsub hr).symm),
    hlim2.congr' ((eventually_mem_nhdsWithin).mono fun r (hr : r ≠ 0) ↦ (hadd hr).symm)⟩

/-- Counterexample refuting the temporal dominance condition `M² = Ω_∞² - W̃_∞² > 0` for the
Branch C asymptotic Bessel tail: whenever `C ≠ 0`, `0 < M`, `0 < r`, and
`M² = Ω_∞² - W̃_∞²`, `branchCBesselC1 C M` fails the exact asymptotic Branch C ODE with non-zero
residual `2 M² branchCBesselC1 C M r ≠ 0`. -/
theorem helical_branchC_temporal_dominance_bessel_fails
    (C Ω_inf W_inf : ℝ) {M r : ℝ} (hC : C ≠ 0) (hM : 0 < M)
    (hM_sq : M ^ 2 = Ω_inf ^ 2 - W_inf ^ 2) (hr : 0 < r) :
    deriv (deriv (branchCBesselC1 C M)) r + r⁻¹ * deriv (branchCBesselC1 C M) r -
        (r ^ 2)⁻¹ * branchCBesselC1 C M r +
        (Ω_inf ^ 2 - W_inf ^ 2) * branchCBesselC1 C M r =
      2 * M ^ 2 * branchCBesselC1 C M r ∧
    deriv (deriv (branchCBesselC1 C M)) r + r⁻¹ * deriv (branchCBesselC1 C M) r -
        (r ^ 2)⁻¹ * branchCBesselC1 C M r +
        (Ω_inf ^ 2 - W_inf ^ 2) * branchCBesselC1 C M r ≠ 0 := by
  have hode := branchCBesselC1_ode C hM hr
  have heq : deriv (deriv (branchCBesselC1 C M)) r + r⁻¹ * deriv (branchCBesselC1 C M) r -
      (r ^ 2)⁻¹ * branchCBesselC1 C M r + (Ω_inf ^ 2 - W_inf ^ 2) * branchCBesselC1 C M r =
      2 * M ^ 2 * branchCBesselC1 C M r := by
    rw [← hM_sq]
    linarith
  have hk : Real.besselK 1 (M * r) ≠ 0 := (Real.besselK_pos 1 (mul_pos hM hr)).ne'
  have hne : 2 * M ^ 2 * branchCBesselC1 C M r ≠ 0 := by
    rw [branchCBesselC1_apply]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hM.ne')) (mul_ne_zero hC hk)
  exact ⟨heq, heq ▸ hne⟩

/-! ### Section 3: Non-constancy of `Q = R_V² θ̇_V` on `SU(3)` Branch B -/

/-- Counterexample refuting `Q = R_V² θ̇_V = const` on `SU(3)` Branch B: using
`isYangMillsSolution_su3BranchB_elliptic` with `A = 1`, `θ_V = id`, `c₀ = -1`, `Γ = -1/√3`, and
`θ_U = 0`, the resulting `su3PolarAnsatz` is an exact global Yang-Mills solution on `ℝ⁴`, yet
`R_V(0)² θ̇_V(0) = 1` whereas `R_V(T/4)² θ̇_V(T/4) = 0 ≠ 1`. -/
theorem su3BranchB_exists_ymSolution_nonconst_charge :
    let c0 : ℝ → ℝ := fun _ ↦ -1
    let Γ : ℝ → ℝ := fun _ ↦ -(1 / Real.sqrt 3)
    let R_V : ℝ → ℝ := ellipticWaveProfile 1 1
    let θ_V : ℝ → ℝ := id
    let θ_U : ℝ → ℝ := 0
    let K1 : ℝ → ℝ := fun t ↦ (1 / 2) * ellipticWaveProfile 1 1 t
    let K2 : ℝ → ℝ := fun t ↦ (Real.sqrt 3 / 2) * ellipticWaveProfile 1 1 t
    let t1 : ℝ := ellipticWavePeriod 1 1 / 4
    IsYangMillsSolution (su3PolarAnsatz c0 Γ R_V θ_V 0 θ_U K1 K2) ∧
      R_V 0 ^ 2 * deriv θ_V 0 = 1 ∧
      R_V t1 ^ 2 * deriv θ_V t1 = 0 ∧
      R_V t1 ^ 2 * deriv θ_V t1 ≠ R_V 0 ^ 2 * deriv θ_V 0 := by
  dsimp only
  have hlock : ∀ t : ℝ, su3TildeCV (fun _ ↦ -1) (fun _ ↦ -(1 / Real.sqrt 3)) t =
      -deriv (id : ℝ → ℝ) t := fun t ↦ by
    rw [su3TildeCV_apply, deriv_id t]
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hs3]
    ring
  have hYM := isYangMillsSolution_su3BranchB_elliptic (fun _ ↦ -1)
    (fun _ ↦ -(1 / Real.sqrt 3)) id 0 1 differentiable_id hlock
  have hQ0 : ellipticWaveProfile 1 1 0 ^ 2 * deriv (id : ℝ → ℝ) 0 = 1 := by
    rw [ellipticWaveProfile_zero, deriv_id]
    norm_num
  have hQ1 : ellipticWaveProfile 1 1 (ellipticWavePeriod 1 1 / 4) ^ 2 *
      deriv (id : ℝ → ℝ) (ellipticWavePeriod 1 1 / 4) = 0 := by
    rw [ellipticWaveProfile_quarterPeriod zero_lt_one one_ne_zero]
    norm_num
  refine ⟨hYM, hQ0, hQ1, ?_⟩
  rw [hQ0, hQ1]
  norm_num

/-! ### Section 4: `SU(3)` Branch D omitted `[A_x, A_y]` coupling and SM sign flip -/

/-- Counterexample refuting the omission of `[A_x, A_y]` I-spin commutator terms
`+(1/4) R_U² R_V`, `+(1/4) R_V² R_U`, and `+(1/8) R_V² R_U²` in Branch D: the constant
configuration `c₀ = 0`, `Γ = 0`, `R_V = 1`, `θ_V = 0`, `R_U = 1`, `θ_U = 0`, `K₁ = 0`, `K₂ = 0`
satisfies Cartan locking and all four printed Branch D ODEs globally on `ℝ`, yet
`ymCurrent A 1 0 ≠ 0` (hence `¬ IsYangMillsSolution A`) and
`ymEnergyMomentum A 0 0 0 = 1 / 8 ≠ 0`. -/
theorem su3BranchD_printed_odes_counterexample :
    let c0 : ℝ → ℝ := 0; let Γ : ℝ → ℝ := 0
    let R_V : ℝ → ℝ := fun _ ↦ 1; let θ_V : ℝ → ℝ := 0
    let R_U : ℝ → ℝ := fun _ ↦ 1; let θ_U : ℝ → ℝ := 0
    let K1 : ℝ → ℝ := 0; let K2 : ℝ → ℝ := 0
    let A := su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2
    (∀ t : ℝ,
      c0 t = -(deriv θ_V t - deriv θ_U t) ∧
      Γ t = -(1 / Real.sqrt 3) * (deriv θ_V t + deriv θ_U t) ∧
      deriv (deriv R_V) t + su3TildeKV K1 K2 t ^ 2 * R_V t = 0 ∧
      deriv (deriv R_U) t + su3TildeKU K1 K2 t ^ 2 * R_U t = 0 ∧
      deriv (deriv K1) t + (1 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t -
        (1 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0 ∧
      deriv (deriv K2) t + (Real.sqrt 3 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t +
        (Real.sqrt 3 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0) ∧
    ymCurrent A 1 0 ≠ 0 ∧ ¬ IsYangMillsSolution A ∧
    ymEnergyMomentum A 0 0 0 = 1 / 8 ∧ ymEnergyMomentum A 0 0 0 ≠ 0 := by
  dsimp only
  let R1 : ℝ → ℝ := fun _ ↦ 1
  let A := su3PolarAnsatz 0 0 R1 0 R1 0 0 0
  have hdR1 : deriv R1 = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ (1 : ℝ)
  have hddR1 : ∀ t : ℝ, deriv (deriv R1) t = 0 := fun t ↦ by
    rw [hdR1]
    exact deriv_const t (0 : ℝ)
  have hodes : ∀ t : ℝ, (0 : ℝ → ℝ) t = -(deriv (0 : ℝ → ℝ) t - deriv (0 : ℝ → ℝ) t) ∧
      (0 : ℝ → ℝ) t = -(1 / Real.sqrt 3) * (deriv (0 : ℝ → ℝ) t + deriv (0 : ℝ → ℝ) t) ∧
      deriv (deriv R1) t + su3TildeKV 0 0 t ^ 2 * R1 t = 0 ∧
      deriv (deriv R1) t + su3TildeKU 0 0 t ^ 2 * R1 t = 0 ∧
      deriv (deriv (0 : ℝ → ℝ)) t + (1 / 2) * R1 t ^ 2 * su3TildeKV 0 0 t -
        (1 / 2) * R1 t ^ 2 * su3TildeKU 0 0 t = 0 ∧
      deriv (deriv (0 : ℝ → ℝ)) t + (Real.sqrt 3 / 2) * R1 t ^ 2 * su3TildeKV 0 0 t +
        (Real.sqrt 3 / 2) * R1 t ^ 2 * su3TildeKU 0 0 t = 0 := fun t ↦ by
    rw [hddR1 t, su3TildeKV_apply, su3TildeKU_apply]
    simp [R1]
  have hx0 : (0 : Fin 4 → ℝ) 0 = 0 := rfl
  have hcur1 : ymCurrent A 1 0 = -(1 / 4 : ℝ) • su3Gen 3 := by
    rw [ymCurrent_su3PolarAnsatz_one 0 0 R1 0 R1 0 0 0 (differentiable_const 1)
      (by rw [hdR1]; exact differentiableAt_const 0) (differentiable_const 0)
      (fun t ↦ by simp [su3TildeCV_apply])]
    rw [hx0, hddR1 0, su3TildeKV_apply]
    simp [R1]
  have hcur_ne : ymCurrent A 1 0 ≠ 0 := by
    rw [hcur1]
    exact smul_su3Gen_ne_zero (by norm_num) 3
  have hnot : ¬ IsYangMillsSolution A :=
    fun hsol ↦ hcur_ne ((isYangMillsSolution_iff A).mp hsol 0 1)
  have hT00 : ymEnergyMomentum A 0 0 0 = 1 / 8 := by
    rw [ymEnergyMomentum_00_su3PolarAnsatz 0 0 R1 0 R1 0 0 0 (differentiableAt_const 1)
      (differentiableAt_const 0) (differentiableAt_const 1) (differentiableAt_const 0)
      (differentiableAt_const 0) (differentiableAt_const 0)
      (by simp [su3TildeCV_apply]) (by simp [su3TildeCU_apply]), su3BranchDEnergy_apply, hdR1]
    norm_num [R1]
  refine ⟨hodes, hcur_ne, hnot, hT00, ?_⟩
  rw [hT00]
  norm_num

/-- Counterexample refuting the sign-inverted `K₁'', K₂''` equations in the Supplemental Material
derivation of `SU(3)` Branch D: for `c₀ = 0`, `Γ = 0`, `R_V = 1`, `θ_V = 0`, `R_U = 1`, `θ_U = 0`,
`K₁(t) = 2 + (1/2) t²`, `K₂ = 0`, both sign-inverted equations hold at `t = 0`, yet
`ymCurrent A 3 0 ≠ 0` (hence `¬ IsYangMillsSolution A`). -/
theorem su3BranchD_sm_cartan_sign_counterexample :
    let c0 : ℝ → ℝ := 0; let Γ : ℝ → ℝ := 0
    let R_V : ℝ → ℝ := fun _ ↦ 1; let θ_V : ℝ → ℝ := 0
    let R_U : ℝ → ℝ := fun _ ↦ 1; let θ_U : ℝ → ℝ := 0
    let K1 : ℝ → ℝ := fun t ↦ 2 + (1 / 2 : ℝ) * t ^ 2; let K2 : ℝ → ℝ := 0
    let A := su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2
    (deriv (deriv K1) 0 - (1 / 2) * R_V 0 ^ 2 * su3TildeKV K1 K2 0 +
        (1 / 2) * R_U 0 ^ 2 * su3TildeKU K1 K2 0 = 0 ∧
      deriv (deriv K2) 0 - (Real.sqrt 3 / 2) * R_V 0 ^ 2 * su3TildeKV K1 K2 0 -
        (Real.sqrt 3 / 2) * R_U 0 ^ 2 * su3TildeKU K1 K2 0 = 0) ∧
    ymCurrent A 3 0 ≠ 0 ∧ ¬ IsYangMillsSolution A := by
  dsimp only
  let R1 : ℝ → ℝ := fun _ ↦ 1
  let K1 : ℝ → ℝ := fun t ↦ 2 + (1 / 2 : ℝ) * t ^ 2
  let A := su3PolarAnsatz 0 0 R1 0 R1 0 K1 0
  have hdK1 : deriv K1 = fun t ↦ t := deriv_two_add_half_sq
  have hddK1 : deriv (deriv K1) 0 = 1 := by rw [hdK1]; exact deriv_id 0
  have hKV : su3TildeKV K1 0 0 = 1 := by rw [su3TildeKV_apply]; norm_num [K1]
  have hKU : su3TildeKU K1 0 0 = -1 := by rw [su3TildeKU_apply]; norm_num [K1]
  have hsm1 : deriv (deriv K1) 0 - (1 / 2) * R1 0 ^ 2 * su3TildeKV K1 0 0 +
      (1 / 2) * R1 0 ^ 2 * su3TildeKU K1 0 0 = 0 := by
    rw [hddK1, hKV, hKU]
    norm_num [R1]
  have hsm2 : deriv (deriv (0 : ℝ → ℝ)) 0 -
      (Real.sqrt 3 / 2) * R1 0 ^ 2 * su3TildeKV K1 0 0 -
      (Real.sqrt 3 / 2) * R1 0 ^ 2 * su3TildeKU K1 0 0 = 0 := by
    rw [hKV, hKU]
    simp [R1]
  have hK1_diff : Differentiable ℝ K1 :=
    (differentiable_const (2 : ℝ)).add ((differentiable_pow 2).const_mul (1 / 2 : ℝ))
  have hK1' : DifferentiableAt ℝ (deriv K1) 0 := by rw [hdK1]; exact differentiableAt_id
  have hcur3 : ymCurrent A 3 0 = (-2 : ℝ) • su3Gen 2 := by
    rw [ymCurrent_su3PolarAnsatz_three 0 0 R1 0 R1 0 K1 0 hK1_diff hK1'
      (differentiable_const 0) (by simp)]
    simp only [Pi.zero_apply, hddK1, hKV, hKU, deriv_zero]
    norm_num [R1]
  have hcur_ne : ymCurrent A 3 0 ≠ 0 := by
    rw [hcur3]
    exact smul_su3Gen_ne_zero (by norm_num) 2
  have hnot : ¬ IsYangMillsSolution A :=
    fun hsol ↦ hcur_ne ((isYangMillsSolution_iff A).mp hsol 0 3)
  exact ⟨⟨hsm1, hsm2⟩, hcur_ne, hnot⟩

/-! ### Section 5: Spin-magnetic period average and `2 × 2` flux-tube fluctuation block -/

/-- Counterexample refuting `⟨Ṙ_V⟩ = 0 ⟹ ⟨S_{tx}^{ab}⟩ = 0` when `θ_V` is non-constant: for
the positive smooth `2π`-periodic amplitude `R_V(t) = 2 + cos t` and periodic phase
`θ_V(t) = sin t`, `∫₀^{2π} Ṙ_V(t) dt = 0`, yet for every `g > 0`,
`∫₀^{2π} (-g Ṙ_V(t) sin(θ_V(t))) dt > 0` (hence `≠ 0`). -/
theorem su3_spinMagnetic_periodAvg_nonzero_of_varying_theta :
    let R_V : ℝ → ℝ := fun t ↦ 2 + Real.cos t
    let θ_V : ℝ → ℝ := fun t ↦ Real.sin t
    (∀ t : ℝ, 0 < R_V t) ∧
    Function.Periodic R_V (2 * Real.pi) ∧
    Function.Periodic θ_V (2 * Real.pi) ∧
    (∫ t in (0 : ℝ)..2 * Real.pi, deriv R_V t = 0) ∧
    (∀ {g : ℝ}, 0 < g →
      0 < ∫ t in (0 : ℝ)..2 * Real.pi, (-g * deriv R_V t * Real.sin (θ_V t)) ∧
      (∫ t in (0 : ℝ)..2 * Real.pi, (-g * deriv R_V t * Real.sin (θ_V t))) ≠ 0) := by
  dsimp only
  have hpos : ∀ t : ℝ, 0 < 2 + Real.cos t := fun t ↦ by linarith [Real.neg_one_le_cos t]
  have hperR : Function.Periodic (fun t : ℝ ↦ 2 + Real.cos t) (2 * Real.pi) := fun t ↦ by
    simp [Real.cos_add_two_pi]
  have hperT : Function.Periodic Real.sin (2 * Real.pi) := fun t ↦ Real.sin_add_two_pi t
  have hdR : deriv (fun t : ℝ ↦ 2 + Real.cos t) = fun t ↦ -Real.sin t := deriv_two_add_cos
  have hint0 : ∫ t in (0 : ℝ)..2 * Real.pi, deriv (fun s ↦ 2 + Real.cos s) t = 0 := by
    have hint : IntervalIntegrable (deriv (fun s : ℝ ↦ 2 + Real.cos s))
        MeasureTheory.volume 0 (2 * Real.pi) := by
      rw [hdR]
      exact Real.continuous_sin.neg.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ by
        rw [hdR]
        exact ((hasDerivAt_const t (2 : ℝ)).add (Real.hasDerivAt_cos t)).congr_deriv (by ring))
      hint]
    simp
  refine ⟨hpos, hperR, hperT, hint0, fun {g} hg ↦ ?_⟩
  have hfun : (fun t : ℝ ↦ -g * deriv (fun s ↦ 2 + Real.cos s) t * Real.sin (Real.sin t)) =
      fun t ↦ g * (Real.sin t * Real.sin (Real.sin t)) := by
    ext t
    rw [hdR]
    ring
  rw [hfun]
  have hcont : Continuous (fun t : ℝ ↦ g * (Real.sin t * Real.sin (Real.sin t))) :=
    continuous_const.mul (Real.continuous_sin.mul (Real.continuous_sin.comp Real.continuous_sin))
  have hnonneg : ∀ t ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
      0 ≤ g * (Real.sin t * Real.sin (Real.sin t)) := fun t _ ↦
    mul_nonneg hg.le (sin_mul_sin_sin_nonneg t)
  have hpi2_mem : Real.pi / 2 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpi2_pos : 0 < g * (Real.sin (Real.pi / 2) * Real.sin (Real.sin (Real.pi / 2))) := by
    rw [Real.sin_pi_div_two, one_mul]
    exact mul_pos hg (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three]))
  have hlt : 0 < ∫ t in (0 : ℝ)..2 * Real.pi, g * (Real.sin t * Real.sin (Real.sin t)) :=
    intervalIntegral.integral_pos Real.two_pi_pos hcont.continuousOn hnonneg
      ⟨Real.pi / 2, hpi2_mem, hpi2_pos⟩
  exact ⟨hlt, hlt.ne'⟩

/-- Transverse `(2,3)` color block `[[0, -2 g d], [2 g d, 0]]` of the cylindrical flux-tube
spin-magnetic coupling matrix `S_{rφ}` parameterized by coupling `g` and `d = (r c₁)'`. -/
def fluxTubeColorBlock (g d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -2 * g * d], ![2 * g * d, 0]]

theorem fluxTubeColorBlock_def (g d : ℝ) :
    fluxTubeColorBlock g d = Matrix.of ![![0, -2 * g * d], ![2 * g * d, 0]] := by
  unfold fluxTubeColorBlock
  rfl

@[simp] theorem fluxTubeColorBlock_apply (g d : ℝ) (i j : Fin 2) :
    fluxTubeColorBlock g d i j = ![![0, -2 * g * d], ![2 * g * d, 0]] i j := by
  rw [fluxTubeColorBlock_def]
  rfl

/-- Characteristic polynomial and absence of real eigenvalues for the `2 × 2` transverse `(2,3)`
color block `M = fluxTubeColorBlock g d`: `det(lam • I - M) = lam² + 4 g² d²`, which is strictly
positive (hence has no real roots and differs from `lam² - 4 g² d²`) whenever `g ≠ 0` and
`d ≠ 0`. -/
theorem fluxTube_color2x2_det_no_real_eigenvalues (g d lam : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := fluxTubeColorBlock g d
    Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M) = lam ^ 2 + 4 * g ^ 2 * d ^ 2 ∧
      (g ≠ 0 → d ≠ 0 →
        0 < Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M) ∧
        Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M) ≠
          lam ^ 2 - 4 * g ^ 2 * d ^ 2) := by
  dsimp only
  have hdet : Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - fluxTubeColorBlock g d) =
      lam ^ 2 + 4 * g ^ 2 * d ^ 2 := by
    rw [Matrix.det_fin_two]
    simp [fluxTubeColorBlock_apply]
    ring
  refine ⟨hdet, fun hg hd ↦ ?_⟩
  rw [hdet]
  have hpos : 0 < 4 * g ^ 2 * d ^ 2 := by positivity
  exact ⟨by linarith [sq_nonneg lam], by linarith⟩

/-- Counterexample to the printed inverse dispersion and amplitude scalings
`m_eff ~ (ω² - k²)^{-1/2}` (`Ring-Method-v4.tex:396`) and `f⁴ ∝ (ω² - k²)⁻¹`
(`Ring-Method-v4.tex:407`). On two concrete global timelike Branch B Yang-Mills waves
`(ω₁, k₁) = (5, 4)` (`A₁ = √3`, `m_eff² = 9`) and `(ω₂, k₂) = (5, 3)` (`A₂ = 2`, `m_eff² = 16`)
sharing the identical first integral `E₀ = (λ_B / 2) A_B⁴ = 1`, the actual effective mass
`√(m_eff²)` and peak fourth power `f(0)⁴ = A_B⁴` scale directly as `√(ω² - k²)` and `ω² - k²`,
and no proportionality constant `C : ℝ` satisfies either printed inverse scaling. -/
theorem branchB_inverse_scaling_counterexample :
    let ω₁ : ℝ := 5; let k₁ : ℝ := 4; let A₁ : ℝ := Real.sqrt 3
    let ω₂ : ℝ := 5; let k₂ : ℝ := 3; let A₂ : ℝ := 2
    let lam₁ : ℝ := 2 / effectiveMassSq ω₁ k₁
    let lam₂ : ℝ := 2 / effectiveMassSq ω₂ k₂
    IsYangMillsSolution (su2WaveBranchBAnsatz ω₁ k₁ A₁) ∧
    IsYangMillsSolution (su2WaveBranchBAnsatz ω₂ k₂ A₂) ∧
    (lam₁ / 2) * A₁ ^ 4 = 1 ∧ (lam₂ / 2) * A₂ ^ 4 = 1 ∧
    effectiveMassSq ω₁ k₁ = 9 ∧ effectiveMassSq ω₂ k₂ = 16 ∧
    ellipticWaveProfile lam₁ A₁ 0 ^ 4 = 9 ∧ ellipticWaveProfile lam₂ A₂ 0 ^ 4 = 16 ∧
    (¬ ∃ C : ℝ,
      Real.sqrt (effectiveMassSq ω₁ k₁) = C * (Real.sqrt (ω₁ ^ 2 - k₁ ^ 2))⁻¹ ∧
      Real.sqrt (effectiveMassSq ω₂ k₂) = C * (Real.sqrt (ω₂ ^ 2 - k₂ ^ 2))⁻¹) ∧
    (¬ ∃ C : ℝ,
      ellipticWaveProfile lam₁ A₁ 0 ^ 4 = C * (ω₁ ^ 2 - k₁ ^ 2)⁻¹ ∧
      ellipticWaveProfile lam₂ A₂ 0 ^ 4 = C * (ω₂ ^ 2 - k₂ ^ 2)⁻¹) := by
  dsimp only
  have hm1 : effectiveMassSq 5 4 = 9 := by rw [effectiveMassSq_apply]; norm_num
  have hm2 : effectiveMassSq 5 3 = 16 := by rw [effectiveMassSq_apply]; norm_num
  have hA1 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 9 := by norm_num
  have hf1 : ellipticWaveProfile (2 / effectiveMassSq 5 4) (Real.sqrt 3) 0 ^ 4 = 9 := by
    rw [ellipticWaveProfile_def]
    simp [TauCeti.Real.jacobiCn_zero, hA1]
  have hf2 : ellipticWaveProfile (2 / effectiveMassSq 5 3) 2 0 ^ 4 = 16 := by
    rw [ellipticWaveProfile_def]
    simp [TauCeti.Real.jacobiCn_zero]
    norm_num
  refine ⟨isYangMillsSolution_su2WaveBranchB (by norm_num) (by norm_num),
    isYangMillsSolution_su2WaveBranchB (by norm_num) (by norm_num),
    ?_, ?_, hm1, hm2, hf1, hf2, ?_, ?_⟩
  · rw [hm1, hA1]; norm_num
  · rw [hm2]; norm_num
  · rintro ⟨C, h1, h2⟩
    rw [hm1] at h1
    rw [hm2] at h2
    have hs9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hs9, hs16] at h1 h2
    linarith
  · rintro ⟨C, h1, h2⟩
    rw [hf1] at h1
    rw [hf2] at h2
    norm_num at h1 h2
    linarith

end Papers.arxiv_2605_06379
