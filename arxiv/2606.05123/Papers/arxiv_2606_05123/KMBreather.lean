module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Coppini, Barbara Prinari, "Novel
   periodic solutions and rogue waves of the defocusing scalar and coupled Ablowitz-Ladik
   systems on a nonzero background", arXiv:2606.05123 (v1), https://arxiv.org/abs/2606.05123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Topology.Algebra.Order.Field
public import Papers.arxiv_2606_05123.Defs

/-!
# Kuznetsov–Ma Breathers, Lattice Regularization, and Critical Limits

This module formalizes the supercritical (`δ > 1`) Kuznetsov–Ma (KM) breather solutions of the
scalar defocusing Ablowitz–Ladik equation on a small plane-wave background (`0 < ρ < 1`), their
compact hyperbolic-trigonometric forms, singular curve and lattice-spacing regularization theory,
concrete parameter verification, and both critical (`δ → 1`) singular and regular limits for
`arXiv:2606.05123v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_05123.kmDelta`, `kmPhi`, `kmSigmaR`, `kmSigmaI`, `kmA11`: supercritical
  hyperbolic breather parameters and second-order Hirota coupling coefficient.
* `Papers.arxiv_2606_05123.kmHirotaG`, `kmHirotaF`, `kmBreatherHirota`,
  `kmBreatherHirotaMinus_eq_kmBreatherHirota`, `scalarHirotaH1_kmHirota`,
  `scalarHirotaH2_kmHirota`, `isDefocusingALAt_kmBreatherHirota`: exact second-order Hirota
  breather, branch-sign invariance, and bilinear verification.
* `Papers.arxiv_2606_05123.kmCompact1`, `kmCompact2`, `kmStationary`,
  `kmBreatherHirota_eq_kmCompact1`, `kmCompact1_eq_kmCompact2`, `isDefocusingALAt_kmCompact2`:
  compact hyperbolic-trigonometric forms and stationary-envelope specialization.
* `Papers.arxiv_2606_05123.kmSingularCurve`, `kmWidthG`, `kmSingularCurve_mem_Ioo`,
  `isDefocusingAL_kmStationary`, `norm_kmStationary_periodic`, `tendsto_norm_kmStationary_atTop`,
  `km_concrete_joint_regularity`: singular curve, width condition, global lattice regularity,
  temporal periodicity, homoclinic asymptotics, and concrete joint parameter witness.
* `Papers.arxiv_2606_05123.criticalK`, `criticalSingularSol`,
  `isDefocusingALAt_criticalSingularSol`, `criticalSingularF_zero_has_singularity`,
  `criticalRegularSol`, `isDefocusingAL_criticalRegularSol`: critical wavenumber and singular and
  regular `δ → 1` limiting solutions.

## Source correspondence

* `paper.tex:583-609`: `kmDelta`, `kmPhi`, `kmSigmaR`, `kmSigmaI`, `kmA11`,
  `kmHirotaG`, `kmHirotaF`, `kmBreatherHirota`, `kmBreatherHirotaMinus_eq_kmBreatherHirota`,
  `isDefocusingALAt_kmBreatherHirota`.
* `paper.tex:610-630`:
  `kmCompactDenom`, `kmCompact1`, `kmCompact2`, `kmStationary`, `kmBreatherHirota_eq_kmCompact1`,
  `kmCompact1_eq_kmCompact2`, `kmCompact2_zero_eq_kmStationary`, `isDefocusingALAt_kmCompact2`.
* `paper.tex:631-660` (`\label{n_t_singular}`, Fig. 3):
  `kmSingularCurve`, `km_singular_eq_zero_iff`, `kmWidthG`, `kmWidthG_eq_sqrt_cosh`,
  `kmSingularCurve_mem_Ioo`, `kmStationaryDenom_ne_zero`, `isDefocusingAL_kmStationary`,
  `norm_kmStationary_periodic`, `tendsto_norm_kmStationary_atTop`,
  `tendsto_norm_kmStationary_atBot`, `km_concrete_joint_regularity`.
* `paper.tex:662-687`: `criticalK`, `criticalSingularSol`, `criticalSingularSol_zero_eq`,
  `isDefocusingALAt_criticalSingularSol`, `criticalSingularF_zero_has_singularity`,
  `criticalSigma`, `criticalRegularSol`, `isDefocusingAL_criticalRegularSol`,
  `criticalRegularSol_zero_eq`.

## Formalization Notes

* In `paper.tex:684`, the regular critical dark soliton is displayed with `+\tilde{\sigma} t`
  inside `\tanh((\tilde{k} n + \tilde{\sigma} t) / 2)`, whereas taking `θ → 0` (`δ → 1⁻`) in the
  regular dark soliton `paper.tex:544` yields `-\tilde{\sigma} t`
  (`criticalRegularSol`). Verified on `0 < ρ < 1` at `k₀ = π / 2` by
  `not_isDefocusingAL_criticalRegularSolPrinted`.
-/

public section

namespace Papers.arxiv_2606_05123

open Complex Filter

/-! ### Supercritical KM hyperbolic parameters and Hirota coefficients -/

/-- Dimensionless dispersion parameter `δ = (√(1 - ρ²) / ρ) sinh(|k| / 2)`. -/
noncomputable def kmDelta (ρ k : ℝ) : ℝ := √(1 - ρ ^ 2) / ρ * Real.sinh (|k| / 2)

@[simp] theorem kmDelta_apply (ρ k : ℝ) :
    kmDelta ρ k = √(1 - ρ ^ 2) / ρ * Real.sinh (|k| / 2) := by rfl

/-- Hyperbolic angle `φ = arsinh √(δ² - 1)` parametrizing `cosh φ = δ` in the KM regime `δ > 1`. -/
noncomputable def kmPhi (ρ k : ℝ) : ℝ := Real.arsinh √(kmDelta ρ k ^ 2 - 1)

@[simp] theorem kmPhi_apply (ρ k : ℝ) : kmPhi ρ k = Real.arsinh √(kmDelta ρ k ^ 2 - 1) := by rfl

/-- Strict positivity `0 < kmPhi ρ k` when `kmDelta ρ k > 1`. -/
theorem kmPhi_pos {ρ k : ℝ} (hδ : 1 < kmDelta ρ k) : 0 < kmPhi ρ k :=
  Real.arsinh_pos_iff.mpr (Real.sqrt_pos.mpr (by nlinarith))

/-- Hyperbolic sine identity `sinh(kmPhi ρ k) = √(kmDelta ρ k² - 1)`. -/
theorem sinh_kmPhi (ρ k : ℝ) : Real.sinh (kmPhi ρ k) = √(kmDelta ρ k ^ 2 - 1) :=
  Real.sinh_arsinh _

/-- Strict positivity `0 < sinh(kmPhi ρ k)` when `kmDelta ρ k > 1`. -/
theorem sinh_kmPhi_pos {ρ k : ℝ} (hδ : 1 < kmDelta ρ k) : 0 < Real.sinh (kmPhi ρ k) := by
  rw [sinh_kmPhi]; exact Real.sqrt_pos.mpr (by nlinarith)

/-- Defining hyperbolic cosine relation `cosh(kmPhi ρ k) = kmDelta ρ k` for `kmDelta ρ k > 1`. -/
theorem cosh_kmPhi {ρ k : ℝ} (hδ : 1 < kmDelta ρ k) :
    Real.cosh (kmPhi ρ k) = kmDelta ρ k := by
  rw [kmPhi_apply, Real.cosh_arsinh, Real.sq_sqrt (by nlinarith), add_sub_cancel,
    Real.sqrt_sq (by linarith)]

/-- Logarithmic representation `kmPhi ρ k = log(δ + √(δ² - 1))` for `kmDelta ρ k > 1`. -/
theorem kmPhi_eq_log {ρ k : ℝ} (hδ : 1 < kmDelta ρ k) :
    kmPhi ρ k = Real.log (kmDelta ρ k + √(kmDelta ρ k ^ 2 - 1)) := by
  rw [kmPhi_apply, Real.arsinh, Real.sq_sqrt (by nlinarith), add_sub_cancel,
    Real.sqrt_sq (by linarith), add_comm]

/-- Quadratic dispersion identity `(1 - ρ²) sinh²(k / 2) = ρ² cosh²(kmPhi ρ k)` on `0 < ρ < 1`,
`kmDelta ρ k > 1`. -/
theorem km_dispersion_sq {ρ k : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 1 < kmDelta ρ k) :
    (1 - ρ ^ 2) * Real.sinh (k / 2) ^ 2 = ρ ^ 2 * Real.cosh (kmPhi ρ k) ^ 2 := by
  rw [cosh_kmPhi hδ, kmDelta_apply]
  have hsh : Real.sinh (|k| / 2) ^ 2 = Real.sinh (k / 2) ^ 2 := by
    rw [show |k| / 2 = |k / 2| by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
      ← Real.abs_sinh, sq_abs]
  calc (1 - ρ ^ 2) * Real.sinh (k / 2) ^ 2
      = √(1 - ρ ^ 2) ^ 2 * Real.sinh (|k| / 2) ^ 2 := by rw [Real.sq_sqrt (by nlinarith), hsh]
    _ = ρ ^ 2 * (√(1 - ρ ^ 2) / ρ * Real.sinh (|k| / 2)) ^ 2 := by field_simp [hρ0.ne']

/-- Real group-velocity parameter `σ_r = 2(1 - ρ²) sinh k sin k₀` of the KM breather. -/
noncomputable def kmSigmaR (ρ k₀ k : ℝ) : ℝ := 2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin k₀

@[simp] theorem kmSigmaR_apply (ρ k₀ k : ℝ) :
    kmSigmaR ρ k₀ k = 2 * (1 - ρ ^ 2) * Real.sinh k * Real.sin k₀ := by rfl

/-- Temporal modulation frequency `σ_i = 2 ρ² sinh(2 φ) cos k₀` of the KM breather. -/
noncomputable def kmSigmaI (ρ k₀ k : ℝ) : ℝ := 2 * ρ ^ 2 * Real.sinh (2 * kmPhi ρ k) * Real.cos k₀

@[simp] theorem kmSigmaI_apply (ρ k₀ k : ℝ) :
    kmSigmaI ρ k₀ k = 2 * ρ ^ 2 * Real.sinh (2 * kmPhi ρ k) * Real.cos k₀ := by rfl

/-- Algebraic form `σ_i = 4 ρ² δ √(δ² - 1) cos k₀` in terms of `δ = kmDelta ρ k`. -/
theorem kmSigmaI_eq_delta {ρ k₀ k : ℝ} (hδ : 1 < kmDelta ρ k) :
    kmSigmaI ρ k₀ k = 4 * ρ ^ 2 * kmDelta ρ k * √(kmDelta ρ k ^ 2 - 1) * Real.cos k₀ := by
  rw [kmSigmaI_apply, Real.sinh_two_mul, sinh_kmPhi, cosh_kmPhi hδ]; ring

/-- Second-order Hirota interaction coefficient `a₁₁ = -sinh² φ / cosh²(k / 2)`. -/
noncomputable def kmA11 (ρ k : ℝ) : ℝ := -Real.sinh (kmPhi ρ k) ^ 2 / Real.cosh (k / 2) ^ 2

@[simp] theorem kmA11_apply (ρ k : ℝ) :
    kmA11 ρ k = -Real.sinh (kmPhi ρ k) ^ 2 / Real.cosh (k / 2) ^ 2 := by rfl

/-- Strict negativity `kmA11 ρ k < 0` in the supercritical regime `kmDelta ρ k > 1`. -/
theorem kmA11_neg {ρ k : ℝ} (hδ : 1 < kmDelta ρ k) : kmA11 ρ k < 0 := by
  rw [kmA11_apply, neg_div]
  exact neg_lt_zero.mpr (div_pos (pow_pos (sinh_kmPhi_pos hδ) 2) (pow_pos (Real.cosh_pos _) 2))

/-- Square root identity `√(|kmA11 ρ k|) = sinh(kmPhi ρ k) / cosh(k / 2)` for `kmDelta ρ k > 1`. -/
theorem sqrt_abs_kmA11 {ρ k : ℝ} (hδ : 1 < kmDelta ρ k) :
    √(|kmA11 ρ k|) = Real.sinh (kmPhi ρ k) / Real.cosh (k / 2) := by
  rw [abs_of_neg (kmA11_neg hδ), kmA11_apply, neg_div, neg_neg, ← div_pow,
    Real.sqrt_sq (div_nonneg (sinh_kmPhi_pos hδ).le (Real.cosh_pos _).le)]

/-! ### Exact second-order Hirota KM breather and branch-sign equivalence -/

/-- Numerator `g_n(t)` of the second-order Hirota KM breather (`+` branch). -/
noncomputable def kmHirotaG (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  1 - (ε : ℂ) * (Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) : ℂ) *
      (Complex.exp (I * ((kmSigmaI ρ k₀ k * (t - t₀) : ℝ) : ℂ) + (2 * kmPhi ρ k : ℂ)) +
        Complex.exp (-(I * ((kmSigmaI ρ k₀ k * (t - t₀) : ℝ) : ℂ) + (2 * kmPhi ρ k : ℂ)))) +
    ((kmA11 ρ k * ε ^ 2 * Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * t)) : ℝ) : ℂ)

@[simp] theorem kmHirotaG_apply (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmHirotaG ρ k₀ k t₀ ε n t =
      1 - (ε : ℂ) * (Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) : ℂ) *
          (Complex.exp (I * ((kmSigmaI ρ k₀ k * (t - t₀) : ℝ) : ℂ) + (2 * kmPhi ρ k : ℂ)) +
            Complex.exp (-(I * ((kmSigmaI ρ k₀ k * (t - t₀) : ℝ) : ℂ) + (2 * kmPhi ρ k : ℂ)))) +
        ((kmA11 ρ k * ε ^ 2 * Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * t)) : ℝ) : ℂ) := by
  rfl

/-- Real denominator `f_n(t)` of the second-order Hirota KM breather (`+` branch). -/
noncomputable def kmHirotaF (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  1 + 2 * ε * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) *
      Real.cos (kmSigmaI ρ k₀ k * (t - t₀)) +
    kmA11 ρ k * ε ^ 2 * Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * t))

@[simp] theorem kmHirotaF_apply (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmHirotaF ρ k₀ k t₀ ε n t =
      1 + 2 * ε * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) *
          Real.cos (kmSigmaI ρ k₀ k * (t - t₀)) +
        kmA11 ρ k * ε ^ 2 * Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * t)) := by rfl

/-- Second-order Hirota Kuznetsov–Ma breather `q_n(t) = planeWaveAL ρ k₀ n t * g_n(t) / f_n(t)`. -/
noncomputable def kmBreatherHirota (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  scalarHirotaAnsatz ρ k₀ (kmHirotaG ρ k₀ k t₀ ε) (kmHirotaF ρ k₀ k t₀ ε) n t

@[simp] theorem kmBreatherHirota_apply (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmBreatherHirota ρ k₀ k t₀ ε n t =
      scalarHirotaAnsatz ρ k₀ (kmHirotaG ρ k₀ k t₀ ε) (kmHirotaF ρ k₀ k t₀ ε) n t := by rfl

/-- Opposite-sign branch numerator `g_n⁻(t)` built from `σ_i⁻ = -σ_i` and `α⁻ = -e^{-2 φ}`. -/
noncomputable def kmHirotaGMinus (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  1 - (ε : ℂ) * (Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) : ℂ) *
      (Complex.exp (I * ((-kmSigmaI ρ k₀ k * (t - t₀) : ℝ) : ℂ) - (2 * kmPhi ρ k : ℂ)) +
        Complex.exp (-(I * ((-kmSigmaI ρ k₀ k * (t - t₀) : ℝ) : ℂ) - (2 * kmPhi ρ k : ℂ)))) +
    ((kmA11 ρ k * ε ^ 2 * Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * t)) : ℝ) : ℂ)

@[simp] theorem kmHirotaGMinus_apply (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmHirotaGMinus ρ k₀ k t₀ ε n t =
      1 - (ε : ℂ) * (Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) : ℂ) *
          (Complex.exp (I * ((-kmSigmaI ρ k₀ k * (t - t₀) : ℝ) : ℂ) - (2 * kmPhi ρ k : ℂ)) +
            Complex.exp (-(I * ((-kmSigmaI ρ k₀ k * (t - t₀) : ℝ) : ℂ) - (2 * kmPhi ρ k : ℂ)))) +
        ((kmA11 ρ k * ε ^ 2 * Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * t)) : ℝ) : ℂ) := by
  rfl

/-- Opposite-sign branch denominator `f_n⁻(t)` built from `σ_i⁻ = -σ_i`. -/
noncomputable def kmHirotaFMinus (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  1 + 2 * ε * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) *
      Real.cos (-kmSigmaI ρ k₀ k * (t - t₀)) +
    kmA11 ρ k * ε ^ 2 * Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * t))

@[simp] theorem kmHirotaFMinus_apply (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmHirotaFMinus ρ k₀ k t₀ ε n t =
      1 + 2 * ε * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) *
          Real.cos (-kmSigmaI ρ k₀ k * (t - t₀)) +
        kmA11 ρ k * ε ^ 2 * Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * t)) := by rfl

/-- Opposite-sign branch Hirota KM breather `q_n⁻(t)`. -/
noncomputable def kmBreatherHirotaMinus (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  scalarHirotaAnsatz ρ k₀ (kmHirotaGMinus ρ k₀ k t₀ ε) (kmHirotaFMinus ρ k₀ k t₀ ε) n t

@[simp] theorem kmBreatherHirotaMinus_apply (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmBreatherHirotaMinus ρ k₀ k t₀ ε n t =
      scalarHirotaAnsatz ρ k₀ (kmHirotaGMinus ρ k₀ k t₀ ε) (kmHirotaFMinus ρ k₀ k t₀ ε) n t := by
  rfl

/-- Exact equality `g_n⁻ = g_n` between the `-` and `+` Hirota sign branches. -/
theorem kmHirotaGMinus_eq_kmHirotaG (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmHirotaGMinus ρ k₀ k t₀ ε n t = kmHirotaG ρ k₀ k t₀ ε n t := by
  simp only [kmHirotaGMinus_apply, kmHirotaG_apply]
  have h2 : -(I * ((-kmSigmaI ρ k₀ k * (t - t₀) : ℝ) : ℂ) - 2 * (kmPhi ρ k : ℂ)) =
      I * ((kmSigmaI ρ k₀ k * (t - t₀) : ℝ) : ℂ) + 2 * (kmPhi ρ k : ℂ) := by push_cast; ring
  have h1 : I * ((-kmSigmaI ρ k₀ k * (t - t₀) : ℝ) : ℂ) - 2 * (kmPhi ρ k : ℂ) =
      -(I * ((kmSigmaI ρ k₀ k * (t - t₀) : ℝ) : ℂ) + 2 * (kmPhi ρ k : ℂ)) := by push_cast; ring
  rw [h2, h1, add_comm (Complex.exp _) (Complex.exp _)]

/-- Exact equality `f_n⁻ = f_n` between the `-` and `+` Hirota sign branches. -/
theorem kmHirotaFMinus_eq_kmHirotaF (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmHirotaFMinus ρ k₀ k t₀ ε n t = kmHirotaF ρ k₀ k t₀ ε n t := by
  simp only [kmHirotaFMinus_apply, kmHirotaF_apply, neg_mul, Real.cos_neg]

/-- Branch-sign invariance `q_n⁻(t) = q_n⁺(t)` of the second-order Hirota KM breather. -/
theorem kmBreatherHirotaMinus_eq_kmBreatherHirota (ρ k₀ k t₀ ε : ℝ) :
    kmBreatherHirotaMinus ρ k₀ k t₀ ε = kmBreatherHirota ρ k₀ k t₀ ε := by
  ext n t
  simp only [kmBreatherHirotaMinus_apply, kmBreatherHirota_apply, scalarHirotaAnsatz_apply,
    kmHirotaGMinus_eq_kmHirotaG, kmHirotaFMinus_eq_kmHirotaF]

-- Private complex-exponential, shift, derivative, and ring helpers.
private lemma exp_two_mul_eq_sq (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by
  rw [two_mul, Real.exp_add, sq]

private lemma exp_I_mul_ofReal (x : ℝ) :
    Complex.exp (I * (x : ℂ)) = (Real.cos x : ℂ) + I * (Real.sin x : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm _ I]

private lemma exp_neg_I_mul_ofReal (x : ℝ) :
    Complex.exp (-I * (x : ℂ)) = (Real.cos x : ℂ) - I * (Real.sin x : ℂ) := by
  have h : -I * (x : ℂ) = ((-x : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma cos_sub_two_I_mul (θ φ : ℝ) :
    Complex.cos ((θ : ℂ) - 2 * I * (φ : ℂ)) =
      ((Real.cos θ * Real.cosh (2 * φ) : ℝ) : ℂ) +
        I * ((Real.sin θ * Real.sinh (2 * φ) : ℝ) : ℂ) := by
  have harg : (θ : ℂ) - 2 * I * (φ : ℂ) = (θ : ℂ) + ((-2 * φ : ℝ) : ℂ) * I := by push_cast; ring
  rw [harg, Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    show (-2 * φ : ℝ) = -(2 * φ) by ring, Real.cosh_neg, Real.sinh_neg]
  push_cast; ring

private lemma kmHirotaG_eq_re_add_im (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) :
    kmHirotaG ρ k₀ k t₀ ε n t =
      ((1 - 2 * ε * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) *
          Real.cosh (2 * kmPhi ρ k) * Real.cos (kmSigmaI ρ k₀ k * (t - t₀)) +
        kmA11 ρ k * ε ^ 2 * Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * t)) : ℝ) : ℂ) +
      I * ((-2 * ε * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) *
        Real.sinh (2 * kmPhi ρ k) * Real.sin (kmSigmaI ρ k₀ k * (t - t₀)) : ℝ) : ℂ) := by
  rw [kmHirotaG_apply]
  set θ := kmSigmaI ρ k₀ k * (t - t₀)
  set ψ := 2 * kmPhi ρ k
  have h2 : -(I * (θ : ℂ) + 2 * (kmPhi ρ k : ℂ)) =
      ((-ψ : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * I := by simp only [ψ]; push_cast; ring
  have h1 : I * (θ : ℂ) + 2 * (kmPhi ρ k : ℂ) = (ψ : ℂ) + (θ : ℂ) * I := by
    simp only [ψ]; push_cast; ring
  rw [h2, h1, Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  have hc : (Real.exp ψ : ℂ) + (Real.exp (-ψ) : ℂ) = 2 * (Real.cosh ψ : ℂ) := by
    exact_mod_cast (by linarith [Real.cosh_eq ψ] : Real.exp ψ + Real.exp (-ψ) = 2 * Real.cosh ψ)
  have hs : (Real.exp ψ : ℂ) - (Real.exp (-ψ) : ℂ) = 2 * (Real.sinh ψ : ℂ) := by
    exact_mod_cast (by linarith [Real.sinh_eq ψ] : Real.exp ψ - Real.exp (-ψ) = 2 * Real.sinh ψ)
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination
    (-(ε : ℂ) * (Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) : ℂ) * (Real.cos θ : ℂ)) * hc +
    (-(ε : ℂ) * (Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) : ℂ) * I * (Real.sin θ : ℂ)) * hs

private lemma norm_sq_ofReal_add_I_mul_ofReal (x y : ℝ) :
    ‖(x : ℂ) + I * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]

private lemma hasDerivAt_exp_sub_mul (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a - b * s)) (-b * Real.exp (a - b * t)) t := by
  simpa [mul_comm] using (((hasDerivAt_id t).const_mul b).const_sub a).exp

private lemma hasDerivAt_kmHirotaF (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (kmHirotaF ρ k₀ k t₀ ε n)
      (2 * ε * (-kmSigmaR ρ k₀ k * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t)) *
          Real.cos (kmSigmaI ρ k₀ k * (t - t₀)) +
        2 * ε * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) *
          (-Real.sin (kmSigmaI ρ k₀ k * (t - t₀)) * kmSigmaI ρ k₀ k) +
        kmA11 ρ k * ε ^ 2 *
          (-(2 * kmSigmaR ρ k₀ k) * Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * t)))) t := by
  have he1 := hasDerivAt_exp_sub_mul (k * (n : ℝ)) (kmSigmaR ρ k₀ k) t
  have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * s)))
      (-(2 * kmSigmaR ρ k₀ k) * Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * t))) t := by
    simpa [mul_sub, mul_assoc] using
      hasDerivAt_exp_sub_mul (2 * (k * (n : ℝ))) (2 * kmSigmaR ρ k₀ k) t
  have hlin : HasDerivAt (fun s : ℝ ↦ kmSigmaI ρ k₀ k * (s - t₀)) (kmSigmaI ρ k₀ k) t := by
    simpa [mul_one] using ((hasDerivAt_id t).sub_const t₀).const_mul (kmSigmaI ρ k₀ k)
  refine ((((hasDerivAt_const t (1 : ℝ)).add ((he1.const_mul (2 * ε)).mul hlin.cos)).add
    (he2.const_mul (kmA11 ρ k * ε ^ 2))).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp only [kmHirotaF_apply, Pi.add_apply, Pi.mul_apply])

private lemma hasDerivAt_kmHirotaG (ρ k₀ k t₀ ε : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (kmHirotaG ρ k₀ k t₀ ε n)
      (((-2 * ε * (-kmSigmaR ρ k₀ k * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t)) *
            Real.cosh (2 * kmPhi ρ k) * Real.cos (kmSigmaI ρ k₀ k * (t - t₀)) -
          2 * ε * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) * Real.cosh (2 * kmPhi ρ k) *
            (-Real.sin (kmSigmaI ρ k₀ k * (t - t₀)) * kmSigmaI ρ k₀ k) +
          kmA11 ρ k * ε ^ 2 *
            (-(2 * kmSigmaR ρ k₀ k) *
              Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * t))) : ℝ) : ℂ) +
        I * ((-2 * ε * (-kmSigmaR ρ k₀ k * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t)) *
              Real.sinh (2 * kmPhi ρ k) * Real.sin (kmSigmaI ρ k₀ k * (t - t₀)) -
            2 * ε * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) * Real.sinh (2 * kmPhi ρ k) *
              (Real.cos (kmSigmaI ρ k₀ k * (t - t₀)) * kmSigmaI ρ k₀ k) : ℝ) : ℂ)) t := by
  have he1 := hasDerivAt_exp_sub_mul (k * (n : ℝ)) (kmSigmaR ρ k₀ k) t
  have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * s)))
      (-(2 * kmSigmaR ρ k₀ k) * Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * t))) t := by
    simpa [mul_sub, mul_assoc] using
      hasDerivAt_exp_sub_mul (2 * (k * (n : ℝ))) (2 * kmSigmaR ρ k₀ k) t
  have hlin : HasDerivAt (fun s : ℝ ↦ kmSigmaI ρ k₀ k * (s - t₀)) (kmSigmaI ρ k₀ k) t := by
    simpa [mul_one] using ((hasDerivAt_id t).sub_const t₀).const_mul (kmSigmaI ρ k₀ k)
  have hre : HasDerivAt
      (fun s : ℝ ↦ 1 - 2 * ε * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * s) *
          Real.cosh (2 * kmPhi ρ k) * Real.cos (kmSigmaI ρ k₀ k * (s - t₀)) +
        kmA11 ρ k * ε ^ 2 * Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * s)))
      (-2 * ε * (-kmSigmaR ρ k₀ k * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t)) *
          Real.cosh (2 * kmPhi ρ k) * Real.cos (kmSigmaI ρ k₀ k * (t - t₀)) -
        2 * ε * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) * Real.cosh (2 * kmPhi ρ k) *
          (-Real.sin (kmSigmaI ρ k₀ k * (t - t₀)) * kmSigmaI ρ k₀ k) +
        kmA11 ρ k * ε ^ 2 *
          (-(2 * kmSigmaR ρ k₀ k) * Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * t)))) t := by
    have h1 := ((he1.const_mul (2 * ε)).mul_const (Real.cosh (2 * kmPhi ρ k))).mul hlin.cos
    exact (((hasDerivAt_const t (1 : ℝ)).sub h1).add
      (he2.const_mul (kmA11 ρ k * ε ^ 2))).congr_deriv (by ring)
  have him : HasDerivAt
      (fun s : ℝ ↦ -2 * ε * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * s) *
        Real.sinh (2 * kmPhi ρ k) * Real.sin (kmSigmaI ρ k₀ k * (s - t₀)))
      (-2 * ε * (-kmSigmaR ρ k₀ k * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t)) *
          Real.sinh (2 * kmPhi ρ k) * Real.sin (kmSigmaI ρ k₀ k * (t - t₀)) -
        2 * ε * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) * Real.sinh (2 * kmPhi ρ k) *
          (Real.cos (kmSigmaI ρ k₀ k * (t - t₀)) * kmSigmaI ρ k₀ k)) t := by
    have h1 := ((he1.const_mul (-2 * ε)).mul_const (Real.sinh (2 * kmPhi ρ k))).mul hlin.sin
    exact h1.congr_deriv (by ring)
  exact (hre.ofReal_comp.add (him.ofReal_comp.const_mul I)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      simp only [Pi.add_apply]; exact kmHirotaG_eq_re_add_im ρ k₀ k t₀ ε n s)

private lemma exp_km_shift_pos (k σr : ℝ) (n : ℤ) (t : ℝ) :
    Real.exp (k * ((n + 1 : ℤ) : ℝ) - σr * t) =
      Real.exp (k * (n : ℝ) - σr * t) * (Real.cosh (k / 2) + Real.sinh (k / 2)) ^ 2 := by
  have hk : k * ((n + 1 : ℤ) : ℝ) - σr * t = (k * (n : ℝ) - σr * t) + 2 * (k / 2) := by
    push_cast; ring
  rw [hk, Real.exp_add, exp_two_mul_eq_sq, Real.cosh_add_sinh]

private lemma exp_km_shift_neg (k σr : ℝ) (n : ℤ) (t : ℝ) :
    Real.exp (k * ((n - 1 : ℤ) : ℝ) - σr * t) =
      Real.exp (k * (n : ℝ) - σr * t) * (Real.cosh (k / 2) - Real.sinh (k / 2)) ^ 2 := by
  have hk : k * ((n - 1 : ℤ) : ℝ) - σr * t = (k * (n : ℝ) - σr * t) + 2 * (-(k / 2)) := by
    push_cast; ring
  rw [hk, Real.exp_add, exp_two_mul_eq_sq, Real.cosh_sub_sinh]

private lemma km_h1_abstract {ρ ε E ep em c2φ s2φ cθ sθ ck₀ sk₀ sr si a : ℝ}
    (h_ep : ep * em = 1)
    (h_sr : sr = (1 - ρ ^ 2) * (ep - em) * sk₀)
    (h_3 : s2φ * si = (1 - ρ ^ 2) * (ep + em - 2) * (c2φ - 1) * ck₀)
    (h_4 : a * (1 - ρ ^ 2) * (ep ^ 2 + em ^ 2 - 2) * ck₀ + 2 * s2φ * si = 0)
    (h_5 : (c2φ + 1) * si = (1 - ρ ^ 2) * (ep + em - 2) * s2φ * ck₀)
    (hθ : sθ ^ 2 + cθ ^ 2 = 1) :
    let f0 : ℂ := ((1 + 2 * ε * E * cθ + a * ε ^ 2 * E ^ 2 : ℝ) : ℂ)
    let fp : ℂ := ((1 + 2 * ε * (E * ep) * cθ + a * ε ^ 2 * (E * ep) ^ 2 : ℝ) : ℂ)
    let fm : ℂ := ((1 + 2 * ε * (E * em) * cθ + a * ε ^ 2 * (E * em) ^ 2 : ℝ) : ℂ)
    let df : ℂ := ((2 * ε * (-sr * E) * cθ + 2 * ε * E * (-sθ * si) +
      a * ε ^ 2 * (-(2 * sr) * E ^ 2) : ℝ) : ℂ)
    let g0 : ℂ := ((1 - 2 * ε * E * c2φ * cθ + a * ε ^ 2 * E ^ 2 : ℝ) : ℂ) +
      I * ((-2 * ε * E * s2φ * sθ : ℝ) : ℂ)
    let gp : ℂ := ((1 - 2 * ε * (E * ep) * c2φ * cθ + a * ε ^ 2 * (E * ep) ^ 2 : ℝ) : ℂ) +
      I * ((-2 * ε * (E * ep) * s2φ * sθ : ℝ) : ℂ)
    let gm : ℂ := ((1 - 2 * ε * (E * em) * c2φ * cθ + a * ε ^ 2 * (E * em) ^ 2 : ℝ) : ℂ) +
      I * ((-2 * ε * (E * em) * s2φ * sθ : ℝ) : ℂ)
    let dg : ℂ := ((-2 * ε * (-sr * E) * c2φ * cθ - 2 * ε * E * c2φ * (-sθ * si) +
      a * ε ^ 2 * (-(2 * sr) * E ^ 2) : ℝ) : ℂ) +
      I * ((-2 * ε * (-sr * E) * s2φ * sθ - 2 * ε * E * s2φ * (cθ * si) : ℝ) : ℂ)
    I * (dg * f0 - df * g0) + ((1 - ρ ^ 2 : ℝ) : ℂ) *
      (((ck₀ : ℂ) + I * (sk₀ : ℂ)) * gp * fm +
        ((ck₀ : ℂ) - I * (sk₀ : ℂ)) * gm * fp - 2 * (ck₀ : ℂ) * g0 * f0) = 0 := by
  dsimp only
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, one_mul,
      zero_sub, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, Complex.sub_im,
      zero_add, Complex.zero_re]
    have h_sr' : sr - (1 - ρ ^ 2) * (ep - em) * sk₀ = 0 := sub_eq_zero.mpr h_sr
    have h_3' : s2φ * si - (1 - ρ ^ 2) * (ep + em - 2) * (c2φ - 1) * ck₀ = 0 := sub_eq_zero.mpr h_3
    have h_ep' : ep * em - 1 = 0 := sub_eq_zero.mpr h_ep
    have hθ' : sθ ^ 2 + cθ ^ 2 - 1 = 0 := sub_eq_zero.mpr hθ
    linear_combination
      (2 * E * ε * s2φ * sθ * (E ^ 2 * a * ε ^ 2 - 1)) * h_sr' +
      (4 * ε ^ 2 * E ^ 2 * s2φ * si) * hθ' +
      (2 * ε * E * cθ * (1 + a * ε ^ 2 * E ^ 2)) * h_3' +
      (2 * ε ^ 2 * E ^ 2) * h_4 +
      (-2 * E ^ 2 * ε ^ 2 * (ρ - 1) * (ρ + 1) *
        (E ^ 2 * a ^ 2 * ck₀ * em * ep * ε ^ 2 + E ^ 2 * a ^ 2 * ck₀ * ε ^ 2 -
          E * a * c2φ * ck₀ * cθ * em * ε - E * a * c2φ * ck₀ * cθ * ep * ε +
          E * a * ck₀ * cθ * em * ε + E * a * ck₀ * cθ * ep * ε +
          E * a * em * ε * s2φ * sk₀ * sθ - E * a * ep * ε * s2φ * sk₀ * sθ -
          4 * c2φ * ck₀ * cθ ^ 2)) * h_ep'
  · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, one_mul,
      mul_zero, sub_zero, add_zero, Complex.add_re, Complex.mul_re, Complex.sub_re, zero_sub,
      zero_add, Complex.zero_im]
    have h_sr' : sr - (1 - ρ ^ 2) * (ep - em) * sk₀ = 0 := sub_eq_zero.mpr h_sr
    have h_5' : (c2φ + 1) * si - (1 - ρ ^ 2) * (ep + em - 2) * s2φ * ck₀ = 0 := sub_eq_zero.mpr h_5
    have h_ep' : ep * em - 1 = 0 := sub_eq_zero.mpr h_ep
    linear_combination
      (-2 * E * cθ * ε * (c2φ + 1) * (E ^ 2 * a * ε ^ 2 - 1)) * h_sr' +
      (2 * ε * E * sθ * (1 + a * ε ^ 2 * E ^ 2)) * h_5' +
      (2 * E ^ 2 * ε ^ 2 * (ρ - 1) * (ρ + 1) *
        (E * a * c2φ * cθ * em * ε * sk₀ - E * a * c2φ * cθ * ep * ε * sk₀ +
          E * a * ck₀ * em * ε * s2φ * sθ + E * a * ck₀ * ep * ε * s2φ * sθ +
          E * a * cθ * em * ε * sk₀ - E * a * cθ * ep * ε * sk₀ +
          4 * ck₀ * cθ * s2φ * sθ)) * h_ep'

private lemma km_h1_zero {ρ ε E ck sk cφ sφ cθ sθ ck₀ sk₀ a : ℝ}
    (ha : a * ck ^ 2 = -sφ ^ 2) (hdisp : (1 - ρ ^ 2) * sk ^ 2 = ρ ^ 2 * cφ ^ 2)
    (hk : ck ^ 2 - sk ^ 2 = 1) (hφ : cφ ^ 2 - sφ ^ 2 = 1)
    (hθ : sθ ^ 2 + cθ ^ 2 = 1) :
    let σr := 2 * (1 - ρ ^ 2) * (2 * sk * ck) * sk₀
    let σi := 2 * ρ ^ 2 * (2 * sφ * cφ) * ck₀
    let ep := (ck + sk) ^ 2
    let em := (ck - sk) ^ 2
    let c2φ := cφ ^ 2 + sφ ^ 2
    let s2φ := 2 * sφ * cφ
    let f0 : ℂ := ((1 + 2 * ε * E * cθ + a * ε ^ 2 * E ^ 2 : ℝ) : ℂ)
    let fp : ℂ := ((1 + 2 * ε * (E * ep) * cθ + a * ε ^ 2 * (E * ep) ^ 2 : ℝ) : ℂ)
    let fm : ℂ := ((1 + 2 * ε * (E * em) * cθ + a * ε ^ 2 * (E * em) ^ 2 : ℝ) : ℂ)
    let df : ℂ := ((2 * ε * (-σr * E) * cθ + 2 * ε * E * (-sθ * σi) +
      a * ε ^ 2 * (-(2 * σr) * E ^ 2) : ℝ) : ℂ)
    let g0 : ℂ := ((1 - 2 * ε * E * c2φ * cθ + a * ε ^ 2 * E ^ 2 : ℝ) : ℂ) +
      I * ((-2 * ε * E * s2φ * sθ : ℝ) : ℂ)
    let gp : ℂ := ((1 - 2 * ε * (E * ep) * c2φ * cθ + a * ε ^ 2 * (E * ep) ^ 2 : ℝ) : ℂ) +
      I * ((-2 * ε * (E * ep) * s2φ * sθ : ℝ) : ℂ)
    let gm : ℂ := ((1 - 2 * ε * (E * em) * c2φ * cθ + a * ε ^ 2 * (E * em) ^ 2 : ℝ) : ℂ) +
      I * ((-2 * ε * (E * em) * s2φ * sθ : ℝ) : ℂ)
    let dg : ℂ := ((-2 * ε * (-σr * E) * c2φ * cθ - 2 * ε * E * c2φ * (-sθ * σi) +
      a * ε ^ 2 * (-(2 * σr) * E ^ 2) : ℝ) : ℂ) +
      I * ((-2 * ε * (-σr * E) * s2φ * sθ - 2 * ε * E * s2φ * (cθ * σi) : ℝ) : ℂ)
    I * (dg * f0 - df * g0) + ((1 - ρ ^ 2 : ℝ) : ℂ) *
      (((ck₀ : ℂ) + I * (sk₀ : ℂ)) * gp * fm +
        ((ck₀ : ℂ) - I * (sk₀ : ℂ)) * gm * fp - 2 * (ck₀ : ℂ) * g0 * f0) = 0 := by
  dsimp only
  have h_ep : (ck + sk) ^ 2 * (ck - sk) ^ 2 = 1 := by linear_combination (ck ^ 2 - sk ^ 2 + 1) * hk
  have h_sr : 2 * (1 - ρ ^ 2) * (2 * sk * ck) * sk₀ =
      (1 - ρ ^ 2) * ((ck + sk) ^ 2 - (ck - sk) ^ 2) * sk₀ := by ring
  have h_add : (ck + sk) ^ 2 + (ck - sk) ^ 2 - 2 = 4 * sk ^ 2 := by linear_combination 2 * hk
  have h_sq_add : ((ck + sk) ^ 2) ^ 2 + ((ck - sk) ^ 2) ^ 2 - 2 = 16 * sk ^ 2 * ck ^ 2 := by
    linear_combination (2 * ck ^ 2 - 2 * sk ^ 2 + 2) * hk
  have h_3 : 2 * sφ * cφ * (2 * ρ ^ 2 * (2 * sφ * cφ) * ck₀) =
      (1 - ρ ^ 2) * ((ck + sk) ^ 2 + (ck - sk) ^ 2 - 2) * (cφ ^ 2 + sφ ^ 2 - 1) * ck₀ := by
    have hc2 : cφ ^ 2 + sφ ^ 2 - 1 = 2 * sφ ^ 2 := by linear_combination hφ
    rw [h_add, hc2]
    linear_combination -8 * sφ ^ 2 * ck₀ * hdisp
  have h_4 : a * (1 - ρ ^ 2) * (((ck + sk) ^ 2) ^ 2 + ((ck - sk) ^ 2) ^ 2 - 2) * ck₀ +
      2 * (2 * sφ * cφ) * (2 * ρ ^ 2 * (2 * sφ * cφ) * ck₀) = 0 := by
    rw [h_sq_add]
    linear_combination 16 * (1 - ρ ^ 2) * sk ^ 2 * ck₀ * ha - 16 * sφ ^ 2 * ck₀ * hdisp
  have h_5 : (cφ ^ 2 + sφ ^ 2 + 1) * (2 * ρ ^ 2 * (2 * sφ * cφ) * ck₀) =
      (1 - ρ ^ 2) * ((ck + sk) ^ 2 + (ck - sk) ^ 2 - 2) * (2 * sφ * cφ) * ck₀ := by
    have hc2 : cφ ^ 2 + sφ ^ 2 + 1 = 2 * cφ ^ 2 := by linear_combination -hφ
    rw [h_add, hc2]
    linear_combination -8 * sφ * cφ * ck₀ * hdisp
  exact km_h1_abstract h_ep h_sr h_3 h_4 h_5 hθ

/-- Exact satisfaction `H₁[g, f] = 0` of the first scalar Hirota bilinear equation by the
second-order KM breather `(kmHirotaG, kmHirotaF)` for all `0 < ρ < 1`, `kmDelta ρ k > 1`. -/
theorem scalarHirotaH1_kmHirota {ρ : ℝ} (k₀ : ℝ) {k : ℝ} (t₀ ε : ℝ) (n : ℤ) (t : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 1 < kmDelta ρ k) :
    scalarHirotaH1 ρ k₀ (kmHirotaG ρ k₀ k t₀ ε) (kmHirotaF ρ k₀ k t₀ ε) n t = 0 := by
  rw [scalarHirotaH1_apply, (hasDerivAt_kmHirotaG ρ k₀ k t₀ ε n t).deriv,
    (hasDerivAt_kmHirotaF ρ k₀ k t₀ ε n t).deriv,
    kmHirotaG_eq_re_add_im ρ k₀ k t₀ ε n t, kmHirotaG_eq_re_add_im ρ k₀ k t₀ ε (n + 1) t,
    kmHirotaG_eq_re_add_im ρ k₀ k t₀ ε (n - 1) t, exp_I_mul_ofReal, exp_neg_I_mul_ofReal]
  simp only [kmHirotaF_apply, exp_two_mul_eq_sq, exp_km_shift_pos, exp_km_shift_neg]
  have hshk : Real.sinh k = 2 * Real.sinh (k / 2) * Real.cosh (k / 2) := by
    have h := Real.sinh_two_mul (k / 2); ring_nf at h ⊢; exact h
  simp only [kmSigmaR_apply, kmSigmaI_apply, hshk, Real.cosh_two_mul, Real.sinh_two_mul]
  have hck_ne : Real.cosh (k / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos _).ne'
  have ha11 : kmA11 ρ k * Real.cosh (k / 2) ^ 2 = -Real.sinh (kmPhi ρ k) ^ 2 := by
    rw [kmA11_apply]; exact div_mul_cancel₀ _ hck_ne
  exact km_h1_zero ha11 (km_dispersion_sq hρ0 hρ1 hδ) (Real.cosh_sq_sub_sinh_sq (k / 2))
    (Real.cosh_sq_sub_sinh_sq (kmPhi ρ k))
    (Real.sin_sq_add_cos_sq (2 * ρ ^ 2 * (2 * Real.sinh (kmPhi ρ k) * Real.cosh (kmPhi ρ k)) *
      Real.cos k₀ * (t - t₀)))

/-- Exact satisfaction `H₂[g, f] = 0` of the second scalar Hirota bilinear equation by the
second-order KM breather `(kmHirotaG, kmHirotaF)` for all `0 < ρ < 1`, `kmDelta ρ k > 1`. -/
theorem scalarHirotaH2_kmHirota {ρ : ℝ} (k₀ : ℝ) {k : ℝ} (t₀ ε : ℝ) (n : ℤ) (t : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 1 < kmDelta ρ k) :
    scalarHirotaH2 ρ (kmHirotaG ρ k₀ k t₀ ε) (kmHirotaF ρ k₀ k t₀ ε) n t = 0 := by
  rw [scalarHirotaH2_apply, kmHirotaG_eq_re_add_im, norm_sq_ofReal_add_I_mul_ofReal]
  simp only [kmHirotaF_apply, exp_two_mul_eq_sq, exp_km_shift_pos, exp_km_shift_neg,
    Real.cosh_two_mul, Real.sinh_two_mul]
  set ck := Real.cosh (k / 2)
  set sk := Real.sinh (k / 2)
  set cφ := Real.cosh (kmPhi ρ k)
  set sφ := Real.sinh (kmPhi ρ k)
  have hck_ne : ck ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos (k / 2)).ne'
  have ha11 : kmA11 ρ k * ck ^ 2 = -sφ ^ 2 := by rw [kmA11_apply]; exact div_mul_cancel₀ _ hck_ne
  have hdisp : (1 - ρ ^ 2) * sk ^ 2 = ρ ^ 2 * cφ ^ 2 := km_dispersion_sq hρ0 hρ1 hδ
  have hk_sq : ck ^ 2 - sk ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (k / 2)
  have hφ_sq : cφ ^ 2 - sφ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (kmPhi ρ k)
  have hθ_sq : Real.sin (kmSigmaI ρ k₀ k * (t - t₀)) ^ 2 +
      Real.cos (kmSigmaI ρ k₀ k * (t - t₀)) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  apply mul_right_cancel₀ hck_ne
  rw [zero_mul]
  grind

/-- Pointwise solution theorem for `kmBreatherHirota` wherever `kmHirotaF` is nonzero at
`n - 1, n, n + 1`. -/
theorem isDefocusingALAt_kmBreatherHirota {ρ k₀ k t₀ ε : ℝ} {n : ℤ} {t : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 1 < kmDelta ρ k)
    (hfm : kmHirotaF ρ k₀ k t₀ ε (n - 1) t ≠ 0) (hfn : kmHirotaF ρ k₀ k t₀ ε n t ≠ 0)
    (hfp : kmHirotaF ρ k₀ k t₀ ε (n + 1) t ≠ 0) :
    IsDefocusingALAt (kmBreatherHirota ρ k₀ k t₀ ε) n t :=
  isDefocusingALAt_scalarHirotaAnsatz
    (hasDerivAt_kmHirotaG ρ k₀ k t₀ ε n t).differentiableAt
    (hasDerivAt_kmHirotaF ρ k₀ k t₀ ε n t).differentiableAt hfm hfn hfp
    (scalarHirotaH1_kmHirota k₀ t₀ ε n t hρ0 hρ1 hδ)
    (scalarHirotaH2_kmHirota k₀ t₀ ε n t hρ0 hρ1 hδ)

/-! ### Compact hyperbolic-trigonometric forms and stationary specialization -/

/-- Hyperbolic-trigonometric denominator of the compact KM breather. -/
noncomputable def kmCompactDenom (ρ k₀ k t₀ ξ₀ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  Real.sinh (k * (n : ℝ) - kmSigmaR ρ k₀ k * t - ξ₀) -
    Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) * Real.cos (kmSigmaI ρ k₀ k * (t - t₀))

@[simp] theorem kmCompactDenom_apply (ρ k₀ k t₀ ξ₀ : ℝ) (n : ℤ) (t : ℝ) :
    kmCompactDenom ρ k₀ k t₀ ξ₀ n t =
      Real.sinh (k * (n : ℝ) - kmSigmaR ρ k₀ k * t - ξ₀) -
        Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) * Real.cos (kmSigmaI ρ k₀ k * (t - t₀)) := by
  rfl

/-- First compact hyperbolic-trigonometric representation of the KM breather. -/
noncomputable def kmCompact1 (ρ k₀ k t₀ ξ₀ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  planeWaveAL ρ k₀ n t *
    (((Real.sinh (k * (n : ℝ) - kmSigmaR ρ k₀ k * t - ξ₀) : ℂ) +
        ((Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) : ℝ) : ℂ) *
          Complex.cos (((kmSigmaI ρ k₀ k * (t - t₀) : ℝ) : ℂ) - 2 * I * (kmPhi ρ k : ℂ))) /
      (kmCompactDenom ρ k₀ k t₀ ξ₀ n t : ℂ))

@[simp] theorem kmCompact1_apply (ρ k₀ k t₀ ξ₀ : ℝ) (n : ℤ) (t : ℝ) :
    kmCompact1 ρ k₀ k t₀ ξ₀ n t =
      planeWaveAL ρ k₀ n t *
        (((Real.sinh (k * (n : ℝ) - kmSigmaR ρ k₀ k * t - ξ₀) : ℂ) +
            ((Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) : ℝ) : ℂ) *
              Complex.cos (((kmSigmaI ρ k₀ k * (t - t₀) : ℝ) : ℂ) - 2 * I * (kmPhi ρ k : ℂ))) /
          (kmCompactDenom ρ k₀ k t₀ ξ₀ n t : ℂ)) := by rfl

/-- Second compact hyperbolic-trigonometric representation of the KM breather. -/
noncomputable def kmCompact2 (ρ k₀ k t₀ ξ₀ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  planeWaveAL ρ k₀ n t *
    (1 + 2 * ((Real.cosh (k / 2) / Real.tanh (kmPhi ρ k) : ℝ) : ℂ) *
      (((Real.cos (kmSigmaI ρ k₀ k * (t - t₀)) * Real.cosh (kmPhi ρ k) : ℝ) : ℂ) +
        I * ((Real.sin (kmSigmaI ρ k₀ k * (t - t₀)) * Real.sinh (kmPhi ρ k) : ℝ) : ℂ)) /
      (kmCompactDenom ρ k₀ k t₀ ξ₀ n t : ℂ))

@[simp] theorem kmCompact2_apply (ρ k₀ k t₀ ξ₀ : ℝ) (n : ℤ) (t : ℝ) :
    kmCompact2 ρ k₀ k t₀ ξ₀ n t =
      planeWaveAL ρ k₀ n t *
        (1 + 2 * ((Real.cosh (k / 2) / Real.tanh (kmPhi ρ k) : ℝ) : ℂ) *
          (((Real.cos (kmSigmaI ρ k₀ k * (t - t₀)) * Real.cosh (kmPhi ρ k) : ℝ) : ℂ) +
            I * ((Real.sin (kmSigmaI ρ k₀ k * (t - t₀)) * Real.sinh (kmPhi ρ k) : ℝ) : ℂ)) /
          (kmCompactDenom ρ k₀ k t₀ ξ₀ n t : ℂ)) := by rfl

/-- Denominator `sinh(k n - ξ₀) - (cosh(k / 2) / sinh φ) cos(σ_i (t - t₀))` at `k₀ = 0`. -/
noncomputable def kmStationaryDenom (ρ k t₀ ξ₀ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  Real.sinh (k * (n : ℝ) - ξ₀) -
    Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) * Real.cos (kmSigmaI ρ 0 k * (t - t₀))

@[simp] theorem kmStationaryDenom_apply (ρ k t₀ ξ₀ : ℝ) (n : ℤ) (t : ℝ) :
    kmStationaryDenom ρ k t₀ ξ₀ n t =
      Real.sinh (k * (n : ℝ) - ξ₀) -
        Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) * Real.cos (kmSigmaI ρ 0 k * (t - t₀)) := by
  rfl

/-- Stationary-envelope KM breather (`k₀ = 0`, `σ_r = 0`), temporally periodic and spatially
homoclinic to `planeWaveAL ρ 0`. -/
noncomputable def kmStationary (ρ k t₀ ξ₀ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  planeWaveAL ρ 0 n t *
    (1 + 2 * ((Real.cosh (k / 2) / Real.tanh (kmPhi ρ k) : ℝ) : ℂ) *
      (((Real.cos (kmSigmaI ρ 0 k * (t - t₀)) * Real.cosh (kmPhi ρ k) : ℝ) : ℂ) +
        I * ((Real.sin (kmSigmaI ρ 0 k * (t - t₀)) * Real.sinh (kmPhi ρ k) : ℝ) : ℂ)) /
      (kmStationaryDenom ρ k t₀ ξ₀ n t : ℂ))

@[simp] theorem kmStationary_apply (ρ k t₀ ξ₀ : ℝ) (n : ℤ) (t : ℝ) :
    kmStationary ρ k t₀ ξ₀ n t =
      planeWaveAL ρ 0 n t *
        (1 + 2 * ((Real.cosh (k / 2) / Real.tanh (kmPhi ρ k) : ℝ) : ℂ) *
          (((Real.cos (kmSigmaI ρ 0 k * (t - t₀)) * Real.cosh (kmPhi ρ k) : ℝ) : ℂ) +
            I * ((Real.sin (kmSigmaI ρ 0 k * (t - t₀)) * Real.sinh (kmPhi ρ k) : ℝ) : ℂ)) /
          (kmStationaryDenom ρ k t₀ ξ₀ n t : ℂ)) := by rfl

private lemma km_eps_exp_eq {ρ k₀ k ε ξ₀ : ℝ} (hδ : 1 < kmDelta ρ k) (hε : 0 < ε)
    (hξ : ξ₀ = -Real.log (ε * √(|kmA11 ρ k|))) (n : ℤ) (t : ℝ) :
    ε * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) =
      Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) *
        Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t - ξ₀) := by
  have hsφ : 0 < Real.sinh (kmPhi ρ k) := sinh_kmPhi_pos hδ
  have hck : 0 < Real.cosh (k / 2) := Real.cosh_pos _
  have hsqrt := sqrt_abs_kmA11 hδ
  have hexp_neg : Real.exp (-ξ₀) = ε * (Real.sinh (kmPhi ρ k) / Real.cosh (k / 2)) := by
    rw [hξ, neg_neg, Real.exp_log (mul_pos hε (by rw [hsqrt]; positivity)), hsqrt]
  rw [show k * (n : ℝ) - kmSigmaR ρ k₀ k * t - ξ₀ =
      (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) + (-ξ₀) by ring, Real.exp_add, hexp_neg]
  field_simp [hsφ.ne', hck.ne']

private lemma km_a11_eps_sq_exp_eq {ρ k₀ k ε ξ₀ : ℝ} (hδ : 1 < kmDelta ρ k) (hε : 0 < ε)
    (hξ : ξ₀ = -Real.log (ε * √(|kmA11 ρ k|))) (n : ℤ) (t : ℝ) :
    kmA11 ρ k * ε ^ 2 * Real.exp (2 * (k * (n : ℝ) - kmSigmaR ρ k₀ k * t)) =
      -Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t - ξ₀) ^ 2 := by
  have heps := km_eps_exp_eq (k₀ := k₀) hδ hε hξ n t
  have hsφ : Real.sinh (kmPhi ρ k) ≠ 0 := (sinh_kmPhi_pos hδ).ne'
  have hck : Real.cosh (k / 2) ≠ 0 := (Real.cosh_pos _).ne'
  rw [exp_two_mul_eq_sq]
  calc kmA11 ρ k * ε ^ 2 * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t) ^ 2
      = kmA11 ρ k * (ε * Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t)) ^ 2 := by ring
    _ = -Real.exp (k * (n : ℝ) - kmSigmaR ρ k₀ k * t - ξ₀) ^ 2 := by
        rw [kmA11_apply, heps]; field_simp [hsφ, hck]

/-- Exponential rescaling `-1/2 e^{-(k n - σ_r t - ξ₀)} f_n = kmCompactDenom` under
`ξ₀ = -log(ε √(|a₁₁|))`. -/
theorem kmCompactDenom_eq_rescaled_kmHirotaF {ρ k₀ k t₀ ε ξ₀ : ℝ}
    (hδ : 1 < kmDelta ρ k) (hε : 0 < ε) (hξ : ξ₀ = -Real.log (ε * √(|kmA11 ρ k|)))
    (n : ℤ) (t : ℝ) :
    (-1 / 2 * Real.exp (-(k * (n : ℝ) - kmSigmaR ρ k₀ k * t - ξ₀))) *
        kmHirotaF ρ k₀ k t₀ ε n t =
      kmCompactDenom ρ k₀ k t₀ ξ₀ n t := by
  rw [kmHirotaF_apply, kmCompactDenom_apply]
  have heps := km_eps_exp_eq (k₀ := k₀) hδ hε hξ n t
  have he2 := km_a11_eps_sq_exp_eq (k₀ := k₀) hδ hε hξ n t
  set X := k * (n : ℝ) - kmSigmaR ρ k₀ k * t
  set Ξ := X - ξ₀
  have hexp_mul : Real.exp (-Ξ) * Real.exp Ξ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [show 2 * ε * Real.exp X = 2 * (ε * Real.exp X) by ring, heps, he2, Real.sinh_eq Ξ]
  linear_combination
    (-(Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) * Real.cos (kmSigmaI ρ k₀ k * (t - t₀))) +
      1 / 2 * Real.exp Ξ) * hexp_mul

/-- Equivalence `kmBreatherHirota = kmCompact1` under `ξ₀ = -log(ε √(|a₁₁|))`. -/
theorem kmBreatherHirota_eq_kmCompact1 {ρ k₀ k t₀ ε ξ₀ : ℝ}
    (hδ : 1 < kmDelta ρ k) (hε : 0 < ε) (hξ : ξ₀ = -Real.log (ε * √(|kmA11 ρ k|)))
    (n : ℤ) (t : ℝ) :
    kmBreatherHirota ρ k₀ k t₀ ε n t = kmCompact1 ρ k₀ k t₀ ξ₀ n t := by
  have heps := km_eps_exp_eq (k₀ := k₀) hδ hε hξ n t
  have he2 := km_a11_eps_sq_exp_eq (k₀ := k₀) hδ hε hξ n t
  have hden := kmCompactDenom_eq_rescaled_kmHirotaF (k₀ := k₀) (t₀ := t₀) hδ hε hξ n t
  rw [kmBreatherHirota_apply, scalarHirotaAnsatz_apply, kmCompact1_apply]
  congr 1
  set X := k * (n : ℝ) - kmSigmaR ρ k₀ k * t
  set Ξ := X - ξ₀
  set θ := kmSigmaI ρ k₀ k * (t - t₀)
  have hexp_mul : Real.exp (-Ξ) * Real.exp Ξ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hc_ne : ((-1 / 2 * Real.exp (-Ξ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) (Real.exp_ne_zero _))
  rw [← mul_div_mul_left (kmHirotaG ρ k₀ k t₀ ε n t) (kmHirotaF ρ k₀ k t₀ ε n t : ℂ) hc_ne,
    ← Complex.ofReal_mul, hden]
  congr 1
  rw [kmHirotaG_eq_re_add_im, cos_sub_two_I_mul]
  have hre : (-1 / 2 * Real.exp (-Ξ)) *
      (1 - 2 * ε * Real.exp X * Real.cosh (2 * kmPhi ρ k) * Real.cos θ +
        kmA11 ρ k * ε ^ 2 * Real.exp (2 * X)) =
      Real.sinh Ξ + Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) *
        (Real.cos θ * Real.cosh (2 * kmPhi ρ k)) := by
    rw [show 2 * ε * Real.exp X = 2 * (ε * Real.exp X) by ring, heps, he2, Real.sinh_eq Ξ]
    linear_combination
      (Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) * Real.cosh (2 * kmPhi ρ k) * Real.cos θ +
        1 / 2 * Real.exp Ξ) * hexp_mul
  have him : (-1 / 2 * Real.exp (-Ξ)) *
      (-2 * ε * Real.exp X * Real.sinh (2 * kmPhi ρ k) * Real.sin θ) =
      Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) * (Real.sin θ * Real.sinh (2 * kmPhi ρ k)) := by
    rw [show -2 * ε * Real.exp X = -2 * (ε * Real.exp X) by ring, heps]
    linear_combination
      (Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) * Real.sinh (2 * kmPhi ρ k) * Real.sin θ) *
        hexp_mul
  calc ((-1 / 2 * Real.exp (-Ξ) : ℝ) : ℂ) *
        (((1 - 2 * ε * Real.exp X * Real.cosh (2 * kmPhi ρ k) * Real.cos θ +
            kmA11 ρ k * ε ^ 2 * Real.exp (2 * X) : ℝ) : ℂ) +
          I * ((-2 * ε * Real.exp X * Real.sinh (2 * kmPhi ρ k) * Real.sin θ : ℝ) : ℂ))
      = (((-1 / 2 * Real.exp (-Ξ)) *
            (1 - 2 * ε * Real.exp X * Real.cosh (2 * kmPhi ρ k) * Real.cos θ +
              kmA11 ρ k * ε ^ 2 * Real.exp (2 * X)) : ℝ) : ℂ) +
          I * (((-1 / 2 * Real.exp (-Ξ)) *
            (-2 * ε * Real.exp X * Real.sinh (2 * kmPhi ρ k) * Real.sin θ) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_mul]; ring
    _ = _ := by
        rw [hre, him]
        simp only [Complex.ofReal_add, Complex.ofReal_mul]
        ring

/-- Equivalence `kmCompact1 = kmCompact2` whenever `kmCompactDenom` is nonzero. -/
theorem kmCompact1_eq_kmCompact2 {ρ k₀ k t₀ ξ₀ : ℝ} (hδ : 1 < kmDelta ρ k)
    {n : ℤ} {t : ℝ} (hden : kmCompactDenom ρ k₀ k t₀ ξ₀ n t ≠ 0) :
    kmCompact1 ρ k₀ k t₀ ξ₀ n t = kmCompact2 ρ k₀ k t₀ ξ₀ n t := by
  have hsφ : Real.sinh (kmPhi ρ k) ≠ 0 := (sinh_kmPhi_pos hδ).ne'
  have hcφ : Real.cosh (kmPhi ρ k) ≠ 0 := (Real.cosh_pos _).ne'
  have hdenC : (kmCompactDenom ρ k₀ k t₀ ξ₀ n t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  have htanh : Real.cosh (k / 2) / Real.tanh (kmPhi ρ k) =
      Real.cosh (k / 2) * Real.cosh (kmPhi ρ k) / Real.sinh (kmPhi ρ k) := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hsφ, hcφ]
  have hc2 : (Real.cosh (2 * kmPhi ρ k) : ℂ) + 1 = 2 * (Real.cosh (kmPhi ρ k) : ℂ) ^ 2 := by
    have h := congrArg Complex.ofReal (by
      rw [Real.cosh_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq (kmPhi ρ k)] :
        Real.cosh (2 * kmPhi ρ k) + 1 = 2 * Real.cosh (kmPhi ρ k) ^ 2)
    simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow] using h
  rw [kmCompact1_apply, kmCompact2_apply, cos_sub_two_I_mul, htanh]
  congr 1
  rw [one_add_div hdenC]
  congr 1
  rw [kmCompactDenom_apply, Real.sinh_two_mul]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hsφC : (Real.sinh (kmPhi ρ k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsφ
  field_simp [hsφC]
  linear_combination
    ((Real.cosh (k / 2) : ℂ) * (Real.cos (kmSigmaI ρ k₀ k * (t - t₀)) : ℂ)) * hc2

/-- Combined equivalence `kmBreatherHirota = kmCompact2` under `ξ₀ = -log(ε √(|a₁₁|))` and
nonvanishing denominator. -/
theorem kmBreatherHirota_eq_kmCompact2 {ρ k₀ k t₀ ε ξ₀ : ℝ}
    (hδ : 1 < kmDelta ρ k) (hε : 0 < ε) (hξ : ξ₀ = -Real.log (ε * √(|kmA11 ρ k|)))
    {n : ℤ} {t : ℝ} (hden : kmCompactDenom ρ k₀ k t₀ ξ₀ n t ≠ 0) :
    kmBreatherHirota ρ k₀ k t₀ ε n t = kmCompact2 ρ k₀ k t₀ ξ₀ n t :=
  (kmBreatherHirota_eq_kmCompact1 hδ hε hξ n t).trans (kmCompact1_eq_kmCompact2 hδ hden)

/-- At `k₀ = 0`, `kmCompact2` reduces identically to `kmStationary`. -/
theorem kmCompact2_zero_eq_kmStationary (ρ k t₀ ξ₀ : ℝ) :
    kmCompact2 ρ 0 k t₀ ξ₀ = kmStationary ρ k t₀ ξ₀ := by
  ext n t
  simp [kmCompact2_apply, kmStationary_apply, kmCompactDenom_apply, kmStationaryDenom_apply]

/-- Direct pointwise solution theorem for `kmCompact2` for arbitrary shift `ξ₀ ∈ ℝ` whenever
`kmCompactDenom` is nonzero at `n - 1, n, n + 1`. -/
theorem isDefocusingALAt_kmCompact2 {ρ k₀ k t₀ ξ₀ : ℝ} {n : ℤ} {t : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 1 < kmDelta ρ k)
    (hfm : kmCompactDenom ρ k₀ k t₀ ξ₀ (n - 1) t ≠ 0)
    (hfn : kmCompactDenom ρ k₀ k t₀ ξ₀ n t ≠ 0)
    (hfp : kmCompactDenom ρ k₀ k t₀ ξ₀ (n + 1) t ≠ 0) :
    IsDefocusingALAt (kmCompact2 ρ k₀ k t₀ ξ₀) n t := by
  have hsφ : 0 < Real.sinh (kmPhi ρ k) := sinh_kmPhi_pos hδ
  have hck : 0 < Real.cosh (k / 2) := Real.cosh_pos _
  have hsqrt_pos : 0 < √(|kmA11 ρ k|) := by rw [sqrt_abs_kmA11 hδ]; positivity
  set ε : ℝ := Real.exp (-ξ₀) / √(|kmA11 ρ k|)
  have hε : 0 < ε := div_pos (Real.exp_pos _) hsqrt_pos
  have hξ : ξ₀ = -Real.log (ε * √(|kmA11 ρ k|)) := by
    rw [div_mul_cancel₀ _ hsqrt_pos.ne', Real.log_exp, neg_neg]
  have hf_ne : ∀ m : ℤ, kmCompactDenom ρ k₀ k t₀ ξ₀ m t ≠ 0 → kmHirotaF ρ k₀ k t₀ ε m t ≠ 0 :=
    fun m hm h0 ↦ hm (by rw [← kmCompactDenom_eq_rescaled_kmHirotaF hδ hε hξ m t, h0, mul_zero])
  have hhir := isDefocusingALAt_kmBreatherHirota hρ0 hρ1 hδ
    (hf_ne (n - 1) hfm) (hf_ne n hfn) (hf_ne (n + 1) hfp)
  rw [isDefocusingALAt_iff] at hhir ⊢
  rcases hhir with ⟨hd_hir, heq_hir⟩
  have hcont : Continuous (kmCompactDenom ρ k₀ k t₀ ξ₀ n) := by unfold kmCompactDenom; fun_prop
  have hev_eq : kmCompact2 ρ k₀ k t₀ ξ₀ n =ᶠ[nhds t] kmBreatherHirota ρ k₀ k t₀ ε n :=
    (hcont.continuousAt.eventually_ne hfn).mono fun s hs ↦
      (kmBreatherHirota_eq_kmCompact2 hδ hε hξ hs).symm
  refine ⟨hev_eq.differentiableAt_iff.mpr hd_hir, ?_⟩
  rw [hev_eq.deriv_eq, ← kmBreatherHirota_eq_kmCompact2 hδ hε hξ hfp,
    ← kmBreatherHirota_eq_kmCompact2 hδ hε hξ hfm,
    ← kmBreatherHirota_eq_kmCompact2 hδ hε hξ hfn]
  exact heq_hir

/-! ### Singular curve, width function, lattice regularity, and concrete joint witness -/

/-- Singular curve `x(t) = (1 / k) (ξ₀ + arsinh((cosh(k / 2) / sinh φ) cos(σ_i (t - t₀))))`. -/
noncomputable def kmSingularCurve (ρ k t₀ ξ₀ t : ℝ) : ℝ :=
  (1 / k) * (ξ₀ + Real.arsinh
    (Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) * Real.cos (kmSigmaI ρ 0 k * (t - t₀))))

@[simp] theorem kmSingularCurve_apply (ρ k t₀ ξ₀ t : ℝ) :
    kmSingularCurve ρ k t₀ ξ₀ t =
      (1 / k) * (ξ₀ + Real.arsinh
        (Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) *
          Real.cos (kmSigmaI ρ 0 k * (t - t₀)))) := by rfl

/-- Zero-locus characterization of the continuous stationary KM denominator for `k ≠ 0`. -/
theorem km_singular_eq_zero_iff {ρ k t₀ ξ₀ x t : ℝ} (hk : k ≠ 0) :
    Real.sinh (k * x - ξ₀) -
        Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) * Real.cos (kmSigmaI ρ 0 k * (t - t₀)) = 0 ↔
      x = kmSingularCurve ρ k t₀ ξ₀ t := by
  rw [kmSingularCurve_apply]
  set y := Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) * Real.cos (kmSigmaI ρ 0 k * (t - t₀))
  rw [sub_eq_zero, ← Real.arsinh_inj, Real.arsinh_sinh]
  constructor
  · intro h
    calc x = (1 / k) * (k * x) := by field_simp [hk]
      _ = (1 / k) * (ξ₀ + Real.arsinh y) := by rw [show k * x = ξ₀ + Real.arsinh y by linarith]
  · intro hx; rw [hx]; field_simp [hk]; ring

/-- Peak-to-peak spatial width `g(ρ, k) = (2 / k) arsinh(cosh(k / 2) / sinh φ)` of the singular
curve `kmSingularCurve`. -/
noncomputable def kmWidthG (ρ k : ℝ) : ℝ :=
  (2 / k) * Real.arsinh (Real.cosh (k / 2) / Real.sinh (kmPhi ρ k))

@[simp] theorem kmWidthG_apply (ρ k : ℝ) :
    kmWidthG ρ k = (2 / k) * Real.arsinh (Real.cosh (k / 2) / Real.sinh (kmPhi ρ k)) := by rfl

/-- Explicit algebraic form of `kmWidthG` in terms of `ρ` and `cosh(k / 2)`. -/
theorem kmWidthG_eq_sqrt_cosh {ρ k : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 1 < kmDelta ρ k) :
    kmWidthG ρ k =
      (2 / k) * Real.arsinh
        (Real.cosh (k / 2) / √((1 - ρ ^ 2) / ρ ^ 2 * Real.cosh (k / 2) ^ 2 - 1 / ρ ^ 2)) := by
  rw [kmWidthG_apply, ← Real.sqrt_sq (sinh_kmPhi_pos hδ).le, Real.sinh_sq, cosh_kmPhi hδ]
  congr 3
  have hsh : Real.sinh (|k| / 2) ^ 2 = Real.cosh (k / 2) ^ 2 - 1 := by
    rw [show |k| / 2 = |k / 2| by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
      ← Real.abs_sinh, sq_abs, Real.sinh_sq]
  rw [kmDelta_apply]
  congr 1
  calc (√(1 - ρ ^ 2) / ρ * Real.sinh (|k| / 2)) ^ 2 - 1
      = (1 - ρ ^ 2) / ρ ^ 2 * (Real.cosh (k / 2) ^ 2 - 1) - 1 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by nlinarith), hsh]
    _ = (1 - ρ ^ 2) / ρ ^ 2 * Real.cosh (k / 2) ^ 2 - 1 / ρ ^ 2 := by
        field_simp [hρ0.ne']; ring

/-- Equivalence between `kmWidthG ρ k < 1` and existence of a centering shift `ξ₀` for `k > 0`. -/
theorem kmWidthG_lt_one_iff_exists_shift {ρ k : ℝ} (hk : 0 < k) :
    kmWidthG ρ k < 1 ↔
      ∃ ξ₀ : ℝ, (k / 2) * kmWidthG ρ k < ξ₀ ∧ ξ₀ < k - (k / 2) * kmWidthG ρ k :=
  ⟨fun _ ↦ ⟨k / 2, by nlinarith, by nlinarith⟩,
    fun ⟨_, hlo, hhi⟩ ↦ lt_of_mul_lt_mul_left (a := k) (by linarith) hk.le⟩

/-- Confinement `0 < kmSingularCurve ρ k t₀ ξ₀ t < 1` for all `t ∈ ℝ` under the KM regularity
conditions. -/
theorem kmSingularCurve_mem_Ioo {ρ k t₀ ξ₀ : ℝ}
    (hk : 0 < k) (hδ : 1 < kmDelta ρ k)
    (hξ_lo : (k / 2) * kmWidthG ρ k < ξ₀)
    (hξ_hi : ξ₀ < k - (k / 2) * kmWidthG ρ k) (t : ℝ) :
    0 < kmSingularCurve ρ k t₀ ξ₀ t ∧ kmSingularCurve ρ k t₀ ξ₀ t < 1 := by
  rw [kmWidthG_apply] at hξ_lo hξ_hi
  rw [kmSingularCurve_apply]
  set A := Real.cosh (k / 2) / Real.sinh (kmPhi ρ k)
  have hA_pos : 0 < A := div_pos (Real.cosh_pos _) (sinh_kmPhi_pos hδ)
  set c := Real.cos (kmSigmaI ρ 0 k * (t - t₀))
  have har_lo : -Real.arsinh A ≤ Real.arsinh (A * c) := by
    rw [← Real.arsinh_neg]
    exact Real.arsinh_le_arsinh.mpr (by nlinarith [Real.neg_one_le_cos (kmSigmaI ρ 0 k * (t - t₀))])
  have har_hi : Real.arsinh (A * c) ≤ Real.arsinh A :=
    Real.arsinh_le_arsinh.mpr (by nlinarith [Real.cos_le_one (kmSigmaI ρ 0 k * (t - t₀))])
  have hkg : (k / 2) * (2 / k * Real.arsinh A) = Real.arsinh A := by field_simp [hk.ne']
  rw [hkg] at hξ_lo hξ_hi
  exact ⟨mul_pos (one_div_pos.mpr hk) (by linarith),
    by rw [one_div_mul_eq_div, div_lt_one hk]; linarith⟩

/-- Under the KM regularity conditions, `kmStationaryDenom` never vanishes on `ℤ × ℝ`. -/
theorem kmStationaryDenom_ne_zero {ρ k t₀ ξ₀ : ℝ}
    (hk : 0 < k) (hδ : 1 < kmDelta ρ k)
    (hξ_lo : (k / 2) * kmWidthG ρ k < ξ₀)
    (hξ_hi : ξ₀ < k - (k / 2) * kmWidthG ρ k) (n : ℤ) (t : ℝ) :
    kmStationaryDenom ρ k t₀ ξ₀ n t ≠ 0 := by
  intro h0
  rw [kmStationaryDenom_apply, km_singular_eq_zero_iff hk.ne'] at h0
  rcases kmSingularCurve_mem_Ioo hk hδ hξ_lo hξ_hi t with ⟨hgt, hlt⟩
  rw [← h0] at hgt hlt
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hgt
  have hn1 : n < (1 : ℤ) := by exact_mod_cast hlt
  omega

/-- Specialization of `kmStationaryDenom_ne_zero` to all natural-number lattice sites `n ∈ ℕ`. -/
theorem kmStationaryDenom_nat_ne_zero {ρ k t₀ ξ₀ : ℝ}
    (hk : 0 < k) (hδ : 1 < kmDelta ρ k)
    (hξ_lo : (k / 2) * kmWidthG ρ k < ξ₀)
    (hξ_hi : ξ₀ < k - (k / 2) * kmWidthG ρ k) (n : ℕ) (t : ℝ) :
    kmStationaryDenom ρ k t₀ ξ₀ (n : ℤ) t ≠ 0 :=
  kmStationaryDenom_ne_zero hk hδ hξ_lo hξ_hi (n : ℤ) t

/-- Global regularity theorem: under `0 < ρ < 1`, `0 < k`, `kmDelta ρ k > 1`, and
`(k / 2) g(ρ, k) < ξ₀ < k - (k / 2) g(ρ, k)`, `kmStationary` solves `IsDefocusingAL` on `ℤ × ℝ`. -/
theorem isDefocusingAL_kmStationary {ρ k t₀ ξ₀ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hk : 0 < k) (hδ : 1 < kmDelta ρ k)
    (hξ_lo : (k / 2) * kmWidthG ρ k < ξ₀)
    (hξ_hi : ξ₀ < k - (k / 2) * kmWidthG ρ k) :
    IsDefocusingAL (kmStationary ρ k t₀ ξ₀) := by
  rw [← kmCompact2_zero_eq_kmStationary, isDefocusingAL_iff]
  intro n t
  have hden_eq : ∀ m : ℤ, kmCompactDenom ρ 0 k t₀ ξ₀ m t = kmStationaryDenom ρ k t₀ ξ₀ m t :=
    fun m ↦ by simp [kmCompactDenom_apply, kmStationaryDenom_apply]
  refine isDefocusingALAt_kmCompact2 hρ0 hρ1 hδ ?_ ?_ ?_ <;>
    (rw [hden_eq]; exact kmStationaryDenom_ne_zero hk hδ hξ_lo hξ_hi _ t)

/-- Midpoint-shift corollary: whenever `0 < ρ < 1`, `0 < k`, `kmDelta ρ k > 1`, and
`kmWidthG ρ k < 1`, `kmStationary ρ k t₀ (k / 2)` solves `IsDefocusingAL` globally on `ℤ × ℝ`. -/
theorem isDefocusingAL_kmStationary_half {ρ k t₀ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hk : 0 < k) (hδ : 1 < kmDelta ρ k) (hg : kmWidthG ρ k < 1) :
    IsDefocusingAL (kmStationary ρ k t₀ (k / 2)) :=
  isDefocusingAL_kmStationary hρ0 hρ1 hk hδ (by nlinarith) (by nlinarith)

/-- Strict positivity `0 < kmSigmaI ρ 0 k` of the temporal breather frequency in the KM regime. -/
theorem kmSigmaI_zero_pos {ρ k : ℝ} (hρ0 : 0 < ρ) (hδ : 1 < kmDelta ρ k) :
    0 < kmSigmaI ρ 0 k := by
  rw [kmSigmaI_apply, Real.cos_zero, mul_one]
  have hsh : 0 < Real.sinh (2 * kmPhi ρ k) := Real.sinh_pos_iff.mpr (by linarith [kmPhi_pos hδ])
  positivity

/-- Exact temporal periodicity of `‖kmStationary ρ k t₀ ξ₀ n t‖` with period
`2 π / kmSigmaI ρ 0 k`. -/
theorem norm_kmStationary_periodic {ρ k t₀ ξ₀ : ℝ} (hρ0 : 0 < ρ) (hδ : 1 < kmDelta ρ k)
    (n : ℤ) (t : ℝ) :
    ‖kmStationary ρ k t₀ ξ₀ n (t + 2 * Real.pi / kmSigmaI ρ 0 k)‖ =
      ‖kmStationary ρ k t₀ ξ₀ n t‖ := by
  have hσ_ne : kmSigmaI ρ 0 k ≠ 0 := (kmSigmaI_zero_pos hρ0 hδ).ne'
  have harg : kmSigmaI ρ 0 k * (t + 2 * Real.pi / kmSigmaI ρ 0 k - t₀) =
      kmSigmaI ρ 0 k * (t - t₀) + 2 * Real.pi := by field_simp [hσ_ne]; ring
  simp only [kmStationary_apply, norm_mul, norm_planeWaveAL, kmStationaryDenom_apply, harg,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma tendsto_kmStationary_of_inv_zero {ρ k t₀ ξ₀ t : ℝ} {l : Filter ℤ}
    (hinv : Tendsto (fun n : ℤ ↦ (kmStationaryDenom ρ k t₀ ξ₀ n t)⁻¹) l (nhds 0)) :
    Tendsto (fun n : ℤ ↦ kmStationary ρ k t₀ ξ₀ n t) l (nhds (planeWaveAL ρ 0 0 t)) := by
  set num : ℂ := 2 * ((Real.cosh (k / 2) / Real.tanh (kmPhi ρ k) : ℝ) : ℂ) *
    (((Real.cos (kmSigmaI ρ 0 k * (t - t₀)) * Real.cosh (kmPhi ρ k) : ℝ) : ℂ) +
      I * ((Real.sin (kmSigmaI ρ 0 k * (t - t₀)) * Real.sinh (kmPhi ρ k) : ℝ) : ℂ))
  have heq : (fun n : ℤ ↦ kmStationary ρ k t₀ ξ₀ n t) =
      fun n : ℤ ↦ planeWaveAL ρ 0 0 t *
        (1 + num * (((kmStationaryDenom ρ k t₀ ξ₀ n t)⁻¹ : ℝ) : ℂ)) := by
    ext n
    rw [kmStationary_apply, show planeWaveAL ρ 0 n t = planeWaveAL ρ 0 0 t by simp,
      div_eq_mul_inv, ← Complex.ofReal_inv]
  rw [heq]
  have h0C : Tendsto (fun n : ℤ ↦ (((kmStationaryDenom ρ k t₀ ξ₀ n t)⁻¹ : ℝ) : ℂ)) l
      (nhds (0 : ℂ)) := by
    rw [← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hinv
  have hbr := (tendsto_const_nhds (x := (1 : ℂ))).add (h0C.const_mul num)
  simp only [mul_zero, add_zero] at hbr
  have hmul := hbr.const_mul (planeWaveAL ρ 0 0 t)
  rwa [mul_one] at hmul

/-- Positive spatial homoclinic limit: as `n → +∞`, `kmStationary ρ k t₀ ξ₀ n t` converges to
`planeWaveAL ρ 0 0 t`. -/
theorem tendsto_kmStationary_atTop {ρ k t₀ ξ₀ : ℝ} (hk : 0 < k) (t : ℝ) :
    Tendsto (fun n : ℤ ↦ kmStationary ρ k t₀ ξ₀ n t) atTop (nhds (planeWaveAL ρ 0 0 t)) := by
  have hlin : Tendsto (fun n : ℤ ↦ k * (n : ℝ) - ξ₀) atTop atTop :=
    ((tendsto_intCast_atTop_atTop (R := ℝ)).const_mul_atTop hk).atTop_add tendsto_const_nhds
  have hden : Tendsto (fun n : ℤ ↦ kmStationaryDenom ρ k t₀ ξ₀ n t) atTop atTop := by
    unfold kmStationaryDenom
    exact (Real.sinhOrderIso.tendsto_atTop.comp hlin).atTop_add tendsto_const_nhds
  exact tendsto_kmStationary_of_inv_zero (tendsto_inv_atTop_zero.comp hden)

/-- Negative spatial homoclinic limit: as `n → -∞`, `kmStationary ρ k t₀ ξ₀ n t` converges to
`planeWaveAL ρ 0 0 t`. -/
theorem tendsto_kmStationary_atBot {ρ k t₀ ξ₀ : ℝ} (hk : 0 < k) (t : ℝ) :
    Tendsto (fun n : ℤ ↦ kmStationary ρ k t₀ ξ₀ n t) atBot (nhds (planeWaveAL ρ 0 0 t)) := by
  have hcast : Tendsto (fun n : ℤ ↦ ((-n : ℤ) : ℝ)) atBot atTop :=
    (tendsto_intCast_atTop_atTop (R := ℝ)).comp Filter.tendsto_neg_atBot_atTop
  have hlin := (hcast.const_mul_atTop hk).atTop_add (tendsto_const_nhds (x := ξ₀))
  have hneg_den : Tendsto (fun n : ℤ ↦ -kmStationaryDenom ρ k t₀ ξ₀ n t) atBot atTop := by
    have heq : (fun n : ℤ ↦ -kmStationaryDenom ρ k t₀ ξ₀ n t) =
        fun n : ℤ ↦ Real.sinh (k * ((-n : ℤ) : ℝ) + ξ₀) +
          Real.cosh (k / 2) / Real.sinh (kmPhi ρ k) * Real.cos (kmSigmaI ρ 0 k * (t - t₀)) := by
      ext n
      rw [kmStationaryDenom_apply,
        show k * ((-n : ℤ) : ℝ) + ξ₀ = -(k * (n : ℝ) - ξ₀) by push_cast; ring, Real.sinh_neg]
      ring
    rw [heq]
    exact (Real.sinhOrderIso.tendsto_atTop.comp hlin).atTop_add tendsto_const_nhds
  have hinv : Tendsto (fun n : ℤ ↦ (kmStationaryDenom ρ k t₀ ξ₀ n t)⁻¹) atBot (nhds 0) := by
    have hcomp := (tendsto_inv_atTop_zero.comp hneg_den).neg
    simpa only [Function.comp_def, ← inv_neg, neg_neg, neg_zero] using hcomp
  exact tendsto_kmStationary_of_inv_zero hinv

/-- Homoclinic amplitude limit `‖kmStationary ρ k t₀ ξ₀ n t‖ → ρ` as `n → +∞` for `0 ≤ ρ`, `0 < k`.
-/
theorem tendsto_norm_kmStationary_atTop {ρ k t₀ ξ₀ : ℝ} (hρ0 : 0 ≤ ρ) (hk : 0 < k) (t : ℝ) :
    Tendsto (fun n : ℤ ↦ ‖kmStationary ρ k t₀ ξ₀ n t‖) atTop (nhds ρ) := by
  have h := continuous_norm.continuousAt.tendsto.comp
    (tendsto_kmStationary_atTop (ρ := ρ) (t₀ := t₀) (ξ₀ := ξ₀) hk t)
  rwa [norm_planeWaveAL, abs_of_nonneg hρ0] at h

/-- Homoclinic amplitude limit `‖kmStationary ρ k t₀ ξ₀ n t‖ → ρ` as `n → -∞` for `0 ≤ ρ`, `0 < k`.
-/
theorem tendsto_norm_kmStationary_atBot {ρ k t₀ ξ₀ : ℝ} (hρ0 : 0 ≤ ρ) (hk : 0 < k) (t : ℝ) :
    Tendsto (fun n : ℤ ↦ ‖kmStationary ρ k t₀ ξ₀ n t‖) atBot (nhds ρ) := by
  have h := continuous_norm.continuousAt.tendsto.comp
    (tendsto_kmStationary_atBot (ρ := ρ) (t₀ := t₀) (ξ₀ := ξ₀) hk t)
  rwa [norm_planeWaveAL, abs_of_nonneg hρ0] at h

/-- Concrete joint parameter verification for `ρ = 1 / 5`, `k = 19 / 10`, `ξ₀ = 19 / 20`: all
background, supercriticality, sub-unit width, and lattice-centering hypotheses hold simultaneously.
-/
theorem km_concrete_joint_regularity :
    (0 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < 1 ∧ (0 : ℝ) < 19 / 10 ∧
      1 < kmDelta (1 / 5) (19 / 10) ∧
      kmWidthG (1 / 5) (19 / 10) < 1 ∧
      ((19 / 10 : ℝ) / 2) * kmWidthG (1 / 5) (19 / 10) < 19 / 20 ∧
      (19 / 20 : ℝ) < 19 / 10 - ((19 / 10 : ℝ) / 2) * kmWidthG (1 / 5) (19 / 10) := by
  have habs : |(19 / 10 : ℝ)| / 2 = 19 / 20 := by norm_num
  have hS : (19 / 20 : ℝ) < Real.sinh (19 / 20) := Real.self_lt_sinh_iff.mpr (by norm_num)
  have hsqrt : (4 / 5 : ℝ) < √(1 - (1 / 5 : ℝ) ^ 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hδ : 1 < kmDelta (1 / 5) (19 / 10) := by
    rw [kmDelta_apply, habs]
    have h4 : (4 : ℝ) < √(1 - (1 / 5 : ℝ) ^ 2) / (1 / 5) := by linarith
    nlinarith
  have hg : kmWidthG (1 / 5) (19 / 10) < 1 := by
    rw [kmWidthG_apply, show (19 / 10 : ℝ) / 2 = 19 / 20 by norm_num]
    set S := Real.sinh (19 / 20)
    set C := Real.cosh (19 / 20)
    set sφ := Real.sinh (kmPhi (1 / 5) (19 / 10))
    have hsφ_pos : 0 < sφ := sinh_kmPhi_pos hδ
    have hS_pos : 0 < S := by linarith
    have hS2 : (361 / 400 : ℝ) < S ^ 2 := by nlinarith
    have hC_sq : C ^ 2 = 1 + S ^ 2 := Real.cosh_sq' (19 / 20)
    have hsφ_sq : sφ ^ 2 = 24 * S ^ 2 - 1 := by
      dsimp only [sφ]
      rw [sinh_kmPhi, Real.sq_sqrt (by nlinarith), kmDelta_apply, habs,
        mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      ring
    have hlt_sq : C ^ 2 < (S * sφ) ^ 2 := by rw [mul_pow, hC_sq, hsφ_sq]; nlinarith [hS2]
    have hdiv_lt : C / sφ < S :=
      (div_lt_iff₀ hsφ_pos).mpr (lt_of_pow_lt_pow_left₀ 2 (mul_pos hS_pos hsφ_pos).le hlt_sq)
    have har_lt : Real.arsinh (C / sφ) < 19 / 20 := by
      rw [← Real.arsinh_sinh (19 / 20)]; exact Real.arsinh_lt_arsinh.mpr hdiv_lt
    linarith
  exact ⟨by norm_num, by norm_num, by norm_num, hδ, hg, by linarith, by linarith⟩

/-- Non-vacuous global solution witness for `ρ = 1 / 5`, `k = 19 / 10`, `ξ₀ = 19 / 20`. -/
theorem isDefocusingAL_kmStationary_concrete (t₀ : ℝ) :
    IsDefocusingAL (kmStationary (1 / 5) (19 / 10) t₀ (19 / 20)) := by
  rcases km_concrete_joint_regularity with ⟨hρ0, hρ1, hk, hδ, _, hlo, hhi⟩
  exact isDefocusingAL_kmStationary hρ0 hρ1 hk hδ hlo hhi

/-! ### Critical limits `δ → 1`: rational-hyperbolic singular wave and dark soliton -/

/-- Critical wavenumber `k̃ = 2 arsinh(ρ / √(1 - ρ²))` at the `δ = 1` threshold. -/
noncomputable def criticalK (ρ : ℝ) : ℝ := 2 * Real.arsinh (ρ / √(1 - ρ ^ 2))

@[simp] theorem criticalK_apply (ρ : ℝ) : criticalK ρ = 2 * Real.arsinh (ρ / √(1 - ρ ^ 2)) := by
  rfl

/-- Strict positivity `0 < criticalK ρ` on `0 < ρ < 1`. -/
theorem criticalK_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < criticalK ρ := by
  rw [criticalK_apply]
  have har : 0 < Real.arsinh (ρ / √(1 - ρ ^ 2)) :=
    Real.arsinh_pos_iff.mpr (div_pos hρ0 (Real.sqrt_pos.mpr (by nlinarith)))
  linarith

/-- Half-angle hyperbolic sine `sinh(k̃ / 2) = ρ / √(1 - ρ²)`. -/
theorem sinh_criticalK_div_two (ρ : ℝ) : Real.sinh (criticalK ρ / 2) = ρ / √(1 - ρ ^ 2) := by
  rw [criticalK_apply, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]

/-- Half-angle hyperbolic cosine `cosh(k̃ / 2) = 1 / √(1 - ρ²)` on `0 < ρ < 1`. -/
theorem cosh_criticalK_div_two {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Real.cosh (criticalK ρ / 2) = 1 / √(1 - ρ ^ 2) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  rw [criticalK_apply, mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_arsinh, div_pow,
    Real.sq_sqrt h1.le, show 1 + ρ ^ 2 / (1 - ρ ^ 2) = 1 / (1 - ρ ^ 2) by field_simp [h1.ne']; ring,
    Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Full-angle hyperbolic sine `sinh(k̃) = 2 ρ / (1 - ρ²)` on `0 < ρ < 1`. -/
theorem sinh_criticalK {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Real.sinh (criticalK ρ) = 2 * ρ / (1 - ρ ^ 2) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  rw [show criticalK ρ = 2 * (criticalK ρ / 2) by ring, Real.sinh_two_mul,
    sinh_criticalK_div_two, cosh_criticalK_div_two hρ0 hρ1]
  calc 2 * (ρ / √(1 - ρ ^ 2)) * (1 / √(1 - ρ ^ 2))
      = 2 * ρ / (√(1 - ρ ^ 2) * √(1 - ρ ^ 2)) := by ring
    _ = 2 * ρ / (1 - ρ ^ 2) := by rw [Real.mul_self_sqrt h1.le]

/-- Full-angle hyperbolic cosine `cosh(k̃) = (1 + ρ²) / (1 - ρ²)` on `0 < ρ < 1`. -/
theorem cosh_criticalK {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Real.cosh (criticalK ρ) = (1 + ρ ^ 2) / (1 - ρ ^ 2) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  rw [show criticalK ρ = 2 * (criticalK ρ / 2) by ring, Real.cosh_two_mul,
    cosh_criticalK_div_two hρ0 hρ1, sinh_criticalK_div_two, div_pow, div_pow, Real.sq_sqrt h1.le]
  field_simp [h1.ne']

/-- At `k = criticalK ρ`, `kmDelta ρ (criticalK ρ) = 1`. -/
theorem kmDelta_criticalK {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : kmDelta ρ (criticalK ρ) = 1 := by
  have hs_ne : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  rw [kmDelta_apply, abs_of_pos (criticalK_pos hρ0 hρ1), sinh_criticalK_div_two]
  field_simp [hρ0.ne', hs_ne]

/-- Numerator `g_n^{(s)}(t)` of the singular-domain critical limit. -/
noncomputable def criticalSingularG (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  ((√(1 - ρ ^ 2) * Real.sinh (criticalK ρ * (n : ℝ) - 4 * ρ * Real.sin k₀ * t) +
      4 * ρ ^ 2 * t * Real.cos k₀ : ℝ) : ℂ) - 2 * I

@[simp] theorem criticalSingularG_apply (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) :
    criticalSingularG ρ k₀ n t =
      ((√(1 - ρ ^ 2) * Real.sinh (criticalK ρ * (n : ℝ) - 4 * ρ * Real.sin k₀ * t) +
          4 * ρ ^ 2 * t * Real.cos k₀ : ℝ) : ℂ) - 2 * I := by rfl

/-- Real denominator `f_n^{(s)}(t)` of the singular-domain critical limit. -/
noncomputable def criticalSingularF (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  √(1 - ρ ^ 2) * Real.sinh (criticalK ρ * (n : ℝ) - 4 * ρ * Real.sin k₀ * t) -
    4 * ρ ^ 2 * Real.cos k₀ * t

@[simp] theorem criticalSingularF_apply (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) :
    criticalSingularF ρ k₀ n t =
      √(1 - ρ ^ 2) * Real.sinh (criticalK ρ * (n : ℝ) - 4 * ρ * Real.sin k₀ * t) -
        4 * ρ ^ 2 * Real.cos k₀ * t := by rfl

/-- Rational-hyperbolic critical solution `q_n^{(s)}(t)`. -/
noncomputable def criticalSingularSol (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  scalarHirotaAnsatz ρ k₀ (criticalSingularG ρ k₀) (criticalSingularF ρ k₀) n t

@[simp] theorem criticalSingularSol_apply (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) :
    criticalSingularSol ρ k₀ n t =
      scalarHirotaAnsatz ρ k₀ (criticalSingularG ρ k₀) (criticalSingularF ρ k₀) n t := by rfl

/-- Zero-wavenumber (`k₀ = 0`) specialization of `criticalSingularSol`. -/
theorem criticalSingularSol_zero_eq (ρ : ℝ) (n : ℤ) (t : ℝ) :
    criticalSingularSol ρ 0 n t =
      (ρ : ℂ) * Complex.exp (2 * I * ((1 - ρ ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
        ((((√(1 - ρ ^ 2) * Real.sinh (criticalK ρ * (n : ℝ)) + 4 * ρ ^ 2 * t : ℝ) : ℂ) -
            2 * I) /
          ((√(1 - ρ ^ 2) * Real.sinh (criticalK ρ * (n : ℝ)) - 4 * ρ ^ 2 * t : ℝ) : ℂ)) := by
  simp only [criticalSingularSol_apply, scalarHirotaAnsatz_apply, planeWaveAL_apply,
    planeWaveDispersion_apply, criticalSingularG_apply, criticalSingularF_apply,
    Real.sin_zero, Real.cos_zero, Complex.ofReal_zero, zero_mul, zero_add, mul_zero, sub_zero,
    mul_one]
  congr 3; push_cast; ring

private lemma hasDerivAt_criticalSingularF (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (criticalSingularF ρ k₀ n)
      (√(1 - ρ ^ 2) * (Real.cosh (criticalK ρ * (n : ℝ) - 4 * ρ * Real.sin k₀ * t) *
          (-4 * ρ * Real.sin k₀)) - 4 * ρ ^ 2 * Real.cos k₀) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ criticalK ρ * (n : ℝ) - 4 * ρ * Real.sin k₀ * s)
      (-4 * ρ * Real.sin k₀) t := by
    simpa using ((hasDerivAt_id t).const_mul (4 * ρ * Real.sin k₀)).const_sub
      (criticalK ρ * (n : ℝ))
  have h2 : HasDerivAt (fun s : ℝ ↦ 4 * ρ ^ 2 * Real.cos k₀ * s) (4 * ρ ^ 2 * Real.cos k₀) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (4 * ρ ^ 2 * Real.cos k₀)
  exact (hlin.sinh.const_mul √(1 - ρ ^ 2)).sub h2

private lemma hasDerivAt_criticalSingularG (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (criticalSingularG ρ k₀ n)
      (((√(1 - ρ ^ 2) * (Real.cosh (criticalK ρ * (n : ℝ) - 4 * ρ * Real.sin k₀ * t) *
          (-4 * ρ * Real.sin k₀)) + 4 * ρ ^ 2 * Real.cos k₀ : ℝ) : ℂ)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ criticalK ρ * (n : ℝ) - 4 * ρ * Real.sin k₀ * s)
      (-4 * ρ * Real.sin k₀) t := by
    simpa using ((hasDerivAt_id t).const_mul (4 * ρ * Real.sin k₀)).const_sub
      (criticalK ρ * (n : ℝ))
  have h2 : HasDerivAt (fun s : ℝ ↦ 4 * ρ ^ 2 * s * Real.cos k₀) (4 * ρ ^ 2 * Real.cos k₀) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul (4 * ρ ^ 2)).mul_const (Real.cos k₀)
  exact ((hlin.sinh.const_mul √(1 - ρ ^ 2)).add h2).ofReal_comp.sub_const (2 * I)

private lemma crit_sing_h1_zero {ρ s sh ch sk ck ck₀ sk₀ t : ℝ}
    (hs : s ^ 2 = 1 - ρ ^ 2) (hsk : (1 - ρ ^ 2) * sk = 2 * ρ)
    (hck : (1 - ρ ^ 2) * ck = 1 + ρ ^ 2) (hhyp : ch ^ 2 - sh ^ 2 = 1) :
    let f0 : ℂ := ((s * sh - 4 * ρ ^ 2 * ck₀ * t : ℝ) : ℂ)
    let fp : ℂ := ((s * (sh * ck + ch * sk) - 4 * ρ ^ 2 * ck₀ * t : ℝ) : ℂ)
    let fm : ℂ := ((s * (sh * ck - ch * sk) - 4 * ρ ^ 2 * ck₀ * t : ℝ) : ℂ)
    let g0 : ℂ := ((s * sh + 4 * ρ ^ 2 * t * ck₀ : ℝ) : ℂ) - 2 * I
    let gp : ℂ := ((s * (sh * ck + ch * sk) + 4 * ρ ^ 2 * t * ck₀ : ℝ) : ℂ) - 2 * I
    let gm : ℂ := ((s * (sh * ck - ch * sk) + 4 * ρ ^ 2 * t * ck₀ : ℝ) : ℂ) - 2 * I
    let dg : ℂ := ((s * (ch * (-4 * ρ * sk₀)) + 4 * ρ ^ 2 * ck₀ : ℝ) : ℂ)
    let df : ℂ := ((s * (ch * (-4 * ρ * sk₀)) - 4 * ρ ^ 2 * ck₀ : ℝ) : ℂ)
    I * (dg * f0 - df * g0) + ((1 - ρ ^ 2 : ℝ) : ℂ) *
      (((ck₀ : ℂ) + I * (sk₀ : ℂ)) * gp * fm +
        ((ck₀ : ℂ) - I * (sk₀ : ℂ)) * gm * fp - 2 * (ck₀ : ℂ) * g0 * f0) = 0 := by
  dsimp only
  apply Complex.ext <;> { simp [sq]; grind }

/-- Exact satisfaction `H₁[g^{(s)}, f^{(s)}] = 0` for the critical singular pair on `0 < ρ < 1`. -/
theorem scalarHirotaH1_criticalSingular {ρ : ℝ} (k₀ : ℝ) (n : ℤ) (t : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    scalarHirotaH1 ρ k₀ (criticalSingularG ρ k₀) (criticalSingularF ρ k₀) n t = 0 := by
  rw [scalarHirotaH1_apply, (hasDerivAt_criticalSingularG ρ k₀ n t).deriv,
    (hasDerivAt_criticalSingularF ρ k₀ n t).deriv, exp_I_mul_ofReal, exp_neg_I_mul_ofReal]
  simp only [criticalSingularG_apply, criticalSingularF_apply]
  set Ξ := criticalK ρ * (n : ℝ) - 4 * ρ * Real.sin k₀ * t
  have hsh_p : Real.sinh (criticalK ρ * ((n + 1 : ℤ) : ℝ) - 4 * ρ * Real.sin k₀ * t) =
      Real.sinh Ξ * Real.cosh (criticalK ρ) + Real.cosh Ξ * Real.sinh (criticalK ρ) := by
    rw [show criticalK ρ * ((n + 1 : ℤ) : ℝ) - 4 * ρ * Real.sin k₀ * t = Ξ + criticalK ρ by
      simp only [Ξ]; push_cast; ring, Real.sinh_add]
  have hsh_m : Real.sinh (criticalK ρ * ((n - 1 : ℤ) : ℝ) - 4 * ρ * Real.sin k₀ * t) =
      Real.sinh Ξ * Real.cosh (criticalK ρ) - Real.cosh Ξ * Real.sinh (criticalK ρ) := by
    rw [show criticalK ρ * ((n - 1 : ℤ) : ℝ) - 4 * ρ * Real.sin k₀ * t = Ξ - criticalK ρ by
      simp only [Ξ]; push_cast; ring, Real.sinh_sub]
  rw [hsh_p, hsh_m]
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  exact crit_sing_h1_zero (Real.sq_sqrt h1.le)
    (by rw [sinh_criticalK hρ0 hρ1, mul_div_cancel₀ _ h1.ne'])
    (by rw [cosh_criticalK hρ0 hρ1, mul_div_cancel₀ _ h1.ne'])
    (Real.cosh_sq_sub_sinh_sq Ξ)

/-- Exact satisfaction `H₂[g^{(s)}, f^{(s)}] = 0` for the critical singular pair on `0 < ρ < 1`. -/
theorem scalarHirotaH2_criticalSingular {ρ : ℝ} (k₀ : ℝ) (n : ℤ) (t : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    scalarHirotaH2 ρ (criticalSingularG ρ k₀) (criticalSingularF ρ k₀) n t = 0 := by
  rw [scalarHirotaH2_apply, criticalSingularG_apply]
  set Ξ := criticalK ρ * (n : ℝ) - 4 * ρ * Real.sin k₀ * t
  have hnorm : ‖((√(1 - ρ ^ 2) * Real.sinh Ξ + 4 * ρ ^ 2 * t * Real.cos k₀ : ℝ) : ℂ) - 2 * I‖ ^ 2 =
      (√(1 - ρ ^ 2) * Real.sinh Ξ + 4 * ρ ^ 2 * t * Real.cos k₀) ^ 2 + (-2) ^ 2 := by
    rw [show ((√(1 - ρ ^ 2) * Real.sinh Ξ + 4 * ρ ^ 2 * t * Real.cos k₀ : ℝ) : ℂ) - 2 * I =
        ((√(1 - ρ ^ 2) * Real.sinh Ξ + 4 * ρ ^ 2 * t * Real.cos k₀ : ℝ) : ℂ) + I * ((-2 : ℝ) : ℂ)
      by push_cast; ring, norm_sq_ofReal_add_I_mul_ofReal]
  rw [hnorm]
  simp only [criticalSingularF_apply]
  have hsh_p : Real.sinh (criticalK ρ * ((n + 1 : ℤ) : ℝ) - 4 * ρ * Real.sin k₀ * t) =
      Real.sinh Ξ * Real.cosh (criticalK ρ) + Real.cosh Ξ * Real.sinh (criticalK ρ) := by
    rw [show criticalK ρ * ((n + 1 : ℤ) : ℝ) - 4 * ρ * Real.sin k₀ * t = Ξ + criticalK ρ by
      simp only [Ξ]; push_cast; ring, Real.sinh_add]
  have hsh_m : Real.sinh (criticalK ρ * ((n - 1 : ℤ) : ℝ) - 4 * ρ * Real.sin k₀ * t) =
      Real.sinh Ξ * Real.cosh (criticalK ρ) - Real.cosh Ξ * Real.sinh (criticalK ρ) := by
    rw [show criticalK ρ * ((n - 1 : ℤ) : ℝ) - 4 * ρ * Real.sin k₀ * t = Ξ - criticalK ρ by
      simp only [Ξ]; push_cast; ring, Real.sinh_sub]
  rw [hsh_p, hsh_m]
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hs_sq : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
  have hsk : (1 - ρ ^ 2) * Real.sinh (criticalK ρ) = 2 * ρ := by
    rw [sinh_criticalK hρ0 hρ1, mul_div_cancel₀ _ h1.ne']
  have hck : (1 - ρ ^ 2) * Real.cosh (criticalK ρ) = 1 + ρ ^ 2 := by
    rw [cosh_criticalK hρ0 hρ1, mul_div_cancel₀ _ h1.ne']
  have hhyp : Real.cosh Ξ ^ 2 - Real.sinh Ξ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq Ξ
  apply mul_right_cancel₀ h1.ne'
  rw [zero_mul]
  grind

/-- Pointwise solution theorem for `criticalSingularSol` wherever `criticalSingularF` is nonzero at
`n - 1, n, n + 1`. -/
theorem isDefocusingALAt_criticalSingularSol {ρ k₀ : ℝ} {n : ℤ} {t : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hfm : criticalSingularF ρ k₀ (n - 1) t ≠ 0) (hfn : criticalSingularF ρ k₀ n t ≠ 0)
    (hfp : criticalSingularF ρ k₀ (n + 1) t ≠ 0) :
    IsDefocusingALAt (criticalSingularSol ρ k₀) n t :=
  isDefocusingALAt_scalarHirotaAnsatz
    (hasDerivAt_criticalSingularG ρ k₀ n t).differentiableAt
    (hasDerivAt_criticalSingularF ρ k₀ n t).differentiableAt hfm hfn hfp
    (scalarHirotaH1_criticalSingular k₀ n t hρ0 hρ1)
    (scalarHirotaH2_criticalSingular k₀ n t hρ0 hρ1)

/-- Exact finite-time singularity characterization for `criticalSingularF ρ 0 n t = 0`. -/
theorem criticalSingularF_zero_eq_zero_iff {ρ : ℝ} (hρ0 : 0 < ρ) (n : ℤ) (t : ℝ) :
    criticalSingularF ρ 0 n t = 0 ↔
      t = √(1 - ρ ^ 2) * Real.sinh (criticalK ρ * (n : ℝ)) / (4 * ρ ^ 2) := by
  have h4 : 4 * ρ ^ 2 ≠ 0 := by positivity
  simp only [criticalSingularF_apply, Real.sin_zero, Real.cos_zero, mul_zero, zero_mul, sub_zero,
    mul_one, sub_eq_zero]
  exact ⟨fun h ↦ by rw [h, mul_div_cancel_left₀ _ h4],
    fun ht ↦ by rw [ht, mul_div_cancel₀ _ h4]⟩

/-- Finite-time blowup of the `k₀ = 0` rational-hyperbolic critical limit at every site `n ∈ ℤ`. -/
theorem criticalSingularF_zero_has_singularity {ρ : ℝ} (hρ0 : 0 < ρ) (n : ℤ) :
    ∃ t : ℝ, criticalSingularF ρ 0 n t = 0 :=
  ⟨√(1 - ρ ^ 2) * Real.sinh (criticalK ρ * (n : ℝ)) / (4 * ρ ^ 2),
    (criticalSingularF_zero_eq_zero_iff hρ0 n _).mpr rfl⟩

/-- Critical dark-soliton velocity `σ̃ = 2(1 - ρ²) sinh(k̃) sin k₀`. -/
noncomputable def criticalSigma (ρ k₀ : ℝ) : ℝ :=
  2 * (1 - ρ ^ 2) * Real.sinh (criticalK ρ) * Real.sin k₀

@[simp] theorem criticalSigma_apply (ρ k₀ : ℝ) :
    criticalSigma ρ k₀ = 2 * (1 - ρ ^ 2) * Real.sinh (criticalK ρ) * Real.sin k₀ := by rfl

/-- Simplified closed form `criticalSigma ρ k₀ = 4 ρ sin k₀` on `0 < ρ < 1`. -/
theorem criticalSigma_eq {ρ : ℝ} (k₀ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    criticalSigma ρ k₀ = 4 * ρ * Real.sin k₀ := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  rw [criticalSigma_apply, sinh_criticalK hρ0 hρ1]; field_simp [h1]; ring

/-- Regular-domain critical dark soliton
`q_n^{(r)}(t) = planeWaveAL ρ k₀ n t * tanh((k̃ n - σ̃ t) / 2)`. -/
noncomputable def criticalRegularSol (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  planeWaveAL ρ k₀ n t * (Real.tanh ((criticalK ρ * (n : ℝ) - criticalSigma ρ k₀ * t) / 2) : ℂ)

@[simp] theorem criticalRegularSol_apply (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) :
    criticalRegularSol ρ k₀ n t =
      planeWaveAL ρ k₀ n t *
        (Real.tanh ((criticalK ρ * (n : ℝ) - criticalSigma ρ k₀ * t) / 2) : ℂ) := by rfl

private lemma crit_reg_h1_zero {ρ su cu sk ck ck₀ sk₀ : ℝ}
    (hsk2 : (1 - ρ ^ 2) * sk ^ 2 = ρ ^ 2) (hck2 : (1 - ρ ^ 2) * ck ^ 2 = 1)
    (hprod : (1 - ρ ^ 2) * (sk * ck) = ρ) (hhyp : cu ^ 2 - su ^ 2 = 1) :
    I * (((cu * (-(4 * ρ * sk₀) / 2) : ℝ) : ℂ) * (cu : ℂ) -
        ((su * (-(4 * ρ * sk₀) / 2) : ℝ) : ℂ) * (su : ℂ)) +
      ((1 - ρ ^ 2 : ℝ) : ℂ) *
        (((ck₀ : ℂ) + I * (sk₀ : ℂ)) * ((su * ck + cu * sk : ℝ) : ℂ) *
            ((cu * ck - su * sk : ℝ) : ℂ) +
          ((ck₀ : ℂ) - I * (sk₀ : ℂ)) * ((su * ck - cu * sk : ℝ) : ℂ) *
            ((cu * ck + su * sk : ℝ) : ℂ) -
          2 * (ck₀ : ℂ) * (su : ℂ) * (cu : ℂ)) = 0 := by
  apply Complex.ext <;> { simp [sq]; grind }

/-- Global solution theorem: for `0 < ρ < 1` and all `k₀ ∈ ℝ`, `criticalRegularSol ρ k₀` satisfies
`IsDefocusingAL` globally on `ℤ × ℝ`. -/
theorem isDefocusingAL_criticalRegularSol {ρ : ℝ} (k₀ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsDefocusingAL (criticalRegularSol ρ k₀) := by
  set g : ℤ → ℝ → ℂ := fun n t ↦
    (Real.sinh ((criticalK ρ * (n : ℝ) - criticalSigma ρ k₀ * t) / 2) : ℂ)
  set f : ℤ → ℝ → ℝ := fun n t ↦
    Real.cosh ((criticalK ρ * (n : ℝ) - criticalSigma ρ k₀ * t) / 2)
  have hansatz : criticalRegularSol ρ k₀ = scalarHirotaAnsatz ρ k₀ g f := by
    ext n t; simp [criticalRegularSol_apply, scalarHirotaAnsatz_apply, g, f,
      Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
  rw [hansatz]
  have hlin : ∀ (n : ℤ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ (criticalK ρ * (n : ℝ) - criticalSigma ρ k₀ * s) / 2)
        (-criticalSigma ρ k₀ / 2) t := fun n t ↦ by
    simpa [neg_div] using
      (((hasDerivAt_id t).const_mul (criticalSigma ρ k₀)).const_sub
        (criticalK ρ * (n : ℝ))).div_const 2
  have hdf := fun n t ↦ (hlin n t).cosh
  have hdg := fun n t ↦ (hlin n t).sinh.ofReal_comp
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hsk2 : (1 - ρ ^ 2) * Real.sinh (criticalK ρ / 2) ^ 2 = ρ ^ 2 := by
    rw [sinh_criticalK_div_two, div_pow, Real.sq_sqrt h1.le, mul_div_cancel₀ _ h1.ne']
  have hck2 : (1 - ρ ^ 2) * Real.cosh (criticalK ρ / 2) ^ 2 = 1 := by
    rw [cosh_criticalK_div_two hρ0 hρ1, div_pow, one_pow, Real.sq_sqrt h1.le,
      mul_div_cancel₀ _ h1.ne']
  refine isDefocusingAL_scalarHirotaAnsatz
    (fun n t ↦ (hdg n t).differentiableAt) (fun n t ↦ (hdf n t).differentiableAt)
    (fun _ _ ↦ (Real.cosh_pos _).ne') ?_ ?_
  · intro n t
    rw [scalarHirotaH1_apply, (hdg n t).deriv, (hdf n t).deriv,
      exp_I_mul_ofReal, exp_neg_I_mul_ofReal]
    simp only [g, f]
    set u := (criticalK ρ * (n : ℝ) - criticalSigma ρ k₀ * t) / 2
    rw [show (criticalK ρ * ((n + 1 : ℤ) : ℝ) - criticalSigma ρ k₀ * t) / 2 =
          u + criticalK ρ / 2 by simp only [u]; push_cast; ring,
      show (criticalK ρ * ((n - 1 : ℤ) : ℝ) - criticalSigma ρ k₀ * t) / 2 =
          u - criticalK ρ / 2 by simp only [u]; push_cast; ring,
      Real.sinh_add, Real.sinh_sub, Real.cosh_add, Real.cosh_sub, criticalSigma_eq k₀ hρ0 hρ1]
    have hprod : (1 - ρ ^ 2) * (Real.sinh (criticalK ρ / 2) * Real.cosh (criticalK ρ / 2)) =
        ρ := by
      rw [sinh_criticalK_div_two, cosh_criticalK_div_two hρ0 hρ1]
      calc (1 - ρ ^ 2) * (ρ / √(1 - ρ ^ 2) * (1 / √(1 - ρ ^ 2)))
          = (1 - ρ ^ 2) * ρ / (√(1 - ρ ^ 2) * √(1 - ρ ^ 2)) := by ring
        _ = ρ := by rw [Real.mul_self_sqrt h1.le, mul_div_cancel_left₀ _ h1.ne']
    exact crit_reg_h1_zero hsk2 hck2 hprod (Real.cosh_sq_sub_sinh_sq u)
  · intro n t
    rw [scalarHirotaH2_apply]
    simp only [g, f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    set u := (criticalK ρ * (n : ℝ) - criticalSigma ρ k₀ * t) / 2
    rw [show (criticalK ρ * ((n + 1 : ℤ) : ℝ) - criticalSigma ρ k₀ * t) / 2 =
          u + criticalK ρ / 2 by simp only [u]; push_cast; ring,
      show (criticalK ρ * ((n - 1 : ℤ) : ℝ) - criticalSigma ρ k₀ * t) / 2 =
          u - criticalK ρ / 2 by simp only [u]; push_cast; ring,
      Real.cosh_add, Real.cosh_sub]
    clear hlin hdf hdg hansatz g f
    grind

/-- At `k₀ = 0`, `criticalRegularSol` reduces to the stationary black soliton
`ρ e^{2 i (1 - ρ²) t} tanh(k̃ n / 2)`. -/
theorem criticalRegularSol_zero_eq (ρ : ℝ) (n : ℤ) (t : ℝ) :
    criticalRegularSol ρ 0 n t =
      (ρ : ℂ) * Complex.exp (2 * I * ((1 - ρ ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
        (Real.tanh (criticalK ρ * (n : ℝ) / 2) : ℂ) := by
  simp only [criticalRegularSol_apply, planeWaveAL_apply, planeWaveDispersion_apply,
    criticalSigma_apply, Real.sin_zero, Real.cos_zero, Complex.ofReal_zero, zero_mul, zero_add,
    mul_zero, sub_zero, mul_one]
  congr 3; push_cast; ring

/-- The literal `+σ̃ t` formula `ρ e^{i(k₀ n + ω₀ t)} tanh((k̃ n + σ̃ t) / 2)` with opposite
velocity sign inside `tanh`. -/
noncomputable def criticalRegularSolPrinted (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  planeWaveAL ρ k₀ n t * (Real.tanh ((criticalK ρ * (n : ℝ) + criticalSigma ρ k₀ * t) / 2) : ℂ)

@[simp] theorem criticalRegularSolPrinted_apply (ρ k₀ : ℝ) (n : ℤ) (t : ℝ) :
    criticalRegularSolPrinted ρ k₀ n t =
      planeWaveAL ρ k₀ n t *
        (Real.tanh ((criticalK ρ * (n : ℝ) + criticalSigma ρ k₀ * t) / 2) : ℂ) := by rfl

/-- Counterexample on `0 < ρ < 1` at `k₀ = π / 2`: `criticalRegularSolPrinted` with `+σ̃ t` fails
to satisfy `IsDefocusingAL`, confirming that the regular limit requires `-σ̃ t` as in
`criticalRegularSol`. -/
theorem not_isDefocusingAL_criticalRegularSolPrinted {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ¬ IsDefocusingAL (criticalRegularSolPrinted ρ (Real.pi / 2)) := by
  rw [isDefocusingAL_iff]
  intro h
  have h00 := h 0 0
  rw [isDefocusingALAt_iff] at h00
  rcases h00 with ⟨_, heq⟩
  have hdisp0 : planeWaveDispersion ρ (Real.pi / 2) = 0 := by
    simp [planeWaveDispersion_apply, Real.cos_pi_div_two]
  have hσ : criticalSigma ρ (Real.pi / 2) = 4 * ρ := by
    rw [criticalSigma_eq (Real.pi / 2) hρ0 hρ1, Real.sin_pi_div_two, mul_one]
  have hq0_fn : criticalRegularSolPrinted ρ (Real.pi / 2) 0 =
      fun s : ℝ ↦ ((ρ * (Real.sinh (2 * ρ * s) / Real.cosh (2 * ρ * s)) : ℝ) : ℂ) := by
    ext s
    rw [criticalRegularSolPrinted_apply, planeWaveAL_apply, hdisp0, hσ, Real.tanh_eq_sinh_div_cosh]
    have harg : (criticalK ρ * ((0 : ℤ) : ℝ) + 4 * ρ * s) / 2 = 2 * ρ * s := by push_cast; ring
    rw [harg]
    simp
  have hd0 : HasDerivAt (criticalRegularSolPrinted ρ (Real.pi / 2) 0)
      (((2 * ρ ^ 2 : ℝ) : ℂ)) 0 := by
    rw [hq0_fn]
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * ρ * s) (2 * ρ) 0 := by
      simpa [mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (2 * ρ)
    refine ((hlin.sinh.div hlin.cosh (Real.cosh_pos _).ne').const_mul ρ).ofReal_comp.congr_deriv ?_
    simp only [mul_zero, Real.cosh_zero, Real.sinh_zero, one_mul, zero_mul, sub_zero, one_pow,
      div_one]
    push_cast; ring
  have htanh_half : Real.tanh (criticalK ρ / 2) = ρ := by
    have hs_ne : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
    rw [Real.tanh_eq_sinh_div_cosh, sinh_criticalK_div_two, cosh_criticalK_div_two hρ0 hρ1]
    field_simp [hs_ne]
  have hq0 : criticalRegularSolPrinted ρ (Real.pi / 2) 0 0 = 0 := by
    simp [criticalRegularSolPrinted_apply]
  have hqp : criticalRegularSolPrinted ρ (Real.pi / 2) (0 + 1) 0 = I * ((ρ ^ 2 : ℝ) : ℂ) := by
    simp only [criticalRegularSolPrinted_apply, planeWaveAL_apply, hdisp0, zero_add, Int.cast_one,
      mul_one, mul_zero, add_zero, Complex.ofReal_zero, exp_I_mul_ofReal, Real.cos_pi_div_two,
      Real.sin_pi_div_two, htanh_half]
    push_cast; ring
  have hqm : criticalRegularSolPrinted ρ (Real.pi / 2) (0 - 1) 0 = I * ((ρ ^ 2 : ℝ) : ℂ) := by
    simp only [criticalRegularSolPrinted_apply, planeWaveAL_apply, hdisp0, zero_sub, Int.cast_neg,
      Int.cast_one, mul_zero, add_zero, Complex.ofReal_zero]
    rw [show I * (((Real.pi / 2 : ℝ) : ℂ) * (-1)) = -I * ((Real.pi / 2 : ℝ) : ℂ) by ring,
      exp_neg_I_mul_ofReal, Real.cos_pi_div_two, Real.sin_pi_div_two,
      show criticalK ρ * (-1 : ℝ) / 2 = -(criticalK ρ / 2) by ring,
      Real.tanh_neg, htanh_half]
    push_cast; ring
  rw [hd0.deriv, hq0, hqp, hqm, norm_zero] at heq
  have him := congrArg Complex.im heq
  simp [sq] at him
  nlinarith [pow_pos hρ0 2]

end Papers.arxiv_2606_05123

end
