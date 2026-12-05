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

public import Papers.arxiv_2606_05123.KMDarkBilinear
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Dark Soliton–KM Breather Regularity, Elastic Asymptotics, and Fig. 4 Analysis (`Sec. 2.3`)

Formalizes asymptotic phase shifts, two-component Hirota decomposition, global lattice-spacing
regularity, elastic temporal and spatial `Filter.Tendsto` asymptotics, concrete regularity
witnesses, and Fig. 4 / regularity-condition errata for `arXiv:2606.05123v1`
(`paper.tex:746-764`) under standard Lean axioms.

## Main declarations

* `kmDarkDeltaN1`, `kmDarkDeltaT1`, `kmDarkDeltaN2`: asymptotic shifts.
* `kmDarkCenter`, `kmDarkF_eq_two_kmHirotaF`, `kmDarkG_eq_two_kmHirotaG`,
  `isDefocusingAL_kmDarkSol_regular`: two-component decomposition and global regularity criterion.
* `tendsto_kmDarkSol_atTop_breather`, `tendsto_kmDarkSol_atBot_breather`,
  `tendsto_kmDarkSol_div_planeWaveAL_atBot_dark`, `tendsto_kmDarkSol_div_planeWaveAL_atTop_dark`:
  elastic collision asymptotics.
* `kmDark_fig4_repaired_regularity`, `kmDark_shifted_n1_regularity`,
  `not_isDefocusingAL_kmDarkSol_printedFig4`, `not_kmWidthG_add_abs_re_log_lt_one_erratum`:
  concrete regularity witnesses and Section 2.3 errata disproofs (`paper.tex:750, 763`).
-/

public section

namespace Papers.arxiv_2606_05123

open Complex Filter

/-! ### Section 1: Asymptotic phase shifts and dark-soliton speed sign -/

/-- Spatial phase shift `Δn₁ = Re(log a₁₂) / k₁` of the KM breather component. -/
noncomputable def kmDarkDeltaN1 (ρ k₁ k₂ : ℝ) : ℝ := (Complex.log (kmDarkA12 ρ k₁ k₂)).re / k₁

@[simp] theorem kmDarkDeltaN1_apply (ρ k₁ k₂ : ℝ) :
    kmDarkDeltaN1 ρ k₁ k₂ = (Complex.log (kmDarkA12 ρ k₁ k₂)).re / k₁ := by rfl

/-- Temporal phase shift `Δt₁ = Im(log a₁₂) / σᵢ⁽¹⁾` of the KM breather component. -/
noncomputable def kmDarkDeltaT1 (ρ k₀ k₁ k₂ : ℝ) : ℝ :=
  (Complex.log (kmDarkA12 ρ k₁ k₂)).im / kmSigmaI ρ k₀ k₁

@[simp] theorem kmDarkDeltaT1_apply (ρ k₀ k₁ k₂ : ℝ) :
    kmDarkDeltaT1 ρ k₀ k₁ k₂ = (Complex.log (kmDarkA12 ρ k₁ k₂)).im / kmSigmaI ρ k₀ k₁ := by rfl

/-- Spatial phase shift `Δn₂ = 2 log(|a₁₂|) / k₂` of the dark-soliton component. -/
noncomputable def kmDarkDeltaN2 (ρ k₁ k₂ : ℝ) : ℝ := 2 * Real.log ‖kmDarkA12 ρ k₁ k₂‖ / k₂

@[simp] theorem kmDarkDeltaN2_apply (ρ k₁ k₂ : ℝ) :
    kmDarkDeltaN2 ρ k₁ k₂ = 2 * Real.log ‖kmDarkA12 ρ k₁ k₂‖ / k₂ := by rfl

/-- Representation `Δn₁ = log(|a₁₂|) / k₁`. -/
theorem kmDarkDeltaN1_eq_log_norm (ρ k₁ k₂ : ℝ) :
    kmDarkDeltaN1 ρ k₁ k₂ = Real.log ‖kmDarkA12 ρ k₁ k₂‖ / k₁ := by
  rw [kmDarkDeltaN1_apply, Complex.log_re]

/-- Representation `Δt₁ = arg(a₁₂) / σᵢ⁽¹⁾`. -/
theorem kmDarkDeltaT1_eq_arg_div (ρ k₀ k₁ k₂ : ℝ) :
    kmDarkDeltaT1 ρ k₀ k₁ k₂ = Complex.arg (kmDarkA12 ρ k₁ k₂) / kmSigmaI ρ k₀ k₁ := by
  rw [kmDarkDeltaT1_apply, Complex.log_im]

private lemma log_norm_kmDarkA12_neg {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    Real.log ‖kmDarkA12 ρ k₁ k₂‖ < 0 :=
  Real.log_neg (norm_pos_iff.mpr (kmDarkA12_ne_zero hρ0 hρ1 hδ₁ hδ₂ hk₂.ne'))
    (norm_kmDarkA12_lt_one hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂)

/-- Strict negativity `Δn₁ < 0` on `0 < ρ < 1, δ₁ > 1, |δ₂| < 1, k₁ > 0, k₂ > 0`. -/
theorem kmDarkDeltaN1_neg {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    kmDarkDeltaN1 ρ k₁ k₂ < 0 := by
  rw [kmDarkDeltaN1_eq_log_norm]
  exact div_neg_of_neg_of_pos (log_norm_kmDarkA12_neg hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂) hk₁

/-- Strict negativity `Δn₂ < 0` on `0 < ρ < 1, δ₁ > 1, |δ₂| < 1, k₁ > 0, k₂ > 0`. -/
theorem kmDarkDeltaN2_neg {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    kmDarkDeltaN2 ρ k₁ k₂ < 0 := by
  have := log_norm_kmDarkA12_neg hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂
  rw [kmDarkDeltaN2_apply]; exact div_neg_of_neg_of_pos (by linarith) hk₂

/-- Strict positivity `0 < darkSigmaPos ρ 0 k₂` for `0 < ρ < 1`, `|δ₂| < 1`, `0 < k₂`. -/
theorem darkSigmaPos_zero_pos {ρ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₂ : 0 < k₂) : 0 < darkSigmaPos ρ 0 k₂ := by
  rw [darkSigmaPos_apply, Real.sin_zero, Real.cos_zero, mul_zero, add_zero, mul_one,
    Real.sin_two_mul]
  have hδ : 0 < hirotaDelta ρ k₂ := by
    rw [hirotaDelta_apply]; exact mul_pos (div_pos (Real.sqrt_pos.mpr (by nlinarith)) hρ0)
      (Real.sinh_pos_iff.mpr (by linarith))
  rcases abs_lt.mp hδ₂ with ⟨hlo, hhi⟩
  rw [show Real.cos (darkTheta ρ k₂) = hirotaDelta ρ k₂ by
    rw [darkTheta_apply]; exact Real.cos_arccos hlo.le hhi.le]
  have hsin : 0 < Real.sin (darkTheta ρ k₂) := by
    rw [darkTheta_apply, Real.sin_arccos]; exact Real.sqrt_pos.mpr (by nlinarith)
  positivity

/-! ### Section 2: Effective center, two-component decomposition, and global regularity -/

/-- Effective spatial center `n_eff = n₁ - log(ε √(|a₁₁|)) / k₁`. -/
noncomputable def kmDarkCenter (ρ k₁ n₁ ε : ℝ) : ℝ :=
  n₁ - Real.log (ε * √(|kmA11 ρ k₁|)) / k₁

@[simp] theorem kmDarkCenter_apply (ρ k₁ n₁ ε : ℝ) :
    kmDarkCenter ρ k₁ n₁ ε = n₁ - Real.log (ε * √(|kmA11 ρ k₁|)) / k₁ := by rfl

/-- Two-component expansion of `kmDarkF` into unshifted and shifted KM denominators. -/
theorem kmDarkF_eq_add_exp_z2 (ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ) (n : ℤ) (t : ℝ) :
    let X₁ := k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t
    let θ₁ := kmSigmaI ρ k₀ k₁ * (t - t₁)
    kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t =
      (1 + 2 * ε * Real.exp X₁ * Real.cos θ₁ + kmA11 ρ k₁ * ε ^ 2 * Real.exp (2 * X₁)) +
        ε * Real.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t) *
          (1 + 2 * ε * ‖kmDarkA12 ρ k₁ k₂‖ * Real.exp X₁ *
              Real.cos (θ₁ + Complex.arg (kmDarkA12 ρ k₁ k₂)) +
            kmA11 ρ k₁ * (ε * ‖kmDarkA12 ρ k₁ k₂‖) ^ 2 * Real.exp (2 * X₁)) := by
  intro X₁ θ₁; set z₂ := kmDarkZ2 ρ k₀ k₂ n₂ n t; set a₁₂ := kmDarkA12 ρ k₁ k₂
  have hre : (a₁₂ * Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + (z₂ : ℂ))).re =
      Real.exp z₂ * (‖a₁₂‖ * Real.exp X₁ * Real.cos (θ₁ + Complex.arg a₁₂)) := by
    rw [show kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t + (z₂ : ℂ) = ((X₁ + z₂ : ℝ) : ℂ) + ((θ₁ : ℝ) : ℂ) * I by
      dsimp only [X₁, θ₁]; rw [kmDarkZ1_apply]; push_cast; ring]
    nth_rw 1 [(Complex.norm_mul_exp_arg_mul_I a₁₂).symm]
    rw [Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [mul_re, add_re, mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im]
    rw [Real.exp_add, Real.cos_add]; ring
  rw [kmDarkF_apply, kmDarkF1_apply, kmDarkF2_apply, kmDarkF3_apply, kmDarkA11_apply]
  dsimp only [X₁, θ₁, z₂, a₁₂]; rw [hre, Real.exp_add]; ring

private lemma kmDarkZ1_add_log {ρ k₀ k₁ k₂ : ℝ} (n₁ t₁ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hσᵢ : kmSigmaI ρ k₀ k₁ ≠ 0) (n : ℤ) (t : ℝ) :
    Complex.exp (kmDarkZ1 ρ k₀ k₁ (n₁ - kmDarkDeltaN1 ρ k₁ k₂)
        (t₁ - kmDarkDeltaT1 ρ k₀ k₁ k₂) n t) =
      kmDarkA12 ρ k₁ k₂ * Complex.exp (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t) ∧
      Real.exp (-k₁ * (n₁ - kmDarkDeltaN1 ρ k₁ k₂)) =
        ‖kmDarkA12 ρ k₁ k₂‖ * Real.exp (-k₁ * n₁) := by
  have ha := kmDarkA12_ne_zero hρ0 hρ1 hδ₁ hδ₂ hk₂
  refine ⟨?_, ?_⟩
  · rw [show kmDarkZ1 ρ k₀ k₁ (n₁ - kmDarkDeltaN1 ρ k₁ k₂) (t₁ - kmDarkDeltaT1 ρ k₀ k₁ k₂) n t =
        Complex.log (kmDarkA12 ρ k₁ k₂) + kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t by
      apply Complex.ext <;> simp only [kmDarkZ1_apply, kmDarkDeltaN1_apply, kmDarkDeltaT1_apply,
        add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, zero_mul, sub_zero,
        one_mul, zero_add, mul_zero] <;> [field_simp [hk₁]; field_simp [hσᵢ]] <;> ring,
      Complex.exp_add, Complex.exp_log ha]
  · rw [kmDarkDeltaN1_eq_log_norm, show -k₁ * (n₁ - Real.log ‖kmDarkA12 ρ k₁ k₂‖ / k₁) =
      Real.log ‖kmDarkA12 ρ k₁ k₂‖ + (-k₁ * n₁) by field_simp [hk₁]; ring,
      Real.exp_add, Real.exp_log (norm_pos_iff.mpr ha)]

/-- Decomposition of `kmDarkF` into unshifted and shifted single-KM denominators `kmHirotaF`. -/
theorem kmDarkF_eq_two_kmHirotaF {ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hσᵢ : kmSigmaI ρ k₀ k₁ ≠ 0) (n : ℤ) (t : ℝ) :
    kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t =
      kmHirotaF ρ k₀ k₁ t₁ (ε * Real.exp (-k₁ * n₁)) n t +
        ε * Real.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t) *
          kmHirotaF ρ k₀ k₁ (t₁ - kmDarkDeltaT1 ρ k₀ k₁ k₂)
            (ε * Real.exp (-k₁ * (n₁ - kmDarkDeltaN1 ρ k₁ k₂))) n t := by
  have he1 : Real.exp (-k₁ * n₁) * Real.exp (k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t) =
      Real.exp (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t) := by rw [← Real.exp_add]; congr 1; ring
  have h2e1 : Real.exp (-k₁ * n₁) ^ 2 * Real.exp (2 * (k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t)) =
      Real.exp (2 * (k₁ * ((n : ℝ) - n₁) - kmSigmaR ρ k₀ k₁ * t)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hcos : kmSigmaI ρ k₀ k₁ * (t - (t₁ - kmDarkDeltaT1 ρ k₀ k₁ k₂)) =
      kmSigmaI ρ k₀ k₁ * (t - t₁) + Complex.arg (kmDarkA12 ρ k₁ k₂) := by
    rw [kmDarkDeltaT1_eq_arg_div]; field_simp [hσᵢ]; ring
  rw [kmDarkF_eq_add_exp_z2, kmHirotaF_apply, kmHirotaF_apply, hcos,
    (kmDarkZ1_add_log n₁ t₁ hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂ hσᵢ n t).2]
  linear_combination
    -(2 * ε * Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁))) * he1 - (kmA11 ρ k₁ * ε ^ 2) * h2e1 -
    (2 * ε ^ 2 * Real.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t) * ‖kmDarkA12 ρ k₁ k₂‖ *
      Real.cos (kmSigmaI ρ k₀ k₁ * (t - t₁) + Complex.arg (kmDarkA12 ρ k₁ k₂))) * he1 -
    (kmA11 ρ k₁ * ε ^ 3 * Real.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t) * ‖kmDarkA12 ρ k₁ k₂‖ ^ 2) * h2e1

private lemma kmHirotaG_eq_exp_z1 (ρ k₀ k₁ m₀ s₀ ε : ℝ) (n : ℤ) (t : ℝ) :
    let W₁ : ℂ := (Real.exp (2 * kmPhi ρ k₁) : ℂ)
    let Z := Complex.exp (kmDarkZ1 ρ k₀ k₁ m₀ s₀ n t)
    let Zc := Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ m₀ s₀ n t))
    kmHirotaG ρ k₀ k₁ s₀ (ε * Real.exp (-k₁ * m₀)) n t =
      1 - (ε : ℂ) * W₁ * Z - (ε : ℂ) * W₁⁻¹ * Zc + (ε : ℂ) ^ 2 * (kmA11 ρ k₁ : ℂ) * (Z * Zc) := by
  intro W₁ Z Zc; set x := k₁ * ((n : ℝ) - m₀) - kmSigmaR ρ k₀ k₁ * t
  set θℂ : ℂ := I * ((kmSigmaI ρ k₀ k₁ * (t - s₀) : ℝ) : ℂ); set Wℂ : ℂ := 2 * (kmPhi ρ k₁ : ℂ)
  have hZ : Z = (Real.exp x : ℂ) * Complex.exp θℂ := by
    dsimp only [Z, θℂ, x]; rw [kmDarkZ1_apply, Complex.exp_add, Complex.ofReal_exp]
  have hZc : Zc = (Real.exp x : ℂ) * Complex.exp (-θℂ) := by
    dsimp only [Zc, θℂ, x]; rw [kmDarkZ1_apply, map_add, map_mul, conj_I, conj_ofReal,
      conj_ofReal, show ((k₁ * ((n : ℝ) - m₀) - kmSigmaR ρ k₀ k₁ * t : ℝ) : ℂ) +
        -I * ((kmSigmaI ρ k₀ k₁ * (t - s₀) : ℝ) : ℂ) = ((x : ℝ) : ℂ) +
        -(I * ((kmSigmaI ρ k₀ k₁ * (t - s₀) : ℝ) : ℂ)) by ring, Complex.exp_add, Complex.ofReal_exp]
  have hZZc : Z * Zc = (Real.exp x : ℂ) * (Real.exp x : ℂ) := by
    rw [hZ, hZc, mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hW1 : Complex.exp Wℂ = W₁ := by
    rw [show Wℂ = ((2 * kmPhi ρ k₁ : ℝ) : ℂ) by dsimp only [Wℂ]; push_cast; rfl,
      ← Complex.ofReal_exp]
  have he1 : Real.exp (-k₁ * m₀) * Real.exp (k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t) = Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have h2e : Real.exp (-k₁ * m₀) ^ 2 * Real.exp (2 * (k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t)) =
      Real.exp x * Real.exp x := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  rw [kmHirotaG_apply, ← Complex.ofReal_mul, show ε * Real.exp (-k₁ * m₀) *
      Real.exp (k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t) = ε * Real.exp x by rw [mul_assoc, he1],
    show kmA11 ρ k₁ * (ε * Real.exp (-k₁ * m₀)) ^ 2 *
      Real.exp (2 * (k₁ * (n : ℝ) - kmSigmaR ρ k₀ k₁ * t)) =
      kmA11 ρ k₁ * ε ^ 2 * (Real.exp x * Real.exp x) by linear_combination kmA11 ρ k₁ * ε ^ 2 * h2e]
  change 1 - ((ε * Real.exp x : ℝ) : ℂ) * (Complex.exp (θℂ + Wℂ) + Complex.exp (-(θℂ + Wℂ))) +
    ((kmA11 ρ k₁ * ε ^ 2 * (Real.exp x * Real.exp x) : ℝ) : ℂ) = _
  rw [Complex.exp_add, hW1, neg_add, Complex.exp_add, Complex.exp_neg Wℂ, hW1,
    hZZc, hZ, hZc]; simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring

/-- Decomposition of `kmDarkG` into unshifted and shifted single-KM numerators `kmHirotaG`. -/
theorem kmDarkG_eq_two_kmHirotaG {ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hσᵢ : kmSigmaI ρ k₀ k₁ ≠ 0) (n : ℤ) (t : ℝ) :
    kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t =
      kmHirotaG ρ k₀ k₁ t₁ (ε * Real.exp (-k₁ * n₁)) n t -
        (ε : ℂ) * (Real.exp (kmDarkZ2 ρ k₀ k₂ n₂ n t) : ℂ) *
          Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ)) *
            kmHirotaG ρ k₀ k₁ (t₁ - kmDarkDeltaT1 ρ k₀ k₁ k₂)
              (ε * Real.exp (-k₁ * (n₁ - kmDarkDeltaN1 ρ k₁ k₂))) n t := by
  have hzp := (kmDarkZ1_add_log n₁ t₁ hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂ hσᵢ n t).1
  have hzc : Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ (n₁ - kmDarkDeltaN1 ρ k₁ k₂)
      (t₁ - kmDarkDeltaT1 ρ k₀ k₁ k₂) n t)) = starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) *
      Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ k₀ k₁ n₁ t₁ n t)) := by
    rw [Complex.exp_conj, hzp, map_mul, ← Complex.exp_conj]
  rw [kmHirotaG_eq_exp_z1, kmHirotaG_eq_exp_z1, hzp, hzc, kmDarkG_eq_poly,
    ← Complex.ofReal_exp (kmDarkZ2 ρ k₀ k₂ n₂ n t), kmDarkA11_apply]; ring

private lemma kmHirotaF_zero_rescaled {ρ k₁ t₀ ε₀ : ℝ} (hδ₁ : 1 < kmDelta ρ k₁) (hε₀ : 0 < ε₀)
    (n : ℤ) (t : ℝ) :
    kmHirotaF ρ 0 k₁ t₀ ε₀ n t =
      -2 * Real.exp (k₁ * (n : ℝ) - (-Real.log (ε₀ * √(|kmA11 ρ k₁|)))) *
        kmStationaryDenom ρ k₁ t₀ (-Real.log (ε₀ * √(|kmA11 ρ k₁|))) n t := by
  set ξ₀ := -Real.log (ε₀ * √(|kmA11 ρ k₁|))
  have hm := congr_arg (fun y ↦ -2 * Real.exp (k₁ * (n : ℝ) - ξ₀) * y)
    (kmCompactDenom_eq_rescaled_kmHirotaF (k₀ := 0) (t₀ := t₀) hδ₁ hε₀ rfl n t)
  simp only [kmSigmaR_apply, Real.sin_zero, mul_zero, zero_mul, sub_zero, kmCompactDenom_apply,
    ← kmStationaryDenom_apply] at hm
  rw [← mul_assoc, show -2 * Real.exp (k₁ * (n : ℝ) - ξ₀) *
      (-1 / 2 * Real.exp (-(k₁ * (n : ℝ) - ξ₀))) =
      Real.exp ((k₁ * (n : ℝ) - ξ₀) + -(k₁ * (n : ℝ) - ξ₀)) by rw [Real.exp_add]; ring,
    add_neg_cancel, Real.exp_zero, one_mul] at hm; exact hm

private lemma kmHirotaF_center_sign {ρ k₁ m₀ s₀ ε : ℝ} (n : ℤ)
    (hk₁ : 0 < k₁) (hδ₁ : 1 < kmDelta ρ k₁) (hε : 0 < ε) (t : ℝ) :
    ((n : ℝ) < kmDarkCenter ρ k₁ m₀ ε - kmWidthG ρ k₁ / 2 →
      0 < kmHirotaF ρ 0 k₁ s₀ (ε * Real.exp (-k₁ * m₀)) n t) ∧
    (kmDarkCenter ρ k₁ m₀ ε + kmWidthG ρ k₁ / 2 < (n : ℝ) →
      kmHirotaF ρ 0 k₁ s₀ (ε * Real.exp (-k₁ * m₀)) n t < 0) := by
  have hε₀ : 0 < ε * Real.exp (-k₁ * m₀) := mul_pos hε (Real.exp_pos _)
  have hs := Real.sqrt_pos.mpr (abs_pos.mpr (kmA11_neg hδ₁).ne)
  set ξ₀ := -Real.log (ε * Real.exp (-k₁ * m₀) * √(|kmA11 ρ k₁|))
  set A := Real.cosh (k₁ / 2) / Real.sinh (kmPhi ρ k₁)
  have hA : 0 < A := div_pos (Real.cosh_pos _) (sinh_kmPhi_pos hδ₁)
  have hS : k₁ * kmDarkCenter ρ k₁ m₀ ε = ξ₀ := by
    dsimp only [ξ₀]; rw [mul_comm ε, mul_assoc, Real.log_mul (Real.exp_ne_zero _)
      (mul_pos hε hs).ne', Real.log_exp, kmDarkCenter_apply]; field_simp [hk₁.ne']; ring
  have hW : k₁ * (kmWidthG ρ k₁ / 2) = Real.arsinh A := by
    dsimp only [A]; rw [kmWidthG_apply]; field_simp [hk₁.ne']
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have harg : k₁ * (n : ℝ) - ξ₀ < -Real.arsinh A := by linarith [mul_lt_mul_of_pos_left hlt hk₁]
    rw [← Real.arsinh_sinh (k₁ * (n : ℝ) - ξ₀), ← Real.arsinh_neg, Real.arsinh_lt_arsinh] at harg
    dsimp only [ξ₀, A] at harg; rw [kmHirotaF_zero_rescaled hδ₁ hε₀, kmStationaryDenom_apply]
    exact mul_pos_of_neg_of_neg (by linarith [Real.exp_pos (k₁ * (n : ℝ) - ξ₀)])
      (by nlinarith [Real.neg_one_le_cos (kmSigmaI ρ 0 k₁ * (t - s₀)), hA])
  · have harg : Real.arsinh A < k₁ * (n : ℝ) - ξ₀ := by linarith [mul_lt_mul_of_pos_left hgt hk₁]
    rw [← Real.arsinh_sinh (k₁ * (n : ℝ) - ξ₀), Real.arsinh_lt_arsinh] at harg
    dsimp only [ξ₀, A] at harg; rw [kmHirotaF_zero_rescaled hδ₁ hε₀, kmStationaryDenom_apply]
    exact mul_neg_of_neg_of_pos (by linarith [Real.exp_pos (k₁ * (n : ℝ) - ξ₀)])
      (by nlinarith [Real.cos_le_one (kmSigmaI ρ 0 k₁ * (t - s₀)), hA])

/-- Sitewise positivity of `kmDarkF` at `n ≤ m` when the unshifted interval lies above `m`. -/
theorem kmDarkF_pos_of_le {ρ k₁ k₂ n₁ t₁ n₂ ε : ℝ} {m n : ℤ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hε : 0 < ε)
    (hm_lo : (m : ℝ) + kmWidthG ρ k₁ / 2 < kmDarkCenter ρ k₁ n₁ ε)
    (hn : n ≤ m) (t : ℝ) : 0 < kmDarkF ρ 0 k₁ k₂ n₁ t₁ n₂ ε n t := by
  rw [kmDarkF_eq_two_kmHirotaF hρ0 hρ1 hδ₁ hδ₂ hk₁.ne' hk₂.ne' (kmSigmaI_zero_pos hρ0 hδ₁).ne' n t]
  have hn_le : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn
  have hdn1 := kmDarkDeltaN1_neg hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂
  have hf₀ := (kmHirotaF_center_sign (m₀ := n₁) (s₀ := t₁) n hk₁ hδ₁ hε t).1 (by linarith)
  have hf₁ := (kmHirotaF_center_sign (m₀ := n₁ - kmDarkDeltaN1 ρ k₁ k₂)
    (s₀ := t₁ - kmDarkDeltaT1 ρ 0 k₁ k₂) n hk₁ hδ₁ hε t).1
    (by rw [kmDarkCenter_apply]; rw [kmDarkCenter_apply] at hm_lo; linarith)
  exact add_pos hf₀ (mul_pos (mul_pos hε (Real.exp_pos _)) hf₁)

/-- Sitewise negativity of `kmDarkF` at `m + 1 ≤ n` when the shifted interval lies below `m + 1`. -/
theorem kmDarkF_neg_of_ge {ρ k₁ k₂ n₁ t₁ n₂ ε : ℝ} {m n : ℤ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hε : 0 < ε)
    (hm_hi : kmDarkCenter ρ k₁ n₁ ε - kmDarkDeltaN1 ρ k₁ k₂ + kmWidthG ρ k₁ / 2 < (m : ℝ) + 1)
    (hn : m + 1 ≤ n) (t : ℝ) : kmDarkF ρ 0 k₁ k₂ n₁ t₁ n₂ ε n t < 0 := by
  rw [kmDarkF_eq_two_kmHirotaF hρ0 hρ1 hδ₁ hδ₂ hk₁.ne' hk₂.ne' (kmSigmaI_zero_pos hρ0 hδ₁).ne' n t]
  have hn_ge : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hdn1 := kmDarkDeltaN1_neg hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂
  have hf₀ := (kmHirotaF_center_sign (m₀ := n₁) (s₀ := t₁) n hk₁ hδ₁ hε t).2 (by linarith)
  have hf₁ := (kmHirotaF_center_sign (m₀ := n₁ - kmDarkDeltaN1 ρ k₁ k₂)
    (s₀ := t₁ - kmDarkDeltaT1 ρ 0 k₁ k₂) n hk₁ hδ₁ hε t).2
    (by rw [kmDarkCenter_apply]; rw [kmDarkCenter_apply] at hm_hi; linarith)
  exact add_neg hf₀ (mul_neg_of_pos_of_neg (mul_pos hε (Real.exp_pos _)) hf₁)

/-- Threshold `g(ρ, k₁) + |Δn₁| < 1` iff both singular intervals fit inside `(m, m + 1)`. -/
theorem kmWidthG_add_abs_deltaN1_lt_one_iff {ρ k₁ k₂ : ℝ} (ε : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    kmWidthG ρ k₁ + |kmDarkDeltaN1 ρ k₁ k₂| < 1 ↔ ∃ (m : ℤ) (n₁ : ℝ),
      (m : ℝ) + kmWidthG ρ k₁ / 2 < kmDarkCenter ρ k₁ n₁ ε ∧
        kmDarkCenter ρ k₁ n₁ ε - kmDarkDeltaN1 ρ k₁ k₂ + kmWidthG ρ k₁ / 2 < (m : ℝ) + 1 := by
  have habs := abs_of_neg (kmDarkDeltaN1_neg hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂)
  constructor
  · intro hlt; refine ⟨1, (1 : ℝ) + (1 + kmDarkDeltaN1 ρ k₁ k₂) / 2 +
        Real.log (ε * √(|kmA11 ρ k₁|)) / k₁, ?_, ?_⟩ <;>
      · rw [kmDarkCenter_apply]; push_cast; linarith
  · rintro ⟨m, n₁, hlo, hhi⟩; linarith

/-- Global lattice regularity: whenever both asymptotic singular intervals lie in `(m, m + 1)`,
`kmDarkF` is nowhere zero on `ℤ × ℝ` and `kmDarkSol` solves `IsDefocusingAL` globally. -/
theorem isDefocusingAL_kmDarkSol_regular {ρ k₁ k₂ n₁ t₁ n₂ ε : ℝ} {m : ℤ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hε : 0 < ε)
    (hm_lo : (m : ℝ) + kmWidthG ρ k₁ / 2 < kmDarkCenter ρ k₁ n₁ ε)
    (hm_hi : kmDarkCenter ρ k₁ n₁ ε - kmDarkDeltaN1 ρ k₁ k₂ + kmWidthG ρ k₁ / 2 < (m : ℝ) + 1) :
    (∀ (n : ℤ) (t : ℝ), kmDarkF ρ 0 k₁ k₂ n₁ t₁ n₂ ε n t ≠ 0) ∧
      IsDefocusingAL (kmDarkSol ρ 0 k₁ k₂ n₁ t₁ n₂ ε) := by
  have hf_ne : ∀ (n : ℤ) (t : ℝ), kmDarkF ρ 0 k₁ k₂ n₁ t₁ n₂ ε n t ≠ 0 := fun n t ↦ by
    rcases le_or_gt n m with hn | hn
    · exact (kmDarkF_pos_of_le hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂ hε hm_lo hn t).ne'
    · exact (kmDarkF_neg_of_ge hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂ hε hm_hi (by omega) t).ne
  refine ⟨hf_ne, ?_⟩; rw [isDefocusingAL_iff]
  exact fun n t ↦ isDefocusingALAt_kmDarkSol hρ0 hρ1 hδ₁ hδ₂ hk₂.ne'
    (hf_ne (n - 1) t) (hf_ne n t) (hf_ne (n + 1) t)

/-! ### Section 3: Elastic collision asymptotics (`Filter.Tendsto`) -/

private lemma kmDelta_gt_one_ne_zero {ρ k₁ : ℝ} (hδ₁ : 1 < kmDelta ρ k₁) : k₁ ≠ 0 := fun h0 ↦ by
  rw [h0, kmDelta_apply, abs_zero, zero_div, Real.sinh_zero, mul_zero] at hδ₁; linarith

private lemma norm_exp_two_I_mul (x : ℝ) : ‖Complex.exp (2 * I * (x : ℂ))‖ = 1 := by
  rw [show (2 : ℂ) * I * (x : ℂ) = ((2 * x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma kmHirota_zero_upper_bounds {ρ k₁ t₀ ε₀ : ℝ} (hε₀ : 0 < ε₀) (n : ℤ) :
    ∃ Mf Mg : ℝ, 0 ≤ Mf ∧ 0 ≤ Mg ∧
      ∀ t : ℝ, |kmHirotaF ρ 0 k₁ t₀ ε₀ n t| ≤ Mf ∧ ‖kmHirotaG ρ 0 k₁ t₀ ε₀ n t‖ ≤ Mg := by
  set E := Real.exp (k₁ * (n : ℝ)); set w₀ := 2 * kmPhi ρ k₁
  have hsq : Real.exp (2 * (k₁ * (n : ℝ))) = E ^ 2 := by rw [two_mul, Real.exp_add, sq]
  refine ⟨1 + 2 * ε₀ * E + |kmA11 ρ k₁| * ε₀ ^ 2 * E ^ 2,
      1 + ε₀ * E * (Real.exp w₀ + Real.exp (-w₀)) + |kmA11 ρ k₁| * ε₀ ^ 2 * E ^ 2,
      by positivity, by positivity, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [kmHirotaF_apply, kmSigmaR_apply, Real.sin_zero, mul_zero, zero_mul, sub_zero, hsq]
    change |1 + 2 * ε₀ * E * Real.cos (kmSigmaI ρ 0 k₁ * (t - t₀)) +
      kmA11 ρ k₁ * ε₀ ^ 2 * E ^ 2| ≤ _
    refine le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _)
      (add_le_add (by norm_num) ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε₀), abs_of_nonneg (sq_nonneg E)]
  · rw [kmHirotaG_apply, kmSigmaR_apply, Real.sin_zero, mul_zero, zero_mul, sub_zero, hsq]
    set w := I * ((kmSigmaI ρ 0 k₁ * (t - t₀) : ℝ) : ℂ) + 2 * (kmPhi ρ k₁ : ℂ)
    have hre : w.re = w₀ := by
      dsimp only [w, w₀]
      rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul, add_re, mul_comm I _,
        Complex.mul_I_re, ofReal_im, ofReal_re, neg_zero, zero_add]
    have hb : ‖Complex.exp w + Complex.exp (-w)‖ ≤ Real.exp w₀ + Real.exp (-w₀) :=
      le_trans (norm_add_le _ _) (by rw [Complex.norm_exp, Complex.norm_exp, hre, neg_re, hre])
    change ‖1 - (ε₀ : ℂ) * (E : ℂ) * (Complex.exp w + Complex.exp (-w)) +
      ((kmA11 ρ k₁ * ε₀ ^ 2 * E ^ 2 : ℝ) : ℂ)‖ ≤ _
    refine le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_sub_le _ _)
      (add_le_add (by simp) ?_)) ?_)
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hε₀.le, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (sq_nonneg ε₀), abs_of_nonneg (sq_nonneg E)]

private lemma kmHirotaF_zero_uniform_bounds {ρ k₁ t₀ ε₀ : ℝ} {n : ℤ}
    (hρ0 : 0 < ρ) (hδ₁ : 1 < kmDelta ρ k₁) (hε₀ : 0 < ε₀)
    (hf : ∀ t : ℝ, kmHirotaF ρ 0 k₁ t₀ ε₀ n t ≠ 0) :
    ∃ c Mf Mg : ℝ, 0 < c ∧ 0 ≤ Mf ∧ 0 ≤ Mg ∧
      (∀ t : ℝ, c ≤ |kmHirotaF ρ 0 k₁ t₀ ε₀ n t| ∧ |kmHirotaF ρ 0 k₁ t₀ ε₀ n t| ≤ Mf ∧
        ‖kmHirotaG ρ 0 k₁ t₀ ε₀ n t‖ ≤ Mg) := by
  set ξ₀ := -Real.log (ε₀ * √(|kmA11 ρ k₁|))
  set S := Real.sinh (k₁ * (n : ℝ) - ξ₀); set A := Real.cosh (k₁ / 2) / Real.sinh (kmPhi ρ k₁)
  have hA_pos : 0 < A := div_pos (Real.cosh_pos _) (sinh_kmPhi_pos hδ₁)
  have hσ_pos := kmSigmaI_zero_pos hρ0 hδ₁
  have hcd_ne : ∀ t : ℝ, kmStationaryDenom ρ k₁ t₀ ξ₀ n t ≠ 0 := fun t h0 ↦ by
    have hr := kmHirotaF_zero_rescaled (t₀ := t₀) hδ₁ hε₀ n t
    rw [h0, mul_zero] at hr; exact hf t hr
  have hS_gt : A < |S| := by
    by_contra hle; push Not at hle; rcases abs_le.mp hle with ⟨hlo, hhi⟩
    have hp1 : kmStationaryDenom ρ k₁ t₀ ξ₀ n t₀ = S - A := by
      rw [kmStationaryDenom_apply, sub_self, mul_zero, Real.cos_zero, mul_one]
    have hp2 : kmStationaryDenom ρ k₁ t₀ ξ₀ n (t₀ + Real.pi / kmSigmaI ρ 0 k₁) = S + A := by
      rw [kmStationaryDenom_apply, show kmSigmaI ρ 0 k₁ * (t₀ + Real.pi / kmSigmaI ρ 0 k₁ - t₀) =
        Real.pi by field_simp [hσ_pos.ne']; ring, Real.cos_pi]; ring
    have hcont : Continuous (kmStationaryDenom ρ k₁ t₀ ξ₀ n) := by
      rw [show kmStationaryDenom ρ k₁ t₀ ξ₀ n = fun t ↦ S - A * Real.cos (kmSigmaI ρ 0 k₁ *
        (t - t₀)) from funext fun t ↦ kmStationaryDenom_apply ρ k₁ t₀ ξ₀ n t]; fun_prop
    rcases intermediate_value_Icc (le_add_of_nonneg_right (div_pos Real.pi_pos hσ_pos).le)
      hcont.continuousOn ⟨(lt_of_le_of_ne (by linarith) (hcd_ne t₀)).le,
      (lt_of_le_of_ne (by linarith) (hcd_ne _).symm).le⟩ with ⟨t, _, ht⟩; exact hcd_ne t ht
  rcases kmHirota_zero_upper_bounds (ρ := ρ) (k₁ := k₁) (t₀ := t₀) hε₀ n with
    ⟨Mf, Mg, hMf, hMg, hup⟩
  refine ⟨2 * Real.exp (k₁ * (n : ℝ) - ξ₀) * (|S| - A), Mf, Mg,
    mul_pos (mul_pos two_pos (Real.exp_pos _)) (sub_pos.mpr hS_gt), hMf, hMg, fun t ↦ ⟨?_, hup t⟩⟩
  rw [kmHirotaF_zero_rescaled hδ₁ hε₀ n t, kmStationaryDenom_apply, abs_mul, abs_mul,
    show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos (Real.exp_pos _)]
  have h1 : |A * Real.cos (kmSigmaI ρ 0 k₁ * (t - t₀))| ≤ A := by
    rw [abs_mul, abs_of_pos hA_pos]; nlinarith [Real.abs_cos_le_one (kmSigmaI ρ 0 k₁ * (t - t₀))]
  exact mul_le_mul_of_nonneg_left
    (by linarith [abs_sub_abs_le_abs_sub S (A * Real.cos (kmSigmaI ρ 0 k₁ * (t - t₀)))])
    (by positivity)

private lemma tendsto_const_add_quad {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter α} {g : α → E} {e : α → ℝ} (L : E) (c₁ : ℝ) (x₂ : E)
    (he : Tendsto e l (nhds 0))
    (hbd : ∀ x, ∃ x₁ : E, ‖x₁‖ ≤ c₁ ∧ g x = L + e x • x₁ + e x ^ 2 • x₂) :
    Tendsto g l (nhds L) := by
  have he2 : Tendsto (fun x ↦ e x ^ 2) l (nhds 0) := by
    simpa only [zero_pow two_ne_zero] using he.pow 2
  have hup : Tendsto (fun x ↦ |e x| * c₁ + e x ^ 2 * ‖x₂‖) l (nhds 0) := by
    simpa only [abs_zero, zero_mul, add_zero] using (he.abs.mul_const c₁).add (he2.mul_const ‖x₂‖)
  have hz : Tendsto (fun x ↦ g x - L) l (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun x ↦ ?_)
    rcases hbd x with ⟨x₁, hx1, hgx⟩; rw [hgx, add_assoc, add_sub_cancel_left]
    exact le_trans (norm_add_le _ _) (add_le_add
      (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hx1 (abs_nonneg _))
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]))
  simpa only [sub_add_cancel, zero_add] using hz.add_const L

private lemma tendsto_zero_of_norm_eventually_le {α E : Type*} [NormedAddCommGroup E]
    {l : Filter α} {f : α → E} {b : α → ℝ} (hb : Tendsto b l (nhds 0))
    (hle : ∀ᶠ x in l, ‖f x‖ ≤ b x) : Tendsto f l (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hb (Eventually.of_forall fun _ ↦ norm_nonneg _) hle)

private lemma kmDarkZ2_tendsto {ρ k₂ n₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₂ : 0 < k₂) (n : ℤ) :
    Tendsto (fun t : ℝ ↦ kmDarkZ2 ρ 0 k₂ n₂ n t) atTop atBot ∧
      Tendsto (fun t : ℝ ↦ kmDarkZ2 ρ 0 k₂ n₂ n t) atBot atTop := by
  have hσ₂ := darkSigmaPos_zero_pos hρ0 hρ1 hδ₂ hk₂
  refine ⟨((tendsto_const_nhds (x := k₂ * ((n : ℝ) - n₂))).add_atBot
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hσ₂))).congr fun t ↦ by
      simp [kmDarkZ2_apply, sub_eq_add_neg],
    ((tendsto_const_nhds (x := k₂ * ((n : ℝ) - n₂))).add_atTop
      (tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot hσ₂))).congr fun t ↦ by
      simp [kmDarkZ2_apply, sub_eq_add_neg]⟩

private lemma kmDarkSol_sub_breather_norm {ρ k₁ k₂ n₁ t₁ n₂ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₂ : 0 < k₂) (n : ℤ) (t : ℝ) :
    let Et := ε * Real.exp (kmDarkZ2 ρ 0 k₂ n₂ n t)
    let Z₂ := Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))
    let F₀ := kmHirotaF ρ 0 k₁ t₁ (ε * Real.exp (-k₁ * n₁)) n t
    let G₀ := kmHirotaG ρ 0 k₁ t₁ (ε * Real.exp (-k₁ * n₁)) n t
    let F₁ := kmHirotaF ρ 0 k₁ (t₁ - kmDarkDeltaT1 ρ 0 k₁ k₂)
      (ε * Real.exp (-k₁ * (n₁ - kmDarkDeltaN1 ρ k₁ k₂))) n t
    let G₁ := kmHirotaG ρ 0 k₁ (t₁ - kmDarkDeltaT1 ρ 0 k₁ k₂)
      (ε * Real.exp (-k₁ * (n₁ - kmDarkDeltaN1 ρ k₁ k₂))) n t
    (F₀ ≠ 0 → F₀ + Et * F₁ ≠ 0 →
      ‖kmDarkSol ρ 0 k₁ k₂ n₁ t₁ n₂ ε n t -
          kmBreatherHirota ρ 0 k₁ t₁ (ε * Real.exp (-k₁ * n₁)) n t‖ =
        |ρ| * (|Et| * ‖Z₂ * G₁ * (F₀ : ℂ) + G₀ * (F₁ : ℂ)‖ / (|F₀ + Et * F₁| * |F₀|))) ∧
    (F₁ ≠ 0 → F₀ + Et * F₁ ≠ 0 →
      ‖kmDarkSol ρ 0 k₁ k₂ n₁ t₁ n₂ ε n t - (-Z₂ * kmBreatherHirota ρ 0 k₁
          (t₁ - kmDarkDeltaT1 ρ 0 k₁ k₂)
          (ε * Real.exp (-k₁ * (n₁ - kmDarkDeltaN1 ρ k₁ k₂))) n t)‖ =
        |ρ| * (‖Z₂ * G₁ * (F₀ : ℂ) + G₀ * (F₁ : ℂ)‖ / (|F₀ + Et * F₁| * |F₁|))) := by
  have hk₁ := kmDelta_gt_one_ne_zero hδ₁; have hσᵢ := (kmSigmaI_zero_pos hρ0 hδ₁).ne'
  intro Et Z₂ F₀ G₀ F₁ G₁
  have hG : kmDarkG ρ 0 k₁ k₂ n₁ t₁ n₂ ε n t = G₀ - (Et : ℂ) * Z₂ * G₁ := by
    have := kmDarkG_eq_two_kmHirotaG (n₁ := n₁) (t₁ := t₁) (n₂ := n₂) (ε := ε)
      hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂.ne' hσᵢ n t; rwa [← Complex.ofReal_mul] at this
  have hF : kmDarkF ρ 0 k₁ k₂ n₁ t₁ n₂ ε n t = F₀ + Et * F₁ :=
    kmDarkF_eq_two_kmHirotaF hρ0 hρ1 hδ₁ hδ₂ hk₁ hk₂.ne' hσᵢ n t
  refine ⟨fun hF₀ hF_ne ↦ ?_, fun hF₁ hF_ne ↦ ?_⟩
  · have halg : (G₀ - (Et : ℂ) * Z₂ * G₁) / ((F₀ + Et * F₁ : ℝ) : ℂ) - G₀ / (F₀ : ℂ) =
        -(Et : ℂ) * (Z₂ * G₁ * (F₀ : ℂ) + G₀ * (F₁ : ℂ)) /
          (((F₀ + Et * F₁ : ℝ) : ℂ) * (F₀ : ℂ)) := by
      have := Complex.ofReal_ne_zero.mpr hF_ne; have := Complex.ofReal_ne_zero.mpr hF₀
      field_simp; push_cast; ring
    rw [kmDarkSol_apply, kmBreatherHirota_apply, scalarHirotaAnsatz_apply,
      scalarHirotaAnsatz_apply, hG, hF, ← mul_sub, halg, norm_mul, norm_planeWaveAL, norm_div,
      norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  · have halg : (G₀ - (Et : ℂ) * Z₂ * G₁) / ((F₀ + Et * F₁ : ℝ) : ℂ) + Z₂ * G₁ / (F₁ : ℂ) =
        (Z₂ * G₁ * (F₀ : ℂ) + G₀ * (F₁ : ℂ)) / (((F₀ + Et * F₁ : ℝ) : ℂ) * (F₁ : ℂ)) := by
      have := Complex.ofReal_ne_zero.mpr hF_ne; have := Complex.ofReal_ne_zero.mpr hF₁
      field_simp; push_cast; ring
    have hd : kmDarkSol ρ 0 k₁ k₂ n₁ t₁ n₂ ε n t - (-Z₂ * kmBreatherHirota ρ 0 k₁
          (t₁ - kmDarkDeltaT1 ρ 0 k₁ k₂)
          (ε * Real.exp (-k₁ * (n₁ - kmDarkDeltaN1 ρ k₁ k₂))) n t) =
        planeWaveAL ρ 0 n t * ((Z₂ * G₁ * (F₀ : ℂ) + G₀ * (F₁ : ℂ)) /
          (((F₀ + Et * F₁ : ℝ) : ℂ) * (F₁ : ℂ))) := by
      rw [kmDarkSol_apply, kmBreatherHirota_apply, scalarHirotaAnsatz_apply,
        scalarHirotaAnsatz_apply, hG, hF, ← halg]; ring
    rw [hd, norm_mul, norm_planeWaveAL, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]

private lemma kmDark_pair_num_le {x : ℝ} {G₀ G₁ : ℂ} {F₀ F₁ Mg₀ Mg₁ Mf₀ Mf₁ : ℝ}
    (hF₀ : |F₀| ≤ Mf₀) (hG₀ : ‖G₀‖ ≤ Mg₀) (hF₁ : |F₁| ≤ Mf₁) (hG₁ : ‖G₁‖ ≤ Mg₁) :
    ‖Complex.exp (2 * I * (x : ℂ)) * G₁ * (F₀ : ℂ) + G₀ * (F₁ : ℂ)‖ ≤ Mg₁ * Mf₀ + Mg₀ * Mf₁ := by
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_) <;>
    simp only [norm_mul, norm_exp_two_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]
  · exact mul_le_mul hG₁ hF₀ (abs_nonneg _) ((norm_nonneg _).trans hG₁)
  · exact mul_le_mul hG₀ hF₁ (abs_nonneg _) ((norm_nonneg _).trans hG₀)

/-- Elastic KM breather limit as `t → +∞` at `n` where the unshifted denominator never vanishes. -/
theorem tendsto_kmDarkSol_atTop_breather {ρ k₁ k₂ n₁ t₁ n₂ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁)
    (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₂ : 0 < k₂) (hε : 0 < ε) (n : ℤ)
    (hf₀ : ∀ t : ℝ, kmHirotaF ρ 0 k₁ t₁ (ε * Real.exp (-k₁ * n₁)) n t ≠ 0) :
    Tendsto (fun t : ℝ ↦ kmDarkSol ρ 0 k₁ k₂ n₁ t₁ n₂ ε n t -
        kmBreatherHirota ρ 0 k₁ t₁ (ε * Real.exp (-k₁ * n₁)) n t) atTop (nhds 0) := by
  rcases kmHirotaF_zero_uniform_bounds hρ0 hδ₁ (mul_pos hε (Real.exp_pos _)) hf₀ with
    ⟨c₀, Mf₀, Mg₀, hc₀, _, _, hb₀⟩
  rcases kmHirota_zero_upper_bounds (ρ := ρ) (k₁ := k₁) (t₀ := t₁ - kmDarkDeltaT1 ρ 0 k₁ k₂)
    (mul_pos hε (Real.exp_pos _)) n with ⟨Mf₁, Mg₁, _, _, hb₁⟩
  have hE_zero : Tendsto (fun t : ℝ ↦ ε * Real.exp (kmDarkZ2 ρ 0 k₂ n₂ n t)) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp (kmDarkZ2_tendsto hρ0 hρ1 hδ₂ hk₂ n).1).const_mul ε
  have hEM : Tendsto (fun t : ℝ ↦ ε * Real.exp (kmDarkZ2 ρ 0 k₂ n₂ n t) * Mf₁) atTop (nhds 0) := by
    simpa only [zero_mul] using hE_zero.mul_const Mf₁
  set C : ℝ := |ρ| * (Mg₁ * Mf₀ + Mg₀ * Mf₁) / (c₀ / 2 * c₀)
  refine tendsto_zero_of_norm_eventually_le
    (b := fun t ↦ C * (ε * Real.exp (kmDarkZ2 ρ 0 k₂ n₂ n t)))
    (by simpa only [mul_zero] using hE_zero.const_mul C)
    ((hEM.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c₀ / 2))).mono fun t ht ↦ ?_)
  set Et := ε * Real.exp (kmDarkZ2 ρ 0 k₂ n₂ n t)
  set F₀ := kmHirotaF ρ 0 k₁ t₁ (ε * Real.exp (-k₁ * n₁)) n t
  set F₁ := kmHirotaF ρ 0 k₁ (t₁ - kmDarkDeltaT1 ρ 0 k₁ k₂)
    (ε * Real.exp (-k₁ * (n₁ - kmDarkDeltaN1 ρ k₁ k₂))) n t
  have hEt_pos : 0 < Et := mul_pos hε (Real.exp_pos _)
  have hF_abs : c₀ / 2 ≤ |F₀ + Et * F₁| := by
    have hEtF : |Et * F₁| ≤ c₀ / 2 := by
      rw [abs_mul, abs_of_pos hEt_pos]
      exact le_trans (mul_le_mul_of_nonneg_left (hb₁ t).1 hEt_pos.le) ht
    have := abs_sub_abs_le_abs_sub F₀ (-(Et * F₁)); rw [sub_neg_eq_add, abs_neg] at this
    linarith [(hb₀ t).1]
  rw [(kmDarkSol_sub_breather_norm hρ0 hρ1 hδ₁ hδ₂ hk₂ n t).1 (hf₀ t) (abs_pos.mp (by linarith)),
    abs_of_pos hEt_pos, show C * Et = |ρ| * (Et * (Mg₁ * Mf₀ + Mg₀ * Mf₁) / (c₀ / 2 * c₀)) by
      simp only [C]; ring]
  exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (kmDark_pair_num_le (hb₀ t).2.1 (hb₀ t).2.2 (hb₁ t).1 (hb₁ t).2)
      hEt_pos.le) (by positivity) (mul_le_mul hF_abs (hb₀ t).1 hc₀.le (by positivity)))
    (abs_nonneg _)

/-- Elastic KM breather limit as `t → -∞` at `n` where the shifted denominator never vanishes. -/
theorem tendsto_kmDarkSol_atBot_breather {ρ k₁ k₂ n₁ t₁ n₂ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁)
    (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₂ : 0 < k₂) (hε : 0 < ε) (n : ℤ)
    (hf₁ : ∀ t : ℝ, kmHirotaF ρ 0 k₁ (t₁ - kmDarkDeltaT1 ρ 0 k₁ k₂)
      (ε * Real.exp (-k₁ * (n₁ - kmDarkDeltaN1 ρ k₁ k₂))) n t ≠ 0) :
    Tendsto (fun t : ℝ ↦ kmDarkSol ρ 0 k₁ k₂ n₁ t₁ n₂ ε n t -
        (-Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ)) *
          kmBreatherHirota ρ 0 k₁ (t₁ - kmDarkDeltaT1 ρ 0 k₁ k₂)
            (ε * Real.exp (-k₁ * (n₁ - kmDarkDeltaN1 ρ k₁ k₂))) n t)) atBot (nhds 0) := by
  rcases kmHirotaF_zero_uniform_bounds hρ0 hδ₁ (mul_pos hε (Real.exp_pos _)) hf₁ with
    ⟨c₁, Mf₁, Mg₁, hc₁, _, _, hb₁⟩
  rcases kmHirota_zero_upper_bounds (ρ := ρ) (k₁ := k₁) (t₀ := t₁)
    (mul_pos hε (Real.exp_pos _)) n with ⟨Mf₀, Mg₀, _, _, hb₀⟩
  have hE_top : Tendsto (fun t : ℝ ↦ ε * Real.exp (kmDarkZ2 ρ 0 k₂ n₂ n t)) atBot atTop :=
    (Real.tendsto_exp_atTop.comp (kmDarkZ2_tendsto hρ0 hρ1 hδ₂ hk₂ n).2).const_mul_atTop hε
  set C : ℝ := |ρ| * (Mg₁ * Mf₀ + Mg₀ * Mf₁) / (c₁ ^ 2 / 2)
  refine tendsto_zero_of_norm_eventually_le
    (b := fun t ↦ C * (ε * Real.exp (kmDarkZ2 ρ 0 k₂ n₂ n t))⁻¹)
    (by simpa only [Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp hE_top).const_mul C)
    ((hE_top.eventually_ge_atTop (2 * Mf₀ * Mf₁ / c₁ ^ 2)).mono fun t ht ↦ ?_)
  set Et := ε * Real.exp (kmDarkZ2 ρ 0 k₂ n₂ n t)
  set F₀ := kmHirotaF ρ 0 k₁ t₁ (ε * Real.exp (-k₁ * n₁)) n t
  set F₁ := kmHirotaF ρ 0 k₁ (t₁ - kmDarkDeltaT1 ρ 0 k₁ k₂)
    (ε * Real.exp (-k₁ * (n₁ - kmDarkDeltaN1 ρ k₁ k₂))) n t
  have hEt_pos : 0 < Et := mul_pos hε (Real.exp_pos _)
  have hden_abs : Et * c₁ ^ 2 / 2 ≤ |F₀ + Et * F₁| * |F₁| := by
    rw [← abs_mul]
    have h1 : Et * c₁ ^ 2 ≤ |Et * F₁ ^ 2| := by
      rw [abs_mul, abs_of_pos hEt_pos, abs_sq, ← sq_abs F₁]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₁.le (hb₁ t).1 2) hEt_pos.le
    have h2 : |F₀ * F₁| ≤ Mf₀ * Mf₁ := by
      rw [abs_mul]; exact mul_le_mul (hb₀ t).1 (hb₁ t).2.1 (abs_nonneg _) (by positivity)
    have h3 : Et * c₁ ^ 2 / 2 ≤ Et * c₁ ^ 2 - Mf₀ * Mf₁ := by
      have hmul := mul_le_mul_of_nonneg_right ht (sq_nonneg c₁)
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hc₁.ne')] at hmul; linarith
    have := abs_sub_abs_le_abs_sub (Et * F₁ ^ 2) (-(F₀ * F₁))
    rw [show Et * F₁ ^ 2 - -(F₀ * F₁) = (F₀ + Et * F₁) * F₁ by ring, abs_neg] at this; linarith
  have hF_ne : F₀ + Et * F₁ ≠ 0 := fun h0 ↦ by
    have : |F₀ + Et * F₁| * |F₁| = 0 := by rw [h0, abs_zero, zero_mul]
    linarith [show 0 < Et * c₁ ^ 2 / 2 by positivity]
  rw [(kmDarkSol_sub_breather_norm hρ0 hρ1 hδ₁ hδ₂ hk₂ n t).2 (hf₁ t) hF_ne,
    show C * Et⁻¹ = |ρ| * ((Mg₁ * Mf₀ + Mg₀ * Mf₁) / (Et * c₁ ^ 2 / 2)) by
      simp only [C]; field_simp [hEt_pos.ne', hc₁.ne']]
  exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
    (kmDark_pair_num_le (hb₀ t).1 (hb₀ t).2 (hb₁ t).2.1 (hb₁ t).2.2) (by positivity) hden_abs)
    (abs_nonneg _)

private lemma kmDark_comoving_decomp {ρ k₁ k₂ n₁ t₁ n₂ ε ξ₂ : ℝ} (hε : 0 < ε) :
    let Z₂ := Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ))
    let G₀ : ℂ := 1 - (ε : ℂ) * Z₂ * (Real.exp ξ₂ : ℂ)
    let G₂ : ℂ := (ε : ℂ) ^ 2 * (kmDarkA11 ρ k₁ : ℂ) *
      (1 - (ε : ℂ) * Z₂ * ((‖kmDarkA12 ρ k₁ k₂‖ ^ 2 * Real.exp ξ₂ : ℝ) : ℂ))
    let F₀ : ℝ := 1 + ε * Real.exp ξ₂
    let F₂ : ℝ := ε ^ 2 * kmDarkA11 ρ k₁ * (1 + ε * ‖kmDarkA12 ρ k₁ k₂‖ ^ 2 * Real.exp ξ₂)
    ∃ B₁ D₁ : ℝ, 0 ≤ B₁ ∧ 0 ≤ D₁ ∧ ∀ (n : ℤ) (t : ℝ), kmDarkZ2 ρ 0 k₂ n₂ n t = ξ₂ →
      ∃ (G₁ : ℂ) (F₁ : ℝ), ‖G₁‖ ≤ B₁ ∧ |F₁| ≤ D₁ ∧
        let Ex := Real.exp (k₁ * ((n : ℝ) - n₁))
        kmDarkG ρ 0 k₁ k₂ n₁ t₁ n₂ ε n t = G₀ + (Ex : ℂ) * G₁ + ((Ex ^ 2 : ℝ) : ℂ) * G₂ ∧
        kmDarkF ρ 0 k₁ k₂ n₁ t₁ n₂ ε n t = F₀ + Ex * F₁ + Ex ^ 2 * F₂ := by
  intro Z₂ G₀ G₂ F₀ F₂
  set W₁ := Real.exp (2 * kmPhi ρ k₁); set a₁₂ := kmDarkA12 ρ k₁ k₂; set a₁₁ := kmDarkA11 ρ k₁
  refine ⟨ε * (W₁ + W₁⁻¹) + ε ^ 2 * Real.exp ξ₂ * ‖a₁₂‖ * (W₁ + W₁⁻¹),
    2 * ε + 2 * ε ^ 2 * Real.exp ξ₂ * ‖a₁₂‖, by positivity, by positivity, fun n t hz2 ↦ ?_⟩
  set Ex := Real.exp (k₁ * ((n : ℝ) - n₁))
  set U := Complex.exp (I * ((kmSigmaI ρ 0 k₁ * (t - t₁) : ℝ) : ℂ))
  set G₁ : ℂ := -(ε : ℂ) * ((W₁ : ℂ) * U + (W₁ : ℂ)⁻¹ * U⁻¹) + (ε : ℂ) ^ 2 * Z₂ *
    (Real.exp ξ₂ : ℂ) * (a₁₂ * (W₁ : ℂ) * U + starRingEnd ℂ a₁₂ * (W₁ : ℂ)⁻¹ * U⁻¹)
  set F₁ : ℝ := 2 * ε * Real.cos (kmSigmaI ρ 0 k₁ * (t - t₁)) +
    2 * ε ^ 2 * Real.exp ξ₂ * ‖a₁₂‖ * Real.cos (kmSigmaI ρ 0 k₁ * (t - t₁) + Complex.arg a₁₂)
  have hU : ‖U‖ = 1 := by
    rw [show U = Complex.exp (((kmSigmaI ρ 0 k₁ * (t - t₁) : ℝ) : ℂ) * I) by
      dsimp only [U]; ring_nf, Complex.norm_exp_ofReal_mul_I]
  have hW₁ : ‖(W₁ : ℂ)‖ = W₁ := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have ha12_sq : ((‖kmDarkA12 ρ k₁ k₂‖ : ℂ) ^ 2) =
      kmDarkA12 ρ k₁ k₂ * starRingEnd ℂ (kmDarkA12 ρ k₁ k₂) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  refine ⟨G₁, F₁, ?_, ?_, ?_, ?_⟩
  · have hWU : ‖(W₁ : ℂ) * U + (W₁ : ℂ)⁻¹ * U⁻¹‖ ≤ W₁ + W₁⁻¹ := le_trans (norm_add_le _ _)
      (by rw [norm_mul, norm_mul, norm_inv, norm_inv, hW₁, hU, inv_one, mul_one, mul_one])
    have hs : ‖a₁₂ * (W₁ : ℂ) * U + starRingEnd ℂ a₁₂ * (W₁ : ℂ)⁻¹ * U⁻¹‖ ≤ ‖a₁₂‖ * (W₁ + W₁⁻¹) :=
      le_trans (norm_add_le _ _) (by rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj,
        hW₁, norm_inv, hW₁, norm_inv, hU, inv_one, mul_one, mul_one]; linarith)
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_left hWU hε.le
    · rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le,
        norm_exp_two_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ε ^ 2 * Real.exp ξ₂)]
  · refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_) <;>
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  · have hX₁ : Complex.exp (kmDarkZ1 ρ 0 k₁ n₁ t₁ n t) = (Ex : ℂ) * U := by
      rw [kmDarkZ1_apply, kmSigmaR_apply, Real.sin_zero, mul_zero, zero_mul, sub_zero,
        Complex.exp_add, Complex.ofReal_exp]
    have hY₁ : Complex.exp (starRingEnd ℂ (kmDarkZ1 ρ 0 k₁ n₁ t₁ n t)) = (Ex : ℂ) * U⁻¹ := by
      rw [kmDarkZ1_apply, kmSigmaR_apply, Real.sin_zero, mul_zero, zero_mul, sub_zero, map_add,
        map_mul, conj_I, conj_ofReal, conj_ofReal, show ((k₁ * ((n : ℝ) - n₁) : ℝ) : ℂ) +
        -I * ((kmSigmaI ρ 0 k₁ * (t - t₁) : ℝ) : ℂ) = ((k₁ * ((n : ℝ) - n₁) : ℝ) : ℂ) +
        -(I * ((kmSigmaI ρ 0 k₁ * (t - t₁) : ℝ) : ℂ)) by ring, Complex.exp_add, Complex.exp_neg,
        Complex.ofReal_exp]
    have hU_ne : U ≠ 0 := Complex.exp_ne_zero _
    have hW₁_ne : (W₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    rw [kmDarkG_eq_poly, hz2, ← Complex.ofReal_exp ξ₂, hX₁, hY₁]
    dsimp only [Ex, Z₂, G₀, G₁, G₂, a₁₁, a₁₂, W₁]; rw [← ha12_sq]; field_simp; push_cast; ring
  · rw [kmDarkF_eq_add_exp_z2, hz2, kmSigmaR_apply, Real.sin_zero, mul_zero, zero_mul, sub_zero,
      show Real.exp (2 * (k₁ * ((n : ℝ) - n₁))) = Ex ^ 2 by rw [two_mul, Real.exp_add, sq]]
    dsimp only [Ex, a₁₂, a₁₁, F₀, F₁, F₂]; rw [kmDarkA11_apply]; ring

private lemma kmDark_comoving_z2_pw {ρ k₂ : ℝ} (n₂ ξ₂ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₂ : 0 < k₂) (n : ℤ) :
    kmDarkZ2 ρ 0 k₂ n₂ n ((k₂ * ((n : ℝ) - n₂) - ξ₂) / darkSigmaPos ρ 0 k₂) = ξ₂ ∧
      planeWaveAL ρ 0 n ((k₂ * ((n : ℝ) - n₂) - ξ₂) / darkSigmaPos ρ 0 k₂) ≠ 0 := by
  have hσ₂ := (darkSigmaPos_zero_pos hρ0 hρ1 hδ₂ hk₂).ne'
  refine ⟨by rw [kmDarkZ2_apply]; field_simp [hσ₂]; ring, ?_⟩
  rw [planeWaveAL_apply]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne') (exp_ne_zero _)

/-- Co-moving dark-soliton limit as `n → -∞` along `z₂ = ξ₂`. -/
theorem tendsto_kmDarkSol_div_planeWaveAL_atBot_dark {ρ k₁ k₂ n₁ t₁ n₂ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hε : 0 < ε) (ξ₂ : ℝ) :
    let tComoving : ℤ → ℝ := fun n ↦ (k₂ * ((n : ℝ) - n₂) - ξ₂) / darkSigmaPos ρ 0 k₂
    Tendsto (fun n : ℤ ↦ kmDarkSol ρ 0 k₁ k₂ n₁ t₁ n₂ ε n (tComoving n) /
        planeWaveAL ρ 0 n (tComoving n)) atBot
      (nhds ((1 - (ε : ℂ) * Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ)) * (Real.exp ξ₂ : ℂ)) /
        ((1 + ε * Real.exp ξ₂ : ℝ) : ℂ))) := by
  intro tComoving
  have hcast_bot : Tendsto (fun n : ℤ ↦ (n : ℝ)) atBot atBot :=
    (tendsto_neg_atTop_atBot.comp ((tendsto_intCast_atTop_atTop (R := ℝ)).comp
      tendsto_neg_atBot_atTop)).congr fun n ↦ by simp
  have hexp1 : Tendsto (fun n : ℤ ↦ Real.exp (k₁ * ((n : ℝ) - n₁))) atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp (((hcast_bot.atBot_add (tendsto_const_nhds (x := -n₁))).congr
      fun n ↦ by simp [sub_eq_add_neg]).const_mul_atBot hk₁)
  rcases kmDark_comoving_decomp (ρ := ρ) (k₁ := k₁) (k₂ := k₂) (n₁ := n₁) (t₁ := t₁)
    (n₂ := n₂) (ξ₂ := ξ₂) hε with ⟨B₁, D₁, _, _, hb⟩
  have hG_tend : Tendsto (fun n : ℤ ↦ kmDarkG ρ 0 k₁ k₂ n₁ t₁ n₂ ε n (tComoving n)) atBot
      (nhds (1 - (ε : ℂ) * Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ)) * (Real.exp ξ₂ : ℂ))) :=
    tendsto_const_add_quad _ B₁ ((ε : ℂ) ^ 2 * (kmDarkA11 ρ k₁ : ℂ) * (1 - (ε : ℂ) *
      Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ)) *
        ((‖kmDarkA12 ρ k₁ k₂‖ ^ 2 * Real.exp ξ₂ : ℝ) : ℂ))) hexp1 (fun n ↦ by
      rcases hb n (tComoving n) (kmDark_comoving_z2_pw n₂ ξ₂ hρ0 hρ1 hδ₂ hk₂ n).1
        with ⟨G₁, _, hG1, _, hG_eq, _⟩
      exact ⟨G₁, hG1, by simpa only [Complex.real_smul, Complex.ofReal_pow] using hG_eq⟩)
  have hF_tend : Tendsto (fun n : ℤ ↦ kmDarkF ρ 0 k₁ k₂ n₁ t₁ n₂ ε n (tComoving n)) atBot
      (nhds (1 + ε * Real.exp ξ₂)) :=
    tendsto_const_add_quad _ D₁ (ε ^ 2 * kmDarkA11 ρ k₁ * (1 + ε * ‖kmDarkA12 ρ k₁ k₂‖ ^ 2 *
      Real.exp ξ₂)) hexp1 (fun n ↦ by
      rcases hb n (tComoving n) (kmDark_comoving_z2_pw n₂ ξ₂ hρ0 hρ1 hδ₂ hk₂ n).1
        with ⟨_, F₁, _, hF1, _, hF_eq⟩
      exact ⟨F₁, hF1, by simpa only [Real.norm_eq_abs, smul_eq_mul] using hF_eq⟩)
  refine (hG_tend.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hF_tend)
    (Complex.ofReal_ne_zero.mpr (by positivity))).congr fun n ↦ ?_
  simp only [Pi.div_apply, Function.comp_apply, kmDarkSol_apply, scalarHirotaAnsatz_apply]
  rw [mul_div_cancel_left₀ _ (kmDark_comoving_z2_pw n₂ ξ₂ hρ0 hρ1 hδ₂ hk₂ n).2]

/-- Co-moving dark-soliton limit as `n → +∞` along `z₂ = ξ₂`. -/
theorem tendsto_kmDarkSol_div_planeWaveAL_atTop_dark {ρ k₁ k₂ n₁ t₁ n₂ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁)
    (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hε : 0 < ε) (ξ₂ : ℝ) :
    let tComoving : ℤ → ℝ := fun n ↦ (k₂ * ((n : ℝ) - n₂) - ξ₂) / darkSigmaPos ρ 0 k₂
    Tendsto (fun n : ℤ ↦ kmDarkSol ρ 0 k₁ k₂ n₁ t₁ n₂ ε n (tComoving n) /
        planeWaveAL ρ 0 n (tComoving n)) atTop
      (nhds ((1 - (ε : ℂ) * Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ)) *
          ((‖kmDarkA12 ρ k₁ k₂‖ ^ 2 * Real.exp ξ₂ : ℝ) : ℂ)) /
        ((1 + ε * ‖kmDarkA12 ρ k₁ k₂‖ ^ 2 * Real.exp ξ₂ : ℝ) : ℂ))) := by
  intro tComoving
  have hexp_m1 : Tendsto (fun n : ℤ ↦ (Real.exp (k₁ * ((n : ℝ) - n₁)))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp ((((tendsto_intCast_atTop_atTop
      (R := ℝ)).atTop_add (tendsto_const_nhds (x := -n₁))).congr fun n ↦ by
      simp [sub_eq_add_neg]).const_mul_atTop hk₁))
  have ha₁₁_ne : kmDarkA11 ρ k₁ ≠ 0 := by rw [kmDarkA11_apply]; exact (kmA11_neg hδ₁).ne
  have ha₁₁C : (kmDarkA11 ρ k₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₁₁_ne
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  rcases kmDark_comoving_decomp (ρ := ρ) (k₁ := k₁) (k₂ := k₂) (n₁ := n₁) (t₁ := t₁)
    (n₂ := n₂) (ξ₂ := ξ₂) hε with ⟨B₁, D₁, _, _, hb⟩
  set G_top : ℂ := 1 - (ε : ℂ) * Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ)) *
    ((‖kmDarkA12 ρ k₁ k₂‖ ^ 2 * Real.exp ξ₂ : ℝ) : ℂ)
  set F_top : ℝ := 1 + ε * ‖kmDarkA12 ρ k₁ k₂‖ ^ 2 * Real.exp ξ₂
  have hG_tend : Tendsto (fun n : ℤ ↦ kmDarkG ρ 0 k₁ k₂ n₁ t₁ n₂ ε n (tComoving n) /
      ((ε ^ 2 * kmDarkA11 ρ k₁ * Real.exp (k₁ * ((n : ℝ) - n₁)) ^ 2 : ℝ) : ℂ))
      atTop (nhds G_top) :=
    tendsto_const_add_quad G_top (B₁ / (ε ^ 2 * |kmDarkA11 ρ k₁|))
      ((1 - (ε : ℂ) * Complex.exp (2 * I * (darkTheta ρ k₂ : ℂ)) * (Real.exp ξ₂ : ℂ)) /
        ((ε ^ 2 * kmDarkA11 ρ k₁ : ℝ) : ℂ)) hexp_m1 (fun n ↦ by
      rcases hb n (tComoving n) (kmDark_comoving_z2_pw n₂ ξ₂ hρ0 hρ1 hδ₂ hk₂ n).1
        with ⟨G₁, _, hG1, _, hG_eq, _⟩
      have hExC : (Real.exp (k₁ * ((n : ℝ) - n₁)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
      refine ⟨G₁ / ((ε ^ 2 * kmDarkA11 ρ k₁ : ℝ) : ℂ), ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ε)]
        exact div_le_div_of_nonneg_right hG1 (by positivity)
      · rw [hG_eq, Complex.real_smul, Complex.real_smul]; dsimp only [G_top]; push_cast
        field_simp; ring)
  have hF_tend : Tendsto (fun n : ℤ ↦ kmDarkF ρ 0 k₁ k₂ n₁ t₁ n₂ ε n (tComoving n) /
      (ε ^ 2 * kmDarkA11 ρ k₁ * Real.exp (k₁ * ((n : ℝ) - n₁)) ^ 2)) atTop (nhds F_top) :=
    tendsto_const_add_quad F_top (D₁ / (ε ^ 2 * |kmDarkA11 ρ k₁|))
      ((1 + ε * Real.exp ξ₂) / (ε ^ 2 * kmDarkA11 ρ k₁)) hexp_m1 (fun n ↦ by
      rcases hb n (tComoving n) (kmDark_comoving_z2_pw n₂ ξ₂ hρ0 hρ1 hδ₂ hk₂ n).1
        with ⟨_, F₁, _, hF1, _, hF_eq⟩
      have hEx : Real.exp (k₁ * ((n : ℝ) - n₁)) ≠ 0 := Real.exp_ne_zero _
      refine ⟨F₁ / (ε ^ 2 * kmDarkA11 ρ k₁), ?_, ?_⟩
      · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ε)]
        exact div_le_div_of_nonneg_right hF1 (by positivity)
      · rw [hF_eq, smul_eq_mul, smul_eq_mul]; dsimp only [F_top]; field_simp; ring)
  refine (hG_tend.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hF_tend)
    (Complex.ofReal_ne_zero.mpr (by positivity))).congr fun n ↦ ?_
  have hD : ((ε ^ 2 * kmDarkA11 ρ k₁ * Real.exp (k₁ * ((n : ℝ) - n₁)) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hε.ne') ha₁₁_ne)
      (pow_ne_zero 2 (Real.exp_ne_zero _)))
  simp only [Pi.div_apply, Function.comp_apply, kmDarkSol_apply, scalarHirotaAnsatz_apply,
    Complex.ofReal_div]
  rw [mul_div_cancel_left₀ _ (kmDark_comoving_z2_pw n₂ ξ₂ hρ0 hρ1 hδ₂ hk₂ n).2]
  exact div_div_div_cancel_right₀ hD _ _

/-! ### Section 4: Concrete global regularity witnesses and Section 2.3 errata -/

private lemma exp_sinh_cosh_rat (x a b : ℝ) (k : ℕ) (hx : |x / k| ≤ 1 := by norm_num)
    (ha : 0 < a := by norm_num)
    (hlo : a ≤ 1 + x / k + (x / k) ^ 2 / 2 + (x / k) ^ 3 / 6 + (x / k) ^ 4 / 24 +
      (x / k) ^ 5 / 120 - |x / k| ^ 6 * (7 / (720 * 6)) := by norm_num)
    (hhi : 1 + x / k + (x / k) ^ 2 / 2 + (x / k) ^ 3 / 6 + (x / k) ^ 4 / 24 +
      (x / k) ^ 5 / 120 + |x / k| ^ 6 * (7 / (720 * 6)) ≤ b := by norm_num)
    (hk : k ≠ 0 := by norm_num) :
    (a ^ k ≤ Real.exp x ∧ Real.exp x ≤ b ^ k) ∧
      (a ^ k - (a ^ k)⁻¹) / 2 ≤ Real.sinh x ∧ Real.sinh x ≤ (b ^ k - (b ^ k)⁻¹) / 2 ∧
      (a ^ k + (b ^ k)⁻¹) / 2 ≤ Real.cosh x ∧ Real.cosh x ≤ (b ^ k + (a ^ k)⁻¹) / 2 := by
  have hb := Real.exp_bound hx (by norm_num : 0 < 6)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_ofNat, pow_zero, pow_one] at hb
  rcases abs_sub_le_iff.mp hb with ⟨h1, h2⟩
  have he : a ^ k ≤ Real.exp x ∧ Real.exp x ≤ b ^ k := by
    rw [show Real.exp x = Real.exp (x / k) ^ k by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [Nat.cast_ne_zero.mpr hk]]
    exact ⟨pow_le_pow_left₀ ha.le (by linarith) k,
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) k⟩
  have hi : (b ^ k)⁻¹ ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ (a ^ k)⁻¹ := by
    rw [Real.exp_neg]; exact ⟨inv_anti₀ (Real.exp_pos x) he.2, inv_anti₀ (pow_pos ha k) he.1⟩
  rw [Real.sinh_eq, Real.cosh_eq]; exact ⟨he, by linarith, by linarith, by linarith, by linarith⟩

private lemma sqrt_one_sub_three_fifths_sq : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
  rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma kmDelta_three_fifths_gt_one {k₁ : ℝ} (hk : 2 < k₁) : 1 < kmDelta (3 / 5) k₁ := by
  have hS := Real.self_lt_sinh_iff.mpr (show (0 : ℝ) < |k₁| / 2 by positivity)
  rw [kmDelta_apply, sqrt_one_sub_three_fifths_sq]; linarith [le_abs_self k₁]

private lemma abs_kmA11_three_fifths_bounds {k₁ : ℝ} (c_lo c_hi a_lo a_hi : ℝ)
    (hδ₁ : 1 < kmDelta (3 / 5) k₁) (hc_lo : 0 < c_lo)
    (h_lo : c_lo ≤ Real.cosh (k₁ / 2)) (h_hi : Real.cosh (k₁ / 2) ≤ c_hi)
    (ha_lo : a_lo ≤ 16 / 9 - 25 / (9 * c_lo ^ 2)) (ha_hi : 16 / 9 - 25 / (9 * c_hi ^ 2) ≤ a_hi) :
    a_lo ≤ |kmA11 (3 / 5) k₁| ∧ |kmA11 (3 / 5) k₁| ≤ a_hi := by
  have hsh : Real.sinh (|k₁| / 2) ^ 2 = Real.cosh (k₁ / 2) ^ 2 - 1 := by
    rw [show |k₁| / 2 = |k₁ / 2| by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
      ← Real.abs_sinh, sq_abs, Real.sinh_sq]
  have habs : |kmA11 (3 / 5) k₁| = 16 / 9 - 25 / (9 * Real.cosh (k₁ / 2) ^ 2) := by
    rw [abs_of_neg (kmA11_neg hδ₁), kmA11_apply, sinh_kmPhi, Real.sq_sqrt (by nlinarith),
      kmDelta_apply, sqrt_one_sub_three_fifths_sq, mul_pow, hsh]
    have hc : Real.cosh (k₁ / 2) ≠ 0 := (Real.cosh_pos _).ne'; field_simp [hc]; ring
  have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 25) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_lo.le h_lo 2) (by norm_num : (0 : ℝ) ≤ 9))
  have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 25) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.cosh_pos _).le h_hi 2)
      (by norm_num : (0 : ℝ) ≤ 9))
  rw [habs]; exact ⟨by linarith, by linarith⟩

private lemma exp_arsinh_inv_sqrt_abs_kmA11 {ρ k₁ : ℝ} (hδ₁ : 1 < kmDelta ρ k₁) :
    let r := √(|kmA11 ρ k₁|)
    Real.cosh (k₁ / 2) / Real.sinh (kmPhi ρ k₁) = r⁻¹ ∧
      Real.exp (Real.arsinh r⁻¹) = (1 + √(1 + |kmA11 ρ k₁|)) / r := by
  intro r; have hr_pos : 0 < r := Real.sqrt_pos.mpr (abs_pos.mpr (kmA11_neg hδ₁).ne)
  have hsq : √(1 + r⁻¹ ^ 2) * r = √(1 + |kmA11 ρ k₁|) := by
    nth_rw 2 [← Real.sqrt_sq hr_pos.le]; rw [← Real.sqrt_mul (by positivity)]
    congr 1; rw [add_mul, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow,
      Real.sq_sqrt (abs_nonneg _), one_mul, add_comm]
  refine ⟨by dsimp only [r]; rw [sqrt_abs_kmA11 hδ₁, inv_div], ?_⟩
  rw [Real.arsinh, Real.exp_log (by positivity), eq_div_iff hr_pos.ne', add_mul,
    inv_mul_cancel₀ hr_pos.ne', hsq]

private lemma kmDarkCenter_lo_of_exp_lt {ρ k₁ n₁ : ℝ} {m : ℤ}
    (hδ₁ : 1 < kmDelta ρ k₁) (hk₁ : 0 < k₁)
    (hexp : 1 + √(1 + |kmA11 ρ k₁|) < Real.exp (k₁ * (n₁ - (m : ℝ)))) :
    (m : ℝ) + kmWidthG ρ k₁ / 2 < kmDarkCenter ρ k₁ n₁ 1 := by
  rcases exp_arsinh_inv_sqrt_abs_kmA11 hδ₁ with ⟨hA_eq, hexp_a⟩; set r := √(|kmA11 ρ k₁|)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (abs_pos.mpr (kmA11_neg hδ₁).ne)
  have hlt_log : Real.arsinh r⁻¹ + Real.log r < k₁ * (n₁ - (m : ℝ)) := by
    rw [← Real.exp_lt_exp, Real.exp_add, hexp_a, Real.exp_log hr_pos, div_mul_cancel₀ _ hr_pos.ne']
    exact hexp
  rw [kmWidthG_apply, kmDarkCenter_apply, one_mul, hA_eq]
  have h1 : k₁ * ((m : ℝ) + 2 / k₁ * Real.arsinh r⁻¹ / 2) = k₁ * (m : ℝ) + Real.arsinh r⁻¹ := by
    field_simp [hk₁.ne']
  have h2 : k₁ * (n₁ - Real.log r / k₁) = k₁ * n₁ - Real.log r := by field_simp [hk₁.ne']
  exact lt_of_mul_lt_mul_left (by linarith) hk₁.le

private lemma kmDarkCenter_hi_of_exp_lt {ρ k₁ k₂ n₁ : ℝ} {m : ℤ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hexp : 1 + √(1 + |kmA11 ρ k₁|) <
      |kmA11 ρ k₁| * ‖kmDarkA12 ρ k₁ k₂‖ * Real.exp (k₁ * ((m : ℝ) + 1 - n₁))) :
    kmDarkCenter ρ k₁ n₁ 1 - kmDarkDeltaN1 ρ k₁ k₂ + kmWidthG ρ k₁ / 2 < (m : ℝ) + 1 := by
  rcases exp_arsinh_inv_sqrt_abs_kmA11 hδ₁ with ⟨hA_eq, hexp_a⟩; set r := √(|kmA11 ρ k₁|)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (abs_pos.mpr (kmA11_neg hδ₁).ne)
  have ha11_pos : 0 < |kmA11 ρ k₁| := abs_pos.mpr (kmA11_neg hδ₁).ne
  have ha12_pos : 0 < ‖kmDarkA12 ρ k₁ k₂‖ :=
    norm_pos_iff.mpr (kmDarkA12_ne_zero hρ0 hρ1 hδ₁ hδ₂ hk₂.ne')
  have hlt_log : Real.arsinh r⁻¹ - Real.log r - Real.log ‖kmDarkA12 ρ k₁ k₂‖ <
      k₁ * ((m : ℝ) + 1 - n₁) := by
    rw [← Real.exp_lt_exp, Real.exp_sub, Real.exp_sub, hexp_a, Real.exp_log hr_pos,
      Real.exp_log ha12_pos, div_div, div_div, ← mul_assoc r r, ← sq, Real.sq_sqrt (abs_nonneg _),
      div_lt_iff₀ (mul_pos ha11_pos ha12_pos)]; linarith
  rw [kmWidthG_apply, kmDarkCenter_apply, kmDarkDeltaN1_eq_log_norm, one_mul, hA_eq]
  have h1 : k₁ * (n₁ - Real.log r / k₁ - Real.log ‖kmDarkA12 ρ k₁ k₂‖ / k₁ +
      2 / k₁ * Real.arsinh r⁻¹ / 2) =
      k₁ * n₁ + (Real.arsinh r⁻¹ - Real.log r - Real.log ‖kmDarkA12 ρ k₁ k₂‖) := by
    field_simp [hk₁.ne']; ring
  exact lt_of_mul_lt_mul_left (by linarith) hk₁.le

private lemma hirotaDelta_11_10_bounds :
    (77 / 100 : ℝ) < hirotaDelta (3 / 5) (11 / 10) ∧
      hirotaDelta (3 / 5) (11 / 10) < 78 / 100 ∧ |hirotaDelta (3 / 5) (11 / 10)| < 1 := by
  have hs := exp_sinh_cosh_rat (11 / 20) (1733 / 1000) (1734 / 1000) 1
  have hd : hirotaDelta (3 / 5) (11 / 10) = 4 / 3 * Real.sinh (11 / 20) := by
    rw [hirotaDelta_apply, sqrt_one_sub_three_fifths_sq,
      show (11 / 10 : ℝ) / 2 = 11 / 20 by norm_num]; ring
  exact ⟨by rw [hd]; linarith, by rw [hd]; linarith,
    abs_lt.mpr ⟨by rw [hd]; linarith, by rw [hd]; linarith⟩⟩

private lemma k37_bounds :
    1 < kmDelta (3 / 5) (37 / 10) ∧ (151 / 100 : ℝ) ≤ |kmA11 (3 / 5) (37 / 10)| ∧
      |kmA11 (3 / 5) (37 / 10)| ≤ 152 / 100 ∧
      (31 / 100 : ℝ) ≤ ‖kmDarkA12 (3 / 5) (37 / 10) (11 / 10)‖ := by
  have hδ₁ := kmDelta_three_fifths_gt_one (by norm_num : (2 : ℝ) < 37 / 10)
  have h37 := exp_sinh_cosh_rat (37 / 20) (1852 / 1000) (1853 / 1000) 3
  have ha11 := abs_kmA11_three_fifths_bounds (3254 / 1000) (3261 / 1000) (151 / 100) (152 / 100) hδ₁
    (by norm_num) (by rw [show (37 / 10 : ℝ) / 2 = 37 / 20 by norm_num]; linarith)
    (by rw [show (37 / 10 : ℝ) / 2 = 37 / 20 by norm_num]; linarith) (by norm_num) (by norm_num)
  have h13 := exp_sinh_cosh_rat (13 / 10) (1915 / 1000) (1916 / 1000) 2
  have h24 := exp_sinh_cosh_rat (12 / 5) (2224 / 1000) (2226 / 1000) 3
  have ha12_lo : (31 / 100 : ℝ) ≤ ‖kmDarkA12 (3 / 5) (37 / 10) (11 / 10)‖ := by
    rw [norm_kmDarkA12 (by norm_num) (by norm_num) hδ₁ hirotaDelta_11_10_bounds.2.2 (by norm_num),
      show ((37 / 10 : ℝ) - 11 / 10) / 2 = 13 / 10 by norm_num,
      show ((37 / 10 : ℝ) + 11 / 10) / 2 = 12 / 5 by norm_num,
      abs_of_pos (Real.sinh_pos_iff.mpr (by norm_num)),
      abs_of_pos (Real.sinh_pos_iff.mpr (by norm_num))]
    exact (le_div_iff₀ (Real.sinh_pos_iff.mpr (by norm_num))).mpr
      (by nlinarith only [h13.2.1, h24.2.2.1])
  exact ⟨hδ₁, ha11.1, ha11.2, ha12_lo⟩

private lemma k31_bounds :
    1 < kmDelta (3 / 5) (31 / 10) ∧ kmDelta (3 / 5) (31 / 10) < 301 / 100 ∧
      (1319 / 1000 : ℝ) ≤ |kmA11 (3 / 5) (31 / 10)| ∧ |kmA11 (3 / 5) (31 / 10)| ≤ 1320 / 1000 ∧
      (292 / 1000 : ℝ) ≤ ‖kmDarkA12 (3 / 5) (31 / 10) (11 / 10)‖ ∧
      ‖kmDarkA12 (3 / 5) (31 / 10) (11 / 10)‖ ≤ 293 / 1000 := by
  have hδ₁ := kmDelta_three_fifths_gt_one (by norm_num : (2 : ℝ) < 31 / 10)
  have h31 := exp_sinh_cosh_rat (31 / 20) (16763 / 10000) (16765 / 10000) 3
  have hδ₁_ub : kmDelta (3 / 5) (31 / 10) < 301 / 100 := by
    rw [kmDelta_apply, sqrt_one_sub_three_fifths_sq, show |(31 / 10 : ℝ)| / 2 = 31 / 20 by norm_num]
    linarith
  have ha11 := abs_kmA11_three_fifths_bounds (2461 / 1000) (2463 / 1000) (1319 / 1000)
    (1320 / 1000) hδ₁ (by norm_num) (by rw [show (31 / 10 : ℝ) / 2 = 31 / 20 by norm_num]; linarith)
    (by rw [show (31 / 10 : ℝ) / 2 = 31 / 20 by norm_num]; linarith) (by norm_num) (by norm_num)
  have hinv_lo : (Real.exp 1)⁻¹ ≤ (271828 / 100000 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have hinv_hi : (271829 / 100000 : ℝ)⁻¹ ≤ (Real.exp 1)⁻¹ :=
    inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hsh1 : (271828 / 100000 - (271828 / 100000 : ℝ)⁻¹) / 2 ≤ Real.sinh 1 ∧
      Real.sinh 1 ≤ (271829 / 100000 - (271829 / 100000 : ℝ)⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
    exact ⟨by linarith [Real.exp_one_gt_d9, hinv_lo], by linarith [Real.exp_one_lt_d9, hinv_hi]⟩
  have h21 := exp_sinh_cosh_rat (21 / 10) (2013 / 1000) (2014 / 1000) 3
  have ha12 := norm_kmDarkA12 (by norm_num) (by norm_num) hδ₁ hirotaDelta_11_10_bounds.2.2
    (by norm_num)
  rw [show ((31 / 10 : ℝ) - 11 / 10) / 2 = 1 by norm_num,
    show ((31 / 10 : ℝ) + 11 / 10) / 2 = 21 / 10 by norm_num,
    abs_of_pos (Real.sinh_pos_iff.mpr (by norm_num)),
    abs_of_pos (Real.sinh_pos_iff.mpr (by norm_num))] at ha12
  have hsh21 : 0 < Real.sinh (21 / 10) := Real.sinh_pos_iff.mpr (by norm_num)
  exact ⟨hδ₁, hδ₁_ub, ha11.1, ha11.2,
    by rw [ha12, le_div_iff₀ hsh21]; nlinarith only [hsh1.1, h21.2.2.1],
    by rw [ha12, div_le_iff₀ hsh21]; nlinarith only [hsh1.2, h21.2.1]⟩

private lemma kmDark_cell1_regularity {k₁ n₁ t₁ n₂ : ℝ} (hk₁ : 0 < k₁)
    (hδ₁ : 1 < kmDelta (3 / 5) k₁) (hδ₂ : |hirotaDelta (3 / 5) (11 / 10)| < 1)
    (h_lo : 1 + √(1 + |kmA11 (3 / 5) k₁|) < Real.exp (k₁ * (n₁ - 1)))
    (h_hi : 1 + √(1 + |kmA11 (3 / 5) k₁|) <
      |kmA11 (3 / 5) k₁| * ‖kmDarkA12 (3 / 5) k₁ (11 / 10)‖ * Real.exp (k₁ * (2 - n₁))) :
    (0 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 1 ∧ 1 < kmDelta (3 / 5) k₁ ∧
      |hirotaDelta (3 / 5) (11 / 10)| < 1 ∧
      kmWidthG (3 / 5) k₁ + |kmDarkDeltaN1 (3 / 5) k₁ (11 / 10)| < 1 ∧
      (1 : ℝ) + kmWidthG (3 / 5) k₁ / 2 < kmDarkCenter (3 / 5) k₁ n₁ 1 ∧
      kmDarkCenter (3 / 5) k₁ n₁ 1 - kmDarkDeltaN1 (3 / 5) k₁ (11 / 10) +
        kmWidthG (3 / 5) k₁ / 2 < 2 ∧
      IsDefocusingAL (kmDarkSol (3 / 5) 0 k₁ (11 / 10) n₁ t₁ n₂ 1) := by
  have hm_lo' := kmDarkCenter_lo_of_exp_lt (m := 1) hδ₁ hk₁
    (by simpa only [Int.cast_one] using h_lo)
  have hm_hi' := kmDarkCenter_hi_of_exp_lt (m := 1) (n₁ := n₁) (by norm_num) (by norm_num) hδ₁ hδ₂
    hk₁ (by norm_num) (by simpa only [Int.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] using h_hi)
  exact ⟨by norm_num, by norm_num, hδ₁, hδ₂, (kmWidthG_add_abs_deltaN1_lt_one_iff 1 (by norm_num)
    (by norm_num) hδ₁ hδ₂ hk₁ (by norm_num)).mpr ⟨1, n₁, hm_lo', hm_hi'⟩,
    by simpa only [Int.cast_one] using hm_lo',
    by simpa only [Int.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] using hm_hi',
    (isDefocusingAL_kmDarkSol_regular (m := 1) (t₁ := t₁) (n₂ := n₂) (by norm_num) (by norm_num)
      hδ₁ hδ₂ hk₁ (by norm_num) (by norm_num) hm_lo' hm_hi').2⟩

/-- Concrete global regularity witness (repaired Fig. 4, `k₁ = 37 / 10, n₁ = 7 / 5`). -/
theorem kmDark_fig4_repaired_regularity (t₁ n₂ : ℝ) :
    (0 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 1 ∧ 1 < kmDelta (3 / 5) (37 / 10) ∧
      |hirotaDelta (3 / 5) (11 / 10)| < 1 ∧
      kmWidthG (3 / 5) (37 / 10) + |kmDarkDeltaN1 (3 / 5) (37 / 10) (11 / 10)| < 1 ∧
      (1 : ℝ) + kmWidthG (3 / 5) (37 / 10) / 2 < kmDarkCenter (3 / 5) (37 / 10) (7 / 5) 1 ∧
      kmDarkCenter (3 / 5) (37 / 10) (7 / 5) 1 - kmDarkDeltaN1 (3 / 5) (37 / 10) (11 / 10) +
        kmWidthG (3 / 5) (37 / 10) / 2 < 2 ∧
      IsDefocusingAL (kmDarkSol (3 / 5) 0 (37 / 10) (11 / 10) (7 / 5) t₁ n₂ 1) := by
  rcases k37_bounds with ⟨hδ₁, ha11_lo, ha11_hi, ha12_lo⟩
  have hsqrt : √(1 + |kmA11 (3 / 5) (37 / 10)|) < 16 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [ha11_hi]
  have hl := exp_sinh_cosh_rat (37 / 25) (2095 / 1000) (2096 / 1000) 2
  have hr := exp_sinh_cosh_rat (111 / 50) (2095 / 1000) (2096 / 1000) 3
  have hp : (46 / 100 : ℝ) ≤ |kmA11 (3 / 5) (37 / 10)| *
      ‖kmDarkA12 (3 / 5) (37 / 10) (11 / 10)‖ := by nlinarith only [ha11_lo, ha12_lo]
  refine kmDark_cell1_regularity (by norm_num) hδ₁ hirotaDelta_11_10_bounds.2.2
    (by rw [show (37 / 10 : ℝ) * (7 / 5 - 1) = 37 / 25 by norm_num]; linarith only [hsqrt, hl.1.1])
    (by rw [show (37 / 10 : ℝ) * (2 - 7 / 5) = 111 / 50 by norm_num]
        nlinarith only [hsqrt, hp, hr.1.1])

/-- Concrete global regularity witness (shifted `n₁ = 27 / 20` at `k₁ = 31 / 10`). -/
theorem kmDark_shifted_n1_regularity (t₁ n₂ : ℝ) :
    (0 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 1 ∧ 1 < kmDelta (3 / 5) (31 / 10) ∧
      |hirotaDelta (3 / 5) (11 / 10)| < 1 ∧
      kmWidthG (3 / 5) (31 / 10) + |kmDarkDeltaN1 (3 / 5) (31 / 10) (11 / 10)| < 1 ∧
      (1 : ℝ) + kmWidthG (3 / 5) (31 / 10) / 2 < kmDarkCenter (3 / 5) (31 / 10) (27 / 20) 1 ∧
      kmDarkCenter (3 / 5) (31 / 10) (27 / 20) 1 - kmDarkDeltaN1 (3 / 5) (31 / 10) (11 / 10) +
        kmWidthG (3 / 5) (31 / 10) / 2 < 2 ∧
      IsDefocusingAL (kmDarkSol (3 / 5) 0 (31 / 10) (11 / 10) (27 / 20) t₁ n₂ 1) := by
  rcases k31_bounds with ⟨hδ₁, _, ha11_lo, ha11_hi, ha12_lo, _⟩
  have hsqrt : √(1 + |kmA11 (3 / 5) (31 / 10)|) < 153 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [ha11_hi]
  have hl := exp_sinh_cosh_rat (217 / 200) (1720 / 1000) (1721 / 1000) 2
  have hr := exp_sinh_cosh_rat (403 / 200) (1957 / 1000) (1958 / 1000) 3
  have hp : (38 / 100 : ℝ) ≤ |kmA11 (3 / 5) (31 / 10)| *
      ‖kmDarkA12 (3 / 5) (31 / 10) (11 / 10)‖ := by nlinarith only [ha11_lo, ha12_lo]
  refine kmDark_cell1_regularity (by norm_num) hδ₁ hirotaDelta_11_10_bounds.2.2
    (by rw [show (31 / 10 : ℝ) * (27 / 20 - 1) = 217 / 200 by norm_num]
        linarith only [hsqrt, hl.1.1])
    (by rw [show (31 / 10 : ℝ) * (2 - 27 / 20) = 403 / 200 by norm_num]
        nlinarith only [hsqrt, hp, hr.1.1])

private lemma not_continuousAt_kmDarkSol_of_zero {ρ k₀ k₁ k₂ n₁ t₁ n₂ ε : ℝ} {n : ℤ} {t_star : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1)
    (hk₂ : k₂ ≠ 0) (hf_zero : kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t_star = 0)
    (hopp : kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n - 1) t_star *
      kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε (n + 1) t_star < 0)
    (hnoniso : ∃ a < t_star, ∀ s ∈ Set.Ico a t_star, kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n s ≠ 0) :
    ¬ ContinuousAt (kmDarkSol ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n) t_star := by
  intro hc
  have hH2 := scalarHirotaH2_kmDarkHirota (k₀ := k₀) (n₁ := n₁) (t₁ := t₁) (n₂ := n₂) (ε := ε)
    n t_star hρ0 hρ1 hδ₁ hδ₂ hk₂
  rw [scalarHirotaH2_apply, hf_zero, zero_pow two_ne_zero, zero_sub] at hH2
  have hg_sq : 0 < ρ ^ 2 * ‖kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t_star‖ ^ 2 := by
    nlinarith only [hH2, show (0 : ℝ) < 1 - ρ ^ 2 by nlinarith only [hρ0, hρ1], hopp]
  have hg_pos : 0 < ‖kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t_star‖ := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg _), zero_pow two_ne_zero, mul_zero]
      at hg_sq; exact lt_irrefl _ hg_sq
  have hq_ev : ∀ᶠ t in nhds t_star, ‖kmDarkSol ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t‖ < 1 :=
    (continuous_norm.continuousAt.comp hc).eventually (gt_mem_nhds (by
      simp only [Function.comp_apply, kmDarkSol_apply, scalarHirotaAnsatz_apply, hf_zero,
        Complex.ofReal_zero, div_zero, mul_zero, norm_zero]; norm_num))
  have hg_ev : ∀ᶠ t in nhds t_star,
      ‖kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t_star‖ / 2 < ‖kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t‖ :=
    (continuous_norm.continuousAt.comp
      (hasDerivAt_kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t_star).continuousAt).eventually
      (lt_mem_nhds (by simp only [Function.comp_apply]; linarith))
  have hf_ev : ∀ᶠ t in nhds t_star,
      |kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t| < ρ * (‖kmDarkG ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t_star‖ / 2) :=
    (continuous_abs.continuousAt.comp
      (hasDerivAt_kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n t_star).continuousAt).eventually
      (gt_mem_nhds (by simp only [Function.comp_apply, hf_zero, abs_zero]; positivity))
  rcases hnoniso with ⟨a, ha_lt, ha_ne⟩
  rcases Metric.eventually_nhds_iff.mp (hq_ev.and (hg_ev.and hf_ev)) with ⟨δ, hδ_pos, hδ_prop⟩
  set s := t_star - min (δ / 2) ((t_star - a) / 2)
  have hmin : 0 < min (δ / 2) ((t_star - a) / 2) := lt_min (half_pos hδ_pos) (by linarith)
  rcases hδ_prop (y := s) (by
    rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [min_le_left (δ / 2) ((t_star - a) / 2)])
    with ⟨hs_q, hs_g, hs_f⟩
  have hs_fabs : 0 < |kmDarkF ρ k₀ k₁ k₂ n₁ t₁ n₂ ε n s| :=
    abs_pos.mpr (ha_ne s ⟨by linarith [min_le_right (δ / 2) ((t_star - a) / 2)], by linarith⟩)
  rw [kmDarkSol_apply, scalarHirotaAnsatz_apply, norm_mul, norm_planeWaveAL, abs_of_pos hρ0,
    norm_div, Complex.norm_real, Real.norm_eq_abs, ← mul_div_assoc, div_lt_one hs_fabs] at hs_q
  linarith [mul_lt_mul_of_pos_left hs_g hρ0]

private lemma printedFig4_f2_sign_changes :
    kmDarkF (3 / 5) 0 (31 / 10) (11 / 10) (7 / 5) 0 3 1 2 0 < 0 ∧
      ∃ t_pos < (0 : ℝ), 0 < kmDarkF (3 / 5) 0 (31 / 10) (11 / 10) (7 / 5) 0 3 1 2 t_pos := by
  rcases k31_bounds with ⟨hδ₁, hδ₁_ub, ha11_lo, ha11_hi, ha12_lo, ha12_hi⟩
  rcases hirotaDelta_11_10_bounds with ⟨hδ₂_lo, hδ₂_hi, _⟩
  set a₁₂ := kmDarkA12 (3 / 5) (31 / 10) (11 / 10); set σᵢ := kmSigmaI (3 / 5) 0 (31 / 10)
  have h93 := exp_sinh_cosh_rat (93 / 50) (1858 / 1000) (1859 / 1000) 3
  have h93_e : (6414 / 1000 : ℝ) ≤ Real.exp (93 / 50) ∧ Real.exp (93 / 50) ≤ 6425 / 1000 :=
    ⟨le_trans (by norm_num) h93.1.1, le_trans h93.1.2 (by norm_num)⟩
  have hu : (187 / 100 : ℝ) ≤ ‖a₁₂‖ * Real.exp (93 / 50) ∧
      ‖a₁₂‖ * Real.exp (93 / 50) ≤ 189 / 100 :=
    ⟨le_trans (by norm_num) (mul_le_mul ha12_lo h93_e.1 (by norm_num) (norm_nonneg _)),
      le_trans (mul_le_mul ha12_hi h93_e.2 (Real.exp_pos _).le (by norm_num)) (by norm_num)⟩
  have hf_eq (t : ℝ) : kmDarkF (3 / 5) 0 (31 / 10) (11 / 10) (7 / 5) 0 3 1 2 t =
      (1 + 2 * Real.exp (93 / 50) * Real.cos (σᵢ * t) -
        |kmA11 (3 / 5) (31 / 10)| * Real.exp (93 / 50) ^ 2) +
        Real.exp (kmDarkZ2 (3 / 5) 0 (11 / 10) 3 2 t) *
          (1 + 2 * ‖a₁₂‖ * Real.exp (93 / 50) * Real.cos (σᵢ * t + Complex.arg a₁₂) -
            |kmA11 (3 / 5) (31 / 10)| * (‖a₁₂‖ * Real.exp (93 / 50)) ^ 2) := by
    rw [kmDarkF_eq_add_exp_z2]
    simp only [kmSigmaR_apply, Real.sin_zero, mul_zero, zero_mul, sub_zero, one_mul, mul_one]
    rw [show (31 / 10 : ℝ) * (((2 : ℤ) : ℝ) - 7 / 5) = 93 / 50 by push_cast; norm_num,
      show 2 * (93 / 50 : ℝ) = 93 / 50 + 93 / 50 by ring, Real.exp_add, ← sq]
    conv_lhs => rw [show kmA11 (3 / 5) (31 / 10) = -|kmA11 (3 / 5) (31 / 10)| by
      rw [abs_of_neg (kmA11_neg hδ₁), neg_neg]]
    dsimp only [σᵢ, a₁₂]; ring
  refine ⟨?_, ?_⟩
  · rw [hf_eq 0, mul_zero, Real.cos_zero, zero_add]
    have hz2 : Real.exp (kmDarkZ2 (3 / 5) 0 (11 / 10) 3 2 0) ≤ 1 := by
      rw [kmDarkZ2_apply, mul_zero, sub_zero, Real.exp_le_one_iff]; push_cast; norm_num
    have hcos := le_trans (mul_le_of_le_one_right (by positivity)
      (Real.cos_le_one (Complex.arg a₁₂))) hu.2
    have hp_lo := mul_le_mul ha11_lo (pow_le_pow_left₀ (by norm_num) hu.1 2)
      (by norm_num) (abs_nonneg _)
    have hF0_lo := mul_le_mul ha11_lo (pow_le_pow_left₀ (by norm_num) h93_e.1 2)
      (by norm_num) (abs_nonneg _)
    nlinarith only [Real.exp_pos (kmDarkZ2 (3 / 5) 0 (11 / 10) 3 2 0), hz2,
      show 1 + 2 * ‖a₁₂‖ * Real.exp (93 / 50) * Real.cos (Complex.arg a₁₂) -
        |kmA11 (3 / 5) (31 / 10)| * (‖a₁₂‖ * Real.exp (93 / 50)) ^ 2 ≤ 5 by
        linarith only [hcos, hp_lo],
      show 1 + 2 * Real.exp (93 / 50) * 1 -
        |kmA11 (3 / 5) (31 / 10)| * Real.exp (93 / 50) ^ 2 < -10 by linarith only [h93_e.2, hF0_lo]]
  · have hσᵢ_pos : 0 < σᵢ := kmSigmaI_zero_pos (by norm_num) hδ₁
    set t_pos : ℝ := (-Complex.arg a₁₂ - 100 * Real.pi) / σᵢ
    have hσᵢ_ub : σᵢ < 125 / 10 := by
      have hsq_lt : √(kmDelta (3 / 5) (31 / 10) ^ 2 - 1) < 285 / 100 := by
        rw [Real.sqrt_lt' (by norm_num)]; nlinarith only [hδ₁_ub, hδ₁]
      dsimp only [σᵢ]; rw [kmSigmaI_eq_delta hδ₁, Real.cos_zero, mul_one]
      linarith only [mul_lt_mul' hδ₁_ub.le hsq_lt (Real.sqrt_nonneg _) (by positivity)]
    have ht_neg_lb : (23 : ℝ) < -t_pos := by
      rw [show -t_pos = (Complex.arg a₁₂ + 100 * Real.pi) / σᵢ by dsimp only [t_pos]; ring,
        lt_div_iff₀ hσᵢ_pos]; linarith only [Complex.neg_pi_lt_arg a₁₂, Real.pi_gt_three, hσᵢ_ub]
    have hcos_arccos : Real.cos (darkTheta (3 / 5) (11 / 10)) = hirotaDelta (3 / 5) (11 / 10) := by
      rw [darkTheta_apply]
      exact Real.cos_arccos (by linarith only [hδ₂_lo]) (by linarith only [hδ₂_hi])
    have hσ₂_lb : (65 / 100 : ℝ) < darkSigmaPos (3 / 5) 0 (11 / 10) := by
      rw [darkSigmaPos_apply, Real.sin_zero, Real.cos_zero, mul_zero, add_zero, mul_one,
        Real.sin_two_mul, hcos_arccos]
      have hsin_lb : (6 / 10 : ℝ) < Real.sin (darkTheta (3 / 5) (11 / 10)) := by
        rw [darkTheta_apply, Real.sin_arccos, Real.lt_sqrt (by norm_num)]
        nlinarith only [hδ₂_lo, hδ₂_hi]
      nlinarith only [hδ₂_lo, hsin_lb]
    have hez2_lb : (20000 : ℝ) < Real.exp (kmDarkZ2 (3 / 5) 0 (11 / 10) 3 2 t_pos) := by
      have hpow : (27 / 10 : ℝ) ^ 10 ≤ Real.exp (10 : ℝ) := by
        nth_rw 2 [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num]; rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 10
      have hz2 : (10 : ℝ) < kmDarkZ2 (3 / 5) 0 (11 / 10) 3 2 t_pos := by
        rw [kmDarkZ2_apply]; push_cast; nlinarith only [hσ₂_lb, ht_neg_lb]
      exact lt_of_le_of_lt (by norm_num) (lt_of_le_of_lt hpow (Real.exp_lt_exp.mpr hz2))
    have hcos_one : Real.cos (σᵢ * t_pos + Complex.arg a₁₂) = 1 := by
      rw [show σᵢ * t_pos + Complex.arg a₁₂ = ((-50 : ℤ) : ℝ) * (2 * Real.pi) by
        dsimp only [t_pos]; field_simp [hσᵢ_pos.ne']; push_cast; ring, Real.cos_int_mul_two_pi]
    refine ⟨t_pos, div_neg_of_neg_of_pos
      (by linarith only [Complex.neg_pi_lt_arg a₁₂, Real.pi_pos]) hσᵢ_pos, ?_⟩
    rw [hf_eq t_pos, hcos_one]
    have hF0_hi := mul_le_mul ha11_hi (pow_le_pow_left₀ (Real.exp_pos _).le h93_e.2 2)
      (sq_nonneg _) (by norm_num)
    have hp_hi := mul_le_mul ha11_hi (pow_le_pow_left₀ (by positivity) hu.2 2)
      (sq_nonneg _) (by norm_num)
    have hmid : -(6425 / 1000 : ℝ) ≤ Real.exp (93 / 50) * Real.cos (σᵢ * t_pos) := by
      nlinarith only [h93_e.2, Real.neg_one_le_cos (σᵢ * t_pos), Real.exp_pos (93 / 50)]
    nlinarith only [hez2_lb,
      show (-80 : ℝ) ≤ 1 + 2 * Real.exp (93 / 50) * Real.cos (σᵢ * t_pos) -
        |kmA11 (3 / 5) (31 / 10)| * Real.exp (93 / 50) ^ 2 by linarith only [hmid, hF0_hi],
      show (1 / 50 : ℝ) ≤ 1 + 2 * ‖a₁₂‖ * Real.exp (93 / 50) * 1 -
        |kmA11 (3 / 5) (31 / 10)| * (‖a₁₂‖ * Real.exp (93 / 50)) ^ 2 by linarith only [hu.1, hp_hi]]

/-- Singularity and discontinuity witness for printed Fig. 4 (`paper.tex:750`). -/
theorem exists_singularity_kmDarkSol_printedFig4 :
    ∃ t_star < (0 : ℝ),
      kmDarkF (3 / 5) 0 (31 / 10) (11 / 10) (7 / 5) 0 3 1 2 t_star = 0 ∧
      ¬ ContinuousAt (kmDarkSol (3 / 5) 0 (31 / 10) (11 / 10) (7 / 5) 0 3 1 2) t_star ∧
      ¬ DifferentiableAt ℝ (kmDarkSol (3 / 5) 0 (31 / 10) (11 / 10) (7 / 5) 0 3 1 2) t_star := by
  rcases k31_bounds with ⟨hδ₁, _, ha11_lo, ha11_hi, ha12_lo, _⟩
  have hδ₂ := hirotaDelta_11_10_bounds.2.2
  set f := kmDarkF (3 / 5) 0 (31 / 10) (11 / 10) (7 / 5) 0 3 1
  have hsqrt : √(1 + |kmA11 (3 / 5) (31 / 10)|) < 153 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [ha11_hi]
  have hf1_pos : ∀ t : ℝ, 0 < f 1 t := by
    have hl := exp_sinh_cosh_rat (31 / 25) (1858 / 1000) (1859 / 1000) 2
    exact fun t ↦ kmDarkF_pos_of_le (by norm_num) (by norm_num) hδ₁ hδ₂ (by norm_num) (by norm_num)
      (by norm_num) (kmDarkCenter_lo_of_exp_lt (m := 1) hδ₁ (by norm_num) (by
        rw [show (31 / 10 : ℝ) * (7 / 5 - ((1 : ℤ) : ℝ)) = 31 / 25 by push_cast; ring]
        linarith only [hsqrt, hl.1.1])) le_rfl t
  have hf3_neg : ∀ t : ℝ, f 3 t < 0 := by
    have hpow : (27 / 10 : ℝ) ^ 4 ≤ Real.exp (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 4
    have hexp_3 : (50 : ℝ) ≤ Real.exp (31 / 10 * (((2 : ℤ) : ℝ) + 1 - 7 / 5)) :=
      le_trans (by norm_num) (le_trans hpow (Real.exp_le_exp.mpr (by push_cast; norm_num)))
    have hp : (38 / 100 : ℝ) ≤ |kmA11 (3 / 5) (31 / 10)| *
        ‖kmDarkA12 (3 / 5) (31 / 10) (11 / 10)‖ := by nlinarith only [ha11_lo, ha12_lo]
    exact fun t ↦ kmDarkF_neg_of_ge (by norm_num) (by norm_num) hδ₁ hδ₂ (by norm_num) (by norm_num)
      (by norm_num) (kmDarkCenter_hi_of_exp_lt (m := 2) (n₁ := 7 / 5) (by norm_num) (by norm_num)
        hδ₁ hδ₂ (by norm_num) (by norm_num) (by nlinarith only [hsqrt, hp, hexp_3])) (by omega) t
  rcases printedFig4_f2_sign_changes with ⟨hf2_zero, t_pos, ht_pos_neg, hf2_pos⟩
  have hf2_cont : Continuous (f 2) := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_kmDarkF (3 / 5) 0 (31 / 10) (11 / 10) (7 / 5) 0 3 1 2 t).continuousAt
  set S : Set ℝ := {t : ℝ | t ∈ Set.Icc t_pos 0 ∧ f 2 t = 0}
  have hS_ne : S.Nonempty := by
    rcases intermediate_value_Icc' ht_pos_neg.le hf2_cont.continuousOn ⟨hf2_zero.le, hf2_pos.le⟩
      with ⟨t, ht_mem, ht_eq⟩; exact ⟨t, ht_mem, ht_eq⟩
  have hS_bdd : BddBelow S := ⟨t_pos, fun _ ht ↦ ht.1.1⟩
  set t_star := sInf S
  have ht_mem : t_star ∈ S :=
    (isClosed_Icc.inter (isClosed_eq hf2_cont continuous_const)).csInf_mem hS_ne hS_bdd
  have ht_pos_lt : t_pos < t_star :=
    lt_of_le_of_ne ht_mem.1.1 (fun h ↦ by linarith only [h ▸ ht_mem.2, hf2_pos])
  have ht_lt_zero : t_star < 0 :=
    lt_of_le_of_ne ht_mem.1.2 (fun h ↦ by linarith only [h ▸ ht_mem.2, hf2_zero])
  have hnoniso : ∃ a < t_star, ∀ s ∈ Set.Ico a t_star, f 2 s ≠ 0 := ⟨t_pos, ht_pos_lt, fun s hs h0 ↦
    by linarith only [csInf_le hS_bdd (⟨⟨hs.1, le_trans hs.2.le ht_lt_zero.le⟩, h0⟩ : s ∈ S), hs.2]⟩
  have hopp : f (2 - 1) t_star * f (2 + 1) t_star < 0 := by
    rw [show (2 - 1 : ℤ) = 1 by norm_num, show (2 + 1 : ℤ) = 3 by norm_num]
    exact mul_neg_of_pos_of_neg (hf1_pos t_star) (hf3_neg t_star)
  have hnot_cont := not_continuousAt_kmDarkSol_of_zero (by norm_num) (by norm_num) hδ₁ hδ₂
    (by norm_num) ht_mem.2 hopp hnoniso
  exact ⟨t_star, ht_lt_zero, ht_mem.2, hnot_cont, fun hd ↦ hnot_cont hd.continuousAt⟩

/-- Printed Fig. 4 counterexample (`paper.tex:750`): parameters do not solve `IsDefocusingAL`. -/
theorem not_isDefocusingAL_kmDarkSol_printedFig4 :
    ¬ IsDefocusingAL (kmDarkSol (3 / 5) 0 (31 / 10) (11 / 10) (7 / 5) 0 3 1) := by
  intro h; rw [isDefocusingAL_iff] at h
  rcases exists_singularity_kmDarkSol_printedFig4 with ⟨t_star, _, _, _, hnot_diff⟩
  have ht := h 2 t_star; rw [isDefocusingALAt_iff] at ht; exact hnot_diff ht.1

private lemma one_lt_abs_re_log_kmDarkA12 {ρ k₁ k₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ₁ : 1 < kmDelta ρ k₁) (hδ₂ : |hirotaDelta ρ k₂| < 1) (hk₁ : k₂ < k₁) (hk₂ : 1 < k₂) :
    1 < |(Complex.log (kmDarkA12 ρ k₁ k₂)).re| := by
  have hk₂_pos : 0 < k₂ := by linarith
  have hne := kmDarkA12_ne_zero hρ0 hρ1 hδ₁ hδ₂ hk₂_pos.ne'
  have hnorm_eq := norm_kmDarkA12 hρ0 hρ1 hδ₁ hδ₂ hk₂_pos.ne'
  rw [abs_of_pos (Real.sinh_pos_iff.mpr (by linarith)),
    abs_of_pos (Real.sinh_pos_iff.mpr (by linarith))] at hnorm_eq
  have hexp_lt : Real.exp 1 * Real.sinh ((k₁ - k₂) / 2) < Real.sinh ((k₁ + k₂) / 2) := by
    have h1 := Real.exp_lt_exp.mpr (by linarith : (k₁ - k₂) / 2 + 1 < (k₁ + k₂) / 2)
    have h2 := Real.exp_lt_exp.mpr (by linarith : -((k₁ + k₂) / 2) < -((k₁ - k₂) / 2) + 1)
    rw [Real.exp_add] at h1 h2; rw [Real.sinh_eq, Real.sinh_eq]; linarith
  have hlt_inv : ‖kmDarkA12 ρ k₁ k₂‖ < Real.exp (-1) := by
    rw [hnorm_eq, Real.exp_neg, div_lt_iff₀ (Real.sinh_pos_iff.mpr (by linarith)),
      ← div_eq_inv_mul, lt_div_iff₀ (Real.exp_pos 1), mul_comm _ (Real.exp 1)]; exact hexp_lt
  have hlog_lt := Real.log_lt_log (norm_pos_iff.mpr hne) hlt_inv
  rw [Real.log_exp] at hlog_lt; rw [Complex.log_re, abs_of_neg (by linarith)]; linarith

/-- Erratum for `paper.tex:763`: `1 < g(ρ, k₁) + |Re log a₁₂|` at `k₁ = 31/10` and `37/10`. -/
theorem not_kmWidthG_add_abs_re_log_lt_one_erratum :
    1 < kmWidthG (3 / 5) (31 / 10) +
        |(Complex.log (kmDarkA12 (3 / 5) (31 / 10) (11 / 10))).re| ∧
      1 < kmWidthG (3 / 5) (37 / 10) +
        |(Complex.log (kmDarkA12 (3 / 5) (37 / 10) (11 / 10))).re| := by
  have hδ₂ := hirotaDelta_11_10_bounds.2.2
  have hδ₁_31 := k31_bounds.1; have hδ₁_37 := k37_bounds.1
  have hg_pos : ∀ k₁, 0 < k₁ → 1 < kmDelta (3 / 5) k₁ → 0 < kmWidthG (3 / 5) k₁ := fun k₁ hk hδ ↦ by
    rw [kmWidthG_apply]
    exact mul_pos (div_pos two_pos hk)
      (Real.arsinh_pos_iff.mpr (div_pos (Real.cosh_pos _) (sinh_kmPhi_pos hδ)))
  have h31 := one_lt_abs_re_log_kmDarkA12 (by norm_num) (by norm_num) hδ₁_31 hδ₂
    (by norm_num) (by norm_num)
  have h37 := one_lt_abs_re_log_kmDarkA12 (by norm_num) (by norm_num) hδ₁_37 hδ₂
    (by norm_num) (by norm_num)
  exact ⟨by linarith [hg_pos (31 / 10) (by norm_num) hδ₁_31],
    by linarith [hg_pos (37 / 10) (by norm_num) hδ₁_37]⟩

end Papers.arxiv_2606_05123

end
