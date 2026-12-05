module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. I. Jafarov, S. M. Nagiyev, J. Van der
   Jeugt, "Impact of the non-canonical approach to the exact solution of the ideal
   one-dimensional electron gas confined with an anisotropic quantum wire of oscillator-shaped
   profile", arXiv:2605.08986 (v1), https://arxiv.org/abs/2605.08986v1, DOI:
   https://doi.org/10.1140/epjp/s13360-026-07764-9. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08986.CanonicalSolution
public import Papers.arxiv_2605_08986.CylindricalSeparation
public import Mathlib.Analysis.Fourier.LpSpace

import PaperLib.NumericalAnalysis.Quadrature.GaussLaguerre
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-!
# Canonical Orthonormality and Axial Continuum Normalization

Formalization of the orthogonality and continuum normalization results in Section 3 of
`arXiv:2605.08986v1`: generalized Laguerre polynomial orthogonality (`lp-or`), radial
`L²((0, \infty), \rho d\rho)` and 2D polar-coordinate `L²(\mathbb{R}^2)` orthonormality, and
axial continuum normalization (infinite `L²(\mathbb{R})` norm, finite-box `[0, L]`
orthonormality, and Plancherel unitarity), under standard Lean axioms.

## Main declarations

* `canonical_genLaguerre_orthogonality`, `integral_canonicalRadialWavefn_mul_rho`,
  `integral_canonicalWavefn2DCart_mul` (using `setIntegral_canonicalAngularWavefn_mul_Ioo` from
  `CylindricalSeparation`).
* `not_integrable_norm_sq_axialWavefn`, `axialBoxWavefn`, `axialBoxWavefn_def`,
  `integral_axialBoxWavefn_mul`, `integral_canonicalWavefn3DBox_mul`,
  `axial_plancherel_integral`, `schwartz_plancherel_integral`.
-/

public section

namespace Papers.arxiv_2605_08986

open Real Complex Set Filter MeasureTheory
open scoped Nat Topology Interval ComplexInnerProductSpace FourierTransform

section CanonicalOrthogonalityAndContinuum

/-- Generalized Laguerre polynomial orthogonality (`\ref{lp-or}`). -/
theorem canonical_genLaguerre_orthogonality {a : ℝ} (ha : -1 < a) (m : ℤ) (n n' : ℕ) :
    let d := canonicalLaguerreIndex a m
    ∫ x in Set.Ioi (0 : ℝ),
      (Polynomial.genLaguerre ℝ d n).eval x * (Polynomial.genLaguerre ℝ d n').eval x *
        (x ^ d * Real.exp (-x)) =
      if n = n' then Real.Gamma (d + n' + 1) / (n' ! : ℝ) else 0 :=
  Polynomial.integral_genLaguerre_mul (by linarith [canonicalLaguerreIndex_nonneg ha m]) n n'

/-- Radial `L^2((0, \infty), \rho\,\mathrm{d}\rho)` orthonormality of `canonicalRadialWavefn`. -/
theorem integral_canonicalRadialWavefn_mul_rho {m₀ ω₀ ℏ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω₀)
    (hℏ : 0 < ℏ) (ha : -1 < a) (n n' : ℕ) (m : ℤ) :
    ∫ ρ in Set.Ioi (0 : ℝ),
      canonicalRadialWavefn m₀ ω₀ ℏ a n m ρ *
        canonicalRadialWavefn m₀ ω₀ ℏ a n' m ρ * ρ =
      if n = n' then 1 else 0 := by
  have hlam_pos : 0 < lambda0 m₀ ω₀ ℏ := lambda0_pos hm₀ hω hℏ
  have ha1_pos : 0 < a + 1 := by linarith
  have hp_pos : 0 < 2 * (a + 1) := by linarith
  have hr_pos : 0 < (lambda0 m₀ ω₀ ℏ) ^ (2 * (a + 1)) / (a + 1) :=
    div_pos (Real.rpow_pos_of_pos hlam_pos _) ha1_pos
  set d := canonicalLaguerreIndex a m
  set R := Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)
  set K := Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + d + 1)) *
    Real.sqrt ((n' ! : ℝ) / Real.Gamma ((n' : ℝ) + d + 1))
  let r := (lambda0 m₀ ω₀ ℏ) ^ (2 * (a + 1)) / (a + 1)
  let g : ℝ → ℝ := fun ζ ↦ K * ((Polynomial.genLaguerre ℝ d n).eval ζ *
    (Polynomial.genLaguerre ℝ d n').eval ζ * (ζ ^ d * Real.exp (-ζ)))
  have h_congr : Set.EqOn
      (fun ρ : ℝ ↦ canonicalRadialWavefn m₀ ω₀ ℏ a n m ρ *
        canonicalRadialWavefn m₀ ω₀ ℏ a n' m ρ * ρ)
      (fun ρ : ℝ ↦ (2 * (a + 1) * ρ ^ (2 * (a + 1) - 1)) •
        ((fun u : ℝ ↦ (1 / r⁻¹) * g (u / r⁻¹)) (ρ ^ (2 * (a + 1)))))
      (Set.Ioi (0 : ℝ)) := by
    intro ρ (hρ : 0 < ρ)
    have hζ_eq : ρ ^ (2 * (a + 1)) / r⁻¹ = r * ρ ^ (2 * (a + 1)) := by
      rw [div_inv_eq_mul, mul_comm]
    have h_exp : Real.exp (-((lambda0 m₀ ω₀ ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) *
          ρ ^ (2 * (a + 1)))) *
        Real.exp (-((lambda0 m₀ ω₀ ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) *
          ρ ^ (2 * (a + 1)))) =
        Real.exp (-(r * ρ ^ (2 * (a + 1)))) := by
      rw [← Real.exp_add]; congr 1; dsimp only [r]; field_simp [ha1_pos.ne']; ring
    have h_rpow_zeta : (r * ρ ^ (2 * (a + 1))) ^ d = r ^ d * ρ ^ (2 * R) := by
      rw [Real.mul_rpow hr_pos.le (Real.rpow_nonneg hρ.le _), ← Real.rpow_mul hρ.le]
      congr 1; dsimp only [d, R]; rw [canonicalLaguerreIndex_def]; field_simp [ha1_pos.ne']
    have h_rpow_rho : ρ ^ (2 * (a + 1) - 1) * ρ ^ (2 * R) = ρ ^ (a + R) * ρ ^ (a + R) * ρ := by
      have h1 : ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      conv_rhs => rhs; rw [h1]
      rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
      congr 1; ring
    have h_const : 2 * (a + 1) * r * r ^ d =
        2 * (lambda0 m₀ ω₀ ℏ) ^ (2 * a + 2 * R + 2) * (a + 1) ^ (-(R / (a + 1))) := by
      have hrd1 : r * r ^ d = r ^ (1 + d) := by
        rw [← Real.rpow_one_add' hr_pos.le (by
          have := canonicalLaguerreIndex_nonneg ha m; dsimp only [d]; linarith)]
      have h_div : r ^ (1 + d) =
          (lambda0 m₀ ω₀ ℏ) ^ (2 * (a + 1) * (1 + d)) / (a + 1) ^ (1 + d) := by
        dsimp only [r]
        rw [Real.div_rpow (Real.rpow_nonneg hlam_pos.le _) ha1_pos.le, ← Real.rpow_mul hlam_pos.le]
      have ha_pow : (a + 1) ^ (1 + d) = (a + 1) * (a + 1) ^ d :=
        Real.rpow_one_add' ha1_pos.le (by
          have := canonicalLaguerreIndex_nonneg ha m; dsimp only [d]; linarith)
      have hpd1 : 2 * (a + 1) * (1 + d) = 2 * a + 2 * R + 2 := by
        dsimp only [d, R]; rw [canonicalLaguerreIndex_def]; field_simp [ha1_pos.ne']; ring
      have hd_eq : (a + 1) ^ (-d) = (a + 1) ^ (-(R / (a + 1))) := by
        dsimp only [d, R]; rw [canonicalLaguerreIndex_def]
      rw [mul_assoc (2 * (a + 1)) r (r ^ d), hrd1, h_div, ha_pow, hpd1,
        div_eq_mul_inv (lambda0 m₀ ω₀ ℏ ^ (2 * a + 2 * R + 2)),
        mul_inv, ← Real.rpow_neg ha1_pos.le, hd_eq]
      field_simp [ha1_pos.ne']
    have h_norms : canonicalRadNorm m₀ ω₀ ℏ a n m * canonicalRadNorm m₀ ω₀ ℏ a n' m =
        2 * (lambda0 m₀ ω₀ ℏ) ^ (2 * a + 2 * R + 2) * (a + 1) ^ (-(R / (a + 1))) * K := by
      rw [canonicalRadNorm_def, canonicalRadNorm_def]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      have hlam_mul : (lambda0 m₀ ω₀ ℏ ^ (a + R + 1)) * (lambda0 m₀ ω₀ ℏ ^ (a + R + 1)) =
          lambda0 m₀ ω₀ ℏ ^ (2 * a + 2 * R + 2) := by
        rw [← Real.rpow_add hlam_pos]; congr 1; ring
      have ha_mul : (a + 1) ^ (-(R / (2 * (a + 1)))) * (a + 1) ^ (-(R / (2 * (a + 1)))) =
          (a + 1) ^ (-(R / (a + 1))) := by
        rw [← Real.rpow_add ha1_pos]; congr 1; field_simp [ha1_pos.ne']; ring
      calc Real.sqrt 2 * (lambda0 m₀ ω₀ ℏ) ^ (a + R + 1) * (a + 1) ^ (-(R / (2 * (a + 1)))) *
            Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + d + 1)) *
            (Real.sqrt 2 * (lambda0 m₀ ω₀ ℏ) ^ (a + R + 1) * (a + 1) ^ (-(R / (2 * (a + 1)))) *
              Real.sqrt ((n' ! : ℝ) / Real.Gamma ((n' : ℝ) + d + 1)))
          = (Real.sqrt 2 * Real.sqrt 2) *
              ((lambda0 m₀ ω₀ ℏ) ^ (a + R + 1) * (lambda0 m₀ ω₀ ℏ) ^ (a + R + 1)) *
              ((a + 1) ^ (-(R / (2 * (a + 1)))) * (a + 1) ^ (-(R / (2 * (a + 1))))) * K := by
            dsimp only [K]; ring
        _ = 2 * (lambda0 m₀ ω₀ ℏ) ^ (2 * a + 2 * R + 2) * (a + 1) ^ (-(R / (a + 1))) * K := by
            rw [h2, hlam_mul, ha_mul]
    dsimp only
    rw [canonicalRadialWavefn_def, canonicalRadialWavefn_def]
    simp only [smul_eq_mul]
    dsimp only [g, r, d, R] at h_exp h_rpow_zeta h_rpow_rho h_const h_norms hζ_eq ⊢
    rw [hζ_eq]
    set w := (lambda0 m₀ ω₀ ℏ) ^ (2 * (a + 1)) / (a + 1) * ρ ^ (2 * (a + 1))
    set R0 := Real.sqrt ((m : ℝ) ^ 2 + a ^ 2 / 4)
    set d0 := canonicalLaguerreIndex a m
    calc canonicalRadNorm m₀ ω₀ ℏ a n m * ρ ^ (a + R0) *
          Real.exp (-((lambda0 m₀ ω₀ ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) * ρ ^ (2 * (a + 1)))) *
          (Polynomial.genLaguerre ℝ d0 n).eval w *
          (canonicalRadNorm m₀ ω₀ ℏ a n' m * ρ ^ (a + R0) *
            Real.exp (-((lambda0 m₀ ω₀ ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) *
              ρ ^ (2 * (a + 1)))) *
            (Polynomial.genLaguerre ℝ d0 n').eval w) * ρ
        = (canonicalRadNorm m₀ ω₀ ℏ a n m * canonicalRadNorm m₀ ω₀ ℏ a n' m) *
            (ρ ^ (a + R0) * ρ ^ (a + R0) * ρ) *
            (Real.exp (-((lambda0 m₀ ω₀ ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) *
                ρ ^ (2 * (a + 1)))) *
              Real.exp (-((lambda0 m₀ ω₀ ℏ) ^ (2 * (a + 1)) / (2 * (a + 1)) *
                ρ ^ (2 * (a + 1))))) *
            ((Polynomial.genLaguerre ℝ d0 n).eval w *
              (Polynomial.genLaguerre ℝ d0 n').eval w) := by ring
      _ = (2 * (lambda0 m₀ ω₀ ℏ) ^ (2 * a + 2 * R0 + 2) * (a + 1) ^ (-(R0 / (a + 1))) * K) *
            (ρ ^ (2 * (a + 1) - 1) * ρ ^ (2 * R0)) * Real.exp (-w) *
            ((Polynomial.genLaguerre ℝ d0 n).eval w *
              (Polynomial.genLaguerre ℝ d0 n').eval w) := by
          rw [h_norms, h_rpow_rho, h_exp]
      _ = (2 * (a + 1) * ρ ^ (2 * (a + 1) - 1)) * ((1 / r⁻¹) *
            (K * ((Polynomial.genLaguerre ℝ d0 n).eval w *
              (Polynomial.genLaguerre ℝ d0 n').eval w * (w ^ d0 * Real.exp (-w))))) := by
          dsimp only [r, w]
          rw [← h_const, h_rpow_zeta]
          field_simp [hr_pos.ne']
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_congr,
    MeasureTheory.integral_comp_rpow_Ioi_of_pos hp_pos
      (g := fun u : ℝ ↦ (1 / r⁻¹) * g (u / r⁻¹)),
    Quadrature.integral_Ioi_comp_div (inv_pos.mpr hr_pos)]
  dsimp only [g]
  rw [MeasureTheory.integral_const_mul, canonical_genLaguerre_orthogonality ha m n n']
  by_cases hnn' : n = n'
  · subst n'
    simp only [↓reduceIte]
    have hd_nn : 0 ≤ d := canonicalLaguerreIndex_nonneg ha m
    have hgam_pos : 0 < Real.Gamma (d + (n : ℝ) + 1) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hK : K = (n ! : ℝ) / Real.Gamma (d + (n : ℝ) + 1) := by
      dsimp only [K]
      rw [show (n : ℝ) + d + 1 = d + (n : ℝ) + 1 by ring,
        Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) hgam_pos.le)]
    rw [hK]
    dsimp only [d]
    field_simp [hgam_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    exact div_self hgam_pos.ne'
  · simp [hnn']

/-- Full 2D Cartesian `L^2(\mathbb{R}^2)` orthonormality of `canonicalWavefn2DCart` via
`integral_comp_polarCoord_symm` and `MeasureTheory.setIntegral_prod_mul`. -/
theorem integral_canonicalWavefn2DCart_mul {m₀ ω₀ ℏ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω₀)
    (hℏ : 0 < ℏ) (ha : -1 < a) (n n' : ℕ) (m m' : ℤ) :
    ∫ p : ℝ × ℝ,
      star (canonicalWavefn2DCart m₀ ω₀ ℏ a n m p) *
        canonicalWavefn2DCart m₀ ω₀ ℏ a n' m' p =
      if n = n' ∧ m = m' then 1 else 0 := by
  rw [← integral_comp_polarCoord_symm]
  have h_congr : Set.EqOn
      (fun q : ℝ × ℝ ↦ q.1 •
        (star (canonicalWavefn2DCart m₀ ω₀ ℏ a n m (polarCoord.symm q)) *
          canonicalWavefn2DCart m₀ ω₀ ℏ a n' m' (polarCoord.symm q)))
      (fun q : ℝ × ℝ ↦
        ((canonicalRadialWavefn m₀ ω₀ ℏ a n m q.1 *
          canonicalRadialWavefn m₀ ω₀ ℏ a n' m' q.1 * q.1 : ℝ) : ℂ) *
        (star (canonicalAngularWavefn m q.2) * canonicalAngularWavefn m' q.2))
      polarCoord.target := by
    intro q hq
    rw [polarCoord_target, Set.mem_prod, Set.mem_Ioi] at hq
    have hq1 : 0 < q.1 := hq.1
    change q.1 • (star (canonicalWavefn2DCart m₀ ω₀ ℏ a n m
        (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) *
      canonicalWavefn2DCart m₀ ω₀ ℏ a n' m' (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) = _
    rw [canonicalWavefn2DCart_polar m₀ ω₀ ℏ a n m hq1 q.2,
      canonicalWavefn2DCart_polar m₀ ω₀ ℏ a n' m' hq1 q.2,
      canonicalWavefn2D_def, canonicalWavefn2D_def, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.real_smul]
    push_cast; ring
  rw [MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet h_congr,
    polarCoord_target, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul
      (fun ρ : ℝ ↦ ((canonicalRadialWavefn m₀ ω₀ ℏ a n m ρ *
        canonicalRadialWavefn m₀ ω₀ ℏ a n' m' ρ * ρ : ℝ) : ℂ))
      (fun θ : ℝ ↦ star (canonicalAngularWavefn m θ) * canonicalAngularWavefn m' θ)
      (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)]
  have h_rad : (∫ ρ in Set.Ioi (0 : ℝ),
      ((canonicalRadialWavefn m₀ ω₀ ℏ a n m ρ *
        canonicalRadialWavefn m₀ ω₀ ℏ a n' m' ρ * ρ : ℝ) : ℂ)) =
      ((∫ ρ in Set.Ioi (0 : ℝ),
        canonicalRadialWavefn m₀ ω₀ ℏ a n m ρ *
          canonicalRadialWavefn m₀ ω₀ ℏ a n' m' ρ * ρ : ℝ) : ℂ) := integral_ofReal
  rw [h_rad, setIntegral_canonicalAngularWavefn_mul_Ioo m m']
  by_cases hmm' : m = m'
  · subst m'
    simp only [↓reduceIte, mul_one, and_true,
      integral_canonicalRadialWavefn_mul_rho hm₀ hω hℏ ha n n' m]
    by_cases hnn' : n = n' <;> simp [hnn']
  · simp [hmm']

/-- Literal `L^2(\mathbb{R})` Kronecker-delta normalization (`L379`) fails for `axialWavefn`:
`|Z_{\kappa_z}(z)|^2 = 1 / (2\pi)` is a positive constant and is not integrable on `\mathbb{R}`. -/
theorem not_integrable_norm_sq_axialWavefn (κ_z : ℝ) :
    ¬ Integrable (fun z : ℝ ↦ ‖axialWavefn κ_z z‖ ^ 2) := by
  have hconst : (fun z : ℝ ↦ ‖axialWavefn κ_z z‖ ^ 2) = fun _ : ℝ ↦ 1 / (2 * Real.pi) := by
    ext z
    rw [axialWavefn_def, norm_mul, Complex.norm_real,
      show Complex.I * ((κ_z * z : ℝ) : ℂ) = ((κ_z * z : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (by positivity),
      div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rw [hconst, integrable_const_iff]
  push Not
  exact ⟨by positivity, fun hfin ↦ absurd hfin.measure_univ_lt_top (by simp)⟩

/-- Finite-box `[0, L]` axial eigenfunction
`Z_k^{[0, L]}(z) = \frac{1}{\sqrt{L}} e^{2\pi i k z / L}`. -/
noncomputable def axialBoxWavefn (L : ℝ) (k : ℤ) (z : ℝ) : ℂ :=
  ((1 / Real.sqrt L : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((2 * Real.pi * (k : ℝ) / L) * z : ℝ) : ℂ))

/-- Definitional expansion of `axialBoxWavefn`. -/
theorem axialBoxWavefn_def (L : ℝ) (k : ℤ) (z : ℝ) :
    axialBoxWavefn L k z =
      ((1 / Real.sqrt L : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((2 * Real.pi * (k : ℝ) / L) * z : ℝ) : ℂ)) := by rfl

/-- Finite-box `[0, L]` (`0 < L`) orthonormality of `axialBoxWavefn`. -/
theorem integral_axialBoxWavefn_mul {L : ℝ} (hL : 0 < L) (k k' : ℤ) :
    ∫ z in (0 : ℝ)..L, star (axialBoxWavefn L k z) * axialBoxWavefn L k' z =
      if k = k' then 1 else 0 := by
  have h_integrand : ∀ z : ℝ,
      star (axialBoxWavefn L k z) * axialBoxWavefn L k' z =
        ((1 / L : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((2 * Real.pi * ((k' - k : ℤ) : ℝ) / L : ℝ) : ℂ)) *
            (z : ℂ)) := fun z ↦ by
    rw [axialBoxWavefn_def, axialBoxWavefn_def]
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    have hL_inv : ((1 / Real.sqrt L : ℝ) : ℂ) * ((1 / Real.sqrt L : ℝ) : ℂ) =
        ((1 / L : ℝ) : ℂ) := by
      exact_mod_cast show (1 / Real.sqrt L) * (1 / Real.sqrt L) = 1 / L by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hL.le]
    calc ((1 / Real.sqrt L : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((2 * Real.pi * (k : ℝ) / L * z : ℝ) : ℂ))) *
          (((1 / Real.sqrt L : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((2 * Real.pi * (k' : ℝ) / L * z : ℝ) : ℂ))))
        = (((1 / Real.sqrt L : ℝ) : ℂ) * ((1 / Real.sqrt L : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * (((2 * Real.pi * (k : ℝ) / L * z : ℝ) : ℂ))) *
              Complex.exp (Complex.I * (((2 * Real.pi * (k' : ℝ) / L * z : ℝ) : ℂ)))) := by
          ring
      _ = ((1 / L : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((2 * Real.pi * ((k' - k : ℤ) : ℝ) / L : ℝ) : ℂ)) *
              (z : ℂ)) := by rw [hL_inv, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [h_integrand, intervalIntegral.integral_const_mul]
  by_cases hkk' : k = k'
  · subst k'
    simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
      mul_one]
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    push_cast; field_simp [hLc]
  · simp only [hkk', ↓reduceIte]
    set c : ℂ := Complex.I * (((2 * Real.pi * ((k' - k : ℤ) : ℝ) / L : ℝ) : ℂ))
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
      (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hkk')))) hL.ne'))
    rw [integral_exp_mul_complex hc]
    have hL_exp : Complex.exp (c * (L : ℂ)) = 1 := by
      dsimp only [c]
      have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      have h_arg : Complex.I * (((2 * Real.pi * ((k' - k : ℤ) : ℝ) / L : ℝ) : ℂ)) * (L : ℂ) =
          ((k' - k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; field_simp [hLc]
      rw [h_arg]
      exact Complex.exp_int_mul_two_pi_mul_I (k' - k)
    have h0_exp : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [hL_exp, h0_exp, sub_self, zero_div, mul_zero]

/-- Full 3D box-normalized orthonormality on `\mathbb{R}^2 \times [0, L]` (`0 < L`). -/
theorem integral_canonicalWavefn3DBox_mul {m₀ ω₀ ℏ a L : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω₀)
    (hℏ : 0 < ℏ) (ha : -1 < a) (hL : 0 < L) (n n' : ℕ) (m m' k k' : ℤ) :
    (∫ p : ℝ × ℝ,
      star (canonicalWavefn2DCart m₀ ω₀ ℏ a n m p) *
        canonicalWavefn2DCart m₀ ω₀ ℏ a n' m' p) *
      (∫ z in (0 : ℝ)..L, star (axialBoxWavefn L k z) * axialBoxWavefn L k' z) =
      if n = n' ∧ m = m' ∧ k = k' then 1 else 0 := by
  rw [integral_canonicalWavefn2DCart_mul hm₀ hω hℏ ha n n' m m',
    integral_axialBoxWavefn_mul hL k k']
  by_cases hnm : n = n' ∧ m = m' <;> by_cases hk : k = k' <;> simp [hnm, hk]

private lemma axial_plancherel_inner (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪Lp.fourierTransformₗᵢ ℝ ℂ f, Lp.fourierTransformₗᵢ ℝ ℂ g⟫ = ⟪f, g⟫ :=
  MeasureTheory.Lp.inner_fourier_eq f g

/-- Integral form of Plancherel unitarity on `L^2(\mathbb{R}; \mathbb{C})`. -/
theorem axial_plancherel_integral (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ k : ℝ, ⟪(Lp.fourierTransformₗᵢ ℝ ℂ f) k, (Lp.fourierTransformₗᵢ ℝ ℂ g) k⟫ =
      ∫ z : ℝ, ⟪f z, g z⟫ := by
  rw [← MeasureTheory.L2.inner_def, ← MeasureTheory.L2.inner_def]
  exact axial_plancherel_inner f g

/-- Plancherel unitarity for Schwartz axial wavepackets
`f, g \in \mathcal{S}(\mathbb{R}, \mathbb{C})`. -/
theorem schwartz_plancherel_integral (f g : SchwartzMap ℝ ℂ) :
    ∫ k : ℝ, star ((𝓕 f) k) * (𝓕 g) k = ∫ z : ℝ, star (f z) * g z := by
  have h1 : ⟪(𝓕 f).toLp 2, (𝓕 g).toLp 2⟫ = ⟪f.toLp 2, g.toLp 2⟫ := by
    rw [← SchwartzMap.toLp_fourier_eq f, ← SchwartzMap.toLp_fourier_eq g]
    exact MeasureTheory.Lp.inner_fourier_eq (f.toLp 2) (g.toLp 2)
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at h1
  have h_ae_lhs :
      (fun k : ℝ ↦ ⟪((𝓕 f).toLp 2) k, ((𝓕 g).toLp 2) k⟫) =ᵐ[volume]
        fun k : ℝ ↦ star ((𝓕 f) k) * (𝓕 g) k := by
    filter_upwards [(𝓕 f).coeFn_toLp 2 volume, (𝓕 g).coeFn_toLp 2 volume] with k hfk hgk
    rw [hfk, hgk, RCLike.inner_apply', ← Complex.star_def]
  have h_ae_rhs :
      (fun z : ℝ ↦ ⟪(f.toLp 2) z, (g.toLp 2) z⟫) =ᵐ[volume]
        fun z : ℝ ↦ star (f z) * g z := by
    filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with z hfz hgz
    rw [hfz, hgz, RCLike.inner_apply', ← Complex.star_def]
  rw [integral_congr_ae h_ae_lhs, integral_congr_ae h_ae_rhs] at h1
  exact h1

end CanonicalOrthogonalityAndContinuum

end Papers.arxiv_2605_08986
