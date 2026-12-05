module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, "Weakly nonlinear dynamics
   of follower-force-induced oscillations in Cosserat rods", arXiv:2605.14702 (v2),
   https://arxiv.org/abs/2605.14702v2, DOI: https://doi.org/10.1103/h38f-7zr1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14702.LinearBVP

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cubic Basis-Mode Closure and Unconditional Supercritical Hopf Theorem

This module builds the $\frac{2\pi}{\omega_c}$-periodic smooth cubic closure
$(x^{(3)}, y^{(3)}, \theta^{(3)})$ from the $T$-independent resonant and third-harmonic BVP
solvers in `LinearBVP`, proving `supercritical_hopf_of_shooting` unconditionally from critical
eigenmodes, nondegeneracy ($\Psi_Y(1) \neq 0$, $\mathcal{N} \neq 0$), shooting conditions
($S_{1,0}(i\omega_c) \neq 0$, $\det S(3i\omega_c) \neq 0$), and supercritical Landau signs
($\mathrm{Re}\,\alpha < 0$, $\mathrm{Re}\,\beta > 0$, $\chi > 0$) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14702.realHarmonicPair`: real-valued 1st- and 3rd-harmonic combination.
* `Papers.arxiv_2605_14702.exists_cubic_basis_modes`: smooth $T$-independent cubic basis modes
  $(v_{\mathrm{cub}}, w_{\mathrm{cub}})$, $(v_{\mathrm{det}}, w_{\mathrm{det}})$, $(v_3, w_3)$.
* `Papers.arxiv_2605_14702.exists_cubic_closure_of_solvesStuartLandau`: explicit smooth
  $\frac{2\pi}{\omega_c}$-periodic cubic closure $(x^{(3)}, y^{(3)}, \theta^{(3)})$ for any
  solution `A` of `SolvesStuartLandau α β χ A`.
* `Papers.arxiv_2605_14702.supercritical_hopf_of_shooting`: end-to-end supercritical Hopf
  theorem requiring zero assumed $\mathcal{O}(\varepsilon^3)$ closure fields.

## Source correspondence

* Sections III–V (`eq:cubic_transform`–`eq:tipfrequency`, `eq:alphabetaformulas`) and
  Appendix B.3–B.4 (`eq:dynamicscubic`–`eq:stuart_landau`) of `manuscript.tex` (`v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

/-! ### Section 1: Harmonic Pairs, Linearity, and Cubic Basis Modes -/

/-- Real-valued 1st- and 3rd-harmonic sum $2\,\mathrm{Re}(V_1 e^{i\omega_c\tau} +
V_3 e^{3i\omega_c\tau}) = (V_1 e^{i\omega_c\tau} + \mathrm{c.c.}) +
(V_3 e^{3i\omega_c\tau} + \mathrm{c.c.})$. -/
noncomputable def realHarmonicPair (ωc : ℝ) (V1 V3 : ℂ) (τ : ℝ) : ℝ :=
  2 * (V1 * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
    V3 * Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ))).re

theorem realHarmonicPair_def (ωc : ℝ) (V1 V3 : ℂ) (τ : ℝ) :
    realHarmonicPair ωc V1 V3 τ =
      2 * (V1 * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        V3 * Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ))).re := by
  unfold realHarmonicPair; rfl

private theorem ofReal_realHarmonicPair (ωc : ℝ) (V1 V3 : ℂ) (τ : ℝ) :
    ((realHarmonicPair ωc V1 V3 τ : ℝ) : ℂ) =
      (V1 * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (V1 * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))) +
      (V3 * Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        star (V3 * Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ)))) := by
  have h : 2 * (((V1 * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
      V3 * Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ))).re : ℝ) : ℂ) =
      (V1 * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        V3 * Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ))) +
      star (V1 * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        V3 * Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ))) := by
    apply Complex.ext <;> simp <;> ring
  rw [realHarmonicPair_def, Complex.ofReal_mul, Complex.ofReal_ofNat, h, star_add]
  ring

private theorem hasDerivAt_realHarmonicPair_τ (ωc : ℝ) (V1 V3 : ℂ) (τ : ℝ) :
    HasDerivAt (realHarmonicPair ωc V1 V3)
      (realHarmonicPair ωc (Complex.I * (ωc : ℂ) * V1) (3 * Complex.I * (ωc : ℂ) * V3) τ) τ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (ωc : ℂ) * (s : ℂ)))
      (Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) * (Complex.I * (ωc : ℂ))) τ := by
    simpa using ((hasDerivAt_id τ).ofReal_comp.const_mul (Complex.I * (ωc : ℂ))).cexp
  have h3 : HasDerivAt (fun s : ℝ ↦ Complex.exp (3 * Complex.I * (ωc : ℂ) * (s : ℂ)))
      (Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ)) * (3 * Complex.I * (ωc : ℂ))) τ := by
    simpa using ((hasDerivAt_id τ).ofReal_comp.const_mul (3 * Complex.I * (ωc : ℂ))).cexp
  have hsum : HasDerivAt
      (fun s : ℝ ↦ V1 * Complex.exp (Complex.I * (ωc : ℂ) * (s : ℂ)) +
        V3 * Complex.exp (3 * Complex.I * (ωc : ℂ) * (s : ℂ)))
      ((Complex.I * (ωc : ℂ) * V1) * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) +
        (3 * Complex.I * (ωc : ℂ) * V3) * Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ))) τ := by
    refine ((h1.const_mul V1).add (h3.const_mul V3)).congr_deriv ?_; ring
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hsum).const_mul 2

private theorem realHarmonicPair_periodic {ωc : ℝ} (hωc : ωc ≠ 0) (V1 V3 : ℂ) (τ : ℝ) :
    realHarmonicPair ωc V1 V3 (τ + 2 * Real.pi / ωc) = realHarmonicPair ωc V1 V3 τ := by
  have hωc_c : (ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωc
  have he1 : Complex.exp (Complex.I * (ωc : ℂ) * ((τ + 2 * Real.pi / ωc : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) := by
    rw [show Complex.I * (ωc : ℂ) * ((τ + 2 * Real.pi / ωc : ℝ) : ℂ) =
        Complex.I * (ωc : ℂ) * (τ : ℂ) + (1 : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) by
      push_cast; field_simp [hωc_c], Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have he3 : Complex.exp (3 * Complex.I * (ωc : ℂ) * ((τ + 2 * Real.pi / ωc : ℝ) : ℂ)) =
      Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ)) := by
    rw [show 3 * Complex.I * (ωc : ℂ) * ((τ + 2 * Real.pi / ωc : ℝ) : ℂ) =
        3 * Complex.I * (ωc : ℂ) * (τ : ℂ) + (3 : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) by
      push_cast; field_simp [hωc_c], Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [realHarmonicPair_def, he1, he3]

private theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem star_ofReal' (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

private theorem continuous_deriv_of_cd2 {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv f) := by
  simpa [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)

private theorem differentiable_deriv_of_cd2 {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) := by
  have hf' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := by
    simpa only [one_add_one_eq_two] using hf
  exact (contDiff_succ_iff_deriv.mp hf').2.2.differentiable one_ne_zero

private theorem satisfiesPrimalBC_linear_real {nu : ℝ} {Φ1 Φ3 : RodProfile}
    (h1 : ∀ i, ContDiff ℝ 2 (fun u ↦ Φ1 u i))
    (h3 : ∀ i, ContDiff ℝ 2 (fun u ↦ Φ3 u i))
    (hbc1 : SatisfiesPrimalBC nu Φ1) (hbc3 : SatisfiesPrimalBC nu Φ3)
    (a1 a3 : ℂ) :
    SatisfiesPrimalBC nu (fun u i ↦ (a1 * Φ1 u i + star (a1 * Φ1 u i)) +
      (a3 * Φ3 u i + star (a3 * Φ3 u i))) := by
  have hdsum (i : Fin 3) :
      deriv (fun s ↦ (a1 * Φ1 s i + star (a1 * Φ1 s i)) +
          (a3 * Φ3 s i + star (a3 * Φ3 s i))) 1 =
        (a1 * deriv (fun s ↦ Φ1 s i) 1 + star (a1 * deriv (fun s ↦ Φ1 s i) 1)) +
        (a3 * deriv (fun s ↦ Φ3 s i) 1 + star (a3 * deriv (fun s ↦ Φ3 s i) 1)) := by
    have hf1 := ((h1 i).differentiable (by decide) 1).hasDerivAt.const_mul a1
    have hf3 := ((h3 i).differentiable (by decide) 1).hasDerivAt.const_mul a3
    exact ((hf1.add hf1.star).add (hf3.add hf3.star)).deriv
  rcases (SatisfiesPrimalBC_def nu Φ1).mp hbc1 with ⟨h1_00, h1_01, h1_02, h1_d0, h1_d1, h1_d2⟩
  rcases (SatisfiesPrimalBC_def nu Φ3).mp hbc3 with ⟨h3_00, h3_01, h3_02, h3_d0, h3_d1, h3_d2⟩
  have hnu : star (nu : ℂ) = (nu : ℂ) := Complex.conj_ofReal nu
  rw [SatisfiesPrimalBC_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h1_00, h3_00]
  · simp [h1_01, h3_01]
  · simp [h1_02, h3_02]
  · rw [hdsum 0, h1_d0, h3_d0]; simp
  · rw [hdsum 1]
    have e1 : deriv (fun s ↦ Φ1 s 1) 1 = (nu : ℂ) * Φ1 1 2 := sub_eq_zero.mp h1_d1
    have e3 : deriv (fun s ↦ Φ3 s 1) 1 = (nu : ℂ) * Φ3 1 2 := sub_eq_zero.mp h3_d1
    rw [e1, e3]; simp only [star_mul, hnu]; ring
  · rw [hdsum 2, h1_d2, h3_d2]; simp

private theorem linearOpL_real_add_pair (kt1 kt2 gt1 gt3 nu Fc : ℝ)
    {Φ1 Φ3 : RodProfile} (h1 : ∀ i, ContDiff ℝ 2 (fun u ↦ Φ1 u i))
    (h3 : ∀ i, ContDiff ℝ 2 (fun u ↦ Φ3 u i)) (a1 a3 : ℂ) (u : ℝ) (i : Fin 3) :
    linearOpL kt1 kt2 gt1 gt3 nu Fc
        (fun s j ↦ (a1 * Φ1 s j + star (a1 * Φ1 s j)) +
          (a3 * Φ3 s j + star (a3 * Φ3 s j))) u i =
      (a1 * linearOpL kt1 kt2 gt1 gt3 nu Fc Φ1 u i +
        star (a1 * linearOpL kt1 kt2 gt1 gt3 nu Fc Φ1 u i)) +
      (a3 * linearOpL kt1 kt2 gt1 gt3 nu Fc Φ3 u i +
        star (a3 * linearOpL kt1 kt2 gt1 gt3 nu Fc Φ3 u i)) := by
  have hd (j : Fin 3) (s : ℝ) :
      deriv (fun r ↦ (a1 * Φ1 r j + star (a1 * Φ1 r j)) +
          (a3 * Φ3 r j + star (a3 * Φ3 r j))) s =
        (a1 * deriv (fun r ↦ Φ1 r j) s + star (a1 * deriv (fun r ↦ Φ1 r j) s)) +
        (a3 * deriv (fun r ↦ Φ3 r j) s + star (a3 * deriv (fun r ↦ Φ3 r j) s)) := by
    have hf1 := ((h1 j).differentiable (by decide) s).hasDerivAt.const_mul a1
    have hf3 := ((h3 j).differentiable (by decide) s).hasDerivAt.const_mul a3
    exact ((hf1.add hf1.star).add (hf3.add hf3.star)).deriv
  have hd2 (j : Fin 3) :
      iteratedDeriv 2 (fun s ↦ (a1 * Φ1 s j + star (a1 * Φ1 s j)) +
          (a3 * Φ3 s j + star (a3 * Φ3 s j))) u =
        (a1 * iteratedDeriv 2 (fun s ↦ Φ1 s j) u +
          star (a1 * iteratedDeriv 2 (fun s ↦ Φ1 s j) u)) +
        (a3 * iteratedDeriv 2 (fun s ↦ Φ3 s j) u +
          star (a3 * iteratedDeriv 2 (fun s ↦ Φ3 s j) u)) := by
    have hf1_1 := differentiable_deriv_of_cd2 (h1 j)
    have hf3_1 := differentiable_deriv_of_cd2 (h3 j)
    have heq : deriv (fun s ↦ (a1 * Φ1 s j + star (a1 * Φ1 s j)) +
          (a3 * Φ3 s j + star (a3 * Φ3 s j))) =
        fun s ↦ (a1 * deriv (fun r ↦ Φ1 r j) s + star (a1 * deriv (fun r ↦ Φ1 r j) s)) +
          (a3 * deriv (fun r ↦ Φ3 r j) s + star (a3 * deriv (fun r ↦ Φ3 r j) s)) :=
      funext (hd j)
    have d1 := (hf1_1 u).hasDerivAt.const_mul a1
    have d3 := (hf3_1 u).hasDerivAt.const_mul a3
    have hd_rhs : deriv (fun s ↦
          (a1 * deriv (fun r ↦ Φ1 r j) s + star (a1 * deriv (fun r ↦ Φ1 r j) s)) +
          (a3 * deriv (fun r ↦ Φ3 r j) s + star (a3 * deriv (fun r ↦ Φ3 r j) s))) u =
        (a1 * deriv (deriv (fun s ↦ Φ1 s j)) u +
          star (a1 * deriv (deriv (fun s ↦ Φ1 s j)) u)) +
        (a3 * deriv (deriv (fun s ↦ Φ3 s j)) u +
          star (a3 * deriv (deriv (fun s ↦ Φ3 s j)) u)) :=
      ((d1.add d1.star).add (d3.add d3.star)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq, hd_rhs]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have hc_kt1 : star (kt1 : ℂ) = (kt1 : ℂ) := Complex.conj_ofReal kt1
  have hc_kt2 : star (kt2 : ℂ) = (kt2 : ℂ) := Complex.conj_ofReal kt2
  have hc_gt1 : star (gt1 : ℂ) = (gt1 : ℂ) := Complex.conj_ofReal gt1
  have hc_gt3 : star (gt3 : ℂ) = (gt3 : ℂ) := Complex.conj_ofReal gt3
  have hc_nu : star (nu : ℂ) = (nu : ℂ) := Complex.conj_ofReal nu
  have hc_mu : star (anisoMu kt2 nu Fc : ℂ) = (anisoMu kt2 nu Fc : ℂ) := Complex.conj_ofReal _
  revert i; refine fin3_cases ?_ ?_ ?_
  · simp only [linearOpL_zero]; rw [hd2 0]
    simp only [star_mul, star_inv₀, hc_gt1, hc_kt1]; ring
  · simp only [linearOpL_one]; rw [hd2 1, hd 2 u]
    simp only [star_sub, star_mul, hc_kt2, hc_mu]; ring
  · simp only [linearOpL_two]; rw [hd2 2, hd 1 u]
    simp only [star_add, star_sub, star_mul, star_inv₀, hc_gt3, hc_mu, hc_nu]; ring

private theorem contDiff_realHarmonicPair_u {V1 V3 : ℝ → ℂ}
    (h1 : ContDiff ℝ 2 V1) (h3 : ContDiff ℝ 2 V3) (ωc τ : ℝ) :
    ContDiff ℝ 2 (fun u ↦ realHarmonicPair ωc (V1 u) (V3 u) τ) := by
  simp_rw [realHarmonicPair_def]
  have hre : ContDiff ℝ 2 (Complex.reCLM : ℂ → ℝ) := Complex.reCLM.contDiff.of_le le_top
  exact contDiff_const.mul (hre.comp ((h1.mul contDiff_const).add (h3.mul contDiff_const)))

/-- Basis-mode existence for the $\mathcal{O}(\varepsilon^3)$ inhomogeneous linear BVPs:
produces the smooth $T$-independent modes $(v_{\mathrm{cub}}, w_{\mathrm{cub}})$,
$(v_{\mathrm{det}}, w_{\mathrm{det}})$, and $(v_3, w_3)$ solving the resonant $i\omega_c$
and non-resonant $3i\omega_c$ problems with `SatisfiesPrimalBC nu`. -/
theorem exists_cubic_basis_modes {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ}
    (hkt2 : kt2 ≠ 0) (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0)
    {ΨY ΨΘ Y Θ X0 X2 : ℝ → ℂ}
    (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ)
    (hadj : IsAdjointEigenmode kt1 kt2 gt1 gt3 nu Fc ωc ΨY ΨΘ)
    (hN_ne : adjointNorm 1 gt3 ΨY ΨΘ Y Θ ≠ 0) (hΨY1 : ΨY 1 ≠ 0)
    (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0)
    (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2)
    (hS10 : shootingMatrix kt2 gt3 nu Fc (Complex.I * (ωc : ℂ)) 1 0 ≠ 0)
    (hdet3 : (shootingMatrix kt2 gt3 nu Fc (3 * Complex.I * (ωc : ℂ))).det ≠ 0) :
    let P0 := quadStressP0 kt1 nu Y Θ X0
    let P2 := quadStressP2 kt1 nu Y Θ X2
    let α := landauAlpha kt1 kt2 gt1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2
    let β := landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ
    ∃ v1 w1 v2 w2 v3 w3 : ℝ → ℂ,
      ContDiff ℝ 2 v1 ∧ ContDiff ℝ 2 w1 ∧ SatisfiesPrimalBC nu (mkProfile 0 v1 w1) ∧
      ContDiff ℝ 2 v2 ∧ ContDiff ℝ 2 w2 ∧ SatisfiesPrimalBC nu (mkProfile 0 v2 w2) ∧
      ContDiff ℝ 2 v3 ∧ ContDiff ℝ 2 w3 ∧ SatisfiesPrimalBC nu (mkProfile 0 v3 w3) ∧
      (∀ u : ℝ, ∀ i : Fin 3,
        Complex.I * (ωc : ℂ) * mkProfile 0 v1 w1 u i -
          linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 v1 w1) u i =
          mkProfile 0 (fun s ↦ anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 s - α * Y s)
            (fun s ↦ (gt3 : ℂ)⁻¹ * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 s - α * Θ s) u i) ∧
      (∀ u : ℝ, ∀ i : Fin 3,
        Complex.I * (ωc : ℂ) * mkProfile 0 v2 w2 u i -
          linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 v2 w2) u i =
          mkProfile 0 (fun s ↦ anisoG2 kt1 kt2 ωc Θ s - β * Y s)
            (fun s ↦ (gt3 : ℂ)⁻¹ * anisoG4 kt1 kt2 nu Fc Y Θ s - β * Θ s) u i) ∧
      (∀ u : ℝ, ∀ i : Fin 3,
        3 * Complex.I * (ωc : ℂ) * mkProfile 0 v3 w3 u i -
          linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 v3 w3) u i =
          mkProfile 0 (nonSecularG1_3 kt1 kt2 gt1 ωc nu Y Θ X2 P2)
            (fun s ↦ (gt3 : ℂ)⁻¹ * nonSecularG3_3 kt1 kt2 nu Fc Y Θ P2 s) u i) := by
  intro P0 P2 α β
  rcases (isPrimalEigenmode_iff hgt3 Y Θ).mp hm with ⟨hY, hΘ, _, _, _, _, _⟩
  rcases (isAdjointEigenmode_iff hgt3 ΨY ΨΘ).mp hadj with ⟨hΨY, hΨΘ, _, _, _, _, _⟩
  rcases (isQuadModeX0_iff kt1 kt2 gt1 ωc nu Y Θ X0).mp hX0 with ⟨hX0_cd, _, _, _⟩
  rcases (isQuadModeX2_iff kt1 kt2 gt1 ωc nu Y Θ X2).mp hX2 with ⟨hX2_cd, _, _, _⟩
  have := hY.continuous; have := hΘ.continuous
  have := hΨY.continuous; have := hΨΘ.continuous
  have := hX0_cd.continuous; have := hX2_cd.continuous
  have := continuous_deriv_of_cd2 hY; have := continuous_deriv_of_cd2 hΘ
  have := continuous_deriv_of_cd2 hX0_cd; have := continuous_deriv_of_cd2 hX2_cd
  have hgt3_c : (gt3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt3
  have hcG1 : Continuous (fun s ↦ anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 s - α * Y s) := by
    simp_rw [anisoG1_def, anisoH2_def, P0, P2, quadStressP0_def, quadStressP2_def]; fun_prop
  have hcG3 : Continuous (fun s ↦ (gt3 : ℂ)⁻¹ * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 s - α * Θ s) := by
    simp_rw [anisoG3_def, anisoH2_def, P0, P2, quadStressP0_def, quadStressP2_def]; fun_prop
  have hcG2 : Continuous (fun s ↦ anisoG2 kt1 kt2 ωc Θ s - β * Y s) := by
    simp_rw [anisoG2_def]; fun_prop
  have hcG4 : Continuous (fun s ↦ (gt3 : ℂ)⁻¹ * anisoG4 kt1 kt2 nu Fc Y Θ s - β * Θ s) := by
    simp_rw [anisoG4_def, anisoH2_def]; fun_prop
  have hcG13 : Continuous (nonSecularG1_3 kt1 kt2 gt1 ωc nu Y Θ X2 P2) := by
    simp_rw [nonSecularG1_3_def, anisoH2_def, P2, quadStressP2_def]; fun_prop
  have hcG33 : Continuous (fun s ↦ (gt3 : ℂ)⁻¹ * nonSecularG3_3 kt1 kt2 nu Fc Y Θ P2 s) := by
    simp_rw [nonSecularG3_3_def, anisoH2_def, P2, quadStressP2_def]; fun_prop
  have hI1 : IntervalIntegrable
      (fun u ↦ star (ΨY u) * anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 u +
        star (ΨΘ u) * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 u) MeasureTheory.volume 0 1 := by
    have hc : Continuous (fun u ↦ star (ΨY u) * anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 u +
        star (ΨΘ u) * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 u) := by
      simp_rw [anisoG1_def, anisoG3_def, anisoH2_def, P0, P2, quadStressP0_def, quadStressP2_def]
      fun_prop
    exact hc.intervalIntegrable 0 1
  have hI2 : IntervalIntegrable
      (fun u ↦ star (ΨY u) * anisoG2 kt1 kt2 ωc Θ u +
        star (ΨΘ u) * anisoG4 kt1 kt2 nu Fc Y Θ u) MeasureTheory.volume 0 1 := by
    have hc : Continuous (fun u ↦ star (ΨY u) * anisoG2 kt1 kt2 ωc Θ u +
        star (ΨΘ u) * anisoG4 kt1 kt2 nu Fc Y Θ u) := by
      simp_rw [anisoG2_def, anisoG4_def, anisoH2_def]; fun_prop
    exact hc.intervalIntegrable 0 1
  have hIN : IntervalIntegrable
      (fun u ↦ (1 : ℝ) * star (ΨY u) * Y u + (gt3 : ℂ) * star (ΨΘ u) * Θ u)
      MeasureTheory.volume 0 1 := by
    have hc : Continuous (fun u ↦ (1 : ℝ) * star (ΨY u) * Y u + (gt3 : ℂ) * star (ΨΘ u) * Θ u) := by
      fun_prop
    exact hc.intervalIntegrable 0 1
  have horth1 : gammaInner gt1 gt3 (mkProfile 0 ΨY ΨΘ)
      (mkProfile 0 (fun s ↦ anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 s - α * Y s)
        (fun s ↦ (gt3 : ℂ)⁻¹ * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 s - α * Θ s)) = 0 := by
    rw [gammaInner_def]
    have hpt : (fun u ↦ gammaInnerIntegrand gt1 gt3 (mkProfile 0 ΨY ΨΘ)
        (mkProfile 0 (fun s ↦ anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 s - α * Y s)
          (fun s ↦ (gt3 : ℂ)⁻¹ * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 s - α * Θ s)) u) =
        fun u ↦ (star (ΨY u) * anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 u +
          star (ΨΘ u) * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 u) -
          α * ((1 : ℝ) * star (ΨY u) * Y u + (gt3 : ℂ) * star (ΨΘ u) * Θ u) := by
      ext u; simp only [gammaInnerIntegrand_def, mkProfile_zero, mkProfile_one, mkProfile_two,
        Pi.zero_apply, star_zero, mul_zero, zero_add, Complex.ofReal_one]
      field_simp [hgt3_c]; ring
    rw [hpt, intervalIntegral.integral_sub hI1 (hIN.const_mul α),
      intervalIntegral.integral_const_mul, ← adjointNorm_def]
    dsimp only [α]; rw [landauAlpha_def]
    rw [mul_right_comm _ _ (adjointNorm 1 gt3 ΨY ΨΘ Y Θ), inv_mul_cancel₀ hN_ne, one_mul,
      sub_self]
  have horth2 : gammaInner gt1 gt3 (mkProfile 0 ΨY ΨΘ)
      (mkProfile 0 (fun s ↦ anisoG2 kt1 kt2 ωc Θ s - β * Y s)
        (fun s ↦ (gt3 : ℂ)⁻¹ * anisoG4 kt1 kt2 nu Fc Y Θ s - β * Θ s)) = 0 := by
    rw [gammaInner_def]
    have hpt : (fun u ↦ gammaInnerIntegrand gt1 gt3 (mkProfile 0 ΨY ΨΘ)
        (mkProfile 0 (fun s ↦ anisoG2 kt1 kt2 ωc Θ s - β * Y s)
          (fun s ↦ (gt3 : ℂ)⁻¹ * anisoG4 kt1 kt2 nu Fc Y Θ s - β * Θ s)) u) =
        fun u ↦ (star (ΨY u) * anisoG2 kt1 kt2 ωc Θ u +
          star (ΨΘ u) * anisoG4 kt1 kt2 nu Fc Y Θ u) -
          β * ((1 : ℝ) * star (ΨY u) * Y u + (gt3 : ℂ) * star (ΨΘ u) * Θ u) := by
      ext u; simp only [gammaInnerIntegrand_def, mkProfile_zero, mkProfile_one, mkProfile_two,
        Pi.zero_apply, star_zero, mul_zero, zero_add, Complex.ofReal_one]
      field_simp [hgt3_c]; ring
    rw [hpt, intervalIntegral.integral_sub hI2 (hIN.const_mul β),
      intervalIntegral.integral_const_mul, ← adjointNorm_def]
    dsimp only [β]; rw [landauBeta_def]
    rw [mul_right_comm _ _ (adjointNorm 1 gt3 ΨY ΨΘ Y Θ), inv_mul_cancel₀ hN_ne, one_mul,
      sub_self]
  obtain ⟨v1, w1, hv1, hw1, hbc1, hode1⟩ :=
    solveTransverseBVP_resonant hkt2 hgt1 hgt3 hadj hΨY1 hS10 hcG1 hcG3 horth1
  obtain ⟨v2, w2, hv2, hw2, hbc2, hode2⟩ :=
    solveTransverseBVP_resonant hkt2 hgt1 hgt3 hadj hΨY1 hS10 hcG2 hcG4 horth2
  obtain ⟨v3, w3, hv3, hw3, hbc3, hode3⟩ :=
    solveTransverseBVP_of_det_ne_zero (kt1 := kt1) (gt1 := gt1) hkt2 hgt3 hcG13 hcG33 hdet3
  exact ⟨v1, w1, v2, w2, v3, w3, hv1, hw1, hbc1, hv2, hw2, hbc2, hv3, hw3, hbc3,
    hode1, hode2, hode3⟩

/-! ### Section 2: Unconditional Cubic Closure and Supercritical Hopf Theorem -/

/-- Given a Stuart-Landau solution `A` (`SolvesStuartLandau α β χ A`) and shooting conditions,
constructs an explicit $\frac{2\pi}{\omega_c}$-periodic smooth cubic closure $(x^{(3)}, y^{(3)},
\theta^{(3)})$ satisfying all regularity, clamping, boundary, and balance jet conditions of
`supercritical_hopf_weakly_nonlinear_theorem`. -/
theorem exists_cubic_closure_of_solvesStuartLandau {kt1 kt2 gt1 gt3 nu Fc ωc χ : ℝ}
    (hkt1 : kt1 ≠ 0) (hkt2 : kt2 ≠ 0) (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0) (hωc : ωc ≠ 0)
    (hFc : kt1 * (nu - 1) = -Fc) {ΨY ΨΘ Y Θ X0 X2 A : ℝ → ℂ}
    (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ)
    (hadj : IsAdjointEigenmode kt1 kt2 gt1 gt3 nu Fc ωc ΨY ΨΘ)
    (hN_ne : adjointNorm 1 gt3 ΨY ΨΘ Y Θ ≠ 0) (hΨY1 : ΨY 1 ≠ 0)
    (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0)
    (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2)
    (hS10 : shootingMatrix kt2 gt3 nu Fc (Complex.I * (ωc : ℂ)) 1 0 ≠ 0)
    (hdet3 : (shootingMatrix kt2 gt3 nu Fc (3 * Complex.I * (ωc : ℂ))).det ≠ 0)
    (hSL : SolvesStuartLandau
      (landauAlpha kt1 kt2 gt1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2
        (quadStressP0 kt1 nu Y Θ X0) (quadStressP2 kt1 nu Y Θ X2))
      (landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ) χ A) :
    ∃ x3 y3 θ3 : TwoScaleField,
      (∀ τ T, ContDiff ℝ 2 (x3 · τ T)) ∧ (∀ τ T, ContDiff ℝ 2 (y3 · τ T)) ∧
      (∀ τ T, ContDiff ℝ 2 (θ3 · τ T)) ∧
      (∀ u τ T, DifferentiableAt ℝ (x3 u · T) τ) ∧
      (∀ u τ T, DifferentiableAt ℝ (x3 u τ ·) T) ∧
      (∀ u τ T, DifferentiableAt ℝ (y3 u · T) τ) ∧
      (∀ u τ T, DifferentiableAt ℝ (y3 u τ ·) T) ∧
      (∀ u τ T, DifferentiableAt ℝ (θ3 u · T) τ) ∧
      (∀ u τ T, DifferentiableAt ℝ (θ3 u τ ·) T) ∧
      (∀ T, Continuous (fun p : ℝ × ℝ ↦ x3 p.1 p.2 T)) ∧
      (∀ T, Continuous (fun p : ℝ × ℝ ↦ y3 p.1 p.2 T)) ∧
      (∀ T, Continuous (fun p : ℝ × ℝ ↦ θ3 p.1 p.2 T)) ∧
      (∀ T, Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ x3 p.1 s T) p.2)) ∧
      (∀ T, Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ y3 p.1 s T) p.2)) ∧
      (∀ T, Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ θ3 p.1 s T) p.2)) ∧
      (∀ τ T, x3 0 τ T = 0) ∧ (∀ τ T, y3 0 τ T = 0) ∧ (∀ τ T, θ3 0 τ T = 0) ∧
      (∀ τ T,
        cubicTildeProfile kt1 χ (ansatzTheta1 A ωc Θ) x3 y3 θ3 (τ + 2 * Real.pi / ωc) T =
          cubicTildeProfile kt1 χ (ansatzTheta1 A ωc Θ) x3 y3 θ3 τ T) ∧
      (∀ τ T,
        let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
        let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
        jet3 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
        jet3 (fun ε ↦ twoScaleFollowerResidual2 kt2
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
        jet3 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) = 0) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ T,
        let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
        let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
        jet3 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet3 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet3 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) := by
  let P0 := quadStressP0 kt1 nu Y Θ X0
  let P2 := quadStressP2 kt1 nu Y Θ X2
  let α := landauAlpha kt1 kt2 gt1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2
  let β := landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ
  obtain ⟨v1, w1, v2, w2, v3, w3, hv1, hw1, hbc1, hv2, hw2, hbc2, hv3, hw3, hbc3m,
      hode1, hode2, hode3⟩ :=
    exists_cubic_basis_modes hkt2 hgt1 hgt3 hm hadj hN_ne hΨY1 hX0 hX2 hS10 hdet3
  rcases (isPrimalEigenmode_iff hgt3 Y Θ).mp hm with ⟨hY, hΘ, _, hΘ0, hdY1, hdΘ1, _⟩
  rcases (isQuadModeX0_iff kt1 kt2 gt1 ωc nu Y Θ X0).mp hX0 with ⟨hX0_cd, _, _, _⟩
  rcases (isQuadModeX2_iff kt1 kt2 gt1 ωc nu Y Θ X2).mp hX2 with ⟨hX2_cd, _, _, _⟩
  have hA : Differentiable ℝ A := hSL.differentiable
  let c1 : ℝ → ℂ := fun T ↦ (‖A T‖ ^ 2 : ℂ) * A T
  let c2 : ℝ → ℂ := fun T ↦ (χ : ℂ) * A T
  let c3 : ℝ → ℂ := fun T ↦ A T ^ 3
  let V1 (u T : ℝ) : ℂ := c1 T * v1 u + c2 T * v2 u
  let W1 (u T : ℝ) : ℂ := c1 T * w1 u + c2 T * w2 u
  let V3 (u T : ℝ) : ℂ := c3 T * v3 u
  let W3 (u T : ℝ) : ℂ := c3 T * w3 u
  let tildeY : TwoScaleField := fun u τ T ↦ realHarmonicPair ωc (V1 u T) (V3 u T) τ
  let tildeTheta : TwoScaleField := fun u τ T ↦ realHarmonicPair ωc (W1 u T) (W3 u T) τ
  let θ1 : TwoScaleField := ansatzTheta1 A ωc Θ
  let x3 : TwoScaleField := fun _ _ _ ↦ 0
  let y3 : TwoScaleField := fun u τ T ↦ tildeY u τ T - (χ / kt1) * θ1 1 τ T * u
  let θ3 : TwoScaleField := fun u τ T ↦ tildeTheta u τ T + (1 / 6) * θ1 u τ T ^ 3
  have hc1_d (T : ℝ) : DifferentiableAt ℝ c1 T := by
    have hnormSq : DifferentiableAt ℝ (fun S ↦ (A S).re * (A S).re + (A S).im * (A S).im) T :=
      ((Complex.reCLM.differentiableAt.comp T (hA T)).mul
        (Complex.reCLM.differentiableAt.comp T (hA T))).add
      ((Complex.imCLM.differentiableAt.comp T (hA T)).mul
        (Complex.imCLM.differentiableAt.comp T (hA T)))
    have hnormC : DifferentiableAt ℝ (fun S ↦ (‖A S‖ ^ 2 : ℂ)) T := by
      rw [show (fun S ↦ (‖A S‖ ^ 2 : ℂ)) =
          fun S ↦ (((A S).re * (A S).re + (A S).im * (A S).im : ℝ) : ℂ) from funext fun S ↦ by
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]]
      exact Complex.ofRealCLM.differentiableAt.comp T hnormSq
    exact hnormC.mul (hA T)
  have hc2_d (T : ℝ) : DifferentiableAt ℝ c2 T := (hA T).const_mul (χ : ℂ)
  have hc3_d (T : ℝ) : DifferentiableAt ℝ c3 T := (hA T).pow 3
  have htildeY_eq (u τ T : ℝ) : cubicTildeY3 kt1 χ θ1 y3 u τ T = tildeY u τ T := by
    simp only [cubicTildeY3_apply, y3]; ring
  have htildeΘ_eq (u τ T : ℝ) : cubicTildeTheta3 θ1 θ3 u τ T = tildeTheta u τ T := by
    simp only [cubicTildeTheta3_apply, θ3]; ring
  have hV1_cd (T : ℝ) : ContDiff ℝ 2 (fun u ↦ V1 u T) :=
    (contDiff_const.mul hv1).add (contDiff_const.mul hv2)
  have hW1_cd (T : ℝ) : ContDiff ℝ 2 (fun u ↦ W1 u T) :=
    (contDiff_const.mul hw1).add (contDiff_const.mul hw2)
  have hV3_cd (T : ℝ) : ContDiff ℝ 2 (fun u ↦ V3 u T) := contDiff_const.mul hv3
  have hW3_cd (T : ℝ) : ContDiff ℝ 2 (fun u ↦ W3 u T) := contDiff_const.mul hw3
  have hy3u (τ T : ℝ) : ContDiff ℝ 2 (y3 · τ T) :=
    (contDiff_realHarmonicPair_u (hV1_cd T) (hV3_cd T) ωc τ).sub
      (contDiff_const.mul contDiff_id)
  have hθ3u (τ T : ℝ) : ContDiff ℝ 2 (θ3 · τ T) :=
    (contDiff_realHarmonicPair_u (hW1_cd T) (hW3_cd T) ωc τ).add
      (contDiff_const.mul ((contDiff_ansatzTheta1_u A ωc hΘ τ T).pow 3))
  have hdY_τ (u τ T : ℝ) : HasDerivAt (fun s ↦ y3 u s T)
      (realHarmonicPair ωc (Complex.I * (ωc : ℂ) * V1 u T)
        (3 * Complex.I * (ωc : ℂ) * V3 u T) τ -
        (χ / kt1) * deriv (fun s ↦ θ1 1 s T) τ * u) τ := by
    have h1 := hasDerivAt_realHarmonicPair_τ ωc (V1 u T) (V3 u T) τ
    have h2 : HasDerivAt (fun s ↦ (χ / kt1) * θ1 1 s T * u)
        ((χ / kt1) * deriv (fun s ↦ θ1 1 s T) τ * u) τ := by
      simpa only [mul_assoc] using
        ((differentiableAt_ansatzTheta1_τ A ωc Θ 1 τ T).hasDerivAt.mul_const u).const_mul (χ / kt1)
    exact h1.sub h2
  have hdΘ_τ (u τ T : ℝ) : HasDerivAt (fun s ↦ θ3 u s T)
      (realHarmonicPair ωc (Complex.I * (ωc : ℂ) * W1 u T)
        (3 * Complex.I * (ωc : ℂ) * W3 u T) τ +
        (1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ θ1 u s T) τ) τ := by
    have h1 := hasDerivAt_realHarmonicPair_τ ωc (W1 u T) (W3 u T) τ
    have h2 : HasDerivAt (fun s ↦ (1 / 6) * θ1 u s T ^ 3)
        ((1 / 2) * θ1 u τ T ^ 2 * deriv (fun s ↦ θ1 u s T) τ) τ := by
      have hp := ((differentiableAt_ansatzTheta1_τ A ωc Θ u τ T).hasDerivAt.pow 3).const_mul (1 / 6)
      convert hp using 1; ring
    exact h1.add h2
  have hy3_0 (τ T : ℝ) : y3 0 τ T = 0 := by
    rcases (SatisfiesPrimalBC_def nu _).mp hbc1 with ⟨_, h1_01, _, _, _, _⟩
    rcases (SatisfiesPrimalBC_def nu _).mp hbc2 with ⟨_, h2_01, _, _, _, _⟩
    rcases (SatisfiesPrimalBC_def nu _).mp hbc3m with ⟨_, h3_01, _, _, _, _⟩
    simp only [mkProfile_one] at h1_01 h2_01 h3_01
    simp [y3, tildeY, realHarmonicPair_def, V1, V3, h1_01, h2_01, h3_01]
  have hθ3_0 (τ T : ℝ) : θ3 0 τ T = 0 := by
    rcases (SatisfiesPrimalBC_def nu _).mp hbc1 with ⟨_, _, h1_02, _, _, _⟩
    rcases (SatisfiesPrimalBC_def nu _).mp hbc2 with ⟨_, _, h2_02, _, _, _⟩
    rcases (SatisfiesPrimalBC_def nu _).mp hbc3m with ⟨_, _, h3_02, _, _, _⟩
    simp only [mkProfile_two] at h1_02 h2_02 h3_02
    have hth0 : θ1 0 τ T = 0 := by simp [θ1, ansatzTheta1_apply, hΘ0]
    simp [θ3, tildeTheta, realHarmonicPair_def, W1, W3, h1_02, h2_02, h3_02, hth0]
  have hper (τ T : ℝ) :
      cubicTildeProfile kt1 χ θ1 x3 y3 θ3 (τ + 2 * Real.pi / ωc) T =
        cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T := by
    ext u i; fin_cases i <;> dsimp
    · simp [cubicTildeProfile_zero, x3]
    · simp only [cubicTildeProfile_one, htildeY_eq]
      exact Complex.ofReal_inj.mpr (realHarmonicPair_periodic hωc _ _ τ)
    · simp only [cubicTildeProfile_two, htildeΘ_eq]
      exact Complex.ofReal_inj.mpr (realHarmonicPair_periodic hωc _ _ τ)
  have htildeProfile_eq (τ T : ℝ) :
      cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T =
        let E1 := Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))
        let E3 := Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ))
        fun u i ↦
          ((c1 T * E1 * mkProfile 0 v1 w1 u i + star (c1 T * E1 * mkProfile 0 v1 w1 u i)) +
            (c2 T * E1 * mkProfile 0 v2 w2 u i + star (c2 T * E1 * mkProfile 0 v2 w2 u i))) +
          (c3 T * E3 * mkProfile 0 v3 w3 u i + star (c3 T * E3 * mkProfile 0 v3 w3 u i)) := by
    ext u i; revert i; refine fin3_cases ?_ ?_ ?_
    · simp [cubicTildeProfile_zero, x3]
    · rw [cubicTildeProfile_one, htildeY_eq]
      dsimp only [tildeY]
      rw [ofReal_realHarmonicPair]
      simp only [mkProfile_one, V1, V3, star_add, star_mul]; ring
    · rw [cubicTildeProfile_two, htildeΘ_eq]
      dsimp only [tildeTheta]
      rw [ofReal_realHarmonicPair]
      simp only [mkProfile_two, W1, W3, star_add, star_mul]; ring
  have hΦ1_cd : ∀ i : Fin 3, ContDiff ℝ 2 (fun u ↦ mkProfile 0 v1 w1 u i) := by
    refine fin3_cases ?_ ?_ ?_
    · simp only [mkProfile_zero]; exact contDiff_const
    · simp only [mkProfile_one]; exact hv1
    · simp only [mkProfile_two]; exact hw1
  have hΦ2_cd : ∀ i : Fin 3, ContDiff ℝ 2 (fun u ↦ mkProfile 0 v2 w2 u i) := by
    refine fin3_cases ?_ ?_ ?_
    · simp only [mkProfile_zero]; exact contDiff_const
    · simp only [mkProfile_one]; exact hv2
    · simp only [mkProfile_two]; exact hw2
  have hΦ3_cd : ∀ i : Fin 3, ContDiff ℝ 2 (fun u ↦ mkProfile 0 v3 w3 u i) := by
    refine fin3_cases ?_ ?_ ?_
    · simp only [mkProfile_zero]; exact contDiff_const
    · simp only [mkProfile_one]; exact hv3
    · simp only [mkProfile_two]; exact hw3
  have htilde_bc (τ T : ℝ) :
      SatisfiesPrimalBC nu (cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T) := by
    let Φ12 : RodProfile := fun u i ↦
      c1 T * mkProfile 0 v1 w1 u i + c2 T * mkProfile 0 v2 w2 u i
    have hΦ12_cd (i : Fin 3) : ContDiff ℝ 2 (fun u ↦ Φ12 u i) :=
      (contDiff_const.mul (hΦ1_cd i)).add (contDiff_const.mul (hΦ2_cd i))
    have hbc12 : SatisfiesPrimalBC nu Φ12 := by
      rcases (SatisfiesPrimalBC_def nu _).mp hbc1 with ⟨h1_00, h1_01, h1_02, h1_d0, h1_d1, h1_d2⟩
      rcases (SatisfiesPrimalBC_def nu _).mp hbc2 with ⟨h2_00, h2_01, h2_02, h2_d0, h2_d1, h2_d2⟩
      have hd (i : Fin 3) : deriv (fun s ↦ Φ12 s i) 1 =
          c1 T * deriv (fun s ↦ mkProfile 0 v1 w1 s i) 1 +
          c2 T * deriv (fun s ↦ mkProfile 0 v2 w2 s i) 1 :=
        ((((hΦ1_cd i).differentiable (by decide) 1).hasDerivAt.const_mul (c1 T)).add
          (((hΦ2_cd i).differentiable (by decide) 1).hasDerivAt.const_mul (c2 T))).deriv
      rw [SatisfiesPrimalBC_def]
      refine ⟨by simp [Φ12, h1_00, h2_00], by simp [Φ12, h1_01, h2_01],
        by simp [Φ12, h1_02, h2_02], ?_, ?_, ?_⟩
      · rw [hd 0, h1_d0, h2_d0]; simp
      · rw [hd 1]
        have e1 : deriv (fun s ↦ mkProfile 0 v1 w1 s 1) 1 = (nu : ℂ) * mkProfile 0 v1 w1 1 2 :=
          sub_eq_zero.mp h1_d1
        have e2 : deriv (fun s ↦ mkProfile 0 v2 w2 s 1) 1 = (nu : ℂ) * mkProfile 0 v2 w2 1 2 :=
          sub_eq_zero.mp h2_d1
        rw [e1, e2]; dsimp only [Φ12]; ring
      · rw [hd 2, h1_d2, h2_d2]; simp
    have hreq : cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T =
        fun u i ↦ (Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) * Φ12 u i +
            star (Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) * Φ12 u i)) +
          (c3 T * Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ)) * mkProfile 0 v3 w3 u i +
            star (c3 T * Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ)) *
              mkProfile 0 v3 w3 u i)) := by
      rw [htildeProfile_eq]; ext u i; simp only [Φ12, star_add, star_mul, mul_add]; ring
    rw [hreq]
    exact satisfiesPrimalBC_linear_real hΦ12_cd hΦ3_cd hbc12 hbc3m _ _
  have hbc3 (τ T : ℝ) :
      let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
      let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
      jet3 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleFollowerResidual2 kt2
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) = 0 := by
    have hy1_tip : deriv (fun s ↦ ansatzY1 A ωc Y s τ T) 1 = nu * ansatzTheta1 A ωc Θ 1 τ T := by
      apply Complex.ofReal_injective; push_cast
      rw [ofReal_deriv_ansatzY1_u A ωc (hY.differentiable (by decide) 1) τ T,
        ofReal_ansatzTheta1, sub_eq_zero.mp hdY1]
      simp only [star_mul, star_ofReal']; ring
    have hdθ1_tip : deriv (fun s ↦ ansatzTheta1 A ωc Θ s τ T) 1 = 0 := by
      rw [deriv_ansatzTheta1_u A ωc (hΘ.differentiable (by decide) 1) τ T, hdΘ1]; simp
    have hx2_tip : deriv (fun s ↦ quadDispX2 kt1 ωc χ A X0 X2 s τ T) 1 =
        -(1 / 2) * nu * ansatzTheta1 A ωc Θ 1 τ T ^ 2 - χ / kt1 := by
      rcases (isQuadModeX0_iff kt1 kt2 gt1 ωc nu Y Θ X0).mp hX0 with ⟨_, _, hdX0, _⟩
      rcases (isQuadModeX2_iff kt1 kt2 gt1 ωc nu Y Θ X2).mp hX2 with ⟨_, _, hdX2, _⟩
      apply Complex.ofReal_injective; push_cast
      rw [ofReal_deriv_quadDispX2_u kt1 ωc χ A (hX0_cd.differentiable (by decide) 1)
        (hX2_cd.differentiable (by decide) 1) τ T, hdX0, hdX2, ofReal_ansatzTheta1]
      have hns : (‖A T‖ ^ 2 : ℂ) = A T * star (A T) := by
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
        apply Complex.ext <;> simp [Complex.normSq_apply]; ring
      have hth : (‖Θ 1‖ ^ 2 : ℂ) = Θ 1 * star (Θ 1) := by
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
        apply Complex.ext <;> simp [Complex.normSq_apply]; ring
      have he2 : Complex.exp (2 * Complex.I * (ωc : ℂ) * (τ : ℂ)) =
          Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)) ^ 2 := by
        rw [sq, ← Complex.exp_add]; congr 1; ring
      have hes : star (Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))) =
          (Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ)))⁻¹ := by
        refine mul_left_cancel₀ (Complex.exp_ne_zero (Complex.I * (ωc : ℂ) * (τ : ℂ))) ?_
        rw [mul_inv_cancel₀ (Complex.exp_ne_zero (Complex.I * (ωc : ℂ) * (τ : ℂ))),
          Complex.star_def, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
      rw [hns, hth, he2]
      push_cast
      simp only [star_add, star_sub, star_mul, star_div₀, star_pow, star_neg, star_ofNat,
        star_one, star_ofReal', star_star]
      rw [hes]
      field_simp [Complex.ofReal_ne_zero.mpr hkt1, Complex.exp_ne_zero _]
      ring
    exact (cubicTransform_satisfiesPrimalBC_iff hkt1 hkt2 ansatzX1_eq_zero ansatzY2_eq_zero
      ansatzTheta2_eq_zero (quadDispX2 kt1 ωc χ A X0 X2) x3 (ansatzY1 A ωc Y) y3
      (ansatzTheta1 A ωc Θ) θ3 τ T
      ((contDiff_quadDispX2_u kt1 ωc χ A hX0_cd hX2_cd τ T).differentiable (by decide) 1)
      (differentiableAt_const (0 : ℝ))
      ((contDiff_ansatzY1_u A ωc hY τ T).differentiable (by decide) 1)
      ((hy3u τ T).differentiable (by decide) 1)
      ((contDiff_ansatzTheta1_u A ωc hΘ τ T).differentiable (by decide) 1)
      (by simp only [ansatzTheta2_eq_zero]; exact differentiableAt_const (0 : ℝ))
      ((hθ3u τ T).differentiable (by decide) 1)
      (by simp [ansatzTheta1_apply, hΘ0]) hy1_tip hdθ1_tip hx2_tip
      rfl (hy3_0 τ T) (hθ3_0 τ T)).mpr (htilde_bc τ T)
  have hT_y (u τ T : ℝ) : DifferentiableAt ℝ (y3 u τ ·) T := by
    have hV1T : DifferentiableAt ℝ (V1 u ·) T :=
      ((hc1_d T).mul_const (v1 u)).add ((hc2_d T).mul_const (v2 u))
    have hV3T : DifferentiableAt ℝ (V3 u ·) T := (hc3_d T).mul_const (v3 u)
    have htY : DifferentiableAt ℝ (tildeY u τ ·) T := by
      simp only [tildeY, realHarmonicPair_def]
      exact (Complex.reCLM.differentiableAt.comp T
        ((hV1T.mul_const _).add (hV3T.mul_const _))).const_mul 2
    exact htY.sub
      (((differentiableAt_ansatzTheta1_T (hA T) ωc Θ 1 τ).const_mul (χ / kt1)).mul_const u)
  have hT_θ (u τ T : ℝ) : DifferentiableAt ℝ (θ3 u τ ·) T := by
    have hW1T : DifferentiableAt ℝ (W1 u ·) T :=
      ((hc1_d T).mul_const (w1 u)).add ((hc2_d T).mul_const (w2 u))
    have hW3T : DifferentiableAt ℝ (W3 u ·) T := (hc3_d T).mul_const (w3 u)
    have htΘ : DifferentiableAt ℝ (tildeTheta u τ ·) T := by
      simp only [tildeTheta, realHarmonicPair_def]
      exact (Complex.reCLM.differentiableAt.comp T
        ((hW1T.mul_const _).add (hW3T.mul_const _))).const_mul 2
    exact htΘ.add (((differentiableAt_ansatzTheta1_T (hA T) ωc Θ u τ).pow 3).const_mul _)
  have hbal3 (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (τ T : ℝ) :
      let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
      let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
      jet3 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
      jet3 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
        (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 := by
    have hex := cubicForcedSystem_exact hkt1 hgt1 hgt3 hFc hm hX0 hX2 χ x3 y3 θ3 u τ T
      (hA T) hu contDiff_const (hy3u τ T) (hθ3u τ T)
      (differentiableAt_const 0) (differentiableAt_const 0)
      (hdY_τ u τ T).differentiableAt (hT_y u τ T)
      (hdΘ_τ u τ T).differentiableAt (hT_θ u τ T)
    have hforced (i : Fin 3) :
        deriv (fun s ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 s T u i) τ -
          linearOpL kt1 kt2 gt1 gt3 nu Fc (cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T) u i -
          cubicTotalForcing kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 (A T) (deriv A T) τ u i =
          0 := by
      let Φ1 : RodProfile := fun s j ↦
        c1 T * mkProfile 0 v1 w1 s j + c2 T * mkProfile 0 v2 w2 s j
      have hΦ12_cd (j : Fin 3) : ContDiff ℝ 2 (fun s ↦ Φ1 s j) :=
        (contDiff_const.mul (hΦ1_cd j)).add (contDiff_const.mul (hΦ2_cd j))
      let E1 := Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))
      let E3 := Complex.exp (3 * Complex.I * (ωc : ℂ) * (τ : ℂ))
      have hdτ_c : ∀ j : Fin 3,
          deriv (fun s ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 s T u j) τ =
            (Complex.I * (ωc : ℂ) * E1 * Φ1 u j + star (Complex.I * (ωc : ℂ) * E1 * Φ1 u j)) +
            (3 * Complex.I * (ωc : ℂ) * E3 * (c3 T * mkProfile 0 v3 w3 u j) +
              star (3 * Complex.I * (ωc : ℂ) * E3 * (c3 T * mkProfile 0 v3 w3 u j))) := by
        refine fin3_cases ?_ ?_ ?_
        · simp [cubicTildeProfile_zero, x3, Φ1]
        · simp only [cubicTildeProfile_one]
          have hfn : (fun s ↦ ((cubicTildeY3 kt1 χ θ1 y3 u s T : ℝ) : ℂ)) =
              fun s ↦ ((realHarmonicPair ωc (V1 u T) (V3 u T) s : ℝ) : ℂ) :=
            funext fun s ↦ congrArg Complex.ofReal (htildeY_eq u s T)
          have hd_c := (hasDerivAt_realHarmonicPair_τ ωc (V1 u T) (V3 u T) τ).ofReal_comp.deriv
          rw [hfn, hd_c, ofReal_realHarmonicPair]
          simp only [Φ1, mkProfile_one, V1, V3, E1, E3, star_add, star_mul, add_mul]; ring
        · simp only [cubicTildeProfile_two]
          have hfn : (fun s ↦ ((cubicTildeTheta3 θ1 θ3 u s T : ℝ) : ℂ)) =
              fun s ↦ ((realHarmonicPair ωc (W1 u T) (W3 u T) s : ℝ) : ℂ) :=
            funext fun s ↦ congrArg Complex.ofReal (htildeΘ_eq u s T)
          have hd_c := (hasDerivAt_realHarmonicPair_τ ωc (W1 u T) (W3 u T) τ).ofReal_comp.deriv
          rw [hfn, hd_c, ofReal_realHarmonicPair]
          simp only [Φ1, mkProfile_two, W1, W3, E1, E3, star_add, star_mul, add_mul]; ring
      have hL_c :
          linearOpL kt1 kt2 gt1 gt3 nu Fc (cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T) u i =
            (E1 * linearOpL kt1 kt2 gt1 gt3 nu Fc Φ1 u i +
              star (E1 * linearOpL kt1 kt2 gt1 gt3 nu Fc Φ1 u i)) +
            (E3 * (c3 T * linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 v3 w3) u i) +
              star (E3 * (c3 T * linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 v3 w3) u i))) := by
        have hprof : cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T =
            fun s j ↦ (E1 * Φ1 s j + star (E1 * Φ1 s j)) +
              (E3 * (c3 T * mkProfile 0 v3 w3 s j) +
                star (E3 * (c3 T * mkProfile 0 v3 w3 s j))) := by
          rw [htildeProfile_eq]; ext s j; simp only [Φ1, E1, E3, star_add, star_mul, mul_add]; ring
        have h3c (j : Fin 3) : ContDiff ℝ 2 (fun s ↦ c3 T * mkProfile 0 v3 w3 s j) :=
          contDiff_const.mul (hΦ3_cd j)
        have hL_lin : ∀ j : Fin 3, linearOpL kt1 kt2 gt1 gt3 nu Fc
            (fun s k ↦ c3 T * mkProfile 0 v3 w3 s k) u j =
            c3 T * linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 v3 w3) u j := by
          have hd' (j : Fin 3) : deriv (fun s ↦ c3 T * mkProfile 0 v3 w3 s j) u =
              c3 T * deriv (fun s ↦ mkProfile 0 v3 w3 s j) u :=
            (((hΦ3_cd j).differentiable (by decide) u).hasDerivAt.const_mul (c3 T)).deriv
          have hd2' (j : Fin 3) : iteratedDeriv 2 (fun s ↦ c3 T * mkProfile 0 v3 w3 s j) u =
              c3 T * iteratedDeriv 2 (fun s ↦ mkProfile 0 v3 w3 s j) u := by
            have heq : deriv (fun s ↦ c3 T * mkProfile 0 v3 w3 s j) =
                fun s ↦ c3 T * deriv (fun r ↦ mkProfile 0 v3 w3 r j) s := funext fun s ↦
              (((hΦ3_cd j).differentiable (by decide) s).hasDerivAt.const_mul (c3 T)).deriv
            have hf1 := differentiable_deriv_of_cd2 (hΦ3_cd j)
            rw [iteratedDeriv_succ, iteratedDeriv_one, heq,
              ((hf1 u).hasDerivAt.const_mul (c3 T)).deriv, iteratedDeriv_succ, iteratedDeriv_one]
          refine fin3_cases ?_ ?_ ?_
          · simp only [linearOpL_zero]; rw [hd2' 0]; ring
          · simp only [linearOpL_one]; rw [hd2' 1, hd' 2]; ring
          · simp only [linearOpL_two]; rw [hd2' 2, hd' 1]; ring
        rw [hprof, linearOpL_real_add_pair kt1 kt2 gt1 gt3 nu Fc hΦ12_cd h3c E1 E3 u i, hL_lin i]
      have hL_Φ1 : ∀ j : Fin 3,
          Complex.I * (ωc : ℂ) * Φ1 u j - linearOpL kt1 kt2 gt1 gt3 nu Fc Φ1 u j =
            resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 (A T) (deriv A T) u j := by
        have hda : deriv A T = α * c1 T + β * c2 T := by
          have hT := ((solvesStuartLandau_iff _ _ _ _).mp hSL T).deriv
          rw [hT, stuartLandauRHS_def]; dsimp only [c1, c2]; ring
        have hL1 : ∀ j : Fin 3, linearOpL kt1 kt2 gt1 gt3 nu Fc Φ1 u j =
            c1 T * linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 v1 w1) u j +
            c2 T * linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 v2 w2) u j := by
          have hd' (j : Fin 3) : deriv (fun s ↦ Φ1 s j) u =
              c1 T * deriv (fun s ↦ mkProfile 0 v1 w1 s j) u +
              c2 T * deriv (fun s ↦ mkProfile 0 v2 w2 s j) u :=
            ((((hΦ1_cd j).differentiable (by decide) u).hasDerivAt.const_mul (c1 T)).add
              (((hΦ2_cd j).differentiable (by decide) u).hasDerivAt.const_mul (c2 T))).deriv
          have hd2' (j : Fin 3) : iteratedDeriv 2 (fun s ↦ Φ1 s j) u =
              c1 T * iteratedDeriv 2 (fun s ↦ mkProfile 0 v1 w1 s j) u +
              c2 T * iteratedDeriv 2 (fun s ↦ mkProfile 0 v2 w2 s j) u := by
            have heq : deriv (fun s ↦ Φ1 s j) =
                fun s ↦ c1 T * deriv (fun r ↦ mkProfile 0 v1 w1 r j) s +
                  c2 T * deriv (fun r ↦ mkProfile 0 v2 w2 r j) s := funext fun s ↦
              ((((hΦ1_cd j).differentiable (by decide) s).hasDerivAt.const_mul (c1 T)).add
                (((hΦ2_cd j).differentiable (by decide) s).hasDerivAt.const_mul (c2 T))).deriv
            have hf1_1 := differentiable_deriv_of_cd2 (hΦ1_cd j)
            have hf2_1 := differentiable_deriv_of_cd2 (hΦ2_cd j)
            have hd_rhs : deriv (fun s ↦
                  c1 T * deriv (fun r ↦ mkProfile 0 v1 w1 r j) s +
                  c2 T * deriv (fun r ↦ mkProfile 0 v2 w2 r j) s) u =
                c1 T * deriv (deriv (fun s ↦ mkProfile 0 v1 w1 s j)) u +
                c2 T * deriv (deriv (fun s ↦ mkProfile 0 v2 w2 s j)) u :=
              (((hf1_1 u).hasDerivAt.const_mul (c1 T)).add
                ((hf2_1 u).hasDerivAt.const_mul (c2 T))).deriv
            rw [iteratedDeriv_succ, iteratedDeriv_one, heq, hd_rhs]
            simp only [iteratedDeriv_succ, iteratedDeriv_zero]
          refine fin3_cases ?_ ?_ ?_
          · simp only [linearOpL_zero]; rw [hd2' 0]; ring
          · simp only [linearOpL_one]; rw [hd2' 1, hd' 2]; ring
          · simp only [linearOpL_two]; rw [hd2' 2, hd' 1]; ring
        intro j
        rw [hL1 j, hda]
        revert j; refine fin3_cases ?_ ?_ ?_
        · have he1 := hode1 u 0; have he2 := hode2 u 0
          simp only [Φ1] at he1 he2 ⊢
          rw [resonantVectorG_zero]; simp only [mkProfile_zero, Pi.zero_apply] at he1 he2 ⊢
          linear_combination c1 T * he1 + c2 T * he2
        · have he1 := hode1 u 1; have he2 := hode2 u 1
          simp only [Φ1] at he1 he2 ⊢
          rw [resonantVectorG_one]; simp only [mkProfile_one] at he1 he2 ⊢
          dsimp only [c1, c2]; linear_combination c1 T * he1 + c2 T * he2
        · have he1 := hode1 u 2; have he2 := hode2 u 2
          simp only [Φ1] at he1 he2 ⊢
          rw [resonantVectorG_two]; simp only [mkProfile_two] at he1 he2 ⊢
          dsimp only [c1, c2]; linear_combination c1 T * he1 + c2 T * he2
      have hL_Φ3 : ∀ j : Fin 3,
          3 * Complex.I * (ωc : ℂ) * (c3 T * mkProfile 0 v3 w3 u j) -
              c3 T * linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 v3 w3) u j =
            nonSecularVector3 kt1 kt2 gt1 gt3 ωc nu Fc Y Θ X2 P2 (A T) u j := by
        refine fin3_cases ?_ ?_ ?_
        · have he3 := hode3 u 0
          rw [nonSecularVector3_zero]; simp only [mkProfile_zero, Pi.zero_apply] at he3 ⊢
          linear_combination c3 T * he3
        · have he3 := hode3 u 1
          rw [nonSecularVector3_one]; simp only [mkProfile_one] at he3 ⊢
          dsimp only [c3]; linear_combination c3 T * he3
        · have he3 := hode3 u 2
          rw [nonSecularVector3_two]; simp only [mkProfile_two] at he3 ⊢
          dsimp only [c3]; linear_combination c3 T * he3
      rw [hdτ_c i, hL_c, cubicTotalForcing_apply]
      have hsub1 : (Complex.I * (ωc : ℂ) * E1 * Φ1 u i +
            star (Complex.I * (ωc : ℂ) * E1 * Φ1 u i)) -
            (E1 * linearOpL kt1 kt2 gt1 gt3 nu Fc Φ1 u i +
              star (E1 * linearOpL kt1 kt2 gt1 gt3 nu Fc Φ1 u i)) =
          resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 (A T) (deriv A T) u i * E1 +
            star (resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2
              (A T) (deriv A T) u i * E1) := by
        rw [← hL_Φ1 i]; simp only [star_sub, star_mul]; ring
      have hsub3 : (3 * Complex.I * (ωc : ℂ) * E3 * (c3 T * mkProfile 0 v3 w3 u i) +
            star (3 * Complex.I * (ωc : ℂ) * E3 * (c3 T * mkProfile 0 v3 w3 u i))) -
            (E3 * (c3 T * linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 v3 w3) u i) +
              star (E3 * (c3 T * linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 v3 w3) u i))) =
          nonSecularVector3 kt1 kt2 gt1 gt3 ωc nu Fc Y Θ X2 P2 (A T) u i * E3 +
            star (nonSecularVector3 kt1 kt2 gt1 gt3 ωc nu Fc Y Θ X2 P2 (A T) u i * E3) := by
        rw [← hL_Φ3 i]; simp only [star_sub, star_mul]; ring
      linear_combination hsub1 + hsub3
    have hex' (i : Fin 3) :
        gammaInvApply gt1 gt3 (mkProfile
          (fun s ↦ (jet3 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
            (pertX nu ansatzX1 (quadDispX2 kt1 ωc χ A X0 X2) x3 ε)
            (pertY (ansatzY1 A ωc Y) ansatzY2 y3 ε)
            (pertTheta (ansatzTheta1 A ωc Θ) ansatzTheta2 θ3 ε) s τ T) : ℂ))
          (fun s ↦ (jet3 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
            (pertX nu ansatzX1 (quadDispX2 kt1 ωc χ A X0 X2) x3 ε)
            (pertY (ansatzY1 A ωc Y) ansatzY2 y3 ε)
            (pertTheta (ansatzTheta1 A ωc Θ) ansatzTheta2 θ3 ε) s τ T) : ℂ))
          (fun s ↦ (jet3 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
            (pertX nu ansatzX1 (quadDispX2 kt1 ωc χ A X0 X2) x3 ε)
            (pertY (ansatzY1 A ωc Y) ansatzY2 y3 ε)
            (pertTheta (ansatzTheta1 A ωc Θ) ansatzTheta2 θ3 ε) s τ T) : ℂ))) u i =
          deriv (fun s ↦ cubicTildeProfile kt1 χ θ1 x3 y3 θ3 s T u i) τ -
            linearOpL kt1 kt2 gt1 gt3 nu Fc (cubicTildeProfile kt1 χ θ1 x3 y3 θ3 τ T) u i -
            cubicTotalForcing kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2
              (A T) (deriv A T) τ u i :=
      hex i
    have h0 := hex' 0; have h1 := hex' 1; have h2 := hex' 2
    rw [hforced 0, gammaInvApply_zero, mkProfile_zero] at h0
    rw [hforced 1, gammaInvApply_one, mkProfile_one] at h1
    rw [hforced 2, gammaInvApply_two, mkProfile_two] at h2
    have hgt1_c : (gt1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt1
    have hgt3_c : (gt3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt3
    exact ⟨Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (inv_ne_zero hgt1_c)),
      Complex.ofReal_eq_zero.mp h1,
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (inv_ne_zero hgt3_c))⟩
  have hθ1_p (T : ℝ) : Continuous (fun p : ℝ × ℝ ↦ θ1 p.1 p.2 T) := by
    rw [show (fun p : ℝ × ℝ ↦ θ1 p.1 p.2 T) =
      fun p : ℝ × ℝ ↦ ansatzTheta1 A ωc Θ p.1 p.2 T from rfl]
    simp_rw [ansatzTheta1_apply]
    have hre : Continuous fun z : ℂ ↦ z.re := Complex.continuous_re
    have := hΘ.continuous
    refine hre.comp ?_; fun_prop
  have hdθ1_p (T : ℝ) : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ θ1 1 s T) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ θ1 1 s T) p.2) =
      fun p : ℝ × ℝ ↦ deriv (fun s ↦ ansatzTheta1 A ωc Θ 1 s T) p.2 from rfl]
    simp_rw [deriv_ansatzTheta1_τ]
    have hre : Continuous fun z : ℂ ↦ z.re := Complex.continuous_re
    refine hre.comp ?_; fun_prop
  have hdθ1_up (T : ℝ) : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ θ1 p.1 s T) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ θ1 p.1 s T) p.2) =
      fun p : ℝ × ℝ ↦ deriv (fun s ↦ ansatzTheta1 A ωc Θ p.1 s T) p.2 from rfl]
    simp_rw [deriv_ansatzTheta1_τ]
    have hre : Continuous fun z : ℂ ↦ z.re := Complex.continuous_re
    have := hΘ.continuous
    refine hre.comp ?_; fun_prop
  have hy3_cont (T : ℝ) : Continuous (fun p : ℝ × ℝ ↦ y3 p.1 p.2 T) := by
    have ht : Continuous (fun p : ℝ × ℝ ↦ tildeY p.1 p.2 T) := by
      simp only [tildeY, realHarmonicPair_def]
      have hre : Continuous fun z : ℂ ↦ z.re := Complex.continuous_re
      have := hv1.continuous; have := hv2.continuous; have := hv3.continuous
      refine continuous_const.mul (hre.comp ?_); simp only [V1, V3]; fun_prop
    exact ht.sub ((continuous_const.mul
      ((hθ1_p T).comp (continuous_const.prodMk continuous_snd))).mul continuous_fst)
  have hθ3_cont (T : ℝ) : Continuous (fun p : ℝ × ℝ ↦ θ3 p.1 p.2 T) := by
    have ht : Continuous (fun p : ℝ × ℝ ↦ tildeTheta p.1 p.2 T) := by
      simp only [tildeTheta, realHarmonicPair_def]
      have hre : Continuous fun z : ℂ ↦ z.re := Complex.continuous_re
      have := hw1.continuous; have := hw2.continuous; have := hw3.continuous
      refine continuous_const.mul (hre.comp ?_); simp only [W1, W3]; fun_prop
    exact ht.add (continuous_const.mul ((hθ1_p T).pow 3))
  have hdx3τ_cont (T : ℝ) : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ x3 p.1 s T) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ x3 p.1 s T) p.2) = fun _ ↦ 0 from
      funext fun p ↦ by simp [x3]]
    exact continuous_const
  have hdy3τ_cont (T : ℝ) : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ y3 p.1 s T) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ y3 p.1 s T) p.2) =
        fun p : ℝ × ℝ ↦ realHarmonicPair ωc (Complex.I * (ωc : ℂ) * V1 p.1 T)
          (3 * Complex.I * (ωc : ℂ) * V3 p.1 T) p.2 -
          (χ / kt1) * deriv (fun s ↦ θ1 1 s T) p.2 * p.1 from
      funext fun p ↦ (hdY_τ p.1 p.2 T).deriv]
    have ht : Continuous (fun p : ℝ × ℝ ↦ realHarmonicPair ωc
        (Complex.I * (ωc : ℂ) * V1 p.1 T) (3 * Complex.I * (ωc : ℂ) * V3 p.1 T) p.2) := by
      simp only [realHarmonicPair_def]
      have hre : Continuous fun z : ℂ ↦ z.re := Complex.continuous_re
      have := hv1.continuous; have := hv2.continuous; have := hv3.continuous
      refine continuous_const.mul (hre.comp ?_); simp only [V1, V3]; fun_prop
    exact ht.sub ((continuous_const.mul (hdθ1_p T)).mul continuous_fst)
  have hdθ3τ_cont (T : ℝ) : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ θ3 p.1 s T) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ θ3 p.1 s T) p.2) =
        fun p : ℝ × ℝ ↦ realHarmonicPair ωc (Complex.I * (ωc : ℂ) * W1 p.1 T)
          (3 * Complex.I * (ωc : ℂ) * W3 p.1 T) p.2 +
          (1 / 2) * θ1 p.1 p.2 T ^ 2 * deriv (fun s ↦ θ1 p.1 s T) p.2 from
      funext fun p ↦ (hdΘ_τ p.1 p.2 T).deriv]
    have ht : Continuous (fun p : ℝ × ℝ ↦ realHarmonicPair ωc
        (Complex.I * (ωc : ℂ) * W1 p.1 T) (3 * Complex.I * (ωc : ℂ) * W3 p.1 T) p.2) := by
      simp only [realHarmonicPair_def]
      have hre : Continuous fun z : ℂ ↦ z.re := Complex.continuous_re
      have := hw1.continuous; have := hw2.continuous; have := hw3.continuous
      refine continuous_const.mul (hre.comp ?_); simp only [W1, W3]; fun_prop
    exact ht.add ((continuous_const.mul ((hθ1_p T).pow 2)).mul (hdθ1_up T))
  refine ⟨x3, y3, θ3, fun _ _ ↦ contDiff_const, hy3u, hθ3u,
    fun _ _ _ ↦ differentiableAt_const 0, fun _ _ _ ↦ differentiableAt_const 0,
    fun u τ T ↦ (hdY_τ u τ T).differentiableAt, hT_y,
    fun u τ T ↦ (hdΘ_τ u τ T).differentiableAt, hT_θ,
    fun _ ↦ continuous_const, hy3_cont, hθ3_cont,
    hdx3τ_cont, hdy3τ_cont, hdθ3τ_cont,
    fun _ _ ↦ rfl, hy3_0, hθ3_0, hper, hbc3, hbal3⟩

/-- End-to-end unconditional weakly nonlinear supercritical Hopf theorem driven solely by
critical primal/adjoint eigenmodes, nondegeneracy ($\Psi_Y(1) \neq 0$, $\mathcal{N} \neq 0$),
shooting conditions ($S_{1,0}(i\omega_c) \neq 0$, $\det S(3i\omega_c) \neq 0$), and
supercritical Landau signs ($\mathrm{Re}\,\alpha < 0$, $\mathrm{Re}\,\beta > 0$, $\chi > 0$). -/
theorem supercritical_hopf_of_shooting {kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ}
    (hkt1 : kt1 ≠ 0) (hkt2 : kt2 ≠ 0) (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0) (hωc : ωc ≠ 0)
    (hFc : kt1 * (nu - 1) = -Fc) {ΨY ΨΘ Y Θ X0 X2 A : ℝ → ℂ}
    (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ)
    (hadj : IsAdjointEigenmode kt1 kt2 gt1 gt3 nu Fc ωc ΨY ΨΘ)
    (hY1 : Y 1 = 1) (hN_ne : adjointNorm 1 gt3 ΨY ΨΘ Y Θ ≠ 0) (hΨY1 : ΨY 1 ≠ 0)
    (hX0 : IsQuadModeX0 kt1 kt2 gt1 ωc nu Y Θ X0)
    (hX2 : IsQuadModeX2 kt1 kt2 gt1 ωc nu Y Θ X2)
    (hS10 : shootingMatrix kt2 gt3 nu Fc (Complex.I * (ωc : ℂ)) 1 0 ≠ 0)
    (hdet3 : (shootingMatrix kt2 gt3 nu Fc (3 * Complex.I * (ωc : ℂ))).det ≠ 0)
    (halpha : (landauAlpha kt1 kt2 gt1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2
      (quadStressP0 kt1 nu Y Θ X0) (quadStressP2 kt1 nu Y Θ X2)).re < 0)
    (hbeta : 0 < (landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ).re) (hχ : 0 < χ)
    (hSL : SolvesStuartLandau
      (landauAlpha kt1 kt2 gt1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2
        (quadStressP0 kt1 nu Y Θ X0) (quadStressP2 kt1 nu Y Θ X2))
      (landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ) χ A) :
    let α := landauAlpha kt1 kt2 gt1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2
      (quadStressP0 kt1 nu Y Θ X0) (quadStressP2 kt1 nu Y Θ X2)
    let β := landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ
    ∃ x3 y3 θ3 : TwoScaleField,
      let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
      let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
      (∀ τ T, x1 0 τ T = 0 ∧ y1 0 τ T = 0 ∧ θ1 0 τ T = 0) ∧
      (∀ τ T, x2 0 τ T = 0 ∧ y2 0 τ T = 0 ∧ θ2 0 τ T = 0) ∧
      (∀ τ T, x3 0 τ T = 0 ∧ y3 0 τ T = 0 ∧ θ3 0 τ T = 0) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ T,
        jet1 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet1 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet1 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ T,
        jet2 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet2 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet2 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ T,
        jet3 (fun ε ↦ twoScaleBalance1 kt1 kt2 gt1 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet3 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet3 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) ∧
      (∀ τ T,
        jet3 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
        jet3 (fun ε ↦ twoScaleFollowerResidual2 kt2
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
        jet3 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) = 0) ∧
      (A 0 ≠ 0 →
        Filter.Tendsto (fun T ↦ ‖A T‖) Filter.atTop (nhds (saturatedAmplitude α β χ))) ∧
      (∀ (φ : ℝ) {F : ℝ}, Fc < F →
        let ρ : ℂ := (saturatedAmplitude α β 1 : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
        SolvesStuartLandau α β 1 (periodicAnsatz ρ (slowFreqShift α β 1)) ∧
        (∀ t : ℝ, modulatedTransverseY (Real.sqrt (F - Fc)) ωc Y
          (periodicAnsatz ρ (slowFreqShift α β 1)) 1 t =
            predictedTipDisplacement α β Fc F ωc φ t) ∧
        (ωc + (F - Fc) * slowFreqShift α β 1 ≠ 0 →
          sSup (Set.range fun t : ℝ ↦ |predictedTipDisplacement α β Fc F ωc φ t|) =
            2 * saturatedAmplitude α β 1 * Real.sqrt (F - Fc) ∧
          0 < 2 * saturatedAmplitude α β 1 * Real.sqrt (F - Fc))) := by
  obtain ⟨x3, y3, θ3, hx3u, hy3u, hθ3u, hx3τ, hx3T, hy3τ, hy3T, hθ3τ, hθ3T,
      hx3_cont, hy3_cont, hθ3_cont, hdx3τ_cont, hdy3τ_cont, hdθ3τ_cont,
      hx3_0, hy3_0, hθ3_0, hper, hbc3, hbal3⟩ :=
    exists_cubic_closure_of_solvesStuartLandau hkt1 hkt2 hgt1 hgt3 hωc hFc hm hadj hN_ne hΨY1
      hX0 hX2 hS10 hdet3 hSL
  have hA : Differentiable ℝ A := hSL.differentiable
  have hmain := supercritical_hopf_weakly_nonlinear_theorem hkt1 hkt2 hgt1 hgt3 hωc hFc
    hm hadj hY1 hN_ne hX0 hX2 halpha hbeta hχ hA x3 y3 θ3 hx3u hy3u hθ3u
    hx3τ hx3T hy3τ hy3T hθ3τ hθ3T hx3_cont hy3_cont hθ3_cont
    hdx3τ_cont hdy3τ_cont hdθ3τ_cont hx3_0 hy3_0 hθ3_0 hper hbc3 hbal3
  rcases hmain with ⟨⟨h1_c, _, h1_bal⟩, ⟨h2_c, _, _, _, h2_bal⟩, _, _, hlim⟩
  exact ⟨x3, y3, θ3, h1_c, h2_c, fun τ T ↦ ⟨hx3_0 τ T, hy3_0 τ T, hθ3_0 τ T⟩,
    h1_bal, h2_bal, hbal3, hbc3, hlim.1, hlim.2⟩

end Papers.arxiv_2605_14702
