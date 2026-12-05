module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shauvik Biswas, "Can wormholes have
   vanishing Love numbers?", arXiv:2605.03025 (v2), https://arxiv.org/abs/2605.03025v2, DOI:
   https://doi.org/10.1103/z8hm-fvx3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
public import PaperLib.Geometry.PseudoRiemannian.CovariantDalembertian
public import Papers.arxiv_2605_03025.DadhichWormhole
public import Papers.arxiv_2605_03025.SpacetimeGeometry

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Papers.arxiv_2605_03025.WormholeCurvature
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame

/-!
# Scalar Wave Equation and O(p) Master Reduction

Formalizes the first part of Appendix B (`\label{app-B}`, `main.tex:420–453`) of Shauvik Biswas,
*"Can wormholes have vanishing Love numbers?"*, `arXiv:2605.03025v2`:

- Angular Laplacian identities (`sphericalHarmonic_laplacian_ode`,
  `sphericalHarmonicRe_laplacian_ode`, `sphericalHarmonicIm_laplacian_ode`) on `(0, π) × ℝ`,
  respecting the `(φ, θ)` argument order of `SphericalHarmonic.sphericalHarmonic`.
- Exact covariant d'Alembertian mode separation (`dalembertianScalar_wormholeMetric_mode`) for
  separable real/imaginary scalar modes `scalarModeRe`/`scalarModeIm` on `wormholeMetric`, plus
  `erratum_scalar_master_f_factor` exhibiting the missing `-g_{tt} = f(r)` factor multiplying
  `l(l + 1)` in `\label{scalar-maste equation}` (`main.tex:430–434`).
- `O(p)` static expansion on `dadhichMetric M p` (`hasDerivAt_scalarMaster_dadhich_zero`,
  `order_one_eq_scalarSourceSs_of_scalarMaster`) and leading-order `l = 2` mode `chi0Mode`.

All theorems are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_03025

open Bundle CovariantDerivative Filter Set TopologicalSpace TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. Spherical Harmonic Angular Laplacian Identities (`main.tex:425–430`) -/

private lemma contDiff_polynomial_eval (p : Polynomial ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ p.eval x) := by
  rw [show (fun x : ℝ ↦ p.eval x) =
      fun x ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i from
    funext fun x ↦ Polynomial.eval_eq_sum_range (p := p) x]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private lemma c2_hasDeriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    (∀ᶠ t in 𝓝 x, HasDerivAt f (deriv f t) t) ∧
      HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ⟨((hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun _t ht ↦
      (ht.differentiableAt (by norm_num)).hasDerivAt,
    ((hf.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
      (by norm_num)).hasDerivAt⟩


private lemma deriv_const_mul_nhds {c : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (h1 : ∀ᶠ t in 𝓝 x, HasDerivAt f (deriv f t) t)
    (h2 : HasDerivAt (deriv f) (deriv (deriv f) x) x) :
    deriv (fun t ↦ c * f t) x = c * deriv f x ∧
      deriv (deriv (fun t ↦ c * f t)) x = c * deriv (deriv f) x := by
  have hev : deriv (fun t ↦ c * f t) =ᶠ[𝓝 x] fun t ↦ c * deriv f t :=
    h1.mono fun _ ht ↦ (ht.const_mul c).deriv
  exact ⟨hev.self_of_nhds, by rw [hev.deriv_eq]; exact (h2.const_mul c).deriv⟩


private lemma sin_sq_mul_nat_mul_pow_sub_one (j : ℕ) (s : ℝ) :
    s ^ 2 * ((j : ℝ) * s ^ (j - 1)) = (j : ℝ) * s ^ (j + 1) := by
  cases j with | zero => simp | succ n => simp only [Nat.add_one_sub_one]; ring

private lemma hasDerivAt_assocLegendre_poly_prod (l k : ℕ) (t : ℝ) :
    let Q := Polynomial.derivative^[k] (Polynomial.legendre l)
    HasDerivAt (fun u ↦ Real.sin u ^ k * Q.eval (Real.cos u))
      ((k : ℝ) * Real.sin t ^ (k - 1) * Real.cos t * Q.eval (Real.cos t) -
        Real.sin t ^ (k + 1) * (Polynomial.derivative Q).eval (Real.cos t)) t := by
  intro Q
  refine (((Real.hasDerivAt_sin t).pow k).fun_mul
    ((Q.hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t))).congr_deriv ?_
  dsimp only [Function.comp_def, Pi.pow_apply]; rw [pow_succ]; ring

private lemma assocLegendre_cos_contDiffAt (l : ℕ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ContDiffAt ℝ 2 (fun s ↦ Real.assocLegendre l m (Real.cos s)) θ := by
  set C : ℝ := if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
    else ((l - m.natAbs).factorial : ℝ) / ((l + m.natAbs).factorial : ℝ)
  have hev : (fun s ↦ Real.assocLegendre l m (Real.cos s)) =ᶠ[𝓝 θ]
      fun s ↦ C * (Real.sin s ^ m.natAbs *
        (Polynomial.derivative^[m.natAbs] (Polynomial.legendre l)).eval (Real.cos s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs
    rw [Real.assocLegendre_cos l m ⟨hs.1.le, hs.2.le⟩]; simp only [C]; ring
  have hcd : ContDiff ℝ ∞ (fun s ↦ C * (Real.sin s ^ m.natAbs *
      (Polynomial.derivative^[m.natAbs] (Polynomial.legendre l)).eval (Real.cos s))) :=
    contDiff_const.mul ((Real.contDiff_sin.pow m.natAbs).mul
      ((contDiff_polynomial_eval _).comp Real.contDiff_cos))
  exact (hcd.contDiffAt.of_le (by norm_num)).congr_of_eventuallyEq hev

private lemma assocLegendre_poly_prod_ode (l k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    let F : ℝ → ℝ :=
      fun t ↦ Real.sin t ^ k * (Polynomial.derivative^[k] (Polynomial.legendre l)).eval (Real.cos t)
    deriv (deriv F) θ + (Real.cos θ / Real.sin θ) * deriv F θ +
      ((l : ℝ) * ((l : ℝ) + 1) - (k : ℝ) ^ 2 / Real.sin θ ^ 2) * F θ = 0 := by
  intro F
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsc : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  cases k with
  | zero =>
    set Q := Polynomial.legendre l
    set Q1 := Polynomial.derivative Q
    set Q2 := Polynomial.derivative Q1
    have hF1 : ∀ t, HasDerivAt F (-Real.sin t * Q1.eval (Real.cos t)) t := fun t ↦ by
      refine ((hasDerivAt_assocLegendre_poly_prod l 0 t).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by simp [F])).congr_deriv ?_
      simp [Q1, Q]
    have hF2 : HasDerivAt (deriv F)
        (-Real.cos θ * Q1.eval (Real.cos θ) + Real.sin θ ^ 2 * Q2.eval (Real.cos θ)) θ := by
      rw [show deriv F =
        fun t ↦ -Real.sin t * Q1.eval (Real.cos t) from funext fun t ↦ (hF1 t).deriv]
      refine ((Real.hasDerivAt_sin θ).neg.fun_mul
        ((Q1.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ))).congr_deriv ?_
      dsimp only [Function.comp_def, Pi.neg_apply]; ring
    have hode := Polynomial.iterate_derivative_legendre_eval_ode l 0 (Real.cos θ)
    rw [show Polynomial.derivative^[0 + 2] (Polynomial.legendre l) = Q2 by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; rfl,
      show Polynomial.derivative^[0 + 1] (Polynomial.legendre l) = Q1 by
        rw [Function.iterate_succ_apply']; rfl,
      show Polynomial.derivative^[0] (Polynomial.legendre l) = Q from rfl, hsc] at hode
    simp only [Nat.cast_zero, zero_add, mul_one, sub_zero] at hode
    rw [hF2.deriv, (hF1 θ).deriv, show F θ = Q.eval (Real.cos θ) by simp [F, Q]]
    simp only [Nat.cast_zero, zero_pow two_ne_zero, zero_div, sub_zero]
    rw [show Real.cos θ / Real.sin θ * (-Real.sin θ * Q1.eval (Real.cos θ)) =
      -(Real.cos θ * Q1.eval (Real.cos θ)) by field_simp [hsin_pos.ne']]
    linear_combination hode
  | succ j =>
    set Q := Polynomial.derivative^[j + 1] (Polynomial.legendre l)
    set Q1 := Polynomial.derivative Q
    set Q2 := Polynomial.derivative Q1
    have hF1 : ∀ t, HasDerivAt F ((j + 1 : ℝ) * (Real.sin t ^ j * Real.cos t) *
        Q.eval (Real.cos t) - Real.sin t ^ (j + 2) * Q1.eval (Real.cos t)) t := fun t ↦ by
      refine (hasDerivAt_assocLegendre_poly_prod l (j + 1) t).congr_deriv ?_
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_one_sub_one, Q1, Q]; ring
    have ha := ((((Real.hasDerivAt_sin θ).pow j).fun_mul (Real.hasDerivAt_cos θ)).const_mul
      (j + 1 : ℝ)).fun_mul ((Q.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ))
    have hb := ((Real.hasDerivAt_sin θ).pow (j + 2)).fun_mul
      ((Q1.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ))
    have hF2 : HasDerivAt (deriv F)
        (((j + 1 : ℝ) * (j * Real.sin θ ^ (j - 1) * Real.cos θ * Real.cos θ +
            Real.sin θ ^ j * -Real.sin θ) * Q.eval (Real.cos θ) +
          (j + 1 : ℝ) * (Real.sin θ ^ j * Real.cos θ) *
            (Q.derivative.eval (Real.cos θ) * -Real.sin θ)) -
         (↑(j + 2) * Real.sin θ ^ (j + 2 - 1) * Real.cos θ * Q1.eval (Real.cos θ) +
            Real.sin θ ^ (j + 2) * (Q1.derivative.eval (Real.cos θ) * -Real.sin θ))) θ := by
      rw [show deriv F = fun t ↦ (j + 1 : ℝ) * (Real.sin t ^ j * Real.cos t) *
          Q.eval (Real.cos t) - Real.sin t ^ (j + 2) * Q1.eval (Real.cos t) from
        funext fun t ↦ (hF1 t).deriv]
      exact ha.fun_sub hb
    have hode := Polynomial.iterate_derivative_legendre_eval_ode l (j + 1) (Real.cos θ)
    rw [show Polynomial.derivative^[j + 1 + 2] (Polynomial.legendre l) = Q2 by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'],
      show Polynomial.derivative^[j + 1 + 1] (Polynomial.legendre l) = Q1 by
        rw [Function.iterate_succ_apply'], hsc] at hode
    rw [hF2.deriv, (hF1 θ).deriv, show F θ = Real.sin θ ^ (j + 1) * Q.eval (Real.cos θ) from rfl]
    field_simp [hsin_pos.ne']
    have hs1 : Real.sin θ ^ (j + 1) = Real.sin θ * Real.sin θ ^ j := by rw [pow_succ]; ring
    have hs2 : Real.sin θ ^ (j + 2) = Real.sin θ ^ 2 * Real.sin θ ^ j := by rw [pow_add]; ring
    have hs3 : Real.sin θ ^ (j + 3) = Real.sin θ ^ 3 * Real.sin θ ^ j := by rw [pow_add]; ring
    have hmul := sin_sq_mul_nat_mul_pow_sub_one j (Real.sin θ)
    have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
    have hA : (j + 1 : ℝ) * (Real.sin θ ^ 2 * ((j : ℝ) * Real.sin θ ^ (j - 1)) *
        Real.cos θ * Real.cos θ) = (j + 1 : ℝ) * (j : ℝ) * (Real.sin θ * Real.sin θ ^ j) *
          (1 - Real.sin θ ^ 2) := by
      rw [show Real.sin θ ^ 2 * ((j : ℝ) * Real.sin θ ^ (j - 1)) * Real.cos θ * Real.cos θ =
          (Real.sin θ ^ 2 * ((j : ℝ) * Real.sin θ ^ (j - 1))) * Real.cos θ ^ 2 by ring,
        hmul, hs1, hcos2]; ring
    have hq1 : Polynomial.derivative Q = Q1 := rfl
    rw [show j + 2 - 1 = j + 1 by omega, hq1]
    push_cast at hode ⊢
    have hB : Real.sin θ ^ 2 * Real.sin θ ^ (j + 1) = Real.sin θ ^ 3 * Real.sin θ ^ j := by
      rw [hs1]; ring
    linear_combination Real.sin θ ^ 3 * Real.sin θ ^ j * hode + Q.eval (Real.cos θ) * hA +
      ((j + 1 : ℝ) * Real.sin θ ^ (j + 1) * Q.eval (Real.cos θ)) * hcos2 +
      ((j + 1 : ℝ) * Real.sin θ ^ 3 * Q.eval (Real.cos θ) * hs1) -
      (2 * ((j : ℝ) + 2) * Real.sin θ * Real.cos θ * Q1.eval (Real.cos θ) * hs2) +
      (Real.sin θ ^ 2 * Q2.eval (Real.cos θ) * hs3) -
      ((j + 1 : ℝ) * Real.sin θ ^ 2 * Real.cos θ ^ 2 * Q.eval (Real.cos θ) * hs1) +
      (Real.sin θ * Real.cos θ * Q1.eval (Real.cos θ) * hs2) -
      ((l : ℝ) * ((l : ℝ) + 1) * Real.sin θ ^ 2 - ((j : ℝ) + 1) ^ 2) *
        Q.eval (Real.cos θ) * hs1 -
      ((j : ℝ) + 2) * Real.cos θ * Q1.eval (Real.cos θ) * hB

private lemma assocLegendre_cos_ode (l : ℕ) (m : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    deriv (deriv (fun t ↦ Real.assocLegendre l m (Real.cos t))) θ +
      (Real.cos θ / Real.sin θ) * deriv (fun t ↦ Real.assocLegendre l m (Real.cos t)) θ +
      ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) ^ 2 / Real.sin θ ^ 2) *
        Real.assocLegendre l m (Real.cos θ) = 0 := by
  set k := m.natAbs
  set C : ℝ := if 0 ≤ m then (-1 : ℝ) ^ k else ((l - k).factorial : ℝ) / ((l + k).factorial : ℝ)
  set F : ℝ → ℝ :=
    fun t ↦ Real.sin t ^ k * (Polynomial.derivative^[k] (Polynomial.legendre l)).eval (Real.cos t)
  have hev : (fun t ↦ Real.assocLegendre l m (Real.cos t)) =ᶠ[𝓝 θ] fun t ↦ C * F t := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    rw [Real.assocLegendre_cos l m ⟨ht.1.le, ht.2.le⟩]; simp only [C, F, k, mul_assoc]
  have hF_cd : ContDiffAt ℝ 2 F θ :=
    (((Real.contDiff_sin.pow k).mul ((contDiff_polynomial_eval _).comp
      Real.contDiff_cos)).contDiffAt.of_le (by norm_num))
  obtain ⟨hl1, hl2⟩ := c2_hasDeriv hF_cd
  obtain ⟨hc_d1, hc_d2⟩ := deriv_const_mul_nhds hl1 hl2 (c := C)
  rw [hev.deriv_eq, hev.deriv.deriv_eq, hc_d2, hc_d1,
    show Real.assocLegendre l m (Real.cos θ) = C * F θ from hev.self_of_nhds,
    show (m : ℝ) ^ 2 = (k : ℝ) ^ 2 by simp [k]]
  linear_combination C * assocLegendre_poly_prod_ode l k hθ

private lemma assocLegendre_scaled_laplacian (l : ℕ) (m : ℤ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (c : ℝ) (f : ℝ → ℝ)
    (hf : ∀ s, f s = c * Real.assocLegendre l m (Real.cos s)) :
    deriv (deriv f) θ + (Real.cos θ / Real.sin θ) * deriv f θ +
      ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) ^ 2 / Real.sin θ ^ 2) * f θ = 0 := by
  obtain ⟨hl1, hl2⟩ := c2_hasDeriv (assocLegendre_cos_contDiffAt l m hθ)
  obtain ⟨hd1, hd2⟩ := deriv_const_mul_nhds hl1 hl2 (c := c)
  rw [hf θ, show f = fun s ↦ c * Real.assocLegendre l m (Real.cos s) from funext hf, hd2, hd1]
  linear_combination c * assocLegendre_cos_ode l m hθ

/-- Real spherical harmonic angular Laplacian eigenvalue equation on `(0, π) × ℝ`, taking
azimuthal angle `φ` first and polar colatitude `θ ∈ (0, π)` second. -/
theorem sphericalHarmonicRe_laplacian_ode (l : ℕ) (m : ℤ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    deriv (fun t ↦ deriv (fun s ↦ SphericalHarmonic.sphericalHarmonicRe l m φ s) t) θ +
        (Real.cos θ / Real.sin θ) *
          deriv (fun s ↦ SphericalHarmonic.sphericalHarmonicRe l m φ s) θ +
        (1 / Real.sin θ ^ 2) *
          deriv (fun α ↦ deriv (fun β ↦ SphericalHarmonic.sphericalHarmonicRe l m β θ) α) φ +
        (l : ℝ) * ((l : ℝ) + 1) * SphericalHarmonic.sphericalHarmonicRe l m φ θ = 0 := by
  have hd2_phi :
      deriv (fun α ↦ deriv (fun β ↦ SphericalHarmonic.sphericalHarmonicRe l m β θ) α) φ =
        -((m : ℝ) ^ 2) * SphericalHarmonic.sphericalHarmonicRe l m φ θ := by
    rw [show (fun α ↦ deriv (fun β ↦ SphericalHarmonic.sphericalHarmonicRe l m β θ) α) =
        fun α ↦ -(m : ℝ) * SphericalHarmonic.sphericalHarmonicIm l m α θ from funext fun α ↦
      (SphericalHarmonic.hasDerivAt_sphericalHarmonicRe_theta l m α θ).deriv,
      ((SphericalHarmonic.hasDerivAt_sphericalHarmonicIm_theta l m φ θ).const_mul
        (-(m : ℝ))).deriv]
    ring
  rw [hd2_phi]
  linear_combination assocLegendre_scaled_laplacian l m hθ
    (SphericalHarmonic.normFactor l m * Real.cos ((m : ℝ) * φ))
    (fun s ↦ SphericalHarmonic.sphericalHarmonicRe l m φ s)
    (fun s ↦ by rw [SphericalHarmonic.sphericalHarmonicRe_eq]; ring)

/-- Imaginary spherical harmonic angular Laplacian eigenvalue equation on `(0, π) × ℝ`, taking
azimuthal angle `φ` first and polar colatitude `θ ∈ (0, π)` second. -/
theorem sphericalHarmonicIm_laplacian_ode (l : ℕ) (m : ℤ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    deriv (fun t ↦ deriv (fun s ↦ SphericalHarmonic.sphericalHarmonicIm l m φ s) t) θ +
        (Real.cos θ / Real.sin θ) *
          deriv (fun s ↦ SphericalHarmonic.sphericalHarmonicIm l m φ s) θ +
        (1 / Real.sin θ ^ 2) *
          deriv (fun α ↦ deriv (fun β ↦ SphericalHarmonic.sphericalHarmonicIm l m β θ) α) φ +
        (l : ℝ) * ((l : ℝ) + 1) * SphericalHarmonic.sphericalHarmonicIm l m φ θ = 0 := by
  have hd2_phi :
      deriv (fun α ↦ deriv (fun β ↦ SphericalHarmonic.sphericalHarmonicIm l m β θ) α) φ =
        -((m : ℝ) ^ 2) * SphericalHarmonic.sphericalHarmonicIm l m φ θ := by
    rw [show (fun α ↦ deriv (fun β ↦ SphericalHarmonic.sphericalHarmonicIm l m β θ) α) =
        fun α ↦ (m : ℝ) * SphericalHarmonic.sphericalHarmonicRe l m α θ from funext fun α ↦
      (SphericalHarmonic.hasDerivAt_sphericalHarmonicIm_theta l m α θ).deriv,
      ((SphericalHarmonic.hasDerivAt_sphericalHarmonicRe_theta l m φ θ).const_mul (m : ℝ)).deriv]
    ring
  rw [hd2_phi]
  linear_combination assocLegendre_scaled_laplacian l m hθ
    (SphericalHarmonic.normFactor l m * Real.sin ((m : ℝ) * φ))
    (fun s ↦ SphericalHarmonic.sphericalHarmonicIm l m φ s)
    (fun s ↦ by rw [SphericalHarmonic.sphericalHarmonicIm_eq]; ring)

/-- Complex spherical harmonic angular Laplacian eigenvalue equation on `(0, π) × ℝ`, taking
azimuthal angle `φ` first and polar colatitude `θ ∈ (0, π)` second (`\label{Scalar-decomposition}`,
`main.tex:427–430`). -/
theorem sphericalHarmonic_laplacian_ode (l : ℕ) (m : ℤ) (_hm1 : -(l : ℤ) ≤ m) (_hm2 : m ≤ l)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    deriv (fun t ↦ deriv (fun s ↦ SphericalHarmonic.sphericalHarmonic l m φ s) t) θ +
        ((Real.cos θ / Real.sin θ : ℝ) : ℂ) *
          deriv (fun s ↦ SphericalHarmonic.sphericalHarmonic l m φ s) θ +
        ((1 / Real.sin θ ^ 2 : ℝ) : ℂ) *
          deriv (fun α ↦ deriv (fun β ↦ SphericalHarmonic.sphericalHarmonic l m β θ) α) φ +
        ((l : ℂ) * ((l : ℂ) + 1)) * SphericalHarmonic.sphericalHarmonic l m φ θ = 0 := by
  set c : ℂ := ((SphericalHarmonic.normFactor l m : ℝ) : ℂ) * Complex.exp (Complex.I * m * φ)
  have hfun : (fun s ↦ SphericalHarmonic.sphericalHarmonic l m φ s) =
      fun s ↦ c * ((Real.assocLegendre l m (Real.cos s) : ℝ) : ℂ) :=
    funext fun s ↦ by rw [SphericalHarmonic.sphericalHarmonic_def]; dsimp [c]; push_cast; ring
  obtain ⟨hl1, hl2⟩ := c2_hasDeriv (assocLegendre_cos_contDiffAt l m hθ)
  have hC : ∀ {a : ℝ → ℝ} {a' t : ℝ}, HasDerivAt a a' t →
      HasDerivAt (fun s ↦ c * (a s : ℂ)) (c * (a' : ℂ)) t := fun ha ↦
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ ha).congr_deriv (by simp)).const_mul c
  have hd1 : deriv (fun s ↦ SphericalHarmonic.sphericalHarmonic l m φ s) θ =
      c * ((deriv (fun s ↦ Real.assocLegendre l m (Real.cos s)) θ : ℝ) : ℂ) := by
    rw [hfun]; exact (hC hl1.self_of_nhds).deriv
  have hd2 : deriv (fun t ↦ deriv (fun s ↦ SphericalHarmonic.sphericalHarmonic l m φ s) t) θ =
      c * ((deriv (deriv (fun s ↦ Real.assocLegendre l m (Real.cos s))) θ : ℝ) : ℂ) := by
    have hev : (fun t ↦ deriv (fun s ↦ SphericalHarmonic.sphericalHarmonic l m φ s) t) =ᶠ[𝓝 θ]
        fun t ↦ c * ((deriv (fun s ↦ Real.assocLegendre l m (Real.cos s)) t : ℝ) : ℂ) :=
      hl1.mono fun t ht ↦ by rw [hfun]; exact (hC ht).deriv
    rw [hev.deriv_eq]; exact (hC hl2).deriv
  have hd2_phi :
      deriv (fun α ↦ deriv (fun β ↦ SphericalHarmonic.sphericalHarmonic l m β θ) α) φ =
        -((m : ℂ) ^ 2) * SphericalHarmonic.sphericalHarmonic l m φ θ := by
    rw [show (fun α ↦ deriv (fun β ↦ SphericalHarmonic.sphericalHarmonic l m β θ) α) =
        fun α ↦ Complex.I * (m : ℂ) * SphericalHarmonic.sphericalHarmonic l m α θ from
      funext fun α ↦ (SphericalHarmonic.hasDerivAt_sphericalHarmonic_theta l m α θ).deriv,
      ((SphericalHarmonic.hasDerivAt_sphericalHarmonic_theta l m φ θ).const_mul
        (Complex.I * (m : ℂ))).deriv]
    ring_nf; simp [Complex.I_sq]
  have hodeR := assocLegendre_cos_ode l m hθ
  rw [show (m : ℝ) ^ 2 / Real.sin θ ^ 2 = (1 / Real.sin θ ^ 2) * (m : ℝ) ^ 2 by ring] at hodeR
  have hode := congrArg (fun x : ℝ ↦ (x : ℂ)) hodeR
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_one, Complex.ofReal_zero] at hode
  rw [hd2, hd1, hd2_phi, congrFun hfun θ]
  linear_combination c * hode

/-! ### 2. Covariant d'Alembertian and Radial Master Equation (`main.tex:422–434`) -/

/-- Separable real scalar perturbation mode
`Φ(t, r, θ, φ) = cos(ω t) χ(r) Re(Y_{lm}(θ, φ))` on `E4` (`\label{Scalar-decomposition}`,
`main.tex:427`). -/
def scalarModeRe (l : ℕ) (m : ℤ) (freq : ℝ) (χ : ℝ → ℝ) (x : E4) : ℝ :=
  Real.cos (freq * x 0) * χ (x 1) * SphericalHarmonic.sphericalHarmonicRe l m (x 3) (x 2)

theorem scalarModeRe_def (l : ℕ) (m : ℤ) (freq : ℝ) (χ : ℝ → ℝ) (x : E4) :
    scalarModeRe l m freq χ x =
      Real.cos (freq * x 0) * χ (x 1) * SphericalHarmonic.sphericalHarmonicRe l m (x 3) (x 2) := by
  rfl

/-- Separable imaginary scalar perturbation mode
`Φ(t, r, θ, φ) = sin(ω t) χ(r) Im(Y_{lm}(θ, φ))` on `E4` (`\label{Scalar-decomposition}`,
`main.tex:427`). -/
def scalarModeIm (l : ℕ) (m : ℤ) (freq : ℝ) (χ : ℝ → ℝ) (x : E4) : ℝ :=
  Real.sin (freq * x 0) * χ (x 1) * SphericalHarmonic.sphericalHarmonicIm l m (x 3) (x 2)

theorem scalarModeIm_def (l : ℕ) (m : ℤ) (freq : ℝ) (χ : ℝ → ℝ) (x : E4) :
    scalarModeIm l m freq χ x =
      Real.sin (freq * x 0) * χ (x 1) * SphericalHarmonic.sphericalHarmonicIm l m (x 3) (x 2) := by
  rfl

private def sepProd4 (a b c d : ℝ → ℝ) (x : E4) : ℝ := a (x 0) * b (x 1) * c (x 2) * d (x 3)

private lemma coord_contDiffAt_e4 (k : Fin 4) (x : E4) : ContDiffAt ℝ ∞ (fun z : E4 ↦ z k) x := by
  rw [show (fun z : E4 ↦ z k) = coordCLM k from funext fun z ↦ (coordCLM_apply k z).symm]
  exact (coordCLM k).contDiff.contDiffAt

private lemma hasFDerivAt_coord_e4 (k : Fin 4) (x : E4) :
    HasFDerivAt (fun z : E4 ↦ z k) (coordCLM k) x := by
  rw [show (fun z : E4 ↦ z k) = coordCLM k from funext fun z ↦ (coordCLM_apply k z).symm]
  exact (coordCLM k).hasFDerivAt

private lemma contDiffAt_sepProd4 {a b c d : ℝ → ℝ} {x : E4}
    (ha : ContDiffAt ℝ 2 a (x 0)) (hb : ContDiffAt ℝ 2 b (x 1))
    (hc : ContDiffAt ℝ 2 c (x 2)) (hd : ContDiffAt ℝ 2 d (x 3)) :
    ContDiffAt ℝ 2 (sepProd4 a b c d) x :=
  (((ha.comp x ((coord_contDiffAt_e4 0 x).of_le (by norm_num))).mul
    (hb.comp x ((coord_contDiffAt_e4 1 x).of_le (by norm_num)))).mul
    (hc.comp x ((coord_contDiffAt_e4 2 x).of_le (by norm_num)))).mul
    (hd.comp x ((coord_contDiffAt_e4 3 x).of_le (by norm_num)))

private lemma fderiv_sepProd4_apply {a b c d : ℝ → ℝ} {a' b' c' d' : ℝ} {x : E4}
    (ha : HasDerivAt a a' (x 0)) (hb : HasDerivAt b b' (x 1))
    (hc : HasDerivAt c c' (x 2)) (hd : HasDerivAt d d' (x 3)) (q : Fin 4) :
    fderiv ℝ (sepProd4 a b c d) x (e4Basis q) =
      if q = 0 then a' * b (x 1) * c (x 2) * d (x 3)
      else if q = 1 then a (x 0) * b' * c (x 2) * d (x 3)
      else if q = 2 then a (x 0) * b (x 1) * c' * d (x 3)
      else a (x 0) * b (x 1) * c (x 2) * d' := by
  have mkC : ∀ {u : ℝ → ℝ} {u' : ℝ} (k : Fin 4), HasDerivAt u u' (x k) →
      HasFDerivAt (fun z : E4 ↦ u (z k)) (u' • coordCLM k) x := fun k hu ↦
    (hu.hasFDerivAt.comp x (hasFDerivAt_coord_e4 k x)).congr_fderiv (by ext v; simp; ring)
  have htot := (((mkC 0 ha).mul (mkC 1 hb)).mul (mkC 2 hc)).mul (mkC 3 hd)
  have hsep : sepProd4 a b c d =
      (((fun z ↦ a (z 0)) * (fun z ↦ b (z 1))) * (fun z ↦ c (z 2))) * (fun z ↦ d (z 3)) := rfl
  rw [hsep, htot.fderiv]
  fin_cases q <;> simp [add_apply, smul_apply, coordCLM_apply, e4Basis_apply] <;> ring

private lemma fderiv_sepProd4_diag2 {a b c d : ℝ → ℝ} {x : E4}
    (ha : ContDiffAt ℝ 2 a (x 0)) (hb : ContDiffAt ℝ 2 b (x 1))
    (hc : ContDiffAt ℝ 2 c (x 2)) (hd : ContDiffAt ℝ 2 d (x 3)) (q : Fin 4) :
    fderiv ℝ (fun z ↦ fderiv ℝ (sepProd4 a b c d) z (e4Basis q)) x (e4Basis q) =
      if q = 0 then deriv (deriv a) (x 0) * b (x 1) * c (x 2) * d (x 3)
      else if q = 1 then a (x 0) * deriv (deriv b) (x 1) * c (x 2) * d (x 3)
      else if q = 2 then a (x 0) * b (x 1) * deriv (deriv c) (x 2) * d (x 3)
      else a (x 0) * b (x 1) * c (x 2) * deriv (deriv d) (x 3) := by
  have hev_f : (fun z : E4 ↦ fderiv ℝ (sepProd4 a b c d) z (e4Basis q)) =ᶠ[𝓝 x]
      if q = 0 then sepProd4 (deriv a) b c d else if q = 1 then sepProd4 a (deriv b) c d
      else if q = 2 then sepProd4 a b (deriv c) d else sepProd4 a b c (deriv d) := by
    filter_upwards [(coord_contDiffAt_e4 0 x).continuousAt.eventually (c2_hasDeriv ha).1,
      (coord_contDiffAt_e4 1 x).continuousAt.eventually (c2_hasDeriv hb).1,
      (coord_contDiffAt_e4 2 x).continuousAt.eventually (c2_hasDeriv hc).1,
      (coord_contDiffAt_e4 3 x).continuousAt.eventually (c2_hasDeriv hd).1] with z hza hzb hzc hzd
    have hf := fderiv_sepProd4_apply hza hzb hzc hzd q
    fin_cases q <;> exact hf
  rw [hev_f.fderiv_eq]
  fin_cases q
  · exact fderiv_sepProd4_apply (c2_hasDeriv ha).2 (c2_hasDeriv hb).1.self_of_nhds
      (c2_hasDeriv hc).1.self_of_nhds (c2_hasDeriv hd).1.self_of_nhds 0
  · exact fderiv_sepProd4_apply (c2_hasDeriv ha).1.self_of_nhds (c2_hasDeriv hb).2
      (c2_hasDeriv hc).1.self_of_nhds (c2_hasDeriv hd).1.self_of_nhds 1
  · exact fderiv_sepProd4_apply (c2_hasDeriv ha).1.self_of_nhds (c2_hasDeriv hb).1.self_of_nhds
      (c2_hasDeriv hc).2 (c2_hasDeriv hd).1.self_of_nhds 2
  · exact fderiv_sepProd4_apply (c2_hasDeriv ha).1.self_of_nhds (c2_hasDeriv hb).1.self_of_nhds
      (c2_hasDeriv hc).1.self_of_nhds (c2_hasDeriv hd).2 3

private lemma wormholeMetric_localFrame_christoffelSymbol (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) (i j k : Fin 4) :
    let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
    let G := wormholeMetric U f g hf hg hreg
    christoffelSymbol I4 e4Basis e G.leviCivitaConnection i j k x =
      wormholeGamma (f (x.1 1)) (g (x.1 1)) (deriv f (x.1 1)) (deriv g (x.1 1))
        (x.1 1) (x.1 2) i j k := by
  intro e G
  have hev := opens_e4_chartMetric_eventuallyEq U (wormholeBilin f g) G
    (wormholeMetric_apply U f g hf hg hreg) x
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  have hjetf : HasDerivAt f (deriv f (x.1 1)) (x.1 1) :=
    ((hf x.1 x.2).differentiableAt (by simp)).hasDerivAt
  have hjetg : HasDerivAt g (deriv g (x.1 1)) (x.1 1) :=
    ((hg x.1 x.2).differentiableAt (by simp)).hasDerivAt
  have hder : ∀ q u v, fderiv ℝ (fun z ↦ G.chartMetric x z (e4Basis u) (e4Basis v))
      (extChartAt I4 x x) (e4Basis q) =
      wormholeJetD1 (g (x.1 1)) (deriv f (x.1 1)) (deriv g (x.1 1)) (x.1 1) (x.1 2) q u v :=
    fun q u v ↦ by
      have hev_m : (fun z ↦ G.chartMetric x z (e4Basis u) (e4Basis v)) =ᶠ[𝓝 x.1]
          fun z ↦ wormholeBilin f g z (e4Basis u) (e4Basis v) :=
        hev.mono fun z hz ↦ by simp only [hz]
      rw [opens_extChartAt_apply, hev_m.fderiv_eq]
      exact fderiv_wormholeBilin_eq_wormholeJetD1 hjetf hjetg hr.2.2.2 q u v
  rw [G.isLeviCivitaConnection_leviCivitaConnection.christoffelSymbol_eq_christoffelOfJet
      e4Basis (mem_extChartAt_source x) (by simp) i j k,
    show G.chartMetric x (extChartAt I4 x x) = wormholeBilin f g x.1 from
      (opens_extChartAt_apply U x x).symm ▸ hev.self_of_nhds,
    wormholeBilin_toMatrix f g x.1,
    show (fun q u v ↦ fderiv ℝ (fun z ↦ G.chartMetric x z (e4Basis u) (e4Basis v))
        (extChartAt I4 x x) (e4Basis q)) = _ from
      funext fun q ↦ funext fun u ↦ funext fun v ↦ hder q u v]
  exact christoffelOfJet_wormhole hr.2.2.1 hr.2.2.2 hr.1 hr.2.1 i j k

private lemma opens_e4_dalembertianScalar_eq (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) {ψ : E4 → ℝ} (hψ : ∀ y ∈ U, ContDiffAt ℝ 2 ψ y)
    (x : U) :
    let G := wormholeMetric U f g hf hg hreg
    let r := (x : E4) 1; let θ := (x : E4) 2
    let dCoeff : Fin 4 → ℝ := ![-f r, (g r)⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2]
    G.dalembertianScalar G.leviCivitaConnection (fun y : U ↦ ψ y.1) x =
      ∑ i : Fin 4, (dCoeff i)⁻¹ *
        (fderiv ℝ (fun z ↦ fderiv ℝ ψ z (e4Basis i)) x.1 (e4Basis i) -
          ∑ k : Fin 4,
            wormholeGamma (f r) (g r) (deriv f r) (deriv g r) r θ i i k *
              fderiv ℝ ψ x.1 (e4Basis k)) := by
  intro G r θ dCoeff
  let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
  have hbase : ∀ y : U, y ∈ e.baseSet := fun y ↦ by
    simp [e, TangentBundle.trivializationAt_baseSet, Opens.chartAt_eq]
  let B := e.basisAt e4Basis (hbase x)
  let d : Fin 4 → TangentSpace I4 x := fun i ↦ (dCoeff i)⁻¹ • B i
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  have hd : ∀ i j : Fin 4, (G x) (B i) (d j) = if i = j then 1 else 0 := fun i j ↦ by
    change G x (B i) ((dCoeff j)⁻¹ • B j) = _
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, wormholeMetric_apply,
      tangentSpaceOpenEquiv_basisAt_e4Basis, tangentSpaceOpenEquiv_basisAt_e4Basis,
      wormholeBilin_apply]
    dsimp only [r, θ, dCoeff]; fin_cases i <;> fin_cases j <;> simp <;>
      field_simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  have hcm : ContMDiff I4 𝓘(ℝ, ℝ) 2 (fun y : U ↦ ψ y.1) := fun y ↦
    (hψ y.1 y.2).contMDiffAt.comp y contMDiff_subtype_val.contMDiffAt
  rw [G.dalembertianScalar_eq_sum_of_dual G.leviCivitaConnection hcm x B d hd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [G.leviCivitaConnection.hessianBilin_comm G.isLeviCivitaConnection_leviCivitaConnection.torsion
    hcm x (B i) (d i)]
  let V : (y : U) → TangentSpace I4 y := e.localFrame e4Basis i
  have hV : ContMDiff I4 I4.tangent ∞ (T% V) := fun y ↦
    ((e.contMDiffOn_localFrame_baseSet ∞ e4Basis i) y (hbase y)).contMDiffAt
      (e.open_baseSet.mem_nhds (hbase y))
  have hBx : V x = B i := e.localFrame_apply_of_mem_baseSet e4Basis (hbase x)
  rw [← hBx, G.leviCivitaConnection.hessianBilin_apply_eq hcm x (d i) hV]
  have hdU : ∀ y : U, HasMFDerivAt I4 I4 (Subtype.val : U → E4) y
      ((tangentSpaceOpenEquiv (I := I4) y).toContinuousLinearMap) := fun y ↦ by
    rw [← mfderiv_subtype_val (I := I4) (U := U) y]
    exact (contMDiff_subtype_val.mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hmv_deriv : ∀ y : U, ∀ v : TangentSpace I4 y,
      mvfderiv I4 (fun z : U ↦ ψ z.1) y v =
        fderiv ℝ ψ y.1 (tangentSpaceOpenEquiv (I := I4) y v) := fun y v ↦ by
    have hψ_d := ((hψ y.1 y.2).differentiableAt (by norm_num)).hasFDerivAt.hasMFDerivAt.comp y
      (hdU y)
    rw [mvfderiv_apply_eq_mfderiv_apply]
    change mfderiv I4 𝓘(ℝ, ℝ) (ψ ∘ Subtype.val) y v = _
    rw [hψ_d.mfderiv]; rfl
  have hmv_eq : ∀ y : U, mvfderiv I4 (fun z : U ↦ ψ z.1) y (V y) =
      fderiv ℝ ψ y.1 (e4Basis i) := fun y ↦ by
    rw [hmv_deriv y (V y)]
    exact congrArg (fderiv ℝ ψ y.1) ((congrArg (tangentSpaceOpenEquiv (I := I4) y)
      (e.localFrame_apply_of_mem_baseSet e4Basis (hbase y) (i := i))).trans
        (tangentSpaceOpenEquiv_basisAt_e4Basis U y i))
  have houter : mvfderiv I4 (fun y : U ↦ mvfderiv I4 (fun z : U ↦ ψ z.1) y (V y)) x (d i) =
      (dCoeff i)⁻¹ * fderiv ℝ (fun z ↦ fderiv ℝ ψ z (e4Basis i)) x.1 (e4Basis i) := by
    rw [show (fun y : U ↦ mvfderiv I4 (fun z : U ↦ ψ z.1) y (V y)) =
        fun y : U ↦ fderiv ℝ ψ y.1 (e4Basis i) from funext hmv_eq]
    have hcd1 : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ ψ z (e4Basis i)) x.1 :=
      (ContinuousLinearMap.apply ℝ ℝ (e4Basis i)).contDiff.contDiffAt.comp x.1
        ((hψ x.1 x.2).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))
    have hd_out := (hcd1.differentiableAt (by norm_num)).hasFDerivAt.hasMFDerivAt.comp x (hdU x)
    rw [mvfderiv_apply_eq_mfderiv_apply]
    change mfderiv I4 𝓘(ℝ, ℝ) ((fun z ↦ fderiv ℝ ψ z (e4Basis i)) ∘ Subtype.val) x (d i) = _
    rw [hd_out.mfderiv]
    have hbas : (tangentSpaceOpenEquiv (I := I4) x) ((dCoeff i)⁻¹ • B i) =
        (dCoeff i)⁻¹ • e4Basis i :=
      ((tangentSpaceOpenEquiv (I := I4) x).map_smul (dCoeff i)⁻¹ (B i)).trans
        (congrArg ((dCoeff i)⁻¹ • ·) (tangentSpaceOpenEquiv_basisAt_e4Basis U x i))
    change fderiv ℝ (fun z ↦ fderiv ℝ ψ z (e4Basis i)) x.1
      ((tangentSpaceOpenEquiv (I := I4) x) ((dCoeff i)⁻¹ • B i)) = _
    rw [hbas, ContinuousLinearMap.map_smul, smul_eq_mul]
  have hnabla : G.leviCivitaConnection V x (d i) =
      (dCoeff i)⁻¹ • ∑ k : Fin 4,
        wormholeGamma (f r) (g r) (deriv f r) (deriv g r) r θ i i k • B k := by
    dsimp [d, V]; rw [map_smul]; congr 1
    rw [← hBx, covariantDerivative_localFrame_eq_sum_christoffelSymbol e4Basis i i]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [wormholeMetric_localFrame_christoffelSymbol,
        e.localFrame_apply_of_mem_baseSet e4Basis (hbase x)]
  have hsum_eq : (tangentSpaceOpenEquiv (I := I4) x)
      (∑ k : Fin 4, wormholeGamma (f r) (g r) (deriv f r) (deriv g r) r θ i i k • B k) =
      ∑ k : Fin 4, wormholeGamma (f r) (g r) (deriv f r) (deriv g r) r θ i i k • e4Basis k := by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul]; exact congrArg (_ • ·) (tangentSpaceOpenEquiv_basisAt_e4Basis U x k)
  rw [houter, hnabla, ContinuousLinearMap.map_smul, smul_eq_mul,
    hmv_deriv x (∑ k : Fin 4, _), hsum_eq, map_sum]
  simp only [ContinuousLinearMap.map_smul, smul_eq_mul]; ring

private lemma dalembertianScalar_wormholeMetric_harmonic (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (hpos : ∀ x ∈ U, 0 < f (x 1) ∧ 0 < g (x 1))
    (hθ : ∀ x ∈ U, x 2 ∈ Set.Ioo 0 Real.pi)
    (l : ℕ) (m : ℤ) (freq : ℝ) (χ a d : ℝ → ℝ)
    (hχ : ∀ x ∈ U, ContDiffAt ℝ 2 χ (x 1))
    (ha : ∀ y ∈ U, ContDiffAt ℝ 2 a (y 0)) (hd : ∀ y ∈ U, ContDiffAt ℝ 2 d (y 3))
    (x : U) (ha2 : deriv (deriv a) (x.1 0) = -(freq ^ 2) * a (x.1 0))
    (hd2 : deriv (deriv d) (x.1 3) = -((m : ℝ) ^ 2) * d (x.1 3)) :
    let G := wormholeMetric U f g hf hg hreg
    let t := (x : E4) 0; let r := (x : E4) 1; let θ := (x : E4) 2
    let c := fun s ↦ SphericalHarmonic.normFactor l m * Real.assocLegendre l m (Real.cos s)
    G.dalembertianScalar G.leviCivitaConnection (fun y : U ↦ sepProd4 a χ c d y.1) x =
      (a t * c θ * d (x.1 3) / (r ^ 2 * f r)) *
        (Real.sqrt (f r * g r) *
            deriv (fun s ↦ s ^ 2 * Real.sqrt (f s * g s) * deriv χ s) r +
          (r ^ 2 * freq ^ 2 - f r * (l : ℝ) * ((l : ℝ) + 1)) * χ r) := by
  intro G t r θ c
  have hc : ∀ y ∈ U, ContDiffAt ℝ 2 c (y 2) := fun y hy ↦
    (contDiffAt_const.mul (assocLegendre_cos_contDiffAt l m (hθ y hy))).of_le le_rfl
  rw [opens_e4_dalembertianScalar_eq U f g hf hg hreg (fun y hy ↦
    contDiffAt_sepProd4 (ha y hy) (hχ y hy) (hc y hy) (hd y hy)) x]
  have hd1 (k : Fin 4) := fderiv_sepProd4_apply (c2_hasDeriv (ha x.1 x.2)).1.self_of_nhds
    (c2_hasDeriv (hχ x.1 x.2)).1.self_of_nhds (c2_hasDeriv (hc x.1 x.2)).1.self_of_nhds
    (c2_hasDeriv (hd x.1 x.2)).1.self_of_nhds k
  have hd2' (k : Fin 4) := fderiv_sepProd4_diag2 (ha x.1 x.2) (hχ x.1 x.2) (hc x.1 x.2)
    (hd x.1 x.2) k
  simp only [Fin.sum_univ_four, hd1, hd2', wormholeGamma_zero, wormholeGamma_one, wormholeGamma_two,
    wormholeGamma_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, and_self, and_false, false_and, or_self, zero_mul, add_zero, zero_add,
    inv_inv, inv_neg]
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  have hpos_x := hpos x.1 x.2
  have hrad : Real.sqrt (f r * g r) *
      deriv (fun s ↦ s ^ 2 * Real.sqrt (f s * g s) * deriv χ s) r =
      r ^ 2 * f r * g r * deriv (deriv χ) r +
        (2 * r * f r * g r + r ^ 2 * (deriv f r * g r + f r * deriv g r) / 2) * deriv χ r := by
    set P := fun s ↦ Real.sqrt (f s * g s)
    have hfg_pos : 0 < f r * g r := mul_pos hpos_x.1 hpos_x.2
    have hP_d : HasDerivAt P ((deriv f r * g r + f r * deriv g r) / (2 * P r)) r :=
      (((hf x.1 x.2).differentiableAt (by simp)).hasDerivAt.fun_mul
        ((hg x.1 x.2).differentiableAt (by simp)).hasDerivAt).sqrt hfg_pos.ne'
    have h2P_d : HasDerivAt (fun s ↦ s ^ 2 * P s)
        (2 * r * P r + r ^ 2 * ((deriv f r * g r + f r * deriv g r) / (2 * P r))) r := by
      convert ((hasDerivAt_pow 2 r).fun_mul hP_d).congr_deriv ?_; ring
    rw [(h2P_d.fun_mul (c2_hasDeriv (hχ x.1 x.2)).2).deriv]
    have hP_sq : P r ^ 2 = f r * g r := Real.sq_sqrt hfg_pos.le
    have hP_pos : 0 < P r := Real.sqrt_pos.mpr hfg_pos
    dsimp only [P] at hP_sq hP_pos ⊢
    field_simp [hr.1, hP_pos.ne']; rw [hP_sq]; ring
  have hc_ode := assocLegendre_scaled_laplacian l m (hθ x.1 x.2)
    (SphericalHarmonic.normFactor l m) c (fun _ ↦ rfl)
  rw [ha2, hd2, hrad, show deriv (deriv c) θ = -((Real.cos θ / Real.sin θ) * deriv c θ +
    ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) ^ 2 / Real.sin θ ^ 2) * c θ) by linarith]
  dsimp only [t, r, θ] at *
  field_simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]; ring

private lemma deriv2_trig_mul (isCos : Bool) (w z : ℝ) :
    ContDiffAt ℝ 2 (fun s ↦ if isCos then Real.cos (w * s) else Real.sin (w * s)) z ∧
      deriv (deriv (fun s ↦ if isCos then Real.cos (w * s) else Real.sin (w * s))) z =
        -(w ^ 2) * (if isCos then Real.cos (w * z) else Real.sin (w * z)) := by
  cases isCos with
  | true =>
    refine ⟨((Real.contDiff_cos (n := ∞)).comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le
        (by norm_num), ?_⟩
    simp only [↓reduceIte]
    rw [show deriv (fun s ↦ Real.cos (w * s)) = fun s ↦ -w * Real.sin (w * s) from funext fun s ↦
      (((Real.hasDerivAt_cos (w * s)).comp s ((hasDerivAt_id' s).const_mul w)).congr_deriv
        (by ring)).deriv]
    exact ((((Real.hasDerivAt_sin (w * z)).comp z
      ((hasDerivAt_id' z).const_mul w)).const_mul (-w)).congr_deriv (by ring)).deriv
  | false =>
    refine ⟨((Real.contDiff_sin (n := ∞)).comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le
        (by norm_num), ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show deriv (fun s ↦ Real.sin (w * s)) = fun s ↦ w * Real.cos (w * s) from funext fun s ↦
      (((Real.hasDerivAt_sin (w * s)).comp s ((hasDerivAt_id' s).const_mul w)).congr_deriv
        (by ring)).deriv]
    exact ((((Real.hasDerivAt_cos (w * z)).comp z
      ((hasDerivAt_id' z).const_mul w)).const_mul w).congr_deriv (by ring)).deriv

private lemma dalembertianScalar_wormholeMetric_trig_mode (isCos : Bool) (U : Opens E4)
    (f g : ℝ → ℝ) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (hpos : ∀ x ∈ U, 0 < f (x 1) ∧ 0 < g (x 1))
    (hθ : ∀ x ∈ U, x 2 ∈ Set.Ioo 0 Real.pi)
    (l : ℕ) (m : ℤ) (freq : ℝ) (χ : ℝ → ℝ) (hχ : ∀ x ∈ U, ContDiffAt ℝ 2 χ (x 1)) (x : U) :
    let G := wormholeMetric U f g hf hg hreg
    let r := (x : E4) 1
    let ψ : E4 → ℝ := if isCos then scalarModeRe l m freq χ else scalarModeIm l m freq χ
    let ang : ℝ → ℝ := fun s ↦ if isCos then Real.cos s else Real.sin s
    G.dalembertianScalar G.leviCivitaConnection (fun y : U ↦ ψ y.1) x =
      (ang (freq * (x : E4) 0) * SphericalHarmonic.normFactor l m *
          Real.assocLegendre l m (Real.cos ((x : E4) 2)) * ang ((m : ℝ) * (x : E4) 3) /
          (r ^ 2 * f r)) *
        (Real.sqrt (f r * g r) *
            deriv (fun s ↦ s ^ 2 * Real.sqrt (f s * g s) * deriv χ s) r +
          (r ^ 2 * freq ^ 2 - f r * (l : ℝ) * ((l : ℝ) + 1)) * χ r) := by
  let a := fun s ↦ if isCos then Real.cos (freq * s) else Real.sin (freq * s)
  let c := fun s ↦ SphericalHarmonic.normFactor l m * Real.assocLegendre l m (Real.cos s)
  let d := fun s ↦ if isCos then Real.cos ((m : ℝ) * s) else Real.sin ((m : ℝ) * s)
  have hmode : (fun y : U ↦ (if isCos then scalarModeRe l m freq χ else scalarModeIm l m freq χ)
      y.1) = fun y : U ↦ sepProd4 a χ c d y.1 := funext fun y ↦ by
    cases isCos <;> simp [scalarModeRe, scalarModeIm, sepProd4,
      SphericalHarmonic.sphericalHarmonicRe_eq, SphericalHarmonic.sphericalHarmonicIm_eq, a, c,
        d] <;>
      ring
  have hhar := dalembertianScalar_wormholeMetric_harmonic U f g hf hg hreg hpos hθ l m freq χ a d
    hχ (fun y _ ↦ (deriv2_trig_mul isCos freq (y 0)).1)
    (fun y _ ↦ (deriv2_trig_mul isCos (m : ℝ) (y 3)).1) x
    (deriv2_trig_mul isCos freq (x.1 0)).2 (deriv2_trig_mul isCos (m : ℝ) (x.1 3)).2
  dsimp only; rw [hmode]; simpa [a, c, d, mul_assoc] using hhar

/-- Exact covariant d'Alembertian of `scalarModeRe` on `wormholeMetric`, yielding the true
radial master operator with the `-g_{tt} = f(r)` factor multiplying `l(l + 1)`
(`\label{scalar field}`–`\label{scalar-maste equation}`, `main.tex:422–434`). -/
theorem dalembertianScalar_wormholeMetric_mode (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (hpos : ∀ x ∈ U, 0 < f (x 1) ∧ 0 < g (x 1))
    (hθ : ∀ x ∈ U, x 2 ∈ Set.Ioo 0 Real.pi)
    (l : ℕ) (m : ℤ) (freq : ℝ) (χ : ℝ → ℝ) (hχ : ∀ x ∈ U, ContDiffAt ℝ 2 χ (x 1)) (x : U) :
    let G := wormholeMetric U f g hf hg hreg
    let t := (x : E4) 0; let r := (x : E4) 1; let θ := (x : E4) 2; let φ := (x : E4) 3
    G.dalembertianScalar G.leviCivitaConnection
        (fun y : U ↦ scalarModeRe l m freq χ y.1) x =
      (Real.cos (freq * t) * SphericalHarmonic.sphericalHarmonicRe l m φ θ / (r ^ 2 * f r)) *
        (Real.sqrt (f r * g r) *
            deriv (fun s ↦ s ^ 2 * Real.sqrt (f s * g s) * deriv χ s) r +
          (r ^ 2 * freq ^ 2 - f r * (l : ℝ) * ((l : ℝ) + 1)) * χ r) := by
  simpa [SphericalHarmonic.sphericalHarmonicRe_eq, mul_assoc] using
    dalembertianScalar_wormholeMetric_trig_mode true U f g hf hg hreg hpos hθ l m freq χ hχ x

/-- Exact covariant d'Alembertian of `scalarModeIm` on `wormholeMetric`. -/
theorem dalembertianScalar_wormholeMetric_mode_im (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (hpos : ∀ x ∈ U, 0 < f (x 1) ∧ 0 < g (x 1))
    (hθ : ∀ x ∈ U, x 2 ∈ Set.Ioo 0 Real.pi)
    (l : ℕ) (m : ℤ) (freq : ℝ) (χ : ℝ → ℝ) (hχ : ∀ x ∈ U, ContDiffAt ℝ 2 χ (x 1)) (x : U) :
    let G := wormholeMetric U f g hf hg hreg
    let t := (x : E4) 0; let r := (x : E4) 1; let θ := (x : E4) 2; let φ := (x : E4) 3
    G.dalembertianScalar G.leviCivitaConnection
        (fun y : U ↦ scalarModeIm l m freq χ y.1) x =
      (Real.sin (freq * t) * SphericalHarmonic.sphericalHarmonicIm l m φ θ / (r ^ 2 * f r)) *
        (Real.sqrt (f r * g r) *
            deriv (fun s ↦ s ^ 2 * Real.sqrt (f s * g s) * deriv χ s) r +
          (r ^ 2 * freq ^ 2 - f r * (l : ℝ) * ((l : ℝ) + 1)) * χ r) := by
  simpa [SphericalHarmonic.sphericalHarmonicIm_eq, mul_assoc] using
    dalembertianScalar_wormholeMetric_trig_mode false U f g hf hg hreg hpos hθ l m freq χ hχ x

/-! ### 3. `O(p)` Expansion, Static `l = 2` Modes, and `f`-Factor Counterexample -/

/-- Schwarzschild static radial scalar differential operator
`\mathcal{O}_s[\chi] = r(r - 2M)\chi'' + 2(r - M)\chi' - \ell(\ell+1)\chi`
(`\label{scalar-operator}`, `main.tex:441`). -/
def scalarOpOs (M : ℝ) (l : ℕ) (χ : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * (r - 2 * M) * deriv (deriv χ) r + 2 * (r - M) * deriv χ r - (l : ℝ) * ((l : ℝ) + 1) * χ r

theorem scalarOpOs_def (M : ℝ) (l : ℕ) (χ : ℝ → ℝ) (r : ℝ) :
    scalarOpOs M l χ r = r * (r - 2 * M) * deriv (deriv χ) r + 2 * (r - M) * deriv χ r -
      (l : ℝ) * ((l : ℝ) + 1) * χ r := by rfl


/-- `O(p)` scalar source term `S_s[r] = (M / √(1 - 2M/r)) χ_{(0)}'(r)`
(`\label{scalar-source}`, `main.tex:445`). -/
def scalarSourceSs (M : ℝ) (χ0' : ℝ → ℝ) (r : ℝ) : ℝ := M / Real.sqrt (1 - 2 * M / r) * χ0' r

theorem scalarSourceSs_def (M : ℝ) (χ0' : ℝ → ℝ) (r : ℝ) :
    scalarSourceSs M χ0' r = M / Real.sqrt (1 - 2 * M / r) * χ0' r := by rfl

/-- Leading-order (`p = 0`) throat-regular `l = 2` static scalar mode
`\chi_{(0)}(r) = A (2M^2 - 6Mr + 3r^2) / (2M^2)` (`\label{l=2-leading order-scalar}`,
`main.tex:451`). -/
def chi0Mode (A M r : ℝ) : ℝ := A * (2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) / (2 * M ^ 2)

theorem chi0Mode_def (A M r : ℝ) :
    chi0Mode A M r = A * (2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) / (2 * M ^ 2) := by rfl

theorem chi0Mode_eq_scale {A M r : ℝ} (hM : M ≠ 0) :
    chi0Mode A M r = (A / 2) * (3 * (r / M) ^ 2 - 6 * (r / M) + 2) := by
  rw [chi0Mode_def]; field_simp [hM]; ring

theorem contDiff_chi0Mode (A M : ℝ) : ContDiff ℝ ∞ (chi0Mode A M) := by
  rw [show chi0Mode A M = fun r ↦ A * (2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) / (2 * M ^ 2) from
    funext (chi0Mode_def A M)]
  exact (contDiff_const.mul ((contDiff_const.sub (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (contDiff_id.pow 2)))).div_const _

theorem hasDerivAt_chi0Mode (A M r : ℝ) (hM : M ≠ 0) :
    HasDerivAt (chi0Mode A M) (3 * A * (r - M) / M ^ 2) r := by
  rw [show chi0Mode A M = fun t ↦ A * (2 * M ^ 2 - 6 * M * t + 3 * t ^ 2) / (2 * M ^ 2) from
    funext (chi0Mode_def A M)]
  have h1 : HasDerivAt (fun t ↦ 2 * M ^ 2 - 6 * M * t + 3 * t ^ 2) (6 * r - 6 * M) r := by
    convert ((hasDerivAt_const r (2 * M ^ 2)).fun_sub
      ((hasDerivAt_id' r).const_mul (6 * M))).fun_add ((hasDerivAt_pow 2 r).const_mul 3) using 1
    ring
  refine ((h1.const_mul A).div_const (2 * M ^ 2)).congr_deriv ?_
  field_simp [hM]; ring

/-- `chi0Mode A M` lies in the kernel of `scalarOpOs M 2`. -/
theorem scalarOpOs_chi0Mode (A M r : ℝ) (hM : M ≠ 0) : scalarOpOs M 2 (chi0Mode A M) r = 0 := by
  have hd2 : HasDerivAt (deriv (chi0Mode A M)) (3 * A / M ^ 2) r := by
    rw [show deriv (chi0Mode A M) = fun t ↦ 3 * A * (t - M) / M ^ 2 from
      funext fun t ↦ (hasDerivAt_chi0Mode A M t hM).deriv]
    convert (((hasDerivAt_id' r).sub_const M).const_mul (3 * A)).div_const (M ^ 2) using 1; ring
  rw [scalarOpOs_def, hd2.deriv, (hasDerivAt_chi0Mode A M r hM).deriv, chi0Mode_def]
  field_simp [hM]; ring

private lemma dadhichFG_sqrt_eq {M p s : ℝ} (hs_pos : 0 < s) (h2s : 2 * M < s)
    (hp1 : 0 < p + 1) (hps : 0 < p + Real.sqrt (1 - 2 * M / s)) :
    Real.sqrt (dadhichF M p s * dadhichG M s) =
      (p + Real.sqrt (1 - 2 * M / s)) / (p + 1) * Real.sqrt (1 - 2 * M / s) := by
  have h12s : 0 ≤ 1 - 2 * M / s := sub_nonneg.mpr ((div_le_one hs_pos).mpr h2s.le)
  rw [dadhichF_def, dadhichG_def,
    show (p + Real.sqrt (1 - 2 * M / s)) ^ 2 / (p + 1) ^ 2 * (1 - 2 * M / s) =
      ((p + Real.sqrt (1 - 2 * M / s)) / (p + 1) * Real.sqrt (1 - 2 * M / s)) ^ 2 by
      rw [mul_pow, div_pow, Real.sq_sqrt h12s],
    Real.sqrt_sq (mul_nonneg (div_nonneg hps.le hp1.le) (Real.sqrt_nonneg _))]

/-- Exposes the missing `-g_{tt} = f(r)` factor multiplying `l(l + 1)` in
`\label{scalar-maste equation}` (`main.tex:430–434`): on `dadhichMetric 1 0` (Schwarzschild
`p = 0`) at `l = 2, ω = 0, r = 4`, `chi0Mode 1 1` annihilates the covariant d'Alembertian and
the true radial master operator (`0 = 0`), whereas the printed formula without `f(r)` evaluates
to `-39 ≠ 0`. -/
theorem erratum_scalar_master_f_factor :
    let G := dadhichMetric 1 0 one_pos le_rfl
    let x : dadhichExterior 1 := ⟨mkPt 0 4 (Real.pi / 2) 0, by
      rw [mem_dadhichExterior_iff, mkPt_apply_one, mkPt_apply_two]
      exact ⟨by norm_num, Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩⟩
    let χ := chi0Mode 1 1
    G.dalembertianScalar G.leviCivitaConnection (fun y ↦ scalarModeRe 2 0 0 χ y.1) x = 0 ∧
      Real.sqrt (dadhichF 1 0 4 * dadhichG 1 4) *
          deriv (fun s ↦ s ^ 2 * Real.sqrt (dadhichF 1 0 s * dadhichG 1 s) * deriv χ s) 4 +
        (4 ^ 2 * (0 : ℝ) ^ 2 - dadhichF 1 0 4 * (2 : ℝ) * ((2 : ℝ) + 1)) * χ 4 = 0 ∧
      Real.sqrt (dadhichF 1 0 4 * dadhichG 1 4) *
          deriv (fun s ↦ s ^ 2 * Real.sqrt (dadhichF 1 0 s * dadhichG 1 s) * deriv χ s) 4 +
        (4 ^ 2 * (0 : ℝ) ^ 2 - (2 : ℝ) * ((2 : ℝ) + 1)) * χ 4 = -39 ∧
      (-39 : ℝ) ≠ 0 := by
  intro G x χ
  have hev : (fun s ↦ s ^ 2 * Real.sqrt (dadhichF 1 0 s * dadhichG 1 s) * deriv χ s) =ᶠ[𝓝 4]
      fun s ↦ s * (s - 2) * (3 * s - 3) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (2 : ℝ) < 4)] with s hs
    have hs2 : 2 < s := mem_Ioi.mp hs
    have hs0 : 0 < s := by linarith
    have hg : 0 < 1 - 2 / s := sub_pos.mpr ((div_lt_one hs0).mpr hs2)
    have hfg : Real.sqrt (dadhichF 1 0 s * dadhichG 1 s) = 1 - 2 / s := by
      have hsq := dadhichFG_sqrt_eq (M := 1) (p := 0) hs0 (by linarith : 2 * 1 < s) (by norm_num)
        (by rw [zero_add, mul_one]; exact Real.sqrt_pos.mpr hg)
      rw [hsq, zero_add, zero_add, div_one, mul_one, Real.mul_self_sqrt hg.le]
    rw [hfg, show deriv χ s = 3 * s - 3 from by
      dsimp [χ]; rw [(hasDerivAt_chi0Mode 1 1 s one_ne_zero).deriv]; ring]
    field_simp [hs0.ne']
  have hd_prod : HasDerivAt (fun s : ℝ ↦ s * (s - 2) * (3 * s - 3)) 78 (4 : ℝ) :=
    (((hasDerivAt_id' (4 : ℝ)).fun_mul ((hasDerivAt_id' (4 : ℝ)).sub_const 2)).fun_mul
      (((hasDerivAt_id' (4 : ℝ)).const_mul 3).sub_const 3)).congr_deriv (by norm_num)
  have hderiv4 :
      deriv (fun s ↦ s ^ 2 * Real.sqrt (dadhichF 1 0 s * dadhichG 1 s) * deriv χ s) 4 = 78 := by
    rw [hev.deriv_eq, hd_prod.deriv]
  have hf4 : dadhichF 1 0 4 = 1 / 2 := by
    rw [dadhichF_def, show (1 - 2 * 1 / (4 : ℝ)) = 1 / 2 by norm_num, zero_add, zero_add,
      one_pow, div_one, Real.sq_sqrt (by norm_num)]
  have hsqrt4 : Real.sqrt (dadhichF 1 0 4 * dadhichG 1 4) = 1 / 2 := by
    rw [hf4, dadhichG_def, show (1 / 2 : ℝ) * (1 - 2 * 1 / 4) = (1 / 2) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have hχ4 : χ 4 = 13 := by dsimp [χ]; rw [chi0Mode_def]; norm_num
  have htrue : Real.sqrt (dadhichF 1 0 4 * dadhichG 1 4) *
      deriv (fun s ↦ s ^ 2 * Real.sqrt (dadhichF 1 0 s * dadhichG 1 s) * deriv χ s) 4 +
      (4 ^ 2 * (0 : ℝ) ^ 2 - dadhichF 1 0 4 * (2 : ℝ) * ((2 : ℝ) + 1)) * χ 4 = 0 := by
    rw [hderiv4, hsqrt4, hf4, hχ4]; norm_num
  have hbad : Real.sqrt (dadhichF 1 0 4 * dadhichG 1 4) *
      deriv (fun s ↦ s ^ 2 * Real.sqrt (dadhichF 1 0 s * dadhichG 1 s) * deriv χ s) 4 +
      (4 ^ 2 * (0 : ℝ) ^ 2 - (2 : ℝ) * ((2 : ℝ) + 1)) * χ 4 = -39 := by
    rw [hderiv4, hsqrt4, hχ4]; norm_num
  have hdal : G.dalembertianScalar G.leviCivitaConnection (fun y ↦ scalarModeRe 2 0 0 χ y.1) x =
    0 := by
    dsimp only [G]
    rw [dadhichMetric_def, dalembertianScalar_wormholeMetric_mode (dadhichExterior 1)
      (dadhichF 1 0) (dadhichG 1) _ _ _
      (fun y hy ↦ ⟨dadhichF_pos one_pos le_rfl (mem_dadhichExterior_iff.mp hy).1,
        dadhichG_pos one_pos (mem_dadhichExterior_iff.mp hy).1⟩)
      (fun y hy ↦ ⟨(mem_dadhichExterior_iff.mp hy).2.1, (mem_dadhichExterior_iff.mp hy).2.2⟩)
      2 0 0 χ (fun _ _ ↦ (contDiff_chi0Mode 1 1).contDiffAt.of_le (by norm_num)) x]
    dsimp only; rw [mkPt_apply_one]; simp only [Nat.cast_ofNat]; rw [htrue, mul_zero]
  exact ⟨hdal, htrue, hbad, by norm_num⟩

/-- Exact `p`-derivative at `p = 0` of the true static (`ω = 0`) radial master equation on
`dadhichMetric M p`, yielding `(1 - 2M/r) * (O_s[χ₁] - S_s[r])` (noting that `main.tex:437`
omits the `p` factor in front of `S_s[r]`). -/
theorem hasDerivAt_scalarMaster_dadhich_zero (M : ℝ) (l : ℕ) (χ0 χ1 : ℝ → ℝ) (r : ℝ)
    (hM : 0 < M) (hr : 2 * M < r) (hχ0 : ContDiffAt ℝ 2 χ0 r) (hχ1 : ContDiffAt ℝ 2 χ1 r)
    (hsol0 : scalarOpOs M l χ0 r = 0) :
    HasDerivAt
      (fun p ↦ Real.sqrt (dadhichF M p r * dadhichG M r) *
          deriv (fun s ↦ s ^ 2 * Real.sqrt (dadhichF M p s * dadhichG M s) *
            deriv (fun u ↦ χ0 u + p * χ1 u) s) r -
        dadhichF M p r * (l : ℝ) * ((l : ℝ) + 1) * (χ0 r + p * χ1 r))
      ((1 - 2 * M / r) * (scalarOpOs M l χ1 r - scalarSourceSs M (deriv χ0) r)) 0 := by
  set r0 := (2 * M + r) / 2
  have hr0_lo : 2 * M < r0 := by dsimp [r0]; linarith
  have hr0_hi : r0 < r := by dsimp [r0]; linarith
  have hr_pos : 0 < r := by linarith
  have hσ0_pos : 0 < Real.sqrt (1 - 2 * M / r0) :=
    Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one (by linarith)]; exact hr0_lo)
  set δ := min (1 / 2 : ℝ) (Real.sqrt (1 - 2 * M / r0) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  let σ : ℝ → ℝ := fun s ↦ Real.sqrt (1 - 2 * M / s)
  have hσ_ge : ∀ s : ℝ, r0 < s → Real.sqrt (1 - 2 * M / r0) ≤ σ s := fun s hs ↦ by
    have hdiv : 2 * M / s ≤ 2 * M / r0 :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hs.le
    exact Real.sqrt_le_sqrt (by linarith)
  have hσ_pos : 0 < σ r := lt_of_lt_of_le hσ0_pos (hσ_ge r hr0_hi)
  have hσ_sq : σ r ^ 2 = 1 - 2 * M / r :=
    Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hr_pos).mpr hr.le))
  have hσ_deriv : HasDerivAt σ (M / (r ^ 2 * σ r)) r := by
    have hg : HasDerivAt (fun s : ℝ ↦ 1 - 2 * M / s) (2 * M / r ^ 2) r :=
      (((hasDerivAt_inv hr_pos.ne').const_mul (2 * M)).const_sub 1).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [div_eq_mul_inv]) |>.congr_deriv (by ring)
    refine (hg.sqrt (sub_pos.mpr ((div_lt_one hr_pos).mpr hr)).ne').congr_deriv ?_
    change 2 * M / r ^ 2 / (2 * σ r) = _; field_simp [hr_pos.ne', hσ_pos.ne']
  have hquad_d : HasDerivAt (fun s : ℝ ↦ s * (s - 2 * M)) (2 * r - 2 * M) r := by
    convert (hasDerivAt_id' r).fun_mul ((hasDerivAt_id' r).sub_const (2 * M)) using 1; ring
  have hsr_d : HasDerivAt (fun s ↦ s ^ 2 * σ s) (2 * r * σ r + r ^ 2 * (M / (r ^ 2 * σ r))) r := by
    convert (hasDerivAt_pow 2 r).fun_mul hσ_deriv using 1; ring
  have ha0 := hquad_d.fun_mul (c2_hasDeriv hχ0).2
  have ha1 := hquad_d.fun_mul (c2_hasDeriv hχ1).2
  have hb0 := hsr_d.fun_mul (c2_hasDeriv hχ0).2
  have hb1 := hsr_d.fun_mul (c2_hasDeriv hχ1).2
  let A0 := (2 * r - 2 * M) * deriv χ0 r + r * (r - 2 * M) * deriv (deriv χ0) r
  let A1 := (2 * r - 2 * M) * deriv χ1 r + r * (r - 2 * M) * deriv (deriv χ1) r
  let B0 := (2 * r * σ r + r ^ 2 * (M / (r ^ 2 * σ r))) * deriv χ0 r +
    r ^ 2 * σ r * deriv (deriv χ0) r
  let B1 := (2 * r * σ r + r ^ 2 * (M / (r ^ 2 * σ r))) * deriv χ1 r +
    r ^ 2 * σ r * deriv (deriv χ1) r
  have hev_p : (fun p ↦ Real.sqrt (dadhichF M p r * dadhichG M r) *
      deriv (fun s ↦ s ^ 2 * Real.sqrt (dadhichF M p s * dadhichG M s) *
        deriv (fun u ↦ χ0 u + p * χ1 u) s) r -
      dadhichF M p r * (l : ℝ) * ((l : ℝ) + 1) * (χ0 r + p * χ1 r)) =ᶠ[𝓝 0]
      fun p ↦ ((p + σ r) / (p + 1) * σ r) *
        ((p + 1)⁻¹ * (A0 + p * (B0 + A1) + p ^ 2 * B1)) -
        ((p + σ r) ^ 2 / (p + 1) ^ 2) * (l : ℝ) * ((l : ℝ) + 1) * (χ0 r + p * χ1 r) := by
    filter_upwards [Ioo_mem_nhds (by linarith : -δ < 0) hδ_pos] with p hp
    have hp_lo : -δ < p := (mem_Ioo.mp hp).1
    have hp1 : 0 < p + 1 := by linarith [min_le_left (1 / 2 : ℝ) (Real.sqrt (1 - 2 * M / r0) / 2)]
    have hev_s : (fun s ↦ s ^ 2 * Real.sqrt (dadhichF M p s * dadhichG M s) *
        deriv (fun u ↦ χ0 u + p * χ1 u) s) =ᶠ[𝓝 r]
        fun s ↦ (p + 1)⁻¹ * ((s * (s - 2 * M) * deriv χ0 s) +
          p * (s ^ 2 * σ s * deriv χ0 s + s * (s - 2 * M) * deriv χ1 s) +
          p ^ 2 * (s ^ 2 * σ s * deriv χ1 s)) := by
      filter_upwards [Ioi_mem_nhds hr0_hi, (c2_hasDeriv hχ0).1, (c2_hasDeriv hχ1).1]
        with s hs hs0 hs1
      have hs_lo : r0 < s := mem_Ioi.mp hs
      have h2s : 2 * M < s := hr0_lo.trans hs_lo
      have hs_pos : 0 < s := by linarith
      have h12s : 0 ≤ 1 - 2 * M / s := sub_nonneg.mpr ((div_le_one hs_pos).mpr h2s.le)
      have hps : 0 < p + σ s := by
        linarith [hσ_ge s hs_lo, min_le_right (1 / 2 : ℝ) (Real.sqrt (1 - 2 * M / r0) / 2)]
      have hσs2 : s ^ 2 * σ s ^ 2 = s * (s - 2 * M) := by
        dsimp [σ]; rw [Real.sq_sqrt h12s]; field_simp [hs_pos.ne']
      rw [dadhichFG_sqrt_eq hs_pos h2s hp1 hps, (hs0.fun_add (hs1.const_mul p)).deriv]
      linear_combination (p + 1)⁻¹ * (deriv χ0 s + p * deriv χ1 s) * hσs2
    have hps_r : 0 < p + σ r := by
      linarith [hσ_ge r hr0_hi, min_le_right (1 / 2 : ℝ) (Real.sqrt (1 - 2 * M / r0) / 2)]
    rw [hev_s.deriv_eq, (((ha0.fun_add ((hb0.fun_add ha1).const_mul p)).fun_add
      (hb1.const_mul (p ^ 2))).const_mul (p + 1)⁻¹).deriv,
      dadhichFG_sqrt_eq hr_pos hr hp1 hps_r, dadhichF_def]
  have hp1_d : HasDerivAt (fun p : ℝ ↦ (p + σ r) / (p + 1)) (1 - σ r) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).add_const (σ r)).fun_div ((hasDerivAt_id' (0 : ℝ)).add_const 1)
      (by norm_num)).congr_deriv (by norm_num)
  have hinv_d : HasDerivAt (fun p : ℝ ↦ (p + 1)⁻¹) (-1 : ℝ) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).add_const 1).inv (by norm_num)).congr_deriv (by norm_num)
  have hquad_d' : HasDerivAt (fun p : ℝ ↦ A0 + p * (B0 + A1) + p ^ 2 * B1) (B0 + A1) 0 :=
    (((hasDerivAt_const (0 : ℝ) A0).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (B0 + A1))).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const B1)).congr_deriv (by norm_num)
  have hterm1 : HasDerivAt
      (fun p ↦ ((p + σ r) / (p + 1) * σ r) * ((p + 1)⁻¹ * (A0 + p * (B0 + A1) + p ^ 2 * B1)))
      ((1 - σ r) * σ r * A0 + σ r ^ 2 * (-A0 + B0 + A1)) 0 :=
    ((hp1_d.mul_const (σ r)).fun_mul (hinv_d.fun_mul hquad_d')).congr_deriv (by norm_num; ring)
  have hterm2 : HasDerivAt
      (fun p ↦ ((p + σ r) ^ 2 / (p + 1) ^ 2) * (l : ℝ) * ((l : ℝ) + 1) * (χ0 r + p * χ1 r))
      ((2 * σ r * (1 - σ r) * χ0 r + σ r ^ 2 * χ1 r) * (l : ℝ) * ((l : ℝ) + 1)) 0 := by
    have hf_d' : HasDerivAt (fun p : ℝ ↦ (p + σ r) ^ 2 / (p + 1) ^ 2) (2 * σ r * (1 - σ r)) 0 :=
      ((hp1_d.pow 2).congr_deriv (by norm_num)).congr_of_eventuallyEq
        (Eventually.of_forall fun p ↦ (div_pow _ _ 2).symm)
    have hx_d : HasDerivAt (fun p : ℝ ↦ χ0 r + p * χ1 r) (χ1 r) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (χ1 r)).const_add (χ0 r)
    exact (((hf_d'.mul_const (l : ℝ)).mul_const ((l : ℝ) + 1)).fun_mul hx_d).congr_deriv
      (by norm_num; ring)
  refine (hterm1.fun_sub hterm2).congr_of_eventuallyEq hev_p |>.congr_deriv ?_
  have hA0 : A0 = (l : ℝ) * ((l : ℝ) + 1) * χ0 r := by
    have := hsol0; rw [scalarOpOs_def] at this; dsimp [A0]; linarith
  have hA1 : A1 - (l : ℝ) * ((l : ℝ) + 1) * χ1 r = scalarOpOs M l χ1 r := by
    rw [scalarOpOs_def]; dsimp [A1]; ring
  have hB0 : σ r * B0 = A0 - M * deriv χ0 r := by
    dsimp [B0, A0]; field_simp [hr_pos.ne', hσ_pos.ne']
    have hσ2' : r * σ r ^ 2 = r - 2 * M := by rw [hσ_sq]; field_simp [hr_pos.ne']
    linear_combination (2 * deriv χ0 r + r * deriv (deriv χ0) r) * hσ2'
  rw [scalarSourceSs_def]
  change (1 - σ r) * σ r * A0 + σ r ^ 2 * (-A0 + B0 + A1) -
      (2 * σ r * (1 - σ r) * χ0 r + σ r ^ 2 * χ1 r) * (l : ℝ) * ((l : ℝ) + 1) =
    (1 - 2 * M / r) * (scalarOpOs M l χ1 r - M / σ r * deriv χ0 r)
  rw [← hσ_sq, ← hA1]
  have h0 : (1 - σ r) * σ r * A0 + σ r ^ 2 * (-A0 + B0 + A1) -
      (2 * σ r * (1 - σ r) * χ0 r + σ r ^ 2 * χ1 r) * (l : ℝ) * ((l : ℝ) + 1) -
      σ r ^ 2 * ((A1 - (l : ℝ) * ((l : ℝ) + 1) * χ1 r) - M / σ r * deriv χ0 r) = 0 := by
    calc _ = σ r * (σ r * B0 - (A0 - M * deriv χ0 r)) +
          2 * σ r * (1 - σ r) * (A0 - (l : ℝ) * ((l : ℝ) + 1) * χ0 r) := by
          field_simp [hσ_pos.ne']; ring
      _ = 0 := by rw [hB0, hA0]; ring
  exact sub_eq_zero.mp h0

/-- Corollary of `hasDerivAt_scalarMaster_dadhich_zero`: vanishing `O(p)` variation yields
`O_s[χ₁] = S_s[r]`. -/
theorem order_one_eq_scalarSourceSs_of_scalarMaster {M : ℝ} {l : ℕ} {χ0 χ1 : ℝ → ℝ} {r : ℝ}
    (hM : 0 < M) (hr : 2 * M < r) (hχ0 : ContDiffAt ℝ 2 χ0 r) (hχ1 : ContDiffAt ℝ 2 χ1 r)
    (hsol0 : scalarOpOs M l χ0 r = 0)
    (hsol1 : HasDerivAt
      (fun p ↦ Real.sqrt (dadhichF M p r * dadhichG M r) *
          deriv (fun s ↦ s ^ 2 * Real.sqrt (dadhichF M p s * dadhichG M s) *
            deriv (fun u ↦ χ0 u + p * χ1 u) s) r -
        dadhichF M p r * (l : ℝ) * ((l : ℝ) + 1) * (χ0 r + p * χ1 r)) 0 0) :
    scalarOpOs M l χ1 r = scalarSourceSs M (deriv χ0) r := by
  have heq := (hasDerivAt_scalarMaster_dadhich_zero M l χ0 χ1 r hM hr hχ0 hχ1 hsol0).unique hsol1
  have h1m : 1 - 2 * M / r ≠ 0 := by
    rw [sub_ne_zero]; exact ((div_lt_one (by linarith)).mpr hr).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left h1m)


end Papers.arxiv_2605_03025
end
end
