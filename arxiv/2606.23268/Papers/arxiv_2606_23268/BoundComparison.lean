module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Grozev, Nikolai Nikolov, "On
   Ulam's Segment Motion Problem", arXiv:2606.23268, https://arxiv.org/abs/2606.23268. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23268.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Comparison of Lower Bounds and Monotonicity Properties

This module formalizes the analytical comparison $G(\theta, h) \le F(\theta, h)$ (Section 4 of
Dragomir Grozev and Nikolai Nikolov, *"On Ulam's Segment Motion Problem"*, `arXiv:2606.23268`)
together with the boundary values and monotonicity remarks for both `angularHeightLowerBound`
($G$) and `sharperLowerBound` ($F$):

1. **Core bound comparison (`angularHeightLowerBound_le_sharperLowerBound`)**:
   proves $G(\theta, h) \le F(\theta, h)$ for $\theta \in [0, \pi]$ and $h \ge 0$ by showing that
   $H(z) = \cos^2(\theta/2)\,\ell(\theta, z)^2 + \sin^2(\theta/2)\,B(\theta, z)^2$ is
   nondecreasing on $[0, 1]$ with $H(0) = \theta^2$.
2. **Remark on $G(\theta, h)$**: boundary evaluations at $\theta = 0$, $h = 0$, and
   $\theta = \pi$, strict monotonicity in $h \ge 0$ for $\theta \in (-\pi, \pi)$, strict
   monotonicity in $\theta \in [0, \pi]$ for $h \in [0, 1]$, and non-monotonicity in
   $\theta \in [0, \pi]$ for $h > 1$.
3. **Remark on $F(\theta, h)$**: compactness attainment (`exists_minimizer_sharperLowerBound`),
   boundary evaluations at $h = 0$, $\theta = 0$, and $\theta = \pi$, and monotonicity and
   strict monotonicity in both variables.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2606_23268

open Set

public section

/-! ### Auxiliary Trigonometric and Calculus Lemmas -/

private lemma sin_sub_mul_cos_pos {x : ℝ} (hx0 : 0 < x) (hxπ : x ≤ Real.pi / 2) :
    0 < Real.sin x - x * Real.cos x := by
  let f : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt f (t * Real.sin t) t := fun t ↦ by
    have h := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  have hmono : StrictMonoOn f (Icc 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2)) (by fun_prop) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2]))
  have hlt := hmono ⟨le_rfl, by positivity⟩ ⟨hx0.le, hxπ⟩ hx0
  simpa [f] using hlt

private lemma two_sin_sub_mul_cos_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    0 ≤ 2 * Real.sin (θ / 2) - θ * Real.cos (θ / 2) := by
  rcases eq_or_lt_of_le hθ0 with rfl | hpos
  · simp
  · have h := sin_sub_mul_cos_pos (by linarith : 0 < θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
    linarith

private lemma strictMonoOn_div_sin :
    StrictMonoOn (fun x : ℝ ↦ x / Real.sin x) (Ioc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (Real.pi / 2)) ?_ ?_
  · refine continuousOn_id.div Real.continuous_sin.continuousOn ?_
    intro x hx
    exact (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])).ne'
  · intro x hx
    rw [interior_Ioc] at hx
    have hsin : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hd : HasDerivAt (fun t : ℝ ↦ t / Real.sin t)
        ((1 * Real.sin x - x * Real.cos x) / (Real.sin x) ^ 2) x :=
      (hasDerivAt_id x).div (Real.hasDerivAt_sin x) hsin.ne'
    rw [hd.deriv, one_mul]
    exact div_pos (sin_sub_mul_cos_pos hx.1 hx.2.le) (sq_pos_of_pos hsin)

private lemma sin_ge_sub_half_sq {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ Real.sin x := by
  have hcos : ∀ t : ℝ, 0 ≤ t → 1 - t ≤ Real.cos t := by
    intro t ht
    let f₁ : ℝ → ℝ := fun u ↦ Real.cos u + u - 1
    have hf₁ : MonotoneOn f₁ (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
      intro u _
      have hd : HasDerivAt f₁ (-Real.sin u + 1) u :=
        (((Real.hasDerivAt_cos u).add (hasDerivAt_id u)).sub_const 1).congr_deriv (by ring)
      rw [hd.deriv]
      linarith [Real.sin_le_one u]
    have h0 := hf₁ (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    simp only [f₁, Real.cos_zero, add_zero, sub_self] at h0
    linarith
  let f₂ : ℝ → ℝ := fun u ↦ Real.sin u - u + u ^ 2 / 2
  have hf₂ : MonotoneOn f₂ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro u hu
    rw [interior_Ici] at hu
    have hd : HasDerivAt f₂ (Real.cos u - 1 + u) u := by
      have h1 := (Real.hasDerivAt_sin u).sub (hasDerivAt_id u)
      have h2 := ((hasDerivAt_pow 2 u).div_const 2).congr_deriv
        (by ring : (2 : ℕ) * u ^ (2 - 1) / 2 = u)
      exact (h1.add h2).congr_deriv (by ring)
    rw [hd.deriv]
    linarith [hcos u hu.le]
  have h0 := hf₂ (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [f₂, Real.sin_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero] at h0
  linarith

/-! ### Properties of `planarMinLength`, `sphericalHeightBound`, and the Objective -/

private noncomputable def boundObj (θ h z : ℝ) : ℝ :=
  max (√(4 * (max h z) ^ 2 + (planarMinLength θ z) ^ 2)) (sphericalHeightBound θ z)

private lemma boundObj_nonneg (θ h z : ℝ) : 0 ≤ boundObj θ h z :=
  le_max_of_le_left (Real.sqrt_nonneg _)

private lemma sharperLowerBound_le {θ h z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    sharperLowerBound θ h ≤ boundObj θ h z := by
  rw [sharperLowerBound_def]
  have hbdd : BddBelow (range fun w : Icc (0 : ℝ) 1 ↦ boundObj θ h w.1) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact boundObj_nonneg θ h w.1⟩
  exact ciInf_le hbdd ⟨z, hz⟩

private lemma le_sharperLowerBound {θ h c : ℝ}
    (hc : ∀ z ∈ Icc (0 : ℝ) 1, c ≤ boundObj θ h z) :
    c ≤ sharperLowerBound θ h := by
  rw [sharperLowerBound_def]
  exact le_ciInf fun w ↦ hc w.1 w.2

private lemma planarMinLength_neg_left (θ z : ℝ) :
    planarMinLength (-θ) z = planarMinLength θ z := by
  simp [planarMinLength_def]

private lemma sphericalHeightBound_neg_left (θ z : ℝ) :
    sphericalHeightBound (-θ) z = sphericalHeightBound θ z := by
  simp [sphericalHeightBound_def, neg_div, Real.cos_neg]

private lemma sharperLowerBound_neg_left (θ h : ℝ) :
    sharperLowerBound (-θ) h = sharperLowerBound θ h := by
  simp only [sharperLowerBound_def, planarMinLength_neg_left, sphericalHeightBound_neg_left]

private lemma planarMinLength_eq_min {θ : ℝ} (hθ : |θ| ≤ Real.pi) (z : ℝ) :
    planarMinLength θ z =
      2 * min z (Real.sin (|θ| / 2)) +
        √(1 - (min z (Real.sin (|θ| / 2))) ^ 2) *
          (|θ| - 2 * Real.arcsin (min z (Real.sin (|θ| / 2)))) := by
  rw [planarMinLength_def]
  split_ifs with h
  · rw [min_eq_left h]
  · have h' : Real.sin (|θ| / 2) ≤ z := le_of_not_ge h
    rw [min_eq_right h']
    have harc : Real.arcsin (Real.sin (|θ| / 2)) = |θ| / 2 :=
      Real.arcsin_sin (by linarith [abs_nonneg θ]) (by linarith)
    rw [harc]
    ring

private lemma continuous_planarMinLength {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    Continuous (planarMinLength θ) := by
  have heq : planarMinLength θ = fun z ↦
      2 * min z (Real.sin (|θ| / 2)) +
        √(1 - (min z (Real.sin (|θ| / 2))) ^ 2) *
          (|θ| - 2 * Real.arcsin (min z (Real.sin (|θ| / 2)))) :=
    funext (planarMinLength_eq_min hθ)
  rw [heq]
  have hmin : Continuous (fun z : ℝ ↦ min z (Real.sin (|θ| / 2))) :=
    continuous_id.min continuous_const
  exact (continuous_const.mul hmin).add
    (((continuous_const.sub (hmin.pow 2)).sqrt).mul
      (continuous_const.sub (continuous_const.mul (Real.continuous_arcsin.comp hmin))))

private lemma continuous_sphericalHeightBound (θ : ℝ) :
    Continuous (sphericalHeightBound θ) := by
  have heq : sphericalHeightBound θ = fun z ↦
      2 * Real.arccos (√(1 - z ^ 2) * Real.cos (θ / 2)) :=
    funext (sphericalHeightBound_def θ)
  rw [heq]
  exact continuous_const.mul
    (Real.continuous_arccos.comp
      (((continuous_const.sub (continuous_pow 2)).sqrt).mul continuous_const))

private lemma continuous_boundObj {θ : ℝ} (hθ : |θ| ≤ Real.pi) (h : ℝ) :
    Continuous (boundObj θ h) := by
  have hA : Continuous (fun z ↦ √(4 * (max h z) ^ 2 + (planarMinLength θ z) ^ 2)) :=
    ((continuous_const.mul ((continuous_const.max continuous_id).pow 2)).add
      ((continuous_planarMinLength hθ).pow 2)).sqrt
  exact hA.max (continuous_sphericalHeightBound θ)

private lemma planarMinLength_zero_right {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    planarMinLength θ 0 = |θ| := by
  rw [planarMinLength_def]
  have hsin : 0 ≤ Real.sin (|θ| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  simp [hsin]

private lemma planarMinLength_zero_left {z : ℝ} (hz : 0 ≤ z) :
    planarMinLength 0 z = 0 := by
  rw [planarMinLength_def]
  split_ifs with h
  · have hz0 : z = 0 := by
      simp only [abs_zero, zero_div, Real.sin_zero] at h
      linarith
    simp [hz0]
  · simp

private lemma planarMinLength_nonneg {θ z : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (hz0 : 0 ≤ z) :
    0 ≤ planarMinLength θ z := by
  rw [planarMinLength_def, abs_of_nonneg hθ0]
  split_ifs with h
  · have harc : Real.arcsin z ≤ θ / 2 := by
      calc Real.arcsin z ≤ Real.arcsin (Real.sin (θ / 2)) := Real.arcsin_le_arcsin h
        _ = θ / 2 := Real.arcsin_sin (by linarith) (by linarith)
    exact add_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
  · have hsin : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    positivity

private lemma hasDerivAt_planarBranch (θ : ℝ) {z : ℝ} (hz1 : -1 < z) (hz2 : z < 1) :
    HasDerivAt (fun t ↦ 2 * t + √(1 - t ^ 2) * (θ - 2 * Real.arcsin t))
      (-z / √(1 - z ^ 2) * (θ - 2 * Real.arcsin z)) z := by
  have h1z2 : 0 < 1 - z ^ 2 := by nlinarith
  have hsqrt_pos : 0 < √(1 - z ^ 2) := Real.sqrt_pos.mpr h1z2
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 z :=
    ((hasDerivAt_id z).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hsq : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * z)) z :=
    ((hasDerivAt_pow 2 z).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2)) (-(2 * z) / (2 * √(1 - z ^ 2))) z :=
    hsq.sqrt h1z2.ne'
  have harc : HasDerivAt (fun t : ℝ ↦ θ - 2 * Real.arcsin t)
      (-(2 * (√(1 - z ^ 2))⁻¹)) z :=
    (((Real.hasDerivAt_arcsin hz1.ne' hz2.ne).const_mul (2 : ℝ)).const_sub θ).congr_deriv (by ring)
  refine (h1.add (hsqrt.mul harc)).congr_deriv ?_
  field_simp [hsqrt_pos.ne']
  ring

private lemma antitoneOn_planarBranch {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    AntitoneOn (fun z ↦ 2 * z + √(1 - z ^ 2) * (θ - 2 * Real.arcsin z))
      (Icc 0 (Real.sin (θ / 2))) := by
  have hcont : ContinuousOn (fun z ↦ 2 * z + √(1 - z ^ 2) * (θ - 2 * Real.arcsin z))
      (Icc 0 (Real.sin (θ / 2))) :=
    ((continuous_const.mul continuous_id).add
      (((continuous_const.sub (continuous_pow 2)).sqrt).mul
        (continuous_const.sub (continuous_const.mul Real.continuous_arcsin)))).continuousOn
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.sin (θ / 2))) hcont ?_ ?_
  · intro z hz
    rw [interior_Icc] at hz
    have hz1 : z < 1 := lt_of_lt_of_le hz.2 (Real.sin_le_one _)
    have hd := hasDerivAt_planarBranch θ (by linarith [hz.1]) hz1
    exact hd.differentiableAt.differentiableWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    have hz1 : z < 1 := lt_of_lt_of_le hz.2 (Real.sin_le_one _)
    rw [(hasDerivAt_planarBranch θ (by linarith [hz.1]) hz1).deriv]
    have harc : Real.arcsin z ≤ θ / 2 := by
      calc Real.arcsin z ≤ Real.arcsin (Real.sin (θ / 2)) := Real.arcsin_le_arcsin hz.2.le
        _ = θ / 2 := Real.arcsin_sin (by linarith) (by linarith)
    have hsqrt_pos : 0 < √(1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz1])
    have hfrac : -z / √(1 - z ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hz.1]) hsqrt_pos.le
    exact mul_nonpos_of_nonpos_of_nonneg hfrac (by linarith)

private lemma planarMinLength_le_self {θ z : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (hz0 : 0 ≤ z) : planarMinLength θ z ≤ θ := by
  rw [planarMinLength_def, abs_of_nonneg hθ0]
  split_ifs with h
  · have hsin : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    simpa using antitoneOn_planarBranch hθ0 hθπ ⟨le_rfl, hsin⟩ ⟨hz0, h⟩ hz0
  · linarith [Real.sin_le (by linarith : 0 ≤ θ / 2)]

private lemma sphericalHeightBound_zero_right {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    sphericalHeightBound θ 0 = θ := by
  rw [sphericalHeightBound_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one,
    one_mul]
  rw [Real.arccos_cos (by linarith) (by linarith)]
  ring

private lemma sphericalHeightBound_one_right (θ : ℝ) :
    sphericalHeightBound θ 1 = Real.pi := by
  rw [sphericalHeightBound_def]
  simp [Real.arccos_zero]
  ring

private lemma sphericalHeightBound_pi_left (z : ℝ) :
    sphericalHeightBound Real.pi z = Real.pi := by
  rw [sphericalHeightBound_def, Real.cos_pi_div_two]
  simp [Real.arccos_zero]
  ring

private lemma sphericalHeightBound_ge {θ z : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    θ ≤ sphericalHeightBound θ z := by
  rw [sphericalHeightBound_def]
  have hcos : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsq : √(1 - z ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have harc := Real.arccos_le_arccos (mul_le_of_le_one_left hcos hsq)
  rw [Real.arccos_cos (by linarith) (by linarith)] at harc
  linarith

private lemma sphericalHeightBound_le_pi {θ z : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    sphericalHeightBound θ z ≤ Real.pi := by
  rw [sphericalHeightBound_def]
  have hcos : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have harc := Real.arccos_le_arccos (mul_nonneg (Real.sqrt_nonneg (1 - z ^ 2)) hcos)
  rw [Real.arccos_zero] at harc
  linarith

private lemma hasDerivAt_sphericalHeightBound {θ z : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (sphericalHeightBound θ)
      (2 * z * Real.cos (θ / 2) / (√(1 - z ^ 2) * Real.sin (sphericalHeightBound θ z / 2))) z := by
  have h1z2 : 0 < 1 - z ^ 2 := by nlinarith
  have hsqrt_pos : 0 < √(1 - z ^ 2) := Real.sqrt_pos.mpr h1z2
  have hsqrt_lt : √(1 - z ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_le : Real.cos (θ / 2) ≤ 1 := Real.cos_le_one _
  set u : ℝ := √(1 - z ^ 2) * Real.cos (θ / 2)
  have hu_pos : 0 < u := mul_pos hsqrt_pos hcos_pos
  have hu_lt : u < 1 := by nlinarith
  have hsin_eq : Real.sin (sphericalHeightBound θ z / 2) = √(1 - u ^ 2) := by
    rw [sphericalHeightBound_def]
    have hdiv : 2 * Real.arccos u / 2 = Real.arccos u := by ring
    rw [hdiv, Real.sin_arccos]
  have hden_pos : 0 < √(1 - u ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  rw [hsin_eq]
  have heq : sphericalHeightBound θ = fun t ↦
      2 * Real.arccos (√(1 - t ^ 2) * Real.cos (θ / 2)) :=
    funext (sphericalHeightBound_def θ)
  rw [heq]
  have hsq : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * z)) z :=
    ((hasDerivAt_pow 2 z).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hu_d : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2) * Real.cos (θ / 2))
      (-(2 * z) / (2 * √(1 - z ^ 2)) * Real.cos (θ / 2)) z :=
    (hsq.sqrt h1z2.ne').mul_const (Real.cos (θ / 2))
  have harc_d : HasDerivAt Real.arccos (-(1 / √(1 - u ^ 2))) u :=
    Real.hasDerivAt_arccos (by linarith) hu_lt.ne
  have hcomp := (harc_d.comp z hu_d).const_mul (2 : ℝ)
  refine hcomp.congr_deriv ?_
  field_simp [hsqrt_pos.ne', hden_pos.ne']

private lemma strictMonoOn_sphericalHeightBound_right {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ < Real.pi) :
    StrictMonoOn (sphericalHeightBound θ) (Icc 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  rw [sphericalHeightBound_def, sphericalHeightBound_def]
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsq : 1 - z₂ ^ 2 < 1 - z₁ ^ 2 := by nlinarith [hz₁.1, hz₂.1]
  have hsqrt : √(1 - z₂ ^ 2) < √(1 - z₁ ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith [hz₂.1, hz₂.2]) hsq
  have hmul : √(1 - z₂ ^ 2) * Real.cos (θ / 2) < √(1 - z₁ ^ 2) * Real.cos (θ / 2) :=
    mul_lt_mul_of_pos_right hsqrt hcos_pos
  have hlo : -1 ≤ √(1 - z₂ ^ 2) * Real.cos (θ / 2) := by
    have : 0 ≤ √(1 - z₂ ^ 2) * Real.cos (θ / 2) := mul_nonneg (Real.sqrt_nonneg _) hcos_pos.le
    linarith
  have hhi : √(1 - z₁ ^ 2) * Real.cos (θ / 2) ≤ 1 := by
    have h1 : √(1 - z₁ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    have h2 : Real.cos (θ / 2) ≤ 1 := Real.cos_le_one _
    nlinarith [Real.sqrt_nonneg (1 - z₁ ^ 2)]
  linarith [Real.arccos_lt_arccos hlo hmul hhi]

private lemma monotoneOn_sphericalHeightBound_right {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    MonotoneOn (sphericalHeightBound θ) (Icc 0 1) := by
  rcases eq_or_lt_of_le hθπ with rfl | hlt
  · intro z₁ _ z₂ _ _
    simp [sphericalHeightBound_pi_left]
  · exact (strictMonoOn_sphericalHeightBound_right hθ0 hlt).monotoneOn

private lemma strictMonoOn_sphericalHeightBound_left {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    StrictMonoOn (fun θ ↦ sphericalHeightBound θ z) (Icc 0 Real.pi) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  dsimp only
  rw [sphericalHeightBound_def, sphericalHeightBound_def]
  have hsqrt_pos : 0 < √(1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hcos : Real.cos (θ₂ / 2) < Real.cos (θ₁ / 2) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hθ₁.1])
      (by linarith [hθ₂.2, Real.pi_pos]) (by linarith)
  have hmul : √(1 - z ^ 2) * Real.cos (θ₂ / 2) < √(1 - z ^ 2) * Real.cos (θ₁ / 2) :=
    mul_lt_mul_of_pos_left hcos hsqrt_pos
  have hlo : -1 ≤ √(1 - z ^ 2) * Real.cos (θ₂ / 2) := by
    have h0 : 0 ≤ Real.cos (θ₂ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ₂.1, Real.pi_pos], by linarith [hθ₂.2]⟩
    nlinarith
  have hhi : √(1 - z ^ 2) * Real.cos (θ₁ / 2) ≤ 1 := by
    have h1 : √(1 - z ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    have h2 : Real.cos (θ₁ / 2) ≤ 1 := Real.cos_le_one _
    nlinarith
  linarith [Real.arccos_lt_arccos hlo hmul hhi]

private lemma strictMonoOn_planarMinLength_left {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    StrictMonoOn (fun θ ↦ planarMinLength θ z) (Icc 0 Real.pi) := by
  set c : ℝ := 2 * Real.arcsin z
  have hc0 : 0 ≤ c := by dsimp [c]; linarith [Real.arcsin_nonneg.mpr hz0]
  have hcπ : c ≤ Real.pi := by dsimp [c]; linarith [Real.arcsin_le_pi_div_two z]
  have hsin_c : Real.sin (c / 2) = z := by
    dsimp [c]
    have : 2 * Real.arcsin z / 2 = Real.arcsin z := by ring
    rw [this, Real.sin_arcsin (by linarith) hz1]
  have hle_case : ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ c → planarMinLength θ z = 2 * Real.sin (θ / 2) := by
    intro θ hθ0 hθc
    rw [planarMinLength_def, abs_of_nonneg hθ0]
    split_ifs with h
    · have hsin_le : Real.sin (θ / 2) ≤ z := by
        rw [← hsin_c]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have heq : Real.sin (θ / 2) = z := le_antisymm hsin_le h
      have harc : Real.arcsin z = θ / 2 := by
        rw [← heq]
        exact Real.arcsin_sin (by linarith) (by linarith)
      rw [harc, ← heq]
      ring
    · rfl
  have hge_case : ∀ {θ : ℝ}, c ≤ θ → θ ≤ Real.pi →
      planarMinLength θ z = 2 * z + √(1 - z ^ 2) * (θ - c) := by
    intro θ hθc hθπ
    rw [planarMinLength_def, abs_of_nonneg (hc0.trans hθc)]
    have h : z ≤ Real.sin (θ / 2) := by
      rw [← hsin_c]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    simp only [h, ↓reduceIte, c]
  have hlt_le : ∀ {θ₁ θ₂ : ℝ}, 0 ≤ θ₁ → θ₁ < θ₂ → θ₂ ≤ c →
      planarMinLength θ₁ z < planarMinLength θ₂ z := by
    intro θ₁ θ₂ h1 hlt h2
    rw [hle_case h1 (hlt.le.trans h2), hle_case (h1.trans hlt.le) h2]
    have hsin := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith : -(Real.pi / 2) ≤ θ₁ / 2) (by linarith : θ₂ / 2 ≤ Real.pi / 2)
      (by linarith : θ₁ / 2 < θ₂ / 2)
    linarith
  have hlt_ge : ∀ {θ₁ θ₂ : ℝ}, c ≤ θ₁ → θ₁ < θ₂ → θ₂ ≤ Real.pi →
      planarMinLength θ₁ z < planarMinLength θ₂ z := by
    intro θ₁ θ₂ h1 hlt h2
    rw [hge_case h1 (hlt.le.trans h2), hge_case (h1.trans hlt.le) h2]
    have hc_lt : c < Real.pi := lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2)
    have hz_lt : z < 1 := by
      by_contra hge
      have hz_eq : z = 1 := le_antisymm hz1 (not_lt.mp hge)
      have : c = Real.pi := by dsimp [c]; rw [hz_eq, Real.arcsin_one]; ring
      linarith
    have hsqrt_pos : 0 < √(1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    nlinarith
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  by_cases h2c : θ₂ ≤ c
  · exact hlt_le hθ₁.1 hlt h2c
  · by_cases h1c : c ≤ θ₁
    · exact hlt_ge h1c hlt hθ₂.2
    · exact (hlt_le hθ₁.1 (not_le.mp h1c) le_rfl).trans (hlt_ge le_rfl (not_le.mp h2c) hθ₂.2)

/-! ### Part 1: Proof of `G(θ, h) ≤ F(θ, h)` -/

private lemma weighted_sq_sum_ge {θ z : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    θ ^ 2 ≤ Real.cos (θ / 2) ^ 2 * planarMinLength θ z ^ 2 +
      Real.sin (θ / 2) ^ 2 * sphericalHeightBound θ z ^ 2 := by
  let H : ℝ → ℝ := fun t ↦
    Real.cos (θ / 2) ^ 2 * planarMinLength θ t ^ 2 +
      Real.sin (θ / 2) ^ 2 * sphericalHeightBound θ t ^ 2
  have hH0 : H 0 = θ ^ 2 := by
    dsimp [H]
    rw [planarMinLength_zero_right (by rw [abs_of_pos hθ0]; exact hθπ.le), abs_of_pos hθ0,
      sphericalHeightBound_zero_right hθ0.le hθπ.le]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  let c : ℝ := Real.sin (θ / 2)
  have hc_pos : 0 < c := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc_lt : c < 1 := by
    dsimp [c]
    simpa [Real.sin_pi_div_two] using Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith : -(Real.pi / 2) ≤ θ / 2) le_rfl (by linarith : θ / 2 < Real.pi / 2)
  let ℓ₀ : ℝ → ℝ := fun t ↦ 2 * t + √(1 - t ^ 2) * (θ - 2 * Real.arcsin t)
  let H₀ : ℝ → ℝ := fun t ↦
    Real.cos (θ / 2) ^ 2 * ℓ₀ t ^ 2 + Real.sin (θ / 2) ^ 2 * sphericalHeightBound θ t ^ 2
  have hH_eq_H₀ : ∀ t ∈ Icc (0 : ℝ) c, H t = H₀ t := by
    intro t ht
    dsimp [H, H₀, ℓ₀]
    rw [planarMinLength_def, abs_of_pos hθ0]
    have htc : t ≤ Real.sin (θ / 2) := ht.2
    simp only [htc, ↓reduceIte]
  have hH₀_cont : ContinuousOn H₀ (Icc 0 c) := by
    have hℓ₀_cont : Continuous ℓ₀ :=
      (continuous_const.mul continuous_id).add
        (((continuous_const.sub (continuous_pow 2)).sqrt).mul
          (continuous_const.sub (continuous_const.mul Real.continuous_arcsin)))
    exact ((continuous_const.mul (hℓ₀_cont.pow 2)).add
      (continuous_const.mul ((continuous_sphericalHeightBound θ).pow 2))).continuousOn
  have hH₀_deriv : ∀ t ∈ Ioo (0 : ℝ) c,
      HasDerivAt H₀
        (2 * t / √(1 - t ^ 2) *
          (-(Real.cos (θ / 2) ^ 2 * ℓ₀ t * (θ - 2 * Real.arcsin t)) +
            2 * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) *
              (sphericalHeightBound θ t / Real.sin (sphericalHeightBound θ t / 2)))) t := by
    intro t ht
    have ht1 : t < 1 := ht.2.trans hc_lt
    have hd1 := ((hasDerivAt_planarBranch θ (by linarith [ht.1]) ht1).pow 2).const_mul
      (Real.cos (θ / 2) ^ 2)
    have hd2 := ((hasDerivAt_sphericalHeightBound hθ0 hθπ ht.1 ht1).pow 2).const_mul
      (Real.sin (θ / 2) ^ 2)
    have hsqrt_pos : 0 < √(1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht1])
    have hB_ge := sphericalHeightBound_ge (z := t) hθ0.le hθπ.le
    have hB_le := sphericalHeightBound_le_pi (z := t) hθ0.le hθπ.le
    have hsinB_pos : 0 < Real.sin (sphericalHeightBound θ t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    refine (hd1.add hd2).congr_deriv ?_
    field_simp [hsqrt_pos.ne', hsinB_pos.ne']
    ring
  have hH₀_mono : MonotoneOn H₀ (Icc 0 c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c) hH₀_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hH₀_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hH₀_deriv t ht).deriv]
      have ht1 : t < 1 := ht.2.trans hc_lt
      have hsqrt_pos : 0 < √(1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht1])
      refine mul_nonneg (div_nonneg (by linarith [ht.1]) hsqrt_pos.le) ?_
      have hℓ_eq : ℓ₀ t = planarMinLength θ t := by
        rw [planarMinLength_def, abs_of_pos hθ0]
        have htc : t ≤ Real.sin (θ / 2) := ht.2.le
        simp only [htc, ↓reduceIte, ℓ₀]
      have hℓ_nonneg : 0 ≤ ℓ₀ t := hℓ_eq ▸ planarMinLength_nonneg hθ0.le hθπ.le ht.1.le
      have hℓ_le : ℓ₀ t ≤ θ := hℓ_eq ▸ planarMinLength_le_self hθ0.le hθπ.le ht.1.le
      have harc_nonneg : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.mpr ht.1.le
      have harc_le : Real.arcsin t ≤ θ / 2 := by
        calc Real.arcsin t ≤ Real.arcsin (Real.sin (θ / 2)) := Real.arcsin_le_arcsin ht.2.le
          _ = θ / 2 := Real.arcsin_sin (by linarith) (by linarith)
      have hprod_le : ℓ₀ t * (θ - 2 * Real.arcsin t) ≤ θ ^ 2 := by nlinarith
      have hB_ge := sphericalHeightBound_ge (z := t) hθ0.le hθπ.le
      have hB_le := sphericalHeightBound_le_pi (z := t) hθ0.le hθπ.le
      have hratio : θ / Real.sin (θ / 2) ≤
          sphericalHeightBound θ t / Real.sin (sphericalHeightBound θ t / 2) := by
        have hmono_r := strictMonoOn_div_sin.monotoneOn
          (⟨by linarith, by linarith⟩ : θ / 2 ∈ Ioc 0 (Real.pi / 2))
          (⟨by linarith, by linarith⟩ : sphericalHeightBound θ t / 2 ∈ Ioc 0 (Real.pi / 2))
          (by linarith)
        have h1 : θ / 2 / Real.sin (θ / 2) = (θ / Real.sin (θ / 2)) / 2 := by ring
        have h2 : sphericalHeightBound θ t / 2 / Real.sin (sphericalHeightBound θ t / 2) =
            (sphericalHeightBound θ t / Real.sin (sphericalHeightBound θ t / 2)) / 2 := by ring
        linarith
      have hcos_pos : 0 < Real.cos (θ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hterm2 : 2 * θ * Real.sin (θ / 2) * Real.cos (θ / 2) ≤
          2 * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) *
            (sphericalHeightBound θ t / Real.sin (sphericalHeightBound θ t / 2)) := by
        have hmul := mul_le_mul_of_nonneg_left hratio
          (by positivity : 0 ≤ 2 * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2))
        have hsimp : 2 * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) * (θ / Real.sin (θ / 2)) =
            2 * θ * Real.sin (θ / 2) * Real.cos (θ / 2) := by
          field_simp [hc_pos.ne']
        linarith
      have hkey : 0 ≤ -(Real.cos (θ / 2) ^ 2 * θ ^ 2) +
          2 * θ * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have hfac : -(Real.cos (θ / 2) ^ 2 * θ ^ 2) + 2 * θ * Real.sin (θ / 2) * Real.cos (θ / 2) =
            θ * Real.cos (θ / 2) * (2 * Real.sin (θ / 2) - θ * Real.cos (θ / 2)) := by ring
        rw [hfac]
        exact mul_nonneg (by positivity) (two_sin_sub_mul_cos_nonneg hθ0.le hθπ.le)
      nlinarith [sq_nonneg (Real.cos (θ / 2))]
  change θ ^ 2 ≤ H z
  rw [← hH0]
  by_cases hzc : z ≤ c
  · rw [hH_eq_H₀ 0 ⟨le_rfl, hc_pos.le⟩, hH_eq_H₀ z ⟨hz0, hzc⟩]
    exact hH₀_mono ⟨le_rfl, hc_pos.le⟩ ⟨hz0, hzc⟩ hz0
  · have hcz : c ≤ z := le_of_not_ge hzc
    have hH0_le_Hc : H 0 ≤ H c := by
      rw [hH_eq_H₀ 0 ⟨le_rfl, hc_pos.le⟩, hH_eq_H₀ c ⟨hc_pos.le, le_rfl⟩]
      exact hH₀_mono ⟨le_rfl, hc_pos.le⟩ ⟨hc_pos.le, le_rfl⟩ hc_pos.le
    refine hH0_le_Hc.trans ?_
    dsimp [H]
    have hℓ_c : planarMinLength θ c = 2 * c := by
      rw [planarMinLength_def, abs_of_pos hθ0]
      simp only [le_rfl, ↓reduceIte, Real.arcsin_sin (by linarith : -(Real.pi / 2) ≤ θ / 2)
        (by linarith : θ / 2 ≤ Real.pi / 2), c]
      ring
    have hℓ_z : planarMinLength θ z = 2 * c := by
      rw [planarMinLength_def, abs_of_pos hθ0]
      simp only [hzc, ↓reduceIte, c]
    rw [hℓ_c, hℓ_z]
    have hB_mono :=
      monotoneOn_sphericalHeightBound_right hθ0.le hθπ.le ⟨hc_pos.le, hc_lt.le⟩ ⟨hz0, hz1⟩ hcz
    have hB_nonneg : 0 ≤ sphericalHeightBound θ c :=
      hθ0.le.trans (sphericalHeightBound_ge hθ0.le hθπ.le)
    have hB_sq : sphericalHeightBound θ c ^ 2 ≤ sphericalHeightBound θ z ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.sin (θ / 2))]

/-- Comparison between the angular-height lower bound $G(\theta, h)$ and the sharper lower
bound $F(\theta, h)$: $G(\theta, h) \le F(\theta, h)$ for $\theta \in [0, \pi]$ and $h \ge 0$
(`On_Ulam_s_segment_motion_problem.tex:413-577`). -/
theorem angularHeightLowerBound_le_sharperLowerBound {θ h : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (hh : 0 ≤ h) :
    angularHeightLowerBound θ h ≤ sharperLowerBound θ h := by
  refine le_sharperLowerBound fun z hz ↦ ?_
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · rw [angularHeightLowerBound_def]
    have hG : √(0 ^ 2 + 4 * h ^ 2 * Real.cos (0 / 2) ^ 2) = 2 * h := by
      have : (0 : ℝ) ^ 2 + 4 * h ^ 2 * Real.cos (0 / 2) ^ 2 = (2 * h) ^ 2 := by simp; ring
      rw [this, Real.sqrt_sq (by linarith)]
    rw [hG]
    refine le_max_of_le_left ?_
    have hm : h ≤ max h z := le_max_left h z
    have hle : (2 * h) ^ 2 ≤ 4 * max h z ^ 2 + planarMinLength 0 z ^ 2 := by
      nlinarith [sq_nonneg (planarMinLength 0 z)]
    exact (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt hle)
  rcases eq_or_lt_of_le hθπ with rfl | hθ_lt
  · rw [angularHeightLowerBound_def]
    have hG : √(Real.pi ^ 2 + 4 * h ^ 2 * Real.cos (Real.pi / 2) ^ 2) = Real.pi := by
      simp [Real.cos_pi_div_two, Real.sqrt_sq Real.pi_pos.le]
    rw [hG]
    exact le_max_of_le_right (sphericalHeightBound_pi_left z).ge
  by_contra hlt
  push Not at hlt
  set R : ℝ := angularHeightLowerBound θ h
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    rw [angularHeightLowerBound_def]
    exact Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = θ ^ 2 + 4 * h ^ 2 * Real.cos (θ / 2) ^ 2 := by
    dsimp [R]
    rw [angularHeightLowerBound_def, Real.sq_sqrt (by positivity)]
  have hA_lt : √(4 * (max h z) ^ 2 + planarMinLength θ z ^ 2) < R :=
    lt_of_le_of_lt (le_max_left _ _) hlt
  have hB_lt : sphericalHeightBound θ z < R := lt_of_le_of_lt (le_max_right _ _) hlt
  have hA_sq : 4 * h ^ 2 + planarMinLength θ z ^ 2 < R ^ 2 := by
    have hsq : √(4 * (max h z) ^ 2 + planarMinLength θ z ^ 2) ^ 2 < R ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg (4 * (max h z) ^ 2 + planarMinLength θ z ^ 2)])
        hA_lt
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hm : h ≤ max h z := le_max_left h z
    nlinarith
  have hB_sq : sphericalHeightBound θ z ^ 2 < R ^ 2 := by
    have hB_nonneg : 0 ≤ sphericalHeightBound θ z :=
      hθ_pos.le.trans (sphericalHeightBound_ge hθ_pos.le hθ_lt.le)
    exact sq_lt_sq' (by linarith) hB_lt
  have hcos_pos : 0 < Real.cos (θ / 2) ^ 2 :=
    sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hsin_pos : 0 < Real.sin (θ / 2) ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hcomb : Real.cos (θ / 2) ^ 2 * (4 * h ^ 2 + planarMinLength θ z ^ 2) +
      Real.sin (θ / 2) ^ 2 * sphericalHeightBound θ z ^ 2 <
      (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2) * R ^ 2 := by
    nlinarith
  rw [Real.cos_sq_add_sin_sq (θ / 2), one_mul, hR_sq] at hcomb
  linarith [weighted_sq_sum_ge hθ_pos hθ_lt hz.1 hz.2]

/-! ### Part 2: Boundary Values and Monotonicity of `G(θ, h)` -/

/-- At $\theta = 0$ and $h \ge 0$, $G(0, h) = 2h$
(`On_Ulam_s_segment_motion_problem.tex:177`). -/
theorem angularHeightLowerBound_zero_left {h : ℝ} (hh : 0 ≤ h) :
    angularHeightLowerBound 0 h = 2 * h := by
  rw [angularHeightLowerBound_def]
  have : (0 : ℝ) ^ 2 + 4 * h ^ 2 * Real.cos (0 / 2) ^ 2 = (2 * h) ^ 2 := by simp; ring
  rw [this, Real.sqrt_sq (by linarith)]

/-- At $h = 0$, $G(\theta, 0) = |\theta|$
(`On_Ulam_s_segment_motion_problem.tex:177`). -/
theorem angularHeightLowerBound_zero_right (θ : ℝ) :
    angularHeightLowerBound θ 0 = |θ| := by
  rw [angularHeightLowerBound_def]
  simp [Real.sqrt_sq_eq_abs]

/-- At $\theta = \pi$, $G(\pi, h) = \pi$
(`On_Ulam_s_segment_motion_problem.tex:177`). -/
theorem angularHeightLowerBound_pi_left (h : ℝ) :
    angularHeightLowerBound Real.pi h = Real.pi := by
  rw [angularHeightLowerBound_def, Real.cos_pi_div_two]
  simp [Real.sqrt_sq Real.pi_pos.le]

/-- For each fixed $\theta \in (-\pi, \pi)$, $h \mapsto G(\theta, h)$ is strictly increasing on
$[0, \infty)$ (`On_Ulam_s_segment_motion_problem.tex:179`). -/
theorem strictMonoOn_angularHeightLowerBound_right {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    StrictMonoOn (angularHeightLowerBound θ) (Ici 0) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  rw [angularHeightLowerBound_def, angularHeightLowerBound_def]
  have hcos_pos : 0 < Real.cos (θ / 2) ^ 2 :=
    sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  have hsq : h₁ ^ 2 < h₂ ^ 2 := by nlinarith [mem_Ici.mp hh₁, mem_Ici.mp hh₂]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- For each fixed $h \in [0, 1]$, $\theta \mapsto G(\theta, h)$ is strictly increasing on
$[0, \pi]$ (`On_Ulam_s_segment_motion_problem.tex:179`). -/
theorem strictMonoOn_angularHeightLowerBound_left {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    StrictMonoOn (fun θ ↦ angularHeightLowerBound θ h) (Icc 0 Real.pi) := by
  let q : ℝ → ℝ := fun θ ↦ θ ^ 2 + 4 * h ^ 2 * Real.cos (θ / 2) ^ 2
  have hq_mono : StrictMonoOn q (Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) (by fun_prop) ?_
    intro θ hθ
    rw [interior_Icc] at hθ
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := by
      simpa using (hasDerivAt_id θ).div_const 2
    have hcos_d : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ :=
      hdiv.cos
    have hq_d : HasDerivAt q (2 * (θ - h ^ 2 * Real.sin θ)) θ := by
      refine ((hasDerivAt_pow 2 θ).add ((hcos_d.pow 2).const_mul (4 * h ^ 2))).congr_deriv ?_
      have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have := Real.sin_two_mul (θ / 2)
        have h2t : 2 * (θ / 2) = θ := by ring
        rwa [h2t] at this
      rw [hsin2]
      ring
    rw [hq_d.deriv]
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hsin_lt : Real.sin θ < θ := Real.sin_lt hθ.1
    have hh2 : h ^ 2 ≤ 1 := by nlinarith
    nlinarith
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  dsimp only
  rw [angularHeightLowerBound_def, angularHeightLowerBound_def]
  exact Real.sqrt_lt_sqrt (by positivity) (hq_mono hθ₁ hθ₂ hlt)

/-- For $h > 1$, $\theta \mapsto G(\theta, h)$ is not nondecreasing on $[0, \pi]$
(`On_Ulam_s_segment_motion_problem.tex:179`). -/
theorem not_monotoneOn_angularHeightLowerBound_left {h : ℝ} (hh : 1 < h) :
    ¬ MonotoneOn (fun θ ↦ angularHeightLowerBound θ h) (Icc 0 Real.pi) := by
  intro hmono
  set x : ℝ := min 1 (1 - h⁻¹)
  have hx_pos : 0 < x := lt_min one_pos (by linarith [inv_lt_one_of_one_lt₀ hh])
  have hx_le1 : x ≤ 1 := min_le_left _ _
  have hx_le_inv : x ≤ 1 - h⁻¹ := min_le_right _ _
  have hsin_ge : x * (1 - x / 2) ≤ Real.sin x := by linarith [sin_ge_sub_half_sq hx_pos.le]
  have h1_sub : h⁻¹ < 1 - x / 2 := by linarith [inv_lt_one_of_one_lt₀ hh]
  have hx_lt_hsin : x < h * Real.sin x := by
    have h2 : x * h⁻¹ < Real.sin x :=
      (mul_lt_mul_of_pos_left h1_sub hx_pos).trans_le hsin_ge
    have hh_pos : 0 < h := by linarith
    have h3 : h * (x * h⁻¹) < h * Real.sin x := mul_lt_mul_of_pos_left h2 hh_pos
    have h4 : h * (x * h⁻¹) = x := by field_simp [hh_pos.ne']
    linarith
  set θ : ℝ := 2 * x
  have hθ_mem : θ ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith [Real.pi_gt_three]⟩
  have hle := hmono ⟨le_rfl, Real.pi_pos.le⟩ hθ_mem (by linarith)
  dsimp only at hle
  rw [angularHeightLowerBound_zero_left (by linarith), angularHeightLowerBound_def] at hle
  have hlt : θ ^ 2 + 4 * h ^ 2 * Real.cos (θ / 2) ^ 2 < (2 * h) ^ 2 := by
    have hθ2 : θ / 2 = x := by dsimp [θ]; ring
    rw [hθ2]
    have hsq : x ^ 2 < (h * Real.sin x) ^ 2 := sq_lt_sq' (by linarith) hx_lt_hsin
    have hsc := Real.sin_sq_add_cos_sq x
    dsimp [θ]
    nlinarith
  have hG_lt : √(θ ^ 2 + 4 * h ^ 2 * Real.cos (θ / 2) ^ 2) < 2 * h := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * h)]
    exact Real.sqrt_lt_sqrt (by positivity) hlt
  linarith

/-- For $h > 1$, $\theta \mapsto G(\theta, h)$ is not nonincreasing on $[0, \pi]$
(`On_Ulam_s_segment_motion_problem.tex:179`). -/
theorem not_antitoneOn_angularHeightLowerBound_left {h : ℝ} (hh : 1 < h) :
    ¬ AntitoneOn (fun θ ↦ angularHeightLowerBound θ h) (Icc 0 Real.pi) := by
  intro hanti
  set ε : ℝ := (h ^ 2 + 1)⁻¹
  have hden_gt : (2 : ℝ) < h ^ 2 + 1 := by nlinarith
  have hε_pos : 0 < ε := inv_pos.mpr (by linarith)
  have hε_lt : ε < 1 / 2 := by
    rw [inv_lt_comm₀ (by linarith) (by positivity)]
    linarith
  set θ : ℝ := Real.pi - ε
  have hθ_mem : θ ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [Real.pi_gt_three], by linarith⟩
  have hle := hanti hθ_mem ⟨Real.pi_pos.le, le_rfl⟩ (by linarith)
  dsimp only at hle
  rw [angularHeightLowerBound_pi_left, angularHeightLowerBound_def] at hle
  have hcos_eq : Real.cos (θ / 2) = Real.sin (ε / 2) := by
    have : θ / 2 = Real.pi / 2 - ε / 2 := by dsimp [θ]; ring
    rw [this, Real.cos_pi_div_two_sub]
  have hsin_le : Real.sin (ε / 2) ≤ ε / 2 := Real.sin_le (by linarith)
  have hsin_nonneg : 0 ≤ Real.sin (ε / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
  have hcos_sq : Real.cos (θ / 2) ^ 2 ≤ (ε / 2) ^ 2 := by rw [hcos_eq]; nlinarith
  have hε_mul : (h ^ 2 + 1) * ε = 1 := mul_inv_cancel₀ (by linarith)
  have hlt : θ ^ 2 + 4 * h ^ 2 * Real.cos (θ / 2) ^ 2 < Real.pi ^ 2 := by
    have h1 : 4 * h ^ 2 * Real.cos (θ / 2) ^ 2 ≤ h ^ 2 * ε ^ 2 := by nlinarith
    have h2 : h ^ 2 * ε ^ 2 < ε := by
      have : h ^ 2 * ε < 1 := by nlinarith
      nlinarith
    dsimp [θ]
    nlinarith [Real.pi_gt_three]
  have hG_lt : √(θ ^ 2 + 4 * h ^ 2 * Real.cos (θ / 2) ^ 2) < Real.pi := by
    rw [← Real.sqrt_sq Real.pi_pos.le]
    exact Real.sqrt_lt_sqrt (by positivity) hlt
  linarith

/-! ### Part 3: Attainment, Boundary Values, and Monotonicity of `F(θ, h)` -/

private lemma exists_minimizer_sharperLowerBound_abs {θ h : ℝ} (hθ : |θ| ≤ Real.pi) :
    ∃ z ∈ Icc (0 : ℝ) 1, sharperLowerBound θ h = boundObj θ h z := by
  obtain ⟨z, hz, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
      (continuous_boundObj hθ h).continuousOn
  exact ⟨z, hz, le_antisymm (sharperLowerBound_le hz) (le_sharperLowerBound fun w hw ↦ hmin hw)⟩

/-- The infimum defining `sharperLowerBound` $F(\theta, h)$ is attained on $[0, 1]$ by continuity
on a compact interval for every $\theta \in [0, \pi]$ and $h \in \mathbb{R}$
(`On_Ulam_s_segment_motion_problem.tex:430-435`). -/
theorem exists_minimizer_sharperLowerBound {θ h : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    ∃ z ∈ Icc (0 : ℝ) 1, sharperLowerBound θ h =
      max (√(4 * (max h z) ^ 2 + (planarMinLength θ z) ^ 2)) (sphericalHeightBound θ z) :=
  exists_minimizer_sharperLowerBound_abs (by rw [abs_of_nonneg hθ0]; exact hθπ)

/-- At $h = 0$ and $|\theta| \le \pi$, $F(\theta, 0) = |\theta|$
(`On_Ulam_s_segment_motion_problem.tex:770`). -/
theorem sharperLowerBound_zero_right {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    sharperLowerBound θ 0 = |θ| := by
  suffices ∀ {φ : ℝ}, 0 ≤ φ → φ ≤ Real.pi → sharperLowerBound φ 0 = φ by
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0]
      exact this h0 (by rwa [abs_of_nonneg h0] at hθ)
    · rw [abs_of_nonpos h0, ← sharperLowerBound_neg_left]
      exact this (by linarith) (by rwa [abs_of_nonpos h0] at hθ)
  intro φ hφ0 hφπ
  apply le_antisymm
  · refine (sharperLowerBound_le ⟨le_rfl, zero_le_one⟩).trans_eq ?_
    dsimp [boundObj]
    rw [max_self, planarMinLength_zero_right (by rw [abs_of_nonneg hφ0]; exact hφπ),
      abs_of_nonneg hφ0, sphericalHeightBound_zero_right hφ0 hφπ]
    simp [Real.sqrt_sq hφ0]
  · exact le_sharperLowerBound fun _ _ ↦
      le_max_of_le_right (sphericalHeightBound_ge hφ0 hφπ)

/-- At $\theta = 0$ and $h \ge 0$, $F(0, h) = 2h$
(`On_Ulam_s_segment_motion_problem.tex:770`). -/
theorem sharperLowerBound_zero_left {h : ℝ} (hh : 0 ≤ h) :
    sharperLowerBound 0 h = 2 * h := by
  apply le_antisymm
  · refine (sharperLowerBound_le ⟨le_rfl, zero_le_one⟩).trans_eq ?_
    dsimp [boundObj]
    rw [max_eq_left hh, planarMinLength_zero_left le_rfl,
      sphericalHeightBound_zero_right le_rfl Real.pi_pos.le]
    have h4 : 4 * h ^ 2 + (0 : ℝ) ^ 2 = (2 * h) ^ 2 := by ring
    rw [h4, Real.sqrt_sq (by linarith), max_eq_left (by linarith)]
  · refine le_sharperLowerBound fun z _ ↦ le_max_of_le_left ?_
    have hm : h ≤ max h z := le_max_left h z
    have hsq : (2 * h) ^ 2 ≤ 4 * (max h z) ^ 2 + planarMinLength 0 z ^ 2 := by
      nlinarith [sq_nonneg (planarMinLength 0 z)]
    exact (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- At $\theta = \pi$ and $h \ge 0$, $F(\pi, h) = \max\{\pi, 2\sqrt{h^2 + 1}\}$
(`On_Ulam_s_segment_motion_problem.tex:770`). -/
theorem sharperLowerBound_pi_left {h : ℝ} (hh : 0 ≤ h) :
    sharperLowerBound Real.pi h = max Real.pi (2 * √(h ^ 2 + 1)) := by
  have hℓ_ge2 : ∀ z ∈ Icc (0 : ℝ) 1, 2 ≤ planarMinLength Real.pi z := by
    intro z hz
    rw [planarMinLength_def, abs_of_pos Real.pi_pos, Real.sin_pi_div_two]
    simp only [hz.2, ↓reduceIte]
    have hanti := antitoneOn_planarBranch Real.pi_pos.le le_rfl
    rw [Real.sin_pi_div_two] at hanti
    simpa [Real.arcsin_one] using hanti hz ⟨zero_le_one, le_rfl⟩ hz.2
  have hℓ_one : planarMinLength Real.pi 1 = 2 := by
    rw [planarMinLength_def, abs_of_pos Real.pi_pos, Real.sin_pi_div_two]
    simp [Real.arcsin_one]
  apply le_antisymm
  · refine (sharperLowerBound_le ⟨zero_le_one, le_rfl⟩).trans ?_
    dsimp [boundObj]
    rw [hℓ_one, sphericalHeightBound_pi_left, max_comm]
    refine max_le (le_max_left _ _) ?_
    by_cases hh1 : h ≤ 1
    · refine le_max_of_le_left ?_
      rw [max_eq_right hh1]
      have h8 : √(4 * (1 : ℝ) ^ 2 + 2 ^ 2) ≤ 3 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith [Real.pi_gt_three]
    · refine le_max_of_le_right ?_
      rw [max_eq_left (le_of_not_ge hh1)]
      have h4 : 4 * h ^ 2 + 2 ^ 2 = 2 ^ 2 * (h ^ 2 + 1) := by ring
      rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  · refine le_sharperLowerBound fun z hz ↦ ?_
    dsimp [boundObj]
    rw [sphericalHeightBound_pi_left]
    refine max_le (le_max_right _ _) (le_max_of_le_left ?_)
    have hm : h ≤ max h z := le_max_left h z
    have h2 : 2 ≤ planarMinLength Real.pi z := hℓ_ge2 z hz
    have h4 : 2 * √(h ^ 2 + 1) = √(4 * h ^ 2 + 4) := by
      have : 4 * h ^ 2 + 4 = 2 ^ 2 * (h ^ 2 + 1) := by ring
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4]
    exact Real.sqrt_le_sqrt (by nlinarith)

/-- For every fixed $\theta$, $h \mapsto F(\theta, h)$ is nondecreasing on $[0, \infty)$
(`On_Ulam_s_segment_motion_problem.tex:768`). -/
theorem monotoneOn_sharperLowerBound_right (θ : ℝ) :
    MonotoneOn (sharperLowerBound θ) (Ici 0) := by
  intro h₁ hh₁ h₂ hh₂ hle
  refine le_sharperLowerBound fun z hz ↦ (sharperLowerBound_le hz).trans ?_
  refine max_le_max ?_ le_rfl
  have hm : max h₁ z ≤ max h₂ z := max_le_max hle le_rfl
  have hm0 : 0 ≤ max h₁ z := le_max_of_le_left hh₁
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma four_sq_add_planarMinLength_sq_lt_sphericalHeightBound_sq {θ z : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    4 * z ^ 2 + planarMinLength θ z ^ 2 < sphericalHeightBound θ z ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ sphericalHeightBound θ t ^ 2 - 4 * t ^ 2 - planarMinLength θ t ^ 2
  suffices 0 < g z by dsimp [g] at this; linarith
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [sphericalHeightBound_zero_right hθ0.le hθπ.le,
      planarMinLength_zero_right (by rw [abs_of_pos hθ0]; exact hθπ.le), abs_of_pos hθ0]
    ring
  let c : ℝ := Real.sin (θ / 2)
  have hc_pos : 0 < c := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc_lt : c < 1 := by
    dsimp [c]
    simpa [Real.sin_pi_div_two] using Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith : -(Real.pi / 2) ≤ θ / 2) le_rfl (by linarith : θ / 2 < Real.pi / 2)
  let ℓ₀ : ℝ → ℝ := fun t ↦ 2 * t + √(1 - t ^ 2) * (θ - 2 * Real.arcsin t)
  let g₀ : ℝ → ℝ := fun t ↦ sphericalHeightBound θ t ^ 2 - 4 * t ^ 2 - ℓ₀ t ^ 2
  have hg_eq_g₀ : ∀ t ∈ Icc (0 : ℝ) c, g t = g₀ t := by
    intro t ht
    dsimp [g, g₀, ℓ₀]
    rw [planarMinLength_def, abs_of_pos hθ0]
    have htc : t ≤ Real.sin (θ / 2) := ht.2
    simp only [htc, ↓reduceIte]
  have hg₀_cont : ContinuousOn g₀ (Icc 0 c) := by
    have hℓ₀_cont : Continuous ℓ₀ :=
      (continuous_const.mul continuous_id).add
        (((continuous_const.sub (continuous_pow 2)).sqrt).mul
          (continuous_const.sub (continuous_const.mul Real.continuous_arcsin)))
    exact ((((continuous_sphericalHeightBound θ).pow 2).sub
      (continuous_const.mul (continuous_pow 2))).sub (hℓ₀_cont.pow 2)).continuousOn
  have hg₀_mono : StrictMonoOn g₀ (Icc 0 c) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 c) hg₀_cont ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht1 : t < 1 := ht.2.trans hc_lt
    have hsqrt_pos : 0 < √(1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht1])
    have hB_ge := sphericalHeightBound_ge (z := t) hθ0.le hθπ.le
    have hB_le := sphericalHeightBound_le_pi (z := t) hθ0.le hθπ.le
    have hsinB_pos : 0 < Real.sin (sphericalHeightBound θ t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hdg₀ : HasDerivAt g₀
        (2 * t / √(1 - t ^ 2) *
          (2 * Real.cos (θ / 2) *
              (sphericalHeightBound θ t / Real.sin (sphericalHeightBound θ t / 2)) -
            4 * √(1 - t ^ 2) + ℓ₀ t * (θ - 2 * Real.arcsin t))) t := by
      have hd1 := (hasDerivAt_sphericalHeightBound hθ0 hθπ ht.1 ht1).pow 2
      have hd2 := (hasDerivAt_pow 2 t).const_mul (4 : ℝ)
      have hd3 := (hasDerivAt_planarBranch θ (by linarith [ht.1]) ht1).pow 2
      refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
      field_simp [hsqrt_pos.ne', hsinB_pos.ne']
      ring
    rw [hdg₀.deriv]
    refine mul_pos (div_pos (by linarith [ht.1]) hsqrt_pos) ?_
    set α : ℝ := Real.arcsin t
    set β : ℝ := θ / 2
    have hα_pos : 0 < α := Real.arcsin_pos.mpr ht.1
    have hα_lt_β : α < β := by
      have h1 := Real.arcsin_lt_arcsin (by linarith [ht.1]) ht.2 hc_lt.le
      have h2 : Real.arcsin c = β := Real.arcsin_sin (by linarith) (by linarith)
      linarith
    have hβ_lt : β < Real.pi / 2 := by dsimp [β]; linarith
    have ht_eq : t = Real.sin α := (Real.sin_arcsin (by linarith [ht.1]) ht1.le).symm
    have hcos_α_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsqrt_eq : √(1 - t ^ 2) = Real.cos α := by
      rw [ht_eq]
      have h1 : 1 - Real.sin α ^ 2 = Real.cos α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
      rw [h1, Real.sqrt_sq hcos_α_pos.le]
    have hℓ_val : ℓ₀ t * (θ - 2 * α) =
        4 * ((β - α) * Real.sin α + (β - α) ^ 2 * Real.cos α) := by
      dsimp [ℓ₀]
      rw [hsqrt_eq]
      have harc_eq : Real.arcsin t = α := rfl
      rw [harc_eq, ht_eq]
      have hθ2β : θ = 2 * β := by dsimp [β]; ring
      rw [hθ2β]
      ring
    have hratio : 2 * (β / Real.sin β) ≤
        sphericalHeightBound θ t / Real.sin (sphericalHeightBound θ t / 2) := by
      have hβ_le_B : β ≤ sphericalHeightBound θ t / 2 := by dsimp [β]; linarith
      have hmono_r := strictMonoOn_div_sin.monotoneOn
        (⟨by linarith, by linarith⟩ : β ∈ Ioc 0 (Real.pi / 2))
        (⟨by linarith, by linarith⟩ : sphericalHeightBound θ t / 2 ∈ Ioc 0 (Real.pi / 2))
        hβ_le_B
      have h2 : sphericalHeightBound θ t / 2 / Real.sin (sphericalHeightBound θ t / 2) =
          (sphericalHeightBound θ t / Real.sin (sphericalHeightBound θ t / 2)) / 2 := by ring
      linarith
    have hcos_β_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ_lt⟩
    let f : ℝ → ℝ := fun u ↦ -Real.cos u + (β - u) * Real.sin u + (β - u) ^ 2 * Real.cos u
    have hf_anti : StrictAntiOn f (Icc 0 β) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 β) (by fun_prop) ?_
      intro u hu
      rw [interior_Icc] at hu
      have hdf : HasDerivAt f (-((β - u) * Real.cos u + (β - u) ^ 2 * Real.sin u)) u := by
        have hsub : HasDerivAt (fun s ↦ β - s) (-1) u :=
          ((hasDerivAt_id u).const_sub β).congr_deriv (by ring)
        refine ((((Real.hasDerivAt_cos u).neg).add (hsub.mul (Real.hasDerivAt_sin u))).add
          ((hsub.pow 2).mul (Real.hasDerivAt_cos u))).congr_deriv ?_
        simp only [Pi.pow_apply]
        ring
      rw [hdf.deriv]
      have hcu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2])
      nlinarith [hu.2]
    have hf_gt : -Real.cos β < f α := by
      simpa [f] using hf_anti ⟨hα_pos.le, hα_lt_β.le⟩ ⟨by linarith, le_rfl⟩ hα_lt_β
    have hsin_β_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h1_lt_div : 1 < β / Real.sin β := (one_lt_div hsin_β_pos).mpr (Real.sin_lt (by linarith))
    have hkey : 0 < β * Real.cos β / Real.sin β + f α := by
      have : β * Real.cos β / Real.sin β - Real.cos β = Real.cos β * (β / Real.sin β - 1) := by
        field_simp [hsin_β_pos.ne']
      nlinarith
    rw [hℓ_val, hsqrt_eq]
    have hterm1 : 4 * (β * Real.cos β / Real.sin β) ≤
        2 * Real.cos β * (sphericalHeightBound θ t / Real.sin (sphericalHeightBound θ t / 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hratio (by linarith : 0 ≤ 2 * Real.cos β)
      have heq1 : 2 * Real.cos β * (2 * (β / Real.sin β)) = 4 * (β * Real.cos β / Real.sin β) := by
        ring
      linarith
    dsimp [f] at hkey
    linarith
  have hg_pos_le : ∀ t ∈ Ioc (0 : ℝ) c, 0 < g t := by
    intro t ht
    rw [hg_eq_g₀ t ⟨ht.1.le, ht.2⟩]
    have hlt := hg₀_mono ⟨le_rfl, hc_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
    rw [← hg_eq_g₀ 0 ⟨le_rfl, hc_pos.le⟩, hg0] at hlt
    exact hlt
  by_cases hzc : z ≤ c
  · exact hg_pos_le z ⟨hz0, hzc⟩
  · have hcz : c < z := lt_of_not_ge hzc
    let g₁ : ℝ → ℝ := fun t ↦ sphericalHeightBound θ t ^ 2 - 4 * t ^ 2 - (2 * c) ^ 2
    have hg_eq_g₁ : ∀ t ∈ Icc c 1, g t = g₁ t := by
      intro t ht
      dsimp [g, g₁]
      by_cases htc : t = c
      · rw [htc, planarMinLength_def, abs_of_pos hθ0]
        simp only [le_rfl, ↓reduceIte, Real.arcsin_sin (by linarith : -(Real.pi / 2) ≤ θ / 2)
          (by linarith : θ / 2 ≤ Real.pi / 2), c]
        ring
      · have hgt : ¬ (t ≤ c) := not_le.mpr (lt_of_le_of_ne ht.1 (Ne.symm htc))
        rw [planarMinLength_def, abs_of_pos hθ0]
        simp only [hgt, ↓reduceIte, c]
    have hg₁_cont : ContinuousOn g₁ (Icc c 1) :=
      ((((continuous_sphericalHeightBound θ).pow 2).sub
        (continuous_const.mul (continuous_pow 2))).sub continuous_const).continuousOn
    have hg₁_mono : StrictMonoOn g₁ (Icc c 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc c 1) hg₁_cont ?_
      intro t ht
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := hc_pos.trans ht.1
      have hsqrt_pos : 0 < √(1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.2])
      have hB_ge := sphericalHeightBound_ge (z := t) hθ0.le hθπ.le
      have hB_le := sphericalHeightBound_le_pi (z := t) hθ0.le hθπ.le
      have hsinB_pos : 0 < Real.sin (sphericalHeightBound θ t / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hdg₁ : HasDerivAt g₁
          (2 * t / √(1 - t ^ 2) *
            (2 * Real.cos (θ / 2) *
                (sphericalHeightBound θ t / Real.sin (sphericalHeightBound θ t / 2)) -
              4 * √(1 - t ^ 2))) t := by
        have hd1 := (hasDerivAt_sphericalHeightBound hθ0 hθπ ht_pos ht.2).pow 2
        have hd2 := (hasDerivAt_pow 2 t).const_mul (4 : ℝ)
        refine ((hd1.sub hd2).sub_const ((2 * c) ^ 2)).congr_deriv ?_
        field_simp [hsqrt_pos.ne', hsinB_pos.ne']
        ring
      rw [hdg₁.deriv]
      refine mul_pos (div_pos (by linarith) hsqrt_pos) ?_
      have hcos_pos : 0 < Real.cos (θ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hsqrt_lt_cos : √(1 - t ^ 2) < Real.cos (θ / 2) := by
        have hsq : 1 - t ^ 2 < Real.cos (θ / 2) ^ 2 := by
          have hsc := Real.sin_sq_add_cos_sq (θ / 2)
          have hct : c ^ 2 < t ^ 2 := sq_lt_sq' (by linarith) ht.1
          dsimp [c] at hct
          linarith
        rw [← Real.sqrt_sq hcos_pos.le]
        exact Real.sqrt_lt_sqrt (by nlinarith [ht.2]) hsq
      have h2_lt : 2 < sphericalHeightBound θ t / Real.sin (sphericalHeightBound θ t / 2) := by
        rw [lt_div_iff₀ hsinB_pos]
        linarith [Real.sin_lt (by linarith : 0 < sphericalHeightBound θ t / 2)]
      nlinarith
    have hlt := hg₁_mono ⟨le_rfl, hc_lt.le⟩ ⟨hcz.le, hz1⟩ hcz
    rw [← hg_eq_g₁ c ⟨le_rfl, hc_lt.le⟩, ← hg_eq_g₁ z ⟨hcz.le, hz1⟩] at hlt
    exact (hg_pos_le c ⟨hc_pos, le_rfl⟩).trans hlt

private lemma sharperLowerBound_lt_sphericalHeightBound_of_A_lt {φ h z : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < Real.pi) (hz : z ∈ Icc (0 : ℝ) 1) (hz_pos : 0 < z)
    (hlt : √(4 * (max h z) ^ 2 + planarMinLength φ z ^ 2) < sphericalHeightBound φ z) :
    sharperLowerBound φ h < sphericalHeightBound φ z := by
  let A : ℝ → ℝ := fun t ↦ √(4 * (max h t) ^ 2 + planarMinLength φ t ^ 2)
  have hA_cont : Continuous A :=
    ((continuous_const.mul ((continuous_const.max continuous_id).pow 2)).add
      ((continuous_planarMinLength (by rw [abs_of_pos hφ0]; exact hφπ.le)).pow 2)).sqrt
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuous_iff.mp hA_cont z (sphericalHeightBound φ z - A z) (by linarith)
  set z' : ℝ := max 0 (z - δ / 2)
  have hz'_mem : z' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [hz.2])⟩
  have hz'_lt : z' < z := max_lt hz_pos (by linarith)
  have hdist : dist z' z < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [le_max_right (0 : ℝ) (z - δ / 2)]
  have hA'_lt : A z' < sphericalHeightBound φ z := by
    have hd := hδ z' hdist
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hB'_lt : sphericalHeightBound φ z' < sphericalHeightBound φ z :=
    strictMonoOn_sphericalHeightBound_right hφ0.le hφπ hz'_mem hz hz'_lt
  exact (sharperLowerBound_le hz'_mem).trans_lt (max_lt hA'_lt hB'_lt)

/-- For each fixed $\theta \in (-\pi, \pi)$, $h \mapsto F(\theta, h)$ is strictly increasing on
$[0, \infty)$ (`On_Ulam_s_segment_motion_problem.tex:768-769`). -/
theorem strictMonoOn_sharperLowerBound_right {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    StrictMonoOn (sharperLowerBound θ) (Ici 0) := by
  suffices ∀ {φ : ℝ}, 0 ≤ φ → φ < Real.pi → StrictMonoOn (sharperLowerBound φ) (Ici 0) by
    rcases le_total 0 θ with h0 | h0
    · exact this h0 hθ.2
    · intro h₁ hh₁ h₂ hh₂ hlt
      rw [← sharperLowerBound_neg_left θ h₁, ← sharperLowerBound_neg_left θ h₂]
      exact this (by linarith) (by linarith [hθ.1]) hh₁ hh₂ hlt
  intro φ hφ0 hφπ h₁ hh₁ h₂ hh₂ hlt
  rcases eq_or_lt_of_le hφ0 with rfl | hφ_pos
  · rw [sharperLowerBound_zero_left hh₁, sharperLowerBound_zero_left hh₂]
    linarith
  obtain ⟨z, hz, hFz⟩ :=
    exists_minimizer_sharperLowerBound_abs (θ := φ) (h := h₂)
      (by rw [abs_of_pos hφ_pos]; exact hφπ.le)
  let A : ℝ → ℝ → ℝ := fun h' t ↦ √(4 * (max h' t) ^ 2 + planarMinLength φ t ^ 2)
  have hA0_gt : sphericalHeightBound φ 0 < A h₂ 0 := by
    dsimp [A]
    rw [sphericalHeightBound_zero_right hφ_pos.le hφπ.le,
      planarMinLength_zero_right (by rw [abs_of_pos hφ_pos]; exact hφπ.le),
      abs_of_pos hφ_pos, max_eq_left hh₂]
    have hh₂_pos : 0 < h₂ := lt_of_le_of_lt hh₁ hlt
    calc φ = √(φ ^ 2) := (Real.sqrt_sq hφ_pos.le).symm
      _ < √(4 * h₂ ^ 2 + φ ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hB_le_A : sphericalHeightBound φ z ≤ A h₂ z := by
    by_contra hlt_AB
    push Not at hlt_AB
    have hz_pos : 0 < z := lt_of_le_of_ne hz.1 (fun h0 ↦ by subst h0; linarith)
    have hlt_F := sharperLowerBound_lt_sphericalHeightBound_of_A_lt hφ_pos hφπ hz hz_pos hlt_AB
    have hF_eq : sharperLowerBound φ h₂ = sphericalHeightBound φ z := by
      rw [hFz]
      exact max_eq_right hlt_AB.le
    linarith
  have hz_lt_h₂ : z < h₂ := by
    by_contra hge
    have hle : h₂ ≤ z := not_lt.mp hge
    have hz_pos : 0 < z := lt_of_lt_of_le (lt_of_le_of_lt hh₁ hlt) hle
    have hsq := four_sq_add_planarMinLength_sq_lt_sphericalHeightBound_sq hφ_pos hφπ hz_pos hz.2
    have hB_nonneg : 0 ≤ sphericalHeightBound φ z :=
      hφ_pos.le.trans (sphericalHeightBound_ge hφ_pos.le hφπ.le)
    have hA_lt_B : A h₂ z < sphericalHeightBound φ z := by
      dsimp [A]
      rw [max_eq_right hle, ← Real.sqrt_sq hB_nonneg]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    linarith
  have hA1_lt_A2 : A h₁ z < A h₂ z := by
    dsimp [A]
    have hm1 : max h₁ z < h₂ := max_lt hlt hz_lt_h₂
    have hm2 : max h₂ z = h₂ := max_eq_left hz_lt_h₂.le
    have hm1_nonneg : 0 ≤ max h₁ z := le_max_of_le_left hh₁
    rw [hm2]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  rcases lt_or_eq_of_le hB_le_A with hB_lt | hB_eq
  · have hobj_lt : boundObj φ h₁ z < boundObj φ h₂ z := by
      change max (A h₁ z) (sphericalHeightBound φ z) < max (A h₂ z) (sphericalHeightBound φ z)
      rw [max_eq_left hB_lt.le]
      exact max_lt hA1_lt_A2 hB_lt
    exact (sharperLowerBound_le hz).trans_lt (hFz.symm ▸ hobj_lt)
  · have hz_pos : 0 < z := lt_of_le_of_ne hz.1 (fun h0 ↦ by subst h0; linarith)
    have hlt_F1 := sharperLowerBound_lt_sphericalHeightBound_of_A_lt hφ_pos hφπ hz hz_pos
      (by linarith : A h₁ z < sphericalHeightBound φ z)
    have hF2_eq : sharperLowerBound φ h₂ = sphericalHeightBound φ z := by
      rw [hFz]
      change max (A h₂ z) (sphericalHeightBound φ z) = sphericalHeightBound φ z
      rw [hB_eq, max_self]
    linarith

/-- For each fixed $h \ge 0$, $\theta \mapsto F(\theta, h)$ is strictly increasing on $[0, \pi]$
(`On_Ulam_s_segment_motion_problem.tex:768-769`). -/
theorem strictMonoOn_sharperLowerBound_left {h : ℝ} (hh : 0 ≤ h) :
    StrictMonoOn (fun θ ↦ sharperLowerBound θ h) (Icc 0 Real.pi) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  dsimp only
  obtain ⟨z, hz, hFz⟩ := exists_minimizer_sharperLowerBound hθ₂.1 hθ₂.2
  have hA_lt : ∀ w ∈ Icc (0 : ℝ) 1,
      √(4 * (max h w) ^ 2 + planarMinLength θ₁ w ^ 2) <
        √(4 * (max h w) ^ 2 + planarMinLength θ₂ w ^ 2) := by
    intro w hw
    have hℓ_lt := strictMonoOn_planarMinLength_left hw.1 hw.2 hθ₁ hθ₂ hlt
    have hℓ_nonneg := planarMinLength_nonneg hθ₁.1 hθ₁.2 hw.1
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  rcases lt_or_eq_of_le hz.2 with hz_lt1 | hz_eq1
  · have hB_lt := strictMonoOn_sphericalHeightBound_left hz.1 hz_lt1 hθ₁ hθ₂ hlt
    have hobj_lt : boundObj θ₁ h z < boundObj θ₂ h z :=
      max_lt (lt_of_lt_of_le (hA_lt z hz) (le_max_left _ _))
        (lt_of_lt_of_le hB_lt (le_max_right _ _))
    rw [hFz]
    exact (sharperLowerBound_le hz).trans_lt hobj_lt
  · subst hz_eq1
    have hB1 : sphericalHeightBound θ₁ 1 = Real.pi := sphericalHeightBound_one_right θ₁
    have hB2 : sphericalHeightBound θ₂ 1 = Real.pi := sphericalHeightBound_one_right θ₂
    by_cases hA2_gt : Real.pi < √(4 * (max h 1) ^ 2 + planarMinLength θ₂ 1 ^ 2)
    · have hobj_lt : boundObj θ₁ h 1 < boundObj θ₂ h 1 := by
        dsimp [boundObj]
        rw [hB1, hB2, max_eq_left hA2_gt.le]
        exact max_lt (hA_lt 1 ⟨zero_le_one, le_rfl⟩) hA2_gt
      rw [hFz]
      exact (sharperLowerBound_le ⟨zero_le_one, le_rfl⟩).trans_lt hobj_lt
    · have hA2_le : √(4 * (max h 1) ^ 2 + planarMinLength θ₂ 1 ^ 2) ≤ Real.pi :=
        not_lt.mp hA2_gt
      have hθ₁_lt : θ₁ < Real.pi := lt_of_lt_of_le hlt hθ₂.2
      have hsin_lt : Real.sin (θ₁ / 2) < 1 := by
        simpa [Real.sin_pi_div_two] using Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith [hθ₁.1, Real.pi_pos] : -(Real.pi / 2) ≤ θ₁ / 2) le_rfl
          (by linarith : θ₁ / 2 < Real.pi / 2)
      have hsin_nonneg : 0 ≤ Real.sin (θ₁ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ₁.1])
          (by linarith [hθ₁.2, Real.pi_pos])
      set w : ℝ := (Real.sin (θ₁ / 2) + 1) / 2
      have hw_mem : w ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
      have hw_gt : Real.sin (θ₁ / 2) < w := by dsimp [w]; linarith
      have hw_lt : w < 1 := by dsimp [w]; linarith
      have hℓ_eq : planarMinLength θ₁ w = planarMinLength θ₁ 1 := by
        rw [planarMinLength_def, planarMinLength_def, abs_of_nonneg hθ₁.1]
        simp only [not_le.mpr hw_gt, not_le.mpr hsin_lt, ↓reduceIte]
      have hAw_lt : √(4 * (max h w) ^ 2 + planarMinLength θ₁ w ^ 2) < Real.pi := by
        have hm : max h w ≤ max h 1 := max_le_max le_rfl hw_lt.le
        have hm0 : 0 ≤ max h w := le_max_of_le_left hh
        have hle1 : √(4 * (max h w) ^ 2 + planarMinLength θ₁ w ^ 2) ≤
            √(4 * (max h 1) ^ 2 + planarMinLength θ₁ 1 ^ 2) := by
          rw [hℓ_eq]
          exact Real.sqrt_le_sqrt (by nlinarith)
        exact lt_of_le_of_lt hle1 (lt_of_lt_of_le (hA_lt 1 ⟨zero_le_one, le_rfl⟩) hA2_le)
      have hBw_lt : sphericalHeightBound θ₁ w < Real.pi := by
        rw [← hB1]
        exact strictMonoOn_sphericalHeightBound_right hθ₁.1 hθ₁_lt hw_mem ⟨zero_le_one, le_rfl⟩
          hw_lt
      have hF2_eq : sharperLowerBound θ₂ h = Real.pi := by
        rw [hFz, hB2, max_eq_right hA2_le]
      rw [hF2_eq]
      exact (sharperLowerBound_le hw_mem).trans_lt (max_lt hAw_lt hBw_lt)

/-- For each fixed $h \ge 0$, $\theta \mapsto F(\theta, h)$ is nondecreasing on $[0, \pi]$
(`On_Ulam_s_segment_motion_problem.tex:768`). -/
theorem monotoneOn_sharperLowerBound_left {h : ℝ} (hh : 0 ≤ h) :
    MonotoneOn (fun θ ↦ sharperLowerBound θ h) (Icc 0 Real.pi) :=
  (strictMonoOn_sharperLowerBound_left hh).monotoneOn

end

end Papers.arxiv_2606_23268
