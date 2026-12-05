module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masayo Fujimura, Matti Vuorinen, "The
   Ptolemy-Alhazen problem with source at infinity", arXiv:2603.25160,
   https://arxiv.org/abs/2603.25160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25160.DirectrixEnvelope
public import Papers.arxiv_2603_25160.QuarticRoots
public import Papers.arxiv_2603_25160.TriangularRatio

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Formalization Notes Counterexample and Intended-Domain Non-Vacuity Witnesses

Machine-checked counterexample for the typographical sign discrepancy in `\eqref{eq:R3}`
(`line 504`) of Section 3 of Masayo Fujimura and Matti Vuorinen, *The Ptolemy-Alhazen problem
with source at infinity* (`arXiv:2603.25160`), together with concrete non-degenerate
intended-domain witnesses verifying joint satisfiability of the main theorems in Sections 2, 3,
and 4.

## Main declarations

* `Papers.arxiv_2603_25160.printedCayleyQuartic`,
  `Papers.arxiv_2603_25160.cayleyQuartic_sub_printedCayleyQuartic`, and
  `Papers.arxiv_2603_25160.printedCayleyQuartic_false_at_root`: counterexample showing that the
  printed linear coefficient $-2(2r\cos\theta - 1)$ in `\eqref{eq:R3}` (`line 504`) fails at
  genuine reflection roots (e.g. $r = 2, \theta = \pi/3$), whereas the corrected polynomial
  `cayleyQuartic` with linear term $-2(2r\cos\theta + 1)$ vanishes.
* `Papers.arxiv_2603_25160.nonvacuity_section2_symmetric_foci`,
  `Papers.arxiv_2603_25160.nonvacuity_section3_axis_reflection`, and
  `Papers.arxiv_2603_25160.nonvacuity_section4_limacon_focus_two`: non-degenerate intended-domain
  witnesses for Sections 2, 3, and 4.

## Source correspondence

* `printedCayleyQuartic`, `cayleyQuartic_sub_printedCayleyQuartic`,
  `printedCayleyQuartic_false_at_root`: `\eqref{eq:R3}` (`lines 502–505`).
* `nonvacuity_section2_symmetric_foci`: `\ref{excent}`, `\ref{thm:Fuji}`, `\ref{cor:sDformula}`.
* `nonvacuity_section3_axis_reflection`: `\ref{claim1}`, `\ref{rmk2}`, `\ref{claim2}`.
* `nonvacuity_section4_limacon_focus_two`: `\eqref{eq:directrix}`, `\eqref{eq:envelope}`,
  `\eqref{eq:limacon}`, and Figure `\ref{fig:lim}` ($a = 2$).

## Formalization Notes

Documents the typographical sign discrepancy in `\eqref{eq:R3}` (`line 504`) of
`paInfty20260326.tex`.
-/

public section

namespace Papers.arxiv_2603_25160

open Complex Metric Polynomial

/-! ### Section 3 typographical discrepancy and counterexample -/

/-- The real quartic polynomial as printed in `\eqref{eq:R3}` (`line 504`), with linear
coefficient $-2(2r\cos\theta - 1)$ instead of $-2(2r\cos\theta + 1)$. -/
noncomputable def printedCayleyQuartic (r θ : ℝ) : Polynomial ℝ :=
  C (r * Real.sin θ) * X ^ 4 +
    C (2 * (2 * r * Real.cos θ - 1)) * X ^ 3 -
    C (6 * r * Real.sin θ) * X ^ 2 -
    C (2 * (2 * r * Real.cos θ - 1)) * X +
    C (r * Real.sin θ)

@[simp] theorem printedCayleyQuartic_eval (r θ z : ℝ) :
    (printedCayleyQuartic r θ).eval z =
      r * Real.sin θ * z ^ 4 +
        2 * (2 * r * Real.cos θ - 1) * z ^ 3 -
        6 * r * Real.sin θ * z ^ 2 -
        2 * (2 * r * Real.cos θ - 1) * z +
        r * Real.sin θ := by
  simp [printedCayleyQuartic]

/-- Exact difference between `cayleyQuartic` and the printed polynomial `printedCayleyQuartic`. -/
theorem cayleyQuartic_sub_printedCayleyQuartic (r θ z : ℝ) :
    (cayleyQuartic r θ).eval z - (printedCayleyQuartic r θ).eval z = -4 * z := by
  simp only [cayleyQuartic_eval, printedCayleyQuartic_eval]
  ring

/-- Counterexample to the printed equation `\eqref{eq:R3}` (`line 504`): for $r = 2$ and
$\theta = \pi / 3$, there exists a genuine unit-circle root $w \ne 1$ of `infSourceQuartic r θ`
whose real Cayley transform $z = i(1 + w)/(1 - w)$ satisfies `(cayleyQuartic r θ).eval z = 0`
but `(printedCayleyQuartic r θ).eval z ≠ 0`. -/
theorem printedCayleyQuartic_false_at_root :
    let r : ℝ := 2
    let θ : ℝ := Real.pi / 3
    ∃ w ∈ sphere (0 : ℂ) 1,
      w ≠ 1 ∧
      (infSourceQuartic r θ).eval w = 0 ∧
      (cayleyTransform w).im = 0 ∧
      (cayleyQuartic r θ).eval (cayleyTransform w).re = 0 ∧
      (printedCayleyQuartic r θ).eval (cayleyTransform w).re ≠ 0 := by
  intro r θ
  have hr : 1 < r := by dsimp [r]; norm_num
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ Real.pi / 2 := by dsimp [θ]; linarith [Real.pi_pos]
  obtain ⟨φ, _, hw⟩ := exists_first_quadrant_root_infSourceQuartic hr hθ0 hθ1
  set w : ℂ := exp ((φ : ℂ) * I)
  have hw_sph : w ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact Complex.norm_exp_ofReal_mul_I φ
  have hw_ne_one : w ≠ 1 := by
    intro h1
    rw [h1, infSourceQuartic_eval] at hw
    have hexp_pos : exp ((θ : ℂ) * I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I :=
      Complex.exp_ofReal_mul_I θ
    have hexp_neg : exp (-(θ : ℂ) * I) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
      have h := Complex.exp_ofReal_mul_I (-θ)
      simpa [sub_eq_add_neg] using h
    rw [hexp_pos, hexp_neg] at hw
    have him := congrArg Complex.im hw
    simp only [one_pow, mul_one, zero_im, sub_im, add_im, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, one_im] at him
    have hsin : Real.sin θ = Real.sqrt 3 / 2 := by
      dsimp [θ]
      exact Real.sin_pi_div_three
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    dsimp [r] at him
    linarith
  have hz_im : (cayleyTransform w).im = 0 :=
    (cayleyTransform_mem_real_iff_norm_eq_one hw_ne_one).mpr hw_sph
  set z : ℝ := (cayleyTransform w).re
  have hz_eq : cayleyTransform w = (z : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using hz_im
  have hz_add : (z : ℂ) + I ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
  have hinv_z : invCayleyTransform (z : ℂ) = w := by
    rw [← hz_eq]
    exact invCayleyTransform_cayleyTransform hw_ne_one
  have hz_root_c : (Polynomial.map (algebraMap ℝ ℂ) (cayleyQuartic r θ)).eval (z : ℂ) = 0 := by
    rw [← infSourceQuartic_eval_invCayleyTransform r θ hz_add, hinv_z]
    exact hw
  have hz_root : (cayleyQuartic r θ).eval z = 0 := by
    rw [cayleyQuartic_eval_ofReal, Complex.ofReal_eq_zero] at hz_root_c
    exact hz_root_c
  have hz_ne_zero : z ≠ 0 := by
    intro hz0
    have hev0 : (cayleyQuartic r θ).eval 0 = r * Real.sin θ := by
      simp [cayleyQuartic_eval]
    rw [hz0, hev0] at hz_root
    have hsin : Real.sin θ = Real.sqrt 3 / 2 := by
      dsimp [θ]
      exact Real.sin_pi_div_three
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    dsimp [r] at hz_root
    linarith
  refine ⟨w, hw_sph, hw_ne_one, hw, hz_im, hz_root, ?_⟩
  have hdiff := cayleyQuartic_sub_printedCayleyQuartic r θ z
  intro hprinted
  have hprinted' : (printedCayleyQuartic r θ).eval z = 0 := hprinted
  rw [hz_root, hprinted', sub_self] at hdiff
  exact hz_ne_zero ((mul_eq_zero.mp hdiff.symm).resolve_left (by norm_num))

/-! ### Concrete intended-domain non-vacuity witnesses -/

/-- Non-degenerate intended-domain witness for Section 2 (`TriangularRatio`): for distinct
foci $z_1 = 1/2, z_2 = -1/2 \in \mathbb{B}^2$, the boundary point $w = 1 \in \partial\mathbb{B}^2$
minimizes $|z_1 - u| + |z_2 - u|$, solves Fujimura's quartic, and yields maximal inscribed
ellipse eccentricity $s_{\mathbb{B}^2}(1/2, -1/2) = 1 / 2$. -/
theorem nonvacuity_section2_symmetric_foci :
    let z₁ : ℂ := 1 / 2
    let z₂ : ℂ := -1 / 2
    z₁ ∈ ball (0 : ℂ) 1 ∧
      z₂ ∈ ball (0 : ℂ) 1 ∧
      z₁ ≠ z₂ ∧
      (1 : ℂ) ∈ sphere (0 : ℂ) 1 ∧
      (∀ u ∈ sphere (0 : ℂ) 1, ‖z₁ - 1‖ + ‖z₂ - 1‖ ≤ ‖z₁ - u‖ + ‖z₂ - u‖) ∧
      (fujimuraQuartic z₁ z₂).eval 1 = 0 ∧
      triangularRatioMetric (ball (0 : ℂ) 1) z₁ z₂ = 1 / 2 ∧
      ellipseEccentricity (ellipseMajorSemiaxis z₁ z₂ 1)
        (ellipseMinorSemiaxis z₁ z₂ 1) = 1 / 2 := by
  intro z₁ z₂
  have hz₁ : z₁ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    dsimp [z₁]
    norm_num
  have hz₂ : z₂ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    dsimp [z₂]
    norm_num
  have hne : z₁ ≠ z₂ := by
    dsimp [z₁, z₂]
    norm_num
  have hw : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_one]
  have hsum_one : ‖z₁ - 1‖ + ‖z₂ - 1‖ = 2 := by
    have h1 : ‖z₁ - 1‖ = 1 / 2 := by
      dsimp [z₁]
      norm_num
    have h2 : ‖z₂ - 1‖ = 3 / 2 := by
      dsimp [z₂]
      norm_num
    rw [h1, h2]
    norm_num
  have hz₁_re : z₁.re = 1 / 2 := by dsimp [z₁]; norm_num
  have hz₁_im : z₁.im = 0 := by dsimp [z₁]; norm_num
  have hz₂_re : z₂.re = -1 / 2 := by dsimp [z₂]; norm_num
  have hz₂_im : z₂.im = 0 := by dsimp [z₂]; norm_num
  have hmin : ∀ u ∈ sphere (0 : ℂ) 1,
      ‖z₁ - 1‖ + ‖z₂ - 1‖ ≤ ‖z₁ - u‖ + ‖z₂ - u‖ := by
    intro u hu
    rw [hsum_one]
    rw [mem_sphere_zero_iff_norm] at hu
    have hu_nsq : u.re ^ 2 + u.im ^ 2 = 1 := by
      have h1 : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
      simp only [Complex.normSq_apply] at h1
      nlinarith
    have hnsq1 : Complex.normSq (z₁ - u) = 5 / 4 - u.re := by
      simp only [Complex.normSq_apply, sub_re, sub_im, hz₁_re, hz₁_im]
      linarith
    have hnsq2 : Complex.normSq (z₂ - u) = 5 / 4 + u.re := by
      simp only [Complex.normSq_apply, sub_re, sub_im, hz₂_re, hz₂_im]
      linarith
    have hpos1 : 0 ≤ Complex.normSq (z₁ - u) := Complex.normSq_nonneg _
    have hpos2 : 0 ≤ Complex.normSq (z₂ - u) := Complex.normSq_nonneg _
    have hsq_le : (2 : ℝ) ^ 2 ≤ (‖z₁ - u‖ + ‖z₂ - u‖) ^ 2 := by
      rw [Complex.norm_def, Complex.norm_def]
      have h2 : (Real.sqrt (Complex.normSq (z₁ - u)) + Real.sqrt (Complex.normSq (z₂ - u))) ^ 2 =
          5 / 2 + 2 * Real.sqrt (Complex.normSq (z₁ - u) * Complex.normSq (z₂ - u)) := by
        calc (Real.sqrt (Complex.normSq (z₁ - u)) + Real.sqrt (Complex.normSq (z₂ - u))) ^ 2
            = Real.sqrt (Complex.normSq (z₁ - u)) ^ 2 +
              Real.sqrt (Complex.normSq (z₂ - u)) ^ 2 +
              2 * (Real.sqrt (Complex.normSq (z₁ - u)) * Real.sqrt (Complex.normSq (z₂ - u))) := by
              ring
          _ = Complex.normSq (z₁ - u) + Complex.normSq (z₂ - u) +
              2 * Real.sqrt (Complex.normSq (z₁ - u) * Complex.normSq (z₂ - u)) := by
              rw [Real.sq_sqrt hpos1, Real.sq_sqrt hpos2, ← Real.sqrt_mul hpos1]
          _ = 5 / 2 + 2 * Real.sqrt (Complex.normSq (z₁ - u) * Complex.normSq (z₂ - u)) := by
              rw [hnsq1, hnsq2]
              ring
      rw [h2]
      have hprod : Complex.normSq (z₁ - u) * Complex.normSq (z₂ - u) = 25 / 16 - u.re ^ 2 := by
        rw [hnsq1, hnsq2]
        ring
      have hure_le : u.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.im]
      have hsqrt_ge : 3 / 4 ≤ Real.sqrt (Complex.normSq (z₁ - u) * Complex.normSq (z₂ - u)) := by
        rw [hprod]
        have h34 : (3 / 4 : ℝ) = Real.sqrt ((3 / 4) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        rw [h34]
        have hsq34 : (3 / 4 : ℝ) ^ 2 = 9 / 16 := by norm_num
        have hle_in : (3 / 4 : ℝ) ^ 2 ≤ 25 / 16 - u.re ^ 2 := by
          rw [hsq34]
          linarith
        exact Real.sqrt_le_sqrt hle_in
      linarith
    nlinarith [norm_nonneg (z₁ - u), norm_nonneg (z₂ - u)]
  have hroot : (fujimuraQuartic z₁ z₂).eval 1 = 0 :=
    extremal_unitDisk_isRoot_fujimuraQuartic hz₁ hz₂ hw hmin
  have hmetric : triangularRatioMetric (ball (0 : ℂ) 1) z₁ z₂ = 1 / 2 := by
    rw [triangularRatioMetric_unitDisk_eq_of_minimizing_root hz₁ hz₂ hw hroot hmin, hsum_one]
    have hd : ‖z₁ - z₂‖ = 1 := by
      dsimp [z₁, z₂]
      norm_num
    rw [hd]
  refine ⟨hz₁, hz₂, hne, hw, hmin, hroot, hmetric, ?_⟩
  have hecc := ellipse_eccentricity_eq_triangularRatioMetric hz₁ hz₂ hne hw
    (triangularRatioMetric_unitDisk_eq_of_isMinOn hz₁ hz₂ hw hmin)
  rw [hecc.2.2.2, hmetric]

/-- Non-degenerate intended-domain witness for Section 3 (`QuarticRoots`): for $r = 2 > 1$,
$\theta = \pi$, and $w = (-1 + i\sqrt{15}) / 4 \in \partial\mathbb{B}^2 \setminus \{\pm 1\}$, all
hypotheses of `reflection_point_isRoot_infSourceQuartic` and `reflection_point_parabola_tangent`
hold jointly and yield a genuine non-real unit-circle reflection root. -/
theorem nonvacuity_section3_axis_reflection :
    let r : ℝ := 2
    let θ : ℝ := Real.pi
    let w : ℂ := (-1 : ℂ) / 4 + ((Real.sqrt 15 / 4 : ℝ) : ℂ) * I
    1 < r ∧
      w ∈ sphere (0 : ℂ) 1 ∧
      w ≠ (r : ℂ) * exp ((θ : ℂ) * I) ∧
      ((((w + 1) - w) / (-w)) * ((w - (r : ℂ) * exp ((θ : ℂ) * I)) / w)).im = 0 ∧
      0 ≤ (((r : ℂ) * exp ((θ : ℂ) * I) - w) / w ^ 2).re ∧
      (infSourceQuartic r θ).eval w = 0 := by
  intro r θ w
  have hr : 1 < r := by dsimp [r]; norm_num
  have hw_re : w.re = -1 / 4 := by dsimp [w]; simp
  have hw_im : w.im = Real.sqrt 15 / 4 := by dsimp [w]; simp
  have hsq15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hw_nsq : Complex.normSq w = 1 := by
    rw [Complex.normSq_apply, hw_re, hw_im]
    nlinarith
  have hw_sph : w ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg w) zero_le_one,
      ← Complex.normSq_eq_norm_sq, hw_nsq, one_pow]
  have hf_eq : (r : ℂ) * exp ((θ : ℂ) * I) = -2 := by
    dsimp [r, θ]
    rw [Complex.exp_pi_mul_I]
    norm_num
  have hwf : w ≠ (r : ℂ) * exp ((θ : ℂ) * I) := by
    rw [hf_eq]
    intro h
    have him := congrArg Complex.im h
    rw [hw_im] at him
    simp at him
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, Complex.normSq_zero] at hw_nsq
    norm_num at hw_nsq
  have hquot_eq : ((r : ℂ) * exp ((θ : ℂ) * I) - w) / w ^ 2 = 2 := by
    rw [hf_eq]
    have hquad : -2 - w = 2 * w ^ 2 := by
      apply Complex.ext
      · simp only [sub_re, neg_re, sq, mul_re, hw_re, hw_im]
        norm_num
        nlinarith
      · simp only [sub_im, neg_im, sq, mul_im, hw_re, hw_im]
        norm_num
        ring
    rw [hquad]
    field_simp [pow_ne_zero 2 hw_ne]
  have hrefl1 : ((((w + 1) - w) / (-w)) *
      ((w - (r : ℂ) * exp ((θ : ℂ) * I)) / w)).im = 0 := by
    have halg : (((w + 1) - w) / (-w)) * ((w - (r : ℂ) * exp ((θ : ℂ) * I)) / w) =
        ((r : ℂ) * exp ((θ : ℂ) * I) - w) / w ^ 2 := by
      field_simp [hw_ne]
      ring
    rw [halg, hquot_eq]
    simp
  have hrefl2 : 0 ≤ (((r : ℂ) * exp ((θ : ℂ) * I) - w) / w ^ 2).re := by
    rw [hquot_eq]
    norm_num
  refine ⟨hr, hw_sph, hwf, hrefl1, hrefl2,
    reflection_point_isRoot_infSourceQuartic hw_sph hrefl1⟩

/-- Non-degenerate intended-domain witness for Section 4 (`DirectrixEnvelope`): for $a = 2 > 1$
and $\theta = \pi / 6$ (on the visible teardrop arc), $w = e^{i\pi/6} \in \partial\mathbb{B}^2$
satisfies $|θ| \le \arcsin(\sqrt{a^2 - 1}/a)$, $z = \mathrm{limaconParam}\ 2\ (\pi/6)$ lies on the
envelope $e_2(2, z) = 0$ (and hence on a directrix of the family), and satisfies the pedal
homothety $z - 2 = 2(p_w - 2)$. -/
theorem nonvacuity_section4_limacon_focus_two :
    let a : ℝ := 2
    let θ : ℝ := Real.pi / 6
    let w : ℂ := exp ((θ : ℂ) * I)
    1 < a ∧
      w ∈ sphere (0 : ℂ) 1 ∧
      |θ| ≤ Real.arcsin (Real.sqrt (a ^ 2 - 1) / a) ∧
      envelopeFactorE2 a (limaconParam a θ) = 0 ∧
      (∃ u ∈ sphere (0 : ℂ) 1,
        parabolaDirectrixPoly a u (limaconParam a θ) = 0 ∧
        deriv (fun v ↦ parabolaDirectrixPoly a v (limaconParam a θ)) u = 0) ∧
      limaconParam a θ - (a : ℂ) = 2 * (unitCirclePedal a w - (a : ℂ)) := by
  intro a θ w
  have ha : 1 < a := by dsimp [a]; norm_num
  have hw_sph : w ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact Complex.norm_exp_ofReal_mul_I θ
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    dsimp [θ]
    refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hre_ge : (exp ((θ : ℂ) * I)).re ≥ 1 / a := by
    dsimp [a, θ]
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_six]
    have hsqrt_gt : 1 < Real.sqrt 3 := by
      have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      rw [this]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have harc := (teardrop_arc_iff_exterior_visibility ha hθ_mem).mp hre_ge
  have hE2 : envelopeFactorE2 a (limaconParam a θ) = 0 :=
    (mem_envelope_iff_exists_limaconParam ha _).mpr ⟨θ, hθ_mem, rfl⟩
  have henv := (directrix_envelope_iff_E2 ha (limaconParam a θ)).mpr hE2
  exact ⟨ha, hw_sph, harc, hE2, henv, limaconParam_eq_homothety_pedal a θ⟩

end Papers.arxiv_2603_25160

end
