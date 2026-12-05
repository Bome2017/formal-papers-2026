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

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quartic Equation for Source at Infinity

Formalization of Section 3 ("Quartic equation") of Masayo Fujimura and Matti Vuorinen,
*The Ptolemy-Alhazen problem with source at infinity* (`arXiv:2603.25160`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_25160.infSourceQuartic` and
  `Papers.arxiv_2603_25160.infSourceQuartic_eval`: the fourth-degree polynomial
  $r e^{-i\theta} w^4 - w^3 + w - r e^{i\theta}$ for horizontal rays reflecting off the unit
  circle to $f = r e^{i\theta}$.
* `Papers.arxiv_2603_25160.reflection_point_isRoot_infSourceQuartic` and
  `Papers.arxiv_2603_25160.reflection_point_parabola_tangent`: every horizontal-ray reflection
  point $w \in \partial\mathbb{B}^2$ satisfies the quartic equation and is the point of tangency
  of the unit circle with the parabola of focus $f$ and vertical directrix.
* `Papers.arxiv_2603_25160.cayleyTransform`,
  `Papers.arxiv_2603_25160.invCayleyTransform`, and
  `Papers.arxiv_2603_25160.cayleyTransform_mem_real_iff_norm_eq_one`: the Cayley transform
  $z = i(1 + w)/(1 - w)$ mapping $\partial\mathbb{B}^2 \setminus \{1\}$ onto $\mathbb{R}$.
* `Papers.arxiv_2603_25160.vieta_infSourceQuartic`,
  `Papers.arxiv_2603_25160.cayleyQuartic`, and
  `Papers.arxiv_2603_25160.infSourceQuartic_eval_invCayleyTransform`: Vieta's relations for the
  four roots and equivalence with the real quartic equation in $z$.
* `Papers.arxiv_2603_25160.quarticDiscriminant`, `Papers.arxiv_2603_25160.quarticP`,
  `Papers.arxiv_2603_25160.quarticD`,
  `Papers.arxiv_2603_25160.cayley_quartic_discriminant_pos`,
  `Papers.arxiv_2603_25160.cayley_quartic_P_neg`,
  `Papers.arxiv_2603_25160.cayley_quartic_D_neg`, and
  `Papers.arxiv_2603_25160.quartic_complex_root_is_real_of_disc_pos_P_neg_D_neg`: discriminant
  invariants and Rees's criterion guaranteeing four real roots.
* `Papers.arxiv_2603_25160.infSourceQuartic_roots_on_unitCircle` and
  `Papers.arxiv_2603_25160.exists_first_quadrant_root_infSourceQuartic`: for $r > 1$, all four
  roots of the quartic lie on the unit circle, and for $\theta \in [0, \pi/2]$ at least one root
  $e^{i\varphi}$ lies in the first quadrant $\varphi \in [0, \pi/2]$.

## Source correspondence

All references below are to Section 3 (`lines 322–545`) of
`paInfty20260326.tex`:

* `infSourceQuartic`, `reflection_point_isRoot_infSourceQuartic`: `\ref{claim1}` and
  `\eqref{eq:1}` (`lines 359–395`).
* `exists_first_quadrant_root_infSourceQuartic`: `\ref{rmk2}` (`lines 399–403`).
* `reflection_point_parabola_tangent`: parabola tangency statement (`lines 405–408`).
* `infSourceQuartic_roots_on_unitCircle`: `\ref{claim2}` and `\eqref{eq:inf}`
  (`lines 426–544`).
* `cayleyTransform`, `cayleyTransform_mem_real_iff_norm_eq_one`: `\eqref{eq:D}`, `\eqref{eq:R}`
  (`lines 445–455`).
* `vieta_infSourceQuartic`: `\eqref{eq:s}` (`lines 456–463`).
* `cayleyQuartic`, `infSourceQuartic_eval_invCayleyTransform`: `\eqref{eq:R2}` and
  `\eqref{eq:R3}` (`lines 464–505`).
* `quarticDiscriminant`, `quarticP`, `quarticD`, `cayley_quartic_discriminant_pos`,
  `cayley_quartic_P_neg`, `cayley_quartic_D_neg`,
  `quartic_complex_root_is_real_of_disc_pos_P_neg_D_neg`: Rees's discriminant conditions
  (`lines 509–542`).

## Formalization Notes

In `\eqref{eq:R3}` (`line 504`), the linear $z$-coefficient is printed as $-2(2r\cos\theta - 1)$,
whereas expanding `\eqref{eq:R2}` under `\eqref{eq:s}` and dividing by $2i e^{i\theta}$ gives
$-2(2r\cos\theta + 1)$. The subsequent discriminant formulas and the main theorem `\ref{claim2}`
(`lines 426–544`) remain valid as stated.
-/

public section

namespace Papers.arxiv_2603_25160

open Complex Metric Polynomial

/-! ### Reflection quartic equation -/

/-- The fourth-degree polynomial
$r e^{-i\theta} w^4 - w^3 + w - r e^{i\theta}$ whose roots on the unit circle give the
reflection points for horizontal rays reaching the observation point $f = r e^{i\theta}$. -/
noncomputable def infSourceQuartic (r θ : ℝ) : Polynomial ℂ :=
  C ((r : ℂ) * exp (-(θ : ℂ) * I)) * X ^ 4 -
    X ^ 3 + X -
    C ((r : ℂ) * exp ((θ : ℂ) * I))

@[simp] theorem infSourceQuartic_eval (r θ : ℝ) (w : ℂ) :
    (infSourceQuartic r θ).eval w =
      (r : ℂ) * exp (-(θ : ℂ) * I) * w ^ 4 - w ^ 3 + w -
        (r : ℂ) * exp ((θ : ℂ) * I) := by
  simp [infSourceQuartic]

private lemma sphere_unit_mul_star {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    w * star w = 1 := by
  rw [mem_sphere_zero_iff_norm] at hw
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
  norm_num

private lemma sphere_unit_ne_zero {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) : w ≠ 0 := by
  rw [mem_sphere_zero_iff_norm] at hw
  intro h0
  rw [h0, norm_zero] at hw
  exact zero_ne_one hw

/-- A point $w$ on the unit circle satisfying the horizontal-ray reflection condition
$\arg\frac{\widetilde{w} - w}{-w} = \arg\frac{-w}{f - w}$ (with $\widetilde{w} = w + 1$ and
$f = r e^{i\theta}$) is a root of $r e^{-i\theta} w^4 - w^3 + w - r e^{i\theta} = 0$. -/
theorem reflection_point_isRoot_infSourceQuartic {r θ : ℝ} {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1)
    (hrefl : ((((w + 1) - w) / (-w)) *
      ((w - (r : ℂ) * exp ((θ : ℂ) * I)) / w)).im = 0) :
    (infSourceQuartic r θ).eval w = 0 := by
  set f : ℂ := (r : ℂ) * exp ((θ : ℂ) * I)
  have hw_mul : w * star w = 1 := sphere_unit_mul_star hw
  have hw_ne : w ≠ 0 := sphere_unit_ne_zero hw
  have hquot : (((w + 1) - w) / (-w)) * ((w - f) / w) = (f - w) / w ^ 2 := by
    field_simp [hw_ne]
    ring
  rw [hquot] at hrefl
  have hprod_eq : (f - w) * star w ^ 2 = (f - w) / w ^ 2 := by
    have hsw : star w = w⁻¹ := eq_inv_of_mul_eq_one_right hw_mul
    rw [hsw, div_eq_mul_inv, inv_pow]
  have him0 : ((f - w) * star w ^ 2).im = 0 := by rwa [hprod_eq]
  have hconj : star ((f - w) * star w ^ 2) = (f - w) * star w ^ 2 := by
    apply Complex.ext
    · rw [Complex.star_def, Complex.conj_re]
    · rw [Complex.star_def, Complex.conj_im, ← Complex.star_def, him0, neg_zero]
  have hstar_f : star f = (r : ℂ) * exp (-(θ : ℂ) * I) := by
    dsimp [f]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  have hmul_w2 : ((f - w) * star w ^ 2) * w ^ 2 =
      star ((f - w) * star w ^ 2) * w ^ 2 := by
    rw [hconj]
  have hlhs : ((f - w) * star w ^ 2) * w ^ 2 = f - w := by
    calc ((f - w) * star w ^ 2) * w ^ 2
        = (f - w) * (w * star w) ^ 2 := by ring
      _ = f - w := by rw [hw_mul]; ring
  have hrhs : star ((f - w) * star w ^ 2) * w ^ 2 =
      (r : ℂ) * exp (-(θ : ℂ) * I) * w ^ 4 - w ^ 3 := by
    simp only [star_mul, star_sub, star_pow, star_star, hstar_f]
    calc w ^ 2 * ((r : ℂ) * exp (-(θ : ℂ) * I) - star w) * w ^ 2
        = (r : ℂ) * exp (-(θ : ℂ) * I) * w ^ 4 - (w * star w) * w ^ 3 := by ring
      _ = (r : ℂ) * exp (-(θ : ℂ) * I) * w ^ 4 - w ^ 3 := by rw [hw_mul]; ring
  rw [hlhs, hrhs] at hmul_w2
  rw [infSourceQuartic_eval]
  dsimp [f] at hmul_w2
  linear_combination -hmul_w2

/-- For $r > 1$ and $f = r e^{i\theta}$, a physical reflection point $w \in \partial\mathbb{B}^2$
satisfying $(f - w)/w^2 \in [0, \infty)$ lies on the parabola with focus $f$ and vertical
directrix $\mathrm{Re}(z) = \mathrm{Re}(w) - |w - f|$, and the parabola normal
$(w - f)/|w - f| - 1$ at $w$ is a real multiple of $w$ (tangency to the unit circle). -/
theorem reflection_point_parabola_tangent {r θ : ℝ} (hr : 1 < r) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1)
    (hrefl_im : (((r : ℂ) * exp ((θ : ℂ) * I) - w) / w ^ 2).im = 0)
    (hrefl_re : 0 ≤ (((r : ℂ) * exp ((θ : ℂ) * I) - w) / w ^ 2).re) :
    let f : ℂ := (r : ℂ) * exp ((θ : ℂ) * I)
    w ∈ {z : ℂ | ‖z - f‖ = |z.re - (w.re - ‖w - f‖)|} ∧
      ∃ t : ℝ, (w - f) / (‖w - f‖ : ℂ) - 1 = (t : ℂ) * w := by
  intro f
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, sub_sub_cancel, abs_of_nonneg (norm_nonneg _)]
  · have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hw_mul : w * star w = 1 := sphere_unit_mul_star hw
    have hw_ne : w ≠ 0 := sphere_unit_ne_zero hw
    set q : ℂ := (f - w) / w ^ 2
    set c : ℝ := q.re
    have hq_eq : q = (c : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa [q] using hrefl_im
    have hfw : f - w = (c : ℂ) * w ^ 2 := by
      have h1 : q * w ^ 2 = f - w := div_mul_cancel₀ _ (pow_ne_zero 2 hw_ne)
      rw [hq_eq] at h1
      exact h1.symm
    have hf_norm : ‖f‖ = r := by
      dsimp [f]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hwf_ne : w - f ≠ 0 := by
      intro h0
      have hwf_eq : w = f := sub_eq_zero.mp h0
      rw [hwf_eq, hf_norm] at hw_norm
      linarith
    have hwf_norm : ‖w - f‖ = c := by
      rw [norm_sub_rev, hfw, norm_mul, norm_pow, hw_norm, one_pow, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hrefl_re]
    have hc_ne : (c : ℂ) ≠ 0 := by
      rw [← hwf_norm]
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwf_ne)
    refine ⟨-2 * w.re, ?_⟩
    rw [hwf_norm]
    have hwf' : w - f = -(c : ℂ) * w ^ 2 := by linear_combination -hfw
    rw [hwf']
    have hdiv : -(c : ℂ) * w ^ 2 / (c : ℂ) = -w ^ 2 := by
      field_simp [hc_ne]
    rw [hdiv]
    have hre_conj : ((2 * w.re : ℝ) : ℂ) = w + star w := by
      simpa [Complex.star_def] using (Complex.add_conj w).symm
    have hneg_cast : ((-2 * w.re : ℝ) : ℂ) = -((2 * w.re : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hneg_cast, hre_conj]
    calc -w ^ 2 - 1
        = -w ^ 2 - w * star w := by rw [hw_mul]
      _ = -(w + star w) * w := by ring

/-! ### Cayley transform, Vieta identities, and real quartic -/

/-- The Cayley transform $z = i \frac{1 + w}{1 - w}$ mapping $\partial\mathbb{B}^2 \setminus \{1\}$
onto the real axis $\mathbb{R}$. -/
noncomputable def cayleyTransform (w : ℂ) : ℂ :=
  I * (1 + w) / (1 - w)

/-- The inverse Cayley transform $w = \frac{z - i}{z + i}$ mapping $\mathbb{R}$ onto
$\partial\mathbb{B}^2 \setminus \{1\}$. -/
noncomputable def invCayleyTransform (z : ℂ) : ℂ :=
  (z - I) / (z + I)

theorem invCayleyTransform_cayleyTransform {w : ℂ} (hw : w ≠ 1) :
    invCayleyTransform (cayleyTransform w) = w := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  dsimp [invCayleyTransform, cayleyTransform]
  have hden : I * (1 + w) / (1 - w) + I ≠ 0 := by
    have h : I * (1 + w) / (1 - w) + I = 2 * I / (1 - w) := by
      field_simp [h1w]
      ring
    rw [h]
    exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) h1w
  field_simp [h1w, hden]
  ring

theorem cayleyTransform_invCayleyTransform {z : ℂ} (hz : z + I ≠ 0) :
    cayleyTransform (invCayleyTransform z) = z := by
  dsimp [cayleyTransform, invCayleyTransform]
  have hden : 1 - (z - I) / (z + I) ≠ 0 := by
    have h : 1 - (z - I) / (z + I) = 2 * I / (z + I) := by
      field_simp [hz]
      ring
    rw [h]
    exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hz
  field_simp [hz, hden]
  ring

private lemma cayleyTransform_add_I_ne_zero {w : ℂ} (hw : w ≠ 1) :
    cayleyTransform w + I ≠ 0 := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  dsimp [cayleyTransform]
  have h : I * (1 + w) / (1 - w) + I = 2 * I / (1 - w) := by
    field_simp [h1w]
    ring
  rw [h]
  exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) h1w

/-- For $w \ne 1$, the Cayley transform $z = i(1 + w)/(1 - w)$ is real if and only if
$w$ lies on the unit circle. -/
theorem cayleyTransform_mem_real_iff_norm_eq_one {w : ℂ} (hw : w ≠ 1) :
    (cayleyTransform w).im = 0 ↔ w ∈ sphere (0 : ℂ) 1 := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hnsq_pos : 0 < normSq (1 - w) := normSq_pos.mpr h1w
  dsimp [cayleyTransform]
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc]
  have him : (I * (1 + w) * (starRingEnd ℂ) (1 - w)).im = 1 - normSq w := by
    simp [Complex.normSq_apply]
    ring
  have hre_inv : (((normSq (1 - w) : ℝ)⁻¹ : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
  have hre_inv' : (((normSq (1 - w) : ℝ)⁻¹ : ℝ) : ℂ).re = (normSq (1 - w))⁻¹ := Complex.ofReal_re _
  rw [Complex.mul_im, hre_inv, mul_zero, zero_add, hre_inv', him,
    mul_eq_zero, inv_eq_zero, or_iff_left hnsq_pos.ne', sub_eq_zero, eq_comm,
    mem_sphere_zero_iff_norm, Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    nlinarith [norm_nonneg w]
  · intro h
    rw [h]
    norm_num

/-- Vieta's relations for the four roots $w_1, w_2, w_3, w_4$ of
$r e^{-i\theta} w^4 - w^3 + w - r e^{i\theta} = 0$ when $r \ne 0$. -/
theorem vieta_infSourceQuartic {r θ : ℝ} (hr : r ≠ 0) {w₁ w₂ w₃ w₄ : ℂ}
    (hfac : infSourceQuartic r θ =
      C ((r : ℂ) * exp (-(θ : ℂ) * I)) *
        (X - C w₁) * (X - C w₂) * (X - C w₃) * (X - C w₄)) :
    (w₁ + w₂ + w₃ + w₄) * (r : ℂ) - exp ((θ : ℂ) * I) = 0 ∧
      w₁ * (w₂ + w₃ + w₄) + w₂ * (w₃ + w₄) + w₃ * w₄ = 0 ∧
      (w₁ * w₂ * w₃ + w₁ * w₂ * w₄ + w₁ * w₃ * w₄ + w₂ * w₃ * w₄) * (r : ℂ) +
        exp ((θ : ℂ) * I) = 0 ∧
      w₁ * w₂ * w₃ * w₄ + exp (2 * (θ : ℂ) * I) = 0 := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hc3 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 3) hfac
  have hc2 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 2) hfac
  have hc1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) hfac
  have hc0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) hfac
  simp only [infSourceQuartic, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
    mul_sub, sub_mul] at hc3 hc2 hc1 hc0
  norm_num at hc3 hc2 hc1 hc0
  have hexp_mul : exp (-((θ : ℂ) * I)) * exp ((θ : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hexp2 : exp ((θ : ℂ) * I) * exp ((θ : ℂ) * I) = exp (2 * (θ : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (w₁ + w₂ + w₃ + w₄) * (r : ℂ) * exp (-((θ : ℂ) * I)) = 1 := by
      linear_combination -hc3.symm
    calc (w₁ + w₂ + w₃ + w₄) * (r : ℂ) - exp ((θ : ℂ) * I)
        = ((w₁ + w₂ + w₃ + w₄) * (r : ℂ) * exp (-((θ : ℂ) * I))) * exp ((θ : ℂ) * I) -
            exp ((θ : ℂ) * I) := by
          rw [mul_assoc _ (exp (-((θ : ℂ) * I))) (exp ((θ : ℂ) * I)), hexp_mul, mul_one]
      _ = 1 * exp ((θ : ℂ) * I) - exp ((θ : ℂ) * I) := by rw [h1]
      _ = 0 := by ring
  · have h2 : (r : ℂ) * exp (-((θ : ℂ) * I)) *
        (w₁ * (w₂ + w₃ + w₄) + w₂ * (w₃ + w₄) + w₃ * w₄) = 0 := by
      linear_combination -hc2
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hrc (Complex.exp_ne_zero _))
  · have h3 : (w₁ * w₂ * w₃ + w₁ * w₂ * w₄ + w₁ * w₃ * w₄ + w₂ * w₃ * w₄) *
        (r : ℂ) * exp (-((θ : ℂ) * I)) = -1 := by
      linear_combination -hc1.symm
    calc (w₁ * w₂ * w₃ + w₁ * w₂ * w₄ + w₁ * w₃ * w₄ + w₂ * w₃ * w₄) * (r : ℂ) +
          exp ((θ : ℂ) * I)
        = ((w₁ * w₂ * w₃ + w₁ * w₂ * w₄ + w₁ * w₃ * w₄ + w₂ * w₃ * w₄) *
            (r : ℂ) * exp (-((θ : ℂ) * I))) * exp ((θ : ℂ) * I) + exp ((θ : ℂ) * I) := by
          rw [mul_assoc _ (exp (-((θ : ℂ) * I))) (exp ((θ : ℂ) * I)), hexp_mul, mul_one]
      _ = (-1) * exp ((θ : ℂ) * I) + exp ((θ : ℂ) * I) := by rw [h3]
      _ = 0 := by ring
  · have h0 : (r : ℂ) * (w₁ * w₂ * w₃ * w₄ * exp (-((θ : ℂ) * I)) + exp ((θ : ℂ) * I)) = 0 := by
      linear_combination -hc0
    have h0' : w₁ * w₂ * w₃ * w₄ * exp (-((θ : ℂ) * I)) + exp ((θ : ℂ) * I) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hrc
    calc w₁ * w₂ * w₃ * w₄ + exp (2 * (θ : ℂ) * I)
        = (w₁ * w₂ * w₃ * w₄ * exp (-((θ : ℂ) * I)) + exp ((θ : ℂ) * I)) *
            exp ((θ : ℂ) * I) := by
          rw [add_mul, mul_assoc _ (exp (-((θ : ℂ) * I))) (exp ((θ : ℂ) * I)), hexp_mul,
            mul_one, hexp2]
      _ = 0 * exp ((θ : ℂ) * I) := by rw [h0']
      _ = 0 := zero_mul _

/-- The real fourth-degree polynomial obtained from `infSourceQuartic` under the Cayley
transform $z = i(1 + w)/(1 - w)$ (with the corrected linear coefficient $-2(2r\cos\theta + 1)$).
-/
noncomputable def cayleyQuartic (r θ : ℝ) : Polynomial ℝ :=
  C (r * Real.sin θ) * X ^ 4 +
    C (2 * (2 * r * Real.cos θ - 1)) * X ^ 3 -
    C (6 * r * Real.sin θ) * X ^ 2 -
    C (2 * (2 * r * Real.cos θ + 1)) * X +
    C (r * Real.sin θ)

@[simp] theorem cayleyQuartic_eval (r θ z : ℝ) :
    (cayleyQuartic r θ).eval z =
      r * Real.sin θ * z ^ 4 +
        2 * (2 * r * Real.cos θ - 1) * z ^ 3 -
        6 * r * Real.sin θ * z ^ 2 -
        2 * (2 * r * Real.cos θ + 1) * z +
        r * Real.sin θ := by
  simp [cayleyQuartic]

/-- Evaluation of `cayleyQuartic r θ` mapped to `ℂ` at a real point `z` equals the coercion of
its real evaluation. -/
theorem cayleyQuartic_eval_ofReal (r θ z : ℝ) :
    (Polynomial.map (algebraMap ℝ ℂ) (cayleyQuartic r θ)).eval (z : ℂ) =
      (((cayleyQuartic r θ).eval z : ℝ) : ℂ) := by
  simp [cayleyQuartic]

/-- Under the inverse Cayley transform $w = (z - i)/(z + i)$, the roots of `infSourceQuartic`
with $z + i \ne 0$ coincide with the roots of `cayleyQuartic`. -/
theorem infSourceQuartic_eval_invCayleyTransform (r θ : ℝ) {z : ℂ} (hz : z + I ≠ 0) :
    (infSourceQuartic r θ).eval (invCayleyTransform z) = 0 ↔
      (Polynomial.map (algebraMap ℝ ℂ) (cayleyQuartic r θ)).eval z = 0 := by
  have hexp_pos : exp ((θ : ℂ) * I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I :=
    Complex.exp_ofReal_mul_I θ
  have hexp_neg : exp (-(θ : ℂ) * I) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
    have h := Complex.exp_ofReal_mul_I (-θ)
    simpa [sub_eq_add_neg] using h
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (I : ℂ) ^ 3 = -I := by
    calc (I : ℂ) ^ 3 = I ^ 2 * I := by ring
      _ = -I := by rw [hI2]; ring
  have hI5 : (I : ℂ) ^ 5 = I := by
    calc (I : ℂ) ^ 5 = (I ^ 2) ^ 2 * I := by ring
      _ = I := by rw [hI2]; ring
  have hid : (z + I) ^ 4 * (infSourceQuartic r θ).eval (invCayleyTransform z) =
      (-2 * I) * (Polynomial.map (algebraMap ℝ ℂ) (cayleyQuartic r θ)).eval z := by
    rw [infSourceQuartic_eval]
    dsimp [invCayleyTransform, cayleyQuartic]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_pow, eval_add, eval_sub, eval_mul, eval_C, eval_X,
      eval_pow]
    push_cast
    rw [hexp_pos, hexp_neg]
    field_simp [hz]
    ring_nf
    rw [hI5, hI3]
    ring_nf
    rfl
  have h1 : (z + I) ^ 4 ≠ 0 := pow_ne_zero 4 hz
  have h2 : (-2 : ℂ) * I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  constructor
  · intro h
    rw [h, mul_zero] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left h2
  · intro h
    rw [h, mul_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left h1

/-! ### Quartic discriminant invariants and Rees's criterion -/

/-- The discriminant $\Delta$ of a real quartic polynomial $a x^4 + b x^3 + c x^2 + d x + e$. -/
def quarticDiscriminant (a b c d e : ℝ) : ℝ :=
  256 * e ^ 3 * a ^ 3 +
    (-192 * e ^ 2 * d * b - 128 * e ^ 2 * c ^ 2 + 144 * e * d ^ 2 * c - 27 * d ^ 4) * a ^ 2 +
    ((144 * e ^ 2 * c - 6 * e * d ^ 2) * b ^ 2 +
      (-80 * e * d * c ^ 2 + 18 * d ^ 3 * c) * b +
      16 * e * c ^ 4 - 4 * d ^ 2 * c ^ 3) * a -
    27 * e ^ 2 * b ^ 4 + (18 * e * d * c - 4 * d ^ 3) * b ^ 3 +
    (-4 * e * c ^ 3 + d ^ 2 * c ^ 2) * b ^ 2

/-- The quadratic invariant $P = 8ac - 3b^2$ of a real quartic polynomial
$a x^4 + b x^3 + c x^2 + d x + e$. -/
def quarticP (a b c : ℝ) : ℝ :=
  8 * a * c - 3 * b ^ 2

/-- The quartic invariant $D = 64 a^3 e - 16 a^2 c^2 + 16 a b^2 c - 16 a^2 d b - 3 b^4$ of a
real quartic polynomial $a x^4 + b x^3 + c x^2 + d x + e$. -/
def quarticD (a b c d e : ℝ) : ℝ :=
  64 * a ^ 3 * e - 16 * a ^ 2 * c ^ 2 + 16 * a * b ^ 2 * c - 16 * a ^ 2 * d * b - 3 * b ^ 4

/-- Unfolding lemma for `quarticD`. -/
theorem quarticD_def (a b c d e : ℝ) :
    quarticD a b c d e =
      64 * a ^ 3 * e - 16 * a ^ 2 * c ^ 2 +
        16 * a * b ^ 2 * c - 16 * a ^ 2 * d * b - 3 * b ^ 4 := by
  simp [quarticD]

/-- For $r > 1$ and any $\theta \in \mathbb{R}$, the discriminant $\Delta$ of `cayleyQuartic` is
strictly positive. -/
theorem cayley_quartic_discriminant_pos {r θ : ℝ} (hr : 1 < r) :
    0 < quarticDiscriminant (r * Real.sin θ) (2 * (2 * r * Real.cos θ - 1))
      (-6 * r * Real.sin θ) (-2 * (2 * r * Real.cos θ + 1)) (r * Real.sin θ) := by
  set s := Real.sin θ
  set c := Real.cos θ
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by
    calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = (1 - s ^ 2) ^ 2 := by rw [hc2]
  have hc6 : c ^ 6 = (1 - s ^ 2) ^ 3 := by
    calc c ^ 6 = (c ^ 2) ^ 3 := by ring
      _ = (1 - s ^ 2) ^ 3 := by rw [hc2]
  have hid : quarticDiscriminant (r * s) (2 * (2 * r * c - 1)) (-6 * r * s)
      (-2 * (2 * r * c + 1)) (r * s) =
      256 * (64 * r ^ 6 - 48 * r ^ 4 + (-27 * s ^ 2 + 12) * r ^ 2 - 1) := by
    dsimp [quarticDiscriminant]
    ring_nf
    rw [hc6, hc4, hc2]
    ring
  rw [hid]
  have hs_le : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hr2 : 1 < r ^ 2 := by nlinarith
  have hr4 : 1 < r ^ 4 := by nlinarith [sq_nonneg (r ^ 2)]
  nlinarith [sq_nonneg (r ^ 2)]

/-- For $r > 1$, the invariant $P$ of `cayleyQuartic` is strictly negative. -/
theorem cayley_quartic_P_neg {r θ : ℝ} (hr : 1 < r) :
    quarticP (r * Real.sin θ) (2 * (2 * r * Real.cos θ - 1)) (-6 * r * Real.sin θ) < 0 := by
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hid : quarticP (r * Real.sin θ) (2 * (2 * r * Real.cos θ - 1)) (-6 * r * Real.sin θ) =
      -12 * (4 * r * (r - Real.cos θ) + 1) := by
    dsimp [quarticP]
    linear_combination -48 * r ^ 2 * hsc
  rw [hid]
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith

/-- For $r > 1$, the invariant $D$ of `cayleyQuartic` is strictly negative. -/
theorem cayley_quartic_D_neg {r θ : ℝ} (hr : 1 < r) :
    quarticD (r * Real.sin θ) (2 * (2 * r * Real.cos θ - 1)) (-6 * r * Real.sin θ)
      (-2 * (2 * r * Real.cos θ + 1)) (r * Real.sin θ) < 0 := by
  set s := r - 1
  set v := 1 - Real.cos θ
  have hs_pos : 0 < s := by linarith
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hs2 : Real.sin θ ^ 2 = v * (2 - v) := by
    dsimp [v]
    linear_combination hsc
  have hs4 : Real.sin θ ^ 4 = (v * (2 - v)) ^ 2 := by
    calc Real.sin θ ^ 4 = (Real.sin θ ^ 2) ^ 2 := by ring
      _ = (v * (2 - v)) ^ 2 := by rw [hs2]
  have hid : -quarticD (r * Real.sin θ) (2 * (2 * r * Real.cos θ - 1)) (-6 * r * Real.sin θ)
      (-2 * (2 * r * Real.cos θ + 1)) (r * Real.sin θ) =
      (48 + 960 * v ^ 2) +
        (2432 * (v + 1 / 38) ^ 2 + 7264 / 19) * s +
        (2240 * (v + 1 / 35) ^ 2 + 40256 / 35) * s ^ 2 +
        (1024 * (v - 1 / 4) ^ 2 + 1472) * s ^ 3 +
        (256 * (v - 1) ^ 2 + 512) * s ^ 4 := by
    have hr_eq : r = 1 + s := by dsimp [s]; ring
    have hc_eq : Real.cos θ = 1 - v := by dsimp [v]; ring
    dsimp [quarticD]
    rw [hr_eq, hc_eq]
    ring_nf
    rw [hs4, hs2]
    ring
  have hpos : 0 < -quarticD (r * Real.sin θ) (2 * (2 * r * Real.cos θ - 1))
      (-6 * r * Real.sin θ) (-2 * (2 * r * Real.cos θ + 1)) (r * Real.sin θ) := by
    rw [hid]
    positivity
  exact neg_pos.mp hpos

private lemma depressed_cubic_three_roots {p q : ℝ} (hp : p < 0)
    (hdisc : 27 * q ^ 2 + 8 * p ^ 3 < 0) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      ∀ y : ℝ, 4 * y ^ 3 + 2 * p * y + q = 4 * (y - r₁) * (y - r₂) * (y - r₃) := by
  set α : ℝ := Real.sqrt (-p / 6)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hα_sq : α ^ 2 = -p / 6 := Real.sq_sqrt (by linarith)
  have h8α3_sq : (8 * α ^ 3) ^ 2 = -8 * p ^ 3 / 27 := by
    calc (8 * α ^ 3) ^ 2 = 64 * (α ^ 2) ^ 3 := by ring
      _ = 64 * (-p / 6) ^ 3 := by rw [hα_sq]
      _ = -8 * p ^ 3 / 27 := by ring
  have hq_abs : |q| < 8 * α ^ 3 := by
    have hq_sq : q ^ 2 < (8 * α ^ 3) ^ 2 := by linarith
    have h8_nonneg : 0 ≤ 8 * α ^ 3 := by positivity
    nlinarith [sq_abs q, abs_nonneg q]
  have hq_lo : -(8 * α ^ 3) < q := (abs_lt.mp hq_abs).1
  have hq_hi : q < 8 * α ^ 3 := (abs_lt.mp hq_abs).2
  set g : ℝ → ℝ := fun y ↦ 4 * y ^ 3 + 2 * p * y + q
  have hg_cont : Continuous g := by fun_prop
  have hg_neg_α : 0 < g (-α) := by
    dsimp [g]
    have h1 : 4 * (-α) ^ 3 + 2 * p * (-α) + q = 8 * α ^ 3 + q - 2 * α * (6 * α ^ 2 + p) := by
      ring
    rw [h1, hα_sq]
    linarith
  have hg_pos_α : g α < 0 := by
    dsimp [g]
    have h1 : 4 * α ^ 3 + 2 * p * α + q = -8 * α ^ 3 + q + 2 * α * (6 * α ^ 2 + p) := by ring
    rw [h1, hα_sq]
    linarith
  set B : ℝ := 1 + α + |p| + |q|
  have hB_gt_α : α < B := by
    dsimp [B]
    linarith [abs_nonneg p, abs_nonneg q]
  have hg_neg_B : g (-B) < 0 := by
    dsimp [g]
    have hB1 : 1 ≤ B := by dsimp [B]; linarith [hα_pos, abs_nonneg p, abs_nonneg q]
    have hBp : |p| ≤ B := by dsimp [B]; linarith [hα_pos, abs_nonneg q]
    have hBq : |q| ≤ B := by dsimp [B]; linarith [hα_pos, abs_nonneg p]
    have hp_le : -p ≤ B := le_trans (neg_le_abs p) hBp
    have hq_le : q ≤ B := le_trans (le_abs_self q) hBq
    nlinarith [sq_nonneg B]
  have hg_pos_B : 0 < g B := by
    dsimp [g]
    have hB1 : 1 ≤ B := by dsimp [B]; linarith [hα_pos, abs_nonneg p, abs_nonneg q]
    have hBp : |p| ≤ B := by dsimp [B]; linarith [hα_pos, abs_nonneg q]
    have hBq : |q| ≤ B := by dsimp [B]; linarith [hα_pos, abs_nonneg p]
    have hp_le : -p ≤ B := le_trans (neg_le_abs p) hBp
    have hq_le : -q ≤ B := le_trans (neg_le_abs q) hBq
    nlinarith [sq_nonneg B]
  obtain ⟨r₁, hr₁_mem, hr₁⟩ :=
    intermediate_value_Icc (by linarith : -B ≤ -α) hg_cont.continuousOn
      ⟨hg_neg_B.le, hg_neg_α.le⟩
  obtain ⟨r₂, hr₂_mem, hr₂⟩ :=
    intermediate_value_Icc' (by linarith : -α ≤ α) hg_cont.continuousOn
      ⟨hg_pos_α.le, hg_neg_α.le⟩
  obtain ⟨r₃, hr₃_mem, hr₃⟩ :=
    intermediate_value_Icc (by linarith : α ≤ B) hg_cont.continuousOn
      ⟨hg_pos_α.le, hg_pos_B.le⟩
  have hr₁_lt : r₁ < -α := lt_of_le_of_ne hr₁_mem.2 fun h ↦ by rw [h] at hr₁; linarith
  have hr₂_gt : -α < r₂ := lt_of_le_of_ne hr₂_mem.1 fun h ↦ by rw [← h] at hr₂; linarith
  have hr₂_lt : r₂ < α := lt_of_le_of_ne hr₂_mem.2 fun h ↦ by rw [h] at hr₂; linarith
  have hr₃_gt : α < r₃ := lt_of_le_of_ne hr₃_mem.1 fun h ↦ by rw [← h] at hr₃; linarith
  refine ⟨r₁, r₂, r₃, lt_trans hr₁_lt hr₂_gt, lt_trans hr₂_lt hr₃_gt, fun y ↦ ?_⟩
  have hr₁' : 4 * r₁ ^ 3 + 2 * p * r₁ + q = 0 := hr₁
  have hr₂' : 4 * r₂ ^ 3 + 2 * p * r₂ + q = 0 := hr₂
  have hr₃' : 4 * r₃ ^ 3 + 2 * p * r₃ + q = 0 := hr₃
  have h12 : 4 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) + 2 * p = 0 := by
    have hdiff : 4 * (r₂ - r₁) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) + 2 * p * (r₂ - r₁) = 0 := by
      linear_combination hr₂' - hr₁'
    have hne : r₂ - r₁ ≠ 0 := by linarith
    exact mul_left_cancel₀ hne (by linear_combination hdiff)
  have h23 : 4 * (r₂ ^ 2 + r₂ * r₃ + r₃ ^ 2) + 2 * p = 0 := by
    have hdiff : 4 * (r₃ - r₂) * (r₂ ^ 2 + r₂ * r₃ + r₃ ^ 2) + 2 * p * (r₃ - r₂) = 0 := by
      linear_combination hr₃' - hr₂'
    have hne : r₃ - r₂ ≠ 0 := by linarith
    exact mul_left_cancel₀ hne (by linear_combination hdiff)
  have hsum : r₁ + r₂ + r₃ = 0 := by
    have hdiff : 4 * (r₃ - r₁) * (r₁ + r₂ + r₃) = 0 := by
      linear_combination h23 - h12
    have hne : 4 * (r₃ - r₁) ≠ 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  have hp_eq : p = 2 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) := by
    linear_combination (1 / 2 : ℝ) * h12 - 2 * (r₁ + r₂) * hsum
  have hq_eq : q = -4 * r₁ * r₂ * r₃ := by
    linear_combination hr₁' - 2 * r₁ * hp_eq - 4 * r₁ ^ 2 * hsum
  rw [hp_eq, hq_eq]
  linear_combination 4 * y ^ 2 * hsum

private lemma depressed_quartic_exists_neg {p q s : ℝ} (hp : p < 0)
    (hD0 : 0 < p ^ 2 - 4 * s) :
    ∃ y₀ : ℝ, y₀ ^ 4 + p * y₀ ^ 2 + q * y₀ + s < 0 := by
  set β : ℝ := Real.sqrt (-p / 2)
  have hβ_sq : β ^ 2 = -p / 2 := Real.sq_sqrt (by linarith)
  have hβ_nonneg : 0 ≤ β := Real.sqrt_nonneg _
  by_cases hq : 0 ≤ q
  · refine ⟨-β, ?_⟩
    have h1 : (-β) ^ 4 + p * (-β) ^ 2 + q * (-β) + s =
        (β ^ 2 + p / 2) ^ 2 - (p ^ 2 - 4 * s) / 4 - q * β := by ring
    rw [h1, hβ_sq]
    nlinarith
  · refine ⟨β, ?_⟩
    have h1 : β ^ 4 + p * β ^ 2 + q * β + s =
        (β ^ 2 + p / 2) ^ 2 - (p ^ 2 - 4 * s) / 4 + q * β := by ring
    rw [h1, hβ_sq]
    nlinarith

private lemma sign_pattern_of_prod_pos {x₁ x₂ x₃ : ℝ} (hprod : 0 < x₁ * x₂ * x₃)
    (h21 : x₁ ≤ x₂) (h23 : x₃ ≤ x₂) (hmin : min x₁ x₃ < 0) :
    x₁ < 0 ∧ 0 < x₂ ∧ x₃ < 0 := by
  have hx1_ne : x₁ ≠ 0 := fun h ↦ by simp [h] at hprod
  have hx2_ne : x₂ ≠ 0 := fun h ↦ by simp [h] at hprod
  have hx3_ne : x₃ ≠ 0 := fun h ↦ by simp [h] at hprod
  refine ⟨?_, ?_, ?_⟩
  · by_contra hge1
    push Not at hge1
    have hx1_pos : 0 < x₁ := lt_of_le_of_ne hge1 (Ne.symm hx1_ne)
    have hx3_neg : x₃ < 0 := by
      rcases min_lt_iff.mp hmin with h1 | h3
      · linarith
      · exact h3
    have hx2_pos : 0 < x₂ := lt_of_lt_of_le hx1_pos h21
    have h12_pos : 0 < x₁ * x₂ := mul_pos hx1_pos hx2_pos
    nlinarith
  · by_contra hle2
    push Not at hle2
    have hx2_neg : x₂ < 0 := lt_of_le_of_ne hle2 hx2_ne
    have hx1_neg : x₁ < 0 := lt_of_le_of_lt h21 hx2_neg
    have hx3_neg : x₃ < 0 := lt_of_le_of_lt h23 hx2_neg
    have h12_pos : 0 < x₁ * x₂ := mul_pos_of_neg_of_neg hx1_neg hx2_neg
    nlinarith
  · by_contra hge3
    push Not at hge3
    have hx3_pos : 0 < x₃ := lt_of_le_of_ne hge3 (Ne.symm hx3_ne)
    have hx1_neg : x₁ < 0 := by
      rcases min_lt_iff.mp hmin with h1 | h3
      · exact h1
      · linarith
    have hx2_pos : 0 < x₂ := lt_of_lt_of_le hx3_pos h23
    have h23_pos : 0 < x₂ * x₃ := mul_pos hx2_pos hx3_pos
    nlinarith

private lemma depressed_quartic_crit_signs {p q s : ℝ} (hp : p < 0)
    (hD0 : 0 < p ^ 2 - 4 * s)
    (hΔ0 : 0 < 256 * s ^ 3 - 128 * p ^ 2 * s ^ 2 + 144 * p * q ^ 2 * s -
      27 * q ^ 4 + 16 * p ^ 4 * s - 4 * p ^ 3 * q ^ 2) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      (r₁ ^ 4 + p * r₁ ^ 2 + q * r₁ + s) < 0 ∧
      0 < (r₂ ^ 4 + p * r₂ ^ 2 + q * r₂ + s) ∧
      (r₃ ^ 4 + p * r₃ ^ 2 + q * r₃ + s) < 0 := by
  have hcubic_disc : 27 * q ^ 2 + 8 * p ^ 3 < 0 := by
    by_contra hge
    push Not at hge
    set u := p ^ 2 - 4 * s
    set w := 27 * q ^ 2 + 8 * p ^ 3
    have hid : 27 * (256 * s ^ 3 - 128 * p ^ 2 * s ^ 2 + 144 * p * q ^ 2 * s -
        27 * q ^ 4 + 16 * p ^ 4 * s - 4 * p ^ 3 * q ^ 2) =
        -4 * (3 * u - 4 * p ^ 2) ^ 2 * (3 * u + 5 * p ^ 2) +
          12 * p * (4 * p ^ 2 - 3 * u) * w - w ^ 2 := by
      dsimp [u, w]
      ring
    by_cases hu : 3 * u ≤ 4 * p ^ 2
    · have h1 : 0 ≤ 4 * (3 * u - 4 * p ^ 2) ^ 2 * (3 * u + 5 * p ^ 2) := by
        have : 0 < u := hD0
        positivity
      have h2 : 12 * p * (4 * p ^ 2 - 3 * u) * w ≤ 0 := by
        have : 12 * p * (4 * p ^ 2 - 3 * u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (by linarith)
        exact mul_nonpos_of_nonpos_of_nonneg this hge
      nlinarith [sq_nonneg w]
    · push Not at hu
      have hid2 : -4 * (3 * u - 4 * p ^ 2) ^ 2 * (3 * u + 5 * p ^ 2) +
          12 * p * (4 * p ^ 2 - 3 * u) * w - w ^ 2 =
          4 * (3 * u - 4 * p ^ 2) ^ 2 * (4 * p ^ 2 - 3 * u) -
            (w - 6 * p * (4 * p ^ 2 - 3 * u)) ^ 2 := by ring
      have h1 : 4 * (3 * u - 4 * p ^ 2) ^ 2 * (4 * p ^ 2 - 3 * u) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      nlinarith [sq_nonneg (w - 6 * p * (4 * p ^ 2 - 3 * u))]
  obtain ⟨r₁, r₂, r₃, hr₁₂, hr₂₃, hfac⟩ := depressed_cubic_three_roots hp hcubic_disc
  set f : ℝ → ℝ := fun y ↦ y ^ 4 + p * y ^ 2 + q * y + s
  have hsum : r₁ + r₂ + r₃ = 0 := by
    have h1 := hfac 1
    have h0 := hfac 0
    have hm1 := hfac (-1)
    linarith
  have hr₃_eq : r₃ = -r₁ - r₂ := by linarith
  have hp_eq : p = -2 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) := by
    have h1 := hfac 1
    have h0 := hfac 0
    rw [hr₃_eq] at h1 h0
    linarith
  have hq_eq : q = 4 * r₁ * r₂ * (r₁ + r₂) := by
    have h0 := hfac 0
    rw [hr₃_eq] at h0
    linarith
  have hprod : 256 * (f r₁ * f r₂ * f r₃) =
      256 * s ^ 3 - 128 * p ^ 2 * s ^ 2 + 144 * p * q ^ 2 * s -
        27 * q ^ 4 + 16 * p ^ 4 * s - 4 * p ^ 3 * q ^ 2 := by
    dsimp [f]
    rw [hr₃_eq, hp_eq, hq_eq]
    ring
  have hprod_pos : 0 < f r₁ * f r₂ * f r₃ := by linarith
  have hdiff_id (a b : ℝ) : f a - f b =
      (a - b) ^ 2 * ((a + b) ^ 2 + 2 * b ^ 2 + p) + (4 * b ^ 3 + 2 * p * b + q) * (a - b) := by
    dsimp [f]
    ring
  have hr₁_crit : 4 * r₁ ^ 3 + 2 * p * r₁ + q = 0 := by rw [hfac]; ring
  have hr₂_crit : 4 * r₂ ^ 3 + 2 * p * r₂ + q = 0 := by rw [hfac]; ring
  have hr₃_crit : 4 * r₃ ^ 3 + 2 * p * r₃ + q = 0 := by rw [hfac]; ring
  have hr₁_neg : r₁ < 0 := by linarith
  have hr₃_pos : 0 < r₃ := by linarith
  have hfr₂_ge_r₁ : f r₁ ≤ f r₂ := by
    have h1 := hdiff_id r₁ r₂
    rw [hr₂_crit, zero_mul, add_zero] at h1
    have hpos_fac : (r₁ + r₂) ^ 2 + 2 * r₂ ^ 2 + p ≤ 0 := by
      have hid_fac : (r₁ + r₂) ^ 2 + 2 * r₂ ^ 2 + p = -(r₁ - r₂) * (r₁ + r₂) := by
        rw [hp_eq]
        ring
      rw [hid_fac]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    exact sub_nonpos.mp (h1 ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hpos_fac)
  have hfr₂_ge_r₃ : f r₃ ≤ f r₂ := by
    have h1 := hdiff_id r₃ r₂
    rw [hr₂_crit, zero_mul, add_zero] at h1
    have hpos_fac : (r₃ + r₂) ^ 2 + 2 * r₂ ^ 2 + p ≤ 0 := by
      have hid_fac : (r₃ + r₂) ^ 2 + 2 * r₂ ^ 2 + p = -(r₃ - r₂) * (r₃ + r₂) := by
        rw [hr₃_eq, hp_eq]
        ring
      rw [hid_fac]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    exact sub_nonpos.mp (h1 ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hpos_fac)
  obtain ⟨y₀, hy₀⟩ := depressed_quartic_exists_neg (q := q) hp hD0
  have hy₀_ge : min (f r₁) (f r₃) ≤ f y₀ := by
    rw [min_le_iff]
    by_cases hy_le : y₀ ≤ r₂
    · left
      have h1 := hdiff_id y₀ r₁
      rw [hr₁_crit, zero_mul, add_zero] at h1
      have hfac_nonneg : 0 ≤ (y₀ + r₁) ^ 2 + 2 * r₁ ^ 2 + p := by
        by_cases hr12_sum : 0 ≤ r₁ + r₂
        · have hid1 : 2 * r₁ ^ 2 + p = 2 * r₂ * r₃ := by rw [hr₃_eq, hp_eq]; ring
          have hr2_pos : 0 < r₂ := by linarith
          have h23_pos : 0 ≤ 2 * r₂ * r₃ := mul_nonneg (by linarith) hr₃_pos.le
          linarith [sq_nonneg (y₀ + r₁)]
        · push Not at hr12_sum
          have hid1 : (r₂ + r₁) ^ 2 + 2 * r₁ ^ 2 + p = (r₁ - r₂) * (r₁ + r₂) := by
            rw [hp_eq]
            ring
          have hsq_ge : (r₂ + r₁) ^ 2 ≤ (y₀ + r₁) ^ 2 := by
            have hdiff_sq : (y₀ + r₁) ^ 2 - (r₂ + r₁) ^ 2 = (y₀ - r₂) * (y₀ + r₂ + 2 * r₁) := by
              ring
            have hprod_sq : 0 ≤ (y₀ - r₂) * (y₀ + r₂ + 2 * r₁) :=
              mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
            linarith
          have hprod12 : 0 ≤ (r₁ - r₂) * (r₁ + r₂) :=
            mul_nonneg_of_nonpos_of_nonpos (by linarith) hr12_sum.le
          linarith
      exact sub_nonneg.mp (h1 ▸ mul_nonneg (sq_nonneg _) hfac_nonneg)
    · right
      have h1 := hdiff_id y₀ r₃
      rw [hr₃_crit, zero_mul, add_zero] at h1
      have hfac_nonneg : 0 ≤ (y₀ + r₃) ^ 2 + 2 * r₃ ^ 2 + p := by
        by_cases hr23_sum : r₂ + r₃ ≤ 0
        · have hid3 : 2 * r₃ ^ 2 + p = 2 * r₁ * r₂ := by rw [hr₃_eq, hp_eq]; ring
          have hr2_neg : r₂ < 0 := by linarith
          have h12_pos : 0 ≤ 2 * r₁ * r₂ :=
            mul_nonneg_of_nonpos_of_nonpos (by linarith) hr2_neg.le
          linarith [sq_nonneg (y₀ + r₃)]
        · push Not at hr23_sum
          have hid3 : (r₂ + r₃) ^ 2 + 2 * r₃ ^ 2 + p = (r₃ - r₂) * (r₃ + r₂) := by
            rw [hr₃_eq, hp_eq]
            ring
          have hsq_ge : (r₂ + r₃) ^ 2 ≤ (y₀ + r₃) ^ 2 := by
            have hdiff_sq : (y₀ + r₃) ^ 2 - (r₂ + r₃) ^ 2 = (y₀ - r₂) * (y₀ + r₂ + 2 * r₃) := by
              ring
            have hprod_sq : 0 ≤ (y₀ - r₂) * (y₀ + r₂ + 2 * r₃) :=
              mul_nonneg (by linarith) (by linarith)
            linarith
          have hprod23 : 0 ≤ (r₃ - r₂) * (r₃ + r₂) :=
            mul_nonneg (by linarith) (by linarith : 0 ≤ r₃ + r₂)
          linarith
      exact sub_nonneg.mp (h1 ▸ mul_nonneg (sq_nonneg _) hfac_nonneg)
  have hmin_neg : min (f r₁) (f r₃) < 0 := lt_of_le_of_lt hy₀_ge hy₀
  obtain ⟨hs1, hs2, hs3⟩ := sign_pattern_of_prod_pos hprod_pos hfr₂_ge_r₁ hfr₂_ge_r₃ hmin_neg
  exact ⟨r₁, r₂, r₃, hr₁₂, hr₂₃, hs1, hs2, hs3⟩

private lemma monic_quartic_eq_prod_of_four_roots {R : Type*} [Field R]
    (P : Polynomial R) (hmon : P.Monic) (hdeg : P.natDegree = 4)
    {y₁ y₂ y₃ y₄ : R} (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h14 : y₁ ≠ y₄)
    (h23 : y₂ ≠ y₃) (h24 : y₂ ≠ y₄) (h34 : y₃ ≠ y₄)
    (hr1 : P.eval y₁ = 0) (hr2 : P.eval y₂ = 0) (hr3 : P.eval y₃ = 0) (hr4 : P.eval y₄ = 0) :
    P = (X - C y₁) * (X - C y₂) * (X - C y₃) * (X - C y₄) := by
  obtain ⟨Q1, hQ1⟩ := Polynomial.dvd_iff_isRoot.mpr hr1
  have hQ1_mon : Q1.Monic :=
    Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C y₁) (hQ1 ▸ hmon)
  have hQ1_deg : Q1.natDegree = 3 := by
    have := congrArg Polynomial.natDegree hQ1
    rw [hdeg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero y₁) hQ1_mon.ne_zero,
      Polynomial.natDegree_X_sub_C] at this
    omega
  have hr2_Q1 : Q1.eval y₂ = 0 := by
    have := congrArg (fun p : Polynomial R ↦ p.eval y₂) hQ1
    simp only [hr2, eval_mul, eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr h12.symm)
  obtain ⟨Q2, hQ2⟩ := Polynomial.dvd_iff_isRoot.mpr hr2_Q1
  have hQ2_mon : Q2.Monic :=
    Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C y₂) (hQ2 ▸ hQ1_mon)
  have hQ2_deg : Q2.natDegree = 2 := by
    have := congrArg Polynomial.natDegree hQ2
    rw [hQ1_deg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero y₂) hQ2_mon.ne_zero,
      Polynomial.natDegree_X_sub_C] at this
    omega
  have hr3_Q1 : Q1.eval y₃ = 0 := by
    have := congrArg (fun p : Polynomial R ↦ p.eval y₃) hQ1
    simp only [hr3, eval_mul, eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr h13.symm)
  have hr3_Q2 : Q2.eval y₃ = 0 := by
    have := congrArg (fun p : Polynomial R ↦ p.eval y₃) hQ2
    simp only [hr3_Q1, eval_mul, eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr h23.symm)
  obtain ⟨Q3, hQ3⟩ := Polynomial.dvd_iff_isRoot.mpr hr3_Q2
  have hQ3_mon : Q3.Monic :=
    Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C y₃) (hQ3 ▸ hQ2_mon)
  have hQ3_deg : Q3.natDegree = 1 := by
    have := congrArg Polynomial.natDegree hQ3
    rw [hQ2_deg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero y₃) hQ3_mon.ne_zero,
      Polynomial.natDegree_X_sub_C] at this
    omega
  have hr4_Q1 : Q1.eval y₄ = 0 := by
    have := congrArg (fun p : Polynomial R ↦ p.eval y₄) hQ1
    simp only [hr4, eval_mul, eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr h14.symm)
  have hr4_Q2 : Q2.eval y₄ = 0 := by
    have := congrArg (fun p : Polynomial R ↦ p.eval y₄) hQ2
    simp only [hr4_Q1, eval_mul, eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr h24.symm)
  have hr4_Q3 : Q3.eval y₄ = 0 := by
    have := congrArg (fun p : Polynomial R ↦ p.eval y₄) hQ3
    simp only [hr4_Q2, eval_mul, eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr h34.symm)
  obtain ⟨Q4, hQ4⟩ := Polynomial.dvd_iff_isRoot.mpr hr4_Q3
  have hQ4_mon : Q4.Monic :=
    Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C y₄) (hQ4 ▸ hQ3_mon)
  have hQ4_deg : Q4.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hQ4
    rw [hQ3_deg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero y₄) hQ4_mon.ne_zero,
      Polynomial.natDegree_X_sub_C] at this
    omega
  have hQ4_eq_one : Q4 = 1 := by
    ext n
    cases n with
    | zero =>
      have hl : Q4.coeff Q4.natDegree = 1 := hQ4_mon.leadingCoeff
      rw [hQ4_deg] at hl
      simpa using hl
    | succ k =>
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q4.natDegree < k + 1),
        Polynomial.coeff_one]
  rw [hQ1, hQ2, hQ3, hQ4, hQ4_eq_one, mul_one]
  ring

private lemma depressed_quartic_splits_real {p q s r₁ r₂ r₃ : ℝ}
    (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (hf1 : r₁ ^ 4 + p * r₁ ^ 2 + q * r₁ + s < 0)
    (hf2 : 0 < r₂ ^ 4 + p * r₂ ^ 2 + q * r₂ + s)
    (hf3 : r₃ ^ 4 + p * r₃ ^ 2 + q * r₃ + s < 0) :
    ∃ y₁ y₂ y₃ y₄ : ℝ, ∀ y : ℂ,
      y ^ 4 + (p : ℂ) * y ^ 2 + (q : ℂ) * y + (s : ℂ) =
        (y - (y₁ : ℂ)) * (y - (y₂ : ℂ)) * (y - (y₃ : ℂ)) * (y - (y₄ : ℂ)) := by
  set f : ℝ → ℝ := fun y ↦ y ^ 4 + p * y ^ 2 + q * y + s
  have hf_cont : Continuous f := by fun_prop
  set B : ℝ := 4 + |r₁| + |r₂| + |r₃| + |p| + |q| + |s|
  have hB4_const : 4 ≤ B := by
    dsimp [B]
    linarith [abs_nonneg r₁, abs_nonneg r₂, abs_nonneg r₃, abs_nonneg p, abs_nonneg q, abs_nonneg s]
  have hB1 : 1 ≤ B := by linarith
  have hBr1 : -B < r₁ := by
    have : |r₁| < B := by
      dsimp [B]
      linarith [abs_nonneg r₂, abs_nonneg r₃, abs_nonneg p, abs_nonneg q, abs_nonneg s]
    linarith [neg_abs_le r₁]
  have hr3B : r₃ < B := by
    have : |r₃| < B := by
      dsimp [B]
      linarith [abs_nonneg r₁, abs_nonneg r₂, abs_nonneg p, abs_nonneg q, abs_nonneg s]
    linarith [le_abs_self r₃]
  have hBp : |p| ≤ B := by
    dsimp [B]
    linarith [abs_nonneg r₁, abs_nonneg r₂, abs_nonneg r₃, abs_nonneg q, abs_nonneg s]
  have hBq : |q| ≤ B := by
    dsimp [B]
    linarith [abs_nonneg r₁, abs_nonneg r₂, abs_nonneg r₃, abs_nonneg p, abs_nonneg s]
  have hBs : |s| ≤ B := by
    dsimp [B]
    linarith [abs_nonneg r₁, abs_nonneg r₂, abs_nonneg r₃, abs_nonneg p, abs_nonneg q]
  have hp_le : -p ≤ B := le_trans (neg_le_abs p) hBp
  have hq_le1 : q ≤ B := le_trans (le_abs_self q) hBq
  have hq_le2 : -q ≤ B := le_trans (neg_le_abs q) hBq
  have hs_le : -s ≤ B := le_trans (neg_le_abs s) hBs
  have hB_pos : 0 < B := by linarith
  have hB2 : B ≤ B ^ 2 := by
    calc B = 1 * B := (one_mul B).symm
      _ ≤ B * B := mul_le_mul_of_nonneg_right hB1 hB_pos.le
      _ = B ^ 2 := (sq B).symm
  have hB3 : B ^ 2 ≤ B ^ 3 := by
    calc B ^ 2 = B * B := sq B
      _ ≤ B ^ 2 * B := mul_le_mul_of_nonneg_right hB2 hB_pos.le
      _ = B ^ 3 := by ring
  have hB4 : 4 * B ^ 3 ≤ B ^ 4 := by
    calc 4 * B ^ 3 ≤ B * B ^ 3 := mul_le_mul_of_nonneg_right hB4_const (by positivity)
      _ = B ^ 4 := by ring
  have hpB2 : -(p * B ^ 2) ≤ B ^ 3 := by
    calc -(p * B ^ 2) = -p * B ^ 2 := by ring
      _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_right hp_le (sq_nonneg B)
      _ = B ^ 3 := by ring
  have hqB1 : -(-q * B) ≤ B ^ 2 := by
    calc -(-q * B) = q * B := by ring
      _ ≤ B * B := mul_le_mul_of_nonneg_right hq_le1 hB_pos.le
      _ = B ^ 2 := (sq B).symm
  have hqB2 : -(q * B) ≤ B ^ 2 := by
    calc -(q * B) = -q * B := by ring
      _ ≤ B * B := mul_le_mul_of_nonneg_right hq_le2 hB_pos.le
      _ = B ^ 2 := (sq B).symm
  have hf_neg_B : 0 < f (-B) := by
    dsimp [f]
    have h4 : (-B) ^ 4 = B ^ 4 := by ring
    have h2 : (-B) ^ 2 = B ^ 2 := by ring
    have hq_neg : q * (-B) = -q * B := by ring
    rw [h4, h2, hq_neg]
    linarith
  have hf_pos_B : 0 < f B := by
    dsimp [f]
    linarith
  obtain ⟨y₁, hy₁_mem, hy₁⟩ :=
    intermediate_value_Icc' hBr1.le hf_cont.continuousOn ⟨hf1.le, hf_neg_B.le⟩
  obtain ⟨y₂, hy₂_mem, hy₂⟩ :=
    intermediate_value_Icc hr₁₂.le hf_cont.continuousOn ⟨hf1.le, hf2.le⟩
  obtain ⟨y₃, hy₃_mem, hy₃⟩ :=
    intermediate_value_Icc' hr₂₃.le hf_cont.continuousOn ⟨hf3.le, hf2.le⟩
  obtain ⟨y₄, hy₄_mem, hy₄⟩ :=
    intermediate_value_Icc hr3B.le hf_cont.continuousOn ⟨hf3.le, hf_pos_B.le⟩
  have hy₁_lt : y₁ < r₁ := lt_of_le_of_ne hy₁_mem.2 fun h ↦ by rw [h] at hy₁; linarith
  have hy₂_gt : r₁ < y₂ := lt_of_le_of_ne hy₂_mem.1 fun h ↦ by rw [← h] at hy₂; linarith
  have hy₂_lt : y₂ < r₂ := lt_of_le_of_ne hy₂_mem.2 fun h ↦ by rw [h] at hy₂; linarith
  have hy₃_gt : r₂ < y₃ := lt_of_le_of_ne hy₃_mem.1 fun h ↦ by rw [← h] at hy₃; linarith
  have hy₃_lt : y₃ < r₃ := lt_of_le_of_ne hy₃_mem.2 fun h ↦ by rw [h] at hy₃; linarith
  have hy₄_gt : r₃ < y₄ := lt_of_le_of_ne hy₄_mem.1 fun h ↦ by rw [← h] at hy₄; linarith
  have h12 : y₁ < y₂ := lt_trans hy₁_lt hy₂_gt
  have h23 : y₂ < y₃ := lt_trans hy₂_lt hy₃_gt
  have h34 : y₃ < y₄ := lt_trans hy₃_lt hy₄_gt
  set Q : Polynomial ℝ := C p * X ^ 2 + C q * X + C s
  set P : Polynomial ℝ := X ^ 4 + Q
  have hQ_deg : Q.degree < (X ^ 4 : Polynomial ℝ).degree := by
    rw [Polynomial.degree_X_pow]
    dsimp [Q]
    have h1 : (C p * X ^ 2 : Polynomial ℝ).degree ≤ 2 :=
      Polynomial.degree_C_mul_X_pow_le 2 p
    have h2 : (C q * X : Polynomial ℝ).degree ≤ 1 :=
      Polynomial.degree_C_mul_X_le q
    have h3 : (C s : Polynomial ℝ).degree ≤ 0 := Polynomial.degree_C_le
    have h12_deg : (C p * X ^ 2 + C q * X : Polynomial ℝ).degree ≤ 2 :=
      le_trans (Polynomial.degree_add_le _ _) (max_le h1 (le_trans h2 (by norm_num)))
    have h123_deg : (C p * X ^ 2 + C q * X + C s : Polynomial ℝ).degree ≤ 2 :=
      le_trans (Polynomial.degree_add_le _ _) (max_le h12_deg (le_trans h3 (by norm_num)))
    exact lt_of_le_of_lt h123_deg (by norm_num)
  have hP_mon : P.Monic :=
    Polynomial.monic_X_pow_add ((Polynomial.degree_X_pow (R := ℝ) 4) ▸ hQ_deg)
  have hP_deg : P.natDegree = 4 := by
    dsimp [P]
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hQ_deg, Polynomial.natDegree_X_pow]
  have hP_fac := monic_quartic_eq_prod_of_four_roots P hP_mon hP_deg
    h12.ne (lt_trans h12 h23).ne (lt_trans h12 (lt_trans h23 h34)).ne
    h23.ne (lt_trans h23 h34).ne h34.ne
    (by simpa [P, Q, f, add_assoc] using hy₁) (by simpa [P, Q, f, add_assoc] using hy₂)
    (by simpa [P, Q, f, add_assoc] using hy₃) (by simpa [P, Q, f, add_assoc] using hy₄)
  refine ⟨y₁, y₂, y₃, y₄, fun y ↦ ?_⟩
  have hev := congrArg (fun R : Polynomial ℝ ↦ (Polynomial.map (algebraMap ℝ ℂ) R).eval y) hP_fac
  simpa [P, Q, add_assoc] using hev

/-- Rees's criterion: if a real quartic $a z^4 + b z^3 + c z^2 + d z + e = 0$ ($a \ne 0$) has
$\Delta > 0$, $P < 0$, and $D < 0$, then every complex root $z$ is real. -/
theorem quartic_complex_root_is_real_of_disc_pos_P_neg_D_neg {a b c d e : ℝ} (ha : a ≠ 0)
    (hΔ : 0 < quarticDiscriminant a b c d e) (hP : quarticP a b c < 0)
    (hD : quarticD a b c d e < 0) {z : ℂ}
    (hz : (a : ℂ) * z ^ 4 + (b : ℂ) * z ^ 3 + (c : ℂ) * z ^ 2 + (d : ℂ) * z + (e : ℂ) = 0) :
    z.im = 0 := by
  set p : ℝ := (8 * a * c - 3 * b ^ 2) / (8 * a ^ 2)
  set q : ℝ := (b ^ 3 - 4 * a * b * c + 8 * a ^ 2 * d) / (8 * a ^ 3)
  set s : ℝ := (256 * a ^ 3 * e - 64 * a ^ 2 * b * d + 16 * a * b ^ 2 * c - 3 * b ^ 4) /
    (256 * a ^ 4)
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have ha4_pos : 0 < a ^ 4 := by positivity
  have ha6_pos : 0 < a ^ 6 := by positivity
  have hp_neg : p < 0 := by
    dsimp [p, quarticP] at hP ⊢
    exact div_neg_of_neg_of_pos hP (by positivity)
  have hD0_pos : 0 < p ^ 2 - 4 * s := by
    have hid : 16 * a ^ 4 * (p ^ 2 - 4 * s) = -quarticD a b c d e := by
      dsimp [p, s, quarticD]
      field_simp [ha]
      ring
    nlinarith
  have hΔ0_pos : 0 < 256 * s ^ 3 - 128 * p ^ 2 * s ^ 2 + 144 * p * q ^ 2 * s -
      27 * q ^ 4 + 16 * p ^ 4 * s - 4 * p ^ 3 * q ^ 2 := by
    have hid : a ^ 6 * (256 * s ^ 3 - 128 * p ^ 2 * s ^ 2 + 144 * p * q ^ 2 * s -
        27 * q ^ 4 + 16 * p ^ 4 * s - 4 * p ^ 3 * q ^ 2) = quarticDiscriminant a b c d e := by
      dsimp [p, q, s, quarticDiscriminant]
      field_simp [ha]
      ring
    nlinarith
  obtain ⟨r₁, r₂, r₃, hr₁₂, hr₂₃, hf1, hf2, hf3⟩ :=
    depressed_quartic_crit_signs hp_neg hD0_pos hΔ0_pos
  obtain ⟨y₁, y₂, y₃, y₄, hsplit⟩ := depressed_quartic_splits_real hr₁₂ hr₂₃ hf1 hf2 hf3
  set y : ℂ := z + (b : ℂ) / (4 * (a : ℂ))
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hy_root : y ^ 4 + (p : ℂ) * y ^ 2 + (q : ℂ) * y + (s : ℂ) = 0 := by
    have hid : (a : ℂ) * (y ^ 4 + (p : ℂ) * y ^ 2 + (q : ℂ) * y + (s : ℂ)) =
        (a : ℂ) * z ^ 4 + (b : ℂ) * z ^ 3 + (c : ℂ) * z ^ 2 + (d : ℂ) * z + (e : ℂ) := by
      dsimp [y, p, q, s]
      push_cast
      field_simp [hac]
      ring
    rw [hz] at hid
    exact (mul_eq_zero.mp hid).resolve_left hac
  rw [hsplit y] at hy_root
  have hy_mem : y = (y₁ : ℂ) ∨ y = (y₂ : ℂ) ∨ y = (y₃ : ℂ) ∨ y = (y₄ : ℂ) := by
    simp only [mul_eq_zero, sub_eq_zero] at hy_root
    tauto
  have hy_im : y.im = 0 := by
    rcases hy_mem with h | h | h | h <;> simp [h]
  have hz_eq : z = y - ((b / (4 * a) : ℝ) : ℂ) := by
    dsimp [y]
    push_cast
    ring
  rw [hz_eq, Complex.sub_im, Complex.ofReal_im, hy_im, sub_zero]

/-! ### Roots on the unit circle and first-quadrant existence -/

private lemma sphere_of_quadratic_circle {r : ℝ} (hr : 1 < r) {w : ℂ} (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hquad : (r : ℂ) * w ^ 2 + (sgn : ℂ) * w + (r : ℂ) = 0) :
    w ∈ sphere (0 : ℂ) 1 := by
  have hdisc_pos : 0 < 4 * r ^ 2 - 1 := by nlinarith
  set δ : ℝ := Real.sqrt (4 * r ^ 2 - 1)
  have hδ_sq : δ ^ 2 = 4 * r ^ 2 - 1 := Real.sq_sqrt hdisc_pos.le
  have hsgn_sq : sgn ^ 2 = 1 := by
    rcases hsgn with rfl | rfl <;> norm_num
  have hsq : (2 * (r : ℂ) * w + (sgn : ℂ)) ^ 2 = ((δ : ℂ) * I) ^ 2 := by
    have hsgn_c : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn_sq
    have hδ_c : ((δ : ℂ) * I) ^ 2 = -((4 * r ^ 2 - 1 : ℝ) : ℂ) := by
      calc ((δ : ℂ) * I) ^ 2 = ((δ ^ 2 : ℝ) : ℂ) * I ^ 2 := by push_cast; ring
        _ = ((4 * r ^ 2 - 1 : ℝ) : ℂ) * (-1) := by rw [hδ_sq, Complex.I_sq]
        _ = -((4 * r ^ 2 - 1 : ℝ) : ℂ) := by ring
    rw [hδ_c]
    push_cast
    linear_combination 4 * (r : ℂ) * hquad + hsgn_c
  have hlin : 2 * (r : ℂ) * w + (sgn : ℂ) = (δ : ℂ) * I ∨
      2 * (r : ℂ) * w + (sgn : ℂ) = -((δ : ℂ) * I) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hnsq_lhs : normSq (2 * (r : ℂ) * w) = 4 * r ^ 2 * normSq w := by
    simp [Complex.normSq_apply, sq]
    ring
  have hnsq_rhs : normSq (2 * (r : ℂ) * w) = 4 * r ^ 2 := by
    rcases hlin with h | h
    · have hw2 : 2 * (r : ℂ) * w = -(sgn : ℂ) + (δ : ℂ) * I := by linear_combination h
      rw [hw2]
      simp only [Complex.normSq_apply, add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, neg_im, mul_im]
      linarith [hδ_sq, hsgn_sq]
    · have hw2 : 2 * (r : ℂ) * w = -(sgn : ℂ) - (δ : ℂ) * I := by linear_combination h
      rw [hw2]
      simp only [Complex.normSq_apply, sub_re, neg_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, sub_zero, sub_im, neg_im, mul_im]
      linarith [hδ_sq, hsgn_sq]
  have hr2_ne : 4 * r ^ 2 ≠ 0 := by nlinarith
  have hnsq_w : normSq w = 1 :=
    mul_left_cancel₀ hr2_ne (hnsq_lhs.symm.trans (hnsq_rhs.trans (by ring)))
  rw [mem_sphere_zero_iff_norm]
  rw [Complex.normSq_eq_norm_sq] at hnsq_w
  nlinarith [norm_nonneg w]

private lemma cayleyQuartic_map_eval (r θ : ℝ) (z : ℂ) :
    (Polynomial.map (algebraMap ℝ ℂ) (cayleyQuartic r θ)).eval z =
      ((r * Real.sin θ : ℝ) : ℂ) * z ^ 4 +
      ((2 * (2 * r * Real.cos θ - 1) : ℝ) : ℂ) * z ^ 3 +
      ((-6 * r * Real.sin θ : ℝ) : ℂ) * z ^ 2 +
      ((-2 * (2 * r * Real.cos θ + 1) : ℝ) : ℂ) * z +
      ((r * Real.sin θ : ℝ) : ℂ) := by
  simp [cayleyQuartic, sub_eq_add_neg, neg_mul]

/-- For $r > 1$ and any $\theta \in \mathbb{R}$, every complex root of
$r e^{-i\theta} w^4 - w^3 + w - r e^{i\theta} = 0$ lies on the unit circle. -/
theorem infSourceQuartic_roots_on_unitCircle {r θ : ℝ} (hr : 1 < r) {w : ℂ}
    (hw : (infSourceQuartic r θ).eval w = 0) :
    w ∈ sphere (0 : ℂ) 1 := by
  by_cases hsin : Real.sin θ = 0
  · have hcos_sq : Real.cos θ ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [hsin] at this
      linarith
    rcases sq_eq_one_iff.mp hcos_sq with hcos | hcos
    · have hexp_pos : exp ((θ : ℂ) * I) = 1 := by
        rw [Complex.exp_ofReal_mul_I, hcos, hsin]
        simp
      have hexp_neg : exp (-(θ : ℂ) * I) = 1 := by
        have h := Complex.exp_ofReal_mul_I (-θ)
        simpa [hcos, hsin] using h
      rw [infSourceQuartic_eval, hexp_pos, hexp_neg] at hw
      have hfac : (w ^ 2 - 1) * ((r : ℂ) * w ^ 2 - w + (r : ℂ)) = 0 := by
        linear_combination hw
      rcases mul_eq_zero.mp hfac with hw1 | hquad
      · rw [mem_sphere_zero_iff_norm]
        have hw_sq : w ^ 2 = 1 := sub_eq_zero.mp hw1
        have hnorm_sq : ‖w‖ ^ 2 = 1 := by
          simpa [norm_pow] using congrArg norm hw_sq
        nlinarith [norm_nonneg w]
      · exact sphere_of_quadratic_circle hr (-1) (Or.inr rfl)
          (by simpa [sub_eq_add_neg] using hquad)
    · have hexp_pos : exp ((θ : ℂ) * I) = -1 := by
        rw [Complex.exp_ofReal_mul_I, hcos, hsin]
        simp
      have hexp_neg : exp (-(θ : ℂ) * I) = -1 := by
        have h := Complex.exp_ofReal_mul_I (-θ)
        simpa [hcos, hsin] using h
      rw [infSourceQuartic_eval, hexp_pos, hexp_neg] at hw
      have hfac : -(w ^ 2 - 1) * ((r : ℂ) * w ^ 2 + w + (r : ℂ)) = 0 := by
        linear_combination hw
      rcases mul_eq_zero.mp hfac with hw1 | hquad
      · rw [mem_sphere_zero_iff_norm]
        have hw_sq : w ^ 2 = 1 := sub_eq_zero.mp (neg_eq_zero.mp hw1)
        have hnorm_sq : ‖w‖ ^ 2 = 1 := by
          simpa [norm_pow] using congrArg norm hw_sq
        nlinarith [norm_nonneg w]
      · exact sphere_of_quadratic_circle hr 1 (Or.inl rfl) (by simpa using hquad)
  · have hw_ne_one : w ≠ 1 := by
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
      have hprod0 : r * Real.sin θ = 0 := by linarith
      exact hsin ((mul_eq_zero.mp hprod0).resolve_left (by linarith))
    generalize hz_def : cayleyTransform w = z
    have hz_add : z + I ≠ 0 := hz_def ▸ cayleyTransform_add_I_ne_zero hw_ne_one
    have hinv_z : invCayleyTransform z = w := hz_def ▸ invCayleyTransform_cayleyTransform hw_ne_one
    have hz_root : (Polynomial.map (algebraMap ℝ ℂ) (cayleyQuartic r θ)).eval z = 0 := by
      rw [← infSourceQuartic_eval_invCayleyTransform r θ hz_add, hinv_z]
      exact hw
    rw [cayleyQuartic_map_eval] at hz_root
    have ha_ne : r * Real.sin θ ≠ 0 := mul_ne_zero (by linarith) hsin
    have hz_im : z.im = 0 :=
      quartic_complex_root_is_real_of_disc_pos_P_neg_D_neg ha_ne
        (cayley_quartic_discriminant_pos hr)
        (cayley_quartic_P_neg hr)
        (cayley_quartic_D_neg hr)
        hz_root
    rw [← hz_def] at hz_im
    exact (cayleyTransform_mem_real_iff_norm_eq_one hw_ne_one).mp hz_im

/-- For $r > 1$ and $\theta \in [0, \pi/2]$, there exists $\varphi \in [0, \pi/2]$ such that
$w = e^{i\varphi}$ is a root of $r e^{-i\theta} w^4 - w^3 + w - r e^{i\theta} = 0$. -/
theorem exists_first_quadrant_root_infSourceQuartic {r θ : ℝ} (hr : 1 < r)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ Real.pi / 2) :
    ∃ φ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      (infSourceQuartic r θ).eval (exp ((φ : ℂ) * I)) = 0 := by
  have hneg_exp (x : ℝ) :
      exp (-(x : ℂ) * I) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * I := by
    have h := Complex.exp_ofReal_mul_I (-x)
    simpa [sub_eq_add_neg] using h
  have hrot (φ : ℝ) : (infSourceQuartic r θ).eval (exp ((φ : ℂ) * I)) *
      exp (-2 * (φ : ℂ) * I) =
      ((2 * (r * Real.sin (2 * φ - θ) - Real.sin φ) : ℝ) : ℂ) * I := by
    rw [infSourceQuartic_eval]
    have h1 : exp ((φ : ℂ) * I) ^ 4 = exp (4 * (φ : ℂ) * I) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have h2 : exp ((φ : ℂ) * I) ^ 3 = exp (3 * (φ : ℂ) * I) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    rw [h1, h2]
    have hm1 : exp (-(θ : ℂ) * I) * exp (4 * (φ : ℂ) * I) * exp (-2 * (φ : ℂ) * I) =
        exp (((2 * φ - θ : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hm2 : exp (3 * (φ : ℂ) * I) * exp (-2 * (φ : ℂ) * I) = exp ((φ : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have hm3 : exp ((φ : ℂ) * I) * exp (-2 * (φ : ℂ) * I) = exp (-(φ : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have hm4 : exp ((θ : ℂ) * I) * exp (-2 * (φ : ℂ) * I) =
        exp (-((2 * φ - θ : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc ((r : ℂ) * exp (-(θ : ℂ) * I) * exp (4 * (φ : ℂ) * I) -
            exp (3 * (φ : ℂ) * I) + exp ((φ : ℂ) * I) -
            (r : ℂ) * exp ((θ : ℂ) * I)) * exp (-2 * (φ : ℂ) * I)
        = (r : ℂ) * (exp (-(θ : ℂ) * I) * exp (4 * (φ : ℂ) * I) * exp (-2 * (φ : ℂ) * I)) -
            exp (3 * (φ : ℂ) * I) * exp (-2 * (φ : ℂ) * I) +
            exp ((φ : ℂ) * I) * exp (-2 * (φ : ℂ) * I) -
            (r : ℂ) * (exp ((θ : ℂ) * I) * exp (-2 * (φ : ℂ) * I)) := by ring
      _ = (r : ℂ) * exp (((2 * φ - θ : ℝ) : ℂ) * I) - exp ((φ : ℂ) * I) +
            exp (-(φ : ℂ) * I) - (r : ℂ) * exp (-((2 * φ - θ : ℝ) : ℂ) * I) := by
          rw [hm1, hm2, hm3, hm4]
      _ = ((2 * (r * Real.sin (2 * φ - θ) - Real.sin φ) : ℝ) : ℂ) * I := by
          rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, hneg_exp, hneg_exp]
          push_cast
          ring
  set g : ℝ → ℝ := fun φ ↦ 2 * (r * Real.sin (2 * φ - θ) - Real.sin φ)
  have hg_cont : Continuous g := by fun_prop
  set φ₁ : ℝ := Real.pi / 4 + θ / 2
  have hφ₁_nonneg : 0 ≤ φ₁ := by
    dsimp [φ₁]
    linarith [Real.pi_pos]
  have hφ₁_le : φ₁ ≤ Real.pi / 2 := by
    dsimp [φ₁]
    linarith
  have hg0 : g 0 ≤ 0 := by
    dsimp [g]
    have hsin_θ : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_mem_Icc ⟨hθ₀, le_trans hθ₁ (by linarith [Real.pi_pos])⟩
    simp only [mul_zero, zero_sub, Real.sin_neg, Real.sin_zero, sub_zero]
    nlinarith
  have hg1 : 0 ≤ g φ₁ := by
    dsimp [g, φ₁]
    have hang : 2 * (Real.pi / 4 + θ / 2) - θ = Real.pi / 2 := by ring
    rw [hang, Real.sin_pi_div_two]
    have hsin_le : Real.sin (Real.pi / 4 + θ / 2) ≤ 1 := Real.sin_le_one _
    nlinarith
  obtain ⟨φ, hφ_mem, hφ_zero⟩ :=
    intermediate_value_Icc hφ₁_nonneg hg_cont.continuousOn ⟨hg0, hg1⟩
  refine ⟨φ, ⟨hφ_mem.1, le_trans hφ_mem.2 hφ₁_le⟩, ?_⟩
  have hrot_φ := hrot φ
  have hφ_zero' : 2 * (r * Real.sin (2 * φ - θ) - Real.sin φ) = 0 := hφ_zero
  rw [hφ_zero', Complex.ofReal_zero, zero_mul] at hrot_φ
  exact (mul_eq_zero.mp hrot_φ).resolve_right (Complex.exp_ne_zero _)

end Papers.arxiv_2603_25160

end
