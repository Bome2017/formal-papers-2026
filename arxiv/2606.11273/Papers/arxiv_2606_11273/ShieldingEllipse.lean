module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Anna-Karin Tornberg, and Alex H.
   Barnett, "Preconditioning for near-contacts in large 2D Stokes flows: a locally compressed
   method of fundamental solutions", arXiv:2606.11273v1, https://arxiv.org/abs/2606.11273v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_2606_11273.ImageAccumulation

/-!
# Shielding Ellipse and Pair-Adapted Fine MFS Source Enhancement

This module formalizes the complex shielding ellipse and pair-adapted fine MFS source
constructions of Section 5 in `arXiv:2606.11273v1` (under standard Lean axioms):

1. `shieldingAlpha` $\alpha = \mathrm{arcosh}(1 + 2\gamma(1 - a)/a)$ and
   `shieldingEllipseComplex` $z(\theta) = \frac{a}{2}(1 + \cos(\theta + i\alpha))$.
2. Rectangular and focal-polar forms, the bifocal ellipse law
   $\|z(\theta)\| + \|z(\theta) - a\| = a + 2\gamma(1 - a)$ strictly enclosing $[0, a]$, and
   containment inside the open unit disk for $0 < a < 1$, $0 < \gamma < 1$.
3. The half-shifted angular grid `ellipseGridAngle`, `fineProxyCircleSources`, gated enhancing arcs
   `enhancedPairSources1`/`2`, per-body union sets `bodyFineSourceSet1`/`2`, and full pair set
   `pairFineSourceSet` with open-annulus containment $R_f < \|y - c_i\| < 1$ and cardinality bound
   $\le 2(N_{fp} + 2 N_{\mathrm{ell}})$.

## Main declarations

All declarations live in `Papers.arxiv_2606_11273`:

* `shieldingAlpha`, `cosh_shieldingAlpha`, `shieldingEllipseComplex`, `shieldingEllipseComplex_re`,
  `shieldingEllipseComplex_im`, `norm_shieldingEllipseComplex`,
  `norm_shieldingEllipseComplex_sub_focus`, `norm_shieldingEllipseComplex_add_norm_sub_focus`,
  `shieldingEllipseComplex_ne_of_mem_Icc`, `norm_shieldingEllipseComplex_le_and_lt_one`.
* `ellipseGridAngle`, `complexToEuclid2`, `proxyCircleAngle`, `fineProxyCircleSources`,
  `enhancedPairSources1`, `enhancedPairSources2`, `bodyFineSourceSet1`, `bodyFineSourceSet2`,
  `pairFineSourceSet`, `mem_enhancedPairSources1_annulus`, `mem_enhancedPairSources2_annulus`,
  `card_pairFineSourceSet_le`.

## Source correspondence

* Section 5 (`\label{sec:fine}`, Figure `\label{fine_disc}`, `main.tex:2464--2471`, `2473--2480`,
  `2483`, `2485--2487`, `2491--2493`, `2495--2532`, `2535--2542`): `shieldingAlpha`,
  `shieldingEllipseComplex`, `ellipseGridAngle`, `fineProxyCircleSources`, `enhancedPairSources1`,
  `enhancedPairSources2`, `bodyFineSourceSet1`, `bodyFineSourceSet2`, `pairFineSourceSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Metric Set

namespace Papers.arxiv_2606_11273

/-! ### 2. Shielding Ellipse and Pair-Adapted Fine Source Enhancement -/

/-- Hyperbolic ellipse parameter $\alpha = \mathrm{arcosh}(1 + 2\gamma(1 - a)/a)$ governing the
aspect ratio of the shielding ellipse with foci at $0$ and $a$. -/
noncomputable def shieldingAlpha (a γ : ℝ) : ℝ :=
  Real.arcosh (1 + 2 * γ * (1 - a) / a)

theorem shieldingAlpha_def (a γ : ℝ) :
    shieldingAlpha a γ = Real.arcosh (1 + 2 * γ * (1 - a) / a) := rfl

private lemma one_lt_shieldingCoshArg {a γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hγ0 : 0 < γ) :
    1 < 1 + 2 * γ * (1 - a) / a := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hquot : 0 < 2 * γ * (1 - a) / a := by positivity
  linarith

/-- For `0 < a < 1` and `0 < γ`, `shieldingAlpha a γ` is strictly positive. -/
theorem shieldingAlpha_pos {a γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hγ0 : 0 < γ) :
    0 < shieldingAlpha a γ :=
  Real.arcosh_pos (one_lt_shieldingCoshArg ha0 ha1 hγ0)

/-- Exact identity $\cosh(\alpha) = 1 + 2\gamma(1 - a)/a$ for `0 < a < 1` and `0 < γ`. -/
theorem cosh_shieldingAlpha {a γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hγ0 : 0 < γ) :
    Real.cosh (shieldingAlpha a γ) = 1 + 2 * γ * (1 - a) / a :=
  Real.cosh_arcosh (one_lt_shieldingCoshArg ha0 ha1 hγ0).le

/-- Complex parameterization $z(\theta) = \frac{a}{2}(1 + \cos(\theta + i\alpha))$ of the shielding
ellipse in body-local coordinates centered at `0`. -/
noncomputable def shieldingEllipseComplex (a γ θ : ℝ) : ℂ :=
  (a / 2 : ℂ) * (1 + Complex.cos (θ + Complex.I * shieldingAlpha a γ))

theorem shieldingEllipseComplex_def (a γ θ : ℝ) :
    shieldingEllipseComplex a γ θ =
      (a / 2 : ℂ) * (1 + Complex.cos (θ + Complex.I * shieldingAlpha a γ)) := rfl

private lemma shieldingEllipseComplex_eq_re_add_im_I (a γ θ : ℝ) :
    shieldingEllipseComplex a γ θ =
      ((a / 2 * (1 + Real.cos θ * Real.cosh (shieldingAlpha a γ)) : ℝ) : ℂ) +
        ((-(a / 2) * Real.sin θ * Real.sinh (shieldingAlpha a γ) : ℝ) : ℂ) * Complex.I := by
  set α := shieldingAlpha a γ
  have hcos : Complex.cos ((θ : ℂ) + Complex.I * (α : ℂ)) =
      ((Real.cos θ * Real.cosh α : ℝ) : ℂ) -
        ((Real.sin θ * Real.sinh α : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cos_add, mul_comm Complex.I (α : ℂ), Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh,
      ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul]
  have ha2 : (a / 2 : ℂ) = ((a / 2 : ℝ) : ℂ) := (Complex.ofReal_div a 2).symm
  rw [shieldingEllipseComplex_def, hcos, ha2]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_neg]
  ring

private lemma shieldingEllipseComplex_re_eq_cosh (a γ θ : ℝ) :
    (shieldingEllipseComplex a γ θ).re =
      (a / 2) * (1 + Real.cos θ * Real.cosh (shieldingAlpha a γ)) := by
  rw [shieldingEllipseComplex_eq_re_add_im_I]
  simp only [Complex.add_re, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
    add_zero]

private lemma shieldingEllipseComplex_im_eq_sinh (a γ θ : ℝ) :
    (shieldingEllipseComplex a γ θ).im =
      -(a / 2) * Real.sin θ * Real.sinh (shieldingAlpha a γ) := by
  rw [shieldingEllipseComplex_eq_re_add_im_I]
  simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]

/-- Rectangular real coordinate `(shieldingEllipseComplex a γ θ).re` for `0 < a < 1` and `0 < γ`:
center `a / 2` and semi-major axis `a / 2 + γ * (1 - a)`. -/
theorem shieldingEllipseComplex_re {a γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hγ0 : 0 < γ)
    (θ : ℝ) : (shieldingEllipseComplex a γ θ).re = a / 2 + (a / 2 + γ * (1 - a)) * Real.cos θ := by
  rw [shieldingEllipseComplex_re_eq_cosh, cosh_shieldingAlpha ha0 ha1 hγ0]
  field_simp [ha0.ne']

/-- Rectangular imaginary coordinate `(shieldingEllipseComplex a γ θ).im` for `0 < a < 1` and
`0 < γ`: semi-minor axis $\sqrt{\gamma(1 - a)(a + \gamma(1 - a))}$. -/
theorem shieldingEllipseComplex_im {a γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hγ0 : 0 < γ)
    (θ : ℝ) : (shieldingEllipseComplex a γ θ).im =
      -Real.sin θ * Real.sqrt (γ * (1 - a) * (a + γ * (1 - a))) := by
  rw [shieldingEllipseComplex_im_eq_sinh, shieldingAlpha_def,
    Real.sinh_arcosh (one_lt_shieldingCoshArg ha0 ha1 hγ0).le]
  have ha2_nonneg : 0 ≤ a / 2 := by linarith
  have hsq : (a / 2) ^ 2 * ((1 + 2 * γ * (1 - a) / a) ^ 2 - 1) =
      γ * (1 - a) * (a + γ * (1 - a)) := by field_simp [ha0.ne']; ring
  have hmul_sqrt : (a / 2) * Real.sqrt ((1 + 2 * γ * (1 - a) / a) ^ 2 - 1) =
      Real.sqrt (γ * (1 - a) * (a + γ * (1 - a))) := by
    calc
      (a / 2) * Real.sqrt ((1 + 2 * γ * (1 - a) / a) ^ 2 - 1)
          = Real.sqrt ((a / 2) ^ 2) * Real.sqrt ((1 + 2 * γ * (1 - a) / a) ^ 2 - 1) := by
            rw [Real.sqrt_sq ha2_nonneg]
      _ = Real.sqrt ((a / 2) ^ 2 * ((1 + 2 * γ * (1 - a) / a) ^ 2 - 1)) := by
            rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = Real.sqrt (γ * (1 - a) * (a + γ * (1 - a))) := by rw [hsq]
  calc
    -(a / 2) * Real.sin θ * Real.sqrt ((1 + 2 * γ * (1 - a) / a) ^ 2 - 1)
        = -Real.sin θ * ((a / 2) * Real.sqrt ((1 + 2 * γ * (1 - a) / a) ^ 2 - 1)) := by ring
    _ = -Real.sin θ * Real.sqrt (γ * (1 - a) * (a + γ * (1 - a))) := by rw [hmul_sqrt]

private lemma cosh_cos_focal_sq (θ α s : ℝ) (hs : s ^ 2 = 1) :
    (s + Real.cos θ * Real.cosh α) ^ 2 + (Real.sin θ * Real.sinh α) ^ 2 =
      (Real.cosh α + s * Real.cos θ) ^ 2 := by
  have h1 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  have h2 : Real.sinh α ^ 2 = Real.cosh α ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq α]
  calc
    (s + Real.cos θ * Real.cosh α) ^ 2 + (Real.sin θ * Real.sinh α) ^ 2
        = (s + Real.cos θ * Real.cosh α) ^ 2 + Real.sin θ ^ 2 * Real.sinh α ^ 2 := by ring
    _ = (s + Real.cos θ * Real.cosh α) ^ 2 +
          (1 - Real.cos θ ^ 2) * (Real.cosh α ^ 2 - 1) := by rw [h1, h2]
    _ = (Real.cosh α + s * Real.cos θ) ^ 2 + (s ^ 2 - 1) * (1 - Real.cos θ ^ 2) := by ring
    _ = (Real.cosh α + s * Real.cos θ) ^ 2 := by rw [hs]; ring

/-- Exact polar distance of `shieldingEllipseComplex a γ θ` from the focus `0`:
$\|z(\theta)\| = \frac{a}{2}(1 + \frac{2\gamma(1 - a)}{a} + \cos\theta)$. -/
theorem norm_shieldingEllipseComplex {a γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hγ0 : 0 < γ)
    (θ : ℝ) :
    ‖shieldingEllipseComplex a γ θ‖ = (a / 2) * (1 + 2 * γ * (1 - a) / a + Real.cos θ) := by
  set α := shieldingAlpha a γ
  have hnormSq : Complex.normSq (shieldingEllipseComplex a γ θ) =
      ((a / 2) * (Real.cosh α + Real.cos θ)) ^ 2 := by
    rw [Complex.normSq_apply, shieldingEllipseComplex_re_eq_cosh,
      shieldingEllipseComplex_im_eq_sinh]
    have hid := cosh_cos_focal_sq θ α 1 (by norm_num)
    simp only [one_mul] at hid
    linear_combination (a / 2) ^ 2 * hid
  have hcosh : Real.cosh α = 1 + 2 * γ * (1 - a) / a := cosh_shieldingAlpha ha0 ha1 hγ0
  have hgt1 : 1 < Real.cosh α := hcosh ▸ one_lt_shieldingCoshArg ha0 ha1 hγ0
  have hnonneg : 0 ≤ (a / 2) * (Real.cosh α + Real.cos θ) :=
    mul_nonneg (by linarith) (by linarith [Real.neg_one_le_cos θ])
  rw [Complex.norm_def, hnormSq, Real.sqrt_sq hnonneg, hcosh]

/-- Exact distance of `shieldingEllipseComplex a γ θ` from the second focus `(a : ℂ)`:
$\|z(\theta) - a\| = \frac{a}{2}(1 + \frac{2\gamma(1 - a)}{a} - \cos\theta)$. -/
theorem norm_shieldingEllipseComplex_sub_focus {a γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hγ0 : 0 < γ) (θ : ℝ) :
    ‖shieldingEllipseComplex a γ θ - (a : ℂ)‖ =
      (a / 2) * (1 + 2 * γ * (1 - a) / a - Real.cos θ) := by
  set α := shieldingAlpha a γ
  have hnormSq : Complex.normSq (shieldingEllipseComplex a γ θ - (a : ℂ)) =
      ((a / 2) * (Real.cosh α - Real.cos θ)) ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, shieldingEllipseComplex_re_eq_cosh,
      shieldingEllipseComplex_im_eq_sinh]
    have hid := cosh_cos_focal_sq θ α (-1) (by norm_num)
    linear_combination (a / 2) ^ 2 * hid
  have hcosh : Real.cosh α = 1 + 2 * γ * (1 - a) / a := cosh_shieldingAlpha ha0 ha1 hγ0
  have hgt1 : 1 < Real.cosh α := hcosh ▸ one_lt_shieldingCoshArg ha0 ha1 hγ0
  have hnonneg : 0 ≤ (a / 2) * (Real.cosh α - Real.cos θ) :=
    mul_nonneg (by linarith) (by linarith [Real.cos_le_one θ])
  rw [Complex.norm_def, hnormSq, Real.sqrt_sq hnonneg, hcosh]

/-- Rightmost vertex of the shielding ellipse at $\theta = 0$: $z(0) = a + \gamma(1 - a)$. -/
theorem shieldingEllipseComplex_zero {a γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hγ0 : 0 < γ) :
    shieldingEllipseComplex a γ 0 = ((a + γ * (1 - a) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [shieldingEllipseComplex_re ha0 ha1 hγ0, Real.cos_zero, Complex.ofReal_re]; ring
  · rw [shieldingEllipseComplex_im ha0 ha1 hγ0, Real.sin_zero, Complex.ofReal_im]; ring

/-- Leftmost vertex of the shielding ellipse at $\theta = \pi$: $z(\pi) = -\gamma(1 - a)$. -/
theorem shieldingEllipseComplex_pi {a γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hγ0 : 0 < γ) :
    shieldingEllipseComplex a γ Real.pi = ((-γ * (1 - a) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [shieldingEllipseComplex_re ha0 ha1 hγ0, Real.cos_pi, Complex.ofReal_re]; ring
  · rw [shieldingEllipseComplex_im ha0 ha1 hγ0, Real.sin_pi, Complex.ofReal_im]; ring

/-- Bifocal ellipse law: the sum of distances from `shieldingEllipseComplex a γ θ` to the foci `0`
and `(a : ℂ)` equals the constant major-axis length `a + 2 * γ * (1 - a)`. -/
theorem norm_shieldingEllipseComplex_add_norm_sub_focus {a γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hγ0 : 0 < γ) (θ : ℝ) :
    ‖shieldingEllipseComplex a γ θ‖ + ‖shieldingEllipseComplex a γ θ - (a : ℂ)‖ =
      a + 2 * γ * (1 - a) := by
  rw [norm_shieldingEllipseComplex ha0 ha1 hγ0, norm_shieldingEllipseComplex_sub_focus ha0 ha1 hγ0]
  field_simp [ha0.ne']; ring

/-- Every point `t` on the singular line segment `[0, a]` has focal distance sum `a`, strictly less
than the focal distance sum `a + 2 * γ * (1 - a)` of `shieldingEllipseComplex a γ θ`. -/
theorem focal_sum_segment_lt_shieldingEllipseComplex {a γ t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hγ0 : 0 < γ) (ht : t ∈ Icc 0 a) (θ : ℝ) :
    ‖(t : ℂ)‖ + ‖(t : ℂ) - (a : ℂ)‖ = a ∧
      a < ‖shieldingEllipseComplex a γ θ‖ + ‖shieldingEllipseComplex a γ θ - (a : ℂ)‖ := by
  rcases ht with ⟨ht0, hta⟩
  have hseg : ‖(t : ℂ)‖ + ‖(t : ℂ) - (a : ℂ)‖ = a := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_nonpos (sub_nonpos.mpr hta)]; ring
  refine ⟨hseg, ?_⟩
  rw [norm_shieldingEllipseComplex_add_norm_sub_focus ha0 ha1 hγ0]
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hpos : 0 < 2 * γ * (1 - a) := by positivity
  linarith

/-- The shielding ellipse strictly encloses and never intersects the singular segment `[0, a]`. -/
theorem shieldingEllipseComplex_ne_of_mem_Icc {a γ t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hγ0 : 0 < γ) (ht : t ∈ Icc 0 a) (θ : ℝ) : shieldingEllipseComplex a γ θ ≠ (t : ℂ) := by
  intro heq
  obtain ⟨hseg, hlt⟩ := focal_sum_segment_lt_shieldingEllipseComplex ha0 ha1 hγ0 ht θ
  rw [heq, hseg] at hlt
  exact lt_irrefl a hlt

/-- Lower bound `γ * (1 - a) ≤ ‖shieldingEllipseComplex a γ θ‖` from the origin focus `0`. -/
theorem norm_shieldingEllipseComplex_ge {a γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hγ0 : 0 < γ)
    (θ : ℝ) : γ * (1 - a) ≤ ‖shieldingEllipseComplex a γ θ‖ := by
  rw [norm_shieldingEllipseComplex ha0 ha1 hγ0]
  have hle : (a / 2) * (1 + 2 * γ * (1 - a) / a + -1) ≤
      (a / 2) * (1 + 2 * γ * (1 - a) / a + Real.cos θ) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos θ]) (by linarith)
  have hlhs : (a / 2) * (1 + 2 * γ * (1 - a) / a + -1) = γ * (1 - a) := by
    field_simp [ha0.ne']; ring
  linarith

/-- Strict interior containment of `shieldingEllipseComplex a γ θ` inside the unit disk for
`0 < a < 1` and `0 < γ < 1`: `‖z(θ)‖ ≤ a + γ * (1 - a) < 1`. -/
theorem norm_shieldingEllipseComplex_le_and_lt_one {a γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (θ : ℝ) :
    ‖shieldingEllipseComplex a γ θ‖ ≤ a + γ * (1 - a) ∧ a + γ * (1 - a) < 1 := by
  refine ⟨?_, by nlinarith [sub_pos.mpr ha1]⟩
  rw [norm_shieldingEllipseComplex ha0 ha1 hγ0]
  have hle : (a / 2) * (1 + 2 * γ * (1 - a) / a + Real.cos θ) ≤
      (a / 2) * (1 + 2 * γ * (1 - a) / a + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.cos_le_one θ]) (by linarith)
  have hrhs : (a / 2) * (1 + 2 * γ * (1 - a) / a + 1) = a + γ * (1 - a) := by
    field_simp [ha0.ne']; ring
  linarith

/-- Half-shifted angular grid $\theta_j = \frac{(j + 1/2)\pi}{N_{\mathrm{ell}}}$ on $[0, 2\pi)$ for
sampling the shielding ellipse (`j : Fin (2 * N_ell)`). -/
noncomputable def ellipseGridAngle (N_ell : ℕ) (j : Fin (2 * N_ell)) : ℝ :=
  ((j.1 : ℝ) + 1 / 2) * Real.pi / N_ell

theorem ellipseGridAngle_def (N_ell : ℕ) (j : Fin (2 * N_ell)) :
    ellipseGridAngle N_ell j = ((j.1 : ℝ) + 1 / 2) * Real.pi / N_ell := rfl

/-- Every half-shifted ellipse grid angle lies strictly inside `(0, 2 * Real.pi)`. -/
theorem ellipseGridAngle_mem_Ioo {N_ell : ℕ} (j : Fin (2 * N_ell)) :
    ellipseGridAngle N_ell j ∈ Ioo 0 (2 * Real.pi) := by
  have hj2 := j.2
  have hN_pos : 0 < N_ell := by omega
  have hN_real : (0 : ℝ) < N_ell := Nat.cast_pos.mpr hN_pos
  have hj_lt : (j.1 : ℝ) + 1 ≤ 2 * (N_ell : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj2
  rw [mem_Ioo, ellipseGridAngle_def]
  exact ⟨by positivity, (div_lt_iff₀ hN_real).mpr (by nlinarith [Real.pi_pos])⟩

/-- Isometric planar embedding from `ℂ` into `EuclideanSpace ℝ (Fin 2)` sending `z` to
`(z.re, z.im)`. -/
noncomputable def complexToEuclid2 (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.re, z.im]

theorem complexToEuclid2_def (z : ℂ) : complexToEuclid2 z = WithLp.toLp 2 ![z.re, z.im] := rfl

@[simp, grind =]
theorem complexToEuclid2_apply_zero (z : ℂ) : complexToEuclid2 z 0 = z.re := rfl

@[simp, grind =]
theorem complexToEuclid2_apply_one (z : ℂ) : complexToEuclid2 z 1 = z.im := rfl

@[simp, grind =]
theorem complexToEuclid2_neg (z : ℂ) : complexToEuclid2 (-z) = -complexToEuclid2 z := by
  ext i; fin_cases i <;> rfl

/-- `complexToEuclid2` preserves norms: `‖complexToEuclid2 z‖ = ‖z‖`. -/
@[simp, grind =]
theorem norm_complexToEuclid2 (z : ℂ) : ‖complexToEuclid2 z‖ = ‖z‖ := by
  have hsq : ‖complexToEuclid2 z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, complexToEuclid2_apply_zero,
      complexToEuclid2_apply_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Pair-adapted enhancing fine source set $\mathcal{Y}^{(1,2)}_{\mathrm{enh}}$ inside disk 1
centered at `c₁` along unit center-to-center angle `φ`, gated by `R_f < imageAccumulationRadius δ`
and filtered to ellipse nodes satisfying `R_f < ‖z(θ_j)‖`. -/
noncomputable def enhancedPairSources1 (c₁ : EuclideanSpace ℝ (Fin 2)) (φ δ γ R_f : ℝ)
    (N_ell : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact if R_f < imageAccumulationRadius δ then
    (Finset.univ.filter fun j : Fin (2 * N_ell) ↦ R_f <
      ‖shieldingEllipseComplex (imageAccumulationRadius δ) γ (ellipseGridAngle N_ell j)‖).image
      fun j ↦ c₁ + complexToEuclid2 (Complex.exp (φ * Complex.I) *
        shieldingEllipseComplex (imageAccumulationRadius δ) γ (ellipseGridAngle N_ell j))
  else ∅

/-- Pair-adapted enhancing fine source set $\mathcal{Y}^{(2,1)}_{\mathrm{enh}}$ inside disk 2
centered at `c₂` along unit center-to-center angle `φ`, gated by `R_f < imageAccumulationRadius δ`
and reflected toward disk 1. -/
noncomputable def enhancedPairSources2 (c₂ : EuclideanSpace ℝ (Fin 2)) (φ δ γ R_f : ℝ)
    (N_ell : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact if R_f < imageAccumulationRadius δ then
    (Finset.univ.filter fun j : Fin (2 * N_ell) ↦ R_f <
      ‖shieldingEllipseComplex (imageAccumulationRadius δ) γ (ellipseGridAngle N_ell j)‖).image
      fun j ↦ c₂ - complexToEuclid2 (Complex.exp (φ * Complex.I) *
        shieldingEllipseComplex (imageAccumulationRadius δ) γ (ellipseGridAngle N_ell j))
  else ∅

@[simp, grind =]
theorem mem_enhancedPairSources1 {c₁ y : EuclideanSpace ℝ (Fin 2)} {φ δ γ R_f : ℝ} {N_ell : ℕ} :
    y ∈ enhancedPairSources1 c₁ φ δ γ R_f N_ell ↔
      R_f < imageAccumulationRadius δ ∧ ∃ j : Fin (2 * N_ell),
        R_f < ‖shieldingEllipseComplex (imageAccumulationRadius δ) γ (ellipseGridAngle N_ell j)‖ ∧
        c₁ + complexToEuclid2 (Complex.exp (φ * Complex.I) *
          shieldingEllipseComplex (imageAccumulationRadius δ) γ
            (ellipseGridAngle N_ell j)) = y := by
  classical rw [enhancedPairSources1]; split_ifs with hgate <;> simp [hgate]

@[simp, grind =]
theorem mem_enhancedPairSources2 {c₂ y : EuclideanSpace ℝ (Fin 2)} {φ δ γ R_f : ℝ} {N_ell : ℕ} :
    y ∈ enhancedPairSources2 c₂ φ δ γ R_f N_ell ↔
      R_f < imageAccumulationRadius δ ∧ ∃ j : Fin (2 * N_ell),
        R_f < ‖shieldingEllipseComplex (imageAccumulationRadius δ) γ (ellipseGridAngle N_ell j)‖ ∧
        c₂ - complexToEuclid2 (Complex.exp (φ * Complex.I) *
          shieldingEllipseComplex (imageAccumulationRadius δ) γ
            (ellipseGridAngle N_ell j)) = y := by
  classical rw [enhancedPairSources2]; split_ifs with hgate <;> simp [hgate]

/-- Reflection symmetry between the two particles' enhancing source sets: rotating `φ` by `π` maps
`enhancedPairSources1` at `c₂` onto `enhancedPairSources2` at `c₂`. -/
theorem enhancedPairSources2_eq_enhancedPairSources1_add_pi (c₂ : EuclideanSpace ℝ (Fin 2))
    (φ δ γ R_f : ℝ) (N_ell : ℕ) :
    enhancedPairSources2 c₂ φ δ γ R_f N_ell =
      enhancedPairSources1 c₂ (φ + Real.pi) δ γ R_f N_ell := by
  ext y
  have hexp : Complex.exp ((↑(φ + Real.pi) : ℂ) * Complex.I) = -Complex.exp (φ * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  simp only [mem_enhancedPairSources2, mem_enhancedPairSources1, hexp, neg_mul,
    complexToEuclid2_neg, ← sub_eq_add_neg]

/-- When `imageAccumulationRadius δ ≤ R_f`, singularities are already shielded by the concentric
fine proxy circle and `enhancedPairSources1` is empty. -/
theorem enhancedPairSources1_eq_empty_of_le (c₁ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) {δ : ℝ}
    (γ : ℝ) {R_f : ℝ} (N_ell : ℕ) (h : imageAccumulationRadius δ ≤ R_f) :
    enhancedPairSources1 c₁ φ δ γ R_f N_ell = ∅ := by ext y; simp [not_lt_of_ge h]

/-- When `imageAccumulationRadius δ ≤ R_f`, `enhancedPairSources2` is empty. -/
theorem enhancedPairSources2_eq_empty_of_le (c₂ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) {δ : ℝ}
    (γ : ℝ) {R_f : ℝ} (N_ell : ℕ) (h : imageAccumulationRadius δ ≤ R_f) :
    enhancedPairSources2 c₂ φ δ γ R_f N_ell = ∅ := by
  rw [enhancedPairSources2_eq_enhancedPairSources1_add_pi]
  exact enhancedPairSources1_eq_empty_of_le c₂ (φ + Real.pi) γ N_ell h

/-- Every enhancing source in `enhancedPairSources1` lies strictly inside the open annulus
`R_f < ‖y - c₁‖ < 1` between the fine proxy circle and the boundary of particle 1. -/
theorem mem_enhancedPairSources1_annulus {c₁ y : EuclideanSpace ℝ (Fin 2)} {φ δ γ R_f : ℝ}
    {N_ell : ℕ} (hδ : 0 < δ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hy : y ∈ enhancedPairSources1 c₁ φ δ γ R_f N_ell) :
    R_f < ‖y - c₁‖ ∧ ‖y - c₁‖ < 1 := by
  obtain ⟨_, j, hRf, rfl⟩ := mem_enhancedPairSources1.mp hy
  rw [add_sub_cancel_left, norm_complexToEuclid2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  obtain ⟨hle, hlt1⟩ := norm_shieldingEllipseComplex_le_and_lt_one
    (imageAccumulationRadius_pos hδ) (imageAccumulationRadius_lt_one hδ) hγ0 hγ1
    (ellipseGridAngle N_ell j)
  exact ⟨hRf, hle.trans_lt hlt1⟩

/-- Every enhancing source in `enhancedPairSources2` lies strictly inside the open annulus
`R_f < ‖y - c₂‖ < 1` between the fine proxy circle and the boundary of particle 2. -/
theorem mem_enhancedPairSources2_annulus {c₂ y : EuclideanSpace ℝ (Fin 2)} {φ δ γ R_f : ℝ}
    {N_ell : ℕ} (hδ : 0 < δ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hy : y ∈ enhancedPairSources2 c₂ φ δ γ R_f N_ell) :
    R_f < ‖y - c₂‖ ∧ ‖y - c₂‖ < 1 := by
  rw [enhancedPairSources2_eq_enhancedPairSources1_add_pi] at hy
  exact mem_enhancedPairSources1_annulus hδ hγ0 hγ1 hy

/-- Cardinality bound for `enhancedPairSources1`: at most `2 * N_ell` ellipse nodes are retained. -/
theorem card_enhancedPairSources1_le (c₁ : EuclideanSpace ℝ (Fin 2)) (φ δ γ R_f : ℝ)
    (N_ell : ℕ) : (enhancedPairSources1 c₁ φ δ γ R_f N_ell).card ≤ 2 * N_ell := by
  classical rw [enhancedPairSources1]; split_ifs
  · exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  · simp

/-- Cardinality bound for `enhancedPairSources2`: at most `2 * N_ell` ellipse nodes are retained. -/
theorem card_enhancedPairSources2_le (c₂ : EuclideanSpace ℝ (Fin 2)) (φ δ γ R_f : ℝ)
    (N_ell : ℕ) : (enhancedPairSources2 c₂ φ δ γ R_f N_ell).card ≤ 2 * N_ell := by
  rw [enhancedPairSources2_eq_enhancedPairSources1_add_pi]
  exact card_enhancedPairSources1_le c₂ (φ + Real.pi) δ γ R_f N_ell

/-- Equispaced angular grid $t_i = 2\pi i / N$ for concentric proxy circles. -/
noncomputable def proxyCircleAngle (N : ℕ) (i : Fin N) : ℝ := 2 * Real.pi * (i.1 : ℝ) / N

theorem proxyCircleAngle_def (N : ℕ) (i : Fin N) :
    proxyCircleAngle N i = 2 * Real.pi * (i.1 : ℝ) / N := rfl

/-- Fixed concentric fine proxy circle sources of radius `R_f` around disk center `c` with `N_fp`
equispaced angles. -/
noncomputable def fineProxyCircleSources (c : EuclideanSpace ℝ (Fin 2)) (R_f : ℝ) (N_fp : ℕ) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact (Finset.univ : Finset (Fin N_fp)).image fun i ↦
    c + R_f • complexToEuclid2 (Complex.exp (proxyCircleAngle N_fp i * Complex.I))

@[simp, grind =]
theorem mem_fineProxyCircleSources {c y : EuclideanSpace ℝ (Fin 2)} {R_f : ℝ} {N_fp : ℕ} :
    y ∈ fineProxyCircleSources c R_f N_fp ↔ ∃ i : Fin N_fp,
      c + R_f • complexToEuclid2 (Complex.exp (proxyCircleAngle N_fp i * Complex.I)) = y := by
  classical simp [fineProxyCircleSources]

/-- For `0 ≤ R_f`, every source in `fineProxyCircleSources c R_f N_fp` lies on the circle
`‖y - c‖ = R_f`. -/
theorem norm_sub_of_mem_fineProxyCircleSources {c y : EuclideanSpace ℝ (Fin 2)} {R_f : ℝ}
    {N_fp : ℕ} (hRf : 0 ≤ R_f) (hy : y ∈ fineProxyCircleSources c R_f N_fp) : ‖y - c‖ = R_f := by
  obtain ⟨_, rfl⟩ := mem_fineProxyCircleSources.mp hy
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hRf, norm_complexToEuclid2,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- `fineProxyCircleSources c R_f N_fp` contains at most `N_fp` points. -/
theorem card_fineProxyCircleSources_le (c : EuclideanSpace ℝ (Fin 2)) (R_f : ℝ) (N_fp : ℕ) :
    (fineProxyCircleSources c R_f N_fp).card ≤ N_fp := by
  classical rw [fineProxyCircleSources]; exact Finset.card_image_le.trans (by simp)

/-- For `0 ≤ R_f`, the concentric fine proxy circle `fineProxyCircleSources` (`‖y - c₁‖ = R_f`) is
disjoint from the enhancing ellipse arc `enhancedPairSources1` (`R_f < ‖y - c₁‖`). -/
theorem disjoint_fineProxyCircleSources_enhancedPairSources1 (c₁ : EuclideanSpace ℝ (Fin 2))
    (φ δ γ : ℝ) {R_f : ℝ} (hRf : 0 ≤ R_f) (N_fp N_ell : ℕ) :
    Disjoint (fineProxyCircleSources c₁ R_f N_fp)
      (enhancedPairSources1 c₁ φ δ γ R_f N_ell) := by
  classical rw [Finset.disjoint_left]; intro y hy_prox hy_enh
  have hnorm_eq : ‖y - c₁‖ = R_f := norm_sub_of_mem_fineProxyCircleSources hRf hy_prox
  obtain ⟨_, j, hlt, rfl⟩ := mem_enhancedPairSources1.mp hy_enh
  rw [add_sub_cancel_left, norm_complexToEuclid2, norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul] at hnorm_eq; linarith

/-- Per-body fine MFS source set for particle 1 in the near-contact pair `(1, 2)`, combining the
`N_fp` concentric proxy sources with `enhancedPairSources1`. -/
noncomputable def bodyFineSourceSet1 (c₁ : EuclideanSpace ℝ (Fin 2)) (φ δ γ R_f : ℝ)
    (N_fp N_ell : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact fineProxyCircleSources c₁ R_f N_fp ∪ enhancedPairSources1 c₁ φ δ γ R_f N_ell

/-- Per-body fine MFS source set for particle 2 in the near-contact pair `(1, 2)`, combining the
`N_fp` concentric proxy sources with `enhancedPairSources2`. -/
noncomputable def bodyFineSourceSet2 (c₂ : EuclideanSpace ℝ (Fin 2)) (φ δ γ R_f : ℝ)
    (N_fp N_ell : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact fineProxyCircleSources c₂ R_f N_fp ∪ enhancedPairSources2 c₂ φ δ γ R_f N_ell

/-- Full two-body fine MFS source set $\mathcal{Y}^{(1\text{-}2)}$ equal to the union of the fine
proxy circles and enhancing ellipse arcs of both particles. -/
noncomputable def pairFineSourceSet (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (φ δ γ R_f : ℝ)
    (N_fp N_ell : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact bodyFineSourceSet1 c₁ φ δ γ R_f N_fp N_ell ∪
    bodyFineSourceSet2 c₂ φ δ γ R_f N_fp N_ell

@[simp, grind =]
theorem mem_bodyFineSourceSet1 {c₁ y : EuclideanSpace ℝ (Fin 2)} {φ δ γ R_f : ℝ} {N_fp N_ell : ℕ} :
    y ∈ bodyFineSourceSet1 c₁ φ δ γ R_f N_fp N_ell ↔
      y ∈ fineProxyCircleSources c₁ R_f N_fp ∨ y ∈ enhancedPairSources1 c₁ φ δ γ R_f N_ell := by
  classical simp [bodyFineSourceSet1]

@[simp, grind =]
theorem mem_bodyFineSourceSet2 {c₂ y : EuclideanSpace ℝ (Fin 2)} {φ δ γ R_f : ℝ} {N_fp N_ell : ℕ} :
    y ∈ bodyFineSourceSet2 c₂ φ δ γ R_f N_fp N_ell ↔
      y ∈ fineProxyCircleSources c₂ R_f N_fp ∨ y ∈ enhancedPairSources2 c₂ φ δ γ R_f N_ell := by
  classical simp [bodyFineSourceSet2]

@[simp, grind =]
theorem mem_pairFineSourceSet {c₁ c₂ y : EuclideanSpace ℝ (Fin 2)} {φ δ γ R_f : ℝ}
    {N_fp N_ell : ℕ} :
    y ∈ pairFineSourceSet c₁ c₂ φ δ γ R_f N_fp N_ell ↔
      y ∈ fineProxyCircleSources c₁ R_f N_fp ∨ y ∈ enhancedPairSources1 c₁ φ δ γ R_f N_ell ∨
      y ∈ fineProxyCircleSources c₂ R_f N_fp ∨ y ∈ enhancedPairSources2 c₂ φ δ γ R_f N_ell := by
  classical simp [pairFineSourceSet, or_assoc]

theorem bodyFineSourceSet1_def [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (c₁ : EuclideanSpace ℝ (Fin 2)) (φ δ γ R_f : ℝ) (N_fp N_ell : ℕ) :
    bodyFineSourceSet1 c₁ φ δ γ R_f N_fp N_ell =
      fineProxyCircleSources c₁ R_f N_fp ∪ enhancedPairSources1 c₁ φ δ γ R_f N_ell := by
  ext y; simp

theorem bodyFineSourceSet2_def [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (c₂ : EuclideanSpace ℝ (Fin 2)) (φ δ γ R_f : ℝ) (N_fp N_ell : ℕ) :
    bodyFineSourceSet2 c₂ φ δ γ R_f N_fp N_ell =
      fineProxyCircleSources c₂ R_f N_fp ∪ enhancedPairSources2 c₂ φ δ γ R_f N_ell := by
  ext y; simp

theorem pairFineSourceSet_def [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (φ δ γ R_f : ℝ) (N_fp N_ell : ℕ) :
    pairFineSourceSet c₁ c₂ φ δ γ R_f N_fp N_ell =
      bodyFineSourceSet1 c₁ φ δ γ R_f N_fp N_ell ∪
        bodyFineSourceSet2 c₂ φ δ γ R_f N_fp N_ell := by
  ext y; simp [or_assoc]

/-- Per-body fine source cardinality bound $N_f \le N_{fp} + 2 N_{\mathrm{ell}}$ for particle 1. -/
theorem card_bodyFineSourceSet1_le (c₁ : EuclideanSpace ℝ (Fin 2)) (φ δ γ R_f : ℝ)
    (N_fp N_ell : ℕ) : (bodyFineSourceSet1 c₁ φ δ γ R_f N_fp N_ell).card ≤ N_fp + 2 * N_ell := by
  classical rw [bodyFineSourceSet1]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    (card_fineProxyCircleSources_le c₁ R_f N_fp) (card_enhancedPairSources1_le c₁ φ δ γ R_f N_ell))

/-- Per-body fine source cardinality bound $N_f \le N_{fp} + 2 N_{\mathrm{ell}}$ for particle 2. -/
theorem card_bodyFineSourceSet2_le (c₂ : EuclideanSpace ℝ (Fin 2)) (φ δ γ R_f : ℝ)
    (N_fp N_ell : ℕ) : (bodyFineSourceSet2 c₂ φ δ γ R_f N_fp N_ell).card ≤ N_fp + 2 * N_ell := by
  classical rw [bodyFineSourceSet2]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    (card_fineProxyCircleSources_le c₂ R_f N_fp) (card_enhancedPairSources2_le c₂ φ δ γ R_f N_ell))

/-- Full pair fine source cardinality bound
$|\mathcal{Y}^{(1\text{-}2)}| \le 2(N_{fp} + 2 N_{\mathrm{ell}})$. -/
theorem card_pairFineSourceSet_le (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (φ δ γ R_f : ℝ)
    (N_fp N_ell : ℕ) :
    (pairFineSourceSet c₁ c₂ φ δ γ R_f N_fp N_ell).card ≤ 2 * (N_fp + 2 * N_ell) := by
  classical rw [pairFineSourceSet, two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    (card_bodyFineSourceSet1_le c₁ φ δ γ R_f N_fp N_ell)
    (card_bodyFineSourceSet2_le c₂ φ δ γ R_f N_fp N_ell))


end Papers.arxiv_2606_11273
