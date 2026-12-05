module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Akamine, Wonjoo Lee, Seong-Deog
   Yang, "Bernstein-type Theorems for constant mean curvature surfaces in the three-dimensional
   light cone", arXiv:2603.17727, https://arxiv.org/abs/2603.17727. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17727.HyperplaneSections

import Mathlib.Analysis.Matrix.Normed

/-!
# Hyperplane Graph Functions and Classifications in $\mathbb{Q}^3_+$

Continuation of Section 3 (`\label{Spheres}`) of `arXiv:2603.17727v1`, covering Section 3.2:

1. **Hyperplane normal and height function**: normal vector
   $\vec{n} = (-(a+b), c, d, a-b)$ (`hyperplaneNormal`), its Minkowski squared norm
   $\langle \vec{n}, \vec{n} \rangle = -4ab + c^2 + d^2$ (`hermInner_hyperplaneNormal_self`), and
   graph height function $t(z) = a|z|^2 + b + c\mathrm{Re}(z) + d\mathrm{Im}(z)$
   (`hyperplaneHeight`, `\eqref{Eq:202506190732AM}`).
2. **Classification of hyperplane sections and entire hyperplane graphs**: Lemma 3.4
   (`\label{Lem:202601171034AM}`, `hyperplane_punctured_section_classification`) classifying
   $\Pi \cap \mathring{\mathbb{Q}}^3_+$ into spheres (S-i), horospheres (L-i)/(L-ii), hyperspheres
   (T-i)/(T-ii)/(T-iii), or empty, and Lemma 3.5 (`\label{Lem:202601171033AM}`,
   `isEntireHorosphereGraph_hyperplaneHeight_iff`) characterizing entire hyperplane graphs.
3. **Asymptotic ray limit and mean curvature**: radial limit `\eqref{Eq:202603060429PM}` to
   $a^{-1} E_{11} \in \mathbb{Q}^3_+ \setminus \mathring{\mathbb{Q}}^3_+$
   (`tendsto_horosphereGraph_hyperplaneHeight_northRay`), the mean curvature formula
   $H = (-4ab + c^2 + d^2)/2 = \langle \vec{n}, \vec{n} \rangle / 2$
   (`meanCurvature_hyperplaneHeight`, `\eqref{Eq:202506190735AM}`), Lemma 3.6
   (`totallyUmbilic_cmc_sign_iff`), and Corollary 3.7 (`entire_totallyUmbilic_meanCurvature_nonpos`,
   `\label{lemma:converse}`).

## Main declarations

* `hyperplaneNormal`, `hermInner_hyperplaneNormal_self`, `hyperplaneHeight`,
  `hyperplaneHeight_complete_square`, `halfSpaceMapC_mem_lorentzHyperplane_iff`: hyperplane
  equations in half-space coordinates.
* `isEntireHorosphereGraph_hyperplaneHeight_iff`: Lemma 3.5.
* `hyperplane_punctured_section_classification`: Lemma 3.4.
* `tendsto_horosphereGraph_hyperplaneHeight_northRay`,
  `not_tendsto_horosphereGraph_literal_cos_cos_pi_div_two`: asymptotic limit
  `\eqref{Eq:202603060429PM}` and literal polar-coordinate typo refutation.
* `meanCurvature_hyperplaneHeight`, `totallyUmbilic_cmc_sign_iff`,
  `entire_totallyUmbilic_meanCurvature_nonpos`: mean curvature `\eqref{Eq:202506190735AM}`,
  Lemma 3.6, and Corollary 3.7.

## Source correspondence

* `BernsteinTypeTheoremsInLightCone.tex` (`arXiv:2603.17727v1`),
  Section 3.2 (`\label{Spheres}`):
  - `\eqref{Eq:202507191432}`, `\eqref{Eq:202506190732AM}`: `hyperplaneNormal`,
    `hermInner_hyperplaneNormal_self`, `hyperplaneHeight`,
    `halfSpaceMapC_mem_lorentzHyperplane_iff`.
  - `\label{Lem:202601171034AM}`: `hyperplane_punctured_section_classification`.
  - `\label{Lem:202601171033AM}`: `isEntireHorosphereGraph_hyperplaneHeight_iff`.
  - `\eqref{Eq:202603060429PM}`: `tendsto_horosphereGraph_hyperplaneHeight_northRay`.
  - `\eqref{Eq:202506190735AM}`, `\label{lemma:converse}`: `meanCurvature_hyperplaneHeight`,
    `totallyUmbilic_cmc_sign_iff`, `entire_totallyUmbilic_meanCurvature_nonpos`.

-/

public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2603_17727

/-! ### 1. Hyperplane Normal and Height Function (`\eqref{Eq:202507191432}`) -/

section HyperplaneGraphs

/-- Normal vector `\vec{n} = (-(a+b), c, d, a-b)` in the Hermitian model of `𝕃⁴` for the
hyperplane `a(x₀+x₃) + b(x₀-x₃) + c x₁ + d x₂ = 1` (`\eqref{Eq:202507191432}`). -/
@[expose] def hyperplaneNormal (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermMatrix ![-(a + b), c, d, a - b]

lemma hyperplaneNormal_def (a b c d : ℝ) :
    hyperplaneNormal a b c d = hermMatrix ![-(a + b), c, d, a - b] := rfl

/-- Hermitian property of `hyperplaneNormal`. -/
@[simp] theorem isHermitian_hyperplaneNormal (a b c d : ℝ) :
    (hyperplaneNormal a b c d).IsHermitian :=
  isHermitian_hermMatrix _

/-- Minkowski squared norm `⟨\vec{n}, \vec{n}⟩ = -4ab + c² + d²` of `hyperplaneNormal`. -/
@[simp, grind =] theorem hermInner_hyperplaneNormal_self (a b c d : ℝ) :
    hermInner (hyperplaneNormal a b c d) (hyperplaneNormal a b c d) =
      -4 * a * b + c ^ 2 + d ^ 2 := by
  rw [hyperplaneNormal, hermInner_hermMatrix, PseudoEuclidean.minkowskiInner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Graph height function `t(z) = a |z|² + b + c Re(z) + d Im(z)` (`\eqref{Eq:202506190732AM}`). -/
@[expose] def hyperplaneHeight (a b c d : ℝ) (z : ℂ) : ℝ :=
  a * ‖z‖ ^ 2 + b + c * z.re + d * z.im

lemma hyperplaneHeight_def (a b c d : ℝ) (z : ℂ) :
    hyperplaneHeight a b c d z = a * ‖z‖ ^ 2 + b + c * z.re + d * z.im := rfl

/-- Smoothness (`C^∞`) of `hyperplaneHeight a b c d`. -/
theorem contDiff_hyperplaneHeight (a b c d : ℝ) :
    ContDiff ℝ ⊤ (hyperplaneHeight a b c d) := by
  have heq : hyperplaneHeight a b c d = fun z : ℂ ↦
      a * ((Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2) + b +
        c * Complex.reCLM z + d * Complex.imCLM z := by
    ext z
    simp only [hyperplaneHeight_def, Complex.sq_norm, Complex.normSq_apply,
      Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  rw [heq]
  exact (((contDiff_const.mul ((Complex.reCLM.contDiff.pow 2).add
    (Complex.imCLM.contDiff.pow 2))).add contDiff_const).add
    (contDiff_const.mul Complex.reCLM.contDiff)).add
    (contDiff_const.mul Complex.imCLM.contDiff)

private lemma halfSpaceMapC_mem_puncturedLightConePos' {t : ℝ} (ht : 0 < t) (z : ℂ) :
    halfSpaceMapC z t ∈ puncturedLightConePos := by
  have heq : halfSpaceMapC z t = (halfSpaceEquiv (z.re, z.im, ⟨t, ht⟩)).1 := by
    rw [halfSpaceEquiv_apply_coe, halfSpaceMap_def]
    congr 1
    apply Complex.ext <;> simp
  rw [heq]
  exact (halfSpaceEquiv (z.re, z.im, ⟨t, ht⟩)).2

/-- Completing the square for `hyperplaneHeight a b c d z` when `a ≠ 0`. -/
theorem hyperplaneHeight_complete_square {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) (z : ℂ) :
    hyperplaneHeight a b c d z =
      a * ((z.re + c / (2 * a)) ^ 2 + (z.im + d / (2 * a)) ^ 2) +
        (4 * a * b - c ^ 2 - d ^ 2) / (4 * a) := by
  rw [hyperplaneHeight_def, Complex.sq_norm, Complex.normSq_apply]
  field_simp [ha]; ring

/-- For `0 < t`, `halfSpaceMapC z t` lies in `lorentzHyperplane (hyperplaneNormal a b c d) 1` iff
`t = hyperplaneHeight a b c d z`. -/
theorem halfSpaceMapC_mem_lorentzHyperplane_iff {a b c d t : ℝ} (ht : 0 < t) (z : ℂ) :
    halfSpaceMapC z t ∈ lorentzHyperplane (hyperplaneNormal a b c d) 1 ↔
      t = hyperplaneHeight a b c d z := by
  have hH : ((t⁻¹ : ℝ) • halfSpaceBase z).IsHermitian :=
    (Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp).smul
      (IsSelfAdjoint.all _)
  have hinner : hermInner ((t⁻¹ : ℝ) • halfSpaceBase z) (hyperplaneNormal a b c d) =
      t⁻¹ * (a * ‖z‖ ^ 2 + b + c * z.re + d * z.im) := by
    rw [hermInner_smul_left, hermInner_def, hermInnerC_eq_entries, hyperplaneNormal]
    simp [halfSpaceBase_zero_zero, halfSpaceBase_zero_one, halfSpaceBase_one_zero,
      halfSpaceBase_one_one, hermMatrix_zero_zero, hermMatrix_zero_one, hermMatrix_one_zero,
      hermMatrix_one_one, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [mem_lorentzHyperplane_iff, halfSpaceMapC_def, hinner, hyperplaneHeight_def,
    inv_mul_eq_iff_eq_mul₀ ht.ne', mul_one]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨hH, h.symm⟩⟩

/-- **Lemma 3.5 (`\label{Lem:202601171033AM}`)**: The hyperplane graph `hyperplaneHeight a b c d`
is entire (`0 < t(z)` for all `z : ℂ`) if and only if `(S-i)` (`0 < a` and
`(c² + d²) / (4a) < b`) or `(L-i)` (`a = 0`, `0 < b`, `c = 0`, `d = 0`). -/
theorem isEntireHorosphereGraph_hyperplaneHeight_iff (a b c d : ℝ) :
    IsEntireHorosphereGraph (hyperplaneHeight a b c d) ↔
      (0 < a ∧ (c ^ 2 + d ^ 2) / (4 * a) < b) ∨ (a = 0 ∧ 0 < b ∧ c = 0 ∧ d = 0) := by
  rw [isEntireHorosphereGraph_iff]
  have hcd : ContDiff ℝ 2 (hyperplaneHeight a b c d) :=
    (contDiff_hyperplaneHeight a b c d).of_le le_top
  simp only [hcd, true_and]
  constructor
  · intro hall
    rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
    · exfalso
      set R : ℝ := max 1 ((|b| + |c| + 1) / (-a))
      have hR1 : 1 ≤ R := le_max_left _ _
      have hR_pos : 0 < R := by linarith
      have hR_div : (|b| + |c| + 1) / (-a) ≤ R := le_max_right _ _
      have hmul1 : |b| + |c| + 1 ≤ R * (-a) := (div_le_iff₀ (by linarith)).mp hR_div
      have hmul2 : (|b| + |c| + 1) * R ≤ R * (-a) * R :=
        mul_le_mul_of_nonneg_right hmul1 hR_pos.le
      have hpos := hall (R : ℂ)
      rw [hyperplaneHeight_def, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at hpos
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero] at hpos
      have hb_le : b ≤ |b| := le_abs_self b
      have hb_R : |b| ≤ |b| * R := by nlinarith [abs_nonneg b]
      have hc_le : c * R ≤ |c| * R := mul_le_mul_of_nonneg_right (le_abs_self c) hR_pos.le
      nlinarith
    · right; refine ⟨rfl, ?_, ?_, ?_⟩
      · simpa [hyperplaneHeight_def] using hall 0
      · by_contra hc
        have hpos := hall (((-(b + 1) / c : ℝ) : ℂ))
        simp only [hyperplaneHeight_def, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          zero_add, mul_zero, add_zero] at hpos
        have hcancel : c * (-(b + 1) / c) = -(b + 1) := mul_div_cancel₀ _ hc
        linarith
      · by_contra hd
        have hpos := hall (Complex.I * ((-(b + 1) / d : ℝ) : ℂ))
        simp only [hyperplaneHeight_def, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, sub_zero, one_mul,
          zero_add, mul_zero, add_zero] at hpos
        have hcancel : d * (-(b + 1) / d) = -(b + 1) := mul_div_cancel₀ _ hd
        linarith
    · left; refine ⟨ha_pos, ?_⟩
      let z₀ : ℂ := ((-c / (2 * a) : ℝ) : ℂ) + Complex.I * ((-d / (2 * a) : ℝ) : ℂ)
      have hpos := hall z₀
      rw [hyperplaneHeight_complete_square ha_pos.ne'] at hpos
      have hzre : z₀.re + c / (2 * a) = 0 := by
        simp only [z₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im]; ring
      have hzim : z₀.im + d / (2 * a) = 0 := by
        simp only [z₀, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re]; ring
      rw [hzre, hzim] at hpos
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        mul_zero, zero_add] at hpos
      have hnum : 0 < 4 * a * b - c ^ 2 - d ^ 2 := (div_pos_iff_of_pos_right (by linarith)).mp hpos
      rw [div_lt_iff₀ (by linarith)]; linarith
  · rintro (⟨ha_pos, hb⟩ | ⟨rfl, hb_pos, rfl, rfl⟩) z
    · rw [hyperplaneHeight_complete_square ha_pos.ne']
      have hsq : 0 ≤ (z.re + c / (2 * a)) ^ 2 + (z.im + d / (2 * a)) ^ 2 := by positivity
      have hnum : 0 < 4 * a * b - c ^ 2 - d ^ 2 := by
        have h1 := (div_lt_iff₀ (by linarith : 0 < 4 * a)).mp hb; linarith
      have hconst : 0 < (4 * a * b - c ^ 2 - d ^ 2) / (4 * a) := div_pos hnum (by linarith)
      nlinarith
    · simp [hyperplaneHeight_def, hb_pos]

private lemma eq_zero_of_hermInner_halfSpaceBase_eq_zero {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hMH : M.IsHermitian) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hzero : ∀ z ∈ Metric.ball z₀ r, hermInner (halfSpaceBase z) M = 0) : M = 0 := by
  let m := hermCoords M
  have hM_eq : M = hermMatrix m := (hermMatrix_hermCoords hMH).symm
  have hformula : ∀ z : ℂ, hermInner (halfSpaceBase z) M =
      (z.re ^ 2 + z.im ^ 2) * (-(m 0 - m 3) / 2) + (-(m 0 + m 3) / 2) +
        z.re * m 1 + z.im * m 2 := by
    intro z
    rw [hM_eq, hermInner_def, hermInnerC_eq_entries]
    simp [halfSpaceBase_zero_zero, halfSpaceBase_zero_one, halfSpaceBase_one_zero,
      halfSpaceBase_one_one, hermMatrix_zero_zero, hermMatrix_zero_one, hermMatrix_one_zero,
      hermMatrix_one_one, Complex.sq_norm, Complex.normSq_apply]
    ring
  set δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr
  have hδ_lt : δ < r := half_lt_self hr
  have hz₀ : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr
  have hz_pu : z₀ + (δ : ℂ) ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact hδ_lt
  have hz_mu : z₀ - (δ : ℂ) ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, dist_self_sub_left, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact hδ_lt
  have hz_pv : z₀ + Complex.I * (δ : ℂ) ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, dist_self_add_left, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact hδ_lt
  have hz_mv : z₀ - Complex.I * (δ : ℂ) ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, dist_self_sub_left, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact hδ_lt
  have e0 := hformula z₀ ▸ hzero z₀ hz₀
  have epu := hformula (z₀ + (δ : ℂ)) ▸ hzero _ hz_pu
  have emu := hformula (z₀ - (δ : ℂ)) ▸ hzero _ hz_mu
  have epv := hformula (z₀ + Complex.I * (δ : ℂ)) ▸ hzero _ hz_pv
  have emv := hformula (z₀ - Complex.I * (δ : ℂ)) ▸ hzero _ hz_mv
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, sub_zero, one_mul, zero_add, add_zero] at epu emu epv emv
  set A : ℝ := -(m 0 - m 3) / 2
  set B : ℝ := -(m 0 + m 3) / 2
  have h2d2 : 2 * δ ^ 2 ≠ 0 := by positivity
  have h2d : 2 * δ ≠ 0 := by positivity
  have hA_eq : 2 * δ ^ 2 * A = 0 := by linarith
  have hA0 : A = 0 := (mul_eq_zero.mp hA_eq).resolve_left h2d2
  have hm1_eq : 2 * δ * m 1 = 0 := by linear_combination epu - emu - 4 * z₀.re * δ * hA0
  have hm1 : m 1 = 0 := (mul_eq_zero.mp hm1_eq).resolve_left h2d
  have hm2_eq : 2 * δ * m 2 = 0 := by linear_combination epv - emv - 4 * z₀.im * δ * hA0
  have hm2 : m 2 = 0 := (mul_eq_zero.mp hm2_eq).resolve_left h2d
  have hB0 : B = 0 := by rw [hA0, hm1, hm2] at e0; linarith
  have hm0 : m 0 = 0 := by dsimp only [A, B] at hA0 hB0; linarith
  have hm3 : m 3 = 0 := by dsimp only [A, B] at hA0 hB0; linarith
  rw [hM_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [hm0, hm1, hm2, hm3]

private lemma eq_smul_of_lorentzHyperplane_inter_lightConePos_eq
    {n n' : Matrix (Fin 2) (Fin 2) ℂ} {k' : ℝ}
    (hnH : n.IsHermitian) (hn'H : n'.IsHermitian)
    (hS : (lorentzHyperplane n 1 ∩ puncturedLightConePos).Nonempty)
    (heq : lorentzHyperplane n 1 ∩ lightConePos = lorentzHyperplane n' k' ∩ lightConePos) :
    n' = k' • n := by
  let c := hermCoords n
  have hn_eq : n = hyperplaneNormal (-(c 0 - c 3) / 2) (-(c 0 + c 3) / 2) (c 1) (c 2) := by
    rw [← hermMatrix_hermCoords hnH, hyperplaneNormal]
    congr 1; ext i; fin_cases i <;> simp [c] <;> ring
  set a : ℝ := -(c 0 - c 3) / 2
  set b : ℝ := -(c 0 + c 3) / 2
  obtain ⟨X₀, hX₀h, hX₀p⟩ := hS
  let p := halfSpaceEquiv.symm ⟨X₀, hX₀p⟩
  have hp : halfSpaceMap p.1 p.2.1 p.2.2.1 = X₀ :=
    (halfSpaceEquiv_apply_coe p).symm.trans
      (congrArg Subtype.val (halfSpaceEquiv.apply_symm_apply ⟨X₀, hX₀p⟩))
  let z₀ : ℂ := (p.1 : ℂ) + Complex.I * (p.2.1 : ℂ)
  have hz₀_eq : halfSpaceMapC z₀ p.2.2.1 = X₀ := by rw [← halfSpaceMap_def, hp]
  have ht₀_eq : p.2.2.1 = hyperplaneHeight a b (c 1) (c 2) z₀ :=
    (halfSpaceMapC_mem_lorentzHyperplane_iff p.2.2.2 z₀).mp
      (hn_eq ▸ (hz₀_eq.symm ▸ hX₀h))
  have hcont : Continuous (hyperplaneHeight a b (c 1) (c 2)) :=
    (contDiff_hyperplaneHeight a b (c 1) (c 2)).continuous
  have hopen : IsOpen { z : ℂ | 0 < hyperplaneHeight a b (c 1) (c 2) z } :=
    isOpen_lt continuous_const hcont
  have hz₀_mem : z₀ ∈ { z : ℂ | 0 < hyperplaneHeight a b (c 1) (c 2) z } := by
    change 0 < hyperplaneHeight a b (c 1) (c 2) z₀
    rw [← ht₀_eq]; exact p.2.2.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀_mem
  have hM_herm : (n' - k' • n).IsHermitian :=
    hn'H.sub (hnH.smul (IsSelfAdjoint.all k'))
  have hM0 := eq_zero_of_hermInner_halfSpaceBase_eq_zero hM_herm hr fun z hz ↦ by
    have htz : 0 < hyperplaneHeight a b (c 1) (c 2) z := hball hz
    let X := halfSpaceMapC z (hyperplaneHeight a b (c 1) (c 2) z)
    have hXn : X ∈ lorentzHyperplane n 1 := by
      rw [hn_eq]; exact (halfSpaceMapC_mem_lorentzHyperplane_iff htz z).mpr rfl
    have hXl : X ∈ lightConePos :=
      (mem_puncturedLightConePos_iff.mp (halfSpaceMapC_mem_puncturedLightConePos' htz z)).1
    have hXn' : X ∈ lorentzHyperplane n' k' := by
      have hm : X ∈ lorentzHyperplane n' k' ∩ lightConePos := heq ▸ ⟨hXn, hXl⟩
      exact hm.1
    have hXbase : hermInner X (n' - k' • n) = 0 := by
      rw [hermInner_sub_right, hermInner_smul_right,
        (mem_lorentzHyperplane_iff.mp hXn').2, (mem_lorentzHyperplane_iff.mp hXn).2]; ring
    dsimp only [X] at hXbase
    rw [halfSpaceMapC_def, hermInner_smul_left] at hXbase
    exact (mul_eq_zero.mp hXbase).resolve_left (inv_ne_zero htz.ne')
  exact sub_eq_zero.mp hM0

/-- **Lemma 3.4 (`\label{Lem:202601171034AM}`)**: Classification of the hyperplane section
`lorentzHyperplane (hyperplaneNormal a b c d) 1 ∩ puncturedLightConePos` into spheres `(S-i)`,
horospheres `(L-i)/(L-ii)`, hyperspheres `(T-i)/(T-ii)/(T-iii)`, or empty. -/
theorem hyperplane_punctured_section_classification (a b c d : ℝ) :
    let S := lorentzHyperplane (hyperplaneNormal a b c d) 1 ∩ puncturedLightConePos
    let P := lorentzHyperplane (hyperplaneNormal a b c d) 1 ∩ lightConePos
    (S.Nonempty ∧ IsLightConeSphere P ↔ 0 < a ∧ (c ^ 2 + d ^ 2) / (4 * a) < b) ∧
    (S.Nonempty ∧ IsLightConeHorosphere P ↔
      (a = 0 ∧ 0 < b ∧ c = 0 ∧ d = 0) ∨ (0 < a ∧ b = (c ^ 2 + d ^ 2) / (4 * a))) ∧
    (S.Nonempty ∧ IsLightConeHypersphere P ↔
      (a = 0 ∧ 0 < c ^ 2 + d ^ 2) ∨ (0 < a ∧ b < (c ^ 2 + d ^ 2) / (4 * a)) ∨
        (a < 0 ∧ (c ^ 2 + d ^ 2) / (4 * a) < b)) ∧
    (S = ∅ ↔
      (a = 0 ∧ b ≤ 0 ∧ c = 0 ∧ d = 0) ∨ (a < 0 ∧ b ≤ (c ^ 2 + d ^ 2) / (4 * a))) := by
  dsimp only
  have hS_iff : (lorentzHyperplane (hyperplaneNormal a b c d) 1 ∩ puncturedLightConePos).Nonempty ↔
      ∃ z : ℂ, 0 < hyperplaneHeight a b c d z := by
    constructor
    · rintro ⟨X, hXh, hXp⟩
      let p := halfSpaceEquiv.symm ⟨X, hXp⟩
      have hp : halfSpaceMap p.1 p.2.1 p.2.2.1 = X :=
        (halfSpaceEquiv_apply_coe p).symm.trans
          (congrArg Subtype.val (halfSpaceEquiv.apply_symm_apply ⟨X, hXp⟩))
      let z : ℂ := (p.1 : ℂ) + Complex.I * (p.2.1 : ℂ)
      have hz_eq : halfSpaceMapC z p.2.2.1 = X := by rw [← halfSpaceMap_def, hp]
      have ht_eq : p.2.2.1 = hyperplaneHeight a b c d z :=
        (halfSpaceMapC_mem_lorentzHyperplane_iff p.2.2.2 z).mp (hz_eq.symm ▸ hXh)
      exact ⟨z, ht_eq ▸ p.2.2.2⟩
    · rintro ⟨z, hz⟩
      refine ⟨halfSpaceMapC z (hyperplaneHeight a b c d z),
        (halfSpaceMapC_mem_lorentzHyperplane_iff hz z).mpr rfl, ?_⟩
      exact halfSpaceMapC_mem_puncturedLightConePos' hz z
  have hEx_iff : (∃ z : ℂ, 0 < hyperplaneHeight a b c d z) ↔
      0 < a ∨ (a = 0 ∧ (0 < c ^ 2 + d ^ 2 ∨ (c = 0 ∧ d = 0 ∧ 0 < b))) ∨
        (a < 0 ∧ (c ^ 2 + d ^ 2) / (4 * a) < b) := by
    constructor
    · rintro ⟨z, hz⟩
      rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
      · right; right; refine ⟨ha_neg, ?_⟩
        rw [hyperplaneHeight_complete_square ha_neg.ne] at hz
        have hsq : 0 ≤ (z.re + c / (2 * a)) ^ 2 + (z.im + d / (2 * a)) ^ 2 := by positivity
        have h1 : a * ((z.re + c / (2 * a)) ^ 2 + (z.im + d / (2 * a)) ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg ha_neg.le hsq
        have hnum : 0 < (4 * a * b - c ^ 2 - d ^ 2) / (4 * a) := by linarith
        have hnum_neg : 4 * a * b - c ^ 2 - d ^ 2 < 0 := by
          by_contra hge
          push Not at hge
          have := div_nonpos_of_nonneg_of_nonpos hge (by linarith : 4 * a ≤ 0)
          linarith
        rw [div_lt_iff_of_neg (by linarith : 4 * a < 0)]; linarith
      · right; left; refine ⟨rfl, ?_⟩
        by_cases hcd : c = 0 ∧ d = 0
        · right; refine ⟨hcd.1, hcd.2, ?_⟩
          simpa [hyperplaneHeight_def, hcd.1, hcd.2] using hz
        · left
          by_cases hc : c = 0
          · have hd : d ≠ 0 := fun hd0 ↦ hcd ⟨hc, hd0⟩
            have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
            have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
            linarith
          · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
            have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
            linarith
      · exact Or.inl ha_pos
    · rintro (ha_pos | ⟨rfl, hcd | ⟨rfl, rfl, hb_pos⟩⟩ | ⟨ha_neg, hb⟩)
      · set R : ℝ := max 1 ((|b| + |c| + 1) / a)
        have hR1 : 1 ≤ R := le_max_left _ _
        have hR_pos : 0 < R := by linarith
        have hR_div : (|b| + |c| + 1) / a ≤ R := le_max_right _ _
        have hmul1 : |b| + |c| + 1 ≤ R * a := (div_le_iff₀ ha_pos).mp hR_div
        have hmul2 : (|b| + |c| + 1) * R ≤ R * a * R :=
          mul_le_mul_of_nonneg_right hmul1 hR_pos.le
        refine ⟨(R : ℂ), ?_⟩
        rw [hyperplaneHeight_def, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
        simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
        have hb_le : -|b| ≤ b := neg_abs_le b
        have hb_R : |b| ≤ |b| * R := by nlinarith [abs_nonneg b]
        have hc_le : -(|c| * R) ≤ c * R :=
          by have := neg_abs_le c; nlinarith
        nlinarith
      · by_cases hc : c = 0
        · have hd : d ≠ 0 := by intro hd0; rw [hc, hd0] at hcd; norm_num at hcd
          refine ⟨Complex.I * (((1 - b) / d : ℝ) : ℂ), ?_⟩
          simp [hyperplaneHeight_def, hc, mul_div_cancel₀ _ hd]
        · refine ⟨(((1 - b) / c : ℝ) : ℂ), ?_⟩
          simp [hyperplaneHeight_def, mul_div_cancel₀ _ hc]
      · exact ⟨0, by simp [hyperplaneHeight_def, hb_pos]⟩
      · refine ⟨((-c / (2 * a) : ℝ) : ℂ) + Complex.I * ((-d / (2 * a) : ℝ) : ℂ), ?_⟩
        rw [hyperplaneHeight_complete_square ha_neg.ne]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
          one_mul, zero_add]
        have hz1 : -c / (2 * a) + c / (2 * a) = 0 := by ring
        have hz2 : -d / (2 * a) + d / (2 * a) = 0 := by ring
        rw [hz1, hz2]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
          zero_add]
        have h1 : b * (4 * a) < c ^ 2 + d ^ 2 := (div_lt_iff_of_neg (by linarith : 4 * a < 0)).mp hb
        exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hinner_sign : ∀ {S_ne : (lorentzHyperplane (hyperplaneNormal a b c d) 1 ∩
      puncturedLightConePos).Nonempty} {n' : Matrix (Fin 2) (Fin 2) ℂ} {k' : ℝ},
      n'.IsHermitian → k' ≠ 0 →
      lorentzHyperplane (hyperplaneNormal a b c d) 1 ∩ lightConePos =
        lorentzHyperplane n' k' ∩ lightConePos →
      hermInner n' n' = k' ^ 2 * (-4 * a * b + c ^ 2 + d ^ 2) := by
    intro S_ne n' k' hn'H _ heq
    have hn'_eq := eq_smul_of_lorentzHyperplane_inter_lightConePos_eq
      (isHermitian_hyperplaneNormal a b c d) hn'H S_ne heq
    rw [hn'_eq, hermInner_smul_left, hermInner_smul_right, hermInner_hyperplaneNormal_self]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Case (S): sphere iff (S-i)
    rw [isLightConeSphere_iff]
    constructor
    · rintro ⟨hS, _, n', k', hn'H, hneg', hk', heq⟩
      have hex := hEx_iff.mp (hS_iff.mp hS)
      have hsq_pos : 0 < k' ^ 2 := sq_pos_of_ne_zero hk'
      have hsign : -4 * a * b + c ^ 2 + d ^ 2 < 0 := by
        have h1 := hinner_sign (S_ne := hS) hn'H hk' heq
        nlinarith
      rcases hex with ha_pos | ⟨rfl, _⟩ | ⟨ha_neg, hb⟩
      · refine ⟨ha_pos, ?_⟩
        rw [div_lt_iff₀ (by linarith)]; linarith
      · exfalso; nlinarith [sq_nonneg c, sq_nonneg d]
      · exfalso
        have h1 : b * (4 * a) < c ^ 2 + d ^ 2 := (div_lt_iff_of_neg (by linarith : 4 * a < 0)).mp hb
        linarith
    · rintro ⟨ha_pos, hb⟩
      obtain ⟨X₀, hX₀h, hX₀p⟩ := hS_iff.mpr (hEx_iff.mpr (Or.inl ha_pos))
      refine ⟨⟨X₀, hX₀h, hX₀p⟩, ⟨⟨X₀, hX₀h, (mem_puncturedLightConePos_iff.mp hX₀p).1⟩,
        hyperplaneNormal a b c d, 1, isHermitian_hyperplaneNormal a b c d, ?_,
        one_ne_zero, rfl⟩⟩
      rw [hermInner_hyperplaneNormal_self]
      have h1 : c ^ 2 + d ^ 2 < b * (4 * a) := (div_lt_iff₀ (by linarith : 0 < 4 * a)).mp hb
      linarith
  · -- Case (L): horosphere iff (L-i) or (L-ii)
    rw [isLightConeHorosphere_iff]
    constructor
    · rintro ⟨hS, _, n', k', hn'H, _, hzero', hk', heq⟩
      have hex := hEx_iff.mp (hS_iff.mp hS)
      have hsq_pos : 0 < k' ^ 2 := sq_pos_of_ne_zero hk'
      have hsign : -4 * a * b + c ^ 2 + d ^ 2 = 0 := by
        have h1 := hinner_sign (S_ne := hS) hn'H hk' heq
        nlinarith
      rcases hex with ha_pos | ⟨rfl, hcd | ⟨rfl, rfl, hb_pos⟩⟩ | ⟨ha_neg, hb⟩
      · right; refine ⟨ha_pos, ?_⟩
        rw [eq_div_iff (by linarith)]; linarith
      · exfalso; linarith
      · exact Or.inl ⟨rfl, hb_pos, rfl, rfl⟩
      · exfalso
        have h1 : b * (4 * a) < c ^ 2 + d ^ 2 := (div_lt_iff_of_neg (by linarith : 4 * a < 0)).mp hb
        linarith
    · rintro (⟨rfl, hb_pos, rfl, rfl⟩ | ⟨ha_pos, hb_eq⟩)
      · obtain ⟨X₀, hX₀h, hX₀p⟩ :=
          hS_iff.mpr (hEx_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl, hb_pos⟩⟩)))
        refine ⟨⟨X₀, hX₀h, hX₀p⟩, ⟨⟨X₀, hX₀h, (mem_puncturedLightConePos_iff.mp hX₀p).1⟩,
          hyperplaneNormal 0 b 0 0, 1, isHermitian_hyperplaneNormal 0 b 0 0, ?_, ?_,
          one_ne_zero, rfl⟩⟩
        · intro h0
          have hc := congrFun (congrArg hermCoords h0) 0
          rw [hyperplaneNormal, hermCoords_hermMatrix] at hc
          simp at hc; linarith
        · simp [hermInner_hyperplaneNormal_self]
      · obtain ⟨X₀, hX₀h, hX₀p⟩ := hS_iff.mpr (hEx_iff.mpr (Or.inl ha_pos))
        refine ⟨⟨X₀, hX₀h, hX₀p⟩, ⟨⟨X₀, hX₀h, (mem_puncturedLightConePos_iff.mp hX₀p).1⟩,
          hyperplaneNormal a b c d, 1, isHermitian_hyperplaneNormal a b c d, ?_, ?_,
          one_ne_zero, rfl⟩⟩
        · intro h0
          have hc := congrArg hermCoords h0
          rw [hyperplaneNormal, hermCoords_hermMatrix] at hc
          have h0' := congrFun hc 0; have h3' := congrFun hc 3
          simp at h0' h3'; linarith
        · rw [hermInner_hyperplaneNormal_self]
          have h1 : b * (4 * a) = c ^ 2 + d ^ 2 := (eq_div_iff (by linarith)).mp hb_eq
          linarith
  · -- Case (T): hypersphere iff (T-i), (T-ii), or (T-iii)
    rw [isLightConeHypersphere_iff]
    constructor
    · rintro ⟨hS, _, n', k', hn'H, hpos', hk', heq⟩
      have hex := hEx_iff.mp (hS_iff.mp hS)
      have hsq_pos : 0 < k' ^ 2 := sq_pos_of_ne_zero hk'
      have hsign : 0 < -4 * a * b + c ^ 2 + d ^ 2 := by
        have h1 := hinner_sign (S_ne := hS) hn'H hk' heq
        nlinarith
      rcases hex with ha_pos | ⟨rfl, hcd | ⟨rfl, rfl, _⟩⟩ | ⟨ha_neg, hb⟩
      · right; left; refine ⟨ha_pos, ?_⟩
        rw [lt_div_iff₀ (by linarith)]; linarith
      · exact Or.inl ⟨rfl, hcd⟩
      · exfalso; simp at hsign
      · exact Or.inr (Or.inr ⟨ha_neg, hb⟩)
    · rintro (⟨rfl, hcd⟩ | ⟨ha_pos, hb⟩ | ⟨ha_neg, hb⟩)
      · obtain ⟨X₀, hX₀h, hX₀p⟩ := hS_iff.mpr (hEx_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inl hcd⟩)))
        refine ⟨⟨X₀, hX₀h, hX₀p⟩, ⟨⟨X₀, hX₀h, (mem_puncturedLightConePos_iff.mp hX₀p).1⟩,
          hyperplaneNormal 0 b c d, 1, isHermitian_hyperplaneNormal 0 b c d, ?_,
          one_ne_zero, rfl⟩⟩
        simpa [hermInner_hyperplaneNormal_self] using hcd
      · obtain ⟨X₀, hX₀h, hX₀p⟩ := hS_iff.mpr (hEx_iff.mpr (Or.inl ha_pos))
        refine ⟨⟨X₀, hX₀h, hX₀p⟩, ⟨⟨X₀, hX₀h, (mem_puncturedLightConePos_iff.mp hX₀p).1⟩,
          hyperplaneNormal a b c d, 1, isHermitian_hyperplaneNormal a b c d, ?_,
          one_ne_zero, rfl⟩⟩
        rw [hermInner_hyperplaneNormal_self]
        have h1 : b * (4 * a) < c ^ 2 + d ^ 2 := (lt_div_iff₀ (by linarith : 0 < 4 * a)).mp hb
        linarith
      · obtain ⟨X₀, hX₀h, hX₀p⟩ := hS_iff.mpr (hEx_iff.mpr (Or.inr (Or.inr ⟨ha_neg, hb⟩)))
        refine ⟨⟨X₀, hX₀h, hX₀p⟩, ⟨⟨X₀, hX₀h, (mem_puncturedLightConePos_iff.mp hX₀p).1⟩,
          hyperplaneNormal a b c d, 1, isHermitian_hyperplaneNormal a b c d, ?_,
          one_ne_zero, rfl⟩⟩
        rw [hermInner_hyperplaneNormal_self]
        have h1 : b * (4 * a) < c ^ 2 + d ^ 2 := (div_lt_iff_of_neg (by linarith : 4 * a < 0)).mp hb
        linarith
  · -- Case (∅): empty intersection iff all other parameter regimes
    rw [← Set.not_nonempty_iff_eq_empty, hS_iff, hEx_iff]
    constructor
    · intro hnot
      rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
      · right
        refine ⟨ha_neg, le_of_not_gt fun hlt ↦ hnot (Or.inr (Or.inr ⟨ha_neg, hlt⟩))⟩
      · left
        have hcd0 : c = 0 ∧ d = 0 := by
          by_contra hcd
          have hpos : 0 < c ^ 2 + d ^ 2 := by
            by_cases hc : c = 0
            · have hd : d ≠ 0 := fun hd0 ↦ hcd ⟨hc, hd0⟩
              linarith [sq_pos_of_ne_zero hd, sq_nonneg c]
            · linarith [sq_pos_of_ne_zero hc, sq_nonneg d]
          exact hnot (Or.inr (Or.inl ⟨rfl, Or.inl hpos⟩))
        refine ⟨rfl, le_of_not_gt fun hb ↦
          hnot (Or.inr (Or.inl ⟨rfl, Or.inr ⟨hcd0.1, hcd0.2, hb⟩⟩)), hcd0.1, hcd0.2⟩
      · exact False.elim (hnot (Or.inl ha_pos))
    · rintro (⟨rfl, hb, rfl, rfl⟩ | ⟨ha_neg, hb⟩) h
      · rcases h with ha | ⟨_, hcd | ⟨_, _, hb_pos⟩⟩ | ⟨ha, _⟩ <;> linarith
      · rcases h with ha | ⟨ha, _⟩ | ⟨_, hb_lt⟩ <;> linarith

/-- **Asymptotic ray limit (`\eqref{Eq:202603060429PM}`)**: for `0 < a`, along any radial ray
`z(R) = (-c/(2a) + R cos θ) + i(-d/(2a) + R sin θ)` as `R → ∞`, the horosphere graph of
`hyperplaneHeight a b c d` converges to `a⁻¹ • northRayMatrix ∈ ℚ³₊ \ ℚ³₊°` rather than to the
ideal boundary. -/
theorem tendsto_horosphereGraph_hyperplaneHeight_northRay {a : ℝ} (ha : 0 < a)
    (b c d θ : ℝ) :
    Tendsto
      (fun R : ℝ ↦ horosphereGraph (hyperplaneHeight a b c d)
        (((-c / (2 * a) + R * Real.cos θ : ℝ) : ℂ) +
          Complex.I * ((-d / (2 * a) + R * Real.sin θ : ℝ) : ℂ)))
      atTop (𝓝 ((a⁻¹ : ℝ) • northRayMatrix)) := by
  let zR : ℝ → ℂ := fun R ↦
    ((-c / (2 * a) + R * Real.cos θ : ℝ) : ℂ) +
      Complex.I * ((-d / (2 * a) + R * Real.sin θ : ℝ) : ℂ)
  let K : ℝ := (4 * a * b - c ^ 2 - d ^ 2) / (4 * a)
  have ht_eq : ∀ R : ℝ, hyperplaneHeight a b c d (zR R) = a * R ^ 2 + K := by
    intro R
    rw [hyperplaneHeight_complete_square ha.ne']
    have hre : (zR R).re + c / (2 * a) = R * Real.cos θ := by
      simp only [zR, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]; ring
    have him : (zR R).im + d / (2 * a) = R * Real.sin θ := by
      simp only [zR, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re]; ring
    rw [hre, him]
    have htrig : (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 = R ^ 2 := by
      calc (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2
          = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [htrig]
  have hnorm_eq : ∀ R : ℝ, ‖zR R‖ ^ 2 =
      R ^ 2 - (c * Real.cos θ + d * Real.sin θ) / a * R + (c ^ 2 + d ^ 2) / (4 * a ^ 2) := by
    intro R
    have hre : (zR R).re = -c / (2 * a) + R * Real.cos θ := by
      simp only [zR, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]; ring
    have him : (zR R).im = -d / (2 * a) + R * Real.sin θ := by
      simp only [zR, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re]; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc (-c / (2 * a) + R * Real.cos θ) * (-c / (2 * a) + R * Real.cos θ) +
          (-d / (2 * a) + R * Real.sin θ) * (-d / (2 * a) + R * Real.sin θ)
        = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
            (c * Real.cos θ + d * Real.sin θ) / a * R + (c ^ 2 + d ^ 2) / (4 * a ^ 2) := by
          field_simp [ha.ne']; ring
      _ = R ^ 2 - (c * Real.cos θ + d * Real.sin θ) / a * R + (c ^ 2 + d ^ 2) / (4 * a ^ 2) := by
          rw [hcs, mul_one]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, northRayMatrix_zero_zero,
      northRayMatrix_zero_one, northRayMatrix_one_zero, northRayMatrix_one_one, Complex.real_smul,
      mul_one, mul_zero]
  · have hlim00 : Tendsto (fun R : ℝ ↦ (((‖zR R‖ ^ 2 / (a * R ^ 2 + K) : ℝ) : ℂ)))
        atTop (𝓝 ((a⁻¹ : ℝ) : ℂ)) := by
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hev : (fun R : ℝ ↦ ‖zR R‖ ^ 2 / (a * R ^ 2 + K)) =ᶠ[atTop]
          fun R : ℝ ↦ (1 - ((c * Real.cos θ + d * Real.sin θ) / a) * R⁻¹ +
            ((c ^ 2 + d ^ 2) / (4 * a ^ 2)) * (R⁻¹) ^ 2) / (a + K * (R⁻¹) ^ 2) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        rw [hnorm_eq R]
        have hRne : R ≠ 0 := hR.ne'
        field_simp [hRne]
      rw [tendsto_congr' hev]
      have hinv : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have hnum : Tendsto (fun R : ℝ ↦ 1 - ((c * Real.cos θ + d * Real.sin θ) / a) * R⁻¹ +
          ((c ^ 2 + d ^ 2) / (4 * a ^ 2)) * (R⁻¹) ^ 2) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)).add
          (tendsto_const_nhds.mul (hinv.pow 2))
      have hden : Tendsto (fun R : ℝ ↦ a + K * (R⁻¹) ^ 2) atTop (𝓝 a) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (hinv.pow 2))
      simpa [Pi.div_def, one_div] using hnum.div hden ha.ne'
    refine hlim00.congr' ?_
    filter_upwards with R
    change (((‖zR R‖ ^ 2 / (a * R ^ 2 + K) : ℝ) : ℂ)) =
      horosphereGraph (hyperplaneHeight a b c d) (zR R) 0 0
    rw [horosphereGraph_apply, Matrix.smul_apply, halfSpaceBase_zero_zero, ht_eq R,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_inv, div_eq_inv_mul, mul_comm]
  · have hlim01 : Tendsto (fun R : ℝ ↦ ((a * R ^ 2 + K)⁻¹ : ℝ) • zR R) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hinv : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have hdom : Tendsto (fun R : ℝ ↦
          ((|c| + |d|) / (2 * a) * R⁻¹ + 2 * R⁻¹) / (a + K * (R⁻¹) ^ 2)) atTop (𝓝 0) := by
        have hnum : Tendsto (fun R : ℝ ↦ (|c| + |d|) / (2 * a) * R⁻¹ + 2 * R⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul hinv).add (tendsto_const_nhds.mul hinv)
        have hden : Tendsto (fun R : ℝ ↦ a + K * (R⁻¹) ^ 2) atTop (𝓝 a) := by
          simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (hinv.pow 2))
        simpa [Pi.div_def, zero_div] using hnum.div hden ha.ne'
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_gt_atTop (max 1 (Real.sqrt ((|K| + 1) / a)))] with R hR
      have hR1 : 1 < R := lt_of_le_of_lt (le_max_left _ _) hR
      have hR_pos : 0 < R := by linarith
      have hRne : R ≠ 0 := hR_pos.ne'
      have hRsq_gt : (|K| + 1) / a < R ^ 2 := by
        have hgt : Real.sqrt ((|K| + 1) / a) < R := lt_of_le_of_lt (le_max_right _ _) hR
        have h1 : Real.sqrt ((|K| + 1) / a) ^ 2 = (|K| + 1) / a :=
          Real.sq_sqrt (div_nonneg (by positivity) ha.le)
        nlinarith [Real.sqrt_nonneg ((|K| + 1) / a)]
      have hden_pos : 0 < a * R ^ 2 + K := by
        have h1 : |K| + 1 < R ^ 2 * a := (div_lt_iff₀ ha).mp hRsq_gt
        linarith [neg_abs_le K]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
      have h2a_pos : 0 < 2 * a := by linarith
      have hzR_bound : ‖zR R‖ ≤ (|c| + |d|) / (2 * a) + 2 * R := by
        have h1 : ‖zR R‖ ≤
            |(-c / (2 * a) + R * Real.cos θ)| + |(-d / (2 * a) + R * Real.sin θ)| := by
          have htri := norm_add_le (((-c / (2 * a) + R * Real.cos θ : ℝ) : ℂ))
            (Complex.I * ((-d / (2 * a) + R * Real.sin θ : ℝ) : ℂ))
          simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs] at htri
          exact htri
        have hc_b : |-c / (2 * a) + R * Real.cos θ| ≤ |c| / (2 * a) + R := by
          calc |-c / (2 * a) + R * Real.cos θ|
              ≤ |-c / (2 * a)| + |R * Real.cos θ| := abs_add_le _ _
            _ = |c| / (2 * a) + R * |Real.cos θ| := by
                rw [abs_div, abs_neg, abs_of_pos h2a_pos, abs_mul, abs_of_pos hR_pos]
            _ ≤ |c| / (2 * a) + R * 1 := by
                gcongr; exact Real.abs_cos_le_one θ
            _ = |c| / (2 * a) + R := by ring
        have hd_b : |-d / (2 * a) + R * Real.sin θ| ≤ |d| / (2 * a) + R := by
          calc |-d / (2 * a) + R * Real.sin θ|
              ≤ |-d / (2 * a)| + |R * Real.sin θ| := abs_add_le _ _
            _ = |d| / (2 * a) + R * |Real.sin θ| := by
                rw [abs_div, abs_neg, abs_of_pos h2a_pos, abs_mul, abs_of_pos hR_pos]
            _ ≤ |d| / (2 * a) + R * 1 := by
                gcongr; exact Real.abs_sin_le_one θ
            _ = |d| / (2 * a) + R := by ring
        linarith [show |c| / (2 * a) + |d| / (2 * a) = (|c| + |d|) / (2 * a) by ring]
      have hdiv_le : (a * R ^ 2 + K)⁻¹ * ‖zR R‖ ≤
          ((|c| + |d|) / (2 * a) * R + 2 * R) / (a * R ^ 2 + K) := by
        rw [div_eq_inv_mul]
        gcongr
        have hnn : 0 ≤ (|c| + |d|) / (2 * a) := div_nonneg (by positivity) h2a_pos.le
        nlinarith [hzR_bound]
      have hrew : ((|c| + |d|) / (2 * a) * R + 2 * R) / (a * R ^ 2 + K) =
          ((|c| + |d|) / (2 * a) * R⁻¹ + 2 * R⁻¹) / (a + K * (R⁻¹) ^ 2) := by
        field_simp [hRne]
      exact hdiv_le.trans_eq hrew
    refine hlim01.congr' ?_
    filter_upwards with R
    change ((a * R ^ 2 + K)⁻¹ : ℝ) • zR R =
      horosphereGraph (hyperplaneHeight a b c d) (zR R) 0 1
    rw [horosphereGraph_apply, Matrix.smul_apply, halfSpaceBase_zero_one, ht_eq R]
  · have hlim10 : Tendsto (fun R : ℝ ↦ ((a * R ^ 2 + K)⁻¹ : ℝ) • star (zR R)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hinv : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have hdom : Tendsto (fun R : ℝ ↦
          ((|c| + |d|) / (2 * a) * R⁻¹ + 2 * R⁻¹) / (a + K * (R⁻¹) ^ 2)) atTop (𝓝 0) := by
        have hnum : Tendsto (fun R : ℝ ↦ (|c| + |d|) / (2 * a) * R⁻¹ + 2 * R⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul hinv).add (tendsto_const_nhds.mul hinv)
        have hden : Tendsto (fun R : ℝ ↦ a + K * (R⁻¹) ^ 2) atTop (𝓝 a) := by
          simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (hinv.pow 2))
        simpa [Pi.div_def, zero_div] using hnum.div hden ha.ne'
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_gt_atTop (max 1 (Real.sqrt ((|K| + 1) / a)))] with R hR
      have hR1 : 1 < R := lt_of_le_of_lt (le_max_left _ _) hR
      have hR_pos : 0 < R := by linarith
      have hRne : R ≠ 0 := hR_pos.ne'
      have hRsq_gt : (|K| + 1) / a < R ^ 2 := by
        have hgt : Real.sqrt ((|K| + 1) / a) < R := lt_of_le_of_lt (le_max_right _ _) hR
        have h1 : Real.sqrt ((|K| + 1) / a) ^ 2 = (|K| + 1) / a :=
          Real.sq_sqrt (div_nonneg (by positivity) ha.le)
        nlinarith [Real.sqrt_nonneg ((|K| + 1) / a)]
      have hden_pos : 0 < a * R ^ 2 + K := by
        have h1 : |K| + 1 < R ^ 2 * a := (div_lt_iff₀ ha).mp hRsq_gt
        linarith [neg_abs_le K]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le), norm_star]
      have h2a_pos : 0 < 2 * a := by linarith
      have hzR_bound : ‖zR R‖ ≤ (|c| + |d|) / (2 * a) + 2 * R := by
        have h1 : ‖zR R‖ ≤
            |(-c / (2 * a) + R * Real.cos θ)| + |(-d / (2 * a) + R * Real.sin θ)| := by
          have htri := norm_add_le (((-c / (2 * a) + R * Real.cos θ : ℝ) : ℂ))
            (Complex.I * ((-d / (2 * a) + R * Real.sin θ : ℝ) : ℂ))
          simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs] at htri
          exact htri
        have hc_b : |-c / (2 * a) + R * Real.cos θ| ≤ |c| / (2 * a) + R := by
          calc |-c / (2 * a) + R * Real.cos θ|
              ≤ |-c / (2 * a)| + |R * Real.cos θ| := abs_add_le _ _
            _ = |c| / (2 * a) + R * |Real.cos θ| := by
                rw [abs_div, abs_neg, abs_of_pos h2a_pos, abs_mul, abs_of_pos hR_pos]
            _ ≤ |c| / (2 * a) + R * 1 := by
                gcongr; exact Real.abs_cos_le_one θ
            _ = |c| / (2 * a) + R := by ring
        have hd_b : |-d / (2 * a) + R * Real.sin θ| ≤ |d| / (2 * a) + R := by
          calc |-d / (2 * a) + R * Real.sin θ|
              ≤ |-d / (2 * a)| + |R * Real.sin θ| := abs_add_le _ _
            _ = |d| / (2 * a) + R * |Real.sin θ| := by
                rw [abs_div, abs_neg, abs_of_pos h2a_pos, abs_mul, abs_of_pos hR_pos]
            _ ≤ |d| / (2 * a) + R * 1 := by
                gcongr; exact Real.abs_sin_le_one θ
            _ = |d| / (2 * a) + R := by ring
        linarith [show |c| / (2 * a) + |d| / (2 * a) = (|c| + |d|) / (2 * a) by ring]
      have hdiv_le : (a * R ^ 2 + K)⁻¹ * ‖zR R‖ ≤
          ((|c| + |d|) / (2 * a) * R + 2 * R) / (a * R ^ 2 + K) := by
        rw [div_eq_inv_mul]
        gcongr
        have hnn : 0 ≤ (|c| + |d|) / (2 * a) := div_nonneg (by positivity) h2a_pos.le
        nlinarith [hzR_bound]
      have hrew : ((|c| + |d|) / (2 * a) * R + 2 * R) / (a * R ^ 2 + K) =
          ((|c| + |d|) / (2 * a) * R⁻¹ + 2 * R⁻¹) / (a + K * (R⁻¹) ^ 2) := by
        field_simp [hRne]
      exact hdiv_le.trans_eq hrew
    refine hlim10.congr' ?_
    filter_upwards with R
    change ((a * R ^ 2 + K)⁻¹ : ℝ) • star (zR R) =
      horosphereGraph (hyperplaneHeight a b c d) (zR R) 1 0
    rw [horosphereGraph_apply, Matrix.smul_apply, halfSpaceBase_one_zero, ht_eq R]
  · have hlim11 : Tendsto (fun R : ℝ ↦ (((1 / (a * R ^ 2 + K) : ℝ) : ℂ))) atTop (𝓝 0) := by
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hev : (fun R : ℝ ↦ 1 / (a * R ^ 2 + K)) =ᶠ[atTop]
          fun R : ℝ ↦ (R⁻¹) ^ 2 / (a + K * (R⁻¹) ^ 2) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have hRne : R ≠ 0 := hR.ne'
        field_simp [hRne]
      rw [tendsto_congr' hev]
      have hinv : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      simpa [Pi.div_def, zero_pow two_ne_zero, zero_div] using
        (hinv.pow 2).div (tendsto_const_nhds.add (tendsto_const_nhds.mul (hinv.pow 2)))
          (by simpa using ha.ne')
    refine hlim11.congr' ?_
    filter_upwards with R
    change (((1 / (a * R ^ 2 + K) : ℝ) : ℂ)) =
      horosphereGraph (hyperplaneHeight a b c d) (zR R) 1 1
    rw [horosphereGraph_apply, Matrix.smul_apply, halfSpaceBase_one_one, ht_eq R,
      Complex.real_smul, mul_one, one_div, Complex.ofReal_inv]

/-- **Counterexample to the literal `(R cos θ, R cos θ)` ray in
`BernsteinTypeTheoremsInLightCone.tex` line 514**: for `a = b = 1`, `c = d = 0`, and `θ = π / 2`,
the literal curve `R ↦ Φ(X(-c/(2a) + R cos θ, -d/(2a) + R cos θ))` is constant at
`halfSpaceBase 0 = diag(0, 1)` and does not converge to `1⁻¹ • northRayMatrix = diag(1, 0)`. -/
theorem not_tendsto_horosphereGraph_literal_cos_cos_pi_div_two :
    ¬ Tendsto
      (fun R : ℝ ↦ horosphereGraph (hyperplaneHeight 1 1 0 0)
        (((-0 / (2 * 1) + R * Real.cos (Real.pi / 2) : ℝ) : ℂ) +
          Complex.I * ((-0 / (2 * 1) + R * Real.cos (Real.pi / 2) : ℝ) : ℂ)))
      atTop (𝓝 (((1 : ℝ)⁻¹ : ℝ) • northRayMatrix)) := by
  intro hlim
  have hconst : (fun R : ℝ ↦ horosphereGraph (hyperplaneHeight 1 1 0 0)
      (((-0 / (2 * 1) + R * Real.cos (Real.pi / 2) : ℝ) : ℂ) +
        Complex.I * ((-0 / (2 * 1) + R * Real.cos (Real.pi / 2) : ℝ) : ℂ))) =
      fun _ ↦ halfSpaceBase 0 := by
    ext R i j
    simp [Real.cos_pi_div_two, horosphereGraph_apply, hyperplaneHeight_def]
  rw [hconst, inv_one, one_smul] at hlim
  have heq : halfSpaceBase 0 = northRayMatrix :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  have h00 := congrFun (congrFun heq 0) 0
  simp [halfSpaceBase_zero_zero, northRayMatrix_zero_zero] at h00

/-- **Mean curvature of a hyperplane graph (`\eqref{Eq:202506190735AM}`)**: wherever
`0 < hyperplaneHeight a b c d z`, the horosphere graph of `τ = hyperplaneHeight a b c d` has
constant mean curvature `H = (-4ab + c² + d²) / 2 = ⟨n, n⟩ / 2`. -/
theorem meanCurvature_hyperplaneHeight (a b c d : ℝ) {z : ℂ}
    (hz : 0 < hyperplaneHeight a b c d z) :
    meanCurvature (horosphereGraph (hyperplaneHeight a b c d))
        (graphGaussMap (hyperplaneHeight a b c d))
        (fun w ↦ -Real.log (hyperplaneHeight a b c d w)) z =
      (-4 * a * b + c ^ 2 + d ^ 2) / 2 := by
  let τ := hyperplaneHeight a b c d
  have hτ_eq : τ = fun w : ℂ ↦ a * (w.re ^ 2 + w.im ^ 2) + b + c * w.re + d * w.im := by
    ext w
    simp only [τ, hyperplaneHeight_def, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hτcd : ContDiff ℝ 2 τ := (contDiff_hyperplaneHeight a b c d).of_le le_top
  have hτcd3 : ContDiff ℝ 3 τ := (contDiff_hyperplaneHeight a b c d).of_le le_top
  have hopen : IsOpen { w : ℂ | 0 < τ w } :=
    isOpen_lt continuous_const hτcd.continuous
  have hτ_on : IsHorosphereGraphOn τ { w : ℂ | 0 < τ w } :=
    isHorosphereGraphOn_iff.mpr ⟨hopen, hτcd.contDiffOn, fun _ hw ↦ hw⟩
  rw [meanCurvature_horosphereGraph hτ_on hτcd3.contDiffOn hz]
  have hf1 : fderiv ℝ τ = fun w : ℂ ↦
      (2 * a * w.re + c) • Complex.reCLM + (2 * a * w.im + d) • Complex.imCLM := by
    ext w v
    have hd : HasFDerivAt τ ((2 * a * w.re + c) • Complex.reCLM +
        (2 * a * w.im + d) • Complex.imCLM) w := by
      rw [hτ_eq]
      have hre : HasFDerivAt (fun y : ℂ ↦ y.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
      have him : HasFDerivAt (fun y : ℂ ↦ y.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
      have h1 := ((((hre.pow 2).add (him.pow 2)).const_mul a).add (hasFDerivAt_const b w)).add
        (hre.const_mul c) |>.add (him.const_mul d)
      convert h1 using 1
      ext u; simp; ring
    rw [hd.fderiv]
  have hf2 : fderiv ℝ (fderiv ℝ τ) z =
      (2 * a) • (Complex.reCLM.smulRight Complex.reCLM +
        Complex.imCLM.smulRight Complex.imCLM) := by
    have hd : HasFDerivAt (fderiv ℝ τ)
        ((2 * a) • (Complex.reCLM.smulRight Complex.reCLM +
          Complex.imCLM.smulRight Complex.imCLM)) z := by
      rw [hf1]
      have hre : HasFDerivAt (fun y : ℂ ↦ 2 * a * y.re + c) ((2 * a) • Complex.reCLM) z := by
        simpa [smul_smul] using (Complex.reCLM.hasFDerivAt.const_mul (2 * a)).add_const c
      have him : HasFDerivAt (fun y : ℂ ↦ 2 * a * y.im + d) ((2 * a) • Complex.imCLM) z := by
        simpa [smul_smul] using (Complex.imCLM.hasFDerivAt.const_mul (2 * a)).add_const d
      convert (hre.smul_const Complex.reCLM).add (him.smul_const Complex.imCLM) using 1
      ext u v; simp; ring
    exact hd.fderiv
  have hu : fderiv ℝ τ z 1 = 2 * a * z.re + c := by rw [hf1]; simp
  have hv : fderiv ℝ τ z Complex.I = 2 * a * z.im + d := by rw [hf1]; simp
  have huu : fderiv ℝ (fderiv ℝ τ) z 1 1 = 2 * a := by rw [hf2]; simp
  have hvv : fderiv ℝ (fderiv ℝ τ) z Complex.I Complex.I = 2 * a := by rw [hf2]; simp
  have hτzzb : realDerivZZbar τ z = a := by
    rw [realDerivZZbar_eq_sndFDeriv hτcd.contDiffAt, huu, hvv]; ring
  rw [realDerivZZbar_log hz hτcd.contDiffAt]
  have hgrad : ‖realDerivZ τ z‖ ^ 2 = ((2 * a * z.re + c) ^ 2 + (2 * a * z.im + d) ^ 2) / 4 := by
    rw [realDerivZ_eq_fderiv, hu, hv, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero,
      Complex.div_ofNat_im, Complex.sub_im, Complex.mul_im, one_mul, zero_sub]
    ring
  rw [hτzzb, hgrad]
  have hτne : τ z ≠ 0 := hz.ne'
  have hτ_val : hyperplaneHeight a b c d z =
      a * (z.re ^ 2 + z.im ^ 2) + b + c * z.re + d * z.im := congrFun hτ_eq z
  dsimp only [τ] at hτne ⊢
  field_simp [hτne]
  rw [hτ_val]; ring

/-- **Lemma 3.6**: A connected totally umbilic conformal spacelike surface `X` in `ℚ³₊` has
constant mean curvature `H₀` with `H₀ = 0`, `H₀ < 0`, or `0 < H₀` if and only if its image
lies in a lightlike hyperplane (horosphere), spacelike hyperplane (sphere), or timelike
hyperplane (hypersphere), respectively. -/
theorem totallyUmbilic_cmc_sign_iff {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hG : IsLightlikeGaussMapOn X G U) (hGcd : ContDiffOn ℝ 2 G U)
    (hUconn : IsPreconnected U) (hUne : U.Nonempty) (humb : IsTotallyUmbilicOn X G U) :
    (∃ H₀ : ℝ, IsCMCSurfaceOn X G ω H₀ U ∧
      (H₀ = 0 ↔ ∃ n k, n.IsHermitian ∧ n ≠ 0 ∧ hermInner n n = 0 ∧ k ≠ 0 ∧
        ∀ z ∈ U, X z ∈ lorentzHyperplane n k) ∧
      (H₀ < 0 ↔ ∃ n k, n.IsHermitian ∧ hermInner n n < 0 ∧ k ≠ 0 ∧
        ∀ z ∈ U, X z ∈ lorentzHyperplane n k) ∧
      (0 < H₀ ↔ ∃ n k, n.IsHermitian ∧ 0 < hermInner n n ∧ k ≠ 0 ∧
        ∀ z ∈ U, X z ∈ lorentzHyperplane n k)) := by
  obtain ⟨H₀, hH₀, hcases⟩ := totallyUmbilic_classification hX hG hGcd hUconn hUne humb
  have hH_hyp : ∀ {n : Matrix (Fin 2) (Fin 2) ℂ} {k : ℝ},
      n.IsHermitian → k ≠ 0 → (∀ z ∈ U, X z ∈ lorentzHyperplane n k) →
      H₀ = hermInner n n / (2 * k ^ 2) := by
    intro n k hnH hk hmem
    obtain ⟨z, hz⟩ := hUne
    have hXd : DifferentiableAt ℝ X z :=
      (hX.2.1.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hz)
    have hDz_diff : DifferentiableAt ℝ (derivZ X) z := by
      have hXcd2 : ContDiffAt ℝ 2 X z :=
        (hX.2.1.contDiffAt (hX.1.mem_nhds hz)).of_le (by norm_num)
      have h1 : DifferentiableAt ℝ (fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ X w 1 -
          Complex.I • fderiv ℝ X w Complex.I)) z := by
        have hf := (hXcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        exact ((hf.clm_apply (differentiableAt_const 1)).sub
          ((hf.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
          (2 : ℂ)⁻¹
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ derivZ_eq_fderiv X w)
    have hXn_ev : (fun w ↦ hermInnerC (X w) n) =ᶠ[𝓝 z] fun _ ↦ (k : ℂ) :=
      Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦ by
        dsimp only
        rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1 hnH,
          (mem_lorentzHyperplane_iff.mp (hmem w hw)).2]
    have hXzn_ev : (fun w ↦ hermInnerC (derivZ X w) n) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hX.1.mem_nhds hz] with w hw
      have hwd : DifferentiableAt ℝ X w :=
        (hX.2.1.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hw)
      have hev_w : (fun y ↦ hermInnerC (X y) n) =ᶠ[𝓝 w] fun _ ↦ (k : ℂ) :=
        Filter.Eventually.mono (hX.1.mem_nhds hw) fun y hy ↦ by
          dsimp only
          rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1 hnH,
            (mem_lorentzHyperplane_iff.mp (hmem y hy)).2]
      have hd := derivZ_hermInnerC hwd (differentiableAt_const n)
      rw [Filter.EventuallyEq.derivZ_eq hev_w, derivZ_const, derivZ_const,
        hermInnerC_zero_right, add_zero] at hd
      exact hd.symm
    have hXzzbn : hermInnerC (derivZZbar X z) n = 0 := by
      have hd := derivZbar_hermInnerC hDz_diff (differentiableAt_const n)
      rw [Filter.EventuallyEq.derivZbar_eq hXzn_ev, derivZbar_const, derivZbar_const,
        hermInnerC_zero_right, add_zero] at hd
      exact hd.symm
    have hXzn : hermInnerC n (derivZ X z) = 0 := by
      rw [hermInnerC_comm]; exact hXzn_ev.self_of_nhds
    have hXzbn : hermInnerC n (derivZbar X z) = 0 := by
      have hstar_eq : (fun w ↦ star (X w)) =ᶠ[𝓝 z] X :=
        Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦
          (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1.eq
      have hcomp : HasFDerivAt (fun w ↦ star (X w))
          ((starL ℝ).toContinuousLinearMap.comp (fderiv ℝ X z)) z :=
        (starL ℝ).hasFDerivAt.comp z hXd.hasFDerivAt
      have hfd : fderiv ℝ X z =
          (starL ℝ).toContinuousLinearMap.comp (fderiv ℝ X z) :=
        hstar_eq.fderiv_eq.symm.trans hcomp.fderiv
      have huH : (partialU X z).IsHermitian := by
        rw [partialU_def]
        exact Matrix.isHermitian_iff_isSelfAdjoint.mpr
          (congrArg (fun L : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ ↦ L 1) hfd).symm
      have hvH : (partialV X z).IsHermitian := by
        rw [partialV_def]
        exact Matrix.isHermitian_iff_isSelfAdjoint.mpr
          (congrArg (fun L : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ ↦ L Complex.I) hfd).symm
      have hreal : hermInnerC n (derivZbar X z) = star (hermInnerC n (derivZ X z)) := by
        rw [derivZbar_eq_partialU_add_partialV, derivZ_eq_partialU_sub_partialV,
          hermInnerC_smul_right, hermInnerC_add_right, hermInnerC_smul_right,
          hermInnerC_smul_right, hermInnerC_sub_right, hermInnerC_smul_right,
          hermInnerC_of_isHermitian hnH huH, hermInnerC_of_isHermitian hnH hvH]
        simp
      rw [hreal, hXzn, star_zero]
    have hXn : hermInnerC n (X z) = (k : ℂ) := by
      rw [hermInnerC_comm]; exact hXn_ev.self_of_nhds
    have hexp := hermInnerC_frame_expansion hX hG hz n
    rw [hXn, hXzn, hXzbn] at hexp
    simp only [mul_zero, zero_smul, add_zero] at hexp
    have hnn : hermInnerC n n = ((hermInner n n : ℝ) : ℂ) :=
      hermInnerC_of_isHermitian hnH hnH
    have hXX : hermInnerC (X z) (X z) = 0 := by
      rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1
        (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1,
        (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).2.1, Complex.ofReal_zero]
    have hGG : hermInnerC (G z) (G z) = 0 := by
      rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG z hz).1).1
        (mem_lightConeNeg_iff.mp (hG z hz).1).1,
        (mem_lightConeNeg_iff.mp (hG z hz).1).2.1, Complex.ofReal_zero]
    have hXG : hermInnerC (X z) (G z) = 1 := by
      rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1
        (mem_lightConeNeg_iff.mp (hG z hz).1).1, hermInner_comm,
        (hG z hz).2.2.2, Complex.ofReal_one]
    have hnn_calc : ((hermInner n n : ℝ) : ℂ) = 2 * (k : ℂ) * hermInnerC n (G z) := by
      calc ((hermInner n n : ℝ) : ℂ) = hermInnerC n n := hnn.symm
        _ = hermInnerC (hermInnerC n (G z) • X z + (k : ℂ) • G z)
              (hermInnerC n (G z) • X z + (k : ℂ) • G z) := by rw [← hexp]
        _ = 2 * (k : ℂ) * hermInnerC n (G z) := by
              rw [hermInnerC_add_left, hermInnerC_add_right, hermInnerC_add_right,
                hermInnerC_smul_left, hermInnerC_smul_right,
                hermInnerC_smul_left, hermInnerC_smul_right, hermInnerC_smul_left,
                hermInnerC_smul_right, hermInnerC_smul_left, hermInnerC_smul_right,
                hXX, hGG, hXG, hermInnerC_comm (G z) (X z), hXG]
              ring
    have hXzn_val : hermInnerC (X z) n = (k : ℂ) := hXn_ev.self_of_nhds
    rw [gaussWeingarten_ZZbar hX hG hz, hermInnerC_sub_left, hermInnerC_smul_left,
      hermInnerC_smul_left, hXzn_val, hermInnerC_comm (G z) n] at hXzzbn
    have hexp_ne : ((Real.exp (2 * ω z) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hrel : ((meanCurvature X G ω z : ℝ) : ℂ) * (k : ℂ) = hermInnerC n (G z) := by
      have h1 : (((meanCurvature X G ω z / 2 * Real.exp (2 * ω z) : ℝ) : ℂ) * (k : ℂ) -
          ((Real.exp (2 * ω z) / 2 : ℝ) : ℂ) * hermInnerC n (G z)) = 0 := hXzzbn
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] at h1
      have h2 : ((Real.exp (2 * ω z) : ℝ) : ℂ) / 2 *
          (((meanCurvature X G ω z : ℝ) : ℂ) * (k : ℂ) - hermInnerC n (G z)) = 0 := by
        linear_combination h1
      rcases mul_eq_zero.mp h2 with hzero | hdiff
      · exfalso; exact hexp_ne (div_eq_zero_iff.mp hzero |>.resolve_right two_ne_zero)
      · exact sub_eq_zero.mp hdiff
    have hfinal : ((hermInner n n : ℝ) : ℂ) =
        ((meanCurvature X G ω z : ℝ) : ℂ) * (2 * (k : ℂ) ^ 2) := by
      rw [hnn_calc, ← hrel]; ring
    have hreal_final : hermInner n n = meanCurvature X G ω z * (2 * k ^ 2) := by
      exact_mod_cast hfinal
    rw [hH₀ z hz] at hreal_final
    rw [hreal_final]
    have h2k2 : 2 * k ^ 2 ≠ 0 := by positivity
    field_simp [h2k2]
  refine ⟨H₀, hH₀, ?_, ?_, ?_⟩
  · constructor
    · rintro rfl
      rcases hcases with ⟨_, G₀, hG₀, hmem⟩ | ⟨hneg, _⟩ | ⟨hpos, _⟩
      · refine ⟨G₀, 1, (mem_lightConeNeg_iff.mp hG₀).1, ?_,
          (mem_lightConeNeg_iff.mp hG₀).2.1, one_ne_zero, hmem⟩
        intro h0
        have htr := (mem_lightConeNeg_iff.mp hG₀).2.2
        rw [h0] at htr; simp at htr
      · linarith
      · linarith
    · rintro ⟨n, k, hnH, _, hnn, hk, hmem⟩
      rw [hH_hyp hnH hk hmem, hnn, zero_div]
  · constructor
    · intro hneg
      rcases hcases with ⟨rfl, _⟩ | ⟨_, d, hdH, hdd, hmem⟩ | ⟨hpos, _⟩
      · linarith
      · refine ⟨d, 1 / H₀, hdH, hdd, one_div_ne_zero hneg.ne, fun z hz ↦ ?_⟩
        rw [mem_lorentzHyperplane_iff]
        refine ⟨(mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1, ?_⟩
        exact (mem_lorentzHyperplane_iff.mp (hmem z hz)).2
      · linarith
    · rintro ⟨n, k, hnH, hnn, hk, hmem⟩
      rw [hH_hyp hnH hk hmem]
      exact div_neg_of_neg_of_pos hnn (by positivity)
  · constructor
    · intro hpos
      rcases hcases with ⟨rfl, _⟩ | ⟨hneg, _⟩ | ⟨_, d, hdH, hdd, hmem⟩
      · linarith
      · linarith
      · refine ⟨d, 1 / H₀, hdH, hdd, one_div_ne_zero hpos.ne', fun z hz ↦ ?_⟩
        rw [mem_lorentzHyperplane_iff]
        refine ⟨(mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1, ?_⟩
        exact (mem_lorentzHyperplane_iff.mp (hmem z hz)).2
    · rintro ⟨n, k, hnH, hnn, hk, hmem⟩
      rw [hH_hyp hnH hk hmem]
      exact div_pos hnn (by positivity)

/-- **Corollary 3.7 (`\label{lemma:converse}`)**: Every entire and totally umbilic horosphere
graph in `ℚ³₊` has non-positive constant mean curvature `H ≤ 0`. -/
theorem entire_totallyUmbilic_meanCurvature_nonpos {τ : ℂ → ℝ}
    (hτ : IsEntireHorosphereGraph τ) (hτ3 : ContDiff ℝ 3 τ)
    (humb : IsTotallyUmbilicOn (horosphereGraph τ) (graphGaussMap τ) Set.univ) :
    ∃ H₀ : ℝ, IsCMCSurfaceOn (horosphereGraph τ) (graphGaussMap τ)
      (fun z ↦ -Real.log (τ z)) H₀ Set.univ ∧ H₀ ≤ 0 := by
  obtain ⟨hτcd2, hτpos⟩ := isEntireHorosphereGraph_iff.mp hτ
  have hτ_on : IsHorosphereGraphOn τ Set.univ := isEntireHorosphereGraph_iff_univ.mp hτ
  obtain ⟨hUo, _, hτpos_on⟩ := isHorosphereGraphOn_iff.mp hτ_on
  have hconf := isConformalLightConeImmersionOn_horosphereGraph hUo hτ3.contDiffOn hτpos_on
  have hG := isLightlikeGaussMapOn_graphGaussMap hτ_on
  have hGcd : ContDiffOn ℝ 2 (graphGaussMap τ) Set.univ := by
    have hf : ContDiff ℝ 2 (fderiv ℝ τ) := hτ3.fderiv_right (m := 2) (by norm_num)
    have hDz_cd2 : ContDiff ℝ 2 (realDerivZ τ) := by
      rw [funext (realDerivZ_eq_fderiv τ)]
      exact ((ofRealCLM.contDiff.comp (hf.clm_apply contDiff_const)).sub
        (contDiff_const.mul
          (ofRealCLM.contDiff.comp (hf.clm_apply contDiff_const)))).div_const 2
    have hDzb_cd2 : ContDiff ℝ 2 (realDerivZbar τ) := by
      rw [funext (realDerivZbar_eq_fderiv τ)]
      exact ((ofRealCLM.contDiff.comp (hf.clm_apply contDiff_const)).add
        (contDiff_const.mul
          (ofRealCLM.contDiff.comp (hf.clm_apply contDiff_const)))).div_const 2
    have hnsq : ContDiff ℝ 2 (fun w : ℂ ↦ ‖realDerivZ τ w‖ ^ 2) := by
      have heq : (fun w : ℂ ↦ ‖realDerivZ τ w‖ ^ 2) =
          fun w ↦ (realDerivZ τ w).re ^ 2 + (realDerivZ τ w).im ^ 2 := by
        ext w; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [heq]
      exact ((Complex.reCLM.contDiff.comp hDz_cd2).pow 2).add
        ((Complex.imCLM.contDiff.comp hDz_cd2).pow 2)
    have hznorm : ContDiff ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) := by
      have heq : (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w ↦ w.re ^ 2 + w.im ^ 2 := by
        ext w; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [heq]
      exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
    have hdiv : ContDiff ℝ 2 (fun w : ℂ ↦ -2 * ‖realDerivZ τ w‖ ^ 2 / τ w) :=
      (contDiff_const.mul hnsq).div hτcd2 fun w ↦ (hτpos w).ne'
    have h01 : ContDiff ℝ 2 (fun w : ℂ ↦
        2 * realDerivZbar τ w + ((-2 * ‖realDerivZ τ w‖ ^ 2 / τ w : ℝ) : ℂ) * w) :=
      (contDiff_const.mul hDzb_cd2).add ((ofRealCLM.contDiff.comp hdiv).mul contDiff_id)
    rw [contDiffOn_univ]
    change ContDiff ℝ 2 (fun w i j ↦ graphGaussMap τ w i j)
    rw [contDiff_pi]; intro i
    rw [contDiff_pi]; intro j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta]
      have heq00 : (fun w ↦ graphGaussMap τ w 0 0) = fun w ↦
          ofRealCLM (-2 * τ w + (-2 * ‖realDerivZ τ w‖ ^ 2 / τ w) * ‖w‖ ^ 2 +
            4 * Complex.reCLM (realDerivZ τ w * w)) := by
        ext w; simp [graphGaussMap_zero_zero]
      rw [heq00]
      exact ofRealCLM.contDiff.comp ((((contDiff_const.mul hτcd2).add (hdiv.mul hznorm)).add
        (contDiff_const.mul (Complex.reCLM.contDiff.comp (hDz_cd2.mul contDiff_id)))))
    · simp only [Fin.zero_eta, Fin.mk_one]
      have heq01 : (fun w ↦ graphGaussMap τ w 0 1) = fun w ↦
          2 * realDerivZbar τ w + ((-2 * ‖realDerivZ τ w‖ ^ 2 / τ w : ℝ) : ℂ) * w :=
        funext (graphGaussMap_zero_one τ)
      rw [heq01]; exact h01
    · simp only [Fin.zero_eta, Fin.mk_one]
      have heq10 : (fun w ↦ graphGaussMap τ w 1 0) = fun w ↦
          conjCLE (2 * realDerivZbar τ w + ((-2 * ‖realDerivZ τ w‖ ^ 2 / τ w : ℝ) : ℂ) * w) :=
        funext (graphGaussMap_one_zero τ)
      rw [heq10]; exact conjCLE.contDiff.comp h01
    · simp only [Fin.mk_one]
      have heq11 : (fun w ↦ graphGaussMap τ w 1 1) = fun w ↦
          ofRealCLM (-2 * ‖realDerivZ τ w‖ ^ 2 / τ w) :=
        funext (graphGaussMap_one_one τ)
      rw [heq11]; exact ofRealCLM.contDiff.comp hdiv
  obtain ⟨H₀, hH₀, _, _, hpos_iff⟩ :=
    totallyUmbilic_cmc_sign_iff hconf hG hGcd isPreconnected_univ Set.univ_nonempty humb
  refine ⟨H₀, hH₀, ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨n, k, hnH, hnn, hk, hmem⟩ := hpos_iff.mp hgt
  let n₁ : Matrix (Fin 2) (Fin 2) ℂ := k⁻¹ • n
  have hn₁H : n₁.IsHermitian := hnH.smul (IsSelfAdjoint.all _)
  have hn₁_nn : 0 < hermInner n₁ n₁ := by
    rw [hermInner_smul_left, hermInner_smul_right, ← mul_assoc, ← sq]
    exact mul_pos (sq_pos_of_ne_zero (inv_ne_zero hk)) hnn
  let c := hermCoords n₁
  have hn₁_eq : n₁ = hyperplaneNormal (-(c 0 - c 3) / 2) (-(c 0 + c 3) / 2) (c 1) (c 2) := by
    rw [← hermMatrix_hermCoords hn₁H, hyperplaneNormal_def]
    congr 1; ext i; fin_cases i <;> simp [c] <;> ring
  set a : ℝ := -(c 0 - c 3) / 2
  set b : ℝ := -(c 0 + c 3) / 2
  have hτ_eq : τ = hyperplaneHeight a b (c 1) (c 2) := by
    ext z
    obtain ⟨hH_z, hinner_z⟩ := mem_lorentzHyperplane_iff.mp (hmem z (Set.mem_univ z))
    have hmem1 : horosphereGraph τ z ∈ lorentzHyperplane n₁ 1 := by
      rw [mem_lorentzHyperplane_iff]
      refine ⟨hH_z, ?_⟩
      rw [hermInner_smul_right, hinner_z, inv_mul_cancel₀ hk]
    rw [hn₁_eq, horosphereGraph_def] at hmem1
    exact (halfSpaceMapC_mem_lorentzHyperplane_iff (hτpos z) z).mp hmem1
  have hent := (isEntireHorosphereGraph_hyperplaneHeight_iff a b (c 1) (c 2)).mp (hτ_eq ▸ hτ)
  rw [hn₁_eq, hermInner_hyperplaneNormal_self] at hn₁_nn
  rcases hent with ⟨ha_pos, hb⟩ | ⟨ha0, _, hc1, hc2⟩
  · have h1 : c 1 ^ 2 + c 2 ^ 2 < b * (4 * a) := (div_lt_iff₀ (by linarith)).mp hb
    linarith
  · rw [ha0, hc1, hc2] at hn₁_nn; simp at hn₁_nn

end HyperplaneGraphs

end Papers.arxiv_2603_17727
