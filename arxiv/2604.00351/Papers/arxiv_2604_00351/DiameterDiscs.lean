module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matvey Smirnov, "Any six points on the Riemann sphere can be split into three pairs by a triple
of disjoint discs", arXiv:2604.00351 (2026-04-01), https://arxiv.org/abs/2604.00351. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_00351.Defs

/-!
# Half-Strip Comparisons and Diameter Disc Separation Criteria

Formalizes Section 4 half-strip norm/real-part comparisons, the balanced-imaginary-part rotation
lemma, the repaired diameter-disc membership criterion with its compiling counterexample, and the
three-point separation lemmas `lemInSameStrip` and `lemLargestNotInTheSameStrip`.

## Main declarations

- `Papers.arxiv_2604_00351.lemComparisonInStrip`
- `Papers.arxiv_2604_00351.erratum2_lemCriterionForDiscOOnDiameter_counterexample`
- `Papers.arxiv_2604_00351.mem_diamDisc_iff`, `Papers.arxiv_2604_00351.notMem_diamDisc_iff`
- `Papers.arxiv_2604_00351.lemEqualImagPartsInStrip`
- `Papers.arxiv_2604_00351.lemInSameStrip`
- `Papers.arxiv_2604_00351.lemLargestNotInTheSameStrip`

## Source correspondence

Formalizes Section 4 Lemmas 4.5–4.9 of `Kukumber_4.tex`
(`arXiv:2604.00351`):
- `\label{lemComparisonInStrip}` (lines 421–426): `lemComparisonInStrip`.
- `\label{lemEqualImagPartsInStrip}` (lines 429–437): `lemEqualImagPartsInStrip`.
- `\label{lemCriterionForDiscOOnDiameter}` (lines 440–448): `mem_diamDisc_iff`,
  `notMem_diamDisc_iff`.
- `\label{lemInSameStrip}` (lines 451–471): `lemInSameStrip`.
- `\label{lemLargestNotInTheSameStrip}` (lines 473–498): `lemLargestNotInTheSameStrip`.

## Formalization Notes

In Lemma 4.7 (`\label{lemCriterionForDiscOOnDiameter}`, lines 441–443), the membership condition
`0 < ((z₃ - z₁) * (conj z₃ - conj z₂)).re` is inverted (`z₃ ∉ F(z₁, z₂)` rather than
`z₃ ∈ F(z₁, z₂)`). Witnessed by `erratum2_lemCriterionForDiscOOnDiameter_counterexample` and
repaired in `mem_diamDisc_iff` and `notMem_diamDisc_iff`.
-/

public section

namespace Papers.arxiv_2604_00351

noncomputable section

open Complex Metric Set
open scoped ComplexConjugate

private theorem complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-! ### Half-Strip Comparisons and Diameter Disc Criterion -/

private theorem not_sep_of_halfStrip_lt_norm {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ halfStrip)
    (hz₂ : z₂ ∈ halfStrip) (hre : z₁.re ≤ z₂.re) (hnorm : ‖z₂‖ < ‖z₁‖) :
    dist z₁ z₂ < 2 := by
  rw [mem_halfStrip] at hz₁ hz₂
  have h1 : z₁.im ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hz₁.2
  have h2 : z₂.im ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hz₂.2
  have hns : ‖z₂‖ ^ 2 < ‖z₁‖ ^ 2 := by nlinarith [norm_nonneg z₂, norm_nonneg z₁]
  rw [complex_norm_sq_eq, complex_norm_sq_eq] at hns
  have hd : ‖z₁ - z₂‖ ^ 2 < 4 := by
    rw [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]
    have hre2 : (z₁.re - z₂.re) ^ 2 ≤ z₂.re ^ 2 - z₁.re ^ 2 := by nlinarith [hz₁.1]
    have him_prod : 0 ≤ 1 + z₁.im * z₂.im := by
      nlinarith [abs_le.mp hz₁.2, abs_le.mp hz₂.2]
    have him_bound : 2 * z₁.im * (z₁.im - z₂.im) ≤ 4 := by linarith
    nlinarith
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (z₁ - z₂)]

/-- Lemma 4.5: for two points in `halfStrip` at distance at least `2`, real parts and norms are
ordered identically. -/
theorem lemComparisonInStrip {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ halfStrip) (hz₂ : z₂ ∈ halfStrip)
    (hSep : 2 ≤ dist z₁ z₂) : z₁.re ≤ z₂.re ↔ ‖z₁‖ ≤ ‖z₂‖ := by
  constructor
  · intro hre
    by_contra hlt
    push Not at hlt
    linarith [not_sep_of_halfStrip_lt_norm hz₁ hz₂ hre hlt]
  · intro hnorm
    by_contra hlt
    push Not at hlt
    rw [mem_halfStrip] at hz₁ hz₂
    have h1 : z₁.im ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hz₁.2
    have h2 : z₂.im ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hz₂.2
    have hns : ‖z₁‖ ^ 2 ≤ ‖z₂‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
    rw [complex_norm_sq_eq, complex_norm_sq_eq] at hns
    have hdist : 4 ≤ (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 := by
      have hsq : 4 ≤ ‖z₁ - z₂‖ ^ 2 := by rw [← dist_eq_norm]; nlinarith
      rwa [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im] at hsq
    have hre2 : (z₁.re - z₂.re) ^ 2 ≤ z₁.re ^ 2 - z₂.re ^ 2 := by nlinarith [hz₂.1]
    have him_prod : 0 ≤ 1 + z₁.im * z₂.im := by
      nlinarith [abs_le.mp hz₁.2, abs_le.mp hz₂.2]
    have h4 : 4 ≤ 2 * z₂.im * (z₂.im - z₁.im) := by nlinarith
    have heq0 : 2 * (1 - z₂.im ^ 2) + 2 * (1 + z₁.im * z₂.im) = 0 := by linarith
    have hz2_sq : z₂.im ^ 2 = 1 := by linarith
    have hz12 : z₁.im * z₂.im = -1 := by linarith
    have hz1_sq : z₁.im ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hz12
      nlinarith
    have hre_sq : z₂.re ^ 2 < z₁.re ^ 2 := by nlinarith [hz₂.1]
    linarith

/-- Counterexample showing that Lemma 4.7 in the
source text has an inverted inequality sign: `0 ∈ diamDisc (-1) 1`, yet the real part
`((0 - (-1)) * (conj 0 - conj 1)).re` equals `-1 ≤ 0`. -/
theorem erratum2_lemCriterionForDiscOOnDiameter_counterexample :
    (0 : ℂ) ∈ diamDisc (-1) 1 ∧
      (((0 : ℂ) - (-1 : ℂ)) * (conj (0 : ℂ) - conj 1)).re = -1 ∧
      ¬ (∀ z₁ z₂ z₃ : ℂ,
        z₃ ∈ diamDisc z₁ z₂ ↔ 0 < ((z₃ - z₁) * (conj z₃ - conj z₂)).re) := by
  have hmem : (0 : ℂ) ∈ diamDisc (-1) 1 := by
    rw [mem_diamDisc]
    norm_num
  have hval : (((0 : ℂ) - (-1 : ℂ)) * (conj (0 : ℂ) - conj 1)).re = -1 := by
    simp
  refine ⟨hmem, hval, ?_⟩
  intro h
  have hpos := (h (-1) 1 0).mp hmem
  linarith

/-- Repaired Lemma 4.7: `z₃` belongs to the diameter disc `diamDisc z₁ z₂` if and only if
`((z₃ - z₁) * (conj z₃ - conj z₂)).re ≤ 0`. -/
theorem mem_diamDisc_iff (z₁ z₂ z₃ : ℂ) :
    z₃ ∈ diamDisc z₁ z₂ ↔ ((z₃ - z₁) * (conj z₃ - conj z₂)).re ≤ 0 := by
  rw [mem_diamDisc]
  have hr : 0 ≤ ‖z₁ - z₂‖ / 2 := by positivity
  have hsq : ‖z₃ - (z₁ + z₂) / 2‖ ≤ ‖z₁ - z₂‖ / 2 ↔
      4 * ‖z₃ - (z₁ + z₂) / 2‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
    constructor
    · intro h
      have : ‖z₃ - (z₁ + z₂) / 2‖ ^ 2 ≤ (‖z₁ - z₂‖ / 2) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hr).mpr h
      linarith
    · intro h
      have : ‖z₃ - (z₁ + z₂) / 2‖ ^ 2 ≤ (‖z₁ - z₂‖ / 2) ^ 2 := by linarith
      exact (sq_le_sq₀ (norm_nonneg _) hr).mp this
  rw [hsq]
  have hid : 4 * ‖z₃ - (z₁ + z₂) / 2‖ ^ 2 - ‖z₁ - z₂‖ ^ 2 =
      4 * ((z₃ - z₁) * (conj z₃ - conj z₂)).re := by
    have h4 : 4 * ‖z₃ - (z₁ + z₂) / 2‖ ^ 2 = ‖2 * z₃ - (z₁ + z₂)‖ ^ 2 := by
      rw [show 2 * z₃ - (z₁ + z₂) = (2 : ℝ) • (z₃ - (z₁ + z₂) / 2) by
        simp [Complex.real_smul]; ring, norm_smul, Real.norm_of_nonneg (by norm_num)]
      ring
    rw [h4, complex_norm_sq_eq, complex_norm_sq_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Complement characterization from repaired Lemma 4.7: `z₃ ∉ diamDisc z₁ z₂` if and only if
`0 < ((z₃ - z₁) * (conj z₃ - conj z₂)).re`. -/
theorem notMem_diamDisc_iff (z₁ z₂ z₃ : ℂ) :
    z₃ ∉ diamDisc z₁ z₂ ↔ 0 < ((z₃ - z₁) * (conj z₃ - conj z₂)).re := by
  rw [mem_diamDisc_iff, not_le]

private theorem re_pos_of_mem_halfStrip_one_lt_norm {w : ℂ} (hw : w ∈ halfStrip)
    (hnorm : 1 < ‖w‖) : 0 < w.re := by
  rw [mem_halfStrip] at hw
  have hsq : 1 < ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [complex_norm_sq_eq] at hsq
  have him : w.im ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hw.2
  have hre_sq : 0 < w.re ^ 2 := by linarith
  by_contra hle
  have h0 : w.re = 0 := le_antisymm (not_lt.mp hle) hw.1
  rw [h0] at hre_sq
  norm_num at hre_sq

private theorem rotCircle_re (w : ℂ) (t : ℝ) :
    (w / (Circle.exp t : ℂ)).re = w.re * Real.cos t + w.im * Real.sin t := by
  rw [div_eq_mul_inv, ← Circle.coe_inv, ← Circle.exp_neg, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private theorem rotCircle_im (w : ℂ) (t : ℝ) :
    (w / (Circle.exp t : ℂ)).im = w.im * Real.cos t - w.re * Real.sin t := by
  rw [div_eq_mul_inv, ← Circle.coe_inv, ← Circle.exp_neg, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private theorem eventually_rot_re_pos (w : ℂ) (hw : 0 < w.re) (s : ℝ) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < (w / (Circle.exp (s * ε) : ℂ)).re := by
  have hcont : Continuous (fun ε : ℝ ↦ (w / (Circle.exp (s * ε) : ℂ)).re) := by
    simp_rw [rotCircle_re]; fun_prop
  have h0 : (w / (Circle.exp (s * 0) : ℂ)).re = w.re := by simp
  exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (IsOpen.mem_nhds isOpen_Ioi (by simpa [h0] using hw))

private theorem eventually_rot_abs_im_lt (w : ℂ) (hw_re : 0 < w.re) (hw_im : w.im ≠ 0) :
    let s : ℝ := if 0 < w.im then 1 else -1
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |(w / (Circle.exp (s * ε) : ℂ)).im| < |w.im| := by
  intro s
  have hpi : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ε < Real.pi / 2 :=
    eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2)))
  have hcont : Continuous (fun ε : ℝ ↦ (w / (Circle.exp (s * ε) : ℂ)).im) := by
    simp_rw [rotCircle_im]; fun_prop
  have h0 : (w / (Circle.exp (s * 0) : ℂ)).im = w.im := by simp
  rcases lt_or_gt_of_ne hw_im with hneg | hpos
  · have hs : s = -1 := by simp [s, not_lt.mpr hneg.le]
    have him_neg : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (w / (Circle.exp (s * ε) : ℂ)).im < 0 :=
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (IsOpen.mem_nhds isOpen_Iio (by simpa [h0] using hneg))
    filter_upwards [hpi, him_neg] with ε ⟨hε0, hεpi⟩ hlt0
    rw [abs_of_neg hlt0, abs_of_neg hneg, hs, neg_one_mul, rotCircle_im, Real.cos_neg,
      Real.sin_neg]
    have hsin : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
    have hcos : Real.cos ε ≤ 1 := Real.cos_le_one ε
    have h1 : w.im ≤ w.im * Real.cos ε := by nlinarith
    have h2 : 0 < w.re * Real.sin ε := mul_pos hw_re hsin
    linarith
  · have hs : s = 1 := by simp [s, hpos]
    have him_pos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        0 < (w / (Circle.exp (s * ε) : ℂ)).im :=
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (IsOpen.mem_nhds isOpen_Ioi (by simpa [h0] using hpos))
    filter_upwards [hpi, him_pos] with ε ⟨hε0, hεpi⟩ hgt0
    rw [abs_of_pos hgt0, abs_of_pos hpos, hs, one_mul, rotCircle_im]
    have hsin : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
    have hcos : Real.cos ε ≤ 1 := Real.cos_le_one ε
    have h1 : w.im * Real.cos ε ≤ w.im := by nlinarith
    have h2 : 0 < w.re * Real.sin ε := mul_pos hw_re hsin
    linarith

/-- Lemma 4.6: any two approximately collinear points of norm `> 1` can be rotated simultaneously
into `halfStrip` so that their imaginary parts sum to zero. -/
theorem lemEqualImagPartsInStrip {z₁ z₂ : ℂ} (hApprox : ApproxCollinear z₁ z₂)
    (h₁ : 1 < ‖z₁‖) (h₂ : 1 < ‖z₂‖) :
    ∃ b : Circle, z₁ / (b : ℂ) ∈ halfStrip ∧ z₂ / (b : ℂ) ∈ halfStrip ∧
      (z₁ / (b : ℂ)).im = -(z₂ / (b : ℂ)).im := by
  let C : Set Circle := {a : Circle | z₁ / (a : ℂ) ∈ halfStrip ∧ z₂ / (a : ℂ) ∈ halfStrip}
  have hC_ne : C.Nonempty := by
    rw [approxCollinear_def] at hApprox
    exact hApprox
  have hHS_closed : IsClosed halfStrip := by
    rw [halfStrip_def]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hC_closed : IsClosed C := by
    have hcont : Continuous (fun a : Circle ↦ (a : ℂ)) := continuous_subtype_val
    have h1 : IsClosed {a : Circle | z₁ / (a : ℂ) ∈ halfStrip} :=
      hHS_closed.preimage (continuous_const.div hcont fun a : Circle ↦ a.coe_ne_zero)
    have h2 : IsClosed {a : Circle | z₂ / (a : ℂ) ∈ halfStrip} :=
      hHS_closed.preimage (continuous_const.div hcont fun a : Circle ↦ a.coe_ne_zero)
    exact h1.inter h2
  let f : Circle → ℝ := fun a ↦ max |(z₁ / (a : ℂ)).im| |(z₂ / (a : ℂ)).im|
  have hf_cont : Continuous f := by
    refine Continuous.max ?_ ?_
    · exact continuous_abs.comp (Complex.continuous_im.comp
        (continuous_const.div continuous_subtype_val fun a : Circle ↦ a.coe_ne_zero))
    · exact continuous_abs.comp (Complex.continuous_im.comp
        (continuous_const.div continuous_subtype_val fun a : Circle ↦ a.coe_ne_zero))
  obtain ⟨b, hbC, hb_min⟩ := hC_closed.isCompact.exists_isMinOn hC_ne hf_cont.continuousOn
  refine ⟨b, hbC.1, hbC.2, ?_⟩
  let w₁ : ℂ := z₁ / (b : ℂ)
  let w₂ : ℂ := z₂ / (b : ℂ)
  have hw₁_re : 0 < w₁.re := by
    refine re_pos_of_mem_halfStrip_one_lt_norm hbC.1 ?_
    simpa [w₁, norm_div] using h₁
  have hw₂_re : 0 < w₂.re := by
    refine re_pos_of_mem_halfStrip_one_lt_norm hbC.2 ?_
    simpa [w₂, norm_div] using h₂
  have hw₁_im_le : |w₁.im| ≤ 1 := (mem_halfStrip.mp hbC.1).2
  have hw₂_im_le : |w₂.im| ≤ 1 := (mem_halfStrip.mp hbC.2).2
  by_contra hne
  have hrot_div : ∀ (z : ℂ) (t : ℝ), z / ((b * Circle.exp t : Circle) : ℂ) =
      (z / (b : ℂ)) / (Circle.exp t : ℂ) := fun z t ↦ by
    rw [Circle.coe_mul, div_div]
  have step_contradiction : ∀ (s : ℝ),
      (∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        0 < (w₁ / (Circle.exp (s * ε) : ℂ)).re ∧
        0 < (w₂ / (Circle.exp (s * ε) : ℂ)).re ∧
        |(w₁ / (Circle.exp (s * ε) : ℂ)).im| < f b ∧
        |(w₂ / (Circle.exp (s * ε) : ℂ)).im| < f b) → False := by
    intro s hev
    obtain ⟨ε, hre1, hre2, him1, him2⟩ := hev.exists
    let a : Circle := b * Circle.exp (s * ε)
    have hfb_le : f b ≤ 1 := max_le hw₁_im_le hw₂_im_le
    have haC : a ∈ C := by
      change z₁ / ((b * Circle.exp (s * ε) : Circle) : ℂ) ∈ halfStrip ∧
        z₂ / ((b * Circle.exp (s * ε) : Circle) : ℂ) ∈ halfStrip
      rw [hrot_div z₁ (s * ε), hrot_div z₂ (s * ε)]
      exact ⟨mem_halfStrip.mpr ⟨hre1.le, him1.le.trans hfb_le⟩,
        mem_halfStrip.mpr ⟨hre2.le, him2.le.trans hfb_le⟩⟩
    have hlt : f a < f b := by
      change max |(z₁ / ((b * Circle.exp (s * ε) : Circle) : ℂ)).im|
          |(z₂ / ((b * Circle.exp (s * ε) : Circle) : ℂ)).im| <
        max |(z₁ / (b : ℂ)).im| |(z₂ / (b : ℂ)).im|
      rw [hrot_div z₁ (s * ε), hrot_div z₂ (s * ε)]
      exact max_lt him1 him2
    exact absurd hlt (not_lt.mpr (hb_min haC))
  rcases lt_trichotomy |w₁.im| |w₂.im| with h12 | heq | h21
  · have hw₂_ne : w₂.im ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at h12; linarith [abs_nonneg w₁.im]
    let s : ℝ := if 0 < w₂.im then 1 else -1
    have hcont1 : Continuous (fun ε : ℝ ↦ |(w₁ / (Circle.exp (s * ε) : ℂ)).im|) := by
      simp_rw [rotCircle_im]; fun_prop
    have h01 : |(w₁ / (Circle.exp (s * 0) : ℂ)).im| = |w₁.im| := by simp
    have hfb : f b = |w₂.im| := max_eq_right h12.le
    have him1_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        |(w₁ / (Circle.exp (s * ε) : ℂ)).im| < |w₂.im| :=
      (hcont1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (IsOpen.mem_nhds isOpen_Iio (by simpa [h01] using h12))
    refine step_contradiction s ?_
    filter_upwards [eventually_rot_re_pos w₁ hw₁_re s, eventually_rot_re_pos w₂ hw₂_re s,
      him1_ev, eventually_rot_abs_im_lt w₂ hw₂_re hw₂_ne] with ε h1 h2 h3 h4
    exact ⟨h1, h2, hfb ▸ h3, hfb ▸ h4⟩
  · have hw₁_ne : w₁.im ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at heq
      have h0' : w₂.im = 0 := abs_eq_zero.mp heq.symm
      exact hne (by simp [w₁, w₂, h0, h0'])
    have hw_eq : w₁.im = w₂.im := by
      rcases abs_eq_abs.mp heq with h | h
      · exact h
      · exact absurd h hne
    let s : ℝ := if 0 < w₁.im then 1 else -1
    have hfb : f b = |w₁.im| := max_eq_left heq.ge
    refine step_contradiction s ?_
    have hev2 := eventually_rot_abs_im_lt w₂ hw₂_re (hw_eq ▸ hw₁_ne)
    rw [show (if 0 < w₂.im then (1 : ℝ) else -1) = s by simp [s, hw_eq]] at hev2
    filter_upwards [eventually_rot_re_pos w₁ hw₁_re s, eventually_rot_re_pos w₂ hw₂_re s,
      eventually_rot_abs_im_lt w₁ hw₁_re hw₁_ne, hev2] with ε h1 h2 h3 h4
    exact ⟨h1, h2, hfb ▸ h3, by rwa [hfb, hw_eq]⟩
  · have hw₁_ne : w₁.im ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at h21; linarith [abs_nonneg w₂.im]
    let s : ℝ := if 0 < w₁.im then 1 else -1
    have hcont2 : Continuous (fun ε : ℝ ↦ |(w₂ / (Circle.exp (s * ε) : ℂ)).im|) := by
      simp_rw [rotCircle_im]; fun_prop
    have h02 : |(w₂ / (Circle.exp (s * 0) : ℂ)).im| = |w₂.im| := by simp
    have hfb : f b = |w₁.im| := max_eq_left h21.le
    have him2_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        |(w₂ / (Circle.exp (s * ε) : ℂ)).im| < |w₁.im| :=
      (hcont2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (IsOpen.mem_nhds isOpen_Iio (by simpa [h02] using h21))
    refine step_contradiction s ?_
    filter_upwards [eventually_rot_re_pos w₁ hw₁_re s, eventually_rot_re_pos w₂ hw₂_re s,
      eventually_rot_abs_im_lt w₁ hw₁_re hw₁_ne, him2_ev] with ε h1 h2 h3 h4
    exact ⟨h1, h2, hfb ▸ h3, hfb ▸ h4⟩

/-- Lemma 4.8: if three points in `halfStrip` have nondecreasing real parts and `z₃` is at
distance at least `2` from both `z₁` and `z₂` (with `z₃.im ≠ z₁.im` when `z₂.re = z₃.re`), then
`z₃ ∉ diamDisc z₁ z₂`. -/
theorem lemInSameStrip {z₁ z₂ z₃ : ℂ} (hz₁ : z₁ ∈ halfStrip) (hz₂ : z₂ ∈ halfStrip)
    (hz₃ : z₃ ∈ halfStrip) (h31 : 2 ≤ dist z₃ z₁) (h32 : 2 ≤ dist z₃ z₂)
    (hre : z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re) (him : z₂.re = z₃.re → z₃.im ≠ z₁.im) :
    z₃ ∉ diamDisc z₁ z₂ := by
  rw [notMem_diamDisc_iff]
  rw [mem_halfStrip] at hz₁ hz₂ hz₃
  let a₁ : ℝ := z₃.re - z₁.re
  let a₂ : ℝ := z₃.re - z₂.re
  let b₁ : ℝ := z₃.im - z₁.im
  let b₂ : ℝ := z₃.im - z₂.im
  have ha₁ : 0 ≤ a₁ := by dsimp [a₁]; linarith [hre.1, hre.2]
  have ha₂ : 0 ≤ a₂ := by dsimp [a₂]; linarith [hre.2]
  have hre_id : ((z₃ - z₁) * (conj z₃ - conj z₂)).re = a₁ * a₂ + b₁ * b₂ := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    dsimp [a₁, a₂, b₁, b₂]; ring
  rw [hre_id]
  have hsq1 : 4 ≤ a₁ ^ 2 + b₁ ^ 2 := by
    have h : 4 ≤ ‖z₃ - z₁‖ ^ 2 := by rw [← dist_eq_norm]; nlinarith
    rwa [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im] at h
  have hsq2 : 4 ≤ a₂ ^ 2 + b₂ ^ 2 := by
    have h : 4 ≤ ‖z₃ - z₂‖ ^ 2 := by rw [← dist_eq_norm]; nlinarith
    rwa [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im] at h
  rcases lt_trichotomy (b₁ * b₂) 0 with hneg | hzero | hpos
  · let s : ℝ := |b₁|
    let t : ℝ := |b₂|
    have hs : 0 < s := abs_pos.mpr (left_ne_zero_of_mul hneg.ne)
    have ht : 0 < t := abs_pos.mpr (right_ne_zero_of_mul hneg.ne)
    have hst_eq : s + t = |b₁ - b₂| := by
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul hneg.ne) with hb1 | hb1
      · have hb2 : 0 < b₂ := by nlinarith
        dsimp [s, t]
        rw [abs_of_neg hb1, abs_of_pos hb2, abs_of_neg (by linarith)]
        ring
      · have hb2 : b₂ < 0 := by nlinarith
        dsimp [s, t]
        rw [abs_of_pos hb1, abs_of_neg hb2, abs_of_pos (by linarith)]
        ring
    have hst_le : s + t ≤ 2 := by
      rw [hst_eq, show b₁ - b₂ = z₂.im - z₁.im by dsimp [b₁, b₂]; ring]
      calc |z₂.im - z₁.im| ≤ |z₂.im| + |z₁.im| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hz₂.2 hz₁.2
        _ = 2 := by norm_num
    have hs_le : s ≤ 2 := by
      dsimp [s, b₁]
      calc |z₃.im - z₁.im| ≤ |z₃.im| + |z₁.im| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hz₃.2 hz₁.2
        _ = 2 := by norm_num
    have hs_lt : s < 2 := lt_of_le_of_ne hs_le (fun h ↦ by linarith)
    have ht_lt : t < 2 := by linarith
    have hs2 : s ^ 2 = b₁ ^ 2 := sq_abs b₁
    have ht2 : t ^ 2 = b₂ ^ 2 := sq_abs b₂
    have ha1_sq : 4 - s ^ 2 ≤ a₁ ^ 2 := by linarith
    have ha2_sq : 4 - t ^ 2 ≤ a₂ ^ 2 := by linarith
    have h4s : 0 < 4 - s ^ 2 := by nlinarith
    have h4t : 0 < 4 - t ^ 2 := by nlinarith
    have hprod_lt : s ^ 2 * t ^ 2 < (4 - s ^ 2) * (4 - t ^ 2) := by
      have hsum : s ^ 2 + t ^ 2 < 4 := by nlinarith
      nlinarith
    have hmul_sq : (-(b₁ * b₂)) ^ 2 < (a₁ * a₂) ^ 2 := by
      calc (-(b₁ * b₂)) ^ 2 = s ^ 2 * t ^ 2 := by rw [neg_sq, mul_pow, ← hs2, ← ht2]
        _ < (4 - s ^ 2) * (4 - t ^ 2) := hprod_lt
        _ ≤ a₁ ^ 2 * a₂ ^ 2 := mul_le_mul ha1_sq ha2_sq h4t.le (sq_nonneg a₁)
        _ = (a₁ * a₂) ^ 2 := (mul_pow a₁ a₂ 2).symm
    have hlt_abs : -(b₁ * b₂) < a₁ * a₂ :=
      (sq_lt_sq₀ (by linarith) (mul_nonneg ha₁ ha₂)).mp hmul_sq
    linarith
  · rcases mul_eq_zero.mp hzero with hb1 | hb2
    · have him' : z₂.re ≠ z₃.re := fun h ↦ him h (by dsimp [b₁] at hb1; linarith)
      have ha₂_pos : 0 < a₂ := lt_of_le_of_ne ha₂ (fun h ↦ him' (by dsimp [a₂] at h; linarith))
      have ha₁_pos : 0 < a₁ := by dsimp [a₁, a₂] at *; linarith [hre.1]
      have hprod_pos : 0 < a₁ * a₂ := mul_pos ha₁_pos ha₂_pos
      linarith
    · have ha₂_pos : 0 < a₂ := by
        rw [hb2] at hsq2
        have hsq : 4 ≤ a₂ ^ 2 := by linarith
        by_contra hle
        have h0 : a₂ = 0 := le_antisymm (not_lt.mp hle) ha₂
        rw [h0] at hsq; norm_num at hsq
      have ha₁_pos : 0 < a₁ := by dsimp [a₁, a₂] at *; linarith [hre.1]
      have hprod_pos : 0 < a₁ * a₂ := mul_pos ha₁_pos ha₂_pos
      linarith
  · have hprod_nonneg : 0 ≤ a₁ * a₂ := mul_nonneg ha₁ ha₂
    linarith

private theorem largestNotInStrip_aligned {u₁ u₂ u₃ : ℂ} (hu₁ : u₁ ∈ halfStrip)
    (hu₂ : u₂ ∈ halfStrip) (him : u₁.im = -u₂.im) (hre : u₁.re ≤ u₂.re)
    (h3im : 1 < |u₃.im|) (hu2_le : ‖u₂‖ ≤ ‖u₃‖) : u₃ ∉ diamDisc u₁ u₂ := by
  intro hu3_mem
  rw [mem_diamDisc_iff] at hu3_mem
  rw [mem_halfStrip] at hu₁ hu₂
  have hre_id : ((u₃ - u₁) * (conj u₃ - conj u₂)).re =
      (u₃.re - u₁.re) * (u₃.re - u₂.re) + u₃.im ^ 2 - u₂.im ^ 2 := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    rw [him]; ring
  rw [hre_id] at hu3_mem
  have hu2_im_sq : u₂.im ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hu₂.2
  have hu3_im_sq : 1 < u₃.im ^ 2 := by
    nlinarith [sq_abs u₃.im, abs_nonneg u₃.im]
  have hprod : (u₃.re - u₁.re) * (u₃.re - u₂.re) < 0 := by linarith
  have h13 : u₁.re < u₃.re := by
    by_contra hle
    have h1 : u₃.re - u₁.re ≤ 0 := by linarith
    have h2 : u₃.re - u₂.re ≤ 0 := by linarith
    linarith [mul_nonneg_of_nonpos_of_nonpos h1 h2]
  have h32 : u₃.re < u₂.re := by
    by_contra hle
    have h1 : 0 ≤ u₃.re - u₁.re := by linarith
    have h2 : 0 ≤ u₃.re - u₂.re := by linarith
    linarith [mul_nonneg h1 h2]
  have hu3_sq : u₃.re ^ 2 + u₃.im ^ 2 ≤
      u₂.im ^ 2 + u₁.re * (u₃.re - u₂.re) + u₃.re * u₂.re := by
    linarith
  have hu1_prod : u₁.re * (u₃.re - u₂.re) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hu₁.1 (by linarith)
  have hu32_prod : u₃.re * u₂.re < u₂.re ^ 2 := by
    have hu2_pos : 0 < u₂.re := by linarith [hu₁.1]
    nlinarith
  have hlt_sq : ‖u₃‖ ^ 2 < ‖u₂‖ ^ 2 := by
    rw [complex_norm_sq_eq, complex_norm_sq_eq]
    linarith
  have hle_sq : ‖u₂‖ ^ 2 ≤ ‖u₃‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hu2_le
  linarith

/-- Lemma 4.9: if `max ‖z₁‖ ‖z₂‖ ≤ ‖z₃‖`, `z₁` and `z₂` are approximately collinear with norms
`> 1`, and no rotation places all three points in the strip `{z | |z.im| ≤ 1}`, then
`z₃ ∉ diamDisc z₁ z₂`. -/
theorem lemLargestNotInTheSameStrip {z₁ z₂ z₃ : ℂ} (hMax : max ‖z₁‖ ‖z₂‖ ≤ ‖z₃‖)
    (hApprox : ApproxCollinear z₁ z₂) (hMin : 1 < min ‖z₁‖ ‖z₂‖)
    (hNoStrip : ¬ ∃ a : Circle,
      |(z₁ / (a : ℂ)).im| ≤ 1 ∧ |(z₂ / (a : ℂ)).im| ≤ 1 ∧ |(z₃ / (a : ℂ)).im| ≤ 1) :
    z₃ ∉ diamDisc z₁ z₂ := by
  have h₁ : 1 < ‖z₁‖ := lt_of_lt_of_le hMin (min_le_left _ _)
  have h₂ : 1 < ‖z₂‖ := lt_of_lt_of_le hMin (min_le_right _ _)
  obtain ⟨b, hw₁, hw₂, him⟩ := lemEqualImagPartsInStrip hApprox h₁ h₂
  let w₁ : ℂ := z₁ / (b : ℂ)
  let w₂ : ℂ := z₂ / (b : ℂ)
  let w₃ : ℂ := z₃ / (b : ℂ)
  have hw3_im : 1 < |w₃.im| := by
    by_contra hle
    exact hNoStrip ⟨b, (mem_halfStrip.mp hw₁).2, (mem_halfStrip.mp hw₂).2, not_lt.mp hle⟩
  have hnorm1 : ‖w₁‖ = ‖z₁‖ := by simp [w₁]
  have hnorm2 : ‖w₂‖ = ‖z₂‖ := by simp [w₂]
  have hnorm3 : ‖w₃‖ = ‖z₃‖ := by simp [w₃]
  have hmem_iff : w₃ ∈ diamDisc w₁ w₂ ↔ z₃ ∈ diamDisc z₁ z₂ := by
    dsimp [w₁, w₂, w₃]
    rw [diamDisc_div_circle]
    constructor
    · rintro ⟨u, hu, heq⟩
      dsimp only at heq
      have huz : u = z₃ := (div_left_inj₀ b.coe_ne_zero).mp heq
      rwa [← huz]
    · intro hz3
      exact ⟨z₃, hz3, rfl⟩
  rw [← hmem_iff]
  rcases le_total w₁.re w₂.re with hre | hre
  · exact largestNotInStrip_aligned hw₁ hw₂ him hre hw3_im
      (by rw [hnorm2, hnorm3]; exact (le_max_right _ _).trans hMax)
  · rw [diamDisc_symm]
    exact largestNotInStrip_aligned hw₂ hw₁ (by linarith) hre hw3_im
      (by rw [hnorm1, hnorm3]; exact (le_max_left _ _).trans hMax)

end

end Papers.arxiv_2604_00351

end
