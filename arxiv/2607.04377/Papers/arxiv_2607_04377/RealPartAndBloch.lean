module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, "Landau-type
   theorems for $K$-quasiregular harmonic mappings", arXiv:2607.04377,
   https://arxiv.org/abs/2607.04377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04377.ExtremalAndRescaling

import PaperLib.Analysis.Complex.PositiveRealPart
import PaperLib.Analysis.HarmonicMapping.Colonna
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Landau-Type Theorems Under Bounded Analytic Real Part and Analytic Bloch Seminorm

This module formalizes, under standard Lean axioms, the second half of Section 3 of
`arXiv:2607.04377`, establishing Landau-type univalence and schlicht-disk theorems for
$K$-quasiregular harmonic mappings $f = h + \overline{g}$ on the open unit disk when the analytic
part $h$ has bounded real part or belongs to the analytic Bloch space, together with the paper's
holomorphic corollary, explicit strip and logarithmic harmonic examples, and strict-generality
separation between the Bloch-space hypothesis and boundedness of $h$, $h'$, or $\mathrm{Re}\,h$:

1. **Bounded-real-part Landau-type theorem**: defines `boundedRealPartRadius` ($r_8$) and
   `boundedRealPartSchlichtRadius` ($r_9$), proves the Colonna parameter-consistency bound
   $\pi / 4 \le M$ for normalized mappings, proves the Carathéodory distortion bound
   $|h'(z)| \le 2(1 + M) / (1 - |z|^2)$ for $0 \le M < 1$, establishes univalence on
   $\mathbb{D}_{r_8}$ and schlicht-disk covering of $\mathbb{D}_{r_9}$, and extends the conclusion
   to all $M \ge 0$ via Colonna's strip Schwarz--Pick inequality.
2. **Vertical-strip quasiregular harmonic example**: constructs `example31Analytic` and
   `example31Mapping` for $K = 3 / 2$, proves $3 / 2$-quasiregular harmonicity, normalization
   $f(0) = 0$ and $\lambda_f(0) = 1$, and strict strip bound $|\mathrm{Re}\,h(z)| < 5\pi / 16 < 1$,
   instantiating the bounded-real-part theorem on a genuine non-holomorphic mapping.
3. **Holomorphic bounded-real-part corollary and sharp witness**: defines
   `holomorphicBoundedRealPartRadius` ($r_{10}$) and `holomorphicBoundedRealPartSchlichtRadius`
   ($r_{11}$), proves the analytic specialization at $K = 1$, and verifies sharpness of the
   threshold $M = \pi / 4 < 1$ on `corollary31Witness`.
4. **Bloch-analytic-part Landau-type theorem**: defines `blochAnalyticRadius` ($r_{12}$) and
   `blochAnalyticSchlichtRadius` ($r_{13}$), and proves $1 \le B$, univalence on
   $\mathbb{D}_{r_{12}}$, and schlicht-disk covering of $\mathbb{D}_{r_{13}}$ in both
   `Complex.IsBlochBoundedBy` form and explicit `Complex.blochSeminorm` supremum form.
5. **Logarithmic Bloch harmonic example and strict generality**: constructs `example32Analytic` and
   `example32Mapping` ($K = 3$, $B = 2$), computes `blochSeminorm example32Analytic = 2` and the
   exact simplified radii $2 / (9\sqrt{3})$ and
   $\frac{3\sqrt{3}}{2}\bigl(1 + \frac{77}{4}\log\frac{77}{81}\bigr)$, and proves that $h$, $h'$,
   and $\mathrm{Re}\,h$ are all unbounded on $\mathbb{D}$.

## Main declarations

* Bounded-real-part radii and theorems:
  `Papers.arxiv_2607_04377.boundedRealPartRadius`,
  `Papers.arxiv_2607_04377.boundedRealPartSchlichtRadius`,
  `Papers.arxiv_2607_04377.boundedRealPartSchlichtRadius_eq`,
  `Papers.arxiv_2607_04377.isGreatest_boundedRealPartRadius_param`,
  `Papers.arxiv_2607_04377.pi_div_four_le_of_abs_re_analytic_le`,
  `Papers.arxiv_2607_04377.injOn_and_isSchlichtDisk_of_abs_re_analytic_le`,
  `Papers.arxiv_2607_04377.injOn_and_isSchlichtDisk_of_abs_re_analytic_le_of_nonneg`.
* Vertical-strip harmonic witness ($K = 3 / 2$, $M = 5\pi / 16$):
  `Papers.arxiv_2607_04377.example31Analytic`,
  `Papers.arxiv_2607_04377.example31Mapping`,
  `Papers.arxiv_2607_04377.isQuasiregularHarmonicOn_example31Mapping`,
  `Papers.arxiv_2607_04377.abs_re_example31Analytic_lt`,
  `Papers.arxiv_2607_04377.injOn_and_isSchlichtDisk_example31Mapping`.
* Holomorphic bounded-real-part corollary and witness:
  `Papers.arxiv_2607_04377.holomorphicBoundedRealPartRadius`,
  `Papers.arxiv_2607_04377.holomorphicBoundedRealPartSchlichtRadius`,
  `Papers.arxiv_2607_04377.injOn_and_isSchlichtDisk_of_differentiableOn_of_abs_re_le`,
  `Papers.arxiv_2607_04377.corollary31Witness`,
  `Papers.arxiv_2607_04377.injOn_and_isSchlichtDisk_corollary31Witness`.
* Bloch-space radii and theorems:
  `Papers.arxiv_2607_04377.blochAnalyticRadius`,
  `Papers.arxiv_2607_04377.blochAnalyticSchlichtRadius`,
  `Papers.arxiv_2607_04377.blochAnalyticSchlichtRadius_eq`,
  `Papers.arxiv_2607_04377.one_le_and_injOn_and_isSchlichtDisk_of_isBlochBoundedBy`,
  `Papers.arxiv_2607_04377.one_le_and_injOn_and_isSchlichtDisk_of_blochSeminorm_le`.
* Logarithmic Bloch harmonic witness ($K = 3$, $B = 2$) and strict generality:
  `Papers.arxiv_2607_04377.example32Analytic`,
  `Papers.arxiv_2607_04377.example32Mapping`,
  `Papers.arxiv_2607_04377.blochSeminorm_example32Analytic`,
  `Papers.arxiv_2607_04377.isQuasiregularHarmonicOn_example32Mapping`,
  `Papers.arxiv_2607_04377.injOn_and_isSchlichtDisk_example32Mapping`,
  `Papers.arxiv_2607_04377.example32Analytic_unbounded_norm_deriv_and_re`.

## Source correspondence

In `P17_Allu_Biswas.tex`:
* Section 3, Theorem 3.5 (`\label{T3}`, lines 480--522):
  `boundedRealPartRadius`, `boundedRealPartSchlichtRadius`, `boundedRealPartSchlichtRadius_eq`,
  `isGreatest_boundedRealPartRadius_param`, `pi_div_four_le_of_abs_re_analytic_le`,
  `injOn_and_isSchlichtDisk_of_abs_re_analytic_le`, and
  `injOn_and_isSchlichtDisk_of_abs_re_analytic_le_of_nonneg`.
* Section 3, Example 3.1 (lines 552--566):
  `example31Analytic`, `example31Mapping`, `example31Mapping_eq_sub_conj`,
  `example31Mapping_ne_printed_add_conj_at_half`, `example31PrintedMapping`,
  `isQuasiregularHarmonicOn_example31Mapping`, `abs_re_example31Analytic_lt`,
  `injOn_and_isSchlichtDisk_example31Mapping`, and
  `injOn_and_isSchlichtDisk_example31PrintedMapping`.
* Section 3, Corollary 3.1 (lines 568--577):
  `holomorphicBoundedRealPartRadius`, `holomorphicBoundedRealPartSchlichtRadius`,
  `injOn_and_isSchlichtDisk_of_differentiableOn_of_abs_re_le`, `corollary31Witness`, and
  `injOn_and_isSchlichtDisk_corollary31Witness`.
* Section 3, Theorem 3.6 (`\label{T5}`, lines 579--606):
  `blochAnalyticRadius`, `blochAnalyticSchlichtRadius`, `blochAnalyticSchlichtRadius_eq`,
  `one_le_and_injOn_and_isSchlichtDisk_of_isBlochBoundedBy`, and
  `one_le_and_injOn_and_isSchlichtDisk_of_blochSeminorm_le`.
* Section 3, Example 3.2 (`\label{ex1}`, lines 608--635) and Remark 3.6 (lines 636--648):
  `example32Analytic`, `example32Mapping`, `isBlochBoundedBy_example32Analytic`,
  `blochSeminorm_example32Analytic`, `isQuasiregularHarmonicOn_example32Mapping`,
  `blochAnalyticRadius_three_two`, `blochAnalyticSchlichtRadius_three_two`,
  `injOn_and_isSchlichtDisk_example32Mapping`, and
  `example32Analytic_unbounded_norm_deriv_and_re`.

## Formalization Notes

* **Section 3, Example 3.1 (line 561 of `arXiv:2607.04377`)**: For
  $h(z) = \frac{5}{8} i \log\frac{1+z}{1-z}$ and $g(z) = \frac{1}{5} h(z)$, conjugating $i$ gives
  $\overline{g(z)} = -\frac{1}{8} i \overline{\log\frac{1+z}{1-z}}$, so $h(z) + \overline{g(z)}$
  equals $\frac{5}{8} i \log\frac{1+z}{1-z} - \frac{1}{8} i \overline{\log\frac{1+z}{1-z}}$
  (`example31Mapping_eq_sub_conj`), rather than the `+ \frac{1}{8} i \overline{\log\dots}` sign
  printed on line 561 (refuted at $z = 1 / 2$ in `example31Mapping_ne_printed_add_conj_at_half`;
  the printed right-hand side corresponds to $g = -\frac{1}{5} h$ and also satisfies Theorem 3.5, as
  verified in `injOn_and_isSchlichtDisk_example31PrintedMapping`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_04377

open Complex Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Internal Cayley--Logarithm and Affine-Conjugate Harmonic Helpers -/

section InternalHelpers

private lemma add_div_sub_re_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < ((1 + z) / (1 - z)).re := by
  simpa only [cayleyCaratheodoryKernel_apply] using
    isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz

private lemma add_div_sub_mem_slitPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 + z) / (1 - z) ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (add_div_sub_re_pos hz))

private lemma one_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ≠ 0 := by
  intro h0
  have h1 : z = 1 := (sub_eq_zero.mp h0).symm
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma one_add_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 + z ≠ 0 := by
  intro h0
  have h1 : z = -1 := eq_neg_of_add_eq_zero_right h0
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [h1, norm_neg, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma one_sub_sq_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ^ 2 ≠ 0 := by
  have hfac : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
  rw [hfac]
  exact mul_ne_zero (one_sub_ne_zero_of_mem_ball hz) (one_add_ne_zero_of_mem_ball hz)

private lemma hasDerivAt_clog_add_div_sub {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ Complex.log ((1 + w) / (1 - w))) (2 / (1 - z ^ 2)) z := by
  have hsub_ne : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  have hadd_ne : 1 + z ≠ 0 := one_add_ne_zero_of_mem_ball hz
  have hnum : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by
    simpa using (hasDerivAt_id z).const_add (1 : ℂ)
  have hden : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have hquot : HasDerivAt (fun w : ℂ ↦ (1 + w) / (1 - w)) (2 / (1 - z) ^ 2) z := by
    refine (hnum.div hden hsub_ne).congr_deriv ?_
    ring
  refine (hquot.clog (add_div_sub_mem_slitPlane hz)).congr_deriv ?_
  have hfac : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
  rw [hfac]
  field_simp [hsub_ne, hadd_ne]

private lemma abs_arg_add_div_sub_lt {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    |((1 + z) / (1 - z)).arg| < Real.pi / 2 :=
  abs_arg_lt_pi_div_two_iff.mpr (Or.inl (add_div_sub_re_pos hz))

private lemma ofReal_mul_I_mul_log_re (a : ℝ) (w : ℂ) :
    ((a : ℂ) * I * Complex.log w).re = -a * w.arg := by
  rw [mul_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, log_im]
  ring

/-- Shared constructor for `K`-quasiregular harmonic mappings agreeing on `Metric.ball 0 1` with
`h + conj (k * h)`, where `h` is holomorphic with nonvanishing derivative on `Metric.ball 0 1` and
`1 + k = K * (1 - k)`. -/
private lemma isQuasiregularHarmonicOn_add_conj_const_mul
    {K k : ℝ} {f h : ℂ → ℂ} (hK : 1 ≤ K) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hkK : 1 + k = K * (1 - k))
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj ((k : ℂ) * h z))
    (hh_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0) :
    IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1) := by
  let g : ℂ → ℂ := fun z ↦ (k : ℂ) * h z
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := hh.analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := analyticOnNhd_const.mul hh_an
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hg_an.differentiableOn
  have hderiv_g : ∀ z ∈ ball (0 : ℂ) 1, deriv g z = (k : ℂ) * deriv h z := fun z hz ↦ by
    have hhz := (hh.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hhz.const_mul (k : ℂ)).deriv
  have hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1) := by
    intro z hz
    have hev : (fun w ↦ h w + conj (g w)) =ᶠ[𝓝 z] f :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hfg w hw).symm
    exact (harmonicAt_congr_nhds hev).mp
      (harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an z hz)
  have hsense : IsSensePreservingOn f (ball (0 : ℂ) 1) := by
    intro z hz
    rw [planarWirtingerDeriv_eq_of_eqOn_add_conj isOpen_ball hh hg_diff hfg hz,
      planarWirtingerDerivBar_eq_of_eqOn_add_conj isOpen_ball hh hg_diff hfg hz,
      norm_conj, hderiv_g z hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0]
    have hpos : 0 < ‖deriv h z‖ := norm_pos_iff.mpr (hh_ne z hz)
    nlinarith
  refine ⟨hK, hsense, hf_harm, fun z hz ↦ ?_⟩
  rw [maxDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh hg_diff hfg hz,
    minDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh hg_diff hfg hz,
    hderiv_g z hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0]
  have hsub_nn : 0 ≤ ‖deriv h z‖ - k * ‖deriv h z‖ := by
    nlinarith [norm_nonneg (deriv h z)]
  rw [abs_of_nonneg hsub_nn]
  nlinarith [norm_nonneg (deriv h z)]

end InternalHelpers

/-! ### Section 1: Bounded Analytic Real Part (`boundedRealPartRadius` and Colonna Bound) -/

section BoundedRealPart

/-- Univalence radius $r_8(K, M) = \frac{K + 1}{6\sqrt{3}\,K(1 + M)}$ for a $K$-quasiregular
harmonic mapping $f = h + \overline{g}$ with $|\mathrm{Re}\,h(z)| \le M$. -/
@[expose] noncomputable def boundedRealPartRadius (K M : ℝ) : ℝ :=
  (K + 1) / (6 * Real.sqrt 3 * K * (1 + M))

/-- Definitional formula for `boundedRealPartRadius`. -/
lemma boundedRealPartRadius_def (K M : ℝ) :
    boundedRealPartRadius K M = (K + 1) / (6 * Real.sqrt 3 * K * (1 + M)) := rfl

/-- Schlicht-disk radius
$r_9(K, M) = \frac{2\sqrt{3}\,K(1 + M)}{K + 1}
\Bigl(1 + \bigl(\frac{36K^2(1 + M)^2}{(K + 1)^2} - 1\bigr)
\log\bigl(1 - \frac{(K + 1)^2}{36K^2(1 + M)^2}\bigr)\Bigr)$ for a $K$-quasiregular harmonic mapping
$f = h + \overline{g}$ with $|\mathrm{Re}\,h(z)| \le M$. -/
@[expose] noncomputable def boundedRealPartSchlichtRadius (K M : ℝ) : ℝ :=
  (2 * Real.sqrt 3 * K * (1 + M) / (K + 1)) *
    (1 + (36 * K ^ 2 * (1 + M) ^ 2 / (K + 1) ^ 2 - 1) *
      Real.log (1 - (K + 1) ^ 2 / (36 * K ^ 2 * (1 + M) ^ 2)))

/-- Definitional formula for `boundedRealPartSchlichtRadius`. -/
lemma boundedRealPartSchlichtRadius_def (K M : ℝ) :
    boundedRealPartSchlichtRadius K M =
      (2 * Real.sqrt 3 * K * (1 + M) / (K + 1)) *
        (1 + (36 * K ^ 2 * (1 + M) ^ 2 / (K + 1) ^ 2 - 1) *
          Real.log (1 - (K + 1) ^ 2 / (36 * K ^ 2 * (1 + M) ^ 2))) := rfl

/-- Strict positivity of `boundedRealPartRadius K M` for `0 < K` and `0 ≤ M`. -/
theorem boundedRealPartRadius_pos {K M : ℝ} (hK : 0 < K) (hM : 0 ≤ M) :
    0 < boundedRealPartRadius K M := by
  rw [boundedRealPartRadius_def]
  positivity

/-- Bridge expressing `boundedRealPartSchlichtRadius K M` in terms of
`boundedStretchSchlichtRadius` at the rescaled stretch bound $6K(1 + M) / (K + 1)$. -/
theorem boundedRealPartSchlichtRadius_eq {K M : ℝ} (hK : 0 < K) (hM : 0 ≤ M) :
    boundedRealPartSchlichtRadius K M =
      boundedStretchSchlichtRadius (6 * K * (1 + M) / (K + 1)) / Real.sqrt 3 := by
  have hK1 : K + 1 ≠ 0 := by linarith
  have hM1 : 1 + M ≠ 0 := by linarith
  have hs_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [boundedRealPartSchlichtRadius_def, boundedStretchSchlichtRadius_eq_mul]
  have hcoef : (6 * K * (1 + M) / (K + 1)) / Real.sqrt 3 =
      2 * Real.sqrt 3 * K * (1 + M) / (K + 1) := by
    field_simp [hK1, hs_ne]
    rw [hs_sq]
    ring
  have hsq_term : (6 * K * (1 + M) / (K + 1)) ^ 2 =
      36 * K ^ 2 * (1 + M) ^ 2 / (K + 1) ^ 2 := by
    rw [div_pow]
    ring
  have hinv_term : 1 / (6 * K * (1 + M) / (K + 1)) ^ 2 =
      (K + 1) ^ 2 / (36 * K ^ 2 * (1 + M) ^ 2) := by
    field_simp [hK.ne', hK1, hM1]
    norm_num
  rw [hinv_term, hsq_term, ← hcoef]
  ring

/-- Strict positivity of `boundedRealPartSchlichtRadius K M` for `1 ≤ K` and `0 ≤ M`. -/
theorem boundedRealPartSchlichtRadius_pos {K M : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M) :
    0 < boundedRealPartSchlichtRadius K M := by
  have hK_pos : 0 < K := by linarith
  have hK1_pos : 0 < K + 1 := by linarith
  rw [boundedRealPartSchlichtRadius_eq hK_pos hM]
  have hMP_gt : 1 < 6 * K * (1 + M) / (K + 1) := by
    rw [one_lt_div hK1_pos]
    nlinarith
  exact div_pos (boundedStretchSchlichtRadius_pos hMP_gt) (Real.sqrt_pos.mpr (by norm_num))

/-- Rescaling-optimization characterization: over $C \in (1, \infty)$, the parametric univalence
radius $\frac{(K + 1)(C^2 - 1)}{4K(1 + M)C^3}$ attains its global maximum
`boundedRealPartRadius K M` at $C = \sqrt{3}$. -/
theorem isGreatest_boundedRealPartRadius_param {K M : ℝ} (hK : 0 < K) (hM : 0 ≤ M) :
    IsGreatest
      ((fun C : ℝ ↦ (K + 1) / (4 * K * (1 + M)) * rescaleScaleOpt C) '' Set.Ioi 1)
      (boundedRealPartRadius K M) := by
  have hcoef_pos : 0 < (K + 1) / (4 * K * (1 + M)) := by positivity
  have hM1 : 1 + M ≠ 0 := by linarith
  have hs_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  obtain ⟨⟨C₀, hC₀, hval₀⟩, hmax⟩ := isGreatest_rescaleScaleOpt_Ioi_one
  have hmul_eq : (K + 1) / (4 * K * (1 + M)) * (2 / (3 * Real.sqrt 3)) =
      boundedRealPartRadius K M := by
    rw [boundedRealPartRadius_def]
    field_simp [hK.ne', hM1, hs_ne]
    ring
  refine ⟨⟨C₀, hC₀, by dsimp only; rw [hval₀, hmul_eq]⟩, ?_⟩
  rintro _ ⟨C, hC, rfl⟩
  rw [← hmul_eq]
  exact mul_le_mul_of_nonneg_left (hmax ⟨C, hC, rfl⟩) hcoef_pos.le

/-- **Colonna parameter-consistency bound**: if $f = h + \overline{g}$ is a $K$-quasiregular
harmonic mapping on the unit disk with $\lambda_f(0) = 1$ and $|\mathrm{Re}\,h(z)| \le M$ on
`Metric.ball 0 1`, then $\pi / 4 \le M$. -/
theorem pi_div_four_le_of_abs_re_analytic_le
    {K M : ℝ} {f h g : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hre : ∀ z ∈ ball (0 : ℂ) 1, |(h z).re| ≤ M) :
    Real.pi / 4 ≤ M := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have h1_le_dh0 : 1 ≤ ‖deriv h 0‖ := by
    have hle := minDirectionalStretch_le_norm_planarWirtingerDeriv hqr.2.1 h0
    rwa [hlam0, planarWirtingerDeriv_eq_of_eqOn_add_conj isOpen_ball hh hg hfg h0] at hle
  have hcol := one_sub_norm_sq_mul_norm_deriv_le_four_mul_div_pi_of_abs_re_le hh hre h0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    one_mul] at hcol
  have h1_le_div : 1 ≤ 4 * M / Real.pi := h1_le_dh0.trans hcol
  have hpi_le : Real.pi ≤ 4 * M := by
    simpa only [one_mul] using (le_div_iff₀ Real.pi_pos).mp h1_le_div
  linarith

/-- Carathéodory derivative distortion bound $|h'(z)| \le 2(1 + M) / (1 - |z|^2)$ on
`Metric.ball 0 1` for holomorphic $h$ satisfying $|\mathrm{Re}\,h(z)| \le M < 1$, obtained via
$p(z) = 1 - h(z)$. -/
theorem norm_deriv_le_two_mul_one_add_div_of_abs_re_le
    {h : ℂ → ℂ} {M : ℝ} {z : ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hM1 : M < 1)
    (hre : ∀ w ∈ ball (0 : ℂ) 1, |(h w).re| ≤ M)
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv h z‖ ≤ 2 * (1 + M) / (1 - ‖z‖ ^ 2) := by
  let p : ℂ → ℂ := fun w ↦ 1 - h w
  have hp_carath : IsCaratheodoryOnDisc p := by
    rw [isCaratheodoryOnDisc_iff]
    refine ⟨(differentiableOn_const 1).sub hh, fun w hw ↦ ?_⟩
    have hw_re : (h w).re ≤ M := (abs_le.mp (hre w hw)).2
    have hpos : 0 < 1 - M := sub_pos.mpr hM1
    change 0 ≤ (1 - h w).re
    rw [sub_re, one_re]
    linarith
  have hderiv_p : deriv p z = -deriv h z := by
    have hhz : HasDerivAt h (deriv h z) z :=
      (hh.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hpz : HasDerivAt p (0 - deriv h z) z := (hasDerivAt_const z (1 : ℂ)).sub hhz
    simpa only [zero_sub] using hpz.deriv
  have hdist := hp_carath.norm_deriv_le_two_mul_re_div_one_sub_norm_sq hz
  rw [hderiv_p, norm_neg] at hdist
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hp_re_le : (p z).re ≤ 1 + M := by
    have hz_re : -M ≤ (h z).re := (abs_le.mp (hre z hz)).1
    change (1 - h z).re ≤ 1 + M
    rw [sub_re, one_re]
    linarith
  refine hdist.trans ?_
  exact div_le_div_of_nonneg_right (by linarith) hden_pos.le

private lemma injOn_and_isSchlichtDisk_of_dilatation_and_deriv_bound
    {K M : ℝ} {f h g : ℂ → ℂ}
    (hK : 1 ≤ K)
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hdil : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ ((K - 1) / (K + 1)) * ‖deriv h z‖)
    (hM0 : 0 ≤ M)
    (hderiv : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ ≤ 2 * (1 + M) / (1 - ‖z‖ ^ 2)) :
    Set.InjOn f (ball (0 : ℂ) (boundedRealPartRadius K M)) ∧
      ball (0 : ℂ) (boundedRealPartSchlichtRadius K M) ⊆
        f '' ball (0 : ℂ) (boundedRealPartRadius K M) ∧
      IsSchlichtDisk f 0 (boundedRealPartSchlichtRadius K M) := by
  have hK_pos : 0 < K := by linarith
  have hK1_pos : 0 < K + 1 := by linarith
  have hM1_pos : 0 < 1 + M := by linarith
  set L : ℝ := 4 * K * (1 + M) / (K + 1)
  have hmax : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ L / (1 - ‖z‖ ^ 2) := by
    intro z hz
    have hstretch : maxDirectionalStretch f z ≤ (2 * K / (K + 1)) * ‖deriv h z‖ := by
      rw [maxDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh hg hfg hz]
      have hsum : ‖deriv h z‖ + ‖deriv g z‖ ≤
          ‖deriv h z‖ + ((K - 1) / (K + 1)) * ‖deriv h z‖ := by
        linarith [hdil z hz]
      refine hsum.trans_eq ?_
      field_simp [hK1_pos.ne']
      ring
    refine hstretch.trans ?_
    calc
      (2 * K / (K + 1)) * ‖deriv h z‖
          ≤ (2 * K / (K + 1)) * (2 * (1 + M) / (1 - ‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hderiv z hz) (by positivity)
      _ = L / (1 - ‖z‖ ^ 2) := by dsimp only [L]; ring
  obtain ⟨_, _, hinj, hcov, hsch⟩ :=
    injOn_and_isSchlichtDisk_of_hyperbolic_maxDirectionalStretch hf hf0 hlam0 hmax
  have hr_eq : 2 / (3 * Real.sqrt 3 * L) = boundedRealPartRadius K M := by
    dsimp only [L]
    rw [boundedRealPartRadius_def]
    field_simp [hK_pos.ne', hK1_pos.ne', hM1_pos.ne',
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    ring
  have h3L2 : 3 * L / 2 = 6 * K * (1 + M) / (K + 1) := by dsimp only [L]; ring
  have hsch_eq : boundedStretchSchlichtRadius (3 * L / 2) / Real.sqrt 3 =
      boundedRealPartSchlichtRadius K M := by
    rw [h3L2, ← boundedRealPartSchlichtRadius_eq hK_pos hM0]
  rw [hr_eq] at hinj hcov
  rw [hsch_eq] at hcov hsch
  exact ⟨hinj, hcov, hsch⟩

/-- **Landau-type theorem for $K$-quasiregular harmonic mappings with bounded analytic real part**
($0 \le M < 1$): if $f = h + \overline{g}$ is $K$-quasiregular harmonic on `Metric.ball 0 1` with
$f(0) = 0$, $\lambda_f(0) = 1$, and $|\mathrm{Re}\,h(z)| \le M$ on `Metric.ball 0 1`
($0 \le M < 1$), then $f$ is injective on `Metric.ball 0 (boundedRealPartRadius K M)` and its image
contains the schlicht disk `Metric.ball 0 (boundedRealPartSchlichtRadius K M)`. -/
theorem injOn_and_isSchlichtDisk_of_abs_re_analytic_le
    {K M : ℝ} {f h g : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hM0 : 0 ≤ M) (hM1 : M < 1)
    (hre : ∀ z ∈ ball (0 : ℂ) 1, |(h z).re| ≤ M) :
    Set.InjOn f (ball (0 : ℂ) (boundedRealPartRadius K M)) ∧
      ball (0 : ℂ) (boundedRealPartSchlichtRadius K M) ⊆
        f '' ball (0 : ℂ) (boundedRealPartRadius K M) ∧
      IsSchlichtDisk f 0 (boundedRealPartSchlichtRadius K M) :=
  injOn_and_isSchlichtDisk_of_dilatation_and_deriv_bound hqr.1 hqr.2.2.1 hf0 hlam0 hh hg hfg
    (fun z hz ↦
      norm_deriv_le_of_isQuasiregularHarmonicOn_add_conj isOpen_ball hqr hh hg hfg (z := z) hz)
    hM0 (fun z hz ↦ norm_deriv_le_two_mul_one_add_div_of_abs_re_le hh hM1 hre (z := z) hz)

/-- **Generalized bounded-real-part Landau-type theorem for arbitrary $M \ge 0$**: removing the
upper restriction $M < 1$, Colonna's strip Schwarz--Pick bound
$|h'(z)| \le \frac{4M}{\pi(1 - |z|^2)} \le \frac{2(1 + M)}{1 - |z|^2}$ yields the same univalence
radius `boundedRealPartRadius K M` and schlicht radius `boundedRealPartSchlichtRadius K M` for
all $M \ge 0$. -/
theorem injOn_and_isSchlichtDisk_of_abs_re_analytic_le_of_nonneg
    {K M : ℝ} {f h g : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hM0 : 0 ≤ M)
    (hre : ∀ z ∈ ball (0 : ℂ) 1, |(h z).re| ≤ M) :
    Set.InjOn f (ball (0 : ℂ) (boundedRealPartRadius K M)) ∧
      ball (0 : ℂ) (boundedRealPartSchlichtRadius K M) ⊆
        f '' ball (0 : ℂ) (boundedRealPartRadius K M) ∧
      IsSchlichtDisk f 0 (boundedRealPartSchlichtRadius K M) := by
  refine injOn_and_isSchlichtDisk_of_dilatation_and_deriv_bound hqr.1 hqr.2.2.1 hf0 hlam0 hh hg hfg
    (fun z hz ↦
      norm_deriv_le_of_isQuasiregularHarmonicOn_add_conj isOpen_ball hqr hh hg hfg (z := z) hz)
    hM0 (fun z hz ↦ ?_)
  have hcol := norm_deriv_le_four_mul_div_pi_of_abs_re_le hh hre hz
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have h4M_le : 4 * M / Real.pi ≤ 2 * (1 + M) := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  rw [← div_div] at hcol
  exact hcol.trans (div_le_div_of_nonneg_right h4M_le hden_pos.le)

end BoundedRealPart

/-! ### Section 2: Non-Vacuity Witness for Bounded Analytic Real Part ($K = 3 / 2$) -/

section Example31

/-- Analytic vertical-strip mapping $h(z) = \frac{5}{8} i \log\frac{1 + z}{1 - z}$ mapping the open
unit disk conformally onto $\{w \in \mathbb{C} : |\mathrm{Re}\,w| < 5\pi / 16\}$. -/
@[expose] noncomputable def example31Analytic (z : ℂ) : ℂ :=
  (5 / 8 : ℂ) * I * Complex.log ((1 + z) / (1 - z))

/-- Function-level unfolding of `example31Analytic`. -/
lemma example31Analytic_def :
    example31Analytic = fun z ↦ (5 / 8 : ℂ) * I * Complex.log ((1 + z) / (1 - z)) := rfl

/-- Pointwise evaluation of `example31Analytic`. -/
@[simp, grind =]
lemma example31Analytic_apply (z : ℂ) :
    example31Analytic z = (5 / 8 : ℂ) * I * Complex.log ((1 + z) / (1 - z)) := rfl

/-- The $3 / 2$-quasiregular harmonic mapping
$f(z) = h(z) + \overline{\frac{1}{5} h(z)}$ with $h = \mathrm{example31Analytic}$. -/
@[expose] noncomputable def example31Mapping (z : ℂ) : ℂ :=
  example31Analytic z + conj ((1 / 5 : ℂ) * example31Analytic z)

/-- Function-level unfolding of `example31Mapping`. -/
lemma example31Mapping_def :
    example31Mapping =
      fun z ↦ example31Analytic z + conj ((1 / 5 : ℂ) * example31Analytic z) := rfl

/-- Pointwise evaluation of `example31Mapping`. -/
@[simp, grind =]
lemma example31Mapping_apply (z : ℂ) :
    example31Mapping z =
      example31Analytic z + conj ((1 / 5 : ℂ) * example31Analytic z) := rfl

/-- `example31Analytic 0 = 0`. -/
theorem example31Analytic_zero : example31Analytic 0 = 0 := by
  simp [example31Analytic_apply]

/-- `example31Mapping 0 = 0`. -/
theorem example31Mapping_zero : example31Mapping 0 = 0 := by
  simp [example31Mapping_apply]

/-- Explicit complex derivative `HasDerivAt example31Analytic ((5 / 4 : ℂ) * I / (1 - z ^ 2)) z`
for `z ∈ Metric.ball 0 1`. -/
theorem hasDerivAt_example31Analytic {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt example31Analytic ((5 / 4 : ℂ) * I / (1 - z ^ 2)) z := by
  refine ((hasDerivAt_clog_add_div_sub hz).const_mul ((5 / 8 : ℂ) * I)).congr_deriv ?_
  ring

/-- `example31Analytic` is holomorphic on `Metric.ball 0 1`. -/
theorem differentiableOn_example31Analytic :
    DifferentiableOn ℂ example31Analytic (ball (0 : ℂ) 1) :=
  fun _ hz ↦ (hasDerivAt_example31Analytic hz).differentiableAt.differentiableWithinAt

/-- Explicit derivative evaluation `deriv example31Analytic z = (5 / 4 : ℂ) * I / (1 - z ^ 2)` on
`Metric.ball 0 1`. -/
theorem deriv_example31Analytic {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv example31Analytic z = (5 / 4 : ℂ) * I / (1 - z ^ 2) :=
  (hasDerivAt_example31Analytic hz).deriv

/-- `example31Mapping` is a `(3 / 2)`-quasiregular harmonic mapping on `Metric.ball 0 1`. -/
theorem isQuasiregularHarmonicOn_example31Mapping :
    IsQuasiregularHarmonicOn (3 / 2) example31Mapping (ball (0 : ℂ) 1) := by
  refine isQuasiregularHarmonicOn_add_conj_const_mul (K := 3 / 2) (k := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    differentiableOn_example31Analytic (fun z _ ↦ by rw [example31Mapping_apply]; push_cast; rfl)
    fun z hz ↦ ?_
  rw [deriv_example31Analytic hz]
  exact div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (one_sub_sq_ne_zero_of_mem_ball hz)

/-- Normalization `minDirectionalStretch example31Mapping 0 = 1` at the origin. -/
theorem minDirectionalStretch_example31Mapping_zero :
    minDirectionalStretch example31Mapping 0 = 1 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hh0 : DifferentiableAt ℂ example31Analytic 0 :=
    differentiableOn_example31Analytic.differentiableAt (isOpen_ball.mem_nhds h0)
  have hg0 : DifferentiableAt ℂ (fun z ↦ (1 / 5 : ℂ) * example31Analytic z) 0 :=
    hh0.const_mul (1 / 5 : ℂ)
  have hdg0 : deriv (fun z ↦ (1 / 5 : ℂ) * example31Analytic z) 0 =
      (1 / 5 : ℂ) * deriv example31Analytic 0 :=
    (hh0.hasDerivAt.const_mul (1 / 5 : ℂ)).deriv
  rw [example31Mapping_def, minDirectionalStretch_add_conj hh0 hg0, hdg0,
    deriv_example31Analytic h0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, div_one, norm_mul,
    norm_div, Complex.norm_ofNat, norm_I, mul_one, norm_one]
  norm_num

/-- Strict vertical-strip bound `|(example31Analytic z).re| < 5 * Real.pi / 16` for every
`z ∈ Metric.ball 0 1`, together with `5 * Real.pi / 16 < 1`. -/
theorem abs_re_example31Analytic_lt {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    |(example31Analytic z).re| < 5 * Real.pi / 16 ∧ 5 * Real.pi / 16 < 1 := by
  have hre_eq : (example31Analytic z).re = -(5 / 8) * ((1 + z) / (1 - z)).arg := by
    have hcast : (5 / 8 : ℂ) = ((5 / 8 : ℝ) : ℂ) := by push_cast; rfl
    rw [example31Analytic_apply, hcast, ofReal_mul_I_mul_log_re]
  refine ⟨?_, by linarith [Real.pi_lt_d2]⟩
  rw [hre_eq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 8)]
  linarith [abs_arg_add_div_sub_lt hz]

/-- Concrete instantiation of the bounded-real-part Landau-type theorem on `example31Mapping` with
$K = 3 / 2$ and $M = 5\pi / 16 < 1$. -/
theorem injOn_and_isSchlichtDisk_example31Mapping :
    Set.InjOn example31Mapping
        (ball (0 : ℂ) (boundedRealPartRadius (3 / 2) (5 * Real.pi / 16))) ∧
      ball (0 : ℂ) (boundedRealPartSchlichtRadius (3 / 2) (5 * Real.pi / 16)) ⊆
        example31Mapping ''
          ball (0 : ℂ) (boundedRealPartRadius (3 / 2) (5 * Real.pi / 16)) ∧
      IsSchlichtDisk example31Mapping 0
        (boundedRealPartSchlichtRadius (3 / 2) (5 * Real.pi / 16)) := by
  refine injOn_and_isSchlichtDisk_of_abs_re_analytic_le
    isQuasiregularHarmonicOn_example31Mapping
    example31Mapping_zero
    minDirectionalStretch_example31Mapping_zero
    differentiableOn_example31Analytic
    (differentiableOn_example31Analytic.const_mul (1 / 5 : ℂ))
    (fun z _ ↦ rfl)
    (by positivity)
    (by linarith [Real.pi_lt_d2])
    (fun z hz ↦ (abs_re_example31Analytic_lt hz).1.le)

/-- Expanded conjugated form of `example31Mapping`: because $\overline{i} = -i$,
$h(z) + \overline{\frac{1}{5} h(z)} =
\frac{5}{8} i \log\frac{1+z}{1-z} - \frac{1}{8} i \overline{\log\frac{1+z}{1-z}}$. -/
theorem example31Mapping_eq_sub_conj (z : ℂ) :
    example31Mapping z =
      (5 / 8 : ℂ) * I * Complex.log ((1 + z) / (1 - z)) -
        (1 / 8 : ℂ) * I * conj (Complex.log ((1 + z) / (1 - z))) := by
  rw [example31Mapping_apply, example31Analytic_apply]
  simp only [map_mul, map_div₀, map_ofNat, map_one, conj_I]
  ring

/-- The right-hand side
$\frac{5}{8} i \log\frac{1+z}{1-z} + \frac{1}{8} i \overline{\log\frac{1+z}{1-z}}$
corresponding to $g(z) = -\frac{1}{5} h(z)$ rather than $g(z) = \frac{1}{5} h(z)$. -/
@[expose] noncomputable def example31PrintedMapping (z : ℂ) : ℂ :=
  (5 / 8 : ℂ) * I * Complex.log ((1 + z) / (1 - z)) +
    (1 / 8 : ℂ) * I * conj (Complex.log ((1 + z) / (1 - z)))

/-- Function-level unfolding of `example31PrintedMapping`. -/
lemma example31PrintedMapping_def :
    example31PrintedMapping =
      fun z ↦
        (5 / 8 : ℂ) * I * Complex.log ((1 + z) / (1 - z)) +
          (1 / 8 : ℂ) * I * conj (Complex.log ((1 + z) / (1 - z))) := rfl

/-- Pointwise evaluation of `example31PrintedMapping`. -/
@[simp, grind =]
lemma example31PrintedMapping_apply (z : ℂ) :
    example31PrintedMapping z =
      (5 / 8 : ℂ) * I * Complex.log ((1 + z) / (1 - z)) +
        (1 / 8 : ℂ) * I * conj (Complex.log ((1 + z) / (1 - z))) := rfl

/-- `example31PrintedMapping` equals `h(z) + conj (-(1 / 5) * h(z))` with
`h = example31Analytic`. -/
theorem example31PrintedMapping_eq_add_conj_neg (z : ℂ) :
    example31PrintedMapping z =
      example31Analytic z + conj (-(1 / 5 : ℂ) * example31Analytic z) := by
  rw [example31PrintedMapping_apply, example31Analytic_apply]
  simp only [map_neg, map_mul, map_div₀, map_ofNat, map_one, conj_I]
  ring

/-- Counterexample at `z = 1 / 2 ∈ Metric.ball 0 1` refuting equality between
`example31Mapping` ($h + \overline{\frac{1}{5} h}$) and `example31PrintedMapping`
($\frac{5}{8} i \log\frac{1+z}{1-z} + \frac{1}{8} i \overline{\log\frac{1+z}{1-z}}$). -/
theorem example31Mapping_ne_printed_add_conj_at_half :
    (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 ∧
      example31Mapping (1 / 2 : ℂ) ≠ example31PrintedMapping (1 / 2 : ℂ) := by
  have hmem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  refine ⟨hmem, fun heq ↦ ?_⟩
  rw [example31Mapping_eq_sub_conj, example31PrintedMapping_apply] at heq
  have hfrac : (1 + (1 / 2 : ℂ)) / (1 - (1 / 2 : ℂ)) = ((3 : ℝ) : ℂ) := by
    push_cast; norm_num
  have hlog : Complex.log ((1 + (1 / 2 : ℂ)) / (1 - (1 / 2 : ℂ))) = (Real.log 3 : ℂ) := by
    rw [hfrac, ← ofReal_log (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hlog, conj_ofReal] at heq
  have hdiff : ((1 / 4 : ℂ) * I) * (Real.log 3 : ℂ) = 0 := by linear_combination -heq
  have hlog_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hne : ((1 / 4 : ℂ) * I) * (Real.log 3 : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (ofReal_ne_zero.mpr hlog_pos.ne')
  exact hne hdiff

/-- Companion verification that `example31PrintedMapping` (corresponding to $g = -\frac{1}{5} h$)
also satisfies $(3 / 2)$-quasiregular harmonicity, origin normalization, univalence on
`ball 0 (boundedRealPartRadius (3 / 2) (5 * Real.pi / 16))`, and schlicht-disk covering of radius
`boundedRealPartSchlichtRadius (3 / 2) (5 * Real.pi / 16)`. -/
theorem injOn_and_isSchlichtDisk_example31PrintedMapping :
    IsQuasiregularHarmonicOn (3 / 2) example31PrintedMapping (ball (0 : ℂ) 1) ∧
      example31PrintedMapping 0 = 0 ∧
      minDirectionalStretch example31PrintedMapping 0 = 1 ∧
      Set.InjOn example31PrintedMapping
        (ball (0 : ℂ) (boundedRealPartRadius (3 / 2) (5 * Real.pi / 16))) ∧
      ball (0 : ℂ) (boundedRealPartSchlichtRadius (3 / 2) (5 * Real.pi / 16)) ⊆
        example31PrintedMapping ''
          ball (0 : ℂ) (boundedRealPartRadius (3 / 2) (5 * Real.pi / 16)) ∧
      IsSchlichtDisk example31PrintedMapping 0
        (boundedRealPartSchlichtRadius (3 / 2) (5 * Real.pi / 16)) := by
  let g : ℂ → ℂ := fun z ↦ -(1 / 5 : ℂ) * example31Analytic z
  have hh_an : AnalyticOnNhd ℂ example31Analytic (ball (0 : ℂ) 1) :=
    differentiableOn_example31Analytic.analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := analyticOnNhd_const.mul hh_an
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hg_an.differentiableOn
  have hfg : ∀ z ∈ ball (0 : ℂ) 1, example31PrintedMapping z = example31Analytic z + conj (g z) :=
    fun z _ ↦ example31PrintedMapping_eq_add_conj_neg z
  have hderiv_g : ∀ z ∈ ball (0 : ℂ) 1, deriv g z = -(1 / 5 : ℂ) * deriv example31Analytic z :=
    fun z hz ↦
      ((differentiableOn_example31Analytic.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul (-(1 / 5 : ℂ))).deriv
  have hf_harm : HarmonicOnNhd example31PrintedMapping (ball (0 : ℂ) 1) := by
    intro z hz
    have hev : (fun w ↦ example31Analytic w + conj (g w)) =ᶠ[𝓝 z] example31PrintedMapping :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hfg w hw).symm
    exact (harmonicAt_congr_nhds hev).mp
      (harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an z hz)
  have hsense : IsSensePreservingOn example31PrintedMapping (ball (0 : ℂ) 1) := by
    intro z hz
    rw [planarWirtingerDeriv_eq_of_eqOn_add_conj isOpen_ball
        differentiableOn_example31Analytic hg_diff hfg hz,
      planarWirtingerDerivBar_eq_of_eqOn_add_conj isOpen_ball
        differentiableOn_example31Analytic hg_diff hfg hz,
      norm_conj, hderiv_g z hz, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    have hne : deriv example31Analytic z ≠ 0 := by
      rw [deriv_example31Analytic hz]
      exact div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (one_sub_sq_ne_zero_of_mem_ball hz)
    have hpos : 0 < ‖deriv example31Analytic z‖ := norm_pos_iff.mpr hne
    linarith
  have hqr : IsQuasiregularHarmonicOn (3 / 2) example31PrintedMapping (ball (0 : ℂ) 1) := by
    refine ⟨by norm_num, hsense, hf_harm, fun z hz ↦ ?_⟩
    rw [maxDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball
        differentiableOn_example31Analytic hg_diff hfg hz,
      minDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball
        differentiableOn_example31Analytic hg_diff hfg hz,
      hderiv_g z hz, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    have hnn : 0 ≤ ‖deriv example31Analytic z‖ := norm_nonneg _
    have hsub : 0 ≤ ‖deriv example31Analytic z‖ - 1 / 5 * ‖deriv example31Analytic z‖ := by
      linarith
    rw [abs_of_nonneg hsub]
    linarith
  have hf0 : example31PrintedMapping 0 = 0 := by
    rw [example31PrintedMapping_eq_add_conj_neg, example31Analytic_zero, mul_zero, map_zero,
      add_zero]
  have hmin0 : minDirectionalStretch example31PrintedMapping 0 = 1 := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    rw [minDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball
        differentiableOn_example31Analytic hg_diff hfg h0,
      hderiv_g 0 h0, deriv_example31Analytic h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, div_one,
      norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat, norm_I, mul_one]
    norm_num
  obtain ⟨hinj, hcov, hsch⟩ := injOn_and_isSchlichtDisk_of_abs_re_analytic_le
    hqr hf0 hmin0 differentiableOn_example31Analytic hg_diff hfg
    (by positivity) (by linarith [Real.pi_lt_d2])
    (fun z hz ↦ (abs_re_example31Analytic_lt hz).1.le)
  exact ⟨hqr, hf0, hmin0, hinj, hcov, hsch⟩

end Example31

/-! ### Section 3: Holomorphic Bounded-Real-Part Corollary and Sharp Witness -/

section HolomorphicBoundedRealPart

/-- Univalence radius $r_{10}(M) = \frac{1}{3\sqrt{3}(1 + M)}$ for an analytic function $f$ on the
unit disk with $f(0) = 0$, $f'(0) = 1$, and $|\mathrm{Re}\,f(z)| \le M$. -/
@[expose] noncomputable def holomorphicBoundedRealPartRadius (M : ℝ) : ℝ :=
  1 / (3 * Real.sqrt 3 * (1 + M))

/-- Definitional formula for `holomorphicBoundedRealPartRadius`. -/
lemma holomorphicBoundedRealPartRadius_def (M : ℝ) :
    holomorphicBoundedRealPartRadius M = 1 / (3 * Real.sqrt 3 * (1 + M)) := rfl

/-- Schlicht-disk radius
$r_{11}(M) = \sqrt{3}(1 + M)\Bigl(1 + \bigl(9(1 + M)^2 - 1\bigr)
\log\bigl(1 - \frac{1}{9(1 + M)^2}\bigr)\Bigr)$
for an analytic function $f$ on the unit disk with $f(0) = 0$, $f'(0) = 1$, and
$|\mathrm{Re}\,f(z)| \le M$. -/
@[expose] noncomputable def holomorphicBoundedRealPartSchlichtRadius (M : ℝ) : ℝ :=
  Real.sqrt 3 * (1 + M) *
    (1 + (9 * (1 + M) ^ 2 - 1) * Real.log (1 - 1 / (9 * (1 + M) ^ 2)))

/-- Definitional formula for `holomorphicBoundedRealPartSchlichtRadius`. -/
lemma holomorphicBoundedRealPartSchlichtRadius_def (M : ℝ) :
    holomorphicBoundedRealPartSchlichtRadius M =
      Real.sqrt 3 * (1 + M) *
        (1 + (9 * (1 + M) ^ 2 - 1) * Real.log (1 - 1 / (9 * (1 + M) ^ 2))) := rfl

/-- Bridge `holomorphicBoundedRealPartRadius M = boundedRealPartRadius 1 M`. -/
theorem holomorphicBoundedRealPartRadius_eq_boundedRealPartRadius (M : ℝ) :
    holomorphicBoundedRealPartRadius M = boundedRealPartRadius 1 M := by
  rw [holomorphicBoundedRealPartRadius_def, boundedRealPartRadius_def]
  have hnum : (1 : ℝ) + 1 = 2 * 1 := by norm_num
  have hden : 6 * Real.sqrt 3 * 1 * (1 + M) = 2 * (3 * Real.sqrt 3 * (1 + M)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]

/-- Bridge `holomorphicBoundedRealPartSchlichtRadius M = boundedRealPartSchlichtRadius 1 M`. -/
theorem holomorphicBoundedRealPartSchlichtRadius_eq_boundedRealPartSchlichtRadius (M : ℝ) :
    holomorphicBoundedRealPartSchlichtRadius M = boundedRealPartSchlichtRadius 1 M := by
  rw [holomorphicBoundedRealPartSchlichtRadius_def, boundedRealPartSchlichtRadius_def]
  have h1 : 2 * Real.sqrt 3 * 1 * (1 + M) / (1 + 1) = Real.sqrt 3 * (1 + M) := by ring
  have h2 : 36 * (1 : ℝ) ^ 2 * (1 + M) ^ 2 / (1 + 1) ^ 2 - 1 = 9 * (1 + M) ^ 2 - 1 := by ring
  have h3 : ((1 : ℝ) + 1) ^ 2 / (36 * 1 ^ 2 * (1 + M) ^ 2) = 1 / (9 * (1 + M) ^ 2) := by
    have hnum : ((1 : ℝ) + 1) ^ 2 = 4 * 1 := by norm_num
    have hden : 36 * (1 : ℝ) ^ 2 * (1 + M) ^ 2 = 4 * (9 * (1 + M) ^ 2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  rw [h1, h2, h3]

/-- **Holomorphic bounded-real-part Landau-type corollary**: if $f$ is holomorphic on
`Metric.ball 0 1` with $f(0) = 0$, $f'(0) = 1$, and $|\mathrm{Re}\,f(z)| \le M$ on
`Metric.ball 0 1` ($0 \le M < 1$), then $\pi / 4 \le M$, $f$ is injective on
`Metric.ball 0 (holomorphicBoundedRealPartRadius M)`, and its image contains the schlicht disk
`Metric.ball 0 (holomorphicBoundedRealPartSchlichtRadius M)`. -/
theorem injOn_and_isSchlichtDisk_of_differentiableOn_of_abs_re_le
    {f : ℂ → ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hdf0 : deriv f 0 = 1)
    (hM0 : 0 ≤ M) (hM1 : M < 1)
    (hre : ∀ z ∈ ball (0 : ℂ) 1, |(f z).re| ≤ M) :
    Real.pi / 4 ≤ M ∧
      Set.InjOn f (ball (0 : ℂ) (holomorphicBoundedRealPartRadius M)) ∧
      ball (0 : ℂ) (holomorphicBoundedRealPartSchlichtRadius M) ⊆
        f '' ball (0 : ℂ) (holomorphicBoundedRealPartRadius M) ∧
      IsSchlichtDisk f 0 (holomorphicBoundedRealPartSchlichtRadius M) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hpi : Real.pi / 4 ≤ M := by
    have hcol := one_sub_norm_sq_mul_norm_deriv_le_four_mul_div_pi_of_abs_re_le hf hre h0
    rw [hdf0] at hcol
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      norm_one, mul_one] at hcol
    have hpi_le : Real.pi ≤ 4 * M := by
      simpa only [one_mul] using (le_div_iff₀ Real.pi_pos).mp hcol
    linarith
  have hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := hf.analyticOnNhd isOpen_ball
  have hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1) := by
    intro z hz
    have hev : (fun w ↦ f w + conj (0 : ℂ)) =ᶠ[𝓝 z] f :=
      Filter.Eventually.of_forall fun w ↦ by simp
    exact (harmonicAt_congr_nhds hev).mp
      (harmonicOnNhd_add_conj_of_analyticOnNhd hf_an analyticOnNhd_const z hz)
  have hlam0 : minDirectionalStretch f 0 = 1 := by
    have hd0 : DifferentiableAt ℂ f 0 := hf.differentiableAt (isOpen_ball.mem_nhds h0)
    rw [minDirectionalStretch_apply, planarWirtingerDeriv_of_differentiableAt hd0,
      planarWirtingerDerivBar_of_differentiableAt hd0, hdf0]
    norm_num
  have hmain := injOn_and_isSchlichtDisk_of_dilatation_and_deriv_bound
    (K := 1) (g := fun _ ↦ 0) le_rfl hf_harm hf0 hlam0 hf (differentiableOn_const 0)
    (fun z _ ↦ by simp) (fun z _ ↦ by simp) hM0
    (fun z hz ↦ norm_deriv_le_two_mul_one_add_div_of_abs_re_le hf hM1 hre (z := z) hz)
  rw [holomorphicBoundedRealPartRadius_eq_boundedRealPartRadius,
    holomorphicBoundedRealPartSchlichtRadius_eq_boundedRealPartSchlichtRadius]
  exact ⟨hpi, hmain⟩

/-- Extremal holomorphic vertical-strip witness
$f(z) = \frac{1}{2} i \log\frac{1 - iz}{1 + iz}$ attaining the sharp Colonna threshold
$M = \pi / 4 < 1$. -/
@[expose] noncomputable def corollary31Witness (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * I * Complex.log ((1 - I * z) / (1 + I * z))

/-- Function-level unfolding of `corollary31Witness`. -/
lemma corollary31Witness_def :
    corollary31Witness = fun z ↦ (1 / 2 : ℂ) * I * Complex.log ((1 - I * z) / (1 + I * z)) := rfl

/-- Pointwise evaluation of `corollary31Witness`. -/
@[simp, grind =]
lemma corollary31Witness_apply (z : ℂ) :
    corollary31Witness z = (1 / 2 : ℂ) * I * Complex.log ((1 - I * z) / (1 + I * z)) := rfl

private lemma neg_I_mul_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    -I * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, norm_neg, norm_I, one_mul]
  exact mem_ball_zero_iff.mp hz

/-- Explicit derivative `HasDerivAt corollary31Witness (1 / (1 + z ^ 2)) z` on `Metric.ball 0 1`. -/
theorem hasDerivAt_corollary31Witness {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt corollary31Witness (1 / (1 + z ^ 2)) z := by
  have hw : -I * z ∈ ball (0 : ℂ) 1 := neg_I_mul_mem_ball hz
  have hlin : HasDerivAt (fun u : ℂ ↦ -I * u) (-I) z := by
    simpa using (hasDerivAt_id z).const_mul (-I)
  have hcomp : HasDerivAt (fun u : ℂ ↦ Complex.log ((1 + -I * u) / (1 - -I * u)))
      (2 / (1 - (-I * z) ^ 2) * (-I)) z :=
    (hasDerivAt_clog_add_div_sub hw).comp z hlin
  have hfun : (fun u : ℂ ↦ (1 / 2 : ℂ) * I * Complex.log ((1 + -I * u) / (1 - -I * u))) =
      corollary31Witness := by
    ext u
    rw [corollary31Witness_apply]
    congr 2
    ring
  have htot := (hcomp.const_mul ((1 / 2 : ℂ) * I))
  rw [hfun] at htot
  refine htot.congr_deriv ?_
  have hsq : 1 - (-I * z) ^ 2 = 1 + z ^ 2 := by
    rw [mul_pow, neg_sq, I_sq]
    ring
  rw [hsq]
  have hI : (1 / 2 : ℂ) * I * (2 / (1 + z ^ 2) * -I) = -(I * I) * (1 / (1 + z ^ 2)) := by ring
  rw [hI, I_mul_I, neg_neg, one_mul]

/-- Verification of all hypotheses of the holomorphic bounded-real-part corollary on
`corollary31Witness` with sharp constant $M = \pi / 4 < 1$. -/
theorem corollary31Witness_spec :
    DifferentiableOn ℂ corollary31Witness (ball (0 : ℂ) 1) ∧
      corollary31Witness 0 = 0 ∧
      deriv corollary31Witness 0 = 1 ∧
      Real.pi / 4 < 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, |(corollary31Witness z).re| ≤ Real.pi / 4 := by
  have hdiff : DifferentiableOn ℂ corollary31Witness (ball (0 : ℂ) 1) :=
    fun _ hz ↦ (hasDerivAt_corollary31Witness hz).differentiableAt.differentiableWithinAt
  have h0 : corollary31Witness 0 = 0 := by simp [corollary31Witness_apply]
  have hd0 : deriv corollary31Witness 0 = 1 := by
    rw [(hasDerivAt_corollary31Witness (mem_ball_self zero_lt_one)).deriv]
    norm_num
  refine ⟨hdiff, h0, hd0, by linarith [Real.pi_lt_four], fun z hz ↦ ?_⟩
  have hw : -I * z ∈ ball (0 : ℂ) 1 := neg_I_mul_mem_ball hz
  have hquot_eq : (1 - I * z) / (1 + I * z) = (1 + -I * z) / (1 - -I * z) := by ring
  have hre_eq : (corollary31Witness z).re = -(1 / 2) * ((1 + -I * z) / (1 - -I * z)).arg := by
    have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [corollary31Witness_apply, hquot_eq, hcast, ofReal_mul_I_mul_log_re]
  rw [hre_eq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [abs_arg_add_div_sub_lt hw]

/-- Instantiation of the holomorphic bounded-real-part corollary on `corollary31Witness` at the
sharp threshold $M = \pi / 4$. -/
theorem injOn_and_isSchlichtDisk_corollary31Witness :
    Set.InjOn corollary31Witness
        (ball (0 : ℂ) (holomorphicBoundedRealPartRadius (Real.pi / 4))) ∧
      ball (0 : ℂ) (holomorphicBoundedRealPartSchlichtRadius (Real.pi / 4)) ⊆
        corollary31Witness ''
          ball (0 : ℂ) (holomorphicBoundedRealPartRadius (Real.pi / 4)) ∧
      IsSchlichtDisk corollary31Witness 0
        (holomorphicBoundedRealPartSchlichtRadius (Real.pi / 4)) := by
  obtain ⟨hdiff, h0, hd0, hpi1, hre⟩ := corollary31Witness_spec
  exact (injOn_and_isSchlichtDisk_of_differentiableOn_of_abs_re_le hdiff h0 hd0
    (by positivity) hpi1 hre).2

end HolomorphicBoundedRealPart

/-! ### Section 4: Landau-Type Theorem for Analytic Part in the Bloch Space -/

section BlochAnalyticPart

/-- Univalence radius $r_{12}(K, B) = \frac{K + 1}{3\sqrt{3}\,KB}$ for a $K$-quasiregular harmonic
mapping $f = h + \overline{g}$ whose analytic part $h$ has Bloch seminorm bounded by $B$. -/
@[expose] noncomputable def blochAnalyticRadius (K B : ℝ) : ℝ :=
  (K + 1) / (3 * Real.sqrt 3 * K * B)

/-- Definitional formula for `blochAnalyticRadius`. -/
lemma blochAnalyticRadius_def (K B : ℝ) :
    blochAnalyticRadius K B = (K + 1) / (3 * Real.sqrt 3 * K * B) := rfl

/-- Schlicht-disk radius
$r_{13}(K, B) = \frac{\sqrt{3}\,KB}{K + 1}\Bigl(1 + \bigl(\frac{9K^2B^2}{(K + 1)^2} - 1\bigr)
\log\bigl(1 - \frac{(K + 1)^2}{9K^2B^2}\bigr)\Bigr)$ for a $K$-quasiregular harmonic mapping
$f = h + \overline{g}$ whose analytic part $h$ has Bloch seminorm bounded by $B$. -/
@[expose] noncomputable def blochAnalyticSchlichtRadius (K B : ℝ) : ℝ :=
  (Real.sqrt 3 * K * B / (K + 1)) *
    (1 + (9 * K ^ 2 * B ^ 2 / (K + 1) ^ 2 - 1) *
      Real.log (1 - (K + 1) ^ 2 / (9 * K ^ 2 * B ^ 2)))

/-- Definitional formula for `blochAnalyticSchlichtRadius`. -/
lemma blochAnalyticSchlichtRadius_def (K B : ℝ) :
    blochAnalyticSchlichtRadius K B =
      (Real.sqrt 3 * K * B / (K + 1)) *
        (1 + (9 * K ^ 2 * B ^ 2 / (K + 1) ^ 2 - 1) *
          Real.log (1 - (K + 1) ^ 2 / (9 * K ^ 2 * B ^ 2))) := rfl

/-- Strict positivity of `blochAnalyticRadius K B` for `0 < K` and `0 < B`. -/
theorem blochAnalyticRadius_pos {K B : ℝ} (hK : 0 < K) (hB : 0 < B) :
    0 < blochAnalyticRadius K B := by
  rw [blochAnalyticRadius_def]
  positivity

/-- Bridge expressing `blochAnalyticSchlichtRadius K B` in terms of `boundedStretchSchlichtRadius`
at the rescaled stretch bound $3KB / (K + 1)$ for `0 < K` and `0 < B`. -/
theorem blochAnalyticSchlichtRadius_eq {K B : ℝ} (hK : 0 < K) (hB : 0 < B) :
    blochAnalyticSchlichtRadius K B =
      boundedStretchSchlichtRadius (3 * K * B / (K + 1)) / Real.sqrt 3 := by
  have hK1 : K + 1 ≠ 0 := by linarith
  have hs_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [blochAnalyticSchlichtRadius_def, boundedStretchSchlichtRadius_eq_mul]
  have hcoef : (3 * K * B / (K + 1)) / Real.sqrt 3 =
      Real.sqrt 3 * K * B / (K + 1) := by
    field_simp [hK1, hs_ne]
    rw [hs_sq]
  have hsq_term : (3 * K * B / (K + 1)) ^ 2 = 9 * K ^ 2 * B ^ 2 / (K + 1) ^ 2 := by
    rw [div_pow]
    ring
  have hinv_term : 1 / (3 * K * B / (K + 1)) ^ 2 =
      (K + 1) ^ 2 / (9 * K ^ 2 * B ^ 2) := by
    field_simp [hK.ne', hK1, hB.ne']
    norm_num
  rw [hinv_term, hsq_term, ← hcoef]
  ring

private lemma injOn_and_isSchlichtDisk_of_isBlochBoundedBy_of_pos
    {K B : ℝ} {f h g : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hB : 0 < B)
    (hbloch : IsBlochBoundedBy h B) :
    1 ≤ B ∧
      Set.InjOn f (ball (0 : ℂ) (blochAnalyticRadius K B)) ∧
      ball (0 : ℂ) (blochAnalyticSchlichtRadius K B) ⊆
        f '' ball (0 : ℂ) (blochAnalyticRadius K B) ∧
      IsSchlichtDisk f 0 (blochAnalyticSchlichtRadius K B) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hK_pos : 0 < K := by linarith [hqr.1]
  have hK1_pos : 0 < K + 1 := by linarith [hqr.1]
  have h1_le_B : 1 ≤ B := by
    have h1_dh0 : 1 ≤ ‖deriv h 0‖ := by
      have hle := minDirectionalStretch_le_norm_planarWirtingerDeriv hqr.2.1 h0
      rwa [hlam0, planarWirtingerDeriv_eq_of_eqOn_add_conj isOpen_ball hh hg hfg h0] at hle
    have hdh0_B : ‖deriv h 0‖ ≤ B := by simpa using hbloch 0 h0
    exact h1_dh0.trans hdh0_B
  set L : ℝ := 2 * K * B / (K + 1)
  have hmax : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ L / (1 - ‖z‖ ^ 2) := by
    intro z hz
    calc
      maxDirectionalStretch f z
          ≤ (2 * K / (K + 1)) * ‖deriv h z‖ :=
            maxDirectionalStretch_le_of_isQuasiregularHarmonicOn_add_conj
              isOpen_ball hqr hh hg hfg hz
      _ ≤ (2 * K / (K + 1)) * (B / (1 - ‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hbloch.norm_deriv_le hz) (by positivity)
      _ = L / (1 - ‖z‖ ^ 2) := by dsimp only [L]; ring
  obtain ⟨_, _, hinj, hcov, hsch⟩ :=
    injOn_and_isSchlichtDisk_of_hyperbolic_maxDirectionalStretch hqr.2.2.1 hf0 hlam0 hmax
  have hr_eq : 2 / (3 * Real.sqrt 3 * L) = blochAnalyticRadius K B := by
    dsimp only [L]
    rw [blochAnalyticRadius_def]
    field_simp [hK_pos.ne', hK1_pos.ne', hB.ne',
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  have h3L2 : 3 * L / 2 = 3 * K * B / (K + 1) := by dsimp only [L]; ring
  have hsch_eq : boundedStretchSchlichtRadius (3 * L / 2) / Real.sqrt 3 =
      blochAnalyticSchlichtRadius K B := by
    rw [h3L2, ← blochAnalyticSchlichtRadius_eq hK_pos hB]
  rw [hr_eq] at hinj hcov
  rw [hsch_eq] at hcov hsch
  exact ⟨h1_le_B, hinj, hcov, hsch⟩

/-- **Landau-type theorem for $K$-quasiregular harmonic mappings with Bloch analytic part**
(`Complex.IsBlochBoundedBy` form): if $f = h + \overline{g}$ is $K$-quasiregular harmonic on
`Metric.ball 0 1` with $f(0) = 0$, $\lambda_f(0) = 1$, and `IsBlochBoundedBy h B`, then $1 \le B$,
$f$ is injective on `Metric.ball 0 (blochAnalyticRadius K B)`, and its image contains the schlicht
disk `Metric.ball 0 (blochAnalyticSchlichtRadius K B)`. -/
theorem one_le_and_injOn_and_isSchlichtDisk_of_isBlochBoundedBy
    {K B : ℝ} {f h g : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hbloch : IsBlochBoundedBy h B) :
    1 ≤ B ∧
      Set.InjOn f (ball (0 : ℂ) (blochAnalyticRadius K B)) ∧
      ball (0 : ℂ) (blochAnalyticSchlichtRadius K B) ⊆
        f '' ball (0 : ℂ) (blochAnalyticRadius K B) ∧
      IsSchlichtDisk f 0 (blochAnalyticSchlichtRadius K B) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hB_pos : 0 < B := by
    have h1_dh0 : 1 ≤ ‖deriv h 0‖ := by
      have hle := minDirectionalStretch_le_norm_planarWirtingerDeriv hqr.2.1 h0
      rwa [hlam0, planarWirtingerDeriv_eq_of_eqOn_add_conj isOpen_ball hh hg hfg h0] at hle
    have hdh0_B : ‖deriv h 0‖ ≤ B := by simpa using hbloch 0 h0
    linarith
  exact injOn_and_isSchlichtDisk_of_isBlochBoundedBy_of_pos hqr hf0 hlam0 hh hg hfg hB_pos hbloch

/-- **Landau-type theorem for $K$-quasiregular harmonic mappings with Bloch analytic part**
(`Complex.blochSeminorm` supremum form): if $f = h + \overline{g}$ is $K$-quasiregular harmonic on
`Metric.ball 0 1` with $f(0) = 0$, $\lambda_f(0) = 1$, $0 < B$, and
$\sup_{z \in \mathbb{D}} (1 - |z|^2)|h'(z)| \le B$ (`BddAbove` and `blochSeminorm h ≤ B`), then
$1 \le B$, $f$ is injective on `Metric.ball 0 (blochAnalyticRadius K B)`, and its image contains
the schlicht disk `Metric.ball 0 (blochAnalyticSchlichtRadius K B)`. -/
theorem one_le_and_injOn_and_isSchlichtDisk_of_blochSeminorm_le
    {K B : ℝ} {f h g : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hB : 0 < B)
    (hbdd : BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖deriv h z‖) '' ball (0 : ℂ) 1))
    (hbloch : blochSeminorm h ≤ B) :
    1 ≤ B ∧
      Set.InjOn f (ball (0 : ℂ) (blochAnalyticRadius K B)) ∧
      ball (0 : ℂ) (blochAnalyticSchlichtRadius K B) ⊆
        f '' ball (0 : ℂ) (blochAnalyticRadius K B) ∧
      IsSchlichtDisk f 0 (blochAnalyticSchlichtRadius K B) :=
  injOn_and_isSchlichtDisk_of_isBlochBoundedBy_of_pos hqr hf0 hlam0 hh hg hfg hB
    (isBlochBoundedBy_iff_bddAbove_and_blochSeminorm_le.mpr ⟨hbdd, hbloch⟩)

end BlochAnalyticPart

/-! ### Section 5: Logarithmic Bloch Witness ($K = 3$, $B = 2$) and Strict Generality -/

section Example32AndStrictGenerality

/-- Analytic Bloch function $h(z) = \log\frac{1 + z}{1 - z}$ on the unit disk with exact Bloch
seminorm $2$. -/
@[expose] noncomputable def example32Analytic (z : ℂ) : ℂ :=
  Complex.log ((1 + z) / (1 - z))

/-- Function-level unfolding of `example32Analytic`. -/
lemma example32Analytic_def :
    example32Analytic = fun z ↦ Complex.log ((1 + z) / (1 - z)) := rfl

/-- Pointwise evaluation of `example32Analytic`. -/
@[simp, grind =]
lemma example32Analytic_apply (z : ℂ) :
    example32Analytic z = Complex.log ((1 + z) / (1 - z)) := rfl

/-- The $3$-quasiregular harmonic mapping
$f(z) = \log\frac{1 + z}{1 - z} + \frac{1}{2}\overline{\log\frac{1 + z}{1 - z}}$. -/
@[expose] noncomputable def example32Mapping (z : ℂ) : ℂ :=
  example32Analytic z + conj ((1 / 2 : ℂ) * example32Analytic z)

/-- Function-level unfolding of `example32Mapping`. -/
lemma example32Mapping_def :
    example32Mapping =
      fun z ↦ example32Analytic z + conj ((1 / 2 : ℂ) * example32Analytic z) := rfl

/-- Pointwise evaluation of `example32Mapping`. -/
@[simp, grind =]
lemma example32Mapping_apply (z : ℂ) :
    example32Mapping z =
      example32Analytic z + conj ((1 / 2 : ℂ) * example32Analytic z) := rfl

/-- `example32Analytic 0 = 0`. -/
theorem example32Analytic_zero : example32Analytic 0 = 0 := by
  simp [example32Analytic_apply]

/-- `example32Mapping 0 = 0`. -/
theorem example32Mapping_zero : example32Mapping 0 = 0 := by
  simp [example32Mapping_apply]

/-- Explicit complex derivative `HasDerivAt example32Analytic (2 / (1 - z ^ 2)) z` on
`Metric.ball 0 1`. -/
theorem hasDerivAt_example32Analytic {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt example32Analytic (2 / (1 - z ^ 2)) z :=
  hasDerivAt_clog_add_div_sub hz

/-- `example32Analytic` is holomorphic on `Metric.ball 0 1`. -/
theorem differentiableOn_example32Analytic :
    DifferentiableOn ℂ example32Analytic (ball (0 : ℂ) 1) :=
  fun _ hz ↦ (hasDerivAt_example32Analytic hz).differentiableAt.differentiableWithinAt

/-- Explicit derivative evaluation `deriv example32Analytic z = 2 / (1 - z ^ 2)` on
`Metric.ball 0 1`. -/
theorem deriv_example32Analytic {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv example32Analytic z = 2 / (1 - z ^ 2) :=
  (hasDerivAt_example32Analytic hz).deriv

/-- `example32Analytic` belongs to the Bloch space with Bloch bound `2`. -/
theorem isBlochBoundedBy_example32Analytic : IsBlochBoundedBy example32Analytic 2 := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hden_ge : 1 - ‖z‖ ^ 2 ≤ ‖1 - z ^ 2‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (z ^ 2)
    simpa only [norm_one, norm_pow] using hrev
  rw [deriv_example32Analytic hz, norm_div, Complex.norm_ofNat]
  calc
    (1 - ‖z‖ ^ 2) * (2 / ‖1 - z ^ 2‖)
        ≤ (1 - ‖z‖ ^ 2) * (2 / (1 - ‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_two h1z2_pos hden_ge)
            h1z2_pos.le
    _ = 2 := mul_div_cancel₀ 2 h1z2_pos.ne'

/-- Exact analytic Bloch seminorm `blochSeminorm example32Analytic = 2`, attained at the origin. -/
theorem blochSeminorm_example32Analytic : blochSeminorm example32Analytic = 2 := by
  obtain ⟨hbdd, hle⟩ :=
    isBlochBoundedBy_iff_bddAbove_and_blochSeminorm_le.mp isBlochBoundedBy_example32Analytic
  refine le_antisymm hle ?_
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hval0 : (1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv example32Analytic 0‖ = 2 := by
    rw [deriv_example32Analytic h0]
    norm_num
  exact le_csSup hbdd ⟨0, h0, hval0⟩

/-- `example32Mapping` is a `3`-quasiregular harmonic mapping on `Metric.ball 0 1`. -/
theorem isQuasiregularHarmonicOn_example32Mapping :
    IsQuasiregularHarmonicOn 3 example32Mapping (ball (0 : ℂ) 1) := by
  refine isQuasiregularHarmonicOn_add_conj_const_mul (K := 3) (k := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    differentiableOn_example32Analytic (fun z _ ↦ by rw [example32Mapping_apply]; push_cast; rfl)
    fun z hz ↦ ?_
  rw [deriv_example32Analytic hz]
  exact div_ne_zero two_ne_zero (one_sub_sq_ne_zero_of_mem_ball hz)

/-- Normalization `minDirectionalStretch example32Mapping 0 = 1` at the origin. -/
theorem minDirectionalStretch_example32Mapping_zero :
    minDirectionalStretch example32Mapping 0 = 1 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hh0 : DifferentiableAt ℂ example32Analytic 0 :=
    differentiableOn_example32Analytic.differentiableAt (isOpen_ball.mem_nhds h0)
  have hg0 : DifferentiableAt ℂ (fun z ↦ (1 / 2 : ℂ) * example32Analytic z) 0 :=
    hh0.const_mul (1 / 2 : ℂ)
  have hdg0 : deriv (fun z ↦ (1 / 2 : ℂ) * example32Analytic z) 0 =
      (1 / 2 : ℂ) * deriv example32Analytic 0 :=
    (hh0.hasDerivAt.const_mul (1 / 2 : ℂ)).deriv
  rw [example32Mapping_def, minDirectionalStretch_add_conj hh0 hg0, hdg0,
    deriv_example32Analytic h0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, div_one, norm_mul,
    norm_div, norm_one, Complex.norm_ofNat]
  norm_num

/-- Exact evaluation `blochAnalyticRadius 3 2 = 2 / (9 * Real.sqrt 3)`. -/
theorem blochAnalyticRadius_three_two :
    blochAnalyticRadius 3 2 = 2 / (9 * Real.sqrt 3) := by
  rw [blochAnalyticRadius_def]
  ring

/-- Exact evaluation
`blochAnalyticSchlichtRadius 3 2 = (3 * Real.sqrt 3 / 2) * (1 + (77 / 4) * Real.log (77 / 81))`. -/
theorem blochAnalyticSchlichtRadius_three_two :
    blochAnalyticSchlichtRadius 3 2 =
      (3 * Real.sqrt 3 / 2) * (1 + (77 / 4) * Real.log (77 / 81)) := by
  rw [blochAnalyticSchlichtRadius_def]
  congr 1
  · ring
  · have h1 : (9 : ℝ) * 3 ^ 2 * 2 ^ 2 / (3 + 1) ^ 2 - 1 = 77 / 4 := by norm_num
    have h2 : (1 : ℝ) - (3 + 1) ^ 2 / (9 * 3 ^ 2 * 2 ^ 2) = 77 / 81 := by norm_num
    rw [h1, h2]

/-- Instantiation of the Bloch-space Landau-type theorem on `example32Mapping` ($K = 3$, $B = 2$)
with simplified univalence radius `2 / (9 * Real.sqrt 3)` and schlicht-disk radius
`(3 * Real.sqrt 3 / 2) * (1 + (77 / 4) * Real.log (77 / 81))`. -/
theorem injOn_and_isSchlichtDisk_example32Mapping :
    Set.InjOn example32Mapping (ball (0 : ℂ) (2 / (9 * Real.sqrt 3))) ∧
      ball (0 : ℂ) ((3 * Real.sqrt 3 / 2) * (1 + (77 / 4) * Real.log (77 / 81))) ⊆
        example32Mapping '' ball (0 : ℂ) (2 / (9 * Real.sqrt 3)) ∧
      IsSchlichtDisk example32Mapping 0
        ((3 * Real.sqrt 3 / 2) * (1 + (77 / 4) * Real.log (77 / 81))) := by
  have h := (one_le_and_injOn_and_isSchlichtDisk_of_isBlochBoundedBy
    isQuasiregularHarmonicOn_example32Mapping
    example32Mapping_zero
    minDirectionalStretch_example32Mapping_zero
    differentiableOn_example32Analytic
    (differentiableOn_example32Analytic.const_mul (1 / 2 : ℂ))
    (fun z _ ↦ rfl)
    isBlochBoundedBy_example32Analytic).2
  rwa [blochAnalyticRadius_three_two, blochAnalyticSchlichtRadius_three_two] at h

/-- **Strict generality of the Bloch-space hypothesis**: for
$h(z) = \log\frac{1 + z}{1 - z}$ (`example32Analytic`),
(i) $h$ is unbounded in norm on `Metric.ball 0 1`,
(ii) $h'$ is unbounded in norm on `Metric.ball 0 1`, and
(iii) $\mathrm{Re}\,h$ is unbounded above on `Metric.ball 0 1`. -/
theorem example32Analytic_unbounded_norm_deriv_and_re :
    (∀ M : ℝ, ∃ z ∈ ball (0 : ℂ) 1, M < ‖example32Analytic z‖) ∧
      (∀ M : ℝ, ∃ z ∈ ball (0 : ℂ) 1, M < ‖deriv example32Analytic z‖) ∧
      (∀ M : ℝ, ∃ z ∈ ball (0 : ℂ) 1, M < (example32Analytic z).re) := by
  have hre_unb : ∀ M : ℝ, ∃ z ∈ ball (0 : ℂ) 1, M < (example32Analytic z).re := by
    intro M
    set A : ℝ := Real.exp (max M 0 + 1)
    have hA_gt1 : 1 < A := Real.one_lt_exp_iff.mpr (by positivity)
    have hA1_pos : 0 < A + 1 := by linarith
    set r : ℝ := 1 - 1 / (A + 1)
    have hr_pos : 0 < r := by
      dsimp only [r]
      have : 1 / (A + 1) < 1 := (div_lt_one hA1_pos).mpr (by linarith)
      linarith
    have hr_lt1 : r < 1 := by
      dsimp only [r]
      linarith [div_pos one_pos hA1_pos]
    have hz_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact hr_lt1
    refine ⟨(r : ℂ), hz_ball, ?_⟩
    have h1r : 1 - r = 1 / (A + 1) := by dsimp only [r]; ring
    have hquot_pos : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (by linarith)
    have hquot_gt : A < (1 + r) / (1 - r) := by
      have hquot_eq : (1 + r) / (1 - r) = (1 + r) * (A + 1) := by
        rw [h1r]
        field_simp [hA1_pos.ne']
      rw [hquot_eq]
      nlinarith
    have harg_eq : (1 + (r : ℂ)) / (1 - (r : ℂ)) = (((1 + r) / (1 - r) : ℝ) : ℂ) := by
      push_cast
      rfl
    have hre_val : (example32Analytic (r : ℂ)).re = Real.log ((1 + r) / (1 - r)) := by
      rw [example32Analytic_apply, harg_eq, ← Complex.ofReal_log hquot_pos.le, ofReal_re]
    rw [hre_val]
    have hlog_gt : max M 0 + 1 < Real.log ((1 + r) / (1 - r)) := by
      have := Real.log_lt_log (by positivity) hquot_gt
      rwa [Real.log_exp] at this
    linarith [le_max_left M 0]
  have hnorm_unb : ∀ M : ℝ, ∃ z ∈ ball (0 : ℂ) 1, M < ‖example32Analytic z‖ := by
    intro M
    obtain ⟨z, hz, hlt⟩ := hre_unb M
    exact ⟨z, hz, hlt.trans_le (re_le_norm _)⟩
  have hderiv_unb : ∀ M : ℝ, ∃ z ∈ ball (0 : ℂ) 1, M < ‖deriv example32Analytic z‖ := by
    intro M
    set B : ℝ := max M 0 + 2
    have hB_ge2 : 2 ≤ B := by dsimp only [B]; linarith [le_max_right M 0]
    have hB_pos : 0 < B := by linarith
    set r : ℝ := 1 - 1 / B
    have hr_pos : 0 < r := by
      dsimp only [r]
      have : 1 / B < 1 := (div_lt_one hB_pos).mpr (by linarith)
      linarith
    have hr_lt1 : r < 1 := by
      dsimp only [r]
      linarith [div_pos one_pos hB_pos]
    have hz_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact hr_lt1
    refine ⟨(r : ℂ), hz_ball, ?_⟩
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
    have h1r2_lt : 1 - r ^ 2 < 2 / B := by
      have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      have h1r : 1 - r = 1 / B := by dsimp only [r]; ring
      rw [hfac, h1r]
      have : 1 + r < 2 := by linarith
      calc
        1 / B * (1 + r) < 1 / B * 2 := mul_lt_mul_of_pos_left this (div_pos one_pos hB_pos)
        _ = 2 / B := by ring
    have hd_eq : deriv example32Analytic (r : ℂ) = ((2 / (1 - r ^ 2) : ℝ) : ℂ) := by
      rw [deriv_example32Analytic hz_ball]
      push_cast
      rfl
    rw [hd_eq, Complex.norm_real, Real.norm_of_nonneg (div_pos two_pos h1r2_pos).le]
    have hB_lt : B < 2 / (1 - r ^ 2) := by
      rw [lt_div_iff₀ h1r2_pos]
      have := mul_lt_mul_of_pos_left h1r2_lt hB_pos
      rwa [mul_div_cancel₀ 2 hB_pos.ne'] at this
    have hM_lt_B : M < B := by dsimp only [B]; linarith [le_max_left M 0]
    exact hM_lt_B.trans hB_lt
  exact ⟨hnorm_unb, hderiv_unb, hre_unb⟩

/-- Explicit refutation of uniform boundedness of `‖example32Analytic z‖`,
`‖deriv example32Analytic z‖`, and `|(example32Analytic z).re|` on `Metric.ball 0 1`. -/
theorem not_exists_uniform_bounds_example32Analytic :
    (¬ ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖example32Analytic z‖ ≤ M) ∧
      (¬ ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖deriv example32Analytic z‖ ≤ M) ∧
      (¬ ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, |(example32Analytic z).re| ≤ M) := by
  obtain ⟨hn, hd, hr⟩ := example32Analytic_unbounded_norm_deriv_and_re
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨M, hM⟩
    obtain ⟨z, hz, hgt⟩ := hn M
    exact (hM z hz).not_gt hgt
  · rintro ⟨M, hM⟩
    obtain ⟨z, hz, hgt⟩ := hd M
    exact (hM z hz).not_gt hgt
  · rintro ⟨M, hM⟩
    obtain ⟨z, hz, hgt⟩ := hr M
    exact ((le_abs_self _).trans (hM z hz)).not_gt hgt

end Example32AndStrictGenerality

end Papers.arxiv_2607_04377
