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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_04377.ExtremalAndRescaling

import PaperLib.Analysis.HarmonicMapping.Bloch

/-!
# Landau-Type Theorems under Bounded Stretch, Bounded Analytic Part, and Bounded Derivative

This module formalizes, under standard Lean axioms, the main Landau-type univalence and
schlicht-disk theorems of Section 3 (up to bounded analytic derivative) in `arXiv:2607.04377` for
$K$-quasiregular harmonic mappings $f = h + \overline{g}$ on the open unit disk $\mathbb{D}$:

1. **Bounded minimal directional stretch** ($\lambda_f(0) = 1$, $\lambda_f(z) \le M$): univalence on
   $\mathbb{D}_{1/(KM)}$ and covering of the schlicht disk of radius $\sigma(KM)$ when $KM > 1$,
   sharpness at $K = 1$ via `boundedStretchExtremal M`, rotational rigidity $f(z) = e^{i\theta}z$
   when $KM = 1$, and strict improvement over the Wang--Zhong root.
2. **Bounded analytic part under $\lambda_f(0) = 1$** ($|h(z)| \le M$): automatic bound $M \ge 1$,
   univalence on $\mathbb{D}_{r_2}$ with $r_2 = \frac{K + 1}{3\sqrt{3}\,KM}$, covering of the
   schlicht disk $\mathbb{D}_{r_3}$, the constant improvement ratio $\frac{8}{3\sqrt{3}} > 1$ over
   Liu--Xu, and unique optimality of the rescaling parameter $C = \sqrt{3}$.
3. **Bounded analytic part under $J_f(0) = 1$** ($|h(z)| \le M$): automatic lower bound
   $M \ge 1 > \frac{K + 1}{3K^{3/2}}$, univalence on $\mathbb{D}_{r_4}$ with
   $r_4 = \frac{K + 1}{3\sqrt{3}\,MK^{3/2}}$, repaired schlicht-disk covering of radius
   $r_5 / \sqrt{K}$ (as well as the sharper $\lambda_f(0)\,r_5$ bound and the $K = 1$ specialization
   where $r_5$ holds verbatim), and a concrete $9$-quasiregular harmonic counterexample to the
   unscaled printed radius $r_5$.
4. **Bounded analytic derivative under $\lambda_f(0) = 1$** ($|h'(z)| \le M$): automatic bound
   $M \ge 1$, univalence on $\mathbb{D}_{r_6}$ with $r_6 = \frac{K + 1}{2KM}$ and schlicht disk
   $\mathbb{D}_{r_7}$ when $M > 1$ or $(M = 1 \land K > 1)$, sharpness at $K = 1$, rotational
   rigidity when $M = K = 1$, exact factor-of-$4$ comparison with Liu--Xu, and right-hand limits as
   $M \to 1^+$ and $K \to 1^+$.
5. **Non-holomorphic $K > 1$ witnesses**: explicit affine harmonic mappings simultaneously
   instantiating the hypotheses of the $K > 1$ theorems.

## Main declarations

* Bounded minimal stretch:
  `Papers.arxiv_2607_04377.one_le_and_one_le_mul_of_minDirectionalStretch_le`,
  `Papers.arxiv_2607_04377.injOn_and_isSchlichtDisk_of_minDirectionalStretch_le_of_one_lt_mul`,
  `Papers.arxiv_2607_04377.isQuasiregularHarmonicOn_one_boundedStretchExtremal_and_sharp`,
  `eq_exp_mul_id_and_isSchlichtDisk_of_minDirectionalStretch_le_of_mul_eq_one`,
  `Papers.arxiv_2607_04377.inv_mul_gt_wangZhong_root`.
* Bounded analytic part ($\lambda_f(0) = 1$):
  `Papers.arxiv_2607_04377.boundedAnalyticRadius`,
  `Papers.arxiv_2607_04377.boundedAnalyticSchlichtRadius`,
  `Papers.arxiv_2607_04377.one_le_and_injOn_and_isSchlichtDisk_of_norm_analytic_le`,
  `Papers.arxiv_2607_04377.boundedAnalyticRadius_div_liuXu_eq_and_gt_one`,
  `Papers.arxiv_2607_04377.isGreatest_parametric_boundedAnalyticRadius`.
* Bounded analytic part ($J_f(0) = 1$):
  `Papers.arxiv_2607_04377.jacobianBoundedAnalyticThreshold`,
  `Papers.arxiv_2607_04377.jacobianBoundedAnalyticRadius`,
  `Papers.arxiv_2607_04377.jacobianBoundedAnalyticPrintedSchlichtRadius`,
  `Papers.arxiv_2607_04377.one_le_and_threshold_lt_of_complexJacobian_eq_one`,
  `injOn_and_isSchlichtDisk_of_complexJacobian_eq_one_of_norm_analytic_le`,
  `Papers.arxiv_2607_04377.theorem_3_3_part_i_printed_schlicht_counterexample`.
* Bounded analytic derivative ($\lambda_f(0) = 1$):
  `Papers.arxiv_2607_04377.boundedDerivRadius`,
  `Papers.arxiv_2607_04377.boundedDerivSchlichtRadius`,
  `Papers.arxiv_2607_04377.injOn_and_isSchlichtDisk_of_norm_deriv_analytic_le`,
  `Papers.arxiv_2607_04377.eq_exp_mul_id_and_isSchlichtDisk_of_norm_deriv_analytic_le_one`,
  `Papers.arxiv_2607_04377.boundedDerivRadius_eq_four_mul_liuXu`,
  `Papers.arxiv_2607_04377.tendsto_boundedDerivRadius_nhdsWithin_one_right`,
  `Papers.arxiv_2607_04377.tendsto_lim_boundedDerivRadius_nhdsWithin_one_right`.
* Non-holomorphic witnesses:
  `Papers.arxiv_2607_04377.nonholomorphic_two_quasiregular_witness_bounded_analytic_and_deriv`,
  `Papers.arxiv_2607_04377.nonholomorphic_nine_quasiregular_witness_jacobian_repaired`.

## Source correspondence

In `P17_Allu_Biswas.tex`:
* Section 3, Theorem 3.1 (`\label{T0}`, lines 179--211) and Remark 3.1 (lines 212--214).
* Section 3, Theorem 3.2 (`\label{T1}`, lines 216--268) and Remarks 3.2--3.3 (lines 269--283).
* Section 3, Theorem 3.3 (`\label{T6}`, lines 322--367) and Table 3 (`\label{tab6}`, lines
  386--401).
* Section 3, Theorem 3.4 (`\label{T2}`, lines 412--441) and Remarks 3.4--3.5 (lines 442--469).

## Formalization Notes

* **Section 3, Theorem 3.3 (`\label{T6}`, lines 322--367 of `arXiv:2607.04377`)**:
  1. On line 355, passing from the rescaled mapping $Q(z) = C f(z / C) / \lambda_f(0)$ back to
     $f(z) = \lambda_f(0) Q(C z) / C$ scales the schlicht-disk radius $\sigma_1(C)$ of $Q$ by
     $\lambda_f(0) / C$ rather than $1 / C$. Using $\lambda_f(0) \ge 1 / \sqrt{K}$ (line 335)
     yields the schlicht radius $r_5 / \sqrt{K}$ (which agrees with the printed $r_5$ when
     $K = 1$). For $K = 9$, $M = 5 / 3$, the linear harmonic mapping
     $f(z) = \frac{5}{3}z + \frac{4}{3}\overline{z}$ satisfies all hypotheses of Theorem 3.3(i),
     yet $f(\mathbb{D}_{r_4})$ contains no disk of the unscaled radius $r_5$
     (`theorem_3_3_part_i_printed_schlicht_counterexample`), whereas it covers the repaired disk of
     radius $r_5 / 3 = r_5 / \sqrt{9}$.
  2. Under the standing hypotheses $J_f(0) = |h'(0)|^2 - |g'(0)|^2 = 1$ and $|h(z)| \le M$ on
     $\mathbb{D}$, Schwarz--Pick at the origin implies $M \ge |h'(0)| \ge 1$. Because
     $\frac{K + 1}{3K^{3/2}} \le \frac{2}{3} < 1$ for every $K \ge 1$, the condition
     $M > \frac{K + 1}{3K^{3/2}}$ in Theorem 3.3(i) holds automatically and the boundary case
     $M = \frac{K + 1}{3K^{3/2}}$ in Theorem 3.3(ii) is empty
     (`one_le_and_threshold_lt_of_complexJacobian_eq_one`).
  See `README.md#formalization-notes` for full details.
-/

public section

namespace Papers.arxiv_2607_04377

open Complex Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Section 1: Bounded Minimal Stretch (Theorem 3.1 and Remark 3.1) -/

section BoundedMinimalStretch

/-- If `f` is `K`-quasiregular harmonic on `Metric.ball 0 1` with `minDirectionalStretch f 0 = 1`
and `minDirectionalStretch f z ≤ M` on `Metric.ball 0 1`, then `1 ≤ M` and `1 ≤ K * M`. -/
theorem one_le_and_one_le_mul_of_minDirectionalStretch_le
    {K M : ℝ} {f : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ M) :
    1 ≤ M ∧ 1 ≤ K * M := by
  have hM : 1 ≤ M := hlam0 ▸ hbound 0 (mem_ball_self zero_lt_one)
  have hK : 1 ≤ K := hqr.1
  exact ⟨hM, by nlinarith⟩

/-- Under `IsQuasiregularHarmonicOn K f (ball 0 1)`, `f 0 = 0`, `minDirectionalStretch f 0 = 1`,
`minDirectionalStretch f z ≤ M` on `ball 0 1`, and `1 < K * M`, the mapping `f` is injective on
`ball 0 (1 / (K * M))` and its image covers the schlicht disk of radius
`boundedStretchSchlichtRadius (K * M)` centered at `0`. -/
theorem injOn_and_isSchlichtDisk_of_minDirectionalStretch_le_of_one_lt_mul
    {K M : ℝ} {f : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ M)
    (hKM : 1 < K * M) :
    Set.InjOn f (ball (0 : ℂ) (1 / (K * M))) ∧
      ball (0 : ℂ) (boundedStretchSchlichtRadius (K * M)) ⊆
        f '' ball (0 : ℂ) (1 / (K * M)) ∧
      IsSchlichtDisk f 0 (boundedStretchSchlichtRadius (K * M)) := by
  have hK_nn : 0 ≤ K := by linarith [hqr.1]
  have hmax : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ K * M := fun z hz ↦
    (hqr.2.2.2 z hz).trans (mul_le_mul_of_nonneg_left (hbound z hz) hK_nn)
  exact isSchlichtDisk_boundedStretchSchlichtRadius_of_maxDirectionalStretch_le hKM
    hqr.2.2.1 hf0 hlam0 hmax

/-- Sharpness of the univalence radius `1 / M` and schlicht radius `boundedStretchSchlichtRadius M`
at `K = 1` (`1 < M`) witnessed by the holomorphic extremal function `boundedStretchExtremal M`:
it is analytic `1`-quasiregular on `ball 0 1`, strictly sense-preserving `1`-quasiregular harmonic
on `ball 0 1 \ {1 / M}` (with critical point at `1 / M`), satisfies
`boundedStretchExtremal M 0 = 0`, `minDirectionalStretch (boundedStretchExtremal M) 0 = 1`, and
`minDirectionalStretch (boundedStretchExtremal M) z ≤ M` on `ball 0 1`, fails injectivity on
`ball 0 r` for every `r > 1 / M`, and omits `(boundedStretchSchlichtRadius M : ℂ)` on
`ball 0 (1 / M)`. -/
theorem isQuasiregularHarmonicOn_one_boundedStretchExtremal_and_sharp
    {M : ℝ} (hM : 1 < M) :
    IsKQuasiregularOn 1 (boundedStretchExtremal M) (ball (0 : ℂ) 1) ∧
      IsQuasiregularHarmonicOn 1 (boundedStretchExtremal M)
        (ball (0 : ℂ) 1 \ {((1 / M : ℝ) : ℂ)}) ∧
      HarmonicOnNhd (boundedStretchExtremal M) (ball (0 : ℂ) 1) ∧
      boundedStretchExtremal M 0 = 0 ∧
      minDirectionalStretch (boundedStretchExtremal M) 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch (boundedStretchExtremal M) z ≤ M) ∧
      (∀ r > 1 / M, ¬ Set.InjOn (boundedStretchExtremal M) (ball (0 : ℂ) r)) ∧
      (boundedStretchSchlichtRadius M : ℂ) ∉
        boundedStretchExtremal M '' ball (0 : ℂ) (1 / M) := by
  have hM_pos : 0 < M := by linarith
  have hdiff := differentiableOn_boundedStretchExtremal hM
  have hharm := harmonicOnNhd_boundedStretchExtremal hM
  obtain ⟨heq_stretch, _, _⟩ := boundedStretchExtremal_stretch_ratio_and_crit hM
  have hkqr : IsKQuasiregularOn 1 (boundedStretchExtremal M) (ball (0 : ℂ) 1) :=
    isKQuasiregularOn_one_of_differentiableOn hdiff isOpen_ball
  have hqr_punc : IsQuasiregularHarmonicOn 1 (boundedStretchExtremal M)
      (ball (0 : ℂ) 1 \ {((1 / M : ℝ) : ℂ)}) := by
    refine ⟨le_rfl, fun z hz ↦ ?_, hharm.mono sdiff_subset,
      fun z hz ↦ by rw [one_mul, heq_stretch z hz.1]⟩
    have hd := hdiff.differentiableAt (isOpen_ball.mem_nhds hz.1)
    rw [planarWirtingerDerivBar_of_differentiableAt hd,
      planarWirtingerDeriv_of_differentiableAt hd,
      norm_zero, deriv_boundedStretchExtremal hM hz.1]
    have hMc_ne : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM_pos.ne'
    have h1Mz : (1 : ℂ) - (M : ℂ) * z ≠ 0 := by
      intro h0
      apply hz.2
      rw [mem_singleton_iff]
      have hsub := sub_eq_zero.mp h0
      push_cast
      field_simp [hMc_ne]
      linear_combination -hsub
    have hMz : (M : ℂ) - z ≠ 0 := by
      intro h0
      have hzeq : z = (M : ℂ) := (sub_eq_zero.mp h0).symm
      have hzn := mem_ball_zero_iff.mp hz.1
      rw [hzeq, Complex.norm_real, Real.norm_of_nonneg hM_pos.le] at hzn
      linarith
    exact norm_pos_iff.mpr (div_ne_zero (mul_ne_zero hMc_ne h1Mz) hMz)
  refine ⟨hkqr, hqr_punc, hharm, boundedStretchExtremal_zero M,
    minDirectionalStretch_boundedStretchExtremal_zero hM, fun z hz ↦ ?_,
    fun r hr ↦ not_injOn_ball_boundedStretchExtremal_of_gt hM hr,
    boundedStretchSchlichtRadius_notMem_image_boundedStretchExtremal hM⟩
  rw [← heq_stretch z hz]
  exact (maxDirectionalStretch_boundedStretchExtremal_lt hM hz).le

/-- Boundary rigidity under `K * M = 1`: if `f` is `K`-quasiregular harmonic on `ball 0 1` with
`f 0 = 0`, `minDirectionalStretch f 0 = 1`, `minDirectionalStretch f z ≤ M` on `ball 0 1`, and
`K * M = 1`, then `K = 1`, `M = 1`, `f` is a rotation `z ↦ exp(θ * I) * z` on `ball 0 1`, `f` is
injective on `ball 0 1` with `f '' ball 0 1 = ball 0 1`, and `IsSchlichtDisk f 0 1`. -/
theorem eq_exp_mul_id_and_isSchlichtDisk_of_minDirectionalStretch_le_of_mul_eq_one
    {K M : ℝ} {f : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ M)
    (hKM : K * M = 1) :
    K = 1 ∧ M = 1 ∧
      (∃ θ : ℝ, ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp ((θ : ℂ) * I) * z) ∧
      Set.InjOn f (ball (0 : ℂ) 1) ∧
      f '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 ∧
      IsSchlichtDisk f 0 1 := by
  have hK : 1 ≤ K := hqr.1
  obtain ⟨hM, _⟩ := one_le_and_one_le_mul_of_minDirectionalStretch_le hqr hlam0 hbound
  have hK1 : K = 1 := by nlinarith
  have hM1 : M = 1 := by nlinarith
  have hmax : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ 1 := fun z hz ↦ by
    calc
      maxDirectionalStretch f z ≤ K * minDirectionalStretch f z := hqr.2.2.2 z hz
      _ ≤ K * M := mul_le_mul_of_nonneg_left (hbound z hz) (by linarith)
      _ = 1 := hKM
  have hrot := eq_exp_mul_id_of_isSensePreservingOn_of_maxDirectionalStretch_le_one
    hqr.2.1 hqr.2.2.1 hf0 hlam0 hmax
  obtain ⟨hinj, himg, hsch⟩ :=
    injOn_and_isSchlichtDisk_of_maxDirectionalStretch_le_one hqr.2.2.1 hf0 hlam0 hmax
  exact ⟨hK1, hM1, hrot, hinj, himg, hsch⟩

/-- Comparison with the Wang--Zhong univalence root: for `1 ≤ K`, `0 < M`, and
`k = (K - 1) / (K + 1)`, the unique root
`ρ₄ = 1 / (1 + K * M * (1 + k / Real.sqrt (k ^ 2 + 1)))` of
`1 - (K * M * r / (1 - r)) * (1 + k / Real.sqrt (k ^ 2 + 1)) = 0` (`r ≠ 1`) satisfies `0 < ρ₄ < 1`
and is strictly smaller than `1 / (K * M)`. -/
theorem inv_mul_gt_wangZhong_root {K M : ℝ} (hK : 1 ≤ K) (hM : 0 < M) :
    let k : ℝ := (K - 1) / (K + 1)
    let ρ₄ : ℝ := 1 / (1 + K * M * (1 + k / Real.sqrt (k ^ 2 + 1)))
    0 < ρ₄ ∧ ρ₄ < 1 ∧
      (∀ r : ℝ, r ≠ 1 →
        (1 - (K * M * r / (1 - r)) * (1 + k / Real.sqrt (k ^ 2 + 1)) = 0 ↔ r = ρ₄)) ∧
      ρ₄ < 1 / (K * M) := by
  intro k ρ₄
  have hK_pos : 0 < K := by linarith
  have hKM_pos : 0 < K * M := mul_pos hK_pos hM
  have hk_nn : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  have hsq_pos : 0 < Real.sqrt (k ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  set α : ℝ := 1 + k / Real.sqrt (k ^ 2 + 1)
  have hα_ge1 : 1 ≤ α := le_add_of_nonneg_right (div_nonneg hk_nn hsq_pos.le)
  have hKMα_ge : K * M ≤ K * M * α := le_mul_of_one_le_right hKM_pos.le hα_ge1
  have hden_gt : K * M < 1 + K * M * α := by linarith
  have hden_pos : 0 < 1 + K * M * α := by linarith
  have hρ_pos : 0 < ρ₄ := div_pos one_pos hden_pos
  have hρ_lt_inv : ρ₄ < 1 / (K * M) := one_div_lt_one_div_of_lt hKM_pos hden_gt
  have hρ_lt1 : ρ₄ < 1 := (div_lt_one hden_pos).mpr (by linarith)
  refine ⟨hρ_pos, hρ_lt1, fun r hr ↦ ?_, hρ_lt_inv⟩
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  change 1 - (K * M * r / (1 - r)) * α = 0 ↔ r = 1 / (1 + K * M * α)
  constructor
  · intro heq
    have h1 : (1 - (K * M * r / (1 - r)) * α) * (1 - r) = 0 * (1 - r) :=
      congrArg (· * (1 - r)) heq
    have hmul : K * M * r / (1 - r) * α * (1 - r) = K * M * r * α := by
      rw [mul_right_comm, div_mul_cancel₀ _ h1r]
    rw [zero_mul, sub_mul, one_mul, hmul] at h1
    rw [eq_div_iff hden_pos.ne']
    linarith
  · rintro rfl
    have h1r_eq : 1 - 1 / (1 + K * M * α) = K * M * α / (1 + K * M * α) := by
      field_simp [hden_pos.ne']
      ring
    rw [h1r_eq]
    have hKMα_ne : K * M * α ≠ 0 := mul_ne_zero hKM_pos.ne' (zero_lt_one.trans_le hα_ge1).ne'
    field_simp [hden_pos.ne', hKMα_ne]
    ring

end BoundedMinimalStretch

/-! ### Section 2: Bounded Analytic Part under `λ_f(0) = 1` (Theorem 3.2 and Remarks 3.2--3.3) -/

section BoundedAnalytic

/-- Univalence radius $r_2(K, M) = \frac{K + 1}{3\sqrt{3}\,KM}$ for $K$-quasiregular harmonic
mappings $f = h + \overline{g}$ with $f(0) = 0$, $\lambda_f(0) = 1$, and $|h(z)| \le M$. -/
@[expose] noncomputable def boundedAnalyticRadius (K M : ℝ) : ℝ :=
  (K + 1) / (3 * Real.sqrt 3 * K * M)

/-- Definitional formula for `boundedAnalyticRadius`. -/
lemma boundedAnalyticRadius_def (K M : ℝ) :
    boundedAnalyticRadius K M = (K + 1) / (3 * Real.sqrt 3 * K * M) := rfl

/-- Positivity of `boundedAnalyticRadius K M` for `0 < K` and `0 < M`. -/
theorem boundedAnalyticRadius_pos {K M : ℝ} (hK : 0 < K) (hM : 0 < M) :
    0 < boundedAnalyticRadius K M := by
  rw [boundedAnalyticRadius_def]
  positivity

/-- Schlicht-disk radius
$r_3(K, M) = \frac{\sqrt{3}\,KM}{K + 1}\left(1 + \left(\left(\frac{3KM}{K+1}\right)^2 - 1\right)
\log\left(1 - \frac{(K+1)^2}{9K^2M^2}\right)\right)$ for $K$-quasiregular harmonic mappings with
bounded analytic part $|h(z)| \le M$ and $\lambda_f(0) = 1$. -/
@[expose] noncomputable def boundedAnalyticSchlichtRadius (K M : ℝ) : ℝ :=
  (Real.sqrt 3 * K * M / (K + 1)) *
    (1 + ((3 * K * M / (K + 1)) ^ 2 - 1) * Real.log (1 - (K + 1) ^ 2 / (9 * K ^ 2 * M ^ 2)))

/-- Definitional formula for `boundedAnalyticSchlichtRadius`. -/
lemma boundedAnalyticSchlichtRadius_def (K M : ℝ) :
    boundedAnalyticSchlichtRadius K M =
      (Real.sqrt 3 * K * M / (K + 1)) *
        (1 + ((3 * K * M / (K + 1)) ^ 2 - 1) *
          Real.log (1 - (K + 1) ^ 2 / (9 * K ^ 2 * M ^ 2))) := rfl

/-- Bridge expressing `boundedAnalyticSchlichtRadius K M` in terms of
`boundedStretchSchlichtRadius` for `0 < K` and `0 < M`. -/
theorem boundedAnalyticSchlichtRadius_eq {K M : ℝ} (hK : 0 < K) (hM : 0 < M) :
    boundedAnalyticSchlichtRadius K M =
      boundedStretchSchlichtRadius (3 * K * M / (K + 1)) / Real.sqrt 3 := by
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hK1 : K + 1 ≠ 0 := by linarith
  rw [boundedAnalyticSchlichtRadius_def, boundedStretchSchlichtRadius_eq_mul]
  have hlog : (K + 1) ^ 2 / (9 * K ^ 2 * M ^ 2) = 1 / (3 * K * M / (K + 1)) ^ 2 := by
    field_simp [hK.ne', hM.ne', hK1]
    ring
  have hlead : Real.sqrt 3 * K * M / (K + 1) = (3 * K * M / (K + 1)) / Real.sqrt 3 := by
    rw [div_eq_div_iff hK1 hs_pos.ne']
    calc
      Real.sqrt 3 * K * M * Real.sqrt 3 = Real.sqrt 3 ^ 2 * K * M := by ring
      _ = 3 * K * M := by rw [hsq3]
      _ = 3 * K * M / (K + 1) * (K + 1) := (div_mul_cancel₀ _ hK1).symm
  rw [hlog, hlead]
  ring

/-- Strict positivity of `boundedAnalyticSchlichtRadius K M` for `1 ≤ K` and `1 ≤ M`. -/
theorem boundedAnalyticSchlichtRadius_pos {K M : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) :
    0 < boundedAnalyticSchlichtRadius K M := by
  rw [boundedAnalyticSchlichtRadius_eq (by linarith) (by linarith)]
  have hgt1 : 1 < 3 * K * M / (K + 1) := by
    rw [one_lt_div (by linarith)]
    nlinarith
  exact div_pos (boundedStretchSchlichtRadius_pos hgt1) (Real.sqrt_pos.mpr (by norm_num))

private lemma maxDirectionalStretch_le_hyperbolic_of_norm_analytic_le
    {K M : ℝ} {f h g : ℂ → ℂ} {z : ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ w ∈ ball (0 : ℂ) 1, f w = h w + conj (g w))
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ M)
    (hz : z ∈ ball (0 : ℂ) 1) :
    maxDirectionalStretch f z ≤ (2 * K * M / (K + 1)) / (1 - ‖z‖ ^ 2) := by
  have hK : 1 ≤ K := hqr.1
  have hmax := maxDirectionalStretch_le_of_isQuasiregularHarmonicOn_add_conj
    isOpen_ball hqr hh hg hfg hz
  have hsp := norm_deriv_le_div_one_sub_norm_sq_of_norm_le hh hbound hz
  calc
    maxDirectionalStretch f z ≤ (2 * K / (K + 1)) * ‖deriv h z‖ := hmax
    _ ≤ (2 * K / (K + 1)) * (M / (1 - ‖z‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hsp (by positivity)
    _ = (2 * K * M / (K + 1)) / (1 - ‖z‖ ^ 2) := by ring

/-- Landau-type theorem for $K$-quasiregular harmonic mappings $f = h + \overline{g}$ on
`Metric.ball 0 1` with `f 0 = 0`, `minDirectionalStretch f 0 = 1`, and `‖h z‖ ≤ M`: necessarily
`1 ≤ M`, `f` is injective on `ball 0 (boundedAnalyticRadius K M)`, and its image covers the
schlicht disk of radius `boundedAnalyticSchlichtRadius K M` centered at `0`. -/
theorem one_le_and_injOn_and_isSchlichtDisk_of_norm_analytic_le
    {K M : ℝ} {f h g : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) :
    1 ≤ M ∧
      Set.InjOn f (ball (0 : ℂ) (boundedAnalyticRadius K M)) ∧
      ball (0 : ℂ) (boundedAnalyticSchlichtRadius K M) ⊆
        f '' ball (0 : ℂ) (boundedAnalyticRadius K M) ∧
      IsSchlichtDisk f 0 (boundedAnalyticSchlichtRadius K M) := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hK : 1 ≤ K := hqr.1
  have hK_pos : 0 < K := by linarith
  have hK1_pos : 0 < K + 1 := by linarith
  have hM_ge1 : 1 ≤ M := by
    have hle1 : 1 ≤ ‖deriv h 0‖ := by
      have h1 := minDirectionalStretch_le_norm_planarWirtingerDeriv hqr.2.1 h0_mem
      rwa [hlam0, planarWirtingerDeriv_eq_of_eqOn_add_conj isOpen_ball hh hg hfg h0_mem] at h1
    have hsp0 := norm_deriv_le_div_one_sub_norm_sq_of_norm_le hh hbound h0_mem
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      div_one] at hsp0
    exact hle1.trans hsp0
  have hM_pos : 0 < M := by linarith
  set L : ℝ := 2 * K * M / (K + 1)
  have hhyp : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ L / (1 - ‖z‖ ^ 2) := fun _ hz ↦
    maxDirectionalStretch_le_hyperbolic_of_norm_analytic_le hqr hh hg hfg hbound hz
  obtain ⟨_, _, hinj, hcov, hsch⟩ :=
    injOn_and_isSchlichtDisk_of_hyperbolic_maxDirectionalStretch hqr.2.2.1 hf0 hlam0 hhyp
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr2_eq : 2 / (3 * Real.sqrt 3 * L) = boundedAnalyticRadius K M := by
    dsimp only [L]
    rw [boundedAnalyticRadius_def]
    field_simp [hK_pos.ne', hM_pos.ne', hK1_pos.ne', hs_pos.ne']
  have h3L_eq : 3 * L / 2 = 3 * K * M / (K + 1) := by dsimp only [L]; ring
  have hr3_eq : boundedStretchSchlichtRadius (3 * L / 2) / Real.sqrt 3 =
      boundedAnalyticSchlichtRadius K M := by
    rw [h3L_eq, boundedAnalyticSchlichtRadius_eq hK_pos hM_pos]
  rw [hr2_eq] at hinj hcov
  rw [hr3_eq] at hcov hsch
  exact ⟨hM_ge1, hinj, hcov, hsch⟩

/-- Ratio comparison between `boundedAnalyticRadius K M` and the Liu--Xu radius
`(K + 1) / (8 * K * M)` (`0 < K`, `0 < M`): their quotient equals `8 / (3 * Real.sqrt 3)`, which
exceeds `153 / 100` (and hence exceeds `1`). -/
theorem boundedAnalyticRadius_div_liuXu_eq_and_gt_one {K M : ℝ} (hK : 0 < K) (hM : 0 < M) :
    boundedAnalyticRadius K M / ((K + 1) / (8 * K * M)) = 8 / (3 * Real.sqrt 3) ∧
      153 / 100 < 8 / (3 * Real.sqrt 3) ∧
      1 < 8 / (3 * Real.sqrt 3) := by
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hK1_pos : 0 < K + 1 := by linarith
  have hratio : boundedAnalyticRadius K M / ((K + 1) / (8 * K * M)) = 8 / (3 * Real.sqrt 3) := by
    rw [boundedAnalyticRadius_def]
    field_simp [hK.ne', hM.ne', hK1_pos.ne', hs_pos.ne']
  have h153 : (153 / 100 : ℝ) < 8 / (3 * Real.sqrt 3) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    have hsq_lt : (153 * (3 * Real.sqrt 3)) ^ 2 < (8 * (100 : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, hsq3]
      norm_num
    exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp hsq_lt
  exact ⟨hratio, h153, by linarith⟩

/-- Optimality of `C = Real.sqrt 3` for the parametric univalence radius
`C ↦ (K + 1) * (C ^ 2 - 1) / (2 * K * M * C ^ 3)` on `(1, ∞)` (`1 ≤ K`, `1 ≤ M`), together with
parametric univalence and schlicht-disk covering for every `C > 1`. -/
theorem isGreatest_parametric_boundedAnalyticRadius {K M : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) :
    let r₂_param : ℝ → ℝ := fun C ↦ (K + 1) * (C ^ 2 - 1) / (2 * K * M * C ^ 3)
    IsGreatest (r₂_param '' Ioi (1 : ℝ)) (boundedAnalyticRadius K M) ∧
      (∀ C > 1, r₂_param C = boundedAnalyticRadius K M ↔ C = Real.sqrt 3) ∧
      ∀ {f h g : ℂ → ℂ} {C : ℝ},
        1 < C →
        IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1) →
        f 0 = 0 →
        minDirectionalStretch f 0 = 1 →
        DifferentiableOn ℂ h (ball (0 : ℂ) 1) →
        DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) →
        (∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) →
        Set.InjOn f (ball (0 : ℂ) (r₂_param C)) ∧
          IsSchlichtDisk f 0
            (boundedStretchSchlichtRadius
              (2 * K * M * C ^ 2 / ((K + 1) * (C ^ 2 - 1))) / C) := by
  intro r₂_param
  have hK_pos : 0 < K := by linarith
  have hM_pos : 0 < M := by linarith
  have hK1_pos : 0 < K + 1 := by linarith
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_gt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set c : ℝ := (K + 1) / (2 * K * M)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hparam_eq : ∀ C : ℝ, r₂_param C = c * rescaleScaleOpt C := fun C ↦ by
    dsimp only [r₂_param, c]
    rw [rescaleScaleOpt_def]
    ring
  have hval_opt : c * (2 / (3 * Real.sqrt 3)) = boundedAnalyticRadius K M := by
    dsimp only [c]
    rw [boundedAnalyticRadius_def]
    field_simp [hK_pos.ne', hM_pos.ne', hs_pos.ne']
  have hgreat : IsGreatest (r₂_param '' Ioi (1 : ℝ)) (boundedAnalyticRadius K M) := by
    refine ⟨⟨Real.sqrt 3, hs_gt1, ?_⟩, ?_⟩
    · rw [hparam_eq, rescaleScaleOpt_sqrt_three, hval_opt]
    · rintro _ ⟨C, hC, rfl⟩
      rw [hparam_eq, ← hval_opt]
      exact mul_le_mul_of_nonneg_left (rescaleScaleOpt_le_and_eq_iff hC).1 hc_pos.le
  have huniq : ∀ C > 1, r₂_param C = boundedAnalyticRadius K M ↔ C = Real.sqrt 3 := by
    intro C hC
    rw [hparam_eq, ← hval_opt, mul_eq_mul_left_iff, (rescaleScaleOpt_le_and_eq_iff hC).2]
    exact ⟨fun h ↦ h.resolve_right hc_pos.ne', Or.inl⟩
  refine ⟨hgreat, huniq, ?_⟩
  intro f h g C hC hqr hf0 hlam0 hh hg hfg hbound
  set L : ℝ := 2 * K * M / (K + 1)
  have hhyp : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ L / (1 - ‖z‖ ^ 2) := fun _ hz ↦
    maxDirectionalStretch_le_hyperbolic_of_norm_analytic_le hqr hh hg hfg hbound hz
  obtain ⟨_, _, hinj, _, hsch⟩ :=
    injOn_and_isSchlichtDisk_of_hyperbolic_maxDirectionalStretch_param hC hqr.2.2.1 hf0 hlam0 hhyp
  have hC_pos : 0 < C := by linarith
  have hC2_pos : 0 < C ^ 2 - 1 := by nlinarith
  have hrC_eq : (C ^ 2 - 1) / (L * C ^ 3) = r₂_param C := by
    dsimp only [L, r₂_param]
    field_simp [hK_pos.ne', hM_pos.ne', hK1_pos.ne', hC_pos.ne']
  have hMP_eq : L * C ^ 2 / (C ^ 2 - 1) = 2 * K * M * C ^ 2 / ((K + 1) * (C ^ 2 - 1)) := by
    dsimp only [L]
    field_simp [hK1_pos.ne', hC2_pos.ne']
  rw [hrC_eq] at hinj
  rw [hMP_eq] at hsch
  exact ⟨hinj, hsch⟩

end BoundedAnalytic

/-! ### Section 3: Bounded Analytic Part under `J_f(0) = 1` (Theorem 3.3 and Counterexample) -/

section JacobianBoundedAnalytic

/-- Algebraic identity `K ^ (3 / 2) = K * Real.sqrt K` for `0 ≤ K`. -/
theorem rpow_three_halves_eq_mul_sqrt {K : ℝ} (hK : 0 ≤ K) :
    K ^ ((3 : ℝ) / 2) = K * Real.sqrt K := by
  rcases hK.eq_or_lt with rfl | hK_pos
  · rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hK_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]

/-- Threshold parameter $(K + 1) / (3 K^{3/2})$ appearing in the case split for $J_f(0) = 1$ and
$|h(z)| \le M$. -/
@[expose] noncomputable def jacobianBoundedAnalyticThreshold (K : ℝ) : ℝ :=
  (K + 1) / (3 * K ^ ((3 : ℝ) / 2))

/-- Definitional formula for `jacobianBoundedAnalyticThreshold`. -/
lemma jacobianBoundedAnalyticThreshold_def (K : ℝ) :
    jacobianBoundedAnalyticThreshold K = (K + 1) / (3 * K ^ ((3 : ℝ) / 2)) := rfl

/-- For every `1 ≤ K`, `0 < jacobianBoundedAnalyticThreshold K` and
`jacobianBoundedAnalyticThreshold K ≤ 2 / 3` (with equality at `K = 1`). -/
theorem jacobianBoundedAnalyticThreshold_pos_and_le_two_thirds {K : ℝ} (hK : 1 ≤ K) :
    0 < jacobianBoundedAnalyticThreshold K ∧ jacobianBoundedAnalyticThreshold K ≤ 2 / 3 := by
  have hK_pos : 0 < K := by linarith
  set s : ℝ := Real.sqrt K
  have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr hK
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = K := Real.sq_sqrt hK_pos.le
  have hrpow : K ^ ((3 : ℝ) / 2) = s ^ 3 := by
    rw [rpow_three_halves_eq_mul_sqrt hK_pos.le]
    change K * s = s ^ 3
    rw [← hs_sq]
    ring
  rw [jacobianBoundedAnalyticThreshold_def, hrpow, ← hs_sq]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hfac : 2 * (3 * s ^ 3) - (s ^ 2 + 1) * 3 = 3 * (s - 1) * (2 * s ^ 2 + s + 1) := by ring
  have hnn : 0 ≤ 3 * (s - 1) * (2 * s ^ 2 + s + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by nlinarith)
  linarith

/-- Univalence radius $r_4(K, M) = \frac{K + 1}{3\sqrt{3}\,MK^{3/2}}$ for $K$-quasiregular harmonic
mappings $f = h + \overline{g}$ with $f(0) = 0$, $J_f(0) = 1$, and $|h(z)| \le M$. -/
@[expose] noncomputable def jacobianBoundedAnalyticRadius (K M : ℝ) : ℝ :=
  (K + 1) / (3 * Real.sqrt 3 * M * K ^ ((3 : ℝ) / 2))

/-- Definitional formula for `jacobianBoundedAnalyticRadius`. -/
lemma jacobianBoundedAnalyticRadius_def (K M : ℝ) :
    jacobianBoundedAnalyticRadius K M =
      (K + 1) / (3 * Real.sqrt 3 * M * K ^ ((3 : ℝ) / 2)) := rfl

/-- Positivity of `jacobianBoundedAnalyticRadius K M` for `0 < K` and `0 < M`. -/
theorem jacobianBoundedAnalyticRadius_pos {K M : ℝ} (hK : 0 < K) (hM : 0 < M) :
    0 < jacobianBoundedAnalyticRadius K M := by
  rw [jacobianBoundedAnalyticRadius_def]
  have hrpow : 0 < K ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hK _
  positivity

/-- Exact comparison ratio `boundedAnalyticRadius K M / jacobianBoundedAnalyticRadius K M = √K` for
`0 < K` and `0 < M`. -/
theorem boundedAnalyticRadius_div_jacobianBoundedAnalyticRadius_eq_sqrt
    {K M : ℝ} (hK : 0 < K) (hM : 0 < M) :
    boundedAnalyticRadius K M / jacobianBoundedAnalyticRadius K M = Real.sqrt K := by
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hK1_pos : 0 < K + 1 := by linarith
  rw [boundedAnalyticRadius_def, jacobianBoundedAnalyticRadius_def,
    rpow_three_halves_eq_mul_sqrt hK.le]
  field_simp [hK.ne', hM.ne', hK1_pos.ne', hs_pos.ne', hsK_pos.ne']

/-- Printed expression
$r_5(K, M) = \frac{\sqrt{3}\,MK^{3/2}}{K + 1}\left(1 + \left(\frac{9M^2K^3}{(K + 1)^2} - 1\right)
\log\left(1 - \frac{(K + 1)^2}{9M^2K^3}\right)\right)$ for the schlicht-disk radius of the
normalized mapping $f / \lambda_f(0)$ under $J_f(0) = 1$ and $|h(z)| \le M$. -/
@[expose] noncomputable def jacobianBoundedAnalyticPrintedSchlichtRadius (K M : ℝ) : ℝ :=
  (Real.sqrt 3 * M * K ^ ((3 : ℝ) / 2) / (K + 1)) *
    (1 + (9 * M ^ 2 * K ^ 3 / (K + 1) ^ 2 - 1) *
      Real.log (1 - (K + 1) ^ 2 / (9 * M ^ 2 * K ^ 3)))

/-- Definitional formula for `jacobianBoundedAnalyticPrintedSchlichtRadius`. -/
lemma jacobianBoundedAnalyticPrintedSchlichtRadius_def (K M : ℝ) :
    jacobianBoundedAnalyticPrintedSchlichtRadius K M =
      (Real.sqrt 3 * M * K ^ ((3 : ℝ) / 2) / (K + 1)) *
        (1 + (9 * M ^ 2 * K ^ 3 / (K + 1) ^ 2 - 1) *
          Real.log (1 - (K + 1) ^ 2 / (9 * M ^ 2 * K ^ 3))) := rfl

/-- Bridge expressing `jacobianBoundedAnalyticPrintedSchlichtRadius K M` via
`boundedStretchSchlichtRadius` for `0 < K`. -/
theorem jacobianBoundedAnalyticPrintedSchlichtRadius_eq {K M : ℝ} (hK : 0 < K) :
    jacobianBoundedAnalyticPrintedSchlichtRadius K M =
      boundedStretchSchlichtRadius (3 * M * K ^ ((3 : ℝ) / 2) / (K + 1)) / Real.sqrt 3 := by
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
  have hK1_ne : K + 1 ≠ 0 := by linarith
  have hrpow_sq : (K ^ ((3 : ℝ) / 2)) ^ 2 = K ^ 3 := by
    rw [rpow_three_halves_eq_mul_sqrt hK.le, mul_pow, hsqK]
    ring
  rw [jacobianBoundedAnalyticPrintedSchlichtRadius_def, boundedStretchSchlichtRadius_eq_mul]
  have hsq_term : (3 * M * K ^ ((3 : ℝ) / 2) / (K + 1)) ^ 2 =
      9 * M ^ 2 * K ^ 3 / (K + 1) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, hrpow_sq]
    norm_num
  have hinv_term : 1 / (3 * M * K ^ ((3 : ℝ) / 2) / (K + 1)) ^ 2 =
      (K + 1) ^ 2 / (9 * M ^ 2 * K ^ 3) := by
    rw [hsq_term, one_div_div]
  have hlead : Real.sqrt 3 * M * K ^ ((3 : ℝ) / 2) / (K + 1) =
      (3 * M * K ^ ((3 : ℝ) / 2) / (K + 1)) / Real.sqrt 3 := by
    rw [div_eq_div_iff hK1_ne hs_pos.ne']
    calc
      Real.sqrt 3 * M * K ^ ((3 : ℝ) / 2) * Real.sqrt 3
          = Real.sqrt 3 ^ 2 * M * K ^ ((3 : ℝ) / 2) := by ring
      _ = 3 * M * K ^ ((3 : ℝ) / 2) := by rw [hsq3]
      _ = 3 * M * K ^ ((3 : ℝ) / 2) / (K + 1) * (K + 1) := (div_mul_cancel₀ _ hK1_ne).symm
  rw [hinv_term, hsq_term, hlead]
  ring

/-- Automatic lower bound `1 ≤ M` and strict threshold inequality
`jacobianBoundedAnalyticThreshold K ≤ 2 / 3 < 1 ≤ M` under
`IsQuasiregularHarmonicOn K f (ball 0 1)`, `complexJacobian f 0 = 1`, `f = h + conj g`, and
`‖h z‖ ≤ M` on `ball 0 1` (showing in particular that `M ≠ jacobianBoundedAnalyticThreshold K`). -/
theorem one_le_and_threshold_lt_of_complexJacobian_eq_one
    {K M : ℝ} {f h g : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hJ0 : complexJacobian f 0 = 1)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) :
    1 ≤ M ∧
      jacobianBoundedAnalyticThreshold K ≤ 2 / 3 ∧
      jacobianBoundedAnalyticThreshold K < M ∧
      M ≠ jacobianBoundedAnalyticThreshold K := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have h1_le_dh0 : 1 ≤ ‖deriv h 0‖ := by
    have hJ : ‖deriv h 0‖ ^ 2 - ‖deriv g 0‖ ^ 2 = 1 := by
      rw [← planarWirtingerDeriv_eq_of_eqOn_add_conj isOpen_ball hh hg hfg h0_mem,
        ← norm_conj (deriv g 0),
        ← planarWirtingerDerivBar_eq_of_eqOn_add_conj isOpen_ball hh hg hfg h0_mem,
        ← complexJacobian_apply, hJ0]
    have hsq : 1 ^ 2 ≤ ‖deriv h 0‖ ^ 2 := by nlinarith [sq_nonneg ‖deriv g 0‖]
    exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp hsq
  have hsp0 := norm_deriv_le_div_one_sub_norm_sq_of_norm_le hh hbound h0_mem
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    div_one] at hsp0
  have hM_ge1 : 1 ≤ M := h1_le_dh0.trans hsp0
  obtain ⟨_, hth_le⟩ := jacobianBoundedAnalyticThreshold_pos_and_le_two_thirds hqr.1
  have hth_lt : jacobianBoundedAnalyticThreshold K < M := by linarith
  exact ⟨hM_ge1, hth_le, hth_lt, hth_lt.ne'⟩

/-- Empty-hypothesis witness for the boundary equality `M = jacobianBoundedAnalyticThreshold K`: no
`K`-quasiregular harmonic mapping `f = h + conj g` on `ball 0 1` with `f 0 = 0`,
`complexJacobian f 0 = 1`, and `‖h z‖ ≤ M` can satisfy `M = jacobianBoundedAnalyticThreshold K`. -/
theorem not_exists_complexJacobian_eq_one_and_eq_threshold :
    ¬ ∃ (K M : ℝ) (f h g : ℂ → ℂ),
      IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1) ∧
        f 0 = 0 ∧
        complexJacobian f 0 = 1 ∧
        DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
        DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) ∧
        M = jacobianBoundedAnalyticThreshold K := by
  rintro ⟨K, M, f, h, g, hqr, _, hJ0, hh, hg, hfg, hbound, hMeq⟩
  exact (one_le_and_threshold_lt_of_complexJacobian_eq_one hqr hJ0 hh hg hfg hbound).2.2.2 hMeq

/-- Repaired Landau-type theorem under `complexJacobian f 0 = 1` and `‖h z‖ ≤ M` with explicit
threshold binder `jacobianBoundedAnalyticThreshold K < M`: `f` is injective on
`ball 0 (jacobianBoundedAnalyticRadius K M)` and its image covers both the sharper schlicht disk of
radius `minDirectionalStretch f 0 * jacobianBoundedAnalyticPrintedSchlichtRadius K M` and the
dilatation-explicit schlicht disk of radius
`jacobianBoundedAnalyticPrintedSchlichtRadius K M / Real.sqrt K`. -/
theorem injOn_and_isSchlichtDisk_of_complexJacobian_eq_one_of_threshold_lt
    {K M : ℝ} {f h g : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hJ0 : complexJacobian f 0 = 1)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M)
    (hM : jacobianBoundedAnalyticThreshold K < M) :
    Set.InjOn f (ball (0 : ℂ) (jacobianBoundedAnalyticRadius K M)) ∧
      ball (0 : ℂ)
          (jacobianBoundedAnalyticPrintedSchlichtRadius K M / Real.sqrt K) ⊆
        f '' ball (0 : ℂ) (jacobianBoundedAnalyticRadius K M) ∧
      IsSchlichtDisk f 0
        (jacobianBoundedAnalyticPrintedSchlichtRadius K M / Real.sqrt K) ∧
      ball (0 : ℂ)
          (minDirectionalStretch f 0 *
            jacobianBoundedAnalyticPrintedSchlichtRadius K M) ⊆
        f '' ball (0 : ℂ) (jacobianBoundedAnalyticRadius K M) ∧
      IsSchlichtDisk f 0
        (minDirectionalStretch f 0 *
          jacobianBoundedAnalyticPrintedSchlichtRadius K M) := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hK : 1 ≤ K := hqr.1
  have hK_pos : 0 < K := by linarith
  have hK1_pos : 0 < K + 1 := by linarith
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hrpow_pos : 0 < K ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hK_pos _
  obtain ⟨hth_pos, _⟩ := jacobianBoundedAnalyticThreshold_pos_and_le_two_thirds hK
  have hM_pos : 0 < M := hth_pos.trans hM
  set a : ℝ := minDirectionalStretch f 0
  have ha_ge : 1 / Real.sqrt K ≤ a :=
    one_div_sqrt_le_minDirectionalStretch_of_complexJacobian_eq_one hqr h0_mem hJ0
  have ha_pos : 0 < a := (div_pos one_pos hsK_pos).trans_le ha_ge
  set L' : ℝ := a * (2 * M * K ^ ((3 : ℝ) / 2) / (K + 1))
  have ha_rpow : K ≤ a * K ^ ((3 : ℝ) / 2) := by
    have ha_sqrt : 1 ≤ a * Real.sqrt K := (div_le_iff₀ hsK_pos).mp ha_ge
    rw [rpow_three_halves_eq_mul_sqrt hK_pos.le]
    calc
      K = K * 1 := (mul_one K).symm
      _ ≤ K * (a * Real.sqrt K) := mul_le_mul_of_nonneg_left ha_sqrt hK_pos.le
      _ = a * (K * Real.sqrt K) := by ring
  have hL_le : 2 * K * M / (K + 1) ≤ L' := by
    dsimp only [L']
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hK1_pos]
    nlinarith
  have hhyp : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ L' / (1 - ‖z‖ ^ 2) := fun z hz ↦ by
    have hden_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    exact (maxDirectionalStretch_le_hyperbolic_of_norm_analytic_le hqr hh hg hfg hbound hz).trans
      (div_le_div_of_nonneg_right hL_le hden_pos.le)
  have h3M_gt1 : 1 < 3 * M * K ^ ((3 : ℝ) / 2) / (K + 1) := by
    rw [jacobianBoundedAnalyticThreshold_def, div_lt_iff₀ (by positivity)] at hM
    rw [one_lt_div hK1_pos]
    linarith
  have h2a_lt : 2 * a < 3 * L' := by
    dsimp only [L']
    have h1 := mul_lt_mul_of_pos_left h3M_gt1 (mul_pos two_pos ha_pos)
    have h2 : 2 * a * (3 * M * K ^ ((3 : ℝ) / 2) / (K + 1)) =
        3 * (a * (2 * M * K ^ ((3 : ℝ) / 2) / (K + 1))) := by ring
    linarith
  obtain ⟨_, hmain, _⟩ :=
    injOn_and_isSchlichtDisk_of_hyperbolic_maxDirectionalStretch_of_min_ge ha_pos hqr.2.2.1 hf0
      le_rfl hhyp
  obtain ⟨hinj, hcov_a, hsch_a⟩ := hmain h2a_lt
  have hr4_eq : 2 * a / (3 * Real.sqrt 3 * L') = jacobianBoundedAnalyticRadius K M := by
    dsimp only [L']
    rw [jacobianBoundedAnalyticRadius_def]
    field_simp [ha_pos.ne', hs3_pos.ne', hM_pos.ne', hrpow_pos.ne', hK1_pos.ne']
  have hratio_eq : 3 * L' / (2 * a) = 3 * M * K ^ ((3 : ℝ) / 2) / (K + 1) := by
    dsimp only [L']
    field_simp [ha_pos.ne', hK1_pos.ne']
  have hr5_a_eq : a * boundedStretchSchlichtRadius (3 * L' / (2 * a)) / Real.sqrt 3 =
      a * jacobianBoundedAnalyticPrintedSchlichtRadius K M := by
    rw [hratio_eq, jacobianBoundedAnalyticPrintedSchlichtRadius_eq hK_pos, mul_div_assoc]
  rw [hr4_eq] at hinj hcov_a
  rw [hr5_a_eq] at hcov_a hsch_a
  have hr5_pos : 0 < jacobianBoundedAnalyticPrintedSchlichtRadius K M := by
    rw [jacobianBoundedAnalyticPrintedSchlichtRadius_eq hK_pos]
    exact div_pos (boundedStretchSchlichtRadius_pos h3M_gt1) hs3_pos
  have hr5_le : jacobianBoundedAnalyticPrintedSchlichtRadius K M / Real.sqrt K ≤
      a * jacobianBoundedAnalyticPrintedSchlichtRadius K M := by
    calc
      jacobianBoundedAnalyticPrintedSchlichtRadius K M / Real.sqrt K
          = (1 / Real.sqrt K) * jacobianBoundedAnalyticPrintedSchlichtRadius K M := by ring
      _ ≤ a * jacobianBoundedAnalyticPrintedSchlichtRadius K M :=
        mul_le_mul_of_nonneg_right ha_ge hr5_pos.le
  have hcov_sqrt :
      ball (0 : ℂ) (jacobianBoundedAnalyticPrintedSchlichtRadius K M / Real.sqrt K) ⊆
        f '' ball (0 : ℂ) (jacobianBoundedAnalyticRadius K M) :=
    (ball_subset_ball hr5_le).trans hcov_a
  have hf_cont : ContinuousOn f (ball (0 : ℂ) 1) := fun z hz ↦
    (hqr.2.2.1 z hz).1.continuousAt.continuousWithinAt
  have hsch_sqrt :
      IsSchlichtDisk f 0 (jacobianBoundedAnalyticPrintedSchlichtRadius K M / Real.sqrt K) :=
    hsch_a.mono_radius hf_cont (div_pos hr5_pos hsK_pos) hr5_le
  exact ⟨hinj, hcov_sqrt, hsch_sqrt, hcov_a, hsch_a⟩

/-- Unconditional repaired Landau-type theorem under `complexJacobian f 0 = 1` and `‖h z‖ ≤ M`
(with the threshold `jacobianBoundedAnalyticThreshold K < M` discharged automatically from `1 ≤ M`).
-/
theorem injOn_and_isSchlichtDisk_of_complexJacobian_eq_one_of_norm_analytic_le
    {K M : ℝ} {f h g : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hJ0 : complexJacobian f 0 = 1)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) :
    1 ≤ M ∧
      jacobianBoundedAnalyticThreshold K < M ∧
      Set.InjOn f (ball (0 : ℂ) (jacobianBoundedAnalyticRadius K M)) ∧
      ball (0 : ℂ)
          (jacobianBoundedAnalyticPrintedSchlichtRadius K M / Real.sqrt K) ⊆
        f '' ball (0 : ℂ) (jacobianBoundedAnalyticRadius K M) ∧
      IsSchlichtDisk f 0
        (jacobianBoundedAnalyticPrintedSchlichtRadius K M / Real.sqrt K) ∧
      ball (0 : ℂ)
          (minDirectionalStretch f 0 *
            jacobianBoundedAnalyticPrintedSchlichtRadius K M) ⊆
        f '' ball (0 : ℂ) (jacobianBoundedAnalyticRadius K M) ∧
      IsSchlichtDisk f 0
        (minDirectionalStretch f 0 *
          jacobianBoundedAnalyticPrintedSchlichtRadius K M) := by
  obtain ⟨hM_ge1, _, hth_lt, _⟩ :=
    one_le_and_threshold_lt_of_complexJacobian_eq_one hqr hJ0 hh hg hfg hbound
  exact ⟨hM_ge1, hth_lt,
    injOn_and_isSchlichtDisk_of_complexJacobian_eq_one_of_threshold_lt hqr hf0 hJ0 hh hg hfg
      hbound hth_lt⟩

/-- At `K = 1`, `Real.sqrt 1 = 1`, so the printed schlicht-disk radius
`jacobianBoundedAnalyticPrintedSchlichtRadius 1 M` holds verbatim under `complexJacobian f 0 = 1`
and `‖h z‖ ≤ M`. -/
theorem injOn_and_isSchlichtDisk_of_complexJacobian_eq_one_one
    {M : ℝ} {f h g : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn 1 f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hJ0 : complexJacobian f 0 = 1)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) :
    Set.InjOn f (ball (0 : ℂ) (jacobianBoundedAnalyticRadius 1 M)) ∧
      ball (0 : ℂ) (jacobianBoundedAnalyticPrintedSchlichtRadius 1 M) ⊆
        f '' ball (0 : ℂ) (jacobianBoundedAnalyticRadius 1 M) ∧
      IsSchlichtDisk f 0 (jacobianBoundedAnalyticPrintedSchlichtRadius 1 M) := by
  obtain ⟨_, _, hinj, hcov, hsch, _, _⟩ :=
    injOn_and_isSchlichtDisk_of_complexJacobian_eq_one_of_norm_analytic_le hqr hf0 hJ0 hh hg hfg
      hbound
  rw [Real.sqrt_one, div_one] at hcov hsch
  exact ⟨hinj, hcov, hsch⟩

/-- Genuine counterexample (`K = 9`, `M = 5 / 3`, `h(z) = (5 / 3) * z`, `g(z) = (4 / 3) * z`,
`f = h + conj g`) to the unscaled printed schlicht radius
`jacobianBoundedAnalyticPrintedSchlichtRadius K M`: every hypothesis holds on `ball 0 1`, yet
`f '' ball 0 (jacobianBoundedAnalyticRadius 9 (5 / 3))` contains no open disk of radius
`jacobianBoundedAnalyticPrintedSchlichtRadius 9 (5 / 3)` around any center `w₀ : ℂ` (and in
particular does not contain `ball 0 (jacobianBoundedAnalyticPrintedSchlichtRadius 9 (5 / 3))`). -/
theorem theorem_3_3_part_i_printed_schlicht_counterexample :
    let h : ℂ → ℂ := fun z ↦ (5 / 3 : ℂ) * z
    let g : ℂ → ℂ := fun z ↦ (4 / 3 : ℂ) * z
    let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
    IsQuasiregularHarmonicOn 9 f (ball (0 : ℂ) 1) ∧
      f 0 = 0 ∧
      complexJacobian f 0 = 1 ∧
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ 5 / 3) ∧
      jacobianBoundedAnalyticThreshold 9 < 5 / 3 ∧
      (¬ ∃ w₀ : ℂ,
        ball w₀ (jacobianBoundedAnalyticPrintedSchlichtRadius 9 (5 / 3)) ⊆
          f '' ball (0 : ℂ) (jacobianBoundedAnalyticRadius 9 (5 / 3))) ∧
      ¬ (ball (0 : ℂ) (jacobianBoundedAnalyticPrintedSchlichtRadius 9 (5 / 3)) ⊆
          f '' ball (0 : ℂ) (jacobianBoundedAnalyticRadius 9 (5 / 3))) := by
  intro h g f
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul analyticOnNhd_id
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul analyticOnNhd_id
  have hhd : ∀ z : ℂ, DifferentiableAt ℂ h z :=
    fun z ↦ differentiableAt_id.const_mul (5 / 3 : ℂ)
  have hgd : ∀ z : ℂ, DifferentiableAt ℂ g z :=
    fun z ↦ differentiableAt_id.const_mul (4 / 3 : ℂ)
  have hdh : ∀ z : ℂ, deriv h z = (5 / 3 : ℂ) := fun z ↦
    ((hasDerivAt_id z).const_mul (5 / 3 : ℂ)).deriv.trans (mul_one _)
  have hdg : ∀ z : ℂ, deriv g z = (4 / 3 : ℂ) := fun z ↦
    ((hasDerivAt_id z).const_mul (4 / 3 : ℂ)).deriv.trans (mul_one _)
  have hdh_norm : ∀ z : ℂ, ‖deriv h z‖ = 5 / 3 := fun z ↦ by rw [hdh z]; norm_num
  have hdg_norm : ∀ z : ℂ, ‖deriv g z‖ = 4 / 3 := fun z ↦ by rw [hdg z]; norm_num
  have hqr : IsQuasiregularHarmonicOn 9 f (ball (0 : ℂ) 1) := by
    refine ⟨by norm_num, fun z _ ↦ ?_, harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an,
      fun z _ ↦ ?_⟩
    · rw [planarWirtingerDerivBar_add_conj (hhd z) (hgd z),
        planarWirtingerDeriv_add_conj (hhd z) (hgd z), norm_conj, hdg_norm z, hdh_norm z]
      norm_num
    · rw [maxDirectionalStretch_add_conj (hhd z) (hgd z),
        minDirectionalStretch_add_conj (hhd z) (hgd z), hdh_norm z, hdg_norm z]
      norm_num
  have hf0 : f 0 = 0 := by simp [f, h, g]
  have hJ0 : complexJacobian f 0 = 1 := by
    rw [complexJacobian_add_conj (hhd 0) (hgd 0), hdh_norm 0, hdg_norm 0]
    norm_num
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := hh_an.differentiableOn
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hg_an.differentiableOn
  have hh_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ 5 / 3 := fun z hz ↦ by
    dsimp only [h]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hc : ‖(5 / 3 : ℂ)‖ = 5 / 3 := by norm_num
    rw [norm_mul, hc]
    linarith
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrpow9 : (9 : ℝ) ^ ((3 : ℝ) / 2) = 27 := by
    rw [rpow_three_halves_eq_mul_sqrt (by norm_num), hsqrt9]
    norm_num
  have hth : jacobianBoundedAnalyticThreshold 9 < 5 / 3 := by
    rw [jacobianBoundedAnalyticThreshold_def, hrpow9]
    norm_num
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr4_val : jacobianBoundedAnalyticRadius 9 (5 / 3) = 2 / (27 * Real.sqrt 3) := by
    rw [jacobianBoundedAnalyticRadius_def, hrpow9]
    field_simp [hs3_pos.ne']
    norm_num
  have hr5_ge : 3 / (81 * Real.sqrt 3) ≤
      jacobianBoundedAnalyticPrintedSchlichtRadius 9 (5 / 3) := by
    rw [jacobianBoundedAnalyticPrintedSchlichtRadius_eq (by norm_num), hrpow9]
    have harg : (3 : ℝ) * (5 / 3) * 27 / (9 + 1) = 27 / 2 := by norm_num
    rw [harg]
    have hlb := half_inv_le_boundedStretchSchlichtRadius (by norm_num : (1 : ℝ) < 27 / 2)
    have h127 : (1 : ℝ) / (2 * (27 / 2)) = 3 / 81 := by norm_num
    rw [h127] at hlb
    calc
      3 / (81 * Real.sqrt 3) = (3 / 81) / Real.sqrt 3 := by ring
      _ ≤ boundedStretchSchlichtRadius (27 / 2) / Real.sqrt 3 :=
        div_le_div_of_nonneg_right hlb hs3_pos.le
  have hno_disk : ¬ ∃ w₀ : ℂ,
      ball w₀ (jacobianBoundedAnalyticPrintedSchlichtRadius 9 (5 / 3)) ⊆
        f '' ball (0 : ℂ) (jacobianBoundedAnalyticRadius 9 (5 / 3)) := by
    rintro ⟨w₀, hw₀⟩
    set δ : ℝ := 2 / (81 * Real.sqrt 3)
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hδ_lt_r5 : δ < jacobianBoundedAnalyticPrintedSchlichtRadius 9 (5 / 3) := by
      have hlt : δ < 3 / (81 * Real.sqrt 3) := by
        dsimp only [δ]
        exact div_lt_div_of_pos_right (by norm_num) (by positivity)
      exact hlt.trans_le hr5_ge
    let s : ℝ := if 0 ≤ w₀.im then 1 else -1
    have hs_abs : |s| = 1 := by
      dsimp only [s]
      split_ifs <;> norm_num
    let w : ℂ := w₀ + ((s * δ : ℝ) : ℂ) * I
    have hw_mem : w ∈ ball w₀ (jacobianBoundedAnalyticPrintedSchlichtRadius 9 (5 / 3)) := by
      rw [mem_ball, dist_eq_norm]
      dsimp only [w]
      rw [add_sub_cancel_left, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, hs_abs, one_mul, abs_of_pos hδ_pos]
      exact hδ_lt_r5
    obtain ⟨z, hz, hfz⟩ := hw₀ hw_mem
    have hz_norm : ‖z‖ < 2 / (27 * Real.sqrt 3) := by
      rw [← hr4_val]
      exact mem_ball_zero_iff.mp hz
    have hfz_im : (f z).im = (1 / 3) * z.im := by
      dsimp only [f, h, g]
      simp only [add_im, mul_im, conj_im]
      norm_num
      ring
    have hfz_im_lt : |(f z).im| < δ := by
      rw [hfz_im, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      have hz_im_le : |z.im| ≤ ‖z‖ := abs_im_le_norm z
      calc
        (1 / 3) * |z.im| ≤ (1 / 3) * ‖z‖ :=
          mul_le_mul_of_nonneg_left hz_im_le (by norm_num)
        _ < (1 / 3) * (2 / (27 * Real.sqrt 3)) :=
          mul_lt_mul_of_pos_left hz_norm (by norm_num)
        _ = δ := by dsimp only [δ]; ring
    have hw_im_ge : δ ≤ |w.im| := by
      have hw_im : w.im = w₀.im + s * δ := by
        dsimp only [w]
        simp [add_im, mul_im]
      rw [hw_im]
      dsimp only [s]
      split_ifs with him
      · rw [one_mul, abs_of_nonneg (by linarith)]
        linarith
      · push Not at him
        rw [neg_one_mul, abs_of_neg (by linarith)]
        linarith
    rw [hfz] at hfz_im_lt
    linarith
  exact ⟨hqr, hf0, hJ0, hh_diff, hg_diff, fun _ _ ↦ rfl, hh_bound, hth, hno_disk,
    fun h0 ↦ hno_disk ⟨0, h0⟩⟩

end JacobianBoundedAnalytic

/-! ### Section 4: Bounded Analytic Derivative (Theorem 3.4 and Remarks 3.4--3.5) -/

section BoundedDerivative

/-- Univalence radius $r_6(K, M) = \frac{K + 1}{2KM}$ for $K$-quasiregular harmonic mappings
$f = h + \overline{g}$ with $f(0) = 0$, $\lambda_f(0) = 1$, and $|h'(z)| \le M$. -/
@[expose] noncomputable def boundedDerivRadius (K M : ℝ) : ℝ :=
  (K + 1) / (2 * K * M)

/-- Definitional formula for `boundedDerivRadius`. -/
lemma boundedDerivRadius_def (K M : ℝ) :
    boundedDerivRadius K M = (K + 1) / (2 * K * M) := rfl

/-- Positivity of `boundedDerivRadius K M` for `0 < K` and `0 < M`. -/
theorem boundedDerivRadius_pos {K M : ℝ} (hK : 0 < K) (hM : 0 < M) :
    0 < boundedDerivRadius K M := by
  rw [boundedDerivRadius_def]
  positivity

/-- Schlicht-disk radius
$r_7(K, M) = \frac{2KM}{K + 1} + \left(\left(\frac{2KM}{K + 1}\right)^3 - \frac{2KM}{K + 1}\right)
\log\left(1 - \left(\frac{K + 1}{2KM}\right)^2\right)$ for $K$-quasiregular harmonic mappings with
bounded analytic derivative $|h'(z)| \le M$ and $\lambda_f(0) = 1$. -/
@[expose] noncomputable def boundedDerivSchlichtRadius (K M : ℝ) : ℝ :=
  (2 * K * M / (K + 1)) +
    ((2 * K * M / (K + 1)) ^ 3 - (2 * K * M / (K + 1))) *
      Real.log (1 - ((K + 1) / (2 * K * M)) ^ 2)

/-- Definitional formula for `boundedDerivSchlichtRadius`. -/
lemma boundedDerivSchlichtRadius_def (K M : ℝ) :
    boundedDerivSchlichtRadius K M =
      (2 * K * M / (K + 1)) +
        ((2 * K * M / (K + 1)) ^ 3 - (2 * K * M / (K + 1))) *
          Real.log (1 - ((K + 1) / (2 * K * M)) ^ 2) := rfl

/-- Bridge expressing `boundedDerivSchlichtRadius K M` in terms of `boundedStretchSchlichtRadius`
for `0 < K` and `0 < M`. -/
theorem boundedDerivSchlichtRadius_eq {K M : ℝ} (hK : 0 < K) (hM : 0 < M) :
    boundedDerivSchlichtRadius K M =
      boundedStretchSchlichtRadius (2 * K * M / (K + 1)) := by
  have hK1 : K + 1 ≠ 0 := by linarith
  rw [boundedDerivSchlichtRadius_def, boundedStretchSchlichtRadius_def]
  have hinv : ((K + 1) / (2 * K * M)) ^ 2 = 1 / (2 * K * M / (K + 1)) ^ 2 := by
    field_simp [hK.ne', hM.ne', hK1]
  rw [hinv]

/-- Strict positivity of `boundedDerivSchlichtRadius K M` when `1 ≤ K` and
`1 < M ∨ (M = 1 ∧ 1 < K)`. -/
theorem boundedDerivSchlichtRadius_pos {K M : ℝ} (hK : 1 ≤ K)
    (hMK : 1 < M ∨ (M = 1 ∧ 1 < K)) :
    0 < boundedDerivSchlichtRadius K M := by
  have hM_ge1 : 1 ≤ M := by rcases hMK with h | ⟨rfl, _⟩ <;> linarith
  rw [boundedDerivSchlichtRadius_eq (by linarith) (by linarith)]
  refine boundedStretchSchlichtRadius_pos ?_
  rw [one_lt_div (by linarith)]
  rcases hMK with h | ⟨rfl, hKgt⟩ <;> nlinarith

/-- Intrinsic Wirtinger-derivative formulation of the bounded-derivative Landau theorem: if `f` is
`K`-quasiregular harmonic on `ball 0 1` with `f 0 = 0`, `minDirectionalStretch f 0 = 1`, and
`‖planarWirtingerDeriv f z‖ ≤ M` on `ball 0 1`, then `1 ≤ M`; moreover, when
`1 < M ∨ (M = 1 ∧ 1 < K)`, `f` is injective on `ball 0 (boundedDerivRadius K M)` and covers the
schlicht disk of radius `boundedDerivSchlichtRadius K M` centered at `0`. -/
theorem injOn_and_isSchlichtDisk_of_norm_planarWirtingerDeriv_le
    {K M : ℝ} {f : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖planarWirtingerDeriv f z‖ ≤ M)
    (hMK : 1 < M ∨ (M = 1 ∧ 1 < K)) :
    1 ≤ M ∧
      Set.InjOn f (ball (0 : ℂ) (boundedDerivRadius K M)) ∧
      ball (0 : ℂ) (boundedDerivSchlichtRadius K M) ⊆
        f '' ball (0 : ℂ) (boundedDerivRadius K M) ∧
      IsSchlichtDisk f 0 (boundedDerivSchlichtRadius K M) := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hK : 1 ≤ K := hqr.1
  have hK_pos : 0 < K := by linarith
  have hK1_pos : 0 < K + 1 := by linarith
  have hM_ge1 : 1 ≤ M :=
    (hlam0 ▸ minDirectionalStretch_le_norm_planarWirtingerDeriv hqr.2.1 h0_mem).trans
      (hbound 0 h0_mem)
  have hM_pos : 0 < M := by linarith
  set Λ : ℝ := 2 * K * M / (K + 1)
  have hΛ_gt1 : 1 < Λ := by
    dsimp only [Λ]
    rw [one_lt_div hK1_pos]
    rcases hMK with h | ⟨rfl, hKgt⟩ <;> nlinarith
  have hmax : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ Λ := fun z hz ↦ by
    calc
      maxDirectionalStretch f z
          ≤ (2 * K / (K + 1)) * ‖planarWirtingerDeriv f z‖ :=
        maxDirectionalStretch_le_two_mul_div_of_isQuasiregularHarmonicOn hqr hz
      _ ≤ (2 * K / (K + 1)) * M :=
        mul_le_mul_of_nonneg_left (hbound z hz) (by positivity)
      _ = Λ := by dsimp only [Λ]; ring
  obtain ⟨hinj, hcov, hsch⟩ :=
    isSchlichtDisk_boundedStretchSchlichtRadius_of_maxDirectionalStretch_le hΛ_gt1
      hqr.2.2.1 hf0 hlam0 hmax
  have hr6_eq : 1 / Λ = boundedDerivRadius K M := by
    dsimp only [Λ]
    rw [boundedDerivRadius_def]
    field_simp [hK_pos.ne', hM_pos.ne', hK1_pos.ne']
  have hr7_eq : boundedStretchSchlichtRadius Λ = boundedDerivSchlichtRadius K M :=
    (boundedDerivSchlichtRadius_eq hK_pos hM_pos).symm
  rw [hr6_eq] at hinj hcov
  rw [hr7_eq] at hcov hsch
  exact ⟨hM_ge1, hinj, hcov, hsch⟩

/-- Automatic lower bound `1 ≤ M` for any `K`-quasiregular harmonic mapping `f = h + conj g` on
`ball 0 1` with `minDirectionalStretch f 0 = 1` and `‖deriv h z‖ ≤ M` on `ball 0 1`. -/
theorem one_le_of_norm_deriv_analytic_le
    {K M : ℝ} {f h g : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ ≤ M) :
    1 ≤ M := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have h1 := minDirectionalStretch_le_norm_planarWirtingerDeriv hqr.2.1 h0_mem
  rw [hlam0, planarWirtingerDeriv_eq_of_eqOn_add_conj isOpen_ball hh hg hfg h0_mem] at h1
  exact h1.trans (hbound 0 h0_mem)

/-- Decomposed Landau-type theorem for `f = h + conj g` with bounded analytic derivative
`‖deriv h z‖ ≤ M` and `1 < M ∨ (M = 1 ∧ 1 < K)`: `1 ≤ M`, `f` is injective on
`ball 0 (boundedDerivRadius K M)`, and its image covers the schlicht disk of radius
`boundedDerivSchlichtRadius K M` centered at `0`. -/
theorem injOn_and_isSchlichtDisk_of_norm_deriv_analytic_le
    {K M : ℝ} {f h g : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ ≤ M)
    (hMK : 1 < M ∨ (M = 1 ∧ 1 < K)) :
    1 ≤ M ∧
      Set.InjOn f (ball (0 : ℂ) (boundedDerivRadius K M)) ∧
      ball (0 : ℂ) (boundedDerivSchlichtRadius K M) ⊆
        f '' ball (0 : ℂ) (boundedDerivRadius K M) ∧
      IsSchlichtDisk f 0 (boundedDerivSchlichtRadius K M) := by
  refine injOn_and_isSchlichtDisk_of_norm_planarWirtingerDeriv_le hqr hf0 hlam0 (fun z hz ↦ ?_) hMK
  rw [planarWirtingerDeriv_eq_of_eqOn_add_conj isOpen_ball hh hg hfg hz]
  exact hbound z hz

/-- Sharpness of `boundedDerivRadius 1 M = 1 / M` and `boundedDerivSchlichtRadius 1 M` (`1 < M`)
witnessed by `boundedStretchExtremal M`, which satisfies `‖deriv (boundedStretchExtremal M) z‖ ≤ M`
everywhere on `ball 0 1` while failing injectivity on `ball 0 r` for every
`r > boundedDerivRadius 1 M`. -/
theorem norm_deriv_boundedStretchExtremal_le_and_sharp {M : ℝ} (hM : 1 < M) :
    boundedDerivRadius 1 M = 1 / M ∧
      boundedDerivSchlichtRadius 1 M = boundedStretchSchlichtRadius M ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖deriv (boundedStretchExtremal M) z‖ ≤ M) ∧
      (∀ r > boundedDerivRadius 1 M,
        ¬ Set.InjOn (boundedStretchExtremal M) (ball (0 : ℂ) r)) ∧
      (boundedDerivSchlichtRadius 1 M : ℂ) ∉
        boundedStretchExtremal M '' ball (0 : ℂ) (boundedDerivRadius 1 M) := by
  have hM_pos : 0 < M := by linarith
  have hr6 : boundedDerivRadius 1 M = 1 / M := by
    rw [boundedDerivRadius_def]; ring
  have hr7 : boundedDerivSchlichtRadius 1 M = boundedStretchSchlichtRadius M := by
    rw [boundedDerivSchlichtRadius_eq one_pos hM_pos]
    congr 1; ring
  have hderiv_le : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (boundedStretchExtremal M) z‖ ≤ M := fun z hz ↦ by
    have hd := (differentiableOn_boundedStretchExtremal hM).differentiableAt
      (isOpen_ball.mem_nhds hz)
    have hlt := maxDirectionalStretch_boundedStretchExtremal_lt hM hz
    rw [maxDirectionalStretch_apply, planarWirtingerDeriv_of_differentiableAt hd,
      planarWirtingerDerivBar_of_differentiableAt hd, norm_zero, add_zero] at hlt
    exact hlt.le
  refine ⟨hr6, hr7, hderiv_le, fun r hr ↦ ?_, ?_⟩
  · rw [hr6] at hr
    exact not_injOn_ball_boundedStretchExtremal_of_gt hM hr
  · rw [hr6, hr7]
    exact boundedStretchSchlichtRadius_notMem_image_boundedStretchExtremal hM

/-- Intrinsic Wirtinger-derivative boundary rigidity (`M = 1`, `K = 1`): if `f` is `K`-quasiregular
harmonic on `ball 0 1` with `f 0 = 0`, `minDirectionalStretch f 0 = 1`,
`‖planarWirtingerDeriv f z‖ ≤ M` on `ball 0 1`, `M = 1`, and `K = 1`, then `f` is a rotation
`z ↦ exp(θ * I) * z` on `ball 0 1`, injective on `ball 0 1` with `f '' ball 0 1 = ball 0 1`, and
`IsSchlichtDisk f 0 1`. -/
theorem eq_exp_mul_id_and_isSchlichtDisk_of_norm_planarWirtingerDeriv_le_one
    {K M : ℝ} {f : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖planarWirtingerDeriv f z‖ ≤ M)
    (hM1 : M = 1) (hK1 : K = 1) :
    (∃ θ : ℝ, ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp ((θ : ℂ) * I) * z) ∧
      Set.InjOn f (ball (0 : ℂ) 1) ∧
      f '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 ∧
      IsSchlichtDisk f 0 1 := by
  have hmax : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ 1 := fun z hz ↦ by
    have h1 := maxDirectionalStretch_le_two_mul_div_of_isQuasiregularHarmonicOn hqr hz
    have h2 := hbound z hz
    rw [hK1] at h1
    rw [hM1] at h2
    linarith
  exact ⟨eq_exp_mul_id_of_isSensePreservingOn_of_maxDirectionalStretch_le_one
      hqr.2.1 hqr.2.2.1 hf0 hlam0 hmax,
    injOn_and_isSchlichtDisk_of_maxDirectionalStretch_le_one hqr.2.2.1 hf0 hlam0 hmax⟩

/-- Boundary rigidity (`M = 1`, `K = 1`) for decomposed mappings `f = h + conj g` with
`‖deriv h z‖ ≤ M` on `ball 0 1`: `f` is a rotation `z ↦ exp(θ * I) * z`, injective on `ball 0 1`
with `f '' ball 0 1 = ball 0 1`, and `IsSchlichtDisk f 0 1`. -/
theorem eq_exp_mul_id_and_isSchlichtDisk_of_norm_deriv_analytic_le_one
    {K M : ℝ} {f h g : ℂ → ℂ}
    (hqr : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ ≤ M)
    (hM1 : M = 1) (hK1 : K = 1) :
    (∃ θ : ℝ, ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp ((θ : ℂ) * I) * z) ∧
      Set.InjOn f (ball (0 : ℂ) 1) ∧
      f '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 ∧
      IsSchlichtDisk f 0 1 := by
  refine eq_exp_mul_id_and_isSchlichtDisk_of_norm_planarWirtingerDeriv_le_one
    hqr hf0 hlam0 (fun z hz ↦ ?_) hM1 hK1
  rw [planarWirtingerDeriv_eq_of_eqOn_add_conj isOpen_ball hh hg hfg hz]
  exact hbound z hz

/-- Exact factor-of-four identity relating `boundedDerivRadius K M` to the Liu--Xu radius
`(K + 1) / (8 * K * M)`. -/
theorem boundedDerivRadius_eq_four_mul_liuXu (K M : ℝ) :
    boundedDerivRadius K M = 4 * ((K + 1) / (8 * K * M)) := by
  rw [boundedDerivRadius_def]
  have h8 : (8 : ℝ) * K * M = 4 * (2 * K * M) := by ring
  rw [h8, mul_div_assoc', mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]

/-- Right-hand limit `Tendsto (boundedDerivRadius K) (𝓝[>] 1) (𝓝 ((K + 1) / (2 * K)))` as
`M → 1⁺` for `K ≠ 0` (together with the quantitative benchmark `(1.1 + 1) / (2 * 1.1) > 95 / 100`).
-/
theorem tendsto_boundedDerivRadius_nhdsWithin_one_right {K : ℝ} (hK : K ≠ 0) :
    Tendsto (fun M : ℝ ↦ boundedDerivRadius K M) (𝓝[>] 1) (𝓝 ((K + 1) / (2 * K))) := by
  have hcont : ContinuousAt (fun M : ℝ ↦ (K + 1) / (2 * K * M)) 1 :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by simpa using hK)
  have ht : Tendsto (fun M : ℝ ↦ boundedDerivRadius K M) (𝓝 1) (𝓝 ((K + 1) / (2 * K))) := by
    simpa [boundedDerivRadius_def] using hcont.tendsto
  exact tendsto_nhdsWithin_of_tendsto_nhds ht

/-- Right-hand limit `Tendsto (fun K ↦ (K + 1) / (2 * K)) (𝓝[>] 1) (𝓝 1)` as `K → 1⁺`. -/
theorem tendsto_lim_boundedDerivRadius_nhdsWithin_one_right :
    Tendsto (fun K : ℝ ↦ (K + 1) / (2 * K)) (𝓝[>] 1) (𝓝 1) := by
  have hcont : ContinuousAt (fun K : ℝ ↦ (K + 1) / (2 * K)) 1 :=
    (continuousAt_id.add continuousAt_const).div
      (continuousAt_const.mul continuousAt_id) (by norm_num)
  have ht : Tendsto (fun K : ℝ ↦ (K + 1) / (2 * K)) (𝓝 1) (𝓝 1) := by
    simpa using hcont.tendsto
  exact tendsto_nhdsWithin_of_tendsto_nhds ht

end BoundedDerivative

/-! ### Section 5: Non-Holomorphic `K > 1` Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-holomorphic `2`-quasiregular harmonic mapping
`f(z) = (4 / 3) * z + conj ((1 / 3) * z)` simultaneously instantiating the bounded-minimal-stretch,
bounded-analytic-part, and bounded-analytic-derivative Landau theorems (`K = 2`, `M = 4 / 3`). -/
theorem nonholomorphic_two_quasiregular_witness_bounded_analytic_and_deriv :
    let h : ℂ → ℂ := fun z ↦ (4 / 3 : ℂ) * z
    let g : ℂ → ℂ := fun z ↦ (1 / 3 : ℂ) * z
    let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
    ¬ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
      IsQuasiregularHarmonicOn 2 f (ball (0 : ℂ) 1) ∧
      f 0 = 0 ∧
      minDirectionalStretch f 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ 4 / 3) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ 4 / 3) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ ≤ 4 / 3) ∧
      Set.InjOn f (ball (0 : ℂ) (1 / (2 * (4 / 3)))) ∧
      IsSchlichtDisk f 0 (boundedStretchSchlichtRadius (2 * (4 / 3))) ∧
      Set.InjOn f (ball (0 : ℂ) (boundedAnalyticRadius 2 (4 / 3))) ∧
      IsSchlichtDisk f 0 (boundedAnalyticSchlichtRadius 2 (4 / 3)) ∧
      Set.InjOn f (ball (0 : ℂ) (boundedDerivRadius 2 (4 / 3))) ∧
      IsSchlichtDisk f 0 (boundedDerivSchlichtRadius 2 (4 / 3)) := by
  intro h g f
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul analyticOnNhd_id
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul analyticOnNhd_id
  have hhd : ∀ z : ℂ, DifferentiableAt ℂ h z :=
    fun z ↦ differentiableAt_id.const_mul (4 / 3 : ℂ)
  have hgd : ∀ z : ℂ, DifferentiableAt ℂ g z :=
    fun z ↦ differentiableAt_id.const_mul (1 / 3 : ℂ)
  have hdh : ∀ z : ℂ, deriv h z = (4 / 3 : ℂ) := fun z ↦
    ((hasDerivAt_id z).const_mul (4 / 3 : ℂ)).deriv.trans (mul_one _)
  have hdg : ∀ z : ℂ, deriv g z = (1 / 3 : ℂ) := fun z ↦
    ((hasDerivAt_id z).const_mul (1 / 3 : ℂ)).deriv.trans (mul_one _)
  have hdh_norm : ∀ z : ℂ, ‖deriv h z‖ = 4 / 3 := fun z ↦ by rw [hdh z]; norm_num
  have hdg_norm : ∀ z : ℂ, ‖deriv g z‖ = 1 / 3 := fun z ↦ by rw [hdg z]; norm_num
  have hnot_holo : ¬ DifferentiableOn ℂ f (ball (0 : ℂ) 1) := by
    intro hdiff
    have hd0 := hdiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hbar0 : planarWirtingerDerivBar f 0 = 0 := planarWirtingerDerivBar_of_differentiableAt hd0
    rw [planarWirtingerDerivBar_add_conj (hhd 0) (hgd 0), hdg 0] at hbar0
    have hn := congrArg norm hbar0
    norm_num at hn
  have hqr : IsQuasiregularHarmonicOn 2 f (ball (0 : ℂ) 1) := by
    refine ⟨by norm_num, fun z _ ↦ ?_, harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an,
      fun z _ ↦ ?_⟩
    · rw [planarWirtingerDerivBar_add_conj (hhd z) (hgd z),
        planarWirtingerDeriv_add_conj (hhd z) (hgd z), norm_conj, hdg_norm z, hdh_norm z]
      norm_num
    · rw [maxDirectionalStretch_add_conj (hhd z) (hgd z),
        minDirectionalStretch_add_conj (hhd z) (hgd z), hdh_norm z, hdg_norm z]
      norm_num
  have hf0 : f 0 = 0 := by simp [f, h, g]
  have hmin : ∀ z : ℂ, minDirectionalStretch f z = 1 := fun z ↦ by
    rw [minDirectionalStretch_add_conj (hhd z) (hgd z), hdh_norm z, hdg_norm z]
    norm_num
  have hlam0 : minDirectionalStretch f 0 = 1 := hmin 0
  have hmin_le : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ 4 / 3 := fun z _ ↦ by
    rw [hmin z]; norm_num
  have hh_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ 4 / 3 := fun z hz ↦ by
    dsimp only [h]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hc : ‖(4 / 3 : ℂ)‖ = 4 / 3 := by norm_num
    rw [norm_mul, hc]
    linarith
  have hdh_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ ≤ 4 / 3 := fun z _ ↦ (hdh_norm z).le
  obtain ⟨hinj1, _, hsch1⟩ :=
    injOn_and_isSchlichtDisk_of_minDirectionalStretch_le_of_one_lt_mul hqr hf0 hlam0 hmin_le
      (by norm_num)
  obtain ⟨_, hinj2, _, hsch2⟩ :=
    one_le_and_injOn_and_isSchlichtDisk_of_norm_analytic_le hqr hf0 hlam0 hh_an.differentiableOn
      hg_an.differentiableOn (fun _ _ ↦ rfl) hh_bound
  obtain ⟨_, hinj4, _, hsch4⟩ :=
    injOn_and_isSchlichtDisk_of_norm_deriv_analytic_le hqr hf0 hlam0 hh_an.differentiableOn
      hg_an.differentiableOn (fun _ _ ↦ rfl) hdh_bound (Or.inl (by norm_num))
  exact ⟨hnot_holo, hqr, hf0, hlam0, hmin_le, hh_bound, hdh_bound,
    hinj1, hsch1, hinj2, hsch2, hinj4, hsch4⟩

/-- Concrete non-holomorphic `9`-quasiregular harmonic witness (`M = 5 / 3`,
`f(z) = (5 / 3) * z + conj ((4 / 3) * z)`) instantiating the repaired `J_f(0) = 1` Landau theorem:
`f` is injective on `ball 0 (jacobianBoundedAnalyticRadius 9 (5 / 3))` and covers the repaired
schlicht disk of radius `jacobianBoundedAnalyticPrintedSchlichtRadius 9 (5 / 3) / 3`. -/
theorem nonholomorphic_nine_quasiregular_witness_jacobian_repaired :
    let h : ℂ → ℂ := fun z ↦ (5 / 3 : ℂ) * z
    let g : ℂ → ℂ := fun z ↦ (4 / 3 : ℂ) * z
    let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
    ¬ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
      IsQuasiregularHarmonicOn 9 f (ball (0 : ℂ) 1) ∧
      complexJacobian f 0 = 1 ∧
      Set.InjOn f (ball (0 : ℂ) (jacobianBoundedAnalyticRadius 9 (5 / 3))) ∧
      ball (0 : ℂ) (jacobianBoundedAnalyticPrintedSchlichtRadius 9 (5 / 3) / 3) ⊆
        f '' ball (0 : ℂ) (jacobianBoundedAnalyticRadius 9 (5 / 3)) ∧
      IsSchlichtDisk f 0 (jacobianBoundedAnalyticPrintedSchlichtRadius 9 (5 / 3) / 3) := by
  intro h g f
  obtain ⟨hqr, hf0, hJ0, hh, hg, hfg, hbound, _, _, _⟩ :=
    theorem_3_3_part_i_printed_schlicht_counterexample
  have hnot_holo : ¬ DifferentiableOn ℂ f (ball (0 : ℂ) 1) := by
    intro hdiff
    have hd0 := hdiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hbar0 : planarWirtingerDerivBar f 0 = 0 := planarWirtingerDerivBar_of_differentiableAt hd0
    have hhd0 : DifferentiableAt ℂ h 0 := differentiableAt_id.const_mul (5 / 3 : ℂ)
    have hgd0 : DifferentiableAt ℂ g 0 := differentiableAt_id.const_mul (4 / 3 : ℂ)
    have hdg0 : deriv g 0 = (4 / 3 : ℂ) :=
      ((hasDerivAt_id (0 : ℂ)).const_mul (4 / 3 : ℂ)).deriv.trans (mul_one _)
    rw [planarWirtingerDerivBar_add_conj hhd0 hgd0, hdg0] at hbar0
    have hn := congrArg norm hbar0
    norm_num at hn
  obtain ⟨_, _, hinj, hcov, hsch, _, _⟩ :=
    injOn_and_isSchlichtDisk_of_complexJacobian_eq_one_of_norm_analytic_le hqr hf0 hJ0 hh hg hfg
      hbound
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt9] at hcov hsch
  exact ⟨hnot_holo, hqr, hJ0, hinj, hcov, hsch⟩

end NonVacuityWitnesses

end Papers.arxiv_2607_04377
