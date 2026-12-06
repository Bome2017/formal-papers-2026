module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Mekhontsev, "The aspect ratio of the
   Twin Dragon is 1/φ", arXiv:2604.05010, https://arxiv.org/abs/2604.05010
   (DOI: https://doi.org/10.5281/zenodo.19440753). Original paper copyright (c) 2026 Dmitry
   Mekhontsev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.NumberTheory.Real.MetallicRatio
public import PaperLib.NumberTheory.Divisor.SquarefreeCore
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2604_05010.TwinDragon

/-!
# Gaussian-Integer Collinear Table Benchmarks, Lévy C, Heighway Dragon, and Conjugate Parallelogram

This module formalizes the remaining Section 2 benchmarks and rotational/reflective variants of
`arXiv:2604.05010`:
1. **Small Gaussian-integer collinear benchmarks (`tab:examples`)**: evaluates $\lambda^2 - 1$,
   $\mathbf{N}(\lambda^2 - 1)$, its square-free core $d$, and the exact aspect ratio and
   quadratic subfield $\mathbb{Q}(\sqrt{d})$ for $\lambda \in \{1 + i, 2 + i, 1 + 2i\}$.
2. **Lévy C curve, Heighway Dragon, and orthogonal two-map rotations (`ex:levy`)**: characterizes
   $u = 0$ for two-branch orientation-preserving unit rotations by $s_1 / s_0 = \pm i$ and proves
   that both the Lévy C curve ($s = (i, 1)$) and the Heighway Dragon ($s = (-1, i)$) have
   ellipticity $1/2$ and aspect ratio $1/\sqrt{3} < 1/\varphi$.
3. **Conjugate parallelogram (`ex:refl`)**: replaces the preserving Twin Dragon branches by
   orientation-reversing reflections $z \mapsto a(\bar{z} \pm 1)$, proves that the unique
   compact attractor is the convex parallelogram with vertices $\{\pm i, \pm(2 - i)\}$,
   identifies the invariant measure with its normalized uniform Lebesgue measure, and proves
   that its aspect ratio equals $1/\varphi^2 = (3 - \sqrt{5})/2 < 1/\varphi$.

## Main declarations

- `Papers.arxiv_2604_05010.measureAspectRatio_table_one_add_I`,
  `Papers.arxiv_2604_05010.measureAspectRatio_table_two_add_I`,
  `Papers.arxiv_2604_05010.measureAspectRatio_table_one_add_two_I`: small Gaussian-integer
  collinear table rows.
- `Papers.arxiv_2604_05010.presRotAvg_fin_two_eq_zero_iff`,
  `Papers.arxiv_2604_05010.levyCMeasure`,
  `Papers.arxiv_2604_05010.measureAspectRatio_levyCMeasure`,
  `Papers.arxiv_2604_05010.heighwayMeasure`,
  `Papers.arxiv_2604_05010.measureAspectRatio_heighwayMeasure`: orthogonal two-map rotation
  characterization and $1/\sqrt{3}$ aspect ratio for the Lévy C curve and Heighway Dragon.
- `Papers.arxiv_2604_05010.conjParallelogramAttractor`,
  `Papers.arxiv_2604_05010.conjParallelogramMeasure`,
  `Papers.arxiv_2604_05010.conjParallelogramAttractor_eq_convexHull`,
  `Papers.arxiv_2604_05010.measureAspectRatio_conjParallelogramMeasure`: conjugate
  parallelogram attractor and $1/\varphi^2$ aspect ratio.

## Source correspondence

- `tab:examples`:
  `Papers.arxiv_2604_05010.twinDragonBase_sq_sub_one`,
  `Papers.arxiv_2604_05010.norm_twinDragonBase_sq_sub_one`,
  `Papers.arxiv_2604_05010.sqfreeCore_norm_twinDragonBase_sq_sub_one`,
  `Papers.arxiv_2604_05010.measureAspectRatio_table_one_add_I`,
  `Papers.arxiv_2604_05010.tableTwoAddIBase_sq_sub_one`,
  `Papers.arxiv_2604_05010.norm_tableTwoAddIBase_sq_sub_one`,
  `Papers.arxiv_2604_05010.sqfreeCore_norm_tableTwoAddIBase_sq_sub_one`,
  `Papers.arxiv_2604_05010.measureAspectRatio_table_two_add_I`,
  `Papers.arxiv_2604_05010.tableOneAddTwoIBase_sq_sub_one`,
  `Papers.arxiv_2604_05010.norm_tableOneAddTwoIBase_sq_sub_one`,
  `Papers.arxiv_2604_05010.sqfreeCore_norm_tableOneAddTwoIBase_sq_sub_one`,
  `Papers.arxiv_2604_05010.measureAspectRatio_table_one_add_two_I`
- `ex:levy`:
  `Papers.arxiv_2604_05010.presRotAvg_fin_two_eq_zero_iff`,
  `Papers.arxiv_2604_05010.levyCRot`, `Papers.arxiv_2604_05010.levyCAttractor`,
  `Papers.arxiv_2604_05010.levyCMeasure`, `Papers.arxiv_2604_05010.presRotAvg_levyCRot`,
  `Papers.arxiv_2604_05010.ifsEllipticity_levyC`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_levyCMeasure`,
  `Papers.arxiv_2604_05010.measureAspectRatio_levyCMeasure`,
  `Papers.arxiv_2604_05010.measureAspectRatio_levyCMeasure_lt_twinDragonMeasure`,
  `Papers.arxiv_2604_05010.heighwayRot`, `Papers.arxiv_2604_05010.heighwayAttractor`,
  `Papers.arxiv_2604_05010.heighwayMeasure`,
  `Papers.arxiv_2604_05010.presRotAvg_heighwayRot`,
  `Papers.arxiv_2604_05010.ifsEllipticity_heighway`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_heighwayMeasure`,
  `Papers.arxiv_2604_05010.measureAspectRatio_heighwayMeasure`
- `ex:refl`:
  `Papers.arxiv_2604_05010.conjParallelogramPres`,
  `Papers.arxiv_2604_05010.conjParallelogramAttractor`,
  `Papers.arxiv_2604_05010.conjParallelogramMeasure`,
  `Papers.arxiv_2604_05010.presRotAvg_conjParallelogram`,
  `Papers.arxiv_2604_05010.revRotAvg_conjParallelogram`,
  `Papers.arxiv_2604_05010.ifsSecondMoment_conjParallelogram`,
  `Papers.arxiv_2604_05010.norm_ifsSecondMoment_conjParallelogram`,
  `Papers.arxiv_2604_05010.ifsEllipticity_conjParallelogram`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_conjParallelogramMeasure_eq_div`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_conjParallelogramMeasure_eq_sub_div_two`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_conjParallelogramMeasure`,
  `Papers.arxiv_2604_05010.measureAspectRatio_conjParallelogramMeasure`,
  `Papers.arxiv_2604_05010.measureAspectRatio_conjParallelogramMeasure_eq_sub_div_two`,
  `Papers.arxiv_2604_05010.isRatSqrt_measureAspectRatio_conjParallelogramMeasure`,
  `Papers.arxiv_2604_05010.inv_goldenRatio_sq_lt_inv_goldenRatio`,
  `Papers.arxiv_2604_05010.measureAspectRatio_conjParallelogramMeasure_lt_twinDragonMeasure`,
  `Papers.arxiv_2604_05010.conjParallelogramAttractor_eq_convexHull`,
  `Papers.arxiv_2604_05010.conjParallelogramMeasure_eq_normalizedVolume`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_05010

open Dynamics

section TableOneExamples

open PaperLib
open scoped Real

private lemma norm_inv_gaussianInt_pos_and_lt_one {lam : GaussianInt} (hlam : 1 < lam.norm) :
    0 < ‖((lam : ℂ)⁻¹)‖ ∧ ‖((lam : ℂ)⁻¹)‖ < 1 := by
  have hnorm_sq : ‖(lam : ℂ)‖ ^ 2 = (lam.norm : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, GaussianInt.intCast_real_norm]
  have hgt1 : 1 < ‖(lam : ℂ)‖ ^ 2 := by
    rw [hnorm_sq]; exact_mod_cast hlam
  have hgt : 1 < ‖(lam : ℂ)‖ := by nlinarith [norm_nonneg (lam : ℂ)]
  rw [norm_inv]
  exact ⟨inv_pos.mpr (zero_lt_one.trans hgt), inv_lt_one_of_one_lt₀ hgt⟩

private lemma sq_measureAspectRatio_of_inv_gaussianInt {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : GaussianInt} (hlam : 1 < lam.norm) (ha : ‖((lam : ℂ)⁻¹)‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0)
    (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool} (hpres : ∀ k, pres k = true)
    (hκ : digitAnisotropy t = 1) :
    (measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2 =
      (√(((lam ^ 2 - 1).norm : ℝ)) - ((lam.norm : ℝ) - 1)) /
        (√(((lam ^ 2 - 1).norm : ℝ)) + ((lam.norm : ℝ) - 1)) := by
  obtain ⟨ha₀, _⟩ := norm_inv_gaussianInt_pos_and_lt_one hlam
  rw [sq_measureAspectRatio_of_rot_one ha₀ ha hs hs₁ ht₀ ht_ne hpres, hκ, mul_one]
  have hN_pos : (0 : ℝ) < (lam.norm : ℝ) := by
    have : (1 : ℝ) < (lam.norm : ℝ) := by exact_mod_cast hlam
    linarith
  have hN_ne : (lam.norm : ℝ) ≠ 0 := hN_pos.ne'
  have hlam_ne : (lam : ℂ) ≠ 0 := by
    intro h0
    have := GaussianInt.toComplex_eq_zero.mp h0
    subst this
    simp at hlam
  have hnorm_a_sq : ‖((lam : ℂ)⁻¹)‖ ^ 2 = 1 / (lam.norm : ℝ) := by
    rw [norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm, one_div]
  have hdiff_eq : 1 - ((lam : ℂ)⁻¹) ^ 2 = (((lam ^ 2 - 1 : GaussianInt) : ℂ)) / (lam : ℂ) ^ 2 := by
    rw [GaussianInt.toComplex.map_sub, GaussianInt.toComplex.map_pow, GaussianInt.toComplex.map_one]
    field_simp
  have hnorm_diff : ‖1 - ((lam : ℂ)⁻¹) ^ 2‖ = √(((lam ^ 2 - 1).norm : ℝ)) / (lam.norm : ℝ) := by
    rw [hdiff_eq, norm_div, norm_pow, ← Complex.normSq_eq_norm_sq,
      ← GaussianInt.intCast_real_norm]
    congr 1
    rw [← Real.sqrt_sq (norm_nonneg ((lam ^ 2 - 1 : GaussianInt) : ℂ)),
      ← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm]
  rw [hnorm_diff, hnorm_a_sq]
  field_simp

/-- For $\lambda = 1 + i \in \mathbb{Z}[i]$, $\lambda^2 - 1 = -1 + 2i$. -/
theorem twinDragonBase_sq_sub_one : twinDragonBase ^ 2 - 1 = ⟨-1, 2⟩ := by decide

/-- For $\lambda = 1 + i \in \mathbb{Z}[i]$, $\mathbf{N}(\lambda^2 - 1) = 5$. -/
@[simp, grind =]
theorem norm_twinDragonBase_sq_sub_one : (twinDragonBase ^ 2 - 1).norm = 5 := by decide

/-- For $\lambda = 1 + i \in \mathbb{Z}[i]$, the square-free core of $\mathbf{N}(\lambda^2 - 1)$
equals $5$. -/
@[grind =]
theorem sqfreeCore_norm_twinDragonBase_sq_sub_one :
    Nat.sqfreeCore (twinDragonBase ^ 2 - 1).norm.natAbs = 5 := by
  have hn : (twinDragonBase ^ 2 - 1).norm.natAbs = 5 := by decide
  rw [hn]
  exact Nat.sqfreeCore_of_squarefree (Nat.prime_iff.mp (by decide : Nat.Prime 5)).squarefree

/-- Collinear Gaussian-integer benchmark ($\lambda = 1 + i$): any centered non-degenerate collinear
IFS with $a = 1/\lambda$, trivial rotations $s_k = 1$, and orientation-preserving branches has
aspect ratio $1/\varphi = (\sqrt{5} - 1)/2$ with $\mathrm{AR}^2 \in \mathbb{Q}(\sqrt{5})$. -/
theorem measureAspectRatio_table_one_add_I {ι : Type*} [Fintype ι] [Nonempty ι]
    {ha : ‖((twinDragonBase : ℂ)⁻¹)‖ < 1} {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (hs₁ : ∀ k, s k = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0)
    {pres : ι → Bool} (hpres : ∀ k, pres k = true) (hκ : digitAnisotropy t = 1) :
    let μ := ifsSelfSimilarMeasure ha hs t pres
    measureAspectRatio μ = 1 / Real.goldenRatio ∧
      measureAspectRatio μ = (√5 - 1) / 2 ∧
      Real.IsRatSqrt 5 ((measureAspectRatio μ) ^ 2) := by
  intro μ
  have hsq : (measureAspectRatio μ) ^ 2 = (√5 - 1) / (√5 + 1) := by
    have h := sq_measureAspectRatio_of_inv_gaussianInt (lam := twinDragonBase) (by decide) ha
      hs hs₁ ht₀ ht_ne hpres hκ
    rw [norm_twinDragonBase_sq_sub_one, norm_twinDragonBase,
      show ((5 : ℤ) : ℝ) = 5 by norm_num, show ((2 : ℤ) : ℝ) - 1 = 1 by norm_num] at h
    exact h
  have hsq_eq : (measureAspectRatio μ) ^ 2 = (measureAspectRatio twinDragonMeasure) ^ 2 := by
    rw [hsq, sq_measureAspectRatio_twinDragonMeasure_eq_div]
  have hAR : measureAspectRatio μ = measureAspectRatio twinDragonMeasure := by
    nlinarith [measureAspectRatio_nonneg μ, measureAspectRatio_nonneg twinDragonMeasure]
  refine ⟨hAR.trans measureAspectRatio_twinDragonMeasure,
    hAR.trans measureAspectRatio_twinDragonMeasure_eq_sqrt_five_sub_one_div_two, ?_⟩
  rw [hsq_eq, sq_measureAspectRatio_twinDragonMeasure_eq_sub_div_two]
  exact Real.isRatSqrt_iff.mpr ⟨3 / 2, -1 / 2, by push_cast; ring⟩

/-- For $\lambda = 2 + i \in \mathbb{Z}[i]$, $\lambda^2 - 1 = 2 + 4i$. -/
theorem tableTwoAddIBase_sq_sub_one : (⟨2, 1⟩ : GaussianInt) ^ 2 - 1 = ⟨2, 4⟩ := by decide

/-- For $\lambda = 2 + i \in \mathbb{Z}[i]$, $\mathbf{N}(\lambda^2 - 1) = 20$. -/
theorem norm_tableTwoAddIBase_sq_sub_one : ((⟨2, 1⟩ : GaussianInt) ^ 2 - 1).norm = 20 := by decide

/-- For $\lambda = 2 + i \in \mathbb{Z}[i]$, the square-free core of $\mathbf{N}(\lambda^2 - 1) =
20$ equals $5$. -/
theorem sqfreeCore_norm_tableTwoAddIBase_sq_sub_one :
    Nat.sqfreeCore ((⟨2, 1⟩ : GaussianInt) ^ 2 - 1).norm.natAbs = 5 := by
  have hn : ((⟨2, 1⟩ : GaussianInt) ^ 2 - 1).norm.natAbs = 2 ^ 2 * 5 := by decide
  rw [hn]
  exact Nat.sqfreeCore_sq_mul_of_squarefree
    (Nat.prime_iff.mp (by decide : Nat.Prime 5)).squarefree (by decide)

/-- Contractivity $\|(2 + i)^{-1}\| < 1$. -/
theorem norm_inv_tableTwoAddIBase_lt_one : ‖(((⟨2, 1⟩ : GaussianInt) : ℂ)⁻¹)‖ < 1 :=
  (norm_inv_gaussianInt_pos_and_lt_one (by decide : 1 < (⟨2, 1⟩ : GaussianInt).norm)).2

/-- Collinear Gaussian-integer benchmark ($\lambda = 2 + i$): any centered non-degenerate collinear
IFS with $a = 1/\lambda$, trivial rotations $s_k = 1$, and orientation-preserving branches has
aspect ratio $1/\varphi^3 = \sqrt{5} - 2 = (\mu_4)^{-1}$ with
$\mathrm{AR}^2 \in \mathbb{Q}(\sqrt{5})$. -/
theorem measureAspectRatio_table_two_add_I {ι : Type*} [Fintype ι] [Nonempty ι]
    {ha : ‖(((⟨2, 1⟩ : GaussianInt) : ℂ)⁻¹)‖ < 1} {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (hs₁ : ∀ k, s k = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0)
    {pres : ι → Bool} (hpres : ∀ k, pres k = true) (hκ : digitAnisotropy t = 1) :
    let μ := ifsSelfSimilarMeasure ha hs t pres
    measureAspectRatio μ = 1 / Real.goldenRatio ^ 3 ∧
      measureAspectRatio μ = √5 - 2 ∧
      measureAspectRatio μ = (Real.metallicRatio 4)⁻¹ ∧
      Real.IsRatSqrt 5 ((measureAspectRatio μ) ^ 2) := by
  intro μ
  have hsq : (measureAspectRatio μ) ^ 2 = (√5 - 2) ^ 2 := by
    have h := sq_measureAspectRatio_of_inv_gaussianInt (lam := (⟨2, 1⟩ : GaussianInt)) (by decide)
      ha hs hs₁ ht₀ ht_ne hpres hκ
    rw [norm_tableTwoAddIBase_sq_sub_one,
      (by decide : (⟨2, 1⟩ : GaussianInt).norm = 5)] at h
    have h20 : √(20 : ℝ) = 2 * √5 := by
      rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [show ((20 : ℤ) : ℝ) = 20 by norm_num, show ((5 : ℤ) : ℝ) - 1 = 4 by norm_num, h20] at h
    have hden : (2 * √5 + 4 : ℝ) ≠ 0 := by positivity
    rw [h, div_eq_iff hden]
    symm
    calc (√5 - 2) ^ 2 * (2 * √5 + 4)
        = 2 * (√5 - 2) * (√5 ^ 2 - 4) := by ring
      _ = 2 * √5 - 4 := by rw [Real.sq_sqrt (by norm_num)]; ring
  have hs5_gt : 0 < √5 - 2 := by
    have : (2 : ℝ) < √5 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hAR : measureAspectRatio μ = √5 - 2 := by nlinarith [measureAspectRatio_nonneg μ]
  have hm4 : √5 - 2 = (Real.metallicRatio 4)⁻¹ := Real.inv_metallicRatio_four.symm
  have hφ3 : (Real.metallicRatio 4)⁻¹ = 1 / Real.goldenRatio ^ 3 := by
    rw [Real.inv_metallicRatio_four_eq_inv_goldenRatio_cube, one_div]
  refine ⟨hAR.trans (hm4.trans hφ3), hAR, hAR.trans hm4, ?_⟩
  rw [hsq]
  have hexp : (√5 - 2) ^ 2 = 9 - 4 * √5 := by
    calc (√5 - 2) ^ 2 = √5 ^ 2 - 4 * √5 + 4 := by ring
      _ = 9 - 4 * √5 := by rw [Real.sq_sqrt (by norm_num)]; ring
  rw [hexp]
  exact Real.isRatSqrt_iff.mpr ⟨9, -4, by push_cast; ring⟩

/-- Concrete unconditional specialization of
`Papers.arxiv_2604_05010.measureAspectRatio_table_two_add_I` on
`Papers.arxiv_2604_05010.twinDragonDigits`. -/
theorem measureAspectRatio_table_two_add_I_twinDragonDigits :
    measureAspectRatio (ifsSelfSimilarMeasure norm_inv_tableTwoAddIBase_lt_one norm_twinDragonRot
      twinDragonDigits twinDragonPres) = 1 / Real.goldenRatio ^ 3 :=
  (measureAspectRatio_table_two_add_I norm_twinDragonRot twinDragonRot_apply sum_twinDragonDigits
    exists_twinDragonDigits_ne_zero twinDragonPres_apply digitAnisotropy_twinDragonDigits).1

/-- For $\lambda = 1 + 2i \in \mathbb{Z}[i]$, $\lambda^2 - 1 = -4 + 4i$. -/
theorem tableOneAddTwoIBase_sq_sub_one : (⟨1, 2⟩ : GaussianInt) ^ 2 - 1 = ⟨-4, 4⟩ := by decide

/-- For $\lambda = 1 + 2i \in \mathbb{Z}[i]$, $\mathbf{N}(\lambda^2 - 1) = 32$. -/
theorem norm_tableOneAddTwoIBase_sq_sub_one :
    ((⟨1, 2⟩ : GaussianInt) ^ 2 - 1).norm = 32 := by decide

/-- For $\lambda = 1 + 2i \in \mathbb{Z}[i]$, the square-free core of $\mathbf{N}(\lambda^2 - 1) =
32$ equals $2$. -/
theorem sqfreeCore_norm_tableOneAddTwoIBase_sq_sub_one :
    Nat.sqfreeCore ((⟨1, 2⟩ : GaussianInt) ^ 2 - 1).norm.natAbs = 2 := by
  have hn : ((⟨1, 2⟩ : GaussianInt) ^ 2 - 1).norm.natAbs = 4 ^ 2 * 2 := by decide
  rw [hn]
  exact Nat.sqfreeCore_sq_mul_of_squarefree Nat.squarefree_two (by decide)

/-- Contractivity $\|(1 + 2i)^{-1}\| < 1$. -/
theorem norm_inv_tableOneAddTwoIBase_lt_one : ‖(((⟨1, 2⟩ : GaussianInt) : ℂ)⁻¹)‖ < 1 :=
  (norm_inv_gaussianInt_pos_and_lt_one (by decide : 1 < (⟨1, 2⟩ : GaussianInt).norm)).2

/-- Collinear Gaussian-integer benchmark ($\lambda = 1 + 2i$): any centered non-degenerate collinear
IFS with $a = 1/\lambda$, trivial rotations $s_k = 1$, and orientation-preserving branches has
aspect ratio equal to the reciprocal silver ratio $\sqrt{2} - 1 = (\mu_2)^{-1}$ with
$\mathrm{AR}^2 \in \mathbb{Q}(\sqrt{2})$. -/
theorem measureAspectRatio_table_one_add_two_I {ι : Type*} [Fintype ι] [Nonempty ι]
    {ha : ‖(((⟨1, 2⟩ : GaussianInt) : ℂ)⁻¹)‖ < 1} {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (hs₁ : ∀ k, s k = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0)
    {pres : ι → Bool} (hpres : ∀ k, pres k = true) (hκ : digitAnisotropy t = 1) :
    let μ := ifsSelfSimilarMeasure ha hs t pres
    measureAspectRatio μ = √2 - 1 ∧
      measureAspectRatio μ = (Real.metallicRatio 2)⁻¹ ∧
      Real.IsRatSqrt 2 ((measureAspectRatio μ) ^ 2) := by
  intro μ
  have hnorm12 : (⟨1, 2⟩ : GaussianInt).norm = 5 := by decide
  have hsq : (measureAspectRatio μ) ^ 2 = (√2 - 1) ^ 2 := by
    have h := sq_measureAspectRatio_of_inv_gaussianInt (lam := (⟨1, 2⟩ : GaussianInt)) (by decide)
      ha hs hs₁ ht₀ ht_ne hpres hκ
    rw [norm_tableOneAddTwoIBase_sq_sub_one, hnorm12] at h
    have h32 : √(32 : ℝ) = 4 * √2 := by
      rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [show ((32 : ℤ) : ℝ) = 32 by norm_num, show ((5 : ℤ) : ℝ) - 1 = 4 by norm_num, h32] at h
    have hden : (4 * √2 + 4 : ℝ) ≠ 0 := by positivity
    rw [h, div_eq_iff hden]
    symm
    calc (√2 - 1) ^ 2 * (4 * √2 + 4)
        = 4 * (√2 - 1) * (√2 ^ 2 - 1) := by ring
      _ = 4 * √2 - 4 := by rw [Real.sq_sqrt (by norm_num)]; ring
  have hs2_gt : 0 < √2 - 1 := by
    have : (1 : ℝ) < √2 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hAR : measureAspectRatio μ = √2 - 1 := by
    nlinarith [measureAspectRatio_nonneg μ]
  refine ⟨hAR, hAR.trans Real.inv_metallicRatio_two.symm, ?_⟩
  rw [hsq]
  have hexp : (√2 - 1) ^ 2 = 3 - 2 * √2 := by
    calc (√2 - 1) ^ 2 = √2 ^ 2 - 2 * √2 + 1 := by ring
      _ = 3 - 2 * √2 := by rw [Real.sq_sqrt (by norm_num)]; ring
  rw [hexp]
  exact Real.isRatSqrt_iff.mpr ⟨3, -2, by push_cast; ring⟩

/-- Concrete unconditional specialization of
`Papers.arxiv_2604_05010.measureAspectRatio_table_one_add_two_I` on
`Papers.arxiv_2604_05010.twinDragonDigits`. -/
theorem measureAspectRatio_table_one_add_two_I_twinDragonDigits :
    measureAspectRatio (ifsSelfSimilarMeasure norm_inv_tableOneAddTwoIBase_lt_one norm_twinDragonRot
      twinDragonDigits twinDragonPres) = √2 - 1 :=
  (measureAspectRatio_table_one_add_two_I norm_twinDragonRot twinDragonRot_apply
    sum_twinDragonDigits exists_twinDragonDigits_ne_zero twinDragonPres_apply
    digitAnisotropy_twinDragonDigits).1

end TableOneExamples

section LevyCAndHeighwayDragon

open MeasureTheory TopologicalSpace
open scoped Real

/-- **Two-Map Orthogonal Rotation Criterion**: for unit rotations $s : \mathrm{Fin}\,2 \to S^1$
with orientation-preserving branches, the rotation average $u = (s_0^2 + s_1^2)/2$ vanishes if and
only if $s_1 / s_0 = \pm i$ (the two branch rotations differ by $90^\circ$). -/
theorem presRotAvg_fin_two_eq_zero_iff {s : Fin 2 → ℂ} (hs : ∀ k : Fin 2, ‖s k‖ = 1) :
    presRotAvg s (fun _ ↦ true) = 0 ↔ s 1 / s 0 = Complex.I ∨ s 1 / s 0 = -Complex.I := by
  have hs0 : s 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hs 0]; exact one_ne_zero)
  rw [presRotAvg_def, Fin.sum_univ_two, Fintype.card_fin]
  simp only [↓reduceIte, Nat.cast_ofNat, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]
  have hfac : (s 0) ^ 2 + (s 1) ^ 2 =
      (s 0) ^ 2 * (s 1 / s 0 - Complex.I) * (s 1 / s 0 + Complex.I) := by
    have hq : s 0 * (s 1 / s 0) = s 1 := mul_div_cancel₀ (s 1) hs0
    calc (s 0) ^ 2 + (s 1) ^ 2
        = (s 0) ^ 2 + (s 0 * (s 1 / s 0)) ^ 2 := by rw [hq]
      _ = (s 0) ^ 2 * ((s 1 / s 0) ^ 2 - Complex.I * Complex.I) := by
            rw [Complex.I_mul_I]; ring
      _ = (s 0) ^ 2 * (s 1 / s 0 - Complex.I) * (s 1 / s 0 + Complex.I) := by ring
  rw [hfac, mul_assoc, mul_eq_zero, or_iff_right (pow_ne_zero 2 hs0), mul_eq_zero,
    sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- For any two-map orientation-preserving IFS with Twin Dragon contraction $a = (1 - i)/2$,
Twin Dragon digits $t = (-1, 1)$, unit rotations $\|s_k\| = 1$, and vanishing rotation average
$u = 0$, the ellipticity equals $\rho = 1 / 2$. -/
theorem ifsEllipticity_twinDragon_of_presRotAvg_eq_zero {s : Fin 2 → ℂ}
    (hs : ∀ k : Fin 2, ‖s k‖ = 1) (hu : presRotAvg s twinDragonPres = 0) :
    ifsEllipticity norm_twinDragonContraction_lt_one hs twinDragonDigits twinDragonPres =
      1 / 2 := by
  rw [ifsEllipticity_of_pres norm_twinDragonContraction_pos norm_twinDragonContraction_lt_one hs
    sum_twinDragonDigits twinDragonPres_apply, hu, mul_zero, sub_zero, norm_one, one_mul,
    norm_sq_twinDragonContraction, algebraicVariance_twinDragonDigits,
    digitVariance_twinDragonDigits, norm_one]
  norm_num

/-- Under the hypotheses of
`Papers.arxiv_2604_05010.ifsEllipticity_twinDragon_of_presRotAvg_eq_zero`, the squared
geometric aspect ratio equals $1 / 3$. -/
theorem sq_measureAspectRatio_twinDragon_of_presRotAvg_eq_zero {s : Fin 2 → ℂ}
    (hs : ∀ k : Fin 2, ‖s k‖ = 1) (hu : presRotAvg s twinDragonPres = 0) :
    (measureAspectRatio
      (ifsSelfSimilarMeasure norm_twinDragonContraction_lt_one hs
        twinDragonDigits twinDragonPres)) ^ 2 = 1 / 3 := by
  rw [sq_measureAspectRatio_ifsSelfSimilarMeasure norm_twinDragonContraction_pos
    norm_twinDragonContraction_lt_one hs sum_twinDragonDigits exists_twinDragonDigits_ne_zero
    twinDragonPres, ifsEllipticity_twinDragon_of_presRotAvg_eq_zero hs hu]
  norm_num

/-- Under the hypotheses of
`Papers.arxiv_2604_05010.ifsEllipticity_twinDragon_of_presRotAvg_eq_zero`, the
geometric aspect ratio equals $1 / \sqrt{3}$. -/
theorem measureAspectRatio_twinDragon_of_presRotAvg_eq_zero {s : Fin 2 → ℂ}
    (hs : ∀ k : Fin 2, ‖s k‖ = 1) (hu : presRotAvg s twinDragonPres = 0) :
    measureAspectRatio
      (ifsSelfSimilarMeasure norm_twinDragonContraction_lt_one hs
        twinDragonDigits twinDragonPres) = 1 / √3 := by
  rw [measureAspectRatio_ifsSelfSimilarMeasure norm_twinDragonContraction_pos
    norm_twinDragonContraction_lt_one hs sum_twinDragonDigits exists_twinDragonDigits_ne_zero
    twinDragonPres, ifsEllipticity_twinDragon_of_presRotAvg_eq_zero hs hu]
  rw [show ((1 : ℝ) - 1 / 2) / (1 + 1 / 2) = 1 / 3 by norm_num,
    Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Rotation family $s = (i, 1)$ of the Lévy C curve on `Fin 2`. -/
@[expose]
def levyCRot : Fin 2 → ℂ := ![Complex.I, 1]
/-- Definitional unfolding of `Papers.arxiv_2604_05010.levyCRot`. -/
lemma levyCRot_def : levyCRot = ![Complex.I, 1] := rfl
/-- First Lévy C rotation $s_0 = i$. -/
@[simp, grind =] lemma levyCRot_zero : levyCRot 0 = Complex.I := rfl
/-- Second Lévy C rotation $s_1 = 1$. -/
@[simp, grind =] lemma levyCRot_one : levyCRot 1 = 1 := rfl
/-- Unit-modulus property $\|s_k\| = 1$ for `Papers.arxiv_2604_05010.levyCRot`. -/
theorem norm_levyCRot (k : Fin 2) : ‖levyCRot k‖ = 1 := by fin_cases k <;> simp

/-- Compact attractor of the Lévy C curve IFS with $a = (1 - i)/2$, $s = (i, 1)$, and
$t = (-1, 1)$. -/
@[expose]
noncomputable def levyCAttractor : NonemptyCompacts ℂ :=
  ifsAttractor norm_twinDragonContraction_lt_one norm_levyCRot twinDragonDigits twinDragonPres

/-- Definitional unfolding of `Papers.arxiv_2604_05010.levyCAttractor`. -/
lemma levyCAttractor_def :
    levyCAttractor =
      ifsAttractor norm_twinDragonContraction_lt_one norm_levyCRot
        twinDragonDigits twinDragonPres := rfl

/-- Invariant self-similar probability measure of the Lévy C curve IFS. -/
@[expose]
noncomputable def levyCMeasure : Measure ℂ :=
  ifsSelfSimilarMeasure norm_twinDragonContraction_lt_one norm_levyCRot
    twinDragonDigits twinDragonPres

/-- Definitional unfolding of `Papers.arxiv_2604_05010.levyCMeasure`. -/
lemma levyCMeasure_def :
    levyCMeasure =
      ifsSelfSimilarMeasure norm_twinDragonContraction_lt_one norm_levyCRot
        twinDragonDigits twinDragonPres := rfl

/-- The Lévy C curve rotation average vanishes: $u = (i^2 + 1^2)/2 = 0$. -/
@[simp, grind =]
theorem presRotAvg_levyCRot : presRotAvg levyCRot twinDragonPres = 0 := by
  rw [twinDragonPres_def, (presRotAvg_fin_two_eq_zero_iff norm_levyCRot)]
  right
  rw [levyCRot_zero, levyCRot_one, one_div, Complex.inv_I]

/-- Complex second moment $\omega = -i / 2$ of the Lévy C curve IFS. -/
theorem ifsSecondMoment_levyC :
    ifsSecondMoment norm_twinDragonContraction_lt_one norm_levyCRot
      twinDragonDigits twinDragonPres = -Complex.I / 2 := by
  rw [ifsSecondMoment_of_pres norm_twinDragonContraction_lt_one norm_levyCRot
    sum_twinDragonDigits twinDragonPres_apply, presRotAvg_levyCRot, mul_zero, sub_zero, div_one,
    algebraicVariance_twinDragonDigits, mul_one, twinDragonContraction_sq]

/-- Ellipticity $\rho = 1 / 2$ of the Lévy C curve IFS. -/
theorem ifsEllipticity_levyC :
    ifsEllipticity norm_twinDragonContraction_lt_one norm_levyCRot
      twinDragonDigits twinDragonPres = 1 / 2 :=
  ifsEllipticity_twinDragon_of_presRotAvg_eq_zero norm_levyCRot presRotAvg_levyCRot

/-- Squared geometric aspect ratio $\mathrm{AR}^2 = 1 / 3$ of
`Papers.arxiv_2604_05010.levyCMeasure`. -/
theorem sq_measureAspectRatio_levyCMeasure :
    (measureAspectRatio levyCMeasure) ^ 2 = 1 / 3 := by
  rw [levyCMeasure_def]
  exact sq_measureAspectRatio_twinDragon_of_presRotAvg_eq_zero norm_levyCRot presRotAvg_levyCRot

/-- Geometric aspect ratio $\mathrm{AR} = 1 / \sqrt{3}$ of `Papers.arxiv_2604_05010.levyCMeasure`.
-/
theorem measureAspectRatio_levyCMeasure :
    measureAspectRatio levyCMeasure = 1 / √3 := by
  rw [levyCMeasure_def]
  exact measureAspectRatio_twinDragon_of_presRotAvg_eq_zero norm_levyCRot presRotAvg_levyCRot

/-- Adding the single $90^\circ$ rotation $s_0 \mapsto i$ strictly decreases the aspect ratio from
$1/\varphi$ (Twin Dragon) to $1/\sqrt{3}$ (Lévy C curve). -/
theorem measureAspectRatio_levyCMeasure_lt_twinDragonMeasure :
    measureAspectRatio levyCMeasure < measureAspectRatio twinDragonMeasure := by
  rw [measureAspectRatio_levyCMeasure, measureAspectRatio_twinDragonMeasure]
  have hφ_lt_s3 : Real.goldenRatio < √3 := by
    have hs5_lt : √5 < 3 := by
      rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq : Real.goldenRatio ^ 2 < √3 ^ 2 := by
      rw [Real.goldenRatio_sq, Real.goldenRatio, Real.sq_sqrt (by norm_num)]
      linarith
    nlinarith [Real.goldenRatio_pos, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  exact one_div_lt_one_div_of_lt Real.goldenRatio_pos hφ_lt_s3

/-- Rotation family $s = (-1, i)$ of the Heighway Dragon on `Fin 2`. -/
@[expose]
def heighwayRot : Fin 2 → ℂ := ![-1, Complex.I]
/-- Definitional unfolding of `Papers.arxiv_2604_05010.heighwayRot`. -/
lemma heighwayRot_def : heighwayRot = ![-1, Complex.I] := rfl
/-- First Heighway Dragon rotation $s_0 = -1$. -/
@[simp, grind =] lemma heighwayRot_zero : heighwayRot 0 = -1 := rfl
/-- Second Heighway Dragon rotation $s_1 = i$. -/
@[simp, grind =] lemma heighwayRot_one : heighwayRot 1 = Complex.I := rfl
/-- Unit-modulus property $\|s_k\| = 1$ for `Papers.arxiv_2604_05010.heighwayRot`. -/
theorem norm_heighwayRot (k : Fin 2) : ‖heighwayRot k‖ = 1 := by fin_cases k <;> simp

/-- Compact attractor of the Heighway Dragon IFS with $a = (1 - i)/2$, $s = (-1, i)$, and
$t = (-1, 1)$. -/
@[expose]
noncomputable def heighwayAttractor : NonemptyCompacts ℂ :=
  ifsAttractor norm_twinDragonContraction_lt_one norm_heighwayRot twinDragonDigits twinDragonPres

/-- Definitional unfolding of `Papers.arxiv_2604_05010.heighwayAttractor`. -/
lemma heighwayAttractor_def :
    heighwayAttractor =
      ifsAttractor norm_twinDragonContraction_lt_one norm_heighwayRot
        twinDragonDigits twinDragonPres := rfl

/-- Invariant self-similar probability measure of the Heighway Dragon IFS. -/
@[expose]
noncomputable def heighwayMeasure : Measure ℂ :=
  ifsSelfSimilarMeasure norm_twinDragonContraction_lt_one norm_heighwayRot
    twinDragonDigits twinDragonPres

/-- Definitional unfolding of `Papers.arxiv_2604_05010.heighwayMeasure`. -/
lemma heighwayMeasure_def :
    heighwayMeasure =
      ifsSelfSimilarMeasure norm_twinDragonContraction_lt_one norm_heighwayRot
        twinDragonDigits twinDragonPres := rfl

/-- The Heighway Dragon rotation average vanishes: $u = ((-1)^2 + i^2)/2 = 0$. -/
@[simp, grind =]
theorem presRotAvg_heighwayRot : presRotAvg heighwayRot twinDragonPres = 0 := by
  rw [twinDragonPres_def, (presRotAvg_fin_two_eq_zero_iff norm_heighwayRot)]
  right
  rw [heighwayRot_zero, heighwayRot_one, div_neg, div_one]

/-- Ellipticity $\rho = 1 / 2$ of the Heighway Dragon IFS. -/
theorem ifsEllipticity_heighway :
    ifsEllipticity norm_twinDragonContraction_lt_one norm_heighwayRot
      twinDragonDigits twinDragonPres = 1 / 2 :=
  ifsEllipticity_twinDragon_of_presRotAvg_eq_zero norm_heighwayRot presRotAvg_heighwayRot

/-- Squared geometric aspect ratio $\mathrm{AR}^2 = 1 / 3$ of
`Papers.arxiv_2604_05010.heighwayMeasure`. -/
theorem sq_measureAspectRatio_heighwayMeasure :
    (measureAspectRatio heighwayMeasure) ^ 2 = 1 / 3 := by
  rw [heighwayMeasure_def]
  exact sq_measureAspectRatio_twinDragon_of_presRotAvg_eq_zero norm_heighwayRot
    presRotAvg_heighwayRot

/-- Geometric aspect ratio $\mathrm{AR} = 1 / \sqrt{3}$ of
`Papers.arxiv_2604_05010.heighwayMeasure`. -/
theorem measureAspectRatio_heighwayMeasure :
    measureAspectRatio heighwayMeasure = 1 / √3 := by
  rw [heighwayMeasure_def]
  exact measureAspectRatio_twinDragon_of_presRotAvg_eq_zero norm_heighwayRot
    presRotAvg_heighwayRot

end LevyCAndHeighwayDragon

section ConjugateParallelogram

open MeasureTheory Set TopologicalSpace
open scoped Real ENNReal ComplexConjugate

/-- Orientation-reversing flags `pres_k = false` of the Conjugate Parallelogram IFS
$f_k(z) = a(\bar{z} \pm 1)$ on `Fin 2`. -/
@[expose]
def conjParallelogramPres : Fin 2 → Bool := fun _ ↦ false
/-- Definitional unfolding of `Papers.arxiv_2604_05010.conjParallelogramPres`. -/
lemma conjParallelogramPres_def : conjParallelogramPres = fun _ ↦ false := rfl
/-- Pointwise evaluation of `Papers.arxiv_2604_05010.conjParallelogramPres`. -/
@[simp, grind =] lemma conjParallelogramPres_apply (k : Fin 2) :
    conjParallelogramPres k = false := rfl

/-- Compact attractor of the Conjugate Parallelogram IFS
$f_{0,1}(z) = \frac{1 - i}{2}(\bar{z} \mp 1)$. -/
@[expose]
noncomputable def conjParallelogramAttractor : NonemptyCompacts ℂ :=
  ifsAttractor norm_twinDragonContraction_lt_one norm_twinDragonRot
    twinDragonDigits conjParallelogramPres

/-- Definitional unfolding of `Papers.arxiv_2604_05010.conjParallelogramAttractor`. -/
lemma conjParallelogramAttractor_def :
    conjParallelogramAttractor =
      ifsAttractor norm_twinDragonContraction_lt_one norm_twinDragonRot
        twinDragonDigits conjParallelogramPres := rfl

/-- Invariant self-similar probability measure of the Conjugate Parallelogram IFS. -/
@[expose]
noncomputable def conjParallelogramMeasure : Measure ℂ :=
  ifsSelfSimilarMeasure norm_twinDragonContraction_lt_one norm_twinDragonRot
    twinDragonDigits conjParallelogramPres

/-- Definitional unfolding of `Papers.arxiv_2604_05010.conjParallelogramMeasure`. -/
lemma conjParallelogramMeasure_def :
    conjParallelogramMeasure =
      ifsSelfSimilarMeasure norm_twinDragonContraction_lt_one norm_twinDragonRot
        twinDragonDigits conjParallelogramPres := rfl

/-- Vanishing preserving-rotation average $u = 0$ of the Conjugate Parallelogram IFS. -/
@[simp, grind =]
theorem presRotAvg_conjParallelogram :
    presRotAvg twinDragonRot conjParallelogramPres = 0 := by simp [presRotAvg_def]

/-- Unit reversing-rotation average $v = 1$ of the Conjugate Parallelogram IFS. -/
@[simp, grind =]
theorem revRotAvg_conjParallelogram :
    revRotAvg twinDragonRot conjParallelogramPres = 1 := by
  rw [revRotAvg_def, Fin.sum_univ_two, Fintype.card_fin]; simp

/-- Radial second moment $\int \|z\|^2\,d\mu(z) = 1$ of
`Papers.arxiv_2604_05010.conjParallelogramMeasure`. -/
@[simp, grind =]
theorem integral_norm_sq_conjParallelogramMeasure :
    ∫ z, ‖z‖ ^ 2 ∂conjParallelogramMeasure = 1 := by
  rw [conjParallelogramMeasure_def, integral_norm_sq_ifsSelfSimilarMeasure
    norm_twinDragonContraction_lt_one norm_twinDragonRot sum_twinDragonDigits
    conjParallelogramPres, norm_sq_twinDragonContraction, digitVariance_twinDragonDigits]
  norm_num

/-- Exact complex second moment $\omega = (1 - 2i) / 3$ of the Conjugate Parallelogram IFS. -/
theorem ifsSecondMoment_conjParallelogram :
    ifsSecondMoment norm_twinDragonContraction_lt_one norm_twinDragonRot
      twinDragonDigits conjParallelogramPres = (1 - 2 * Complex.I) / 3 := by
  rw [ifsSecondMoment_eq norm_twinDragonContraction_lt_one norm_twinDragonRot
    sum_twinDragonDigits conjParallelogramPres, presRotAvg_conjParallelogram,
    revRotAvg_conjParallelogram, algebraicVariance_twinDragonDigits, twinDragonContraction_sq]
  have ha4 : ‖twinDragonContraction‖ ^ 4 = 1 / 4 := by
    calc ‖twinDragonContraction‖ ^ 4 = (‖twinDragonContraction‖ ^ 2) ^ 2 := by ring
      _ = 1 / 4 := by rw [norm_sq_twinDragonContraction]; norm_num
  rw [ha4]
  simp only [mul_zero, sub_zero, norm_one, one_pow, map_zero, map_one, mul_one, map_div₀, map_neg,
    Complex.conj_I, Complex.conj_ofNat, neg_neg]
  norm_num
  linear_combination -Complex.I_mul_I / 3

/-- Norm of the Conjugate Parallelogram second moment: $\|\omega\| = \sqrt{5} / 3$. -/
theorem norm_ifsSecondMoment_conjParallelogram :
    ‖ifsSecondMoment norm_twinDragonContraction_lt_one norm_twinDragonRot
      twinDragonDigits conjParallelogramPres‖ = √5 / 3 := by
  rw [ifsSecondMoment_conjParallelogram]
  have hsq : ‖(1 - 2 * Complex.I) / 3‖ ^ 2 = (√5 / 3) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hs5 : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [norm_nonneg ((1 - 2 * Complex.I) / 3)]

/-- Exact ellipticity $\rho = \sqrt{5} / 3$ of the Conjugate Parallelogram IFS. -/
theorem ifsEllipticity_conjParallelogram :
    ifsEllipticity norm_twinDragonContraction_lt_one norm_twinDragonRot
      twinDragonDigits conjParallelogramPres = √5 / 3 := by
  rw [ifsEllipticity_eq_div norm_twinDragonContraction_lt_one norm_twinDragonRot
    sum_twinDragonDigits conjParallelogramPres, ← conjParallelogramMeasure_def,
    integral_norm_sq_conjParallelogramMeasure, norm_ifsSecondMoment_conjParallelogram, div_one]

/-- Cayley-quotient form of the squared Conjugate Parallelogram aspect ratio:
$\mathrm{AR}^2 = (3 - \sqrt{5}) / (3 + \sqrt{5})$. -/
theorem sq_measureAspectRatio_conjParallelogramMeasure_eq_div :
    (measureAspectRatio conjParallelogramMeasure) ^ 2 = (3 - √5) / (3 + √5) := by
  rw [conjParallelogramMeasure_def, sq_measureAspectRatio_ifsSelfSimilarMeasure
    norm_twinDragonContraction_pos norm_twinDragonContraction_lt_one norm_twinDragonRot
    sum_twinDragonDigits exists_twinDragonDigits_ne_zero conjParallelogramPres,
    ifsEllipticity_conjParallelogram]
  field_simp

/-- Radical form of the squared Conjugate Parallelogram aspect ratio:
$\mathrm{AR}^2 = (7 - 3\sqrt{5}) / 2$. -/
theorem sq_measureAspectRatio_conjParallelogramMeasure_eq_sub_div_two :
    (measureAspectRatio conjParallelogramMeasure) ^ 2 = (7 - 3 * √5) / 2 := by
  rw [sq_measureAspectRatio_conjParallelogramMeasure_eq_div]
  have hden : (3 + √5 : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hden]
  symm
  calc (7 - 3 * √5) / 2 * (3 + √5)
      = (21 - 3 * √5 ^ 2 - 2 * √5) / 2 := by ring
    _ = (21 - 3 * 5 - 2 * √5) / 2 := by rw [Real.sq_sqrt (by norm_num)]
    _ = 3 - √5 := by ring

/-- Fourth-power golden-ratio form of the squared Conjugate Parallelogram aspect ratio:
$\mathrm{AR}^2 = 1 / \varphi^4$. -/
theorem sq_measureAspectRatio_conjParallelogramMeasure :
    (measureAspectRatio conjParallelogramMeasure) ^ 2 = 1 / Real.goldenRatio ^ 4 := by
  have hφ2 : (1 / Real.goldenRatio ^ 2) ^ 2 = 1 / Real.goldenRatio ^ 4 := by
    generalize Real.goldenRatio = g; ring
  rw [← hφ2, ← sq_measureAspectRatio_twinDragonMeasure,
    sq_measureAspectRatio_twinDragonMeasure_eq_sub_div_two,
    sq_measureAspectRatio_conjParallelogramMeasure_eq_sub_div_two]
  calc (7 - 3 * √5) / 2
      = (9 - 6 * √5 + 5) / 4 := by ring
    _ = (9 - 6 * √5 + √5 ^ 2) / 4 := by rw [Real.sq_sqrt (by norm_num)]
    _ = ((3 - √5) / 2) ^ 2 := by ring

/-- **Conjugate Parallelogram Aspect Ratio**: replacing $z$ by $\bar{z}$ in both Twin Dragon
branches changes the aspect ratio from $1/\varphi$ to $1/\varphi^2$. -/
theorem measureAspectRatio_conjParallelogramMeasure :
    measureAspectRatio conjParallelogramMeasure = 1 / Real.goldenRatio ^ 2 := by
  have hpow : 1 / Real.goldenRatio ^ 4 = (1 / Real.goldenRatio ^ 2) ^ 2 := by
    generalize Real.goldenRatio = g; ring
  have hsq : (measureAspectRatio conjParallelogramMeasure) ^ 2 =
      (1 / Real.goldenRatio ^ 2) ^ 2 := by
    rw [sq_measureAspectRatio_conjParallelogramMeasure, hpow]
  have hnn₁ : 0 ≤ measureAspectRatio conjParallelogramMeasure := measureAspectRatio_nonneg _
  have hnn₂ : 0 < 1 / Real.goldenRatio ^ 2 := by
    have := Real.goldenRatio_pos; positivity
  nlinarith

/-- Radical form $\mathrm{AR} = (3 - \sqrt{5}) / 2$ of the Conjugate Parallelogram aspect ratio. -/
theorem measureAspectRatio_conjParallelogramMeasure_eq_sub_div_two :
    measureAspectRatio conjParallelogramMeasure = (3 - √5) / 2 := by
  rw [measureAspectRatio_conjParallelogramMeasure, ← sq_measureAspectRatio_twinDragonMeasure,
    sq_measureAspectRatio_twinDragonMeasure_eq_sub_div_two]

/-- Quadratic-field membership $\mathrm{AR} \in \mathbb{Q}(\sqrt{5})$ for the Conjugate
Parallelogram. -/
theorem isRatSqrt_measureAspectRatio_conjParallelogramMeasure :
    Real.IsRatSqrt 5 (measureAspectRatio conjParallelogramMeasure) := by
  rw [measureAspectRatio_conjParallelogramMeasure_eq_sub_div_two]
  exact Real.isRatSqrt_iff.mpr ⟨3 / 2, -1 / 2, by push_cast; ring⟩

/-- Strict golden-ratio reciprocal inequality $1 / \varphi^2 < 1 / \varphi$. -/
theorem inv_goldenRatio_sq_lt_inv_goldenRatio :
    1 / Real.goldenRatio ^ 2 < 1 / Real.goldenRatio := by
  have h1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  exact one_div_lt_one_div_of_lt hpos (by nlinarith)

/-- The Conjugate Parallelogram is strictly more elongated than the Twin Dragon:
$\mathrm{AR}(\mu_{\mathrm{refl}}) < \mathrm{AR}(\mu_{\mathrm{TD}})$. -/
theorem measureAspectRatio_conjParallelogramMeasure_lt_twinDragonMeasure :
    measureAspectRatio conjParallelogramMeasure < measureAspectRatio twinDragonMeasure := by
  rw [measureAspectRatio_conjParallelogramMeasure, measureAspectRatio_twinDragonMeasure]
  exact inv_goldenRatio_sq_lt_inv_goldenRatio

private def conjParallelogramLinearMap : ℝ × ℝ →ₗ[ℝ] ℂ where
  toFun p := (p.1 : ℂ) + (p.2 : ℂ) * (1 - Complex.I)
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Complex.real_smul]
    push_cast; ring

private lemma conjParallelogramLinearMap_eq_convexHull :
    conjParallelogramLinearMap '' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) =
      convexHull ℝ ({Complex.I, -Complex.I, 2 - Complex.I, -2 + Complex.I} : Set ℂ) := by
  let S : Set ℂ := {Complex.I, -Complex.I, 2 - Complex.I, -2 + Complex.I}
  apply Subset.antisymm
  · rintro _ ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, rfl⟩
    have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
    have hv_I : Complex.I ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hv_nI : -Complex.I ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hv_2 : 2 - Complex.I ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hv_n2 : -2 + Complex.I ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    let u : ℝ := (y + 1) / 2
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp [u]; linarith
    have hleft : (-1 : ℂ) + (y : ℂ) * (1 - Complex.I) ∈ convexHull ℝ S := by
      have hcomb := hconv hv_n2 hv_nI hu1 hu0 (by ring)
      have heq : (1 - u) • (-2 + Complex.I) + u • (-Complex.I) =
          (-1 : ℂ) + (y : ℂ) * (1 - Complex.I) := by
        rw [Complex.real_smul, Complex.real_smul]; dsimp [u]; push_cast; ring
      rwa [heq] at hcomb
    have hright : (1 : ℂ) + (y : ℂ) * (1 - Complex.I) ∈ convexHull ℝ S := by
      have hcomb := hconv hv_I hv_2 hu1 hu0 (by ring)
      have heq : (1 - u) • Complex.I + u • (2 - Complex.I) =
          (1 : ℂ) + (y : ℂ) * (1 - Complex.I) := by
        rw [Complex.real_smul, Complex.real_smul]; dsimp [u]; push_cast; ring
      rwa [heq] at hcomb
    let v : ℝ := (x + 1) / 2
    have hv0 : 0 ≤ v := by dsimp [v]; linarith
    have hv1 : 0 ≤ 1 - v := by dsimp [v]; linarith
    have hfinal := hconv hleft hright hv1 hv0 (by ring)
    have heq : (1 - v) • ((-1 : ℂ) + (y : ℂ) * (1 - Complex.I)) +
        v • ((1 : ℂ) + (y : ℂ) * (1 - Complex.I)) =
        conjParallelogramLinearMap (x, y) := by
      rw [Complex.real_smul, Complex.real_smul]
      dsimp [conjParallelogramLinearMap, v]; push_cast; ring
    rwa [heq] at hfinal
  · refine convexHull_min ?_ (((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).linear_image
      conjParallelogramLinearMap)
    intro z hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨(1, -1), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
        by dsimp [conjParallelogramLinearMap]; push_cast; ring⟩
    · exact ⟨(-1, 1), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
        by dsimp [conjParallelogramLinearMap]; push_cast; ring⟩
    · exact ⟨(1, 1), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
        by dsimp [conjParallelogramLinearMap]; ring⟩
    · exact ⟨(-1, -1), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
        by dsimp [conjParallelogramLinearMap]; push_cast; ring⟩

/-- **Conjugate Parallelogram Attractor Theorem**: the unique nonempty compact Hutchinson attractor
of $\{a(\bar{z} - 1),\, a(\bar{z} + 1)\}$ ($a = (1 - i)/2$) equals the convex parallelogram in
$\mathbb{C}$ with vertices $\{i, -i, 2 - i, -2 + i\}$. -/
theorem conjParallelogramAttractor_eq_convexHull :
    (conjParallelogramAttractor : Set ℂ) =
      convexHull ℝ ({Complex.I, -Complex.I, 2 - Complex.I, -2 + Complex.I} : Set ℂ) := by
  let Q : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  let P : Set ℂ := conjParallelogramLinearMap '' Q
  have hL_cont : Continuous conjParallelogramLinearMap := by
    change Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * (1 - Complex.I)); fun_prop
  have hP_comp : IsCompact P := (isCompact_Icc.prod isCompact_Icc).image hL_cont
  have hP_ne : P.Nonempty :=
    ⟨0, ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
      by simp [conjParallelogramLinearMap]⟩⟩
  let B : NonemptyCompacts ℂ := ⟨⟨P, hP_comp⟩, hP_ne⟩
  have hbranch0 : ∀ x y : ℝ,
      simIFS twinDragonContraction twinDragonRot twinDragonDigits conjParallelogramPres 0
        (conjParallelogramLinearMap (x, y)) =
        conjParallelogramLinearMap (y, (x - 1) / 2) := fun x y ↦ by
    rw [simIFS_apply, conjParallelogramPres_apply, simBranch_false, twinDragonRot_apply, one_mul,
      twinDragonDigits_zero, twinDragonContraction_def]
    dsimp [conjParallelogramLinearMap]
    simp only [map_add, map_mul, map_sub, map_one, Complex.conj_ofReal, Complex.conj_I,
      sub_neg_eq_add]
    push_cast; linear_combination -(y : ℂ) * Complex.I_mul_I / 2
  have hbranch1 : ∀ x y : ℝ,
      simIFS twinDragonContraction twinDragonRot twinDragonDigits conjParallelogramPres 1
        (conjParallelogramLinearMap (x, y)) =
        conjParallelogramLinearMap (y, (x + 1) / 2) := fun x y ↦ by
    rw [simIFS_apply, conjParallelogramPres_apply, simBranch_false, twinDragonRot_apply, one_mul,
      twinDragonDigits_one, twinDragonContraction_def]
    dsimp [conjParallelogramLinearMap]
    simp only [map_add, map_mul, map_sub, map_one, Complex.conj_ofReal, Complex.conj_I,
      sub_neg_eq_add]
    push_cast; linear_combination -(y : ℂ) * Complex.I_mul_I / 2
  have hinv : (⋃ k : Fin 2,
      simIFS twinDragonContraction twinDragonRot twinDragonDigits conjParallelogramPres k ''
        (B : Set ℂ)) = (B : Set ℂ) := by
    change (⋃ k : Fin 2,
      simIFS twinDragonContraction twinDragonRot twinDragonDigits conjParallelogramPres k '' P) = P
    apply Subset.antisymm
    · rw [iUnion_subset_iff]
      intro k
      fin_cases k
      · rintro _ ⟨_, ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, hy⟩, rfl⟩, rfl⟩
        dsimp only; rw [Fin.zero_eta, hbranch0]
        exact ⟨(y, (x - 1) / 2), ⟨hy, ⟨by linarith, by linarith⟩⟩, rfl⟩
      · rintro _ ⟨_, ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, hy⟩, rfl⟩, rfl⟩
        dsimp only; rw [Fin.mk_one, hbranch1]
        exact ⟨(y, (x + 1) / 2), ⟨hy, ⟨by linarith, by linarith⟩⟩, rfl⟩
    · rintro _ ⟨⟨u, v⟩, ⟨hu, ⟨hv0, hv1⟩⟩, rfl⟩
      rw [mem_iUnion]
      rcases le_or_gt v 0 with hv_le | hv_gt
      · refine ⟨0, conjParallelogramLinearMap (2 * v + 1, u),
          ⟨(2 * v + 1, u), ⟨⟨by linarith, by linarith⟩, hu⟩, rfl⟩, ?_⟩
        rw [hbranch0]; congr 2; ring
      · refine ⟨1, conjParallelogramLinearMap (2 * v - 1, u),
          ⟨(2 * v - 1, u), ⟨⟨by linarith, by linarith⟩, hu⟩, rfl⟩, ?_⟩
        rw [hbranch1]; congr 2; ring
  have hB_eq : B = conjParallelogramAttractor := by
    rw [conjParallelogramAttractor_def]
    exact eq_ifsAttractor_of_iUnion_image_eq norm_twinDragonContraction_lt_one norm_twinDragonRot
      twinDragonDigits conjParallelogramPres hinv
  rw [← hB_eq]
  exact conjParallelogramLinearMap_eq_convexHull

/-- Strictly positive planar Lebesgue measure of
`Papers.arxiv_2604_05010.conjParallelogramAttractor`. -/
theorem volume_conjParallelogramAttractor_pos :
    0 < volume (conjParallelogramAttractor : Set ℂ) := by
  have hball : Metric.ball (0 : ℂ) (1 / 2) ⊆ (conjParallelogramAttractor : Set ℂ) := by
    rw [conjParallelogramAttractor_eq_convexHull, ← conjParallelogramLinearMap_eq_convexHull]
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hre : |z.re| < 1 / 2 := (Complex.abs_re_le_norm z).trans_lt hz
    have him : |z.im| < 1 / 2 := (Complex.abs_im_le_norm z).trans_lt hz
    rw [abs_lt] at hre him
    refine ⟨(z.re + z.im, -z.im), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    apply Complex.ext <;> simp [conjParallelogramLinearMap]
  exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).trans_le
    (measure_mono hball)

/-- Exact identification of `Papers.arxiv_2604_05010.conjParallelogramMeasure` with the normalized
uniform planar
Lebesgue measure on the parallelogram `Papers.arxiv_2604_05010.conjParallelogramAttractor`. -/
theorem conjParallelogramMeasure_eq_normalizedVolume :
    conjParallelogramMeasure =
      (volume (conjParallelogramAttractor : Set ℂ))⁻¹ •
        volume.restrict (conjParallelogramAttractor : Set ℂ) := by
  let K : Set ℂ := (conjParallelogramAttractor : Set ℂ)
  let F := simIFS twinDragonContraction twinDragonRot twinDragonDigits conjParallelogramPres
  have hK_comp : IsCompact K := conjParallelogramAttractor.isCompact
  have hK_pos : 0 < volume K := volume_conjParallelogramAttractor_pos
  have _ : IsProbabilityMeasure ((volume K)⁻¹ • volume.restrict K) :=
    isProbabilityMeasure_normalizedVolume hK_comp hK_pos
  have ha_ne : twinDragonContraction ≠ 0 := norm_pos_iff.mp norm_twinDragonContraction_pos
  have hf_vol : ∀ (k : Fin 2) (E : Set ℂ),
      volume (F k '' E) = (Fintype.card (Fin 2) : ℝ≥0∞)⁻¹ * volume E := fun k E ↦ by
    have hbranch : F k = fun z : ℂ ↦ twinDragonContraction * (1 * conj z + twinDragonDigits k) := by
      ext z; simp [F]
    rw [hbranch, volume_image_complexAntiSimilarity ha_ne norm_one E, norm_sq_twinDragonContraction,
      Fintype.card_fin]
    congr 1
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    norm_num
  have hK_eq : K = ⋃ k : Fin 2, F k '' K := by
    dsimp only [K, F]
    rw [conjParallelogramAttractor_def]
    exact (iUnion_image_ifsAttractor norm_twinDragonContraction_lt_one norm_twinDragonRot
      twinDragonDigits conjParallelogramPres).symm
  rw [conjParallelogramMeasure_def]
  exact (eq_ifsSelfSimilarMeasure_of_eq_sum_map norm_twinDragonContraction_lt_one
    norm_twinDragonRot (normalizedVolume_eq_sum_map
      (continuous_simIFS twinDragonContraction twinDragonRot twinDragonDigits conjParallelogramPres)
      hf_vol hK_comp hK_eq)).symm

end ConjugateParallelogram

end Papers.arxiv_2604_05010

