module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandipan Dutta, Vanlalruatkimi, Jonathan
   Ramdikpuia, "Equi-Baire One Families of Möbius Transformations and One-Parameter Subgroups
   of $\mathrm{PSL}(2,\mathbb{C}$)", arXiv:2603.03794, https://arxiv.org/abs/2603.03794.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2603_03794.ChordalAndMobius
public import Papers.arxiv_2603_03794.EquiBaireOne

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Orbitally Equi-Baire One Behavior of Loxodromic Iterates (Lemmas 3.1–3.5 & Theorem 1.1)

This module formalizes Lemmas 3.1–3.5 and Theorem 1.1 of `arXiv:2603.03794` (*Equi-Baire One
Families of Möbius Transformations and One-Parameter Subgroups of $\mathrm{PSL}(2,\mathbb{C})$*
by Sandipan Dutta, Vanlalruatkimi, and Jonathan Ramdikpuia), together with counterexamples and
repaired statements for the discrepancies in Section 3.

## Main declarations

- `sl2Diagonal`, `scaleOnePoint`, `sl2Action_sl2Diagonal`,
  `exists_conj_sl2Diagonal_of_isDynamicallyLoxodromic`.
- `lemma_3_1_loxodromic`, `lemma_3_1_of_isLoxodromicTrace`, `lemma_3_1_of_isHyperbolicTrace`.
- `lemma_3_2_of_conj`, `exists_compact_nhds_tendstoUniformlyOn`.
- `not_isSingleSeqEquiBaireOne_iterates`, `isBaireClassOne_sl2Action_iterate`,
  `tendstoUniformlyOn_of_tendstoUniformlyOnChordal`, `isEquiBaireOne_iterates_on_nhds`,
  `equicontinuous_iterates_on_nhds`, `equicontinuousAt_iterates`.
- `oscSup`, `oscSup_def`, `oscSup_nonneg`, `oscSup_le_one`, `chordalDist_iterate_le_oscSup`,
  `lemma_3_4_i`, `exists_delta_oscSup_lt`, `monotone_oscSup`, `monotoneOn_oscSup`,
  `tendsto_oscSup_nhdsGT_zero`, `loxCeMat`, `loxCeMat_isHyperbolicTrace`,
  `loxCeMat_isDynamicallyLoxodromic`, `sl2Action_loxCeMat_coe`,
  `zero_mem_attractingBasin_loxCeMat`, `oscSup_loxCeMat_le`, `oscSup_loxCeMat_eq_one`,
  `not_upperSemicontinuousOn_oscSup_loxCeMat`, `lowerSemicontinuous_oscSup`,
  `lowerSemicontinuousOn_oscSup`.
- `chordalDist_iterate_le_mul_pow_conj`, `chordalDist_iterate_le_mul_pow`, `oscSup_le_mul`,
  `toComplex`, `norm_iterate_sub_le_mul_pow`, `not_norm_iterate_sub_le_mul_pow_at_infty`.
- `theorem_main1`.

## Source correspondence

- `aruati3.tex` (`arXiv:2603.03794`):
  - Theorem 1.1 (`\label{thm main1}`, lines 235–249 and Section 4.1, lines 717–804)
  - Lemma 3.1 (`\label{lem1}`, lines 377–386)
  - Lemma 3.2 (`\label{lem2}`, lines 416–445)
  - Lemma 3.3 (`\label{lem3}`, lines 447–470)
  - Lemma 3.4 (`\label{lem4}`, lines 472–514)
  - Lemma 3.5 (`\label{lem5}`, lines 515–555)

## Formalization Notes

- Lemma 3.3 fails under Definition 2.4 (`IsSingleSeqEquiBaireOne`,
  `not_isSingleSeqEquiBaireOne_iterates`) and holds under Definition 2.5 (`IsEquiBaireOne`,
  `isEquiBaireOne_iterates_on_nhds`).
- Lemma 3.4(iii) asserts that `r ↦ S(x, r)` is upper semicontinuous; it is
  monotone (`monotone_oscSup`) and lower semicontinuous (`lowerSemicontinuousOn_oscSup`), and
  fails upper semicontinuity at `r₀ = 1 / √2` for `loxCeMat`
  (`not_upperSemicontinuousOn_oscSup_loxCeMat`).
- Lemma 3.5 states the Euclidean modulus bound without excluding poles
  (`p = ∞` or `f^[n] x = ∞`), where it fails (`not_norm_iterate_sub_le_mul_pow_at_infty`); the
  chordal bound holds unconditionally (`chordalDist_iterate_le_mul_pow`, `oscSup_le_mul`) and
  the Euclidean bound holds when `p ≠ ∞`, `x ≠ ∞`, and `∀ n, (sl2Action A)^[n] x ≠ ∞`
  (`norm_iterate_sub_le_mul_pow`).
-/

namespace Papers.arxiv_2603_03794

public section

open Filter Function Matrix Metric OnePoint Set Topology
open scoped LinearAlgebra.Projectivization MatrixGroups Topology

/-! ### Auxiliary helpers & Lemma 3.1 (conjugation to `w ↦ c * w`) -/

private noncomputable def homeomorph_psl2_smul (h : PSL(2, ℂ)) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  let A : SL(2, ℂ) := Quotient.out h
  { toFun := (h • ·), invFun := (h⁻¹ • ·),
    left_inv := inv_smul_smul h, right_inv := smul_inv_smul h,
    continuous_toFun := by
      have hA : (A : PSL(2, ℂ)) = h := QuotientGroup.out_eq' h
      exact (funext fun x ↦ by rw [sl2Action_def, hA] : (h • ·) = sl2Action A) ▸
        continuous_sl2Action A
    continuous_invFun := by
      have hAi : ((A⁻¹ : SL(2, ℂ)) : PSL(2, ℂ)) = h⁻¹ := by rw [← QuotientGroup.out_eq' h]; rfl
      exact (funext fun x ↦ by rw [sl2Action_def, hAi] : (h⁻¹ • ·) = sl2Action A⁻¹) ▸
        continuous_sl2Action A⁻¹ }

private lemma continuous_psl2_smul (h : PSL(2, ℂ)) : Continuous (fun x : OnePoint ℂ ↦ h • x) :=
  (homeomorph_psl2_smul h).continuous

private lemma exists_coe_smul_of_ne {h : PSL(2, ℂ)} {q x : OnePoint ℂ} (hq : q = h⁻¹ • ∞)
    (hx : x ≠ q) : ∃ w : ℂ, (w : OnePoint ℂ) = h • x :=
  OnePoint.ne_infty_iff_exists.mp fun hx' : h • x = ∞ ↦
    hx (by simpa [hq] using congr_arg (h⁻¹ • ·) hx')

private lemma chordalDist_coe_le_norm_sub (z₁ z₂ : ℂ) :
    chordalDist (z₁ : OnePoint ℂ) (z₂ : OnePoint ℂ) ≤ ‖z₁ - z₂‖ := by
  rw [chordalDist_coe_coe]; refine div_le_self (norm_nonneg _) ?_
  simpa using Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le
    (by linarith [sq_nonneg ‖z₁‖]) (by linarith [sq_nonneg ‖z₂‖]))

private lemma chordalDist_coe_infty_le_inv_norm {z : ℂ} (hz : z ≠ 0) :
    chordalDist (z : OnePoint ℂ) ∞ ≤ ‖z‖⁻¹ := by
  rw [chordalDist_coe_infty_eq_inv_sqrt]
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hs := Real.sqrt_le_sqrt (by linarith : ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 2)
  rw [Real.sqrt_sq hp.le] at hs; exact inv_anti₀ hp hs

private def weylMat : SL(2, ℂ) := ⟨Matrix.of ![![0, -1], ![1, 0]], by simp [Matrix.det_fin_two]⟩

private def weylInvMat : SL(2, ℂ) := ⟨Matrix.of ![![0, 1], ![-1, 0]], by simp [Matrix.det_fin_two]⟩

private lemma weylMat_inv : weylMat⁻¹ = weylInvMat :=
  (eq_inv_of_mul_eq_one_right (a := weylMat) (b := weylInvMat) (by
    ext i j
    change ((weylMat : Matrix (Fin 2) (Fin 2) ℂ) * (weylInvMat : Matrix (Fin 2) (Fin 2) ℂ)) i j =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    fin_cases i <;> fin_cases j <;>
      simp [weylMat, weylInvMat, Matrix.mul_apply, Fin.sum_univ_two])).symm

private lemma sl2Action_weylMat_zero : sl2Action weylMat ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  rw [sl2Action_coe]; simp [weylMat]

private lemma sl2Action_weylMat_infty : sl2Action weylMat ∞ = ((0 : ℂ) : OnePoint ℂ) := by
  rw [sl2Action_infty]; simp [weylMat]

private lemma sl2Action_weylMat_coe_ne {z : ℂ} (hz : z ≠ 0) :
    sl2Action weylMat (z : OnePoint ℂ) = ((-1 / z : ℂ) : OnePoint ℂ) := by
  rw [sl2Action_coe]; simp [weylMat, hz]

private lemma sl2Action_weylInvMat_zero : sl2Action weylInvMat ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  rw [sl2Action_coe]; simp [weylInvMat]

private lemma sl2Action_weylInvMat_infty : sl2Action weylInvMat ∞ = ((0 : ℂ) : OnePoint ℂ) := by
  rw [sl2Action_infty]; simp [weylInvMat]

private lemma isHyperbolicTrace_of_trace_three_div_sqrt_two {A : SL(2, ℂ)}
    (htr : Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ) = ((3 / Real.sqrt 2 : ℝ) : ℂ)) :
    IsHyperbolicTrace A := by
  refine ⟨by rw [htr]; norm_cast, ?_⟩
  rw [htr, Complex.norm_real, Real.norm_of_nonneg (by positivity), lt_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- Diagonal matrix `diag(μ, μ⁻¹) ∈ SL(2, ℂ)` for `μ ≠ 0`. -/
noncomputable def sl2Diagonal {μ : ℂ} (hμ : μ ≠ 0) : SL(2, ℂ) :=
  ⟨Matrix.diagonal ![μ, μ⁻¹], by simp [Matrix.det_diagonal, hμ]⟩

@[simp] theorem sl2Diagonal_coe {μ : ℂ} (hμ : μ ≠ 0) :
    (sl2Diagonal hμ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![μ, μ⁻¹] := by
  unfold sl2Diagonal; rfl

/-- Scale map `w ↦ c * w` on `OnePoint ℂ`, fixing `∞`. -/
@[expose] def scaleOnePoint (c : ℂ) (z : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.rec ∞ (fun w : ℂ ↦ ((c * w : ℂ) : OnePoint ℂ)) z

@[simp] theorem scaleOnePoint_infty (c : ℂ) : scaleOnePoint c ∞ = ∞ := rfl

@[simp] theorem scaleOnePoint_coe (c w : ℂ) :
    scaleOnePoint c (w : OnePoint ℂ) = ((c * w : ℂ) : OnePoint ℂ) := rfl

theorem sl2Action_sl2Diagonal {μ : ℂ} (hμ : μ ≠ 0) (z : OnePoint ℂ) :
    sl2Action (sl2Diagonal hμ) z = scaleOnePoint (μ ^ 2) z := by
  have h00 : (sl2Diagonal hμ) 0 0 = μ := by simp [Matrix.diagonal]
  have h01 : (sl2Diagonal hμ) 0 1 = 0 := by simp [Matrix.diagonal]
  have h10 : (sl2Diagonal hμ) 1 0 = 0 := by simp [Matrix.diagonal]
  have h11 : (sl2Diagonal hμ) 1 1 = μ⁻¹ := by simp [Matrix.diagonal]
  induction z using OnePoint.rec with
  | infty => rw [sl2Action_infty, h10]; simp
  | coe w =>
    rw [sl2Action_coe, h00, h01, h10, h11]
    simp only [zero_mul, zero_add, add_zero, inv_eq_zero, hμ, ↓reduceIte, scaleOnePoint_coe,
      OnePoint.coe_eq_coe, div_inv_eq_mul]; ring

private lemma sl2Action_weylMat_scale_inv {c : ℂ} (hc : c ≠ 0) (z : OnePoint ℂ) :
    sl2Action weylMat (scaleOnePoint c⁻¹ z) = scaleOnePoint c (sl2Action weylMat z) := by
  induction z using OnePoint.rec with
  | infty => rw [scaleOnePoint_infty, sl2Action_weylMat_infty, scaleOnePoint_coe, mul_zero]
  | coe w =>
    by_cases hw : w = 0
    · subst hw; rw [scaleOnePoint_coe, mul_zero, sl2Action_weylMat_zero, scaleOnePoint_infty]
    · rw [scaleOnePoint_coe, sl2Action_weylMat_coe_ne (mul_ne_zero (inv_ne_zero hc) hw),
        sl2Action_weylMat_coe_ne hw, scaleOnePoint_coe, OnePoint.coe_eq_coe]; field_simp

private lemma exists_eigen_params_of_isDynamicallyLoxodromic {A : SL(2, ℂ)}
    (hA : IsDynamicallyLoxodromic A) :
    ∃ (δ μ : ℂ), δ ≠ 0 ∧ 0 < ‖μ‖ ∧ ‖μ‖ < 1 ∧
      μ = (A 0 0 + A 1 1 - δ) / 2 ∧ μ⁻¹ = (A 0 0 + A 1 1 + δ) / 2 := by
  set t : ℂ := A 0 0 + A 1 1
  have ht_eq : t = Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ) := by simp [t, Matrix.trace_fin_two]
  have hdisc_ne : t ^ 2 - 4 ≠ 0 := fun h0 ↦ hA (by
    have h4 : (Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 = 4 := ht_eq ▸ sub_eq_zero.mp h0
    simp [h4])
  obtain ⟨δ₀, hδ₀⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4) zero_lt_two
  have hδ₀_ne : δ₀ ≠ 0 := fun h0 ↦
    hdisc_ne (by rw [h0, zero_pow two_ne_zero] at hδ₀; exact hδ₀.symm)
  set μ₀ : ℂ := (t - δ₀) / 2; set μ₀' : ℂ := (t + δ₀) / 2
  have hprod₀ : μ₀ * μ₀' = 1 := by
    dsimp [μ₀, μ₀']
    calc (t - δ₀) / 2 * ((t + δ₀) / 2) = (t ^ 2 - δ₀ ^ 2) / 4 := by ring
      _ = (t ^ 2 - (t ^ 2 - 4)) / 4 := by rw [hδ₀]
      _ = 1 := by ring
  have hμ₀_ne : μ₀ ≠ 0 := left_ne_zero_of_mul_eq_one hprod₀
  have hμ₀'_inv : μ₀' = μ₀⁻¹ := (inv_eq_of_mul_eq_one_right hprod₀).symm
  have hnorm_ne_one : ‖μ₀‖ ≠ 1 := fun hn ↦ hA (by
    have hnsq : μ₀.re ^ 2 + μ₀.im ^ 2 = 1 := by
      have := Complex.normSq_apply μ₀; rw [Complex.normSq_eq_norm_sq, hn, one_pow] at this; linarith
    have hinv_eq : μ₀⁻¹ = ⟨μ₀.re, -μ₀.im⟩ := inv_eq_of_mul_eq_one_right (Complex.ext
      (by simp [Complex.mul_re, ← sq, hnsq]) (by simp [Complex.mul_im]; ring))
    have ht_real : t = ((2 * μ₀.re : ℝ) : ℂ) := by
      have hsum : μ₀ + μ₀' = t := by dsimp [μ₀, μ₀']; ring
      rw [hμ₀'_inv, hinv_eq] at hsum
      refine Complex.ext ?_ (by have him := congr_arg Complex.im hsum; simpa using him.symm)
      have hre := congr_arg Complex.re hsum
      simp only [Complex.add_re, Complex.ofReal_re] at hre ⊢; linarith
    rw [← ht_eq, ht_real]
    have hre_le : |μ₀.re| ≤ 1 := hn ▸ Complex.abs_re_le_norm μ₀
    have hsq_le : (2 * μ₀.re) ^ 2 ≤ 4 := by nlinarith [sq_abs μ₀.re, abs_nonneg μ₀.re]
    exact ⟨by norm_cast, by norm_cast; positivity, by norm_cast⟩)
  rcases lt_or_gt_of_ne hnorm_ne_one with hlt | hgt
  · exact ⟨δ₀, μ₀, hδ₀_ne, norm_pos_iff.mpr hμ₀_ne, hlt, rfl, hμ₀'_inv ▸ rfl⟩
  · exact ⟨-δ₀, μ₀', neg_ne_zero.mpr hδ₀_ne,
      by rw [hμ₀'_inv, norm_inv]; exact inv_pos.mpr (lt_trans zero_lt_one hgt),
      by rw [hμ₀'_inv, norm_inv]; exact inv_lt_one_of_one_lt₀ hgt,
      by dsimp [μ₀']; ring, by rw [hμ₀'_inv, inv_inv]; dsimp [μ₀]; ring⟩

private lemma conj_sl2Diagonal_of_upper_ne {B : SL(2, ℂ)} {δ μ : ℂ} (hδ : δ ≠ 0) (hμ : μ ≠ 0)
    (hμ_def : μ = (B 0 0 + B 1 1 - δ) / 2) (hμinv_def : μ⁻¹ = (B 0 0 + B 1 1 + δ) / 2)
    (hb : B 0 1 ≠ 0) : ∃ P : SL(2, ℂ), P⁻¹ * B * P = sl2Diagonal hμ := by
  set a := B 0 0; set b := B 0 1; set c := B 1 0; set d := B 1 1
  have hdet : a * d - b * c = 1 := by
    rw [← Matrix.det_fin_two (B : Matrix (Fin 2) (Fin 2) ℂ)]; exact B.2
  have hdiff : μ⁻¹ - μ = δ := by rw [hμinv_def, hμ_def]; ring
  have hsum : μ + μ⁻¹ = a + d := by rw [hμinv_def, hμ_def]; ring
  have hq1 : μ ^ 2 - (a + d) * μ + 1 = 0 := by
    calc μ ^ 2 - (a + d) * μ + 1 = μ ^ 2 - (μ + μ⁻¹) * μ + 1 := by rw [← hsum]
      _ = 1 - μ⁻¹ * μ := by ring
      _ = 0 := by rw [inv_mul_cancel₀ hμ, sub_self]
  have hq2 : (μ⁻¹) ^ 2 - (a + d) * μ⁻¹ + 1 = 0 := by
    calc (μ⁻¹) ^ 2 - (a + d) * μ⁻¹ + 1 = (μ⁻¹) ^ 2 - (μ + μ⁻¹) * μ⁻¹ + 1 := by rw [← hsum]
      _ = 1 - μ * μ⁻¹ := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hμ, sub_self]
  let P : SL(2, ℂ) := ⟨Matrix.of ![![δ⁻¹, b], ![(μ - a) / (b * δ), μ⁻¹ - a]], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show δ⁻¹ * (μ⁻¹ - a) - b * ((μ - a) / (b * δ)) = (μ⁻¹ - μ) / δ by field_simp; ring,
      hdiff, div_self hδ]⟩
  refine ⟨P, ?_⟩
  suffices hBP : (B : Matrix (Fin 2) (Fin 2) ℂ) * (P : Matrix (Fin 2) (Fin 2) ℂ) =
      (P : Matrix (Fin 2) (Fin 2) ℂ) * (sl2Diagonal hμ : Matrix (Fin 2) (Fin 2) ℂ) by
    have hBP' : B * P = P * sl2Diagonal hμ := by ext i j; exact congr_fun (congr_fun hBP i) j
    rw [mul_assoc, hBP', inv_mul_cancel_left]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, sl2Diagonal_coe, Matrix.diagonal,
      Matrix.of_apply, P, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_zero, Fin.mk_one,
      ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add]
  · change a * δ⁻¹ + b * ((μ - a) / (b * δ)) = δ⁻¹ * μ; field_simp; ring
  · change a * b + b * (μ⁻¹ - a) = b * μ⁻¹; ring
  · change c * δ⁻¹ + d * ((μ - a) / (b * δ)) = (μ - a) / (b * δ) * μ
    field_simp
    calc c * b + d * (μ - a)
        = (μ - a) * μ - (μ ^ 2 - (a + d) * μ + 1) - (a * d - b * c - 1) := by ring
      _ = μ * (μ - a) := by rw [hq1, hdet]; ring
  · change c * b + d * (μ⁻¹ - a) = (μ⁻¹ - a) * μ⁻¹
    calc c * b + d * (μ⁻¹ - a)
        = (μ⁻¹ - a) * μ⁻¹ - ((μ⁻¹) ^ 2 - (a + d) * μ⁻¹ + 1) - (a * d - b * c - 1) := by ring
      _ = (μ⁻¹ - a) * μ⁻¹ := by rw [hq2, hdet]; ring

theorem exists_conj_sl2Diagonal_of_isDynamicallyLoxodromic {A : SL(2, ℂ)}
    (hA : IsDynamicallyLoxodromic A) :
    ∃ (P : SL(2, ℂ)) (μ : ℂ) (hμ : μ ≠ 0),
      0 < ‖μ‖ ∧ ‖μ‖ < 1 ∧ P⁻¹ * A * P = sl2Diagonal hμ := by
  obtain ⟨δ, μ, hδ, hμ0, hμ1, hμ_def, hμinv_def⟩ :=
    exists_eigen_params_of_isDynamicallyLoxodromic hA
  have hμ : μ ≠ 0 := norm_pos_iff.mp hμ0
  by_cases hb : A 0 1 ≠ 0
  · obtain ⟨P, hP⟩ := conj_sl2Diagonal_of_upper_ne hδ hμ hμ_def hμinv_def hb
    exact ⟨P, μ, hμ, hμ0, hμ1, hP⟩
  · by_cases hc : A 1 0 ≠ 0
    · let B : SL(2, ℂ) := weylInvMat * A * weylMat
      have hB_tr : B 0 0 + B 1 1 = A 0 0 + A 1 1 := by
        change ((weylInvMat : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) *
            (weylMat : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 +
          ((weylInvMat : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) *
            (weylMat : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = A 0 0 + A 1 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, weylInvMat, weylMat,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hB01 : B 0 1 ≠ 0 := by
        have : B 0 1 = -A 1 0 := by
          change ((weylInvMat : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) *
            (weylMat : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = -A 1 0
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, weylInvMat, weylMat,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [this]; exact neg_ne_zero.mpr hc
      obtain ⟨P, hP⟩ := conj_sl2Diagonal_of_upper_ne hδ hμ (hB_tr ▸ hμ_def) (hB_tr ▸ hμinv_def) hB01
      exact ⟨weylMat * P, μ, hμ, hμ0, hμ1, by rw [← hP]; dsimp [B]; rw [← weylMat_inv]; group⟩
    · have hb0 : A 0 1 = 0 := not_not.mp hb; have hc0 : A 1 0 = 0 := not_not.mp hc
      have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
        rw [← Matrix.det_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ)]; exact A.2
      have hsum : μ + μ⁻¹ = A 0 0 + A 1 1 := by rw [hμinv_def, hμ_def]; ring
      have hfac : (μ - A 0 0) * (μ - A 1 1) = 0 := by
        calc (μ - A 0 0) * (μ - A 1 1)
            = μ ^ 2 - (A 0 0 + A 1 1) * μ + (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
                A 0 1 * A 1 0 := by ring
          _ = μ ^ 2 - (μ + μ⁻¹) * μ + 1 + A 0 1 * 0 := by rw [← hsum, hdet, hc0]
          _ = 1 - μ⁻¹ * μ := by ring
          _ = 0 := by rw [inv_mul_cancel₀ hμ, sub_self]
      rcases mul_eq_zero.mp hfac with hma | hmd
      · have ha : A 0 0 = μ := (sub_eq_zero.mp hma).symm
        have hd : A 1 1 = μ⁻¹ := by
          calc A 1 1 = (A 0 0 + A 1 1) - A 0 0 := by ring
            _ = (μ + μ⁻¹) - μ := by rw [← hsum, ha]
            _ = μ⁻¹ := by ring
        refine ⟨1, μ, hμ, hμ0, hμ1, ?_⟩
        rw [inv_one, one_mul, mul_one]
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb0, hc0, hd]
      · have hd : A 1 1 = μ := (sub_eq_zero.mp hmd).symm
        have ha : A 0 0 = μ⁻¹ := by
          calc A 0 0 = (A 0 0 + A 1 1) - A 1 1 := by ring
            _ = (μ + μ⁻¹) - μ := by rw [← hsum, hd]
            _ = μ⁻¹ := by ring
        refine ⟨weylMat, μ, hμ, hμ0, hμ1, ?_⟩; rw [weylMat_inv]; ext i j
        change ((weylInvMat : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) *
          (weylMat : Matrix (Fin 2) (Fin 2) ℂ)) i j =
          (sl2Diagonal hμ : Matrix (Fin 2) (Fin 2) ℂ) i j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
          simp [weylMat, weylInvMat, ha, hb0, hc0, hd]

private lemma iterate_sl2Action_of_conj {f : OnePoint ℂ → OnePoint ℂ} {h : PSL(2, ℂ)} {c : ℂ}
    (hconj : ∀ z : OnePoint ℂ, f z = h⁻¹ • scaleOnePoint c (h • z))
    (n : ℕ) (z : OnePoint ℂ) :
    f^[n] z = h⁻¹ • scaleOnePoint (c ^ n) (h • z) := by
  induction n generalizing z with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero]
    induction hz : h • z using OnePoint.rec with
    | infty => rw [scaleOnePoint_infty, ← hz, inv_smul_smul]
    | coe w => rw [scaleOnePoint_coe, one_mul, ← hz, inv_smul_smul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hconj, smul_inv_smul]
    induction h • z using OnePoint.rec <;> simp [pow_succ', mul_assoc]

private lemma attractingBasin_of_scale_conj {f : OnePoint ℂ → OnePoint ℂ} {h : PSL(2, ℂ)} {c : ℂ}
    (hc1 : ‖c‖ < 1) (hconj : ∀ z : OnePoint ℂ, f z = h⁻¹ • scaleOnePoint c (h • z)) :
    attractingBasin f (h⁻¹ • ((0 : ℂ) : OnePoint ℂ)) = {h⁻¹ • ∞}ᶜ := by
  have hpq : h⁻¹ • ((0 : ℂ) : OnePoint ℂ) ≠ h⁻¹ • ∞ := fun hpq' ↦
    OnePoint.coe_ne_infty 0 (by simpa using congr_arg (h • ·) hpq')
  have hfp_q : f (h⁻¹ • ∞) = h⁻¹ • ∞ := by rw [hconj, smul_inv_smul, scaleOnePoint_infty]
  have hiter := iterate_sl2Action_of_conj hconj
  ext x; rw [mem_attractingBasin_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun hx hxq ↦ ?_, fun hxq ↦ ?_⟩
  · rw [hxq, show (fun n ↦ f^[n] (h⁻¹ • ∞)) = fun _ ↦ h⁻¹ • ∞ from
      funext (Function.iterate_fixed hfp_q)] at hx
    exact hpq (tendsto_nhds_unique hx tendsto_const_nhds)
  · obtain ⟨w, hw⟩ := exists_coe_smul_of_ne rfl hxq
    simp_rw [show ∀ n, f^[n] x = h⁻¹ • ((c ^ n * w : ℂ) : OnePoint ℂ) from
      fun n ↦ by rw [hiter n x, ← hw, scaleOnePoint_coe]]
    have hpow : Tendsto (fun n : ℕ ↦ c ^ n * w) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simp_rw [norm_mul, norm_pow]
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) hc1).mul_const ‖w‖)
    exact ((continuous_psl2_smul h⁻¹).tendsto _).comp
      ((OnePoint.continuous_coe.tendsto 0).comp hpow)

/-- **Lemma 3.1**: Every dynamically loxodromic `A : SL(2, ℂ)` is conjugate in
`PSL(2, ℂ)` to `w ↦ c * w` (`0 < ‖c‖ < 1`), with distinct fixed points `p = h⁻¹ • 0` (attracting)
and `q = h⁻¹ • ∞` (repelling), `attractingBasin (sl2Action A) p = {q}ᶜ`, and
`attractingBasin (sl2Action A⁻¹) q = {p}ᶜ`. -/
theorem lemma_3_1_loxodromic {A : SL(2, ℂ)} (hA : IsDynamicallyLoxodromic A) :
    ∃ (h : PSL(2, ℂ)) (c : ℂ) (p q : OnePoint ℂ),
      0 < ‖c‖ ∧ ‖c‖ < 1 ∧ p = h⁻¹ • ((0 : ℂ) : OnePoint ℂ) ∧ q = h⁻¹ • ∞ ∧ p ≠ q ∧
      (∀ z : OnePoint ℂ, sl2Action A z = h⁻¹ • scaleOnePoint c (h • z)) ∧
      (∀ (n : ℕ) (z : OnePoint ℂ), (sl2Action A)^[n] z = h⁻¹ • scaleOnePoint (c ^ n) (h • z)) ∧
      sl2Action A p = p ∧ sl2Action A q = q ∧
      (∀ z : OnePoint ℂ, sl2Action A z = z ↔ z = p ∨ z = q) ∧
      attractingBasin (sl2Action A) p = {q}ᶜ ∧
      attractingBasin (sl2Action A⁻¹) q = {p}ᶜ := by
  obtain ⟨P, μ, hμ_ne, hμ0, hμ1, hconj_mat⟩ :=
    exists_conj_sl2Diagonal_of_isDynamicallyLoxodromic hA
  let h : PSL(2, ℂ) := (P : PSL(2, ℂ))⁻¹; let c : ℂ := μ ^ 2
  let p : OnePoint ℂ := h⁻¹ • ((0 : ℂ) : OnePoint ℂ); let q : OnePoint ℂ := h⁻¹ • ∞
  have hc0 : 0 < ‖c‖ := by rw [norm_pow]; positivity
  have hc1 : ‖c‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg μ) hμ1 two_ne_zero
  have hpq : p ≠ q := fun hpq' ↦ OnePoint.coe_ne_infty 0
    (by simpa [p, q] using congr_arg (h • ·) hpq')
  have hA_psl : (A : PSL(2, ℂ)) = h⁻¹ * (sl2Diagonal hμ_ne : PSL(2, ℂ)) * h := by
    rw [show A = P * sl2Diagonal hμ_ne * P⁻¹ by rw [← hconj_mat]; group]; simp [h]
  have hconj : ∀ z : OnePoint ℂ, sl2Action A z = h⁻¹ • scaleOnePoint c (h • z) := fun z ↦ by
    rw [sl2Action_def, hA_psl, mul_smul, mul_smul]
    change h⁻¹ • sl2Action (sl2Diagonal hμ_ne) (h • z) = _; rw [sl2Action_sl2Diagonal]
  have hfix_iff : ∀ z : OnePoint ℂ, sl2Action A z = z ↔ z = p ∨ z = q := fun z ↦ by
    rw [hconj z, show (h⁻¹ • scaleOnePoint c (h • z) = z) ↔ scaleOnePoint c (h • z) = h • z from
      ⟨fun hz ↦ by simpa using congr_arg (h • ·) hz,
       fun hz ↦ by simpa using congr_arg (h⁻¹ • ·) hz⟩]
    induction hzw : h • z using OnePoint.rec with
    | infty => simp [show z = q by rw [← inv_smul_smul h z, hzw]]
    | coe w =>
      have hzp : z = p ↔ w = 0 :=
        ⟨fun h1 ↦ OnePoint.coe_eq_coe.mp (hzw.symm.trans (by simp [h1, p])),
         fun h1 ↦ smul_left_cancel h (by simp [hzw, h1, p])⟩
      have hzq : z ≠ q := fun hq' ↦ OnePoint.coe_ne_infty w (hzw.symm.trans (by simp [hq', q]))
      simp only [scaleOnePoint_coe, OnePoint.coe_eq_coe, hzp, hzq, or_false]
      refine ⟨fun hw ↦ ?_, fun hw ↦ by simp [hw]⟩
      by_contra hw0
      have hc_eq : c = 1 := mul_right_cancel₀ hw0 (by simpa using hw)
      rw [hc_eq, norm_one] at hc1; exact lt_irrefl 1 hc1
  have hinv_conj : ∀ z : OnePoint ℂ, sl2Action A⁻¹ z =
      ((weylMat : PSL(2, ℂ)) * h)⁻¹ •
        scaleOnePoint c (((weylMat : PSL(2, ℂ)) * h) • z) := fun z ↦ by
    have hdiag_inv : (sl2Diagonal hμ_ne)⁻¹ = sl2Diagonal (inv_ne_zero hμ_ne) :=
      (eq_inv_of_mul_eq_one_right (a := sl2Diagonal hμ_ne) (b := sl2Diagonal (inv_ne_zero hμ_ne))
        (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hμ_ne])).symm
    have hinv_psl : ((A⁻¹ : SL(2, ℂ)) : PSL(2, ℂ)) =
        h⁻¹ * ((sl2Diagonal hμ_ne)⁻¹ : PSL(2, ℂ)) * h := by
      change (A : PSL(2, ℂ))⁻¹ = h⁻¹ * (sl2Diagonal hμ_ne : PSL(2, ℂ))⁻¹ * h; rw [hA_psl]; group
    rw [sl2Action_def, hinv_psl, mul_smul, mul_smul, _root_.mul_inv_rev, mul_smul, mul_smul]
    congr 1
    change sl2Action (sl2Diagonal hμ_ne)⁻¹ (h • z) =
      (weylMat : PSL(2, ℂ))⁻¹ • scaleOnePoint c (sl2Action weylMat (h • z))
    rw [hdiag_inv, sl2Action_sl2Diagonal, show (μ⁻¹) ^ 2 = c⁻¹ by simp [c, inv_pow],
      ← sl2Action_weylMat_scale_inv (norm_pos_iff.mp hc0), sl2Action_def weylMat, inv_smul_smul]
  have hW0 : ((weylMat : PSL(2, ℂ)) * h)⁻¹ • ((0 : ℂ) : OnePoint ℂ) = q := by
    rw [_root_.mul_inv_rev, mul_smul, show (weylMat : PSL(2, ℂ))⁻¹ = (weylInvMat : PSL(2, ℂ)) by
      rw [← weylMat_inv]; rfl, ← sl2Action_def, sl2Action_weylInvMat_zero]
  have hWinf : ((weylMat : PSL(2, ℂ)) * h)⁻¹ • (∞ : OnePoint ℂ) = p := by
    rw [_root_.mul_inv_rev, mul_smul, show (weylMat : PSL(2, ℂ))⁻¹ = (weylInvMat : PSL(2, ℂ)) by
      rw [← weylMat_inv]; rfl, ← sl2Action_def, sl2Action_weylInvMat_infty]
  exact ⟨h, c, p, q, hc0, hc1, rfl, rfl, hpq, hconj, iterate_sl2Action_of_conj hconj,
    (hfix_iff p).mpr (Or.inl rfl), (hfix_iff q).mpr (Or.inr rfl), hfix_iff,
    attractingBasin_of_scale_conj hc1 hconj,
    hW0 ▸ hWinf ▸ attractingBasin_of_scale_conj hc1 hinv_conj⟩

theorem lemma_3_1_of_isLoxodromicTrace {A : SL(2, ℂ)} (hA : IsLoxodromicTrace A) :
    ∃ (h : PSL(2, ℂ)) (c : ℂ) (p q : OnePoint ℂ),
      0 < ‖c‖ ∧ ‖c‖ < 1 ∧ p = h⁻¹ • ((0 : ℂ) : OnePoint ℂ) ∧ q = h⁻¹ • ∞ ∧ p ≠ q ∧
      (∀ z : OnePoint ℂ, sl2Action A z = h⁻¹ • scaleOnePoint c (h • z)) ∧
      (∀ (n : ℕ) (z : OnePoint ℂ), (sl2Action A)^[n] z = h⁻¹ • scaleOnePoint (c ^ n) (h • z)) ∧
      sl2Action A p = p ∧ sl2Action A q = q ∧
      (∀ z : OnePoint ℂ, sl2Action A z = z ↔ z = p ∨ z = q) ∧
      attractingBasin (sl2Action A) p = {q}ᶜ ∧
      attractingBasin (sl2Action A⁻¹) q = {p}ᶜ :=
  lemma_3_1_loxodromic hA.isDynamicallyLoxodromic

theorem lemma_3_1_of_isHyperbolicTrace {A : SL(2, ℂ)} (hA : IsHyperbolicTrace A) :
    ∃ (h : PSL(2, ℂ)) (c : ℂ) (p q : OnePoint ℂ),
      0 < ‖c‖ ∧ ‖c‖ < 1 ∧ p = h⁻¹ • ((0 : ℂ) : OnePoint ℂ) ∧ q = h⁻¹ • ∞ ∧ p ≠ q ∧
      (∀ z : OnePoint ℂ, sl2Action A z = h⁻¹ • scaleOnePoint c (h • z)) ∧
      (∀ (n : ℕ) (z : OnePoint ℂ), (sl2Action A)^[n] z = h⁻¹ • scaleOnePoint (c ^ n) (h • z)) ∧
      sl2Action A p = p ∧ sl2Action A q = q ∧
      (∀ z : OnePoint ℂ, sl2Action A z = z ↔ z = p ∨ z = q) ∧
      attractingBasin (sl2Action A) p = {q}ᶜ ∧
      attractingBasin (sl2Action A⁻¹) q = {p}ᶜ :=
  lemma_3_1_loxodromic hA.isDynamicallyLoxodromic

/-! ### Lemma 3.2 (uniform convergence on compact neighborhoods) -/

private lemma exists_mem_nhds_ne_pair {x : OnePoint ℂ} {U : Set (OnePoint ℂ)} (hU : U ∈ 𝓝 x)
    (p q : OnePoint ℂ) : ∃ y ∈ U, y ≠ p ∧ y ≠ q := by
  let upperZ : ℂ → SL(2, ℂ) := fun z ↦
    ⟨Matrix.of ![![1, z], ![0, 1]], by simp [Matrix.det_fin_two]⟩
  let g : PSL(2, ℂ) := OnePoint.rec (weylMat : PSL(2, ℂ)) (fun z : ℂ ↦ (upperZ z : PSL(2, ℂ))) x
  have hg0 : g • ((0 : ℂ) : OnePoint ℂ) = x := by
    induction x using OnePoint.rec with
    | infty => exact sl2Action_weylMat_zero
    | coe z =>
      change sl2Action (upperZ z) ((0 : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ)
      rw [sl2Action_coe]; simp [upperZ]
  obtain ⟨r, hr, hball⟩ := exists_chordalBall_subset_nhds
    ((continuous_psl2_smul g).continuousAt (hg0 ▸ hU))
  let t : ℝ := min (r / 4) 1
  have ht : 0 < t := lt_min (by positivity) zero_lt_one
  let pt : ℕ → OnePoint ℂ := fun k ↦ g • ((((k : ℝ) * t : ℝ) : ℂ) : OnePoint ℂ)
  have hmem : ∀ k : ℕ, (k : ℝ) ≤ 3 → pt k ∈ U := fun k hk ↦ hball (by
    rw [mem_chordalBall_iff]
    calc chordalDist ((((k : ℝ) * t : ℝ) : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ)
        ≤ ‖(((k : ℝ) * t : ℝ) : ℂ) - 0‖ := chordalDist_coe_le_norm_sub _ _
      _ = (k : ℝ) * t := by rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ 3 * (r / 4) := mul_le_mul hk (min_le_left _ _) ht.le (by positivity)
      _ < r := by linarith)
  have hinj : ∀ {i j : ℕ}, pt i = pt j → (i : ℝ) = (j : ℝ) := fun h ↦ by
    have hc := OnePoint.coe_eq_coe.mp (smul_left_cancel g h)
    have hre := congr_arg Complex.re hc
    simp only [Complex.ofReal_re] at hre
    exact mul_right_cancel₀ ht.ne' hre
  have h12 : pt 1 ≠ pt 2 := fun h ↦ by have := hinj h; norm_num at this
  have h13 : pt 1 ≠ pt 3 := fun h ↦ by have := hinj h; norm_num at this
  have h23 : pt 2 ≠ pt 3 := fun h ↦ by have := hinj h; norm_num at this
  have m1 := hmem 1 (by norm_num); have m2 := hmem 2 (by norm_num); have m3 := hmem 3 (by norm_num)
  by_cases hp1 : pt 1 = p
  · by_cases hq2 : pt 2 = q
    · exact ⟨pt 3, m3, fun h ↦ h13 (hp1.trans h.symm), fun h ↦ h23 (hq2.trans h.symm)⟩
    · exact ⟨pt 2, m2, fun h ↦ h12 (hp1.trans h.symm), hq2⟩
  · by_cases hq1 : pt 1 = q
    · by_cases hp2 : pt 2 = p
      · exact ⟨pt 3, m3, fun h ↦ h23 (hp2.trans h.symm), fun h ↦ h13 (hq1.trans h.symm)⟩
      · exact ⟨pt 2, m2, hp2, fun h ↦ h12 (hq1.trans h.symm)⟩
    · exact ⟨pt 1, m1, hp1, hq1⟩

private lemma attracting_pair_eq_of_isDynamicallyLoxodromic {A : SL(2, ℂ)}
    {p q p₀ q₀ : OnePoint ℂ} (hb : attractingBasin (sl2Action A) p = {q}ᶜ)
    (hb₀ : attractingBasin (sl2Action A) p₀ = {q₀}ᶜ) : p = p₀ ∧ q = q₀ := by
  obtain ⟨y, _, hyq, hyq₀⟩ := exists_mem_nhds_ne_pair (Filter.univ_mem (f := 𝓝 ∞)) q q₀
  have hp : p = p₀ := tendsto_nhds_unique (mem_attractingBasin_iff.mp (by rw [hb]; exact hyq))
    (mem_attractingBasin_iff.mp (by rw [hb₀]; exact hyq₀))
  subst hp; exact ⟨rfl, Set.singleton_eq_singleton_iff.mp (compl_injective (hb.symm.trans hb₀))⟩

/-- **Lemma 3.2**: Uniform chordal convergence of `(sl2Action A)^[n]` to `p`
on a compact neighborhood `K ∈ 𝓝 x` avoiding `q`. -/
theorem lemma_3_2_of_conj {A : SL(2, ℂ)} {h : PSL(2, ℂ)} {c : ℂ} (hc1 : ‖c‖ < 1)
    {p q : OnePoint ℂ} (hp : p = h⁻¹ • ((0 : ℂ) : OnePoint ℂ)) (hq : q = h⁻¹ • ∞)
    (hconj : ∀ z : OnePoint ℂ, sl2Action A z = h⁻¹ • scaleOnePoint c (h • z))
    {x : OnePoint ℂ} (hx : x ≠ q) :
    ∃ K : Set (OnePoint ℂ), IsCompact K ∧ K ∈ 𝓝 x ∧ q ∉ K ∧
      TendstoUniformlyOnChordal (fun n ↦ (sl2Action A)^[n]) (fun _ ↦ p) K := by
  obtain ⟨w, hw⟩ := exists_coe_smul_of_ne hq hx
  let R : ℝ := ‖w‖ + 1; let φ := homeomorph_psl2_smul h
  let K : Set (OnePoint ℂ) := φ ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 R)
  have hK_comp : IsCompact K := φ.isClosedEmbedding.isCompact_preimage
    ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe)
  have hK_nhds : K ∈ 𝓝 x := φ.continuous.continuousAt (mem_of_superset
    ((OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨w, by rw [Metric.mem_ball, dist_zero_right]; linarith, hw⟩)
    (Set.image_mono Metric.ball_subset_closedBall))
  have hq_not_mem : q ∉ K := fun ⟨u, _, hu⟩ ↦
    OnePoint.coe_ne_infty u (hu.trans (by change h • q = ∞; rw [hq, smul_inv_smul]))
  obtain ⟨L, hL_pos, hL⟩ := exists_chordal_lipschitz_psl2 h⁻¹
  refine ⟨K, hK_comp, hK_nhds, hq_not_mem, fun ε hε ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ L * R * ‖c‖ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) hc1).const_mul (L * R)
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with n hn y ⟨u, hu, huy⟩
  have huy' : (u : OnePoint ℂ) = h • y := huy
  rw [iterate_sl2Action_of_conj hconj n y, ← huy', scaleOnePoint_coe, hp]
  refine lt_of_le_of_lt ?_ hn
  have hcu : ‖c ^ n * u‖ ≤ R * ‖c‖ ^ n := by
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)
      (by positivity)
  calc chordalDist (h⁻¹ • ((0 : ℂ) : OnePoint ℂ)) (h⁻¹ • ((c ^ n * u : ℂ) : OnePoint ℂ))
      ≤ L * chordalDist ((0 : ℂ) : OnePoint ℂ) ((c ^ n * u : ℂ) : OnePoint ℂ) := hL _ _
    _ ≤ L * ‖c ^ n * u‖ := mul_le_mul_of_nonneg_left
        ((chordalDist_coe_le_norm_sub _ _).trans_eq (by simp)) hL_pos.le
    _ ≤ L * R * ‖c‖ ^ n := by linarith [mul_le_mul_of_nonneg_left hcu hL_pos.le]

theorem exists_compact_nhds_tendstoUniformlyOn {A : SL(2, ℂ)} (hA : IsDynamicallyLoxodromic A)
    {p q : OnePoint ℂ} (hbasin : attractingBasin (sl2Action A) p = {q}ᶜ)
    {x : OnePoint ℂ} (hx : x ∈ attractingBasin (sl2Action A) p) :
    ∃ K : Set (OnePoint ℂ), IsCompact K ∧ K ∈ 𝓝 x ∧ q ∉ K ∧
      TendstoUniformlyOnChordal (fun n ↦ (sl2Action A)^[n]) (fun _ ↦ p) K := by
  obtain ⟨_, _, _, _, _, hc1, hp₀, hq₀, _, hconj, _, _, _, _, hb₀, _⟩ := lemma_3_1_loxodromic hA
  obtain ⟨rfl, rfl⟩ := attracting_pair_eq_of_isDynamicallyLoxodromic hbasin hb₀
  exact lemma_3_2_of_conj hc1 hp₀ hq₀ hconj (by simpa [hbasin] using hx)

/-! ### Lemma 3.3: Erratum (Definition 2.4) & repaired Equi-Baire one / equicontinuity -/

/-- **Erratum for Lemma 3.3 (Definition 2.4)**: On any `K ∈ 𝓝 x`, `{(sl2Action A)^[n]|_K}` is
never `IsSingleSeqEquiBaireOne`. -/
theorem not_isSingleSeqEquiBaireOne_iterates {A : SL(2, ℂ)} (hA : IsDynamicallyLoxodromic A)
    {x : OnePoint ℂ} {K : Set (OnePoint ℂ)} (hK : K ∈ 𝓝 x) :
    ¬ IsSingleSeqEquiBaireOne (fun (n : ℕ) (y : K) ↦ (sl2Action A)^[n] y) := by
  intro hsingle
  obtain ⟨_, _, p, q, _, _, _, _, _, _, _, _, _, hfix_iff, _, _⟩ := lemma_3_1_loxodromic hA
  obtain ⟨y, hyK, hyp, hyq⟩ := exists_mem_nhds_ne_pair hK p q
  have heq := congr_fun (hsingle.eq_of_t2Space 0 1) ⟨y, hyK⟩
  rcases (hfix_iff y).mp (by simpa using heq.symm) with h | h <;> contradiction

theorem isBaireClassOne_sl2Action_iterate (A : SL(2, ℂ)) (n : ℕ) :
    IsBaireClassOne ((sl2Action A)^[n]) :=
  (funext (sl2Action_iterate A n)) ▸ (continuous_sl2Action (A ^ n)).isBaireClassOne

section ChordalMetricResults

open scoped Papers.arxiv_2603_03794.Chordal

theorem tendstoUniformlyOn_of_tendstoUniformlyOnChordal {φn : ℕ → OnePoint ℂ → OnePoint ℂ}
    {φ : OnePoint ℂ → OnePoint ℂ} {K : Set (OnePoint ℂ)}
    (h : TendstoUniformlyOnChordal φn φ K) :
    TendstoUniformly (fun n (y : K) ↦ φn n y) (fun (y : K) ↦ φ y) atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [h ε hε] with n hn y
  simpa [chordalMetricSpace_dist_eq] using hn y.1 y.2

/-- **Repaired Lemma 3.3 (Definition 2.5)**: `{(sl2Action A)^[n]|_K}` is `IsEquiBaireOne` on `K`. -/
theorem isEquiBaireOne_iterates_on_nhds {A : SL(2, ℂ)} (hA : IsDynamicallyLoxodromic A)
    {p q : OnePoint ℂ} (hbasin : attractingBasin (sl2Action A) p = {q}ᶜ)
    {x : OnePoint ℂ} (hx : x ∈ attractingBasin (sl2Action A) p) :
    ∃ K : Set (OnePoint ℂ), IsCompact K ∧ K ∈ 𝓝 x ∧ q ∉ K ∧
      TendstoUniformlyOnChordal (fun n ↦ (sl2Action A)^[n]) (fun _ ↦ p) K ∧
      IsEquiBaireOne (fun (n : ℕ) (y : K) ↦ (sl2Action A)^[n] y) := by
  obtain ⟨K, hK_comp, hK_nhds, hq_not, hunif⟩ :=
    exists_compact_nhds_tendstoUniformlyOn hA hbasin hx
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  exact ⟨K, hK_comp, hK_nhds, hq_not, hunif, IsEquiBaireOne.of_tendstoUniformly
    (fun n ↦ (isBaireClassOne_sl2Action_iterate A n).comp_continuous continuous_subtype_val)
    (tendstoUniformlyOn_of_tendstoUniformlyOnChordal hunif)⟩

/-- **Repaired Lemma 3.3 (Equicontinuity)**: `{(sl2Action A)^[n]|_K}` is `Equicontinuous` on `K`. -/
theorem equicontinuous_iterates_on_nhds {A : SL(2, ℂ)} (hA : IsDynamicallyLoxodromic A)
    {p q : OnePoint ℂ} (hbasin : attractingBasin (sl2Action A) p = {q}ᶜ)
    {x : OnePoint ℂ} (hx : x ∈ attractingBasin (sl2Action A) p) :
    ∃ K : Set (OnePoint ℂ), IsCompact K ∧ K ∈ 𝓝 x ∧ q ∉ K ∧
      Equicontinuous (fun (n : ℕ) (y : K) ↦ (sl2Action A)^[n] y) := by
  obtain ⟨K, hK_comp, hK_nhds, hq_not, hunif⟩ :=
    exists_compact_nhds_tendstoUniformlyOn hA hbasin hx
  refine ⟨K, hK_comp, hK_nhds, hq_not, fun y₀ ↦ Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
  have hcont : ∀ k : ℕ, ContinuousAt (fun (y : K) ↦ (sl2Action A)^[k] y) y₀ := fun k ↦
    (funext fun y : K ↦ sl2Action_iterate A k y) ▸
      ((continuous_sl2Action (A ^ k)).comp continuous_subtype_val).continuousAt
  choose δk hδk_pos hδk using fun k : Fin (N + 1) ↦ Metric.continuousAt_iff.mp (hcont k) ε hε
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (N + 1) ↦ δk k)
  refine ⟨δ, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hδk_pos k, fun y hy n ↦ ?_⟩
  by_cases hn : N ≤ n
  · have h1 : dist ((sl2Action A)^[n] y₀.1) p < ε / 2 := by
      simpa [chordalMetricSpace_dist_eq, chordalDist_comm] using hN n hn y₀.1 y₀.2
    have h2 : dist p ((sl2Action A)^[n] y.1) < ε / 2 := by
      simpa [chordalMetricSpace_dist_eq] using hN n hn y.1 y.2
    exact lt_of_le_of_lt (dist_triangle _ p _) (by linarith)
  · push Not at hn; rw [dist_comm]
    exact hδk ⟨n, Nat.lt_succ_of_lt hn⟩ (lt_of_lt_of_le hy (Finset.inf'_le _ (Finset.mem_univ _)))

theorem equicontinuousAt_iterates {A : SL(2, ℂ)} (hA : IsDynamicallyLoxodromic A)
    {p q : OnePoint ℂ} (hbasin : attractingBasin (sl2Action A) p = {q}ᶜ)
    {x : OnePoint ℂ} (hx : x ∈ attractingBasin (sl2Action A) p) :
    EquicontinuousAt (fun (n : ℕ) (y : OnePoint ℂ) ↦ (sl2Action A)^[n] y) x := by
  obtain ⟨K, _, hK_nhds, _, hEqui⟩ := equicontinuous_iterates_on_nhds hA hbasin hx
  rw [Metric.equicontinuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hsub⟩ := exists_chordalBall_subset_nhds hK_nhds
  obtain ⟨δ₂, hδ₂, hEq⟩ := Metric.equicontinuousAt_iff.mp (hEqui ⟨x, mem_of_mem_nhds hK_nhds⟩) ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy n ↦ ?_⟩
  exact hEq ⟨y, hsub (lt_of_lt_of_le (by simpa [chordalMetricSpace_dist_eq] using hy)
    (min_le_left _ _))⟩ (lt_of_lt_of_le hy (min_le_right _ _)) n

end ChordalMetricResults

/-! ### Lemma 3.4: `oscSup`, erratum counterexample `loxCeMat`, and repair -/

/-- Orbital chordal oscillation `S(x, r) = sup_{n ≥ 0, y ∈ B_r(x)} d(f^[n] y, f^[n] x)`
(Lemma 3.4, Theorem 1.1). -/
noncomputable def oscSup (f : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) (r : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ n : ℕ, ∃ y ∈ chordalBall x r, d = chordalDist (f^[n] y) (f^[n] x)}

theorem oscSup_def (f : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) (r : ℝ) :
    oscSup f x r =
      sSup {d : ℝ | ∃ n : ℕ, ∃ y ∈ chordalBall x r, d = chordalDist (f^[n] y) (f^[n] x)} := by
  unfold oscSup; rfl

private lemma oscSup_bddAbove (f : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) (r : ℝ) :
    BddAbove {d : ℝ | ∃ n : ℕ, ∃ y ∈ chordalBall x r, d = chordalDist (f^[n] y) (f^[n] x)} :=
  ⟨1, fun _ ⟨_, _, _, hd⟩ ↦ hd ▸ chordalDist_le_one _ _⟩

private lemma oscSup_set_nonempty {f : OnePoint ℂ → OnePoint ℂ} {x : OnePoint ℂ} {r : ℝ}
    (hr : 0 < r) :
    {d : ℝ | ∃ n : ℕ, ∃ y ∈ chordalBall x r, d = chordalDist (f^[n] y) (f^[n] x)}.Nonempty :=
  ⟨0, 0, x, by simpa [mem_chordalBall_iff] using hr, (chordalDist_self x).symm⟩

private lemma oscSup_eq_zero_of_nonpos (f : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) {r : ℝ}
    (hr : ¬ 0 < r) : oscSup f x r = 0 := by
  rw [oscSup_def]
  have hempty :
      {d : ℝ | ∃ n : ℕ, ∃ y ∈ chordalBall x r, d = chordalDist (f^[n] y) (f^[n] x)} = ∅ := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun _ y hy _ ↦ hr (lt_of_le_of_lt (chordalDist_nonneg y x) hy)
  rw [hempty, Real.sSup_empty]

theorem oscSup_nonneg (f : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) (r : ℝ) :
    0 ≤ oscSup f x r := by
  by_cases hr : 0 < r
  · rw [oscSup_def]; exact le_csSup (oscSup_bddAbove f x r)
      ⟨0, x, by simpa [mem_chordalBall_iff] using hr, (chordalDist_self x).symm⟩
  · rw [oscSup_eq_zero_of_nonpos f x hr]

theorem oscSup_le_one (f : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) (r : ℝ) :
    oscSup f x r ≤ 1 := by
  by_cases hr : 0 < r
  · rw [oscSup_def]
    exact csSup_le (oscSup_set_nonempty hr) fun _ ⟨_, _, _, hd⟩ ↦ hd ▸ chordalDist_le_one _ _
  · rw [oscSup_eq_zero_of_nonpos f x hr]; exact zero_le_one

theorem chordalDist_iterate_le_oscSup {f : OnePoint ℂ → OnePoint ℂ} {x y : OnePoint ℂ} {r : ℝ}
    (hy : y ∈ chordalBall x r) (n : ℕ) :
    chordalDist (f^[n] y) (f^[n] x) ≤ oscSup f x r := by
  rw [oscSup_def]; exact le_csSup (oscSup_bddAbove f x r) ⟨n, y, hy, rfl⟩

/-- **Lemma 3.4(i)**: For `r > 0`, the oscillation set defining `oscSup f x r` is nonempty and
bounded above in `ℝ`, and `0 ≤ oscSup f x r ≤ 1`. -/
theorem lemma_3_4_i (f : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) {r : ℝ} (hr : 0 < r) :
    BddAbove {d : ℝ | ∃ n : ℕ, ∃ y ∈ chordalBall x r, d = chordalDist (f^[n] y) (f^[n] x)} ∧
      {d : ℝ | ∃ n : ℕ, ∃ y ∈ chordalBall x r, d = chordalDist (f^[n] y) (f^[n] x)}.Nonempty ∧
      0 ≤ oscSup f x r ∧ oscSup f x r ≤ 1 :=
  ⟨oscSup_bddAbove f x r, oscSup_set_nonempty hr, oscSup_nonneg f x r, oscSup_le_one f x r⟩

section Lemma34II

open scoped Papers.arxiv_2603_03794.Chordal

theorem exists_delta_oscSup_lt {A : SL(2, ℂ)} (hA : IsDynamicallyLoxodromic A)
    {p q : OnePoint ℂ} (hbasin : attractingBasin (sl2Action A) p = {q}ᶜ)
    {x : OnePoint ℂ} (hx : x ∈ attractingBasin (sl2Action A) p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, oscSup (sl2Action A) x δ < ε ∧
      ∀ y : OnePoint ℂ, chordalDist y x < δ →
        ∀ n : ℕ, chordalDist ((sl2Action A)^[n] y) ((sl2Action A)^[n] x) < ε := by
  obtain ⟨δ, hδ, hdist⟩ := Metric.equicontinuousAt_iff.mp
    (equicontinuousAt_iterates hA hbasin hx) (ε / 2) (half_pos hε)
  have hbound : ∀ y : OnePoint ℂ, chordalDist y x < δ →
      ∀ n : ℕ, chordalDist ((sl2Action A)^[n] y) ((sl2Action A)^[n] x) < ε / 2 := fun y hy n ↦ by
    simpa [chordalMetricSpace_dist_eq, chordalDist_comm] using
      hdist y (by simpa [chordalMetricSpace_dist_eq] using hy) n
  refine ⟨δ, hδ, ?_, fun y hy n ↦ lt_trans (hbound y hy n) (half_lt_self hε)⟩
  rw [oscSup_def]
  exact lt_of_le_of_lt (csSup_le (oscSup_set_nonempty hδ)
    fun _ ⟨n, y, hy, hd⟩ ↦ hd ▸ (hbound y hy n).le) (half_lt_self hε)

end Lemma34II

/-- **Repaired Lemma 3.4(iii) (monotonicity)**: `r ↦ oscSup f x r` is monotone on `ℝ`. -/
theorem monotone_oscSup (f : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) :
    Monotone (oscSup f x) := fun r₁ r₂ hr ↦ by
  by_cases hr₁ : 0 < r₁
  · rw [oscSup_def, oscSup_def]
    exact csSup_le_csSup (oscSup_bddAbove f x r₂) (oscSup_set_nonempty hr₁)
      fun _ ⟨n, y, hy, hd⟩ ↦ ⟨n, y, lt_of_lt_of_le hy hr, hd⟩
  · rw [oscSup_eq_zero_of_nonpos f x hr₁]; exact oscSup_nonneg f x r₂

theorem monotoneOn_oscSup (f : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) :
    MonotoneOn (oscSup f x) (Set.Ioi 0) :=
  (monotone_oscSup f x).monotoneOn _

/-- **Lemma 3.4(ii)**: `oscSup (sl2Action A) x r → 0` as `r → 0⁺`. -/
theorem tendsto_oscSup_nhdsGT_zero {A : SL(2, ℂ)} (hA : IsDynamicallyLoxodromic A)
    {p q : OnePoint ℂ} (hbasin : attractingBasin (sl2Action A) p = {q}ᶜ)
    {x : OnePoint ℂ} (hx : x ∈ attractingBasin (sl2Action A) p) :
    Tendsto (oscSup (sl2Action A) x) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, hosc, _⟩ := exists_delta_oscSup_lt hA hbasin hx hε
  refine ⟨δ, hδ, fun r hr_pos hr_dist ↦ ?_⟩
  have hr_lt : r < δ := by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (oscSup_nonneg _ _ _)]
  exact lt_of_le_of_lt (monotone_oscSup _ _ hr_lt.le) hosc

/-- Hyperbolic counterexample matrix in `SL(2, ℂ)` for `z ↦ z / (2 - z)`, refuting upper
semicontinuity of `oscSup` in Lemma 3.4(iii) at `r₀ = 1 / √2`. -/
noncomputable def loxCeMat : SL(2, ℂ) :=
  ⟨((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of ![![1, 0], ![-1, 2]], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_one, mul_zero, zero_mul, sub_zero]
    have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * 2)
        = 2 * ((1 / 2 : ℝ) : ℂ) := by rw [← hsq]; ring
      _ = 1 := by norm_num⟩

private lemma loxCeMat_entries :
    loxCeMat 0 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) ∧ loxCeMat 0 1 = 0 ∧
      loxCeMat 1 0 = -((1 / Real.sqrt 2 : ℝ) : ℂ) ∧
      loxCeMat 1 1 = 2 * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of ![![1, 0], ![-1, 2]]) 0 0 = _; simp
  · change (((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of ![![1, 0], ![-1, 2]]) 0 1 = 0; simp
  · change (((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of ![![1, 0], ![-1, 2]]) 1 0 = _; simp
  · change (((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of ![![1, 0], ![-1, 2]]) 1 1 = _; simp; ring

theorem loxCeMat_isHyperbolicTrace : IsHyperbolicTrace loxCeMat := by
  obtain ⟨e00, _, _, e11⟩ := loxCeMat_entries
  refine isHyperbolicTrace_of_trace_three_div_sqrt_two ?_
  rw [Matrix.trace_fin_two]; change loxCeMat 0 0 + loxCeMat 1 1 = _; rw [e00, e11]; push_cast; ring

theorem loxCeMat_isDynamicallyLoxodromic : IsDynamicallyLoxodromic loxCeMat :=
  loxCeMat_isHyperbolicTrace.isDynamicallyLoxodromic

theorem sl2Action_loxCeMat_coe (z : ℂ) :
    sl2Action loxCeMat (z : OnePoint ℂ) =
      if z = 2 then ∞ else ((z / (2 - z) : ℂ) : OnePoint ℂ) := by
  obtain ⟨e00, e01, e10, e11⟩ := loxCeMat_entries
  rw [sl2Action_coe, e00, e01, e10, e11]
  set s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [show -s * z + 2 * s = s * (2 - z) by ring, show s * z + 0 = s * z by ring]
  by_cases hz : z = 2
  · simp [hz]
  · simp [hz, mul_ne_zero hs (sub_ne_zero.mpr (Ne.symm hz)), mul_div_mul_left z (2 - z) hs]

theorem zero_mem_attractingBasin_loxCeMat :
    ((0 : ℂ) : OnePoint ℂ) ∈ attractingBasin (sl2Action loxCeMat) ((0 : ℂ) : OnePoint ℂ) := by
  have hfix : sl2Action loxCeMat ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [sl2Action_loxCeMat_coe]; norm_num
  rw [mem_attractingBasin_iff, show (fun n ↦ (sl2Action loxCeMat)^[n] ((0 : ℂ) : OnePoint ℂ)) =
    fun _ ↦ ((0 : ℂ) : OnePoint ℂ) from funext (Function.iterate_fixed hfix)]
  exact tendsto_const_nhds

theorem oscSup_loxCeMat_le :
    oscSup (sl2Action loxCeMat) ((0 : ℂ) : OnePoint ℂ) (1 / Real.sqrt 2) ≤ 1 / Real.sqrt 2 := by
  have hfix0 := Function.iterate_fixed
    (by rw [sl2Action_loxCeMat_coe]; norm_num :
      sl2Action loxCeMat ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
  have horb : ∀ (z : ℂ) (n : ℕ), ‖z‖ < 1 →
      ∃ zn : ℂ, (sl2Action loxCeMat)^[n] (z : OnePoint ℂ) = (zn : OnePoint ℂ) ∧ ‖zn‖ < 1 := by
    intro z n hz; induction n with
    | zero => exact ⟨z, rfl, hz⟩
    | succ n ih =>
      obtain ⟨zn, hzn, hn1⟩ := ih
      have hz2 : zn ≠ 2 := fun h ↦ by rw [h, Complex.norm_ofNat] at hn1; norm_num at hn1
      refine ⟨zn / (2 - zn), ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hzn, sl2Action_loxCeMat_coe,
          ite_eq_right_iff.mpr fun h ↦ absurd h hz2]
      · have hre : zn.re < 1 := lt_of_le_of_lt (Complex.re_le_norm zn) hn1
        have h1 := Complex.normSq_apply zn; rw [Complex.normSq_eq_norm_sq] at h1
        have h2 := Complex.normSq_apply (2 - zn); rw [Complex.normSq_eq_norm_sq] at h2; simp at h2
        rw [norm_div, div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz2)))]
        nlinarith [norm_nonneg zn, norm_nonneg (2 - zn)]
  rw [oscSup_def]
  refine csSup_le (oscSup_set_nonempty (by positivity)) fun d ⟨n, y, hy, hd⟩ ↦ hd ▸ ?_
  have hy_ne : y ≠ ∞ := fun hyinf ↦ by
    rw [mem_chordalBall_iff, hyinf, chordalDist_infty_coe] at hy
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.one_rpow, lt_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 2)] at hy
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hy_ne
  have hz_lt1 : ‖z‖ < 1 := by
    rw [mem_chordalBall_iff, chordalDist_coe_coe] at hy
    have hsq : (‖z - 0‖ / Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖(0 : ℂ)‖ ^ 2))) ^ 2 <
        (1 / Real.sqrt 2) ^ 2 := by gcongr
    rw [div_pow, Real.sq_sqrt (by positivity), div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    simp only [sub_zero, norm_zero, zero_pow two_ne_zero, add_zero, mul_one] at hsq
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at hsq; nlinarith [norm_nonneg z]
  obtain ⟨zn, hzn, hnorm⟩ := horb z n hz_lt1
  rw [hzn, hfix0, chordalDist_coe_coe]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, Real.sq_sqrt (by positivity), div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  simp only [sub_zero, norm_zero, zero_pow two_ne_zero, add_zero, mul_one]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [norm_nonneg zn]

theorem oscSup_loxCeMat_eq_one {r : ℝ} (hr : 1 / Real.sqrt 2 < r) :
    oscSup (sl2Action loxCeMat) ((0 : ℂ) : OnePoint ℂ) r = 1 := by
  let yk : ℕ → ℂ := fun k ↦ (2 : ℂ) ^ k / ((2 : ℂ) ^ k - 1)
  have hden_ne : ∀ k ≥ 1, (2 : ℂ) ^ k - 1 ≠ 0 := fun k hk h0 ↦ by
    have heq : ‖(2 : ℂ) ^ k‖ = ‖(1 : ℂ)‖ := congr_arg norm (sub_eq_zero.mp h0)
    rw [norm_pow, Complex.norm_ofNat, norm_one] at heq
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk; linarith
  have hystep : ∀ k ≥ 1, sl2Action loxCeMat ((yk (k + 1) : ℂ) : OnePoint ℂ) =
      ((yk k : ℂ) : OnePoint ℂ) := fun k hk ↦ by
    have hk0 := hden_ne k hk; have hk1 := hden_ne (k + 1) (by omega)
    have hne2 : yk (k + 1) ≠ 2 := fun h ↦ by
      dsimp [yk] at h; rw [div_eq_iff hk1] at h
      have heq : ‖(2 : ℂ) ^ (k + 1)‖ = ‖(2 : ℂ)‖ := congr_arg norm (by
        calc (2 : ℂ) ^ (k + 1) = 2 * ((2 : ℂ) ^ (k + 1)) - (2 : ℂ) ^ (k + 1) := by ring
          _ = 2 * ((2 : ℂ) ^ (k + 1)) - 2 * ((2 : ℂ) ^ (k + 1) - 1) := by nth_rw 2 [h]
          _ = 2 := by ring)
      rw [norm_pow, Complex.norm_ofNat] at heq
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [sl2Action_loxCeMat_coe, ite_eq_right_iff.mpr fun h ↦ absurd h hne2, OnePoint.coe_eq_coe]
    dsimp [yk]
    rw [show (2 : ℂ) - (2 : ℂ) ^ (k + 1) / ((2 : ℂ) ^ (k + 1) - 1) =
        (2 * ((2 : ℂ) ^ k - 1)) / ((2 : ℂ) ^ (k + 1) - 1) by field_simp; ring,
      div_div_div_cancel_right₀ hk1, pow_succ]; field_simp [hk0]
  have hyiter : ∀ k ≥ 1, (sl2Action loxCeMat)^[k] ((yk k : ℂ) : OnePoint ℂ) = ∞ := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base =>
      rw [Function.iterate_one, show yk 1 = 2 by dsimp [yk]; norm_num, sl2Action_loxCeMat_coe]; simp
    | succ k hk ih => rw [Function.iterate_succ_apply, hystep k hk, ih]
  have hy_tend : Tendsto yk atTop (𝓝 1) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa [inv_pow] using hp.const_mul 2))
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 := hden_ne k hk
    rw [show yk k - 1 = 1 / ((2 : ℂ) ^ k - 1) by dsimp [yk]; field_simp; ring, norm_div, norm_one]
    have htri : (2 : ℝ) ^ k - 1 ≤ ‖(2 : ℂ) ^ k - 1‖ := by
      simpa [norm_pow] using norm_sub_norm_le ((2 : ℂ) ^ k) 1
    have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k - 1 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk; linarith
    calc 1 / ‖(2 : ℂ) ^ k - 1‖ ≤ 1 / ((1 / 2 : ℝ) * (2 : ℝ) ^ k) :=
          one_div_le_one_div_of_le (by positivity) (htri.trans' hhalf)
      _ = 2 * ((2 : ℝ) ^ k)⁻¹ := by field_simp
  have hdist_tend : Tendsto (fun k : ℕ ↦
      chordalDist ((yk k : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ))
      atTop (𝓝 (1 / Real.sqrt 2)) := by
    rw [← show chordalDist ((1 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) = 1 / Real.sqrt 2 by
      rw [chordalDist_coe_coe]; norm_num]
    exact (continuous_chordalDist.comp
      ((OnePoint.continuous_coe.comp continuous_id).prodMk continuous_const)).tendsto 1 |>.comp
      hy_tend
  obtain ⟨k, hk1, hkr⟩ :=
    ((eventually_ge_atTop 1).and (hdist_tend.eventually (gt_mem_nhds hr))).exists
  refine le_antisymm (oscSup_le_one _ _ _) ?_
  have hfix0 : (sl2Action loxCeMat)^[k] ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) :=
    Function.iterate_fixed (by rw [sl2Action_loxCeMat_coe]; norm_num) k
  calc (1 : ℝ) = chordalDist ∞ ((0 : ℂ) : OnePoint ℂ) := by simp
    _ = chordalDist ((sl2Action loxCeMat)^[k] ((yk k : ℂ) : OnePoint ℂ))
          ((sl2Action loxCeMat)^[k] ((0 : ℂ) : OnePoint ℂ)) := by rw [hyiter k hk1, hfix0]
    _ ≤ oscSup (sl2Action loxCeMat) ((0 : ℂ) : OnePoint ℂ) r :=
        chordalDist_iterate_le_oscSup (mem_chordalBall_iff.mpr hkr) k

/-- **Erratum for Lemma 3.4(iii)**: `r ↦ oscSup (sl2Action loxCeMat) 0 r` is not upper
semicontinuity on `(0, ∞)` (fails at `r₀ = 1 / √2`). -/
theorem not_upperSemicontinuousOn_oscSup_loxCeMat :
    ¬ UpperSemicontinuousOn (oscSup (sl2Action loxCeMat) ((0 : ℂ) : OnePoint ℂ)) (Set.Ioi 0) := by
  intro husc
  have hr₀ : (1 / Real.sqrt 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by
    change (0 : ℝ) < 1 / Real.sqrt 2; positivity
  have hlt : oscSup (sl2Action loxCeMat) ((0 : ℂ) : OnePoint ℂ) (1 / Real.sqrt 2) < 3 / 4 :=
    oscSup_loxCeMat_le.trans_lt ((div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
      (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]))
  have hev : ∀ᶠ r in 𝓝[>] (1 / Real.sqrt 2),
      oscSup (sl2Action loxCeMat) ((0 : ℂ) : OnePoint ℂ) r < 3 / 4 :=
    (husc (1 / Real.sqrt 2) hr₀ (3 / 4) hlt).filter_mono
      (nhdsWithin_mono _ fun _ hx ↦ lt_trans hr₀ hx)
  obtain ⟨r, hr_lt, hr_gt⟩ := (hev.and self_mem_nhdsWithin).exists
  rw [oscSup_loxCeMat_eq_one hr_gt] at hr_lt; norm_num at hr_lt

/-- **Repaired Lemma 3.4(iii) (lower semicontinuity)**: `r ↦ oscSup f x r` is lower
semicontinuous on `ℝ` and `(0, ∞)`. -/
theorem lowerSemicontinuous_oscSup (f : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) :
    LowerSemicontinuous (oscSup f x) := by
  let g : (ℕ × OnePoint ℂ) → ℝ → ℝ := fun p r ↦
    if chordalDist p.2 x < r then chordalDist (f^[p.1] p.2) (f^[p.1] x) else 0
  have hbdd : ∀ r, BddAbove (Set.range (fun p : ℕ × OnePoint ℂ ↦ g p r)) := fun r ↦
    ⟨1, fun _ ⟨p, hp⟩ ↦ hp ▸ by dsimp [g]; split_ifs; exacts [chordalDist_le_one _ _, zero_le_one]⟩
  have heq : oscSup f x = fun r ↦ ⨆ p : ℕ × OnePoint ℂ, g p r := funext fun r ↦ by
    refine le_antisymm ?_ (ciSup_le fun p ↦ by
      dsimp [g]; split_ifs with hlt
      · exact chordalDist_iterate_le_oscSup hlt p.1
      · exact oscSup_nonneg f x r)
    by_cases hr : 0 < r
    · rw [oscSup_def]; exact csSup_le (oscSup_set_nonempty hr) fun _ ⟨n, y, hy, hd⟩ ↦
        hd ▸ le_ciSup_of_le (hbdd r) (n, y) (by simp [g, mem_chordalBall_iff.mp hy])
    · rw [oscSup_eq_zero_of_nonpos f x hr]
      exact le_ciSup_of_le (hbdd r) (0, x) (by simp [g, chordalDist_self, hr])
  rw [heq]
  refine lowerSemicontinuous_ciSup hbdd fun p ↦
    lowerSemicontinuous_iff_isOpen_preimage.mpr fun c ↦ ?_
  by_cases hc : c < 0
  · convert isOpen_univ; ext r; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
    dsimp [g]; split_ifs; exacts [lt_of_lt_of_le hc (chordalDist_nonneg _ _), hc]
  · have hc0 : 0 ≤ c := le_of_not_gt hc
    by_cases hcd : c < chordalDist (f^[p.1] p.2) (f^[p.1] x)
    · convert isOpen_Ioi (a := chordalDist p.2 x); ext r
      simp only [Set.mem_preimage, Set.mem_Ioi]; dsimp [g]; split_ifs with hr
      · exact iff_of_true hcd hr
      · exact iff_of_false (not_lt_of_ge hc0) hr
    · convert isOpen_empty; ext r
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]; dsimp [g]
      split_ifs; exacts [hcd, not_lt_of_ge hc0]

theorem lowerSemicontinuousOn_oscSup (f : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) :
    LowerSemicontinuousOn (oscSup f x) (Set.Ioi 0) :=
  (lowerSemicontinuous_oscSup f x).lowerSemicontinuousOn _

/-! ### Lemma 3.5: Chordal and conditional Euclidean contraction bounds -/

/-- **Lemma 3.5 (chordal bound in `h`-coordinates)**: `d(f^[n] y, f^[n] x) ≤ C ‖c‖^n d(h y, h x)`
unconditionally on a chordal neighborhood `chordalBall x r₀`. -/
theorem chordalDist_iterate_le_mul_pow_conj {A : SL(2, ℂ)} {h : PSL(2, ℂ)} {c : ℂ}
    {q : OnePoint ℂ} (hq : q = h⁻¹ • ∞)
    (hconj : ∀ z : OnePoint ℂ, sl2Action A z = h⁻¹ • scaleOnePoint c (h • z))
    {x : OnePoint ℂ} (hx : x ≠ q) :
    ∃ C > 0, ∃ r₀ > 0, ∀ y ∈ chordalBall x r₀, ∀ n : ℕ,
      chordalDist ((sl2Action A)^[n] y) ((sl2Action A)^[n] x) ≤
        C * ‖c‖ ^ n * chordalDist (h • y) (h • x) := by
  obtain ⟨w, hw⟩ := exists_coe_smul_of_ne hq hx
  obtain ⟨r₀, hr₀, hball⟩ := exists_chordalBall_subset_nhds
    ((continuous_psl2_smul h).continuousAt
      ((OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
        ⟨w, Metric.mem_ball_self zero_lt_one, hw⟩))
  obtain ⟨L, hL_pos, hL⟩ := exists_chordal_lipschitz_psl2 h⁻¹
  let M : ℝ := Real.sqrt ((1 + (‖w‖ + 1) ^ 2) * (1 + ‖w‖ ^ 2))
  refine ⟨L * M, mul_pos hL_pos (by positivity), r₀, hr₀, fun y hy n ↦ ?_⟩
  obtain ⟨u, hu_ball, huy⟩ := hball hy
  have huy' : (u : OnePoint ℂ) = h • y := huy
  have hu_le : ‖u‖ ≤ ‖w‖ + 1 := by
    have hdist : ‖u - w‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hu_ball
    linarith [norm_add_le (u - w) w, show ‖(u - w) + w‖ = ‖u‖ by ring_nf]
  have hstep1 : chordalDist ((sl2Action A)^[n] y) ((sl2Action A)^[n] x) ≤
      L * chordalDist ((c ^ n * u : ℂ) : OnePoint ℂ) ((c ^ n * w : ℂ) : OnePoint ℂ) := by
    rw [iterate_sl2Action_of_conj hconj n y, iterate_sl2Action_of_conj hconj n x, ← huy', ← hw]
    exact hL _ _
  have hstep2 : chordalDist ((c ^ n * u : ℂ) : OnePoint ℂ) ((c ^ n * w : ℂ) : OnePoint ℂ) ≤
      ‖c‖ ^ n * ‖u - w‖ :=
    (chordalDist_coe_le_norm_sub _ _).trans_eq (by rw [← mul_sub, norm_mul, norm_pow])
  have hstep3 : ‖u - w‖ ≤ M * chordalDist (h • y) (h • x) := by
    rw [← huy', ← hw, chordalDist_coe_coe]
    have hden_le : Real.sqrt ((1 + ‖u‖ ^ 2) * (1 + ‖w‖ ^ 2)) ≤ M :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (by linarith [sq_le_sq' (by linarith [norm_nonneg u]) hu_le]) (by positivity))
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hden_le (norm_nonneg _)).trans_eq (mul_comm _ _)
  calc chordalDist ((sl2Action A)^[n] y) ((sl2Action A)^[n] x)
      ≤ L * (‖c‖ ^ n * ‖u - w‖) := hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hL_pos.le)
    _ ≤ L * (‖c‖ ^ n * (M * chordalDist (h • y) (h • x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 (by positivity)) hL_pos.le
    _ = L * M * ‖c‖ ^ n * chordalDist (h • y) (h • x) := by ring

theorem chordalDist_iterate_le_mul_pow {A : SL(2, ℂ)} {h : PSL(2, ℂ)} {c : ℂ}
    {q : OnePoint ℂ} (hq : q = h⁻¹ • ∞)
    (hconj : ∀ z : OnePoint ℂ, sl2Action A z = h⁻¹ • scaleOnePoint c (h • z))
    {x : OnePoint ℂ} (hx : x ≠ q) :
    ∃ C' > 0, ∃ r₀ > 0, ∀ y ∈ chordalBall x r₀, ∀ n : ℕ,
      chordalDist ((sl2Action A)^[n] y) ((sl2Action A)^[n] x) ≤
        C' * ‖c‖ ^ n * chordalDist y x := by
  obtain ⟨C, hC, r₀, hr₀, hbound⟩ := chordalDist_iterate_le_mul_pow_conj hq hconj hx
  obtain ⟨L₂, hL₂, hlip⟩ := exists_chordal_lipschitz_psl2 h
  refine ⟨C * L₂, mul_pos hC hL₂, r₀, hr₀, fun y hy n ↦ ?_⟩
  calc chordalDist ((sl2Action A)^[n] y) ((sl2Action A)^[n] x)
      ≤ C * ‖c‖ ^ n * (L₂ * chordalDist y x) :=
        (hbound y hy n).trans (mul_le_mul_of_nonneg_left (hlip y x) (by positivity))
    _ = C * L₂ * ‖c‖ ^ n * chordalDist y x := by ring

/-- **Lemma 3.5 (`S(x, r) ≤ C'' r`)**: Global linear chordal bound on `oscSup` for all `r > 0`. -/
theorem oscSup_le_mul {A : SL(2, ℂ)} (hA : IsDynamicallyLoxodromic A)
    {p q : OnePoint ℂ} (hbasin : attractingBasin (sl2Action A) p = {q}ᶜ)
    {x : OnePoint ℂ} (hx : x ∈ attractingBasin (sl2Action A) p) :
    ∃ C'' > 0, ∀ r > 0, oscSup (sl2Action A) x r ≤ C'' * r := by
  obtain ⟨_, c, _, _, _, hc1, _, hq₀, _, hconj, _, _, _, _, hb₀, _⟩ := lemma_3_1_loxodromic hA
  obtain ⟨rfl, rfl⟩ := attracting_pair_eq_of_isDynamicallyLoxodromic hbasin hb₀
  obtain ⟨C', hC', r₀, hr₀, hbound⟩ :=
    chordalDist_iterate_le_mul_pow hq₀ hconj (by simpa [hbasin] using hx)
  refine ⟨max C' (1 / r₀), lt_max_of_lt_left hC', fun r hr ↦ ?_⟩
  by_cases hrr₀ : r ≤ r₀
  · rw [oscSup_def]; refine csSup_le (oscSup_set_nonempty hr) fun _ ⟨n, y, hy, hd⟩ ↦ hd ▸ ?_
    have hpow : C' * ‖c‖ ^ n ≤ C' := by
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hc1.le) hC'.le
    calc chordalDist ((sl2Action A)^[n] y) ((sl2Action A)^[n] x)
        ≤ C' * r := (hbound y (lt_of_lt_of_le hy hrr₀) n).trans
            (mul_le_mul hpow (mem_chordalBall_iff.mp hy).le (chordalDist_nonneg _ _) hC'.le)
      _ ≤ max C' (1 / r₀) * r := mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le
  · calc oscSup (sl2Action A) x r ≤ 1 := oscSup_le_one _ _ _
      _ = (1 / r₀) * r₀ := by field_simp
      _ ≤ max C' (1 / r₀) * r :=
          mul_le_mul (le_max_right _ _) (lt_of_not_ge hrr₀).le hr₀.le (by positivity)

/-- Projection `OnePoint ℂ → ℂ` sending `(z : ℂ) ↦ z` and `∞ ↦ 0` for Euclidean Lemma 3.5. -/
def toComplex (z : OnePoint ℂ) : ℂ := OnePoint.rec 0 id z

theorem toComplex_def (z : OnePoint ℂ) : toComplex z = OnePoint.rec 0 id z := by
  unfold toComplex; rfl

@[simp] theorem toComplex_coe (z : ℂ) : toComplex (z : OnePoint ℂ) = z := by
  unfold toComplex; rfl

@[simp] theorem toComplex_infty : toComplex ∞ = 0 := by
  unfold toComplex; rfl

private lemma norm_toComplex_sl2Action_sub_le (B : SL(2, ℂ)) {z₁ z₂ : ℂ} {m : ℝ} (hm : 0 < m)
    (h1 : m ≤ ‖B 1 0 * z₁ + B 1 1‖) (h2 : m ≤ ‖B 1 0 * z₂ + B 1 1‖) :
    ‖toComplex (sl2Action B (z₁ : OnePoint ℂ)) - toComplex (sl2Action B (z₂ : OnePoint ℂ))‖ ≤
      (1 / m ^ 2) * ‖z₁ - z₂‖ := by
  have h1_ne : B 1 0 * z₁ + B 1 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm h1)
  have h2_ne : B 1 0 * z₂ + B 1 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm h2)
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    rw [← Matrix.det_fin_two (B : Matrix (Fin 2) (Fin 2) ℂ)]; exact B.2
  rw [sl2Action_coe, sl2Action_coe, ite_eq_right_iff.mpr fun h ↦ absurd h h1_ne,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2_ne, toComplex_coe, toComplex_coe,
    div_sub_div _ _ h1_ne h2_ne,
    show (B 0 0 * z₁ + B 0 1) * (B 1 0 * z₂ + B 1 1) -
      (B 1 0 * z₁ + B 1 1) * (B 0 0 * z₂ + B 0 1) = z₁ - z₂ by
      calc (B 0 0 * z₁ + B 0 1) * (B 1 0 * z₂ + B 1 1) -
            (B 1 0 * z₁ + B 1 1) * (B 0 0 * z₂ + B 0 1)
          = (z₁ - z₂) * (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by ring
        _ = z₁ - z₂ := by rw [hdet, mul_one],
    norm_div, norm_mul]
  calc ‖z₁ - z₂‖ / (‖B 1 0 * z₁ + B 1 1‖ * ‖B 1 0 * z₂ + B 1 1‖)
      ≤ ‖z₁ - z₂‖ / (m * m) := div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hm hm)
          (mul_le_mul h1 h2 hm.le (hm.le.trans h1))
    _ = (1 / m ^ 2) * ‖z₁ - z₂‖ := by ring

/-- **Conditional Euclidean Lemma 3.5**: Under `p ≠ ∞` and `∀ n, (sl2Action A)^[n] x ≠ ∞`
(in particular `x ≠ ∞`), the Euclidean bound holds on a chordal neighborhood of `x`. -/
theorem norm_iterate_sub_le_mul_pow {A : SL(2, ℂ)} {h : PSL(2, ℂ)} {c : ℂ}
    (hc1 : ‖c‖ < 1) {p q : OnePoint ℂ} (hp : p = h⁻¹ • ((0 : ℂ) : OnePoint ℂ))
    (hq : q = h⁻¹ • ∞)
    (hconj : ∀ z : OnePoint ℂ, sl2Action A z = h⁻¹ • scaleOnePoint c (h • z))
    {x : OnePoint ℂ} (hx : x ≠ q) (hp_ne : p ≠ ∞)
    (hx_orbit : ∀ n : ℕ, (sl2Action A)^[n] x ≠ ∞) :
    ∃ C > 0, ∃ r₀ > 0, ∀ y ∈ chordalBall x r₀, ∀ n : ℕ,
      ‖toComplex ((sl2Action A)^[n] y) - toComplex ((sl2Action A)^[n] x)‖ ≤
        C * ‖c‖ ^ n * ‖toComplex (h • y) - toComplex (h • x)‖ := by
  let hi : PSL(2, ℂ) := h⁻¹; let B : SL(2, ℂ) := Quotient.out hi
  have hB_act : ∀ z : OnePoint ℂ, h⁻¹ • z = sl2Action B z := fun z ↦ by
    change hi • z = _; rw [sl2Action_def, QuotientGroup.out_eq' hi]
  have hB11_ne : B 1 1 ≠ 0 := fun h0 ↦ hp_ne (by rw [hp, hB_act, sl2Action_coe]; simp [h0])
  obtain ⟨w, hw⟩ := exists_coe_smul_of_ne hq hx
  let δ₁ : ℝ := ‖B 1 1‖ / (2 * (‖B 1 0‖ + 1))
  have hδ₁_pos : 0 < δ₁ := div_pos (norm_pos_iff.mpr hB11_ne) (by positivity)
  have htend_N : Tendsto (fun n : ℕ ↦ ‖c‖ ^ n * (‖w‖ + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) hc1).mul_const (‖w‖ + 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend_N.eventually (gt_mem_nhds hδ₁_pos))
  have hiter := iterate_sl2Action_of_conj hconj
  let dk : ℕ → ℝ := fun k ↦ ‖B 1 0 * (c ^ k * w) + B 1 1‖
  have hdk_pos : ∀ k : ℕ, 0 < dk k := fun k ↦ norm_pos_iff.mpr fun hk0 ↦
    hx_orbit k (by rw [hiter k x, ← hw, scaleOnePoint_coe, hB_act, sl2Action_coe]; simp [hk0])
  let δ₂ : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin (N + 1) ↦ dk k / (2 * (‖B 1 0‖ + 1))))
  have hδ₂_pos : 0 < δ₂ := lt_min zero_lt_one
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ div_pos (hdk_pos k) (by positivity))
  obtain ⟨r₀, hr₀, hball⟩ := exists_chordalBall_subset_nhds
    ((continuous_psl2_smul h).continuousAt
      ((OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
        ⟨w, Metric.mem_ball_self hδ₂_pos, hw⟩))
  let C : ℝ := max (4 / ‖B 1 1‖ ^ 2)
    (Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 1) ↦ 4 / (dk k) ^ 2))
  refine ⟨C, lt_max_of_lt_left (div_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hB11_ne))),
    r₀, hr₀, fun y hy n ↦ ?_⟩
  obtain ⟨u, hu_ball, huy⟩ := hball hy
  have huy' : (u : OnePoint ℂ) = h • y := huy
  have hu_dist : ‖u - w‖ < δ₂ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hu_ball
  have hu_le : ‖u‖ ≤ ‖w‖ + 1 := by
    have hu1 : ‖u - w‖ < 1 := lt_of_lt_of_le hu_dist (min_le_left _ _)
    linarith [norm_add_le (u - w) w, show ‖(u - w) + w‖ = ‖u‖ by ring_nf]
  rw [hiter n y, hiter n x, ← huy', ← hw, scaleOnePoint_coe, scaleOnePoint_coe,
    hB_act, hB_act, toComplex_coe, toComplex_coe]
  by_cases hn : N ≤ n
  · have hpow_le : ‖c‖ ^ n ≤ ‖c‖ ^ N := pow_le_pow_of_le_one (norm_nonneg _) hc1.le hn
    have hden_ge : ∀ z : ℂ, ‖z‖ ≤ δ₁ → ‖B 1 1‖ / 2 ≤ ‖B 1 0 * z + B 1 1‖ := fun z hz ↦ by
      have htri := norm_sub_norm_le (B 1 1) (-(B 1 0 * z))
      rw [sub_neg_eq_add, add_comm, norm_neg] at htri
      have hmul : ‖B 1 0 * z‖ ≤ ‖B 1 1‖ / 2 := by
        calc ‖B 1 0 * z‖ = ‖B 1 0‖ * ‖z‖ := norm_mul _ _
          _ ≤ (‖B 1 0‖ + 1) * δ₁ := mul_le_mul (by linarith) hz (norm_nonneg _) (by positivity)
          _ = ‖B 1 1‖ / 2 := by dsimp [δ₁]; field_simp
      linarith
    have hcu : ‖c ^ n * u‖ ≤ δ₁ := by
      rw [norm_mul, norm_pow]
      exact (mul_le_mul hpow_le hu_le (norm_nonneg _) (by positivity)).trans (hN N le_rfl).le
    have hcw : ‖c ^ n * w‖ ≤ δ₁ := by
      rw [norm_mul, norm_pow]
      exact (mul_le_mul hpow_le (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
        (by positivity)).trans (hN N le_rfl).le
    refine (norm_toComplex_sl2Action_sub_le B (half_pos (norm_pos_iff.mpr hB11_ne))
      (hden_ge _ hcu) (hden_ge _ hcw)).trans ?_
    rw [← mul_sub, norm_mul, norm_pow, show 1 / (‖B 1 1‖ / 2) ^ 2 = 4 / ‖B 1 1‖ ^ 2 by ring,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (norm_nonneg _)
  · push Not at hn
    let k : Fin (N + 1) := ⟨n, Nat.lt_succ_of_lt hn⟩
    have hδ₂_le : δ₂ ≤ dk k / (2 * (‖B 1 0‖ + 1)) :=
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k))
    have hdiff_le : ‖B 1 0 * (c ^ n * u - c ^ n * w)‖ ≤ dk n / 2 := by
      calc ‖B 1 0 * (c ^ n * u - c ^ n * w)‖
          = ‖B 1 0‖ * (‖c‖ ^ n * ‖u - w‖) := by rw [← mul_sub, norm_mul, norm_mul, norm_pow]
        _ ≤ (‖B 1 0‖ + 1) * (1 * δ₂) := mul_le_mul (by linarith)
            (mul_le_mul (pow_le_one₀ (norm_nonneg _) hc1.le) hu_dist.le (norm_nonneg _) zero_le_one)
            (by positivity) (by positivity)
        _ ≤ (‖B 1 0‖ + 1) * (dk k / (2 * (‖B 1 0‖ + 1))) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hδ₂_le (by positivity)
        _ = dk n / 2 := by dsimp [k]; field_simp
    have hdu : dk n / 2 ≤ ‖B 1 0 * (c ^ n * u) + B 1 1‖ := by
      have htri := norm_sub_norm_le (B 1 0 * (c ^ n * w) + B 1 1)
        (-(B 1 0 * (c ^ n * u - c ^ n * w)))
      rw [show (B 1 0 * (c ^ n * w) + B 1 1) - (-(B 1 0 * (c ^ n * u - c ^ n * w))) =
        B 1 0 * (c ^ n * u) + B 1 1 by ring, norm_neg] at htri; linarith
    refine (norm_toComplex_sl2Action_sub_le B (half_pos (hdk_pos n)) hdu
      (half_le_self (hdk_pos n).le)).trans ?_
    rw [← mul_sub, norm_mul, norm_pow, show 1 / (dk n / 2) ^ 2 = 4 / (dk k) ^ 2 by dsimp [k]; ring,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((Finset.le_sup' (fun j : Fin (N + 1) ↦ 4 / (dk j) ^ 2) (Finset.mem_univ k)).trans
        (le_max_right _ _)) (by positivity)) (norm_nonneg _)

/-- **Pole counterexample for Euclidean Lemma 3.5**: For `f(z) = 2z` (`p = ∞`, `q = 0`, `x = 1`,
`c = 1 / 2`), the Euclidean modulus bound fails when `p ≠ ∞` is dropped. -/
theorem not_norm_iterate_sub_le_mul_pow_at_infty :
    ∃ (A : SL(2, ℂ)) (h : PSL(2, ℂ)) (c : ℂ) (p q x : OnePoint ℂ),
      IsHyperbolicTrace A ∧ 0 < ‖c‖ ∧ ‖c‖ < 1 ∧
      p = ∞ ∧ q = ((0 : ℂ) : OnePoint ℂ) ∧ p = h⁻¹ • ((0 : ℂ) : OnePoint ℂ) ∧ q = h⁻¹ • ∞ ∧
      (∀ z : OnePoint ℂ, sl2Action A z = h⁻¹ • scaleOnePoint c (h • z)) ∧
      x ∈ attractingBasin (sl2Action A) p ∧ x ≠ q ∧ (∀ n, (sl2Action A)^[n] x ≠ ∞) ∧
      ¬ (∃ C > 0, ∃ r₀ > 0, ∀ y ∈ chordalBall x r₀, ∀ n : ℕ,
        ‖toComplex ((sl2Action A)^[n] y) - toComplex ((sl2Action A)^[n] x)‖ ≤
          C * ‖c‖ ^ n * ‖toComplex (h • y) - toComplex (h • x)‖) := by
  have hs_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let A : SL(2, ℂ) := sl2Diagonal hs_ne
  let h : PSL(2, ℂ) := (weylMat : PSL(2, ℂ)); let c : ℂ := 1 / 2
  have htr : IsHyperbolicTrace A := isHyperbolicTrace_of_trace_three_div_sqrt_two (by
    rw [Matrix.trace_fin_two]; change (Real.sqrt 2 : ℂ) + (Real.sqrt 2 : ℂ)⁻¹ = _; norm_cast
    have hsq := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; linarith)
  have hWi_act : ∀ z : OnePoint ℂ, h⁻¹ • z = sl2Action weylInvMat z := fun z ↦ by
    rw [sl2Action_def, show (weylInvMat : PSL(2, ℂ)) = h⁻¹ by rw [← weylMat_inv]; rfl]
  have hp_eq : h⁻¹ • ((0 : ℂ) : OnePoint ℂ) = ∞ := by rw [hWi_act, sl2Action_weylInvMat_zero]
  have hq_eq : h⁻¹ • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [hWi_act, sl2Action_weylInvMat_infty]
  have hc_sq : (Real.sqrt 2 : ℂ) ^ 2 = c⁻¹ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num [c]
  have hA_coe : ∀ w : ℂ, sl2Action A (w : OnePoint ℂ) = ((2 * w : ℂ) : OnePoint ℂ) := fun w ↦ by
    rw [sl2Action_sl2Diagonal, hc_sq, scaleOnePoint_coe]; norm_num [c]
  have hconj : ∀ z : OnePoint ℂ, sl2Action A z = h⁻¹ • scaleOnePoint c (h • z) := fun z ↦ by
    rw [sl2Action_sl2Diagonal, hc_sq, ← inv_smul_smul h (scaleOnePoint c⁻¹ z),
      show h • scaleOnePoint c⁻¹ z = sl2Action weylMat (scaleOnePoint c⁻¹ z) from rfl,
      sl2Action_weylMat_scale_inv (by norm_num [c])]
    rfl
  have hA_iter : ∀ (n : ℕ) (w : ℂ),
      (sl2Action A)^[n] (w : OnePoint ℂ) = (((2 : ℂ) ^ n * w : ℂ) : OnePoint ℂ) := fun n w ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, hA_coe]; ring_nf
  refine ⟨A, h, c, ∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), htr, by norm_num [c],
    by norm_num [c], rfl, rfl, hp_eq.symm, hq_eq.symm, hconj, ?_, by simp,
    fun n ↦ by simp [hA_iter], ?_⟩
  · rw [← hp_eq, attractingBasin_of_scale_conj (by norm_num [c]) hconj, hq_eq]; simp
  · rintro ⟨C, hC, r₀, hr₀, hbound⟩
    let δ : ℝ := min (r₀ / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    let y : ℂ := 1 + (δ : ℂ)
    have hy0 : y ≠ 0 := fun hyz ↦ by
      have := congr_arg Complex.re hyz
      simp only [y, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at this
      linarith
    have hy_ball : (y : OnePoint ℂ) ∈ chordalBall ((1 : ℂ) : OnePoint ℂ) r₀ :=
      (chordalDist_coe_le_norm_sub _ _).trans_lt (by
        rw [show ‖y - 1‖ = δ by dsimp [y]; simp [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀))
    have h4 : ∀ n : ℕ, (4 : ℝ) ^ n ≤ C := fun n ↦ by
      have hn := hbound (y : OnePoint ℂ) hy_ball n
      rw [hA_iter n y, hA_iter n 1,
        show h • (y : OnePoint ℂ) = ((-1 / y : ℂ) : OnePoint ℂ) from sl2Action_weylMat_coe_ne hy0,
        show h • ((1 : ℂ) : OnePoint ℂ) = ((-1 / 1 : ℂ) : OnePoint ℂ) from
          sl2Action_weylMat_coe_ne one_ne_zero] at hn
      simp only [toComplex_coe, div_one] at hn
      have h_lhs : ‖(2 : ℂ) ^ n * y - (2 : ℂ) ^ n * 1‖ = (2 : ℝ) ^ n * δ := by
        rw [show (2 : ℂ) ^ n * y - (2 : ℂ) ^ n * 1 = (2 : ℂ) ^ n * (δ : ℂ) by dsimp [y]; ring,
          norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      have h_rhs : ‖(-1 / y : ℂ) - (-1)‖ = δ / (1 + δ) := by
        have hy_eq : (-1 / y : ℂ) - (-1) = (δ : ℂ) / (y : ℂ) := by field_simp [hy0]; dsimp [y]; ring
        rw [hy_eq, show (y : ℂ) = ((1 + δ : ℝ) : ℂ) by dsimp [y]; push_cast; ring, norm_div,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le,
          Real.norm_of_nonneg (by positivity)]
      rw [h_lhs, h_rhs, show ‖c‖ = (1 / 2 : ℝ) by dsimp [c]; norm_num] at hn
      have hle_c : (2 : ℝ) ^ n * δ ≤ C * (1 / 2 : ℝ) ^ n * δ :=
        hn.trans (mul_le_mul_of_nonneg_left (div_le_self hδ_pos.le (by linarith)) (by positivity))
      have hp : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      have h4' : (4 : ℝ) ^ n * δ ≤ C * δ := by
        calc (4 : ℝ) ^ n * δ = (2 : ℝ) ^ n * ((2 : ℝ) ^ n * δ) := by
              rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
          _ ≤ (2 : ℝ) ^ n * (C * (1 / 2 : ℝ) ^ n * δ) :=
              mul_le_mul_of_nonneg_left hle_c (by positivity)
          _ = ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * (C * δ) := by ring
          _ = C * δ := by rw [hp, one_mul]
      exact le_of_mul_le_mul_right h4' hδ_pos
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 4); linarith [h4 n]

/-! ### Theorem 1.1 -/

section TheoremMain1

open scoped Papers.arxiv_2603_03794.Chordal

/-- **Theorem 1.1**: Any dynamically loxodromic `A : SL(2, ℂ)` has unique
attracting and repelling fixed points `p ≠ q` with `attractingBasin (sl2Action A) p = {q}ᶜ`.
At every `x ∈ attractingBasin (sl2Action A) p`, the iterates `(sl2Action A)^[n]` converge
uniformly to `p` on a compact neighborhood `K ∈ 𝓝 x`, form an `IsEquiBaireOne` family on `K`,
are `EquicontinuousAt` `x`, and satisfy `oscSup (sl2Action A) x r ≤ C'' * r` tending to `0` as
`r → 0⁺`, yielding an explicit `δ`-witness. -/
theorem theorem_main1 {A : SL(2, ℂ)} (hA : IsDynamicallyLoxodromic A) :
    ∃ p q : OnePoint ℂ, p ≠ q ∧ sl2Action A p = p ∧ sl2Action A q = q ∧
      attractingBasin (sl2Action A) p = {q}ᶜ ∧
      ∀ x ∈ attractingBasin (sl2Action A) p,
        (∃ K : Set (OnePoint ℂ), IsCompact K ∧ K ∈ 𝓝 x ∧ q ∉ K ∧
          TendstoUniformlyOnChordal (fun n ↦ (sl2Action A)^[n]) (fun _ ↦ p) K ∧
          IsEquiBaireOne (fun (n : ℕ) (y : K) ↦ (sl2Action A)^[n] y)) ∧
        EquicontinuousAt (fun (n : ℕ) (y : OnePoint ℂ) ↦ (sl2Action A)^[n] y) x ∧
        (∀ r > 0, 0 ≤ oscSup (sl2Action A) x r ∧ oscSup (sl2Action A) x r ≤ 1) ∧
        Tendsto (oscSup (sl2Action A) x) (𝓝[>] 0) (𝓝 0) ∧
        (∃ C'' > 0, ∀ r > 0, oscSup (sl2Action A) x r ≤ C'' * r) ∧
        (∀ ε > 0, ∃ δ > 0, oscSup (sl2Action A) x δ < ε ∧
          ∀ y : OnePoint ℂ, chordalDist y x < δ →
            ∀ n : ℕ, chordalDist ((sl2Action A)^[n] y) ((sl2Action A)^[n] x) < ε) := by
  obtain ⟨_, _, p, q, _, _, _, _, hpq, _, _, hfp_p, hfp_q, _, hbasin, _⟩ :=
    lemma_3_1_loxodromic hA
  refine ⟨p, q, hpq, hfp_p, hfp_q, hbasin, fun x hx ↦
    ⟨isEquiBaireOne_iterates_on_nhds hA hbasin hx,
     equicontinuousAt_iterates hA hbasin hx,
     fun _ hr ↦ (lemma_3_4_i (sl2Action A) x hr).2.2,
     tendsto_oscSup_nhdsGT_zero hA hbasin hx,
     oscSup_le_mul hA hbasin hx,
     fun _ hε ↦ exists_delta_oscSup_lt hA hbasin hx hε⟩⟩

end TheoremMain1

end

end Papers.arxiv_2603_03794
