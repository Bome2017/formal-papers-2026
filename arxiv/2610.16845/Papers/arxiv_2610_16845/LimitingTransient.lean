module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.LimitingApproximation
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Unscaled Uniform Approximation and Transient Limits

Uniform `O(b)` approximation with the common-coordinate transient, vanishing-rate limits, and
positive-rate vanishing-time transient limits for the unscaled deterministic second-moment
recurrence of `arXiv:2610.16845v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16845.unscaledCommonFactor` / `unscaledRareApprox`: common-coordinate
  contraction factor `A(α) = (1 - α / 4)²` and approximated unscaled rare-coordinate recurrence
  `\widetilde H_k`.
* `Papers.arxiv_2610_16845.uniform_approx_unscaled`: uniform `O(b)` approximation with the
  common-coordinate transient on `α ∈ [0, c_U(b)]`, `k b ≤ T₁`.
* `Papers.arxiv_2610_16845.tendsto_deterministicRareRisk_unscaled_vanishing_rate` /
  `tendsto_deterministicRareRisk_unscaled_vanishing_rate_atTop`: vanishing-rate transient limits
  `(s / 8) exp(-ℓ / 2) + r / 2` and `r / 2`.
* `Papers.arxiv_2610_16845.tendsto_deterministicRareRisk_unscaled_vanishing_time_fixed` /
  `tendsto_deterministicRareRisk_unscaled_vanishing_time_atTop`: fixed-step and diverging-step
  vanishing-time transient limits for positive learning rates `α₀ ∈ (0, 2]`.

## Source correspondence

* Appendix B (`sec:oracle-limit-proofs`), Subsection B.3 (`main.tex` lines 1207–1286), including
  `eq:limit-u-uniform` (line 1256), Eq. (16) (line 1273), and the vanishing-time remark
  (lines 1280–1285) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open Filter Finset
open scoped Topology

/-! ### Appendix B.3: Unscaled Uniform Approximation (`eq:limit-u-uniform`) -/

/-- Common-coordinate contraction factor `A(α) = (1 - α / 4)²` under unscaled SGD. -/
noncomputable def unscaledCommonFactor (α : ℝ) : ℝ :=
  (1 - α / 4) ^ 2

lemma unscaledCommonFactor_def (α : ℝ) : unscaledCommonFactor α = (1 - α / 4) ^ 2 := by rfl

lemma unscaledCommonFactor_nonneg (α : ℝ) : 0 ≤ unscaledCommonFactor α := sq_nonneg _

lemma unscaledCommonFactor_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα8 : α ≤ 8) :
    unscaledCommonFactor α ≤ 1 := by
  rw [unscaledCommonFactor_def, sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith

/-- Approximated unscaled rare-coordinate recurrence `\widetilde H_k` replacing `G_j` by
`g(α)`. -/
noncomputable def unscaledRareApprox (q ν r α : ℝ) : ℕ → ℝ
  | 0 => r
  | j + 1 =>
      rareDiagMultiplier (rareVar q) α * unscaledRareApprox q ν r α j +
        rareVar q * α ^ 2 * (ν + unscaledCommonNoise ν α)

@[simp] lemma unscaledRareApprox_zero (q ν r α : ℝ) : unscaledRareApprox q ν r α 0 = r := by rfl

lemma unscaledRareApprox_succ (q ν r α : ℝ) (j : ℕ) :
    unscaledRareApprox q ν r α (j + 1) =
      rareDiagMultiplier (rareVar q) α * unscaledRareApprox q ν r α j +
        rareVar q * α ^ 2 * (ν + unscaledCommonNoise ν α) := by rfl

lemma rareDiagMultiplier_le_one_of_le_cutoff {b α : ℝ} (hb0 : 0 ≤ b) (hb3 : b < 1 / 3)
    (hα0 : 0 ≤ α) (hαU : α ≤ unscaledRateCutoff b) :
    rareDiagMultiplier b α ≤ 1 := by
  rw [unscaledRateCutoff_def] at hαU; rw [rareDiagMultiplier_def]
  have hc : 0 < 1 - 3 * b := by linarith
  have h1 : (1 - 3 * b) * α ≤ 2 := by linarith only [(le_div_iff₀ hc).mp hαU]
  linarith only [mul_nonneg (mul_nonneg hb0 hα0) (sub_nonneg.mpr h1)]

private lemma rareDiagMultiplier_le_exp_three {b α : ℝ} (hb0 : 0 ≤ b) (hα0 : 0 ≤ α)
    (hα3 : α ≤ 3) : rareDiagMultiplier b α ≤ Real.exp (3 * b) := by
  rw [rareDiagMultiplier_def]
  have h1 : -(α * (2 - α + 3 * b * α)) ≤ 3 := by nlinarith [mul_nonneg hb0 (sq_nonneg α)]
  exact (by linarith only [mul_le_mul_of_nonneg_left h1 hb0] :
    1 - b * α * (2 - α + 3 * b * α) ≤ 1 + 3 * b).trans
    (by linarith only [Real.add_one_le_exp (3 * b)])

private lemma rareDiagMultiplier_ge_one_sub_four {b α : ℝ} (hb0 : 0 ≤ b) (hb9 : b ≤ 1 / 9)
    (hα0 : 0 ≤ α) (hα3 : α ≤ 3) : 1 - 4 * b ≤ rareDiagMultiplier b α := by
  rw [rareDiagMultiplier_def]
  have hα2 : α * (2 - α) ≤ 1 := by nlinarith [sq_nonneg (α - 1)]
  have hbα : 3 * b * α ^ 2 ≤ 3 :=
    (mul_le_mul (by linarith : 3 * b ≤ 1 / 3) (by nlinarith : α ^ 2 ≤ 9) (sq_nonneg α)
      (by norm_num)).trans_eq (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left (by linarith only [hα2, hbα] :
    α * (2 - α + 3 * b * α) ≤ 4) hb0]

private noncomputable def uG (q ν s r α : ℝ) (k : ℕ) : ℝ :=
  (rescaledMomentPair .unscaled q ν s r α k).1

private noncomputable def uH (q ν s r α : ℝ) (k : ℕ) : ℝ :=
  (rescaledMomentPair .unscaled q ν s r α k).2

private lemma sq_eq_sixteen_mul (α : ℝ) (hα : α ≠ 8) :
    α ^ 2 = 16 * (α / (8 - α)) * (1 - unscaledCommonFactor α) := by
  rw [unscaledCommonFactor_def]; field_simp [sub_ne_zero.mpr hα.symm]; ring

private lemma uG_err_succ (q ν s r α : ℝ) (hα : α ≠ 8) (j : ℕ) :
    uG q ν s r α (j + 1) - unscaledCommonFactor α ^ (j + 1) * (s / 4) -
        (1 - unscaledCommonFactor α ^ (j + 1)) * unscaledCommonNoise ν α =
      unscaledCommonFactor α * (uG q ν s r α j - unscaledCommonFactor α ^ j * (s / 4) -
          (1 - unscaledCommonFactor α ^ j) * unscaledCommonNoise ν α) +
        (1 - unscaledCommonFactor α) * (rareVar q * (α / (8 - α))) * uH q ν s r α j := by
  simp only [uG, uH, rescaledMomentPair_succ, commonStep_unscaled,
    unscaledCommonFactor_def, unscaledCommonNoise_def]
  field_simp [sub_ne_zero.mpr hα.symm]; ring

private lemma unscaled_moment_bounds_gen {q ν s r α κ : ℝ}
    (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hα0 : 0 ≤ α) (hα3 : α ≤ 3) (hκ0 : 0 ≤ κ)
    (hD_le : rareDiagMultiplier (rareVar q) α ≤ Real.exp (κ * rareVar q)) (k : ℕ)
    (hsmall : Real.exp (κ * ((k : ℝ) * rareVar q)) * ((k : ℝ) * rareVar q) *
        α ^ 2 * (rareVar q * (α / (8 - α))) ≤ 1 / 2) :
    let T := (k : ℝ) * rareVar q
    let g := unscaledCommonNoise ν α
    let c := rareVar q * (α / (8 - α))
    let B := Real.exp (κ * T) * (r + T * α ^ 2 * (s / 4 + g + ν)) /
      (1 - Real.exp (κ * T) * T * α ^ 2 * c)
    1 / 2 ≤ 1 - Real.exp (κ * T) * T * α ^ 2 * c ∧ 0 ≤ B ∧ (∀ j ≤ k, uH q ν s r α j ≤ B) ∧
      (∀ j ≤ k, 0 ≤ uG q ν s r α j - unscaledCommonFactor α ^ j * (s / 4) -
            (1 - unscaledCommonFactor α ^ j) * g ∧
          uG q ν s r α j - unscaledCommonFactor α ^ j * (s / 4) -
            (1 - unscaledCommonFactor α ^ j) * g ≤ c * B) := by
  intro T g c B
  have hq1 : q ≤ 1 := by linarith
  have hb0 := rareVar_nonneg hq0 hq1; have hh0 : 0 ≤ α / (8 - α) := div_nonneg hα0 (by linarith)
  have hg0 := (unscaledCommonNoise_bounds hν hα0 hα3).1; have hc0 := mul_nonneg hb0 hh0
  have hA0 := unscaledCommonFactor_nonneg α
  have hA1 := unscaledCommonFactor_le_one hα0 (by linarith)
  have hden : 1 / 2 ≤ 1 - Real.exp (κ * T) * T * α ^ 2 * c := by
    dsimp [T, c]; linarith only [hsmall]
  have hT0 := mul_nonneg (Nat.cast_nonneg k) hb0
  have hB0 : 0 ≤ B := div_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (by linarith)
  let M_H := (Finset.range (k + 1)).sup' ⟨0, mem_range.mpr (Nat.zero_lt_succ k)⟩ (uH q ν s r α)
  have hM_mem : ∀ j ≤ k, uH q ν s r α j ≤ M_H :=
    fun j hj ↦ le_sup' (uH q ν s r α) (mem_range.mpr (Nat.lt_succ_of_le hj))
  have hM0 :=
    (rescaledMomentPair_nonneg .unscaled hq0 hq1 hν hs hr α 0).2.trans (hM_mem 0 (Nat.zero_le k))
  let E : ℕ → ℝ := fun j ↦
    uG q ν s r α j - unscaledCommonFactor α ^ j * (s / 4) - (1 - unscaledCommonFactor α ^ j) * g
  have hG_ind : ∀ j ≤ k, 0 ≤ E j ∧ E j ≤ (1 - unscaledCommonFactor α ^ j) * (c * M_H) := by
    intro j hj; induction j with
    | zero => simp [E, uG, rescaledMomentPair_zero]
    | succ j ih =>
        obtain ⟨ih0, ih1⟩ := ih (Nat.le_of_succ_le hj)
        have hHj0 := (rescaledMomentPair_nonneg .unscaled hq0 hq1 hν hs hr α j).2
        have h1A : 0 ≤ 1 - unscaledCommonFactor α := sub_nonneg.mpr hA1
        dsimp only [E] at ih0 ih1 ⊢; rw [uG_err_succ q ν s r α (by linarith) j]
        refine ⟨add_nonneg (mul_nonneg hA0 ih0) (mul_nonneg (mul_nonneg h1A hc0) hHj0), ?_⟩
        linarith only [mul_le_mul_of_nonneg_left ih1 hA0,
          mul_le_mul_of_nonneg_left (hM_mem j (Nat.le_of_succ_le hj)) (mul_nonneg h1A hc0),
          show unscaledCommonFactor α * ((1 - unscaledCommonFactor α ^ j) * (c * M_H)) +
            (1 - unscaledCommonFactor α) * c * M_H =
            (1 - unscaledCommonFactor α ^ (j + 1)) * (c * M_H) by rw [pow_succ']; ring]
  have hG_bd : ∀ j ≤ k, uG q ν s r α j ≤ s / 4 + g + c * M_H := fun j hj ↦ by
    have hEj := (hG_ind j hj).2; dsimp only [E] at hEj
    have h1Aj : 1 - unscaledCommonFactor α ^ j ≤ 1 := by linarith only [pow_nonneg hA0 j]
    linarith only [hEj, mul_le_of_le_one_left (by linarith : 0 ≤ s / 4)
      (pow_le_one₀ hA0 hA1 : unscaledCommonFactor α ^ j ≤ 1),
      mul_le_of_le_one_left hg0 h1Aj, mul_le_of_le_one_left (mul_nonneg hc0 hM0) h1Aj]
  let K_H := α ^ 2 * (s / 4 + g + ν + c * M_H); have hKH0 : 0 ≤ K_H := by positivity
  let e : ℕ → ℝ := fun m ↦ Real.exp (κ * ((m : ℝ) * rareVar q))
  have hH_ind : ∀ j ≤ k, uH q ν s r α j ≤ e j * (r + ((j : ℝ) * rareVar q) * K_H) := by
    intro j hj; induction j with
    | zero => simp [uH, rescaledMomentPair_zero, e]
    | succ j ih =>
        have hjle := Nat.le_of_succ_le hj
        have hstep : uH q ν s r α (j + 1) ≤
            Real.exp (κ * rareVar q) * uH q ν s r α j + rareVar q * K_H := by
          have hD := mul_le_mul_of_nonneg_right hD_le
            (rescaledMomentPair_nonneg .unscaled hq0 hq1 hν hs hr α j).2
          have hG := mul_le_mul_of_nonneg_left (by linarith only [hG_bd j hjle] :
            uG q ν s r α j + ν ≤ s / 4 + g + ν + c * M_H) (mul_nonneg hb0 (sq_nonneg α))
          simp only [uH, uG, rescaledMomentPair_succ, K_H] at hD hG ⊢; linarith only [hD, hG]
        have heq : Real.exp (κ * rareVar q) * e j = e (j + 1) := by
          dsimp [e]; rw [← Real.exp_add]; congr 1; push_cast; ring
        have h1e : 1 ≤ e (j + 1) := Real.one_le_exp_iff.mpr (by positivity)
        calc uH q ν s r α (j + 1) ≤ Real.exp (κ * rareVar q) * uH q ν s r α j + rareVar q * K_H :=
              hstep
          _ ≤ Real.exp (κ * rareVar q) * (e j * (r + ((j : ℝ) * rareVar q) * K_H)) +
                rareVar q * K_H * e (j + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left (ih hjle) (Real.exp_pos _).le)
                (le_mul_of_one_le_right (mul_nonneg hb0 hKH0) h1e)
          _ = e (j + 1) * (r + (((j + 1 : ℕ) : ℝ) * rareVar q) * K_H) := by
              rw [← mul_assoc, heq]; push_cast; ring
  have hMH_B : M_H ≤ B := (le_div_iff₀ (by linarith only [hden])).mpr (by
    have hMH_le : M_H ≤ Real.exp (κ * T) * (r + T * K_H) := sup'_le _ _ fun j hj ↦ by
      have hjk := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hjT := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hb0
      exact (hH_ind j hjk).trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hjT
        hκ0)) (by linarith only [mul_le_mul_of_nonneg_right hjT hKH0])
        (by positivity) (Real.exp_pos _).le)
    linarith only [hMH_le, show Real.exp (κ * T) * (r + T * K_H) = Real.exp (κ * T) *
      (r + T * α ^ 2 * (s / 4 + g + ν)) + Real.exp (κ * T) * T * α ^ 2 * c * M_H by
        dsimp [K_H]; ring])
  refine ⟨hden, hB0, fun j hj ↦ (hM_mem j hj).trans hMH_B, fun j hj ↦ ⟨(hG_ind j hj).1, ?_⟩⟩
  exact (hG_ind j hj).2.trans ((mul_le_of_le_one_left (mul_nonneg hc0 hM0)
    (by linarith [pow_nonneg hA0 j])).trans (mul_le_mul_of_nonneg_left hMH_B hc0))

lemma unscaled_moment_bounds {q ν s r α T₁ : ℝ}
    (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2) (hb9 : rareVar q ≤ 1 / 9) (hν : 0 ≤ ν) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hα0 : 0 ≤ α) (hαU : α ≤ unscaledRateCutoff (rareVar q))
    {k : ℕ} (hkT : (k : ℝ) * rareVar q ≤ T₁) (hsmall : 27 * T₁ * rareVar q ≤ 5 / 2) :
    let T := (k : ℝ) * rareVar q; let g := unscaledCommonNoise ν α
    let c := rareVar q * (α / (8 - α))
    let B := (r + T * α ^ 2 * (s / 4 + g + ν)) / (1 - T * α ^ 2 * c)
    1 / 2 ≤ 1 - T * α ^ 2 * c ∧ 0 ≤ B ∧ B ≤ 2 * (r + 9 * T₁ * (s / 4 + 8 * ν / 5)) ∧
      (∀ j ≤ k, (rescaledMomentPair .unscaled q ν s r α j).2 ≤ B) ∧
      (∀ j ≤ k, 0 ≤ (rescaledMomentPair .unscaled q ν s r α j).1 -
            unscaledCommonFactor α ^ j * (s / 4) - (1 - unscaledCommonFactor α ^ j) * g ∧
          (rescaledMomentPair .unscaled q ν s r α j).1 - unscaledCommonFactor α ^ j * (s / 4) -
            (1 - unscaledCommonFactor α ^ j) * g ≤ c * B) := by
  have hb0 := rareVar_nonneg hq0 (by linarith)
  have hT0 : 0 ≤ T₁ := (mul_nonneg (Nat.cast_nonneg k) hb0).trans hkT
  have hα3 : α ≤ 3 := hαU.trans (unscaledRateCutoff_le_three hb9)
  have hD : rareDiagMultiplier (rareVar q) α ≤ Real.exp (0 * rareVar q) := by
    simpa using rareDiagMultiplier_le_one_of_le_cutoff hb0
      (lt_of_le_of_lt hb9 (by norm_num)) hα0 hαU
  have hh3 : α / (8 - α) ≤ 3 / 5 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hT1 := mul_le_mul hkT (by nlinarith only [hα0, hα3] : α ^ 2 ≤ 9) (sq_nonneg α) hT0
  have hsmall0 : Real.exp (0 * ((k : ℝ) * rareVar q)) * ((k : ℝ) * rareVar q) *
      α ^ 2 * (rareVar q * (α / (8 - α))) ≤ 1 / 2 := by
    simp only [zero_mul, Real.exp_zero, one_mul]
    have h2 := mul_le_mul hT1 (by linarith only [mul_le_mul_of_nonneg_left hh3 hb0] :
      rareVar q * (α / (8 - α)) ≤ 3 * rareVar q / 5)
      (mul_nonneg hb0 (div_nonneg hα0 (by linarith))) (by positivity)
    linarith only [h2, hsmall]
  obtain ⟨hden, hB0, hH, hG⟩ :=
    unscaled_moment_bounds_gen hq0 hq2 hν hs hr hα0 hα3 le_rfl hD k hsmall0
  simp only [zero_mul, Real.exp_zero, one_mul] at hden hB0 hH hG
  refine ⟨hden, hB0, ?_, hH, hG⟩
  obtain ⟨hg0, hg3⟩ := unscaledCommonNoise_bounds hν hα0 hα3
  have hnum_le : r + (k : ℝ) * rareVar q * α ^ 2 * (s / 4 + unscaledCommonNoise ν α + ν) ≤
      r + 9 * T₁ * (s / 4 + 8 * ν / 5) := by
    have hnu : s / 4 + unscaledCommonNoise ν α + ν ≤ s / 4 + 8 * ν / 5 := by linarith only [hg3]
    linarith only [mul_le_mul hT1 hnu (by linarith only [hs, hg0, hν]) (by positivity)]
  have hdiv : (r + (k : ℝ) * rareVar q * α ^ 2 * (s / 4 + unscaledCommonNoise ν α + ν)) /
      (1 - (k : ℝ) * rareVar q * α ^ 2 * (rareVar q * (α / (8 - α)))) ≤
      (r + 9 * T₁ * (s / 4 + 8 * ν / 5)) / (1 / 2) :=
    div_le_div₀ (by positivity) hnum_le (by norm_num) hden
  linarith only [hdiv]

lemma abs_unscaled_rare_sub_approx_le {q ν s r α T₁ : ℝ}
    (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2) (hb9 : rareVar q ≤ 1 / 9) (hν : 0 ≤ ν) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hα0 : 0 ≤ α) (hαU : α ≤ unscaledRateCutoff (rareVar q))
    {k : ℕ} (hkT : (k : ℝ) * rareVar q ≤ T₁) (hsmall : 27 * T₁ * rareVar q ≤ 5 / 2) :
    |(rescaledMomentPair .unscaled q ν s r α k).2 - unscaledRareApprox q ν r α k| ≤
      rareVar q * (16 * (3 / 5) * (s / 4 + 3 * ν / 5) +
        T₁ * 9 * (3 / 5) * (2 * (r + 9 * T₁ * (s / 4 + 8 * ν / 5)))) := by
  change |uH q ν s r α k - unscaledRareApprox q ν r α k| ≤ _
  have hb0 := rareVar_nonneg hq0 (by linarith)
  have hT0 := (mul_nonneg (Nat.cast_nonneg k) hb0).trans hkT
  have hD0 := rareDiagMultiplier_nonneg hb0 (rareVar_le_quarter q) α
  have hD1 :=
    rareDiagMultiplier_le_one_of_le_cutoff hb0 (lt_of_le_of_lt hb9 (by norm_num)) hα0 hαU
  have hα3 := hαU.trans (unscaledRateCutoff_le_three hb9)
  have hh0 : 0 ≤ α / (8 - α) := div_nonneg hα0 (by linarith)
  have hh3 : α / (8 - α) ≤ 3 / 5 := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨hg0, hg3⟩ := unscaledCommonNoise_bounds hν hα0 hα3
  have hA0 := unscaledCommonFactor_nonneg α
  obtain ⟨_, hB0, hBmax, _, hG⟩ := unscaled_moment_bounds hq0 hq2 hb9 hν hs hr hα0 hαU hkT hsmall
  let g := unscaledCommonNoise ν α; let A := unscaledCommonFactor α; let b := rareVar q
  let B := (r + (k : ℝ) * b * α ^ 2 * (s / 4 + g + ν)) /
    (1 - (k : ℝ) * b * α ^ 2 * (b * (α / (8 - α))))
  have hind : ∀ j ≤ k, |uH q ν s r α j - unscaledRareApprox q ν r α j| ≤
      b * α ^ 2 * ∑ m ∈ range j, |uG q ν s r α m - g| := by
    intro j hj; induction j with
    | zero => simp [uH, rescaledMomentPair_zero]
    | succ j ih =>
        rw [show uH q ν s r α (j + 1) - unscaledRareApprox q ν r α (j + 1) =
            rareDiagMultiplier b α * (uH q ν s r α j - unscaledRareApprox q ν r α j) +
              b * α ^ 2 * (uG q ν s r α j - g) by
            simp only [uH, uG, rescaledMomentPair_succ, unscaledRareApprox_succ, b, g]; ring,
          sum_range_succ, mul_add]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg hD0]
          exact (mul_le_of_le_one_left (abs_nonneg _) hD1).trans (ih (Nat.le_of_succ_le hj))
        · rw [abs_mul, abs_of_nonneg (mul_nonneg hb0 (sq_nonneg α))]
  have hGm : ∀ m ∈ range k, |uG q ν s r α m - g| ≤ A ^ m * (s / 4 + 3 * ν / 5) +
      b * (α / (8 - α)) * B := by
    intro m hm; obtain ⟨hΔ0, _⟩ := hG m (mem_range.mp hm).le
    rw [show uG q ν s r α m - g = A ^ m * (s / 4 - g) +
        ((rescaledMomentPair .unscaled q ν s r α m).1 - A ^ m * (s / 4) - (1 - A ^ m) * g) by
      simp only [uG, A, g]; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ (by rwa [abs_of_nonneg hΔ0]))
    rw [abs_mul, abs_of_nonneg (pow_nonneg hA0 m)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (pow_nonneg hA0 m)
  have hsum : ∑ m ∈ range k, |uG q ν s r α m - g| ≤
      (s / 4 + 3 * ν / 5) * ∑ m ∈ range k, A ^ m + (k : ℝ) * (b * (α / (8 - α)) * B) :=
    (sum_le_sum hGm).trans_eq
      (by rw [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]; ring)
  have hgeom : α ^ 2 * ∑ m ∈ range k, A ^ m ≤ 16 * (3 / 5) := by
    rw [sq_eq_sixteen_mul α (by linarith), show 16 * (α / (8 - α)) * (1 - A) *
        ∑ m ∈ range k, A ^ m = 16 * (α / (8 - α)) * (1 - A ^ k) by
      linear_combination 16 * (α / (8 - α)) * geom_sum_mul_neg A k]
    exact ((mul_le_mul_of_nonneg_left (by linarith only [pow_nonneg hA0 k] : 1 - A ^ k ≤ 1)
      (mul_nonneg (by norm_num) hh0)).trans_eq (mul_one _)).trans (by linarith only [hh3])
  have h12 : α ^ 2 * ((s / 4 + 3 * ν / 5) * ∑ m ∈ range k, A ^ m +
      (k : ℝ) * (b * (α / (8 - α)) * B)) ≤ 16 * (3 / 5) * (s / 4 + 3 * ν / 5) +
      T₁ * 9 * (3 / 5) * (2 * (r + 9 * T₁ * (s / 4 + 8 * ν / 5))) := by
    have h1 := mul_le_mul_of_nonneg_right hgeom (by positivity : 0 ≤ s / 4 + 3 * ν / 5)
    have h2 : (k : ℝ) * b * α ^ 2 * (α / (8 - α)) * B ≤
        T₁ * 9 * (3 / 5) * (2 * (r + 9 * T₁ * (s / 4 + 8 * ν / 5))) :=
      mul_le_mul (mul_le_mul (mul_le_mul hkT (by nlinarith only [hα0, hα3] : α ^ 2 ≤ 9)
        (sq_nonneg α) hT0) hh3 hh0 (by positivity)) hBmax hB0 (by positivity)
    have halg : α ^ 2 * ((s / 4 + 3 * ν / 5) * ∑ m ∈ range k, A ^ m +
          (k : ℝ) * (b * (α / (8 - α)) * B)) = (α ^ 2 * ∑ m ∈ range k, A ^ m) *
        (s / 4 + 3 * ν / 5) + (k : ℝ) * b * α ^ 2 * (α / (8 - α)) * B := by ring
    linarith only [h1, h2, halg]
  have hfin : b * α ^ 2 * ∑ m ∈ range k, |uG q ν s r α m - g| ≤
      b * (16 * (3 / 5) * (s / 4 + 3 * ν / 5) +
        T₁ * 9 * (3 / 5) * (2 * (r + 9 * T₁ * (s / 4 + 8 * ν / 5)))) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsum (sq_nonneg α)).trans h12) hb0
  exact (hind k le_rfl).trans hfin

lemma abs_unscaled_tilde_sub_flow_le {q ν r α T₁ : ℝ}
    (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2) (hb9 : rareVar q ≤ 1 / 9) (hν : 0 ≤ ν) (hr : 0 ≤ r)
    (hα0 : 0 ≤ α) (hαU : α ≤ unscaledRateCutoff (rareVar q))
    {k : ℕ} (hkT : (k : ℝ) * rareVar q ≤ T₁) :
    let H₀ := (r + 9 * (8 * ν / 5) * T₁) * Real.exp (3 * T₁)
    let K := 27 * H₀ + 3 * (3 * H₀ + 9 * (8 * ν / 5))
    |unscaledRareApprox q ν r α k - limitingRareFlowUnscaled r ν α ((k : ℝ) * rareVar q)| ≤
      T₁ * K * rareVar q := by
  intro H₀ K; let b := rareVar q
  have hb0 := rareVar_nonneg hq0 (by linarith)
  have hT0 : 0 ≤ T₁ := (mul_nonneg (Nat.cast_nonneg k) hb0).trans hkT
  have hD0 := rareDiagMultiplier_nonneg hb0 (rareVar_le_quarter q) α
  have hD1 :=
    rareDiagMultiplier_le_one_of_le_cutoff hb0 (lt_of_le_of_lt hb9 (by norm_num)) hα0 hαU
  have hα3 := hαU.trans (unscaledRateCutoff_le_three hb9)
  have hDeq : rareDiagMultiplier b α =
      1 - b * limitingDecayRate α - 3 * b ^ 2 * α ^ 2 := by
    rw [rareDiagMultiplier_def, limitingDecayRate_def]; ring
  let H_ := unscaledRareApprox q ν r α
  let F : ℕ → ℝ := fun m ↦ limitingRareFlowUnscaled r ν α ((m : ℝ) * b)
  have hind : ∀ j ≤ k, |H_ j - F j| ≤ (j : ℝ) * K * b ^ 2 := by
    intro j hj; induction j with
    | zero => simp [H_, F]
    | succ j ih =>
        have hjle := Nat.le_of_succ_le hj
        have hcast : ((j + 1 : ℕ) : ℝ) * b = (j : ℝ) * b + b := by push_cast; ring
        have hjT := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjle) hb0).trans hkT
        have hjbT : (j : ℝ) * b + b ≤ T₁ := by
          linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hb0, hcast, hkT]
        obtain ⟨hF0, hF1⟩ := limitingRareFlowUnscaled_le hr hν hα0 hα3 (by positivity) hjT
        have hF0' : 0 ≤ F j := hF0
        have hF1' : F j ≤ H₀ := hF1
        have hstep : |limitingRareFlowUnscaled r ν α ((j : ℝ) * b + b) -
              ((1 - b * limitingDecayRate α) * F j +
                b * (α ^ 2 * (ν + unscaledCommonNoise ν α)))| ≤
            3 * (3 * H₀ + 9 * (8 * ν / 5)) * b ^ 2 :=
          abs_limitingRareFlowUnscaled_step_sub_le hr hν hα0 hα3
            (by positivity : 0 ≤ (j : ℝ) * b) hb0 hjbT
        rw [show H_ (j + 1) - F (j + 1) = rareDiagMultiplier b α * (H_ j - F j) -
            3 * b ^ 2 * α ^ 2 * F j - (limitingRareFlowUnscaled r ν α ((j : ℝ) * b + b) -
              ((1 - b * limitingDecayRate α) * F j +
                b * (α ^ 2 * (ν + unscaledCommonNoise ν α)))) by
          dsimp only [H_, F]; rw [hcast, unscaledRareApprox_succ]
          linear_combination (limitingRareFlowUnscaled r ν α ((j : ℝ) * b)) * hDeq]
        have ht1 : |rareDiagMultiplier b α * (H_ j - F j)| ≤ (j : ℝ) * K * b ^ 2 := by
          rw [abs_mul, abs_of_nonneg hD0]
          exact (mul_le_of_le_one_left (abs_nonneg _) hD1).trans (ih hjle)
        have ht2 : |3 * b ^ 2 * α ^ 2 * F j| ≤ 27 * H₀ * b ^ 2 := by
          rw [abs_of_nonneg (mul_nonneg (by positivity) hF0')]
          have hα9 : α ^ 2 ≤ 9 := by nlinarith only [hα0, hα3]
          exact (mul_le_mul (by nlinarith only [hα9, sq_nonneg b] :
            3 * b ^ 2 * α ^ 2 ≤ 27 * b ^ 2) hF1' hF0' (by positivity)).trans_eq (by ring)
        have htri := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ht1 ht2))
          hstep)
        have halg : (j : ℝ) * K * b ^ 2 + 27 * H₀ * b ^ 2 +
            3 * (3 * H₀ + 9 * (8 * ν / 5)) * b ^ 2 = ((j + 1 : ℕ) : ℝ) * K * b ^ 2 := by
          dsimp [K]; push_cast; ring
        linarith only [htri, halg]
  have hK0 : 0 ≤ K := by positivity
  calc |H_ k - F k| ≤ (k : ℝ) * K * b ^ 2 := hind k le_rfl
    _ = (k : ℝ) * b * K * b := by ring
    _ ≤ T₁ * K * b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkT hK0) hb0

theorem uniform_approx_unscaled_of_le (s r ν T₁ : ℝ)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hT : 0 ≤ T₁) :
    ∃ C ≥ 0, ∀ {q α : ℝ} {k : ℕ},
      0 ≤ q → q ≤ 1 / 2 → rareVar q ≤ 1 / 9 → 27 * T₁ * rareVar q ≤ 5 / 2 →
      0 ≤ α → α ≤ unscaledRateCutoff (rareVar q) → (k : ℝ) * rareVar q ≤ T₁ →
        |deterministicRareRisk .unscaled q ν s r α k -
          (unscaledCommonFactor α ^ k * (s / 4) +
            (1 - unscaledCommonFactor α ^ k) * unscaledCommonNoise ν α +
            limitingRareFlowUnscaled r ν α ((k : ℝ) * rareVar q)) / 2| ≤ C * rareVar q := by
  let Bmax := 2 * (r + 9 * T₁ * (s / 4 + 8 * ν / 5))
  let C₁ := 16 * (3 / 5) * (s / 4 + 3 * ν / 5) + T₁ * 9 * (3 / 5) * Bmax
  let H₀ := (r + 9 * (8 * ν / 5) * T₁) * Real.exp (3 * T₁)
  let C₂ := T₁ * (27 * H₀ + 3 * (3 * H₀ + 9 * (8 * ν / 5)))
  have hBmax : 0 ≤ Bmax := by positivity
  refine ⟨(3 / 5 * Bmax + C₁ + C₂) / 2 + 2 * Bmax, by positivity, ?_⟩
  intro q α k hq0 hq2 hb9 hsmall hα0 hαU hkT
  have hq1 : q ≤ 1 := by linarith
  have hb0 := rareVar_nonneg hq0 hq1; have hα3 := hαU.trans (unscaledRateCutoff_le_three hb9)
  have hh3 : α / (8 - α) ≤ 3 / 5 := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨_, hB0, hBmax_bd, hHle, hG⟩ :=
    unscaled_moment_bounds hq0 hq2 hb9 hν hs hr hα0 hαU hkT hsmall
  have hHk_le := (hHle k le_rfl).trans hBmax_bd; have hGk := hG k le_rfl
  let G0 := unscaledCommonFactor α ^ k * (s / 4) +
    (1 - unscaledCommonFactor α ^ k) * unscaledCommonNoise ν α
  let H0 := limitingRareFlowUnscaled r ν α ((k : ℝ) * rareVar q)
  change |deterministicRareRisk .unscaled q ν s r α k - (G0 + H0) / 2| ≤ _
  have hG_bd : |uG q ν s r α k - G0| ≤ (3 / 5 * Bmax) * rareVar q := by
    rw [show uG q ν s r α k - G0 = (rescaledMomentPair .unscaled q ν s r α k).1 -
        unscaledCommonFactor α ^ k * (s / 4) -
        (1 - unscaledCommonFactor α ^ k) * unscaledCommonNoise ν α by simp only [uG, G0]; ring,
      abs_of_nonneg hGk.1]
    exact hGk.2.trans (by
      have hcb := mul_le_mul hh3 hBmax_bd hB0 (by norm_num)
      dsimp only [Bmax]
      linarith only [mul_le_mul_of_nonneg_left hcb hb0])
  have hH_bd : |uH q ν s r α k - H0| ≤ (C₁ + C₂) * rareVar q := by
    have h1 := abs_unscaled_rare_sub_approx_le hq0 hq2 hb9 hν hs hr hα0 hαU hkT hsmall
    have h2 := abs_unscaled_tilde_sub_flow_le hq0 hq2 hb9 hν hr hα0 hαU hkT
    change |uH q ν s r α k - unscaledRareApprox q ν r α k| ≤ _ at h1
    dsimp only [C₁, C₂, Bmax, H₀, H0] at h1 h2 ⊢
    linarith only [abs_sub_le (uH q ν s r α k) (unscaledRareApprox q ν r α k) H0, h1, h2]
  have hHk0 : 0 ≤ uH q ν s r α k :=
    (rescaledMomentPair_nonneg .unscaled hq0 hq1 hν hs hr α k).2
  have h1 : |((uG q ν s r α k - G0) + (uH q ν s r α k - H0)) / 2| ≤
      ((3 / 5 * Bmax + C₁ + C₂) / 2) * rareVar q := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hG_bd hH_bd))
      (by norm_num)).trans_eq (by ring)
  have h2 : |((1 - rareWeight q) / 2) * uH q ν s r α k| ≤ 2 * Bmax * rareVar q := by
    rw [abs_of_nonneg (mul_nonneg (by linarith only [one_sub_rareWeight_nonneg hq0 hq1]) hHk0)]
    exact (mul_le_mul (by linarith only [one_sub_rareWeight_le_four_mul_rareVar hq0 hq2] :
      (1 - rareWeight q) / 2 ≤ 2 * rareVar q) hHk_le hHk0 (by linarith only [hb0])).trans_eq
      (by ring)
  rw [show deterministicRareRisk .unscaled q ν s r α k - (G0 + H0) / 2 =
      ((uG q ν s r α k - G0) + (uH q ν s r α k - H0)) / 2 -
        ((1 - rareWeight q) / 2) * uH q ν s r α k by rw [deterministicRareRisk_def, uG, uH]; ring]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem uniform_approx_unscaled (s r ν T₁ : ℝ)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hT : 0 ≤ T₁) :
    ∃ b₀ > 0, ∃ C ≥ 0, ∀ {q α : ℝ} {k : ℕ},
      0 ≤ q → q ≤ 1 / 2 → rareVar q ≤ b₀ →
      0 ≤ α → α ≤ unscaledRateCutoff (rareVar q) → (k : ℝ) * rareVar q ≤ T₁ →
        |deterministicRareRisk .unscaled q ν s r α k -
          (unscaledCommonFactor α ^ k * (s / 4) +
            (1 - unscaledCommonFactor α ^ k) * unscaledCommonNoise ν α +
            limitingRareFlowUnscaled r ν α ((k : ℝ) * rareVar q)) / 2| ≤ C * rareVar q := by
  obtain ⟨C, hC0, hC⟩ := uniform_approx_unscaled_of_le s r ν T₁ hs hr hν hT
  refine ⟨min (1 / 9) (5 / (54 * T₁ + 1)), by positivity, C, hC0, ?_⟩
  intro q α k hq0 hq2 hqb hα0 hαU hkT
  have hb0 := rareVar_nonneg hq0 (by linarith)
  have h1 := (le_div_iff₀ (by positivity : 0 < 54 * T₁ + 1)).mp (hqb.trans (min_le_right _ _))
  exact hC hq0 hq2 (hqb.trans (min_le_left _ _)) (by linarith only [h1, hb0]) hα0 hαU hkT

/-! ### Vanishing-Rate and Vanishing-Time Transient Limits -/

private lemma log_one_sub_ge {x : ℝ} (hx2 : x ≤ 1 / 2) : -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
  rw [Real.log_inv, show (1 - x)⁻¹ - 1 = x / (1 - x) by field_simp [h1x.ne']; ring] at hlog
  linarith only [hlog, (div_le_iff₀ h1x).mpr (by nlinarith [sq_nonneg x] :
    x ≤ (x + 2 * x ^ 2) * (1 - x))]

private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ']
      linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hx1),
        show (1 - x) * (1 - (k : ℝ) * x) = 1 - ((k + 1 : ℕ) : ℝ) * x + (k : ℝ) * x ^ 2 by
          push_cast; ring, show 0 ≤ (k : ℝ) * x ^ 2 by positivity]

private lemma tendsto_rareVar_zero {ι : Type*} {F : Filter ι} {q : ι → ℝ}
    (hq : Tendsto q F (nhds 0)) : Tendsto (fun i ↦ rareVar (q i)) F (nhds 0) := by
  simpa [rareVar_def] using hq.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hq)

private lemma tendsto_unscaledCommonNoise {ι : Type*} {F : Filter ι} {α : ι → ℝ} {ν α₀ : ℝ}
    (hα₀ : α₀ < 8) (hα : Tendsto α F (nhds α₀)) :
    Tendsto (fun i ↦ unscaledCommonNoise ν (α i)) F (nhds (unscaledCommonNoise ν α₀)) := by
  simp only [unscaledCommonNoise_def]
  exact (tendsto_const_nhds.mul hα).div ((tendsto_const_nhds (x := (8 : ℝ))).sub hα) (by linarith)

private lemma tendsto_limitingRareFlowUnscaled_of_bounded {ι : Type*} {F : Filter ι}
    {α t : ι → ℝ} {r ν T₁ : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T₁)
    (hα0 : ∀ᶠ i in F, 0 ≤ α i) (hα_lim : Tendsto α F (nhds 0))
    (ht0 : ∀ᶠ i in F, 0 ≤ t i) (ht1 : ∀ᶠ i in F, t i ≤ T₁) :
    Tendsto (fun i ↦ limitingRareFlowUnscaled r ν (α i) (t i)) F (nhds r) := by
  have hα3 := hα_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 3))
  have hd_lim : Tendsto (fun i ↦ limitingDecayRate (α i)) F (nhds 0) := by
    simpa [limitingDecayRate_def] using
      hα_lim.mul ((tendsto_const_nhds (x := (2 : ℝ))).sub hα_lim)
  have hTlim : Tendsto (fun i ↦ T₁ * |limitingDecayRate (α i)|) F (nhds 0) := by
    simpa using tendsto_const_nhds.mul hd_lim.abs
  have htd_bd : ∀ᶠ i in F, |t i * limitingDecayRate (α i)| ≤ T₁ * |limitingDecayRate (α i)| :=
    (ht0.and ht1).mono fun i ⟨h0, h1⟩ ↦ by
      rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have htd_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hTlim.neg) hTlim
    (htd_bd.mono fun _ h ↦ (abs_le.mp h).1) (htd_bd.mono fun _ h ↦ (abs_le.mp h).2)
  let rem : ι → ℝ := fun i ↦ α i ^ 2 * (ν + unscaledCommonNoise ν (α i)) * t i *
    expDecayKernel (t i * limitingDecayRate (α i))
  have hrem_bd : ∀ᶠ i in F, 0 ≤ rem i ∧
      rem i ≤ α i ^ 2 * (8 * ν / 5) * T₁ * Real.exp (3 * T₁) := by
    filter_upwards [hα0, hα3, ht0, ht1] with i hαi0 hαi3 hti0 hti1
    obtain ⟨hg0, hg3⟩ := unscaledCommonNoise_bounds hν hαi0 hαi3
    have hmax : max (-(t i * limitingDecayRate (α i))) 0 ≤ 3 * T₁ := max_le (by
      have := mul_le_mul_of_nonneg_left
        ((neg_le_abs _).trans (abs_limitingDecayRate_le_three hαi0 hαi3)) hti0
      linarith only [this, hti1]) (by positivity)
    refine ⟨?_, mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hg3])
        (sq_nonneg _)) hti1 hti0 (by positivity)) ((expDecayKernel_le_exp_max _).trans
        (Real.exp_le_exp.mpr hmax)) (expDecayKernel_nonneg _) (by positivity)⟩
    dsimp [rem]; have := expDecayKernel_nonneg (t i * limitingDecayRate (α i)); positivity
  have hrem_up : Tendsto (fun i ↦ α i ^ 2 * (8 * ν / 5) * T₁ * Real.exp (3 * T₁)) F (nhds 0) := by
    simpa using (((hα_lim.pow 2).mul tendsto_const_nhds).mul tendsto_const_nhds).mul
      tendsto_const_nhds
  have hrem_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrem_up
    (hrem_bd.mono fun _ h ↦ h.1) (hrem_bd.mono fun _ h ↦ h.2)
  simpa [limitingRareFlowUnscaled_def, neg_mul, Function.comp_def, rem] using
    (tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp htd_lim.neg)).add hrem_lim

private lemma tendsto_deterministicRareRisk_unscaled_of_common {ι : Type*} {F : Filter ι}
    {q α : ι → ℝ} {k : ι → ℕ} {ν s r T₁ L : ℝ}
    (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r) (hT : 0 ≤ T₁)
    (hq0 : ∀ᶠ i in F, 0 ≤ q i) (hq_lim : Tendsto q F (nhds 0))
    (hα0 : ∀ᶠ i in F, 0 ≤ α i) (hα_lim : Tendsto α F (nhds 0))
    (hkT : ∀ᶠ i in F, (k i : ℝ) * rareVar (q i) ≤ T₁)
    (hA : Tendsto (fun i ↦ unscaledCommonFactor (α i) ^ (k i)) F (nhds L)) :
    Tendsto (fun i ↦ deterministicRareRisk .unscaled (q i) ν s r (α i) (k i)) F
      (nhds ((L * (s / 4) + r) / 2)) := by
  obtain ⟨b₀, hb₀, C, _, hC⟩ := uniform_approx_unscaled s r ν T₁ hs hr hν hT
  have hb_lim := tendsto_rareVar_zero hq_lim
  let approx : ι → ℝ := fun i ↦ (unscaledCommonFactor (α i) ^ (k i) * (s / 4) +
    (1 - unscaledCommonFactor (α i) ^ (k i)) * unscaledCommonNoise ν (α i) +
    limitingRareFlowUnscaled r ν (α i) ((k i : ℝ) * rareVar (q i))) / 2
  have happrox : ∀ᶠ i in F, |deterministicRareRisk .unscaled (q i) ν s r (α i) (k i) - approx i| ≤
      C * rareVar (q i) := by
    filter_upwards [hq0, hq_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hb_lim.eventually (ge_mem_nhds hb₀),
      hb_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)), hα0,
      hα_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 2)), hkT] with
        i hqi0 hqi2 hbi hbi3 hαi0 hαi2 hkiT
    have hbi0 := rareVar_nonneg hqi0 (by linarith)
    exact hC hqi0 hqi2 hbi hαi0 (by
      rw [unscaledRateCutoff_def, le_div_iff₀ (by linarith only [hbi3])]
      nlinarith only [hαi0, hαi2, hbi0]) hkiT
  have hCb : Tendsto (fun i ↦ C * rareVar (q i)) F (nhds 0) := by
    simpa using tendsto_const_nhds.mul hb_lim
  have hdiff_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hCb.neg) hCb
    (happrox.mono fun _ h ↦ (abs_le.mp h).1) (happrox.mono fun _ h ↦ (abs_le.mp h).2)
  have hg_lim : Tendsto (fun i ↦ unscaledCommonNoise ν (α i)) F (nhds 0) := by
    simpa [unscaledCommonNoise_def] using tendsto_unscaledCommonNoise (by norm_num) hα_lim
  have hH_lim := tendsto_limitingRareFlowUnscaled_of_bounded (r := r) hν hT hα0 hα_lim
    ((hq0.and (hq_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).mono
      fun i ⟨h0, h2⟩ ↦ mul_nonneg (Nat.cast_nonneg _) (rareVar_nonneg h0 (by linarith))) hkT
  have hmain : Tendsto approx F (nhds ((L * (s / 4) + r) / 2)) := by
    simpa [approx] using (((hA.mul (tendsto_const_nhds (x := s / 4))).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hA).mul hg_lim)).add hH_lim).div_const 2
  simpa using hdiff_lim.add hmain

theorem tendsto_deterministicRareRisk_unscaled_vanishing_rate {ι : Type*} {F : Filter ι}
    {q α : ι → ℝ} {k : ι → ℕ} {ν s r T₁ ℓ : ℝ}
    (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r) (hT : 0 ≤ T₁)
    (hq0 : ∀ᶠ i in F, 0 ≤ q i) (hq_lim : Tendsto q F (nhds 0))
    (hα0 : ∀ᶠ i in F, 0 ≤ α i) (hα_lim : Tendsto α F (nhds 0))
    (hkT : ∀ᶠ i in F, (k i : ℝ) * rareVar (q i) ≤ T₁)
    (hkα : Tendsto (fun i ↦ (k i : ℝ) * α i) F (nhds ℓ)) :
    Tendsto (fun i ↦ deterministicRareRisk .unscaled (q i) ν s r (α i) (k i)) F
      (nhds ((s / 8) * Real.exp (-ℓ / 2) + r / 2)) := by
  have hα2 := hα_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 2))
  have hlog_bd : ∀ᶠ i in F, -((k i : ℝ) * α i) / 2 - ((k i : ℝ) * α i) * (α i / 4) ≤
        (k i : ℝ) * Real.log (unscaledCommonFactor (α i)) ∧
      (k i : ℝ) * Real.log (unscaledCommonFactor (α i)) ≤ -((k i : ℝ) * α i) / 2 := by
    filter_upwards [hα0, hα2] with i hαi0 hαi2
    rw [show Real.log (unscaledCommonFactor (α i)) = 2 * Real.log (1 - α i / 4) by
      rw [unscaledCommonFactor_def, Real.log_pow]; norm_num]
    have hup := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - α i / 4)
    have hlo := log_one_sub_ge (by linarith : α i / 4 ≤ 1 / 2)
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (k i))],
      by nlinarith only [mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg (k i))]⟩
  have hup_lim := (hkα.neg).div_const 2
  have hpow_lim : Tendsto (fun i ↦ unscaledCommonFactor (α i) ^ (k i)) F
      (nhds (Real.exp (-ℓ / 2))) := by
    refine ((Real.continuous_exp.tendsto _).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hup_lim.sub (hkα.mul (hα_lim.div_const 4))) hup_lim
      (hlog_bd.mono fun _ h ↦ h.1) (hlog_bd.mono fun _ h ↦ h.2))).congr' ?_
    filter_upwards [hα0, hα2] with i hαi0 hαi2
    dsimp only [Function.comp_def]
    rw [Real.exp_nat_mul, Real.exp_log
      (by rw [unscaledCommonFactor_def]; exact sq_pos_of_pos (by linarith))]
  convert tendsto_deterministicRareRisk_unscaled_of_common hν hs hr hT hq0 hq_lim hα0 hα_lim
    hkT hpow_lim using 2; ring

theorem tendsto_deterministicRareRisk_unscaled_vanishing_rate_atTop {ι : Type*} {F : Filter ι}
    {q α : ι → ℝ} {k : ι → ℕ} {ν s r T₁ : ℝ}
    (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r) (hT : 0 ≤ T₁)
    (hq0 : ∀ᶠ i in F, 0 ≤ q i) (hq_lim : Tendsto q F (nhds 0))
    (hα0 : ∀ᶠ i in F, 0 ≤ α i) (hα_lim : Tendsto α F (nhds 0))
    (hkT : ∀ᶠ i in F, (k i : ℝ) * rareVar (q i) ≤ T₁)
    (hkα : Tendsto (fun i ↦ (k i : ℝ) * α i) F atTop) :
    Tendsto (fun i ↦ deterministicRareRisk .unscaled (q i) ν s r (α i) (k i)) F
      (nhds (r / 2)) := by
  have hbd : ∀ᶠ i in F, 0 ≤ unscaledCommonFactor (α i) ^ (k i) ∧
      unscaledCommonFactor (α i) ^ (k i) ≤ Real.exp (-((k i : ℝ) * α i) / 2) := by
    filter_upwards [hα0, hα_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 4))]
      with i hαi0 hαi4
    have hA_le : unscaledCommonFactor (α i) ≤ Real.exp (-(α i / 2)) := by
      rw [unscaledCommonFactor_def]
      refine (pow_le_pow_left₀ (by linarith)
        (by linarith [Real.add_one_le_exp (-(α i / 4))] : 1 - α i / 4 ≤ Real.exp (-(α i / 4)))
        2).trans_eq (by rw [sq, ← Real.exp_add]; congr 1; ring)
    exact ⟨pow_nonneg (unscaledCommonFactor_nonneg _) _,
      (pow_le_pow_left₀ (unscaledCommonFactor_nonneg _) hA_le (k i)).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)⟩
  have hbot : Tendsto (fun i ↦ -((k i : ℝ) * α i) / 2) F atBot := by
    simpa [div_eq_mul_inv, mul_comm] using
      tendsto_const_nhds.neg_mul_atTop (by norm_num : (-1 / 2 : ℝ) < 0) hkα
  have hpow_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp hbot) (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)
  simpa using tendsto_deterministicRareRisk_unscaled_of_common hν hs hr hT hq0 hq_lim hα0 hα_lim
    hkT hpow_lim

private lemma tendsto_unscaled_vanishing_time_of_common {ι : Type*} {F : Filter ι}
    {q α : ι → ℝ} {k : ι → ℕ} {ν s r α₀ L : ℝ}
    (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r) (hα₀ : α₀ ∈ Set.Ioc (0 : ℝ) 2)
    (hq0 : ∀ᶠ i in F, 0 ≤ q i) (hq_lim : Tendsto q F (nhds 0)) (hα_lim : Tendsto α F (nhds α₀))
    (hkb_lim : Tendsto (fun i ↦ (k i : ℝ) * rareVar (q i)) F (nhds 0))
    (hA : Tendsto (fun i ↦ unscaledCommonFactor (α i) ^ (k i)) F (nhds L)) :
    Tendsto (fun i ↦ deterministicRareRisk .unscaled (q i) ν s r (α i) (k i)) F
      (nhds ((L * (s / 4) + (1 - L) * unscaledCommonNoise ν α₀ + r) / 2)) := by
  have hb_lim := tendsto_rareVar_zero hq_lim
  let T : ι → ℝ := fun i ↦ (k i : ℝ) * rareVar (q i)
  let c : ι → ℝ := fun i ↦ rareVar (q i) * (α i / (8 - α i))
  let B : ι → ℝ := fun i ↦ Real.exp (3 * T i) * (r + T i * α i ^ 2 *
    (s / 4 + unscaledCommonNoise ν (α i) + ν)) / (1 - Real.exp (3 * T i) * T i * α i ^ 2 * c i)
  let G : ι → ℝ := fun i ↦ (rescaledMomentPair .unscaled (q i) ν s r (α i) (k i)).1
  let H : ι → ℝ := fun i ↦ (rescaledMomentPair .unscaled (q i) ν s r (α i) (k i)).2
  let G0 : ι → ℝ := fun i ↦ unscaledCommonFactor (α i) ^ (k i) * (s / 4) +
    (1 - unscaledCommonFactor (α i) ^ (k i)) * unscaledCommonNoise ν (α i)
  have hc_lim : Tendsto c F (nhds 0) := by
    simpa [c] using hb_lim.mul (hα_lim.div ((tendsto_const_nhds (x := (8 : ℝ))).sub hα_lim)
      (by linarith [hα₀.2]))
  have hTexp : Tendsto (fun i ↦ Real.exp (3 * T i)) F (nhds 1) := by
    simpa [Function.comp_def, T] using
      (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds (x := (3 : ℝ))).mul hkb_lim)
  have hsmall_lim : Tendsto (fun i ↦ Real.exp (3 * T i) * T i * α i ^ 2 * c i) F (nhds 0) := by
    simpa using ((hTexp.mul hkb_lim).mul (hα_lim.pow 2)).mul hc_lim
  have hg_lim := tendsto_unscaledCommonNoise (ν := ν) (by linarith [hα₀.2]) hα_lim
  have hB_lim : Tendsto B F (nhds r) := by
    have hnum : Tendsto (fun i ↦ Real.exp (3 * T i) * (r + T i * α i ^ 2 *
        (s / 4 + unscaledCommonNoise ν (α i) + ν))) F (nhds r) := by
      simpa using hTexp.mul ((tendsto_const_nhds (x := r)).add
        ((hkb_lim.mul (hα_lim.pow 2)).mul
          (((tendsto_const_nhds (x := s / 4)).add hg_lim).add tendsto_const_nhds)))
    simpa [B, Pi.div_def] using hnum.div
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsmall_lim) one_ne_zero
  have hbd : ∀ᶠ i in F, (1 - 4 * T i) * r ≤ H i ∧ H i ≤ B i ∧
      0 ≤ G i - G0 i ∧ G i - G0 i ≤ c i * B i := by
    filter_upwards [hq0, hq_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hb_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 9)),
      hα_lim.eventually (le_mem_nhds hα₀.1),
      hα_lim.eventually (ge_mem_nhds (by linarith [hα₀.2] : α₀ < 3)),
      hsmall_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
        i hqi0 hqi2 hbi9 hαi0 hαi3 hsi
    have hq1 : q i ≤ 1 := by linarith
    have hbi0 := rareVar_nonneg hqi0 hq1
    obtain ⟨_, _, hH, hG⟩ := unscaled_moment_bounds_gen hqi0 hqi2 hν hs hr hαi0 hαi3
      (by norm_num : (0 : ℝ) ≤ 3) (rareDiagMultiplier_le_exp_three hbi0 hαi0 hαi3) (k i) hsi
    have hgeom := rescaledMomentPair_snd_ge_geom .unscaled hqi0 hq1 hν hs hr (α i) (k i)
    have hD0 := rareDiagMultiplier_nonneg hbi0 (rareVar_le_quarter (q i)) (α i)
    have hsum0 : 0 ≤ rareVar (q i) * α i ^ 2 * ν *
        ∑ j ∈ range (k i), rareDiagMultiplier (rareVar (q i)) (α i) ^ j :=
      mul_nonneg (mul_nonneg (mul_nonneg hbi0 (sq_nonneg _)) hν)
        (sum_nonneg fun _ _ ↦ pow_nonneg hD0 _)
    have hpow : 1 - 4 * T i ≤ rareDiagMultiplier (rareVar (q i)) (α i) ^ (k i) :=
      (le_of_eq (by dsimp [T]; ring)).trans
        ((one_sub_mul_le_one_sub_pow (by linarith only [hbi9] : 4 * rareVar (q i) ≤ 1)
          (k i)).trans (pow_le_pow_left₀ (by linarith only [hbi9])
            (rareDiagMultiplier_ge_one_sub_four hbi0 hbi9 hαi0 hαi3) (k i)))
    have hGk := hG (k i) le_rfl; dsimp only [uG, uH] at hH hGk
    exact ⟨(mul_le_mul_of_nonneg_right hpow hr).trans (by linarith only [hgeom, hsum0]),
      hH (k i) le_rfl, by dsimp [G, G0]; linarith only [hGk.1],
      by dsimp [G, G0]; linarith only [hGk.2]⟩
  have hlo : Tendsto (fun i ↦ (1 - 4 * T i) * r) F (nhds r) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.mul hkb_lim)).mul
      tendsto_const_nhds
  have hH_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hB_lim
    (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2.1)
  have hG_diff := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hc_lim.mul hB_lim) (hbd.mono fun _ h ↦ h.2.2.1) (hbd.mono fun _ h ↦ h.2.2.2)
  have hG0_lim : Tendsto G0 F (nhds (L * (s / 4) + (1 - L) * unscaledCommonNoise ν α₀)) :=
    (hA.mul (tendsto_const_nhds (x := s / 4))).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hA).mul hg_lim)
  have hG_full : Tendsto G F (nhds (L * (s / 4) + (1 - L) * unscaledCommonNoise ν α₀)) := by
    simpa using hG_diff.add hG0_lim
  have hw_lim : Tendsto (fun i ↦ rareWeight (q i)) F (nhds 1) := by
    simpa [rareWeight_def] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_lim).pow 2
  simpa [deterministicRareRisk_def, G, H] using (hG_full.add (hw_lim.mul hH_lim)).div_const 2

lemma unscaled_vanishing_time_fixed_ge {ν s r α₀ : ℝ} (hν : 0 ≤ ν) (hs : 0 ≤ s)
    (hα₀ : α₀ ∈ Set.Ioc (0 : ℝ) 2) (K : ℕ) :
    r / 2 ≤ (unscaledCommonFactor α₀ ^ K * (s / 4) +
      (1 - unscaledCommonFactor α₀ ^ K) * unscaledCommonNoise ν α₀ + r) / 2 := by
  have hA0 := pow_nonneg (unscaledCommonFactor_nonneg α₀) K
  have hA1 : unscaledCommonFactor α₀ ^ K ≤ 1 := pow_le_one₀ (unscaledCommonFactor_nonneg α₀)
    (unscaledCommonFactor_le_one hα₀.1.le (by linarith [hα₀.2]))
  have hg0 := (unscaledCommonNoise_bounds hν hα₀.1.le (by linarith [hα₀.2])).1
  linarith [add_nonneg (mul_nonneg hA0 (by positivity : 0 ≤ s / 4))
    (mul_nonneg (sub_nonneg.mpr hA1) hg0)]

theorem tendsto_deterministicRareRisk_unscaled_vanishing_time_fixed {ι : Type*} {F : Filter ι}
    {q α : ι → ℝ} {ν s r α₀ : ℝ} (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hα₀ : α₀ ∈ Set.Ioc (0 : ℝ) 2) (hq0 : ∀ᶠ i in F, 0 ≤ q i)
    (hq_lim : Tendsto q F (nhds 0)) (hα_lim : Tendsto α F (nhds α₀)) (K : ℕ) :
    Tendsto (fun i ↦ deterministicRareRisk .unscaled (q i) ν s r (α i) K) F
      (nhds ((unscaledCommonFactor α₀ ^ K * (s / 4) +
        (1 - unscaledCommonFactor α₀ ^ K) * unscaledCommonNoise ν α₀ + r) / 2)) := by
  have hcont : Continuous (fun x ↦ unscaledCommonFactor x ^ K) := by
    simp_rw [unscaledCommonFactor_def]; fun_prop
  exact tendsto_unscaled_vanishing_time_of_common hν hs hr hα₀ hq0 hq_lim hα_lim
    (by simpa using (tendsto_const_nhds (x := (K : ℝ))).mul (tendsto_rareVar_zero hq_lim))
    ((hcont.tendsto α₀).comp hα_lim)

lemma unscaled_vanishing_time_atTop_ge {ν r α₀ : ℝ} (hν : 0 ≤ ν)
    (hα₀ : α₀ ∈ Set.Ioc (0 : ℝ) 2) :
    r / 2 ≤ (unscaledCommonNoise ν α₀ + r) / 2 := by
  linarith [(unscaledCommonNoise_bounds hν hα₀.1.le (by linarith [hα₀.2])).1]

theorem tendsto_deterministicRareRisk_unscaled_vanishing_time_atTop {ι : Type*} {F : Filter ι}
    {q α : ι → ℝ} {k : ι → ℕ} {ν s r α₀ : ℝ} (hν : 0 ≤ ν) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hα₀ : α₀ ∈ Set.Ioc (0 : ℝ) 2) (hq0 : ∀ᶠ i in F, 0 ≤ q i)
    (hq_lim : Tendsto q F (nhds 0)) (hα_lim : Tendsto α F (nhds α₀))
    (hk_lim : Tendsto k F atTop)
    (hkb_lim : Tendsto (fun i ↦ (k i : ℝ) * rareVar (q i)) F (nhds 0)) :
    Tendsto (fun i ↦ deterministicRareRisk .unscaled (q i) ν s r (α i) (k i)) F
      (nhds ((unscaledCommonNoise ν α₀ + r) / 2)) := by
  have hcont : Continuous unscaledCommonFactor := by
    rw [show unscaledCommonFactor = fun x ↦ (1 - x / 4) ^ 2 from funext unscaledCommonFactor_def]
    fun_prop
  have hA0_lt : unscaledCommonFactor α₀ < 1 := by
    rw [unscaledCommonFactor_def]; nlinarith only [hα₀.1, hα₀.2]
  have hA_rho : ∀ᶠ i in F, unscaledCommonFactor (α i) ≤ (1 + unscaledCommonFactor α₀) / 2 :=
    (((hcont.tendsto α₀).comp hα_lim).eventually (gt_mem_nhds (by linarith :
      unscaledCommonFactor α₀ < (1 + unscaledCommonFactor α₀) / 2))).mono fun _ h ↦ h.le
  have hpow_lim : Tendsto (fun i ↦ unscaledCommonFactor (α i) ^ (k i)) F (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [unscaledCommonFactor_nonneg α₀])
        (by linarith)).comp hk_lim)
      (Eventually.of_forall fun _ ↦ pow_nonneg (unscaledCommonFactor_nonneg _) _)
      (hA_rho.mono fun i hi ↦ pow_le_pow_left₀ (unscaledCommonFactor_nonneg _) hi (k i))
  simpa using tendsto_unscaled_vanishing_time_of_common hν hs hr hα₀ hq0 hq_lim hα_lim
    hkb_lim hpow_lim

end Papers.arxiv_2610_16845
