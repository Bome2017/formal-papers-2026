module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Bampouras, Adrián Llinares,
   "The norm of the backward shift on $H^4$ is $\sqrt[4]{\varphi}$", arXiv:2605.10469,
   https://arxiv.org/abs/2605.10469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10469.Basic
public import Papers.arxiv_2605_10469.Embeddings
public import Papers.arxiv_2605_10469.InnerFunctions
public import Papers.arxiv_2605_10469.UpperBound
public import PaperLib.Analysis.InnerFunctionRegularity.Basic

import PaperLib.Analysis.Complex.DiskSpace.Basic
import PaperLib.Analysis.Complex.DiskSpace.RadialDensity

/-!
# Sharp Operator Norm and Extremal Characterization on $H^4(\mathbb{D})$

Formalization of Section 3 (`sec:NormAttaining`) and Theorem 1.1 (`thm:NormH4`) of
`arXiv:2605.10469v1` (*The norm of the backward shift on $H^4$ is $\sqrt[4]{\varphi}$* by
Konstantinos Bampouras and Adrián Llinares): Blaschke factors as inner functions, norm equality
for extremal candidates `I - √(1 / (2φ))` with `I(0) = √(φ / 2)`, norm attainment
(`lem:NormAttaining`), the exact norm `‖backwardShiftCLM 4‖ = φ^(1/4)`, and the complete
characterization of all extremal functions.

## Main declarations

* `Papers.«arxiv-2605.10469».isDiskInnerFunction_diskBlaschkeFactor`: elementary Blaschke factors
  on the unit disc are inner functions (`Complex.IsDiskInnerFunction`).
* `Papers.«arxiv-2605.10469».extremal_norm_backwardShiftCLM_four_of_inner`: norm equality
  `‖B f‖^4 = φ * ‖f‖^4` for every `f = I - √(1 / (2φ)) • 1` with `I(0) = √(φ / 2)`.
* `Papers.«arxiv-2605.10469».backwardShiftCLM_four_isNormAttaining`,
  `Papers.«arxiv-2605.10469».norm_backwardShiftCLM_four`,
  `Papers.«arxiv-2605.10469».norm_backwardShiftCLM_four_pow`: norm attainment (`lem:NormAttaining`)
  and exact operator norm `‖B‖ = φ^(1/4)`.
* `Papers.«arxiv-2605.10469».extremal_backwardShiftCLM_four_iff`,
  `Papers.«arxiv-2605.10469».norm_backwardShiftCLM_four_apply_le`,
  `Papers.«arxiv-2605.10469».norm_backwardShiftCLM_four_apply_eq_iff`: sharp norm bound and
  complete extremal characterization (`thm:NormH4`).

## Source correspondence

* §1 (p. 3, `Arxiv_NormBH4.tex:99-109`): `norm_backwardShiftCLM_four_apply_le`,
  `norm_backwardShiftCLM_four_apply_eq_iff`.
* §3 (pp. 6–7, `Arxiv_NormBH4.tex:247-280`): `isDiskInnerFunction_diskBlaschkeFactor`,
  `extremal_norm_backwardShiftCLM_four_of_inner`, `backwardShiftCLM_four_isNormAttaining`,
  `norm_backwardShiftCLM_four`, `norm_backwardShiftCLM_four_pow`.
* §3 (pp. 7–8, `Arxiv_NormBH4.tex:282-318`): `extremal_backwardShiftCLM_four_iff`.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2605_10469

/-! ### Blaschke Factors as Inner Functions -/

section Blaschke

private lemma one_sub_star_mul_ne_zero_of_mem_closedBall {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - star a * z ≠ 0 := by
  have h := norm_sub_norm_le (1 : ℂ) (star a * z)
  simp only [norm_one, norm_mul, norm_star] at h
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  exact norm_pos_iff.mp (by nlinarith [norm_nonneg a, norm_nonneg z])

/-- Every elementary Blaschke factor `Complex.diskBlaschkeFactor a` for `a ∈ Metric.ball 0 1`
is an inner function on the open unit disc. -/
theorem isDiskInnerFunction_diskBlaschkeFactor {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    IsDiskInnerFunction (diskBlaschkeFactor a) := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [show diskBlaschkeFactor 0 = id from funext diskBlaschkeFactor_zero_left]
    exact isDiskInnerFunction_id
  · have hfun : diskBlaschkeFactor a =
        fun z ↦ ((‖a‖ : ℂ) / a) * ((a - z) / (1 - star a * z)) :=
      funext fun z ↦ by rw [diskBlaschkeFactor_def, ite_eq_right ha0]
    refine ⟨?_, ?_, ?_⟩
    · rw [hfun]
      refine DifferentiableOn.const_mul ?_ _
      refine DifferentiableOn.div
        ((differentiableOn_const a).sub differentiableOn_id)
        ((differentiableOn_const (1 : ℂ)).sub
          ((differentiableOn_const (star a)).mul differentiableOn_id))
        fun z hz ↦ one_sub_star_mul_ne_zero_of_mem_closedBall ha (ball_subset_closedBall hz)
    · intro z hz
      rw [norm_diskBlaschkeFactor]
      exact (diskPseudoDist_lt_one hz ha).le
    · refine Eventually.of_forall fun θ ↦ ?_
      let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      have hw_mem : w ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, hw_norm]
      have hden_ne : 1 - star a * w ≠ 0 :=
        one_sub_star_mul_ne_zero_of_mem_closedBall ha hw_mem
      have hcont : ContinuousAt (fun z ↦ ‖diskBlaschkeFactor a z‖) w := by
        rw [hfun]
        refine ContinuousAt.norm (continuousAt_const.mul ?_)
        exact ContinuousAt.div (continuousAt_const.sub continuousAt_id)
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hden_ne
      have hrad : Tendsto (fun r : ℝ ↦ (r : ℂ) * w) (𝓝[<] (1 : ℝ)) (𝓝 w) := by
        simpa using ((Complex.continuous_ofReal.tendsto (1 : ℝ)).mul_const w).mono_left
          nhdsWithin_le_nhds
      have hlim : Tendsto (fun r : ℝ ↦ ‖diskBlaschkeFactor a ((r : ℂ) * w)‖)
          (𝓝[<] (1 : ℝ)) (𝓝 ‖diskBlaschkeFactor a w‖) :=
        hcont.tendsto.comp hrad
      have hw_val : ‖diskBlaschkeFactor a w‖ = 1 := by
        have hsq := norm_one_sub_star_mul_sq_sub_norm_sub_sq a w
        rw [hw_norm, one_pow, sub_self, mul_zero, sub_eq_zero] at hsq
        have hnorm_eq : ‖1 - star a * w‖ = ‖w - a‖ :=
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
        rw [norm_diskBlaschkeFactor, diskPseudoDist_def, diskMobiusSub_def, norm_div,
          ← hnorm_eq, div_self (norm_ne_zero_iff.mpr hden_ne)]
      simpa only [w, hw_val] using hlim

private lemma sqrt_goldenRatio_div_two_mem_ball :
    (Real.sqrt (Real.goldenRatio / 2) : ℂ) ∈ ball (0 : ℂ) 1 := by
  have hmem := sqrt_goldenRatio_div_two_mem_Ioo
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hmem.1.le]
  exact hmem.2

private lemma diskBlaschkeFactor_ofReal_zero {r : ℝ} (hr : 0 ≤ r) :
    diskBlaschkeFactor (r : ℂ) 0 = (r : ℂ) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    rw [diskBlaschkeFactor_def, ite_eq_right hr_ne, Complex.norm_real, Real.norm_of_nonneg hr,
      div_self hr_ne, one_mul, mul_zero, sub_zero, sub_zero, div_one]

end Blaschke

/-! ### Extremal Candidate Norms and Operator Norm Attainment -/

section NormAttainment

/-- Norm equality for any extremal candidate `f = I - √(1 / (2φ)) • 1` formed from an inner
function `Θ` satisfying `Θ 0 = √(φ / 2)` (`Arxiv_NormBH4.tex:261-280`). -/
theorem extremal_norm_backwardShiftCLM_four_of_inner {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ)
    (hΘ0 : Θ 0 = (Real.sqrt (Real.goldenRatio / 2) : ℂ)) :
    let f := innerToDiskHardy 4 Θ hΘ -
      (Real.sqrt (1 / (2 * Real.goldenRatio)) : ℂ) • DiskHardySpace.monomial 4 0
    ‖backwardShiftCLM 4 f‖ ^ 4 = Real.goldenRatio * ‖f‖ ^ 4 ∧
      ‖f‖ ^ 4 = (1 / Real.goldenRatio) * (1 - Real.goldenRatio ^ 2 / 4) ∧
      0 < ‖f‖ := by
  dsimp only
  set φ : ℝ := Real.goldenRatio
  set α : ℝ := Real.sqrt (φ / 2)
  set β : ℝ := Real.sqrt (1 / (2 * φ))
  set I4 : DiskHardySpace 4 := innerToDiskHardy 4 Θ hΘ
  set f : DiskHardySpace 4 := I4 - (β : ℂ) • DiskHardySpace.monomial 4 0
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hα_sq : α ^ 2 = φ / 2 := Real.sq_sqrt (by positivity)
  have hβ_sq : β ^ 2 = 1 / (2 * φ) := Real.sq_sqrt (by positivity)
  have hαβ : α * β = 1 / 2 := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ φ / 2),
      show (φ / 2) * (1 / (2 * φ)) = (1 / 2 : ℝ) ^ 2 by field_simp [hφ_pos.ne']]
    exact Real.sqrt_sq (by norm_num)
  have hBf_eq : backwardShiftCLM 4 f = backwardShiftCLM 4 I4 := by
    dsimp only [f]
    rw [map_sub, map_smul, backwardShiftCLM_monomial_zero, smul_zero, sub_zero]
  have hΘ0_norm4 : ‖Θ 0‖ ^ 4 = φ ^ 2 / 4 := by
    rw [hΘ0, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show α ^ 4 = (α ^ 2) ^ 2 by ring, hα_sq]
    ring
  have hBf : ‖backwardShiftCLM 4 f‖ ^ 4 = 1 - φ ^ 2 / 4 := by
    rw [hBf_eq, norm_backwardShiftCLM_four_inner hΘ, hΘ0_norm4]
  let I2 : DiskHardySpace 2 := toHardyTwo I4
  let sqI : DiskHardySpace 2 := sqToHardyTwo I4
  let o2 : DiskHardySpace 2 := DiskHardySpace.monomial 2 0
  have hI2_norm : ‖I2‖ = 1 := by
    dsimp only [I2, I4]; rw [toHardyTwo_innerToDiskHardy, norm_innerToDiskHardy 2 hΘ]
  have hsqI_norm : ‖sqI‖ = 1 := by
    dsimp only [sqI, I4]; rw [norm_sqToHardyTwo, norm_innerToDiskHardy 4 hΘ, one_pow]
  have h_decomp : sqToHardyTwo f =
      (sqI - ((2 * β : ℝ) : ℂ) • I2) + ((β ^ 2 : ℝ) : ℂ) • o2 := by
    dsimp only [f, sqI, I2, o2]
    rw [sqToHardyTwo_sub, mulToHardyTwo_smul_right, mulToHardyTwo_monomial_zero_right,
      sqToHardyTwo_smul, sqToHardyTwo_monomial_zero, smul_smul]
    push_cast; rfl
  have h1 : hardyTwoInner sqI sqI = 1 := by rw [hardyTwoInner_self, hsqI_norm]; simp
  have h2 : hardyTwoInner I2 I2 = 1 := by rw [hardyTwoInner_self, hI2_norm]; simp
  have h3 : hardyTwoInner o2 o2 = 1 := by
    rw [hardyTwoInner_self, DiskHardySpace.norm_monomial]; simp
  have h12 : hardyTwoInner sqI I2 = (α : ℂ) := by
    rw [hardyTwoInner_sq_toHardyTwo_of_inner hΘ, hΘ0]
  have h21 : hardyTwoInner I2 sqI = (α : ℂ) := by
    rw [← hardyTwoInner_conj_symm, h12, Complex.star_def, Complex.conj_ofReal]
  have h13 : hardyTwoInner sqI o2 = ((α ^ 2 : ℝ) : ℂ) := by
    dsimp only [o2, sqI, I4]
    rw [hardyTwoInner_monomial_zero_right,
      sqToHardyTwo_apply_of_mem _ (mem_ball_self zero_lt_one),
      innerToDiskHardy_apply_zero, hΘ0]
    push_cast; rfl
  have h31 : hardyTwoInner o2 sqI = ((α ^ 2 : ℝ) : ℂ) := by
    rw [← hardyTwoInner_conj_symm, h13, Complex.star_def, Complex.conj_ofReal]
  have h23 : hardyTwoInner I2 o2 = (α : ℂ) := by
    dsimp only [o2, I2, I4]
    rw [hardyTwoInner_monomial_zero_right,
      toHardyTwo_apply_of_mem _ (mem_ball_self zero_lt_one),
      innerToDiskHardy_apply_zero, hΘ0]
  have h32 : hardyTwoInner o2 I2 = (α : ℂ) := by
    rw [← hardyTwoInner_conj_symm, h23, Complex.star_def, Complex.conj_ofReal]
  have hf_inner : ‖f‖ ^ 4 =
      (hardyTwoInner (sqToHardyTwo f) (sqToHardyTwo f)).re := by
    rw [← norm_sqToHardyTwo_sq f, ← Complex.ofReal_re (‖sqToHardyTwo f‖ ^ 2),
      ← hardyTwoInner_self]
  rw [h_decomp] at hf_inner
  simp only [hardyTwoInner_add_left, hardyTwoInner_add_right, hardyTwoInner_sub_left,
    hardyTwoInner_sub_right, hardyTwoInner_smul_left, hardyTwoInner_smul_right,
    h1, h2, h3, h12, h21, h13, h31, h23, h32, Complex.star_def, Complex.conj_ofReal,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
    Complex.ofReal_im] at hf_inner
  have hf_poly : ‖f‖ ^ 4 =
      1 - 4 * (α * β) + 4 * β ^ 2 + 2 * α ^ 2 * β ^ 2 - 4 * (α * β) * β ^ 2 + (β ^ 2) ^ 2 := by
    linear_combination hf_inner
  rw [hαβ, hα_sq, hβ_sq] at hf_poly
  have hf_norm4 : ‖f‖ ^ 4 = (1 / φ) * (1 - φ ^ 2 / 4) := by
    rw [hf_poly]
    field_simp [hφ_pos.ne']
    nlinarith [hφ_sq]
  have hBf_eq_phi : ‖backwardShiftCLM 4 f‖ ^ 4 = φ * ‖f‖ ^ 4 := by
    rw [hBf, hf_norm4]
    field_simp [hφ_pos.ne']
  have h1sub_pos : 0 < 1 - φ ^ 2 / 4 := by
    have hlt2 : φ < 2 := Real.goldenRatio_lt_two
    nlinarith
  have hf_pos : 0 < ‖f‖ := by
    by_contra! hle
    have h0 : ‖f‖ = 0 := le_antisymm hle (norm_nonneg f)
    rw [h0, zero_pow (by norm_num : 4 ≠ 0)] at hf_norm4
    have hrhs_pos : 0 < (1 / φ) * (1 - φ ^ 2 / 4) := mul_pos (one_div_pos.mpr hφ_pos) h1sub_pos
    linarith
  exact ⟨hBf_eq_phi, hf_norm4, hf_pos⟩

private lemma exists_unit_extremal_backwardShiftCLM_four :
    ∃ g : DiskHardySpace 4,
      ‖g‖ = 1 ∧ ‖backwardShiftCLM 4 g‖ = Real.goldenRatio ^ (1 / 4 : ℝ) := by
  let a₀ : ℝ := Real.sqrt (Real.goldenRatio / 2)
  have hΘ := isDiskInnerFunction_diskBlaschkeFactor sqrt_goldenRatio_div_two_mem_ball
  have hΘ0 : diskBlaschkeFactor (a₀ : ℂ) 0 = (a₀ : ℂ) :=
    diskBlaschkeFactor_ofReal_zero (Real.sqrt_nonneg _)
  obtain ⟨hpow, -, hf_pos⟩ := extremal_norm_backwardShiftCLM_four_of_inner hΘ hΘ0
  let f₀ : DiskHardySpace 4 := innerToDiskHardy 4 (diskBlaschkeFactor (a₀ : ℂ)) hΘ -
    (Real.sqrt (1 / (2 * Real.goldenRatio)) : ℂ) • DiskHardySpace.monomial 4 0
  change ‖backwardShiftCLM 4 f₀‖ ^ 4 = Real.goldenRatio * ‖f₀‖ ^ 4 at hpow
  change 0 < ‖f₀‖ at hf_pos
  let g : DiskHardySpace 4 := (‖f₀‖⁻¹ : ℂ) • f₀
  have hg_norm : ‖g‖ = 1 := by
    dsimp only [g]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hf_pos.le,
      inv_mul_cancel₀ hf_pos.ne']
  have hg_B4 : ‖backwardShiftCLM 4 g‖ ^ 4 = Real.goldenRatio := by
    dsimp only [g]
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hf_pos.le,
      mul_pow, hpow, inv_pow]
    field_simp [hf_pos.ne']
  have hg_B : ‖backwardShiftCLM 4 g‖ = Real.goldenRatio ^ (1 / 4 : ℝ) := by
    calc ‖backwardShiftCLM 4 g‖
        = (‖backwardShiftCLM 4 g‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (norm_nonneg _), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
            Real.rpow_one]
      _ = Real.goldenRatio ^ (1 / 4 : ℝ) := by
          rw [show ‖backwardShiftCLM 4 g‖ ^ (4 : ℝ) = ‖backwardShiftCLM 4 g‖ ^ (4 : ℕ) from by
            simpa only [Nat.cast_ofNat] using Real.rpow_natCast _ 4, hg_B4]
  exact ⟨g, hg_norm, hg_B⟩

/-- Exact operator norm of the backward shift on $H^4(\mathbb{D})$:
`‖backwardShiftCLM 4‖ = Real.goldenRatio ^ (1 / 4 : ℝ)` (`Arxiv_NormBH4.tex:99-109, 254-280`). -/
theorem norm_backwardShiftCLM_four :
    ‖backwardShiftCLM 4‖ = Real.goldenRatio ^ (1 / 4 : ℝ) := by
  refine le_antisymm norm_backwardShiftCLM_four_le ?_
  obtain ⟨g, hg1, hBg⟩ := exists_unit_extremal_backwardShiftCLM_four
  have h := (backwardShiftCLM 4).le_opNorm g
  rwa [hg1, mul_one, hBg] at h

/-- Fourth power of the operator norm of the backward shift on $H^4(\mathbb{D})$:
`‖backwardShiftCLM 4‖ ^ 4 = Real.goldenRatio`. -/
theorem norm_backwardShiftCLM_four_pow :
    ‖backwardShiftCLM 4‖ ^ 4 = Real.goldenRatio := by
  rw [norm_backwardShiftCLM_four,
    show (Real.goldenRatio ^ (1 / 4 : ℝ)) ^ (4 : ℕ) =
        (Real.goldenRatio ^ (1 / 4 : ℝ)) ^ (4 : ℝ) from by
      simpa only [Nat.cast_ofNat] using (Real.rpow_natCast _ 4).symm,
    ← Real.rpow_mul Real.goldenRatio_pos.le, show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one]

/-- The backward shift operator `backwardShiftCLM 4` on $H^4(\mathbb{D})$ attains its operator
norm (`lem:NormAttaining`, `Arxiv_NormBH4.tex:254-280`). -/
theorem backwardShiftCLM_four_isNormAttaining :
    ∃ g : DiskHardySpace 4, ‖g‖ = 1 ∧ ‖backwardShiftCLM 4 g‖ = ‖backwardShiftCLM 4‖ := by
  obtain ⟨g, hg1, hBg⟩ := exists_unit_extremal_backwardShiftCLM_four
  exact ⟨g, hg1, by rw [hBg, norm_backwardShiftCLM_four]⟩

end NormAttainment

/-! ### Characterization of All Extremal Functions on $H^4(\mathbb{D})$ -/

section ExtremalCharacterization

private lemma extremal_variational_orthog (g : DiskHardySpace 4) (hg_norm : ‖g‖ = 1)
    (hg_B4 : ‖backwardShiftCLM 4 g‖ ^ 4 = Real.goldenRatio) :
    hardyTwoInner (sqToHardyTwo g) (toHardyTwo g) = 0 := by
  let L : ℂ := hardyTwoInner (sqToHardyTwo g) (toHardyTwo g)
  let o2 : DiskHardySpace 2 := DiskHardySpace.monomial 2 0
  let u : DiskHardySpace 2 := sqToHardyTwo g
  have hu_norm : ‖u‖ = 1 := by dsimp only [u]; rw [norm_sqToHardyTwo, hg_norm, one_pow]
  have hto_le : ‖toHardyTwo g‖ ≤ 1 := (norm_toHardyTwo_le g).trans_eq hg_norm
  have hg0_le : ‖g 0‖ ≤ 1 := by
    simpa [hg_norm] using DiskHardySpace.norm_apply_le g (mem_ball_self zero_lt_one)
  have hpert_le : ∀ a : ℂ, ‖a‖ ≤ 1 →
      ‖g + a • DiskHardySpace.monomial 4 0‖ ^ 4 ≤
        1 + 4 * (star a * L).re + 11 * ‖a‖ ^ 2 := fun a ha ↦ by
    let v : DiskHardySpace 2 := (2 * a) • toHardyTwo g + (a ^ 2) • o2
    have hsq : sqToHardyTwo (g + a • DiskHardySpace.monomial 4 0) = u + v := by
      dsimp only [u, v, o2]
      rw [sqToHardyTwo_add, mulToHardyTwo_smul_right, mulToHardyTwo_monomial_zero_right,
        sqToHardyTwo_smul, sqToHardyTwo_monomial_zero, smul_smul, add_assoc]
    have h_re_inner : 2 * (hardyTwoInner u v).re =
        4 * (star a * L).re + 2 * (star a ^ 2 * (g 0) ^ 2).re := by
      have hin : hardyTwoInner u v =
          2 * (star a * L) + star a ^ 2 * (g 0) ^ 2 := by
        dsimp only [v, o2, L]
        rw [hardyTwoInner_add_right, hardyTwoInner_smul_right, hardyTwoInner_smul_right,
          hardyTwoInner_monomial_zero_right,
          sqToHardyTwo_apply_of_mem g (mem_ball_self zero_lt_one)]
        simp only [star_mul', star_ofNat, star_pow]
        ring
      rw [hin, Complex.add_re, Complex.mul_re, Complex.mul_re]
      simp; ring
    have h_rem : 2 * (star a ^ 2 * (g 0) ^ 2).re ≤ 2 * ‖a‖ ^ 2 := by
      have h2 : ‖star a ^ 2 * (g 0) ^ 2‖ ≤ ‖a‖ ^ 2 := by
        rw [norm_mul, norm_pow, norm_pow, norm_star]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hg0_le)
      linarith [Complex.re_le_norm (star a ^ 2 * (g 0) ^ 2)]
    have hv_norm : ‖v‖ ≤ 3 * ‖a‖ := (norm_add_le _ _).trans <| by
      have h1 : ‖(2 * a) • toHardyTwo g‖ ≤ 2 * ‖a‖ := by
        rw [norm_smul, norm_mul, Complex.norm_ofNat]
        simpa using mul_le_mul_of_nonneg_left hto_le (by positivity : 0 ≤ 2 * ‖a‖)
      have h2 : ‖(a ^ 2) • o2‖ ≤ ‖a‖ := by
        rw [norm_smul, norm_pow, DiskHardySpace.norm_monomial, mul_one, sq]
        exact mul_le_of_le_one_right (norm_nonneg a) ha
      linarith
    have hv_sq : ‖v‖ ^ 2 ≤ 9 * ‖a‖ ^ 2 := by nlinarith [norm_nonneg v, norm_nonneg a]
    rw [← norm_sqToHardyTwo_sq, hsq, norm_add_sq_eq_hardyTwoInner, hu_norm, one_pow, h_re_inner]
    linarith
  have hineq : ∀ a : ℂ, ‖a‖ ≤ 1 → 0 ≤ 4 * (star a * L).re + 11 * ‖a‖ ^ 2 := fun a ha ↦ by
    have hBinv : backwardShiftCLM 4 (g + a • DiskHardySpace.monomial 4 0) =
        backwardShiftCLM 4 g := by
      rw [map_add, map_smul, backwardShiftCLM_monomial_zero, smul_zero, add_zero]
    have hphi : Real.goldenRatio ≤
        Real.goldenRatio * ‖g + a • DiskHardySpace.monomial 4 0‖ ^ 4 := by
      simpa only [hg_B4, hBinv] using
        norm_backwardShiftCLM_four_pow_le (g + a • DiskHardySpace.monomial 4 0)
    have h1_le : 1 ≤ ‖g + a • DiskHardySpace.monomial 4 0‖ ^ 4 :=
      le_of_mul_le_mul_left (by linarith : Real.goldenRatio * 1 ≤ _) Real.goldenRatio_pos
    linarith [hpert_le a ha]
  have hL_le : ‖L‖ ≤ 1 := by
    have hcs := norm_hardyTwoInner_le (sqToHardyTwo g) (toHardyTwo g)
    rw [norm_sqToHardyTwo, hg_norm, one_pow, one_mul] at hcs
    exact hcs.trans hto_le
  let a0 : ℂ := ((-1 / 12 : ℝ) : ℂ) * L
  have ha0_norm : ‖a0‖ ≤ 1 := by
    dsimp only [a0]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num; linarith
  have hre_a0 : (star a0 * L).re = -(1 / 12 : ℝ) * ‖L‖ ^ 2 := by
    dsimp only [a0]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc,
      ← Complex.star_def, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hnorm_a0 : ‖a0‖ ^ 2 = (1 / 144 : ℝ) * ‖L‖ ^ 2 := by
    dsimp only [a0]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    norm_num
  have ha0_ineq := hineq a0 ha0_norm
  rw [hre_a0, hnorm_a0] at ha0_ineq
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg L] : ‖L‖ = 0)

private lemma norm_backwardShiftCLM_four_pow_of_orthog (g : DiskHardySpace 4) (hg_norm : ‖g‖ = 1)
    (hL : hardyTwoInner (sqToHardyTwo g) (toHardyTwo g) = 0) {x : ℝ} (hg0 : g 0 = (x : ℂ)) :
    ‖backwardShiftCLM 4 g‖ ^ 4 =
      1 + 4 * x ^ 2 * ‖toHardyTwo (backwardShiftCLM 4 g)‖ ^ 2 + 3 * x ^ 4 := by
  let o2 := DiskHardySpace.monomial 2 0
  let u := sqToHardyTwo g
  let v := toHardyTwo g
  let c2x : ℂ := ((2 * x : ℝ) : ℂ)
  let cx2 : ℂ := ((x ^ 2 : ℝ) : ℂ)
  have hdecomp : sqToHardyTwo (g - (x : ℂ) • DiskHardySpace.monomial 4 0) =
      (u - c2x • v) + cx2 • o2 := by
    dsimp only [u, v, o2, c2x, cx2]
    rw [sqToHardyTwo_sub, mulToHardyTwo_smul_right, mulToHardyTwo_monomial_zero_right,
      sqToHardyTwo_smul, sqToHardyTwo_monomial_zero, smul_smul]
    push_cast; rfl
  have hnorm_v : ‖v‖ ^ 2 = x ^ 2 + ‖toHardyTwo (backwardShiftCLM 4 g)‖ ^ 2 := by
    have hv := norm_sq_eq_eval_zero_sq_add_backwardShiftCLM_sq v
    dsimp only [v] at hv ⊢
    rwa [toHardyTwo_apply_of_mem g (mem_ball_self zero_lt_one), hg0, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, ← toHardyTwo_backwardShiftCLM] at hv
  have h1 : hardyTwoInner u u = 1 := by rw [hardyTwoInner_self, norm_sqToHardyTwo, hg_norm]; simp
  have h2 : hardyTwoInner v v = ((x ^ 2 + ‖toHardyTwo (backwardShiftCLM 4 g)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hardyTwoInner_self, hnorm_v]
  have h3 : hardyTwoInner o2 o2 = 1 := by
    simp [o2, hardyTwoInner_self, DiskHardySpace.norm_monomial]
  have h12 : hardyTwoInner u v = 0 := hL
  have h21 : hardyTwoInner v u = 0 := by
    rw [← hardyTwoInner_conj_symm, h12, star_zero]
  have h13 : hardyTwoInner u o2 = cx2 := by
    dsimp only [u, o2, cx2]
    rw [hardyTwoInner_monomial_zero_right,
      sqToHardyTwo_apply_of_mem g (mem_ball_self zero_lt_one), hg0]
    push_cast; rfl
  have h31 : hardyTwoInner o2 u = cx2 := by
    rw [← hardyTwoInner_conj_symm, h13, Complex.star_def]; exact Complex.conj_ofReal (x ^ 2)
  have h23 : hardyTwoInner v o2 = (x : ℂ) := by
    dsimp only [v, o2]
    rw [hardyTwoInner_monomial_zero_right,
      toHardyTwo_apply_of_mem g (mem_ball_self zero_lt_one), hg0]
  have h32 : hardyTwoInner o2 v = (x : ℂ) := by
    rw [← hardyTwoInner_conj_symm, h23, Complex.star_def, Complex.conj_ofReal]
  rw [norm_backwardShiftCLM_eq, hg0,
    ← norm_sqToHardyTwo_sq (g - (x : ℂ) • DiskHardySpace.monomial 4 0),
    ← Complex.ofReal_re (‖sqToHardyTwo (g - (x : ℂ) • DiskHardySpace.monomial 4 0)‖ ^ 2),
    ← hardyTwoInner_self, hdecomp]
  simp only [hardyTwoInner_add_left, hardyTwoInner_add_right, hardyTwoInner_sub_left,
    hardyTwoInner_sub_right, hardyTwoInner_smul_left, hardyTwoInner_smul_right, h1, h2, h3,
    h12, h21, h13, h31, h23, h32, Complex.star_def, c2x, cx2, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.one_re, Complex.zero_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_ofReal]
  ring

private lemma extremal_ratFun_eq {x s : ℝ} (hx_pos : 0 < x) (hs_nn : 0 ≤ s)
    (hφ_eq : Real.goldenRatio = 1 + 4 * x ^ 2 * s + 3 * x ^ 4)
    (hcubic_le : x ^ 2 * (x ^ 2 + 2 * s) ^ 2 ≤ (s / 2) * (Real.goldenRatio - s ^ 2)) :
    0 < s ∧ x ^ 2 = (Real.goldenRatio - 1) * s ∧
      s ^ 2 * (3 * Real.goldenRatio + 1) = 1 ∧
      x ^ 2 * (x ^ 2 + 2 * s) ^ 2 = (s / 2) * (Real.goldenRatio - s ^ 2) := by
  have haux3 : 2 * x ^ 6 + 5 * x ^ 4 * s + 4 * x ^ 2 * s ^ 2 + s ^ 3 ≤ s := by
    rw [hφ_eq] at hcubic_le; linarith
  have hs_pos : 0 < s := by
    nlinarith [sq_nonneg x, sq_nonneg s, show (0 : ℝ) < 2 * x ^ 6 by positivity]
  let r : ℝ := x ^ 2 / s
  have hr_pos : 0 < r := div_pos (sq_pos_of_pos hx_pos) hs_pos
  have hx2_eq : x ^ 2 = r * s := by dsimp only [r]; field_simp [hs_pos.ne']
  have hfactor : s * (s ^ 2 * ((r + 1) ^ 2 * (2 * r + 1))) =
      2 * x ^ 6 + 5 * x ^ 4 * s + 4 * x ^ 2 * s ^ 2 + s ^ 3 := by
    rw [show x ^ 6 = (x ^ 2) ^ 3 by ring, show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2_eq]
    ring
  have hs2_le : s ^ 2 * ((r + 1) ^ 2 * (2 * r + 1)) ≤ 1 :=
    le_of_mul_le_mul_left (by rw [hfactor]; linarith :
      s * (s ^ 2 * ((r + 1) ^ 2 * (2 * r + 1))) ≤ s * 1) hs_pos
  have hφ_mul : Real.goldenRatio * ((r + 1) ^ 2 * (2 * r + 1)) =
      (r + 1) ^ 2 * (2 * r + 1) + s ^ 2 * ((r + 1) ^ 2 * (2 * r + 1)) * (4 * r + 3 * r ^ 2) := by
    rw [hφ_eq, show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2_eq]
    ring
  have hid :
      (r - (Real.goldenRatio - 1)) ^ 2 * (2 * (Real.goldenRatio - 1) * r + Real.goldenRatio) =
      (s ^ 2 * ((r + 1) ^ 2 * (2 * r + 1)) - 1) * (4 * r + 3 * r ^ 2) := by
    linarith [goldenRatio_upperBound_ratFun_identity r]
  have hlin_pos : 0 < 2 * (Real.goldenRatio - 1) * r + Real.goldenRatio := by
    nlinarith [one_lt_goldenRatio, Real.goldenRatio_pos]
  have hr_poly_pos : 0 < 4 * r + 3 * r ^ 2 := by positivity
  have hlhs_nn : 0 ≤ (r - (Real.goldenRatio - 1)) ^ 2 *
      (2 * (Real.goldenRatio - 1) * r + Real.goldenRatio) :=
    mul_nonneg (sq_nonneg _) hlin_pos.le
  have hrhs_np : (s ^ 2 * ((r + 1) ^ 2 * (2 * r + 1)) - 1) * (4 * r + 3 * r ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs2_le) hr_poly_pos.le
  have hlhs_zero : (r - (Real.goldenRatio - 1)) ^ 2 *
      (2 * (Real.goldenRatio - 1) * r + Real.goldenRatio) = 0 := by linarith
  have hrhs_zero : (s ^ 2 * ((r + 1) ^ 2 * (2 * r + 1)) - 1) * (4 * r + 3 * r ^ 2) = 0 := by
    linarith
  have hr_sq_zero : (r - (Real.goldenRatio - 1)) ^ 2 = 0 :=
    (mul_eq_zero.mp hlhs_zero).resolve_right hlin_pos.ne'
  have hr_eq : r = Real.goldenRatio - 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr_sq_zero)
  have hs2_den_eq : s ^ 2 * ((r + 1) ^ 2 * (2 * r + 1)) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hrhs_zero).resolve_right hr_poly_pos.ne')
  have hs2_eq : s ^ 2 * (3 * Real.goldenRatio + 1) = 1 := by
    have hden_eq : (r + 1) ^ 2 * (2 * r + 1) = 3 * Real.goldenRatio + 1 := by
      rw [hr_eq, show Real.goldenRatio - 1 + 1 = Real.goldenRatio by ring,
        show 2 * (Real.goldenRatio - 1) + 1 = 2 * Real.goldenRatio - 1 by ring]
      exact goldenRatio_extremal_identities.2.2.1
    rwa [hden_eq] at hs2_den_eq
  have hcubic_eq : x ^ 2 * (x ^ 2 + 2 * s) ^ 2 = (s / 2) * (Real.goldenRatio - s ^ 2) := by
    have haux_eq : 2 * x ^ 6 + 5 * x ^ 4 * s + 4 * x ^ 2 * s ^ 2 + s ^ 3 = s := by
      rw [← hfactor, hs2_den_eq, mul_one]
    rw [hφ_eq]
    linarith
  exact ⟨hs_pos, hr_eq ▸ hx2_eq, hs2_eq, hcubic_eq⟩

private lemma extremal_unit_characterization (g : DiskHardySpace 4) (hg_norm : ‖g‖ = 1)
    (hg_B4 : ‖backwardShiftCLM 4 g‖ ^ 4 = Real.goldenRatio) {x : ℝ} (hx_pos : 0 < x)
    (hg0 : g 0 = (x : ℂ)) :
    ∃ (μ : ℂ) (Θ : ℂ → ℂ) (hΘ : IsDiskInnerFunction Θ),
      Θ 0 = (Real.sqrt (Real.goldenRatio / 2) : ℂ) ∧
        g = μ • (innerToDiskHardy 4 Θ hΘ -
          (Real.sqrt (1 / (2 * Real.goldenRatio)) : ℂ) • DiskHardySpace.monomial 4 0) := by
  have hL := extremal_variational_orthog g hg_norm hg_B4
  set h : DiskHardySpace 4 := backwardShiftCLM 4 g
  set s : ℝ := ‖toHardyTwo h‖ ^ 2
  have hφ_eq : Real.goldenRatio = 1 + 4 * x ^ 2 * s + 3 * x ^ 4 := by
    have hpow := norm_backwardShiftCLM_four_pow_of_orthog g hg_norm hL hg0
    dsimp only [h, s]
    linarith [hg_B4]
  have hh_inner : hardyTwoInner (sqToHardyTwo h) (toHardyTwo (backwardShiftCLM 4 h)) =
      -(((x ^ 3 + 2 * x * s : ℝ) : ℂ)) := by
    have hdec := hardyTwoInner_sq_self_eq g
    rw [hL, hg0, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
      hardyTwoInner_forwardShiftCLM_left, ← toHardyTwo_backwardShiftCLM] at hdec
    dsimp only [h, s] at hdec ⊢
    push_cast at hdec ⊢
    linear_combination -hdec
  have hh_inner_norm :
      ‖hardyTwoInner (sqToHardyTwo h) (toHardyTwo (backwardShiftCLM 4 h))‖ ^ 2 =
        x ^ 2 * (x ^ 2 + 2 * s) ^ 2 := by
    rw [hh_inner, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hcubic_le : x ^ 2 * (x ^ 2 + 2 * s) ^ 2 ≤ (s / 2) * (Real.goldenRatio - s ^ 2) := by
    have hc := cubicBound h
    rw [hh_inner_norm] at hc
    have hsh : ‖h‖ ^ 4 = Real.goldenRatio := hg_B4
    have hs4 : ‖toHardyTwo h‖ ^ 4 = s ^ 2 := by dsimp only [s]; ring
    dsimp only [s] at hc ⊢
    rw [hsh, hs4] at hc
    linarith
  obtain ⟨hs_pos, hx2_eq, hs2_eq, hcubic_eq⟩ :=
    extremal_ratFun_eq hx_pos (sq_nonneg _) hφ_eq hcubic_le
  have hcubic_h_eq :
      ‖hardyTwoInner (sqToHardyTwo h) (toHardyTwo (backwardShiftCLM 4 h))‖ ^ 2 =
        (1 / 2 : ℝ) * ‖toHardyTwo h‖ ^ 2 * (‖h‖ ^ 4 - ‖toHardyTwo h‖ ^ 4) := by
    rw [hh_inner_norm, hg_B4, show ‖toHardyTwo h‖ ^ 4 = s ^ 2 by dsimp only [s]; ring]
    change x ^ 2 * (x ^ 2 + 2 * s) ^ 2 = (1 / 2 : ℝ) * s * (Real.goldenRatio - s ^ 2)
    linarith [hcubic_eq]
  obtain ⟨μ₁, Θ₁, hΘ₁, hh_eq₁⟩ := (cubicBound_eq_iff h).mp hcubic_h_eq
  let α : ℝ := ‖Θ₁ 0‖
  have hα_nn : 0 ≤ α := norm_nonneg _
  have hα_le1 : α ≤ 1 := hΘ₁.norm_le_one (mem_ball_self zero_lt_one)
  let v : ℂ := if Θ₁ 0 = 0 then 1 else (α : ℂ) / Θ₁ 0
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]
    split_ifs with h0
    · exact norm_one
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hα_nn,
        div_self (norm_ne_zero_iff.mpr h0)]
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
  let Θ : ℂ → ℂ := fun z ↦ v * Θ₁ z
  have hΘ : IsDiskInnerFunction Θ := hΘ₁.const_mul hv_norm
  have hΘ0_eq : Θ 0 = (α : ℂ) := by
    dsimp only [Θ, v]
    split_ifs with h0
    · simp [α, h0]
    · exact div_mul_cancel₀ _ h0
  let I4 : DiskHardySpace 4 := innerToDiskHardy 4 Θ hΘ
  have hI4_eq : I4 = v • innerToDiskHardy 4 Θ₁ hΘ₁ := DiskHardySpace.ext fun z hz ↦ by
    rw [DiskHardySpace.smul_apply, innerToDiskHardy_apply_of_mem 4 hΘ hz,
      innerToDiskHardy_apply_of_mem 4 hΘ₁ hz]
  let μ : ℂ := μ₁ * v⁻¹
  have hh_eq : h = μ • backwardShiftCLM 4 I4 := by
    rw [hI4_eq, map_smul, smul_smul, show μ * v = μ₁ by dsimp only [μ]; field_simp [hv_ne],
      ← hh_eq₁]
  have hφ_mu : Real.goldenRatio = ‖μ‖ ^ 4 * (1 - α ^ 4) := by
    have hnorm4 : ‖h‖ ^ 4 = Real.goldenRatio := hg_B4
    rw [hh_eq, norm_smul, mul_pow, norm_backwardShiftCLM_four_inner hΘ, hΘ0_eq,
      Complex.norm_real, Real.norm_of_nonneg hα_nn] at hnorm4
    exact hnorm4.symm
  have hα_lt1 : α < 1 := lt_of_le_of_ne hα_le1 fun hα1 ↦ by
    rw [hα1, one_pow, sub_self, mul_zero] at hφ_mu
    linarith [Real.goldenRatio_pos]
  have h1sub_pos : 0 < 1 - α ^ 2 := by nlinarith
  have hh_inner_mu : hardyTwoInner (sqToHardyTwo h) (toHardyTwo (backwardShiftCLM 4 h)) =
      -(μ ^ 2 * star μ * ((α * (1 - α ^ 2) : ℝ) : ℂ)) := by
    rw [hh_eq, sqToHardyTwo_smul, map_smul, map_smul, toHardyTwo_backwardShiftCLM,
      hardyTwoInner_smul_left, hardyTwoInner_smul_right, hardyTwoInner_backwardShiftCLM_right,
      hardyTwoInner_forwardShiftCLM_sq_backwardShiftCLM_of_inner hΘ, hΘ0_eq,
      Complex.norm_real, Real.norm_of_nonneg hα_nn]
    push_cast; ring
  have hmu_eq_real : μ * (((‖μ‖ ^ 2 * α * (1 - α ^ 2) : ℝ) : ℂ)) =
      ((x ^ 3 + 2 * x * s : ℝ) : ℂ) := by
    have heq := hh_inner_mu.symm.trans hh_inner
    have hneg := congrArg Neg.neg heq
    simp only [neg_neg] at hneg
    have hms : μ * star μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hleft : μ ^ 2 * star μ * ((α * (1 - α ^ 2) : ℝ) : ℂ) =
        μ * (((‖μ‖ ^ 2 * α * (1 - α ^ 2) : ℝ) : ℂ)) := by
      calc μ ^ 2 * star μ * ((α * (1 - α ^ 2) : ℝ) : ℂ)
          = μ * (μ * star μ) * ((α * (1 - α ^ 2) : ℝ) : ℂ) := by ring
        _ = μ * ((‖μ‖ ^ 2 : ℝ) : ℂ) * ((α * (1 - α ^ 2) : ℝ) : ℂ) := by rw [hms]
        _ = μ * (((‖μ‖ ^ 2 * α * (1 - α ^ 2) : ℝ) : ℂ)) := by push_cast; ring
    rwa [← hleft]
  set K : ℝ := x ^ 3 + 2 * x * s
  set c : ℝ := ‖μ‖ ^ 2 * α * (1 - α ^ 2)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    rw [hc0, Complex.ofReal_zero, mul_zero] at hmu_eq_real
    have hK0 : K = 0 := Complex.ofReal_inj.mp hmu_eq_real.symm
    linarith
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hc_pos : 0 < c := lt_of_le_of_ne hc_nn hc_ne.symm
  have hα_pos : 0 < α := by
    by_contra! hle
    have h0 : α = 0 := le_antisymm hle hα_nn
    simp [c, h0] at hc_pos
  set μ_r : ℝ := K / c
  have hμr_pos : 0 < μ_r := div_pos hK_pos hc_pos
  have hμ_eq : μ = (μ_r : ℂ) := by
    have hc_c_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    dsimp only [μ_r]
    push_cast
    rw [eq_div_iff hc_c_ne]
    exact hmu_eq_real
  have hnorm_μ : ‖μ‖ = μ_r := by
    rw [hμ_eq, Complex.norm_real, Real.norm_of_nonneg hμr_pos.le]
  rw [hnorm_μ] at hφ_mu
  have hs_mu : s = μ_r ^ 2 * (1 - α ^ 2) := by
    dsimp only [s]
    rw [hh_eq, hμ_eq, map_smul, norm_smul, mul_pow,
      norm_toHardyTwo_backwardShiftCLM_four_inner hΘ, hΘ0_eq]
    simp only [Complex.norm_real, Real.norm_of_nonneg hμr_pos.le, Real.norm_of_nonneg hα_nn]
  have hs2_mu : μ_r ^ 4 * (1 - α ^ 2) ^ 2 * (3 * Real.goldenRatio + 1) = 1 := by
    have hsq : s ^ 2 = μ_r ^ 4 * (1 - α ^ 2) ^ 2 := by rw [hs_mu]; ring
    rwa [hsq] at hs2_eq
  have h_cross : 1 + α ^ 2 = Real.goldenRatio * (1 - α ^ 2) * (3 * Real.goldenRatio + 1) := by
    calc 1 + α ^ 2
        = 1 * (1 + α ^ 2) := (one_mul _).symm
      _ = (μ_r ^ 4 * (1 - α ^ 2) ^ 2 * (3 * Real.goldenRatio + 1)) * (1 + α ^ 2) := by
          rw [hs2_mu]
      _ = (μ_r ^ 4 * (1 - α ^ 4)) * (1 - α ^ 2) * (3 * Real.goldenRatio + 1) := by ring
      _ = Real.goldenRatio * (1 - α ^ 2) * (3 * Real.goldenRatio + 1) := by rw [← hφ_mu]
  have hα_sq : α ^ 2 = Real.goldenRatio / 2 := by
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hpos4 : 0 < 4 * Real.goldenRatio + 4 := by linarith [Real.goldenRatio_pos]
    revert h_cross hsq hpos4
    generalize Real.goldenRatio = φ
    intro h_cross hsq hpos4
    have hlin : (4 * φ + 4) * (α ^ 2 - φ / 2) = 0 := by
      linear_combination h_cross - (3 * α ^ 2 - 1) * hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hpos4.ne')
  have hα_eq : α = Real.sqrt (Real.goldenRatio / 2) := by
    rw [← hα_sq, Real.sqrt_sq hα_nn]
  have hΘ0 : Θ 0 = (Real.sqrt (Real.goldenRatio / 2) : ℂ) := by
    rw [hΘ0_eq, hα_eq]
  let β : ℝ := Real.sqrt (1 / (2 * Real.goldenRatio))
  have hβ_nn : 0 ≤ β := Real.sqrt_nonneg _
  have hβ_sq : β ^ 2 = 1 / (2 * Real.goldenRatio) := Real.sq_sqrt (by positivity)
  have hαβ : α * β = 1 / 2 := by
    rw [hα_eq, show β = Real.sqrt (1 / (2 * Real.goldenRatio)) from rfl,
      ← Real.sqrt_mul (by positivity : 0 ≤ Real.goldenRatio / 2),
      show (Real.goldenRatio / 2) * (1 / (2 * Real.goldenRatio)) = (1 / 2 : ℝ) ^ 2 by
        field_simp [Real.goldenRatio_pos.ne']]
    exact Real.sqrt_sq (by norm_num)
  have hx_sq_cand : x ^ 2 = (μ_r * (α - β)) ^ 2 := by
    have hs_val : ‖toHardyTwo h‖ ^ 2 = μ_r ^ 2 * (1 - Real.goldenRatio / 2) := by
      change s = μ_r ^ 2 * (1 - Real.goldenRatio / 2)
      rw [hs_mu, hα_sq]
    have hx_val : x ^ 2 = μ_r ^ 2 * ((Real.goldenRatio - 1) * (1 - Real.goldenRatio / 2)) := by
      rw [hx2_eq, hs_val]; ring
    rw [hx_val]
    have hcoeff : (Real.goldenRatio - 1) * (1 - Real.goldenRatio / 2) =
        α ^ 2 - 2 * (α * β) + β ^ 2 := by
      rw [hα_sq, hαβ, hβ_sq]
      have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
      have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
      revert hpos hsq
      generalize Real.goldenRatio = φ
      intro hpos hsq
      field_simp [hpos.ne']
      linear_combination -(φ - 1) * hsq
    linear_combination μ_r ^ 2 * hcoeff
  have hβ_lt_α : β < α := by
    have hlt_sq : β ^ 2 < α ^ 2 := by
      rw [hα_sq, hβ_sq]
      have h1 : (1 : ℝ) < Real.goldenRatio := one_lt_goldenRatio
      have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
      revert h1 hpos
      generalize Real.goldenRatio = φ
      intro h1 hpos
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hα_nn hlt_sq
  have hcand_pos : 0 < μ_r * (α - β) := mul_pos hμr_pos (sub_pos.mpr hβ_lt_α)
  have hx_eq : x = μ_r * (α - β) :=
    (sq_eq_sq₀ hx_pos.le hcand_pos.le).mp hx_sq_cand
  let f_cand : DiskHardySpace 4 :=
    (μ_r : ℂ) • (I4 - (β : ℂ) • DiskHardySpace.monomial 4 0)
  have hB_cand : backwardShiftCLM 4 f_cand = backwardShiftCLM 4 g := by
    dsimp only [f_cand]
    rw [map_smul, map_sub, map_smul, backwardShiftCLM_monomial_zero, smul_zero, sub_zero,
      ← hμ_eq, ← hh_eq]
  have hf_cand0 : f_cand 0 = g 0 := by
    dsimp only [f_cand]
    rw [DiskHardySpace.smul_apply, DiskHardySpace.sub_apply, DiskHardySpace.smul_apply,
      DiskHardySpace.monomial_apply_of_mem 0 (mem_ball_self zero_lt_one), pow_zero, mul_one,
      innerToDiskHardy_apply_zero, hΘ0, ← hα_eq, hg0, hx_eq]
    push_cast; ring
  have hg_eq : g = f_cand := by
    have hS : forwardShiftCLM 4 (backwardShiftCLM 4 g) =
        forwardShiftCLM 4 (backwardShiftCLM 4 f_cand) := congrArg (forwardShiftCLM 4) hB_cand.symm
    rw [forwardShiftCLM_backwardShiftCLM_apply g,
      forwardShiftCLM_backwardShiftCLM_apply f_cand, hf_cand0] at hS
    exact sub_left_inj.mp hS
  exact ⟨(μ_r : ℂ), Θ, hΘ, hΘ0, hg_eq⟩

/-- Complete characterization of extremal functions for `backwardShiftCLM 4` on
$H^4(\mathbb{D})$ (`Arxiv_NormBH4.tex:282-318`):
`‖B f‖ ^ 4 = φ * ‖f‖ ^ 4` if and only if `f = μ • (I - √(1 / (2φ)) • 1)` for some `μ : ℂ` and
inner function `I` with `I 0 = √(φ / 2)`. -/
theorem extremal_backwardShiftCLM_four_iff (f : DiskHardySpace 4) :
    ‖backwardShiftCLM 4 f‖ ^ 4 = Real.goldenRatio * ‖f‖ ^ 4 ↔
      ∃ (μ : ℂ) (Θ : ℂ → ℂ) (hΘ : IsDiskInnerFunction Θ),
        Θ 0 = (Real.sqrt (Real.goldenRatio / 2) : ℂ) ∧
          f = μ • (innerToDiskHardy 4 Θ hΘ -
            (Real.sqrt (1 / (2 * Real.goldenRatio)) : ℂ) • DiskHardySpace.monomial 4 0) := by
  constructor
  · intro heq
    by_cases hf0 : f = 0
    · subst hf0
      let a₀ : ℝ := Real.sqrt (Real.goldenRatio / 2)
      have hΘ := isDiskInnerFunction_diskBlaschkeFactor sqrt_goldenRatio_div_two_mem_ball
      exact ⟨0, diskBlaschkeFactor (a₀ : ℂ), hΘ,
        diskBlaschkeFactor_ofReal_zero (Real.sqrt_nonneg _), (zero_smul ℂ _).symm⟩
    · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      let f₁ : DiskHardySpace 4 := (‖f‖⁻¹ : ℂ) • f
      have hf₁_norm : ‖f₁‖ = 1 := by
        dsimp only [f₁]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hf_pos.le,
          inv_mul_cancel₀ hf_pos.ne']
      let u₀ : ℂ := if f₁ 0 = 0 then 1 else ((‖f₁ 0‖ : ℂ) / f₁ 0)
      have hu₀_norm : ‖u₀‖ = 1 := by
        dsimp only [u₀]
        split_ifs with h0
        · exact norm_one
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr h0)]
      have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀_norm]; exact one_ne_zero)
      let g : DiskHardySpace 4 := u₀ • f₁
      have hg_norm : ‖g‖ = 1 := by dsimp only [g]; rw [norm_smul, hu₀_norm, hf₁_norm, mul_one]
      have hg_B4 : ‖backwardShiftCLM 4 g‖ ^ 4 = Real.goldenRatio := by
        dsimp only [g, f₁]
        rw [map_smul, map_smul, norm_smul, norm_smul, hu₀_norm, one_mul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg hf_pos.le, mul_pow, heq, inv_pow]
        field_simp [hf_pos.ne']
      let x : ℝ := ‖f₁ 0‖
      have hg0 : g 0 = (x : ℂ) := by
        dsimp only [g, u₀, x]
        rw [DiskHardySpace.smul_apply]
        split_ifs with h0
        · simp [h0]
        · rw [div_mul_cancel₀ _ h0]
      have hx_pos : 0 < x := by
        refine lt_of_le_of_ne (norm_nonneg _) fun hx0 ↦ ?_
        have hg0_zero : g 0 = 0 := by rw [hg0, ← hx0, Complex.ofReal_zero]
        have hBg1 : ‖backwardShiftCLM 4 g‖ ^ 4 = 1 := by
          rw [norm_backwardShiftCLM_eq, hg0_zero, zero_smul, sub_zero, hg_norm, one_pow]
        linarith [one_lt_goldenRatio]
      obtain ⟨μg, Θ, hΘ, hΘ0, hg_eq⟩ :=
        extremal_unit_characterization g hg_norm hg_B4 hx_pos hg0
      have hf_eq : f = ((‖f‖ : ℂ) * u₀⁻¹ * μg) • (innerToDiskHardy 4 Θ hΘ -
          (Real.sqrt (1 / (2 * Real.goldenRatio)) : ℂ) • DiskHardySpace.monomial 4 0) := by
        calc f = ((‖f‖ : ℂ) * u₀⁻¹) • g := by
              dsimp only [g, f₁]
              rw [smul_smul, smul_smul]
              have hf_c : (‖f‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_pos.ne'
              rw [show ((‖f‖ : ℂ) * u₀⁻¹ * u₀ * (‖f‖⁻¹ : ℂ)) = 1 by field_simp [hf_c, hu₀_ne],
                one_smul]
          _ = ((‖f‖ : ℂ) * u₀⁻¹ * μg) • (innerToDiskHardy 4 Θ hΘ -
              (Real.sqrt (1 / (2 * Real.goldenRatio)) : ℂ) • DiskHardySpace.monomial 4 0) := by
              rw [hg_eq, smul_smul]
      exact ⟨(‖f‖ : ℂ) * u₀⁻¹ * μg, Θ, hΘ, hΘ0, hf_eq⟩
  · rintro ⟨μ, Θ, hΘ, hΘ0, rfl⟩
    obtain ⟨hpow, -, -⟩ := extremal_norm_backwardShiftCLM_four_of_inner hΘ hΘ0
    set f₀ := innerToDiskHardy 4 Θ hΘ -
      (Real.sqrt (1 / (2 * Real.goldenRatio)) : ℂ) • DiskHardySpace.monomial 4 0
    change ‖backwardShiftCLM 4 f₀‖ ^ 4 = Real.goldenRatio * ‖f₀‖ ^ 4 at hpow
    rw [map_smul, norm_smul, norm_smul, mul_pow, mul_pow, hpow]
    ring

/-- Pointwise sharp norm inequality for the backward shift on $H^4(\mathbb{D})$ (`thm:NormH4`,
`Arxiv_NormBH4.tex:99-109`): `‖backwardShiftCLM 4 f‖ ≤ Real.goldenRatio ^ (1 / 4 : ℝ) * ‖f‖`. -/
theorem norm_backwardShiftCLM_four_apply_le (f : DiskHardySpace 4) :
    ‖backwardShiftCLM 4 f‖ ≤ Real.goldenRatio ^ (1 / 4 : ℝ) * ‖f‖ := by
  calc ‖backwardShiftCLM 4 f‖ ≤ ‖backwardShiftCLM 4‖ * ‖f‖ := (backwardShiftCLM 4).le_opNorm f
    _ = Real.goldenRatio ^ (1 / 4 : ℝ) * ‖f‖ := by rw [norm_backwardShiftCLM_four]

/-- Equality characterization for `norm_backwardShiftCLM_four_apply_le` (`thm:NormH4`,
`Arxiv_NormBH4.tex:99-109`). -/
theorem norm_backwardShiftCLM_four_apply_eq_iff (f : DiskHardySpace 4) :
    ‖backwardShiftCLM 4 f‖ = Real.goldenRatio ^ (1 / 4 : ℝ) * ‖f‖ ↔
      ∃ (μ : ℂ) (Θ : ℂ → ℂ) (hΘ : IsDiskInnerFunction Θ),
        Θ 0 = (Real.sqrt (Real.goldenRatio / 2) : ℂ) ∧
          f = μ • (innerToDiskHardy 4 Θ hΘ -
            (Real.sqrt (1 / (2 * Real.goldenRatio)) : ℂ) • DiskHardySpace.monomial 4 0) := by
  have hrhs_nn : 0 ≤ Real.goldenRatio ^ (1 / 4 : ℝ) * ‖f‖ :=
    mul_nonneg (Real.rpow_nonneg Real.goldenRatio_pos.le _) (norm_nonneg f)
  have hpow4 : (Real.goldenRatio ^ (1 / 4 : ℝ) * ‖f‖) ^ 4 = Real.goldenRatio * ‖f‖ ^ 4 := by
    rw [mul_pow, show (Real.goldenRatio ^ (1 / 4 : ℝ)) ^ (4 : ℕ) =
        (Real.goldenRatio ^ (1 / 4 : ℝ)) ^ (4 : ℝ) from by
      simpa only [Nat.cast_ofNat] using (Real.rpow_natCast _ 4).symm,
      ← Real.rpow_mul Real.goldenRatio_pos.le, show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one]
  rw [← sq_eq_sq₀ (norm_nonneg _) hrhs_nn, ← sq_eq_sq₀ (sq_nonneg _) (sq_nonneg _),
    show (‖backwardShiftCLM 4 f‖ ^ 2) ^ 2 = ‖backwardShiftCLM 4 f‖ ^ 4 by ring,
    show ((Real.goldenRatio ^ (1 / 4 : ℝ) * ‖f‖) ^ 2) ^ 2 =
      (Real.goldenRatio ^ (1 / 4 : ℝ) * ‖f‖) ^ 4 by ring,
    hpow4]
  exact extremal_backwardShiftCLM_four_iff f

end ExtremalCharacterization

end Papers.arxiv_2605_10469
