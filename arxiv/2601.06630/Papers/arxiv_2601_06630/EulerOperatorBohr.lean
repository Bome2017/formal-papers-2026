module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sujoy Majumder,
   Nabadwip Sarkar, "Sharp Bohr-Rogosinski radii for Schwarz functions and Euler operators in
   C^n", arXiv:2601.06630v1, https://arxiv.org/abs/2601.06630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06630.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Euler-Operator Bohr Inequality (Theorem 2.4 and Theorem E)

Formalization of Theorem 2.4 (`eulerBohrSum_le_one` and `eulerBohrSum_le_one_of_le_paper`),
its univariate specialization Theorem E (`theoremE_finOne` and `theoremE_finOne_of_le_paper`),
1D sharpness at the positive critical root `eulerXiRadius lam`, and the non-sharpness results
for `0 < lam < 1 / 2` at `eulerStarRadius` and for dimension `2 ≤ n` from
M. B. Ahamed, S. Majumder, and N. Sarkar, *"Sharp Bohr-Rogosinski radii for Schwarz functions
and Euler operators in $\mathbb{C}^n$"* (`arXiv:2601.06630v1`).
-/

public section

open Filter Finset Metric Set Topology

namespace Papers.arxiv_2601_06630

/-! ### Section 1: Auxiliary Polynomials and Critical Radii -/

section Radii

/-- The critical polynomial
`2 * lam * ρ ^ 4 + (4 * lam - 1) * ρ ^ 3 + (2 * lam - 1) * ρ ^ 2 + 3 * ρ - 1`
governing the Euler-operator Bohr radius. -/
def eulerXiPoly (lam ρ : ℝ) : ℝ :=
  2 * lam * ρ ^ 4 + (4 * lam - 1) * ρ ^ 3 + (2 * lam - 1) * ρ ^ 2 + 3 * ρ - 1

/-- Definitional expansion of `eulerXiPoly`. -/
theorem eulerXiPoly_def (lam ρ : ℝ) :
    eulerXiPoly lam ρ =
      2 * lam * ρ ^ 4 + (4 * lam - 1) * ρ ^ 3 + (2 * lam - 1) * ρ ^ 2 + 3 * ρ - 1 := by
  rw [eulerXiPoly]

/-- Evaluation lemma for `eulerXiPoly`. -/
@[simp, grind =]
theorem eulerXiPoly_apply (lam ρ : ℝ) :
    eulerXiPoly lam ρ =
      2 * lam * ρ ^ 4 + (4 * lam - 1) * ρ ^ 3 + (2 * lam - 1) * ρ ^ 2 + 3 * ρ - 1 := by
  rw [eulerXiPoly]

/-- The auxiliary polynomial `ρ ^ 4 + ρ ^ 3 + 3 * ρ - 1` obtained at `lam = 1 / 2`. -/
def eulerWPoly (ρ : ℝ) : ℝ :=
  ρ ^ 4 + ρ ^ 3 + 3 * ρ - 1

/-- Definitional expansion of `eulerWPoly`. -/
theorem eulerWPoly_def (ρ : ℝ) :
    eulerWPoly ρ = ρ ^ 4 + ρ ^ 3 + 3 * ρ - 1 := by
  rw [eulerWPoly]

/-- Evaluation lemma for `eulerWPoly`. -/
@[simp, grind =]
theorem eulerWPoly_apply (ρ : ℝ) :
    eulerWPoly ρ = ρ ^ 4 + ρ ^ 3 + 3 * ρ - 1 := by
  rw [eulerWPoly]

/-- At `lam = 1 / 2`, `eulerXiPoly (1 / 2)` coincides with `eulerWPoly`. -/
theorem eulerXiPoly_half : eulerXiPoly (1 / 2) = eulerWPoly := by
  funext ρ
  rw [eulerXiPoly_apply, eulerWPoly_apply]
  ring

private lemma sqrt_two_sub_one_pos : 0 < Real.sqrt 2 - 1 := by
  have h : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

private lemma sqrt_two_sub_one_lt_half : Real.sqrt 2 - 1 < 1 / 2 := by
  have h : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

private lemma sqrt_two_sub_one_lt_one : Real.sqrt 2 - 1 < 1 := by
  linarith [sqrt_two_sub_one_lt_half]

private lemma eulerXiPoly_decomp (lam ρ : ℝ) :
    eulerXiPoly lam ρ = 2 * lam * (ρ * (ρ + 1)) ^ 2 + (-ρ ^ 3 - ρ ^ 2 + 3 * ρ - 1) := by
  rw [eulerXiPoly_apply]
  ring

private lemma eulerXiPoly_zero (lam : ℝ) : eulerXiPoly lam 0 = -1 := by
  rw [eulerXiPoly_apply]
  ring

private lemma eulerXiPoly_sqrt_two_sub_one {lam : ℝ} (hlam : 0 < lam) :
    0 < eulerXiPoly lam (Real.sqrt 2 - 1) := by
  let r : ℝ := Real.sqrt 2 - 1
  have hr_pos : 0 < r := sqrt_two_sub_one_pos
  have hcubic : -r ^ 3 - r ^ 2 + 3 * r - 1 = 0 := by
    have hr1 : (r + 1) ^ 2 = 2 := by
      dsimp [r]
      rw [sub_add_cancel, Real.sq_sqrt (by norm_num)]
    calc -r ^ 3 - r ^ 2 + 3 * r - 1
        = (1 - r) * ((r + 1) ^ 2 - 2) := by ring
      _ = 0 := by rw [hr1, sub_self, mul_zero]
  rw [eulerXiPoly_decomp, hcubic, add_zero]
  have hrp : 0 < r * (r + 1) := by positivity
  positivity

private lemma cubic_piece_strictMono {ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ ρ₁) (h12 : ρ₁ < ρ₂)
    (h2 : ρ₂ ≤ Real.sqrt 2 - 1) :
    -ρ₁ ^ 3 - ρ₁ ^ 2 + 3 * ρ₁ - 1 < -ρ₂ ^ 3 - ρ₂ ^ 2 + 3 * ρ₂ - 1 := by
  have hρ₂_lt : ρ₂ < 1 / 2 := h2.trans_lt sqrt_two_sub_one_lt_half
  have hρ₁_lt : ρ₁ < 1 / 2 := h12.trans hρ₂_lt
  have hdiff : (-ρ₂ ^ 3 - ρ₂ ^ 2 + 3 * ρ₂ - 1) - (-ρ₁ ^ 3 - ρ₁ ^ 2 + 3 * ρ₁ - 1) =
      (ρ₂ - ρ₁) * (3 - (ρ₁ + ρ₂) - (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2)) := by
    ring
  have hfac : 0 < 3 - (ρ₁ + ρ₂) - (ρ₁ ^ 2 + ρ₁ * ρ₂ + ρ₂ ^ 2) := by
    nlinarith [sq_nonneg ρ₁, sq_nonneg ρ₂]
  linarith [mul_pos (sub_pos.mpr h12) hfac]

/-- For every `0 < lam`, `eulerXiPoly lam` is strictly increasing on `[0, √2 - 1]`. -/
theorem eulerXiPoly_strictMonoOn {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (eulerXiPoly lam) (Set.Icc 0 (Real.sqrt 2 - 1)) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ h12
  rw [eulerXiPoly_decomp, eulerXiPoly_decomp]
  have hprod : ρ₁ * (ρ₁ + 1) < ρ₂ * (ρ₂ + 1) := by nlinarith [hρ₁.1]
  have hsq : (ρ₁ * (ρ₁ + 1)) ^ 2 < (ρ₂ * (ρ₂ + 1)) ^ 2 := by
    have h0 : 0 ≤ ρ₁ * (ρ₁ + 1) := by nlinarith [hρ₁.1]
    nlinarith
  have hlead : 2 * lam * (ρ₁ * (ρ₁ + 1)) ^ 2 < 2 * lam * (ρ₂ * (ρ₂ + 1)) ^ 2 := by
    gcongr
  exact add_lt_add hlead (cubic_piece_strictMono hρ₁.1 h12 hρ₂.2)

/-- `eulerWPoly` is strictly increasing on `[0, √2 - 1]`. -/
theorem eulerWPoly_strictMonoOn : StrictMonoOn eulerWPoly (Set.Icc 0 (Real.sqrt 2 - 1)) := by
  rw [← eulerXiPoly_half]
  exact eulerXiPoly_strictMonoOn (by norm_num)

private lemma eulerXiPoly_continuous (lam : ℝ) : Continuous (eulerXiPoly lam) := by
  have heq : eulerXiPoly lam = fun ρ : ℝ ↦
      2 * lam * ρ ^ 4 + (4 * lam - 1) * ρ ^ 3 + (2 * lam - 1) * ρ ^ 2 + 3 * ρ - 1 :=
    funext (eulerXiPoly_apply lam)
  rw [heq]
  fun_prop

private lemma exists_eulerXiRadius {lam : ℝ} (hlam : 0 < lam) :
    ∃ r ∈ Set.Ioo 0 (Real.sqrt 2 - 1), eulerXiPoly lam r = 0 := by
  have hmem0 : (0 : ℝ) ∈ Set.Icc (eulerXiPoly lam 0) (eulerXiPoly lam (Real.sqrt 2 - 1)) :=
    ⟨by rw [eulerXiPoly_zero]; norm_num, (eulerXiPoly_sqrt_two_sub_one hlam).le⟩
  have hivt := intermediate_value_Icc sqrt_two_sub_one_pos.le
    (eulerXiPoly_continuous lam).continuousOn hmem0
  rcases hivt with ⟨r, hr_icc, hr_eq⟩
  refine ⟨r, ⟨?_, ?_⟩, hr_eq⟩
  · refine lt_of_le_of_ne hr_icc.1 fun hr0 ↦ ?_
    rw [← hr0, eulerXiPoly_zero] at hr_eq
    norm_num at hr_eq
  · refine lt_of_le_of_ne hr_icc.2 fun hrt ↦ ?_
    have hpos := eulerXiPoly_sqrt_two_sub_one hlam
    rw [← hrt, hr_eq] at hpos
    exact lt_irrefl 0 hpos

/-- The unique positive root `r_λ` of `eulerXiPoly lam` in `(0, √2 - 1)` for `0 < lam`. -/
noncomputable def eulerXiRadius (lam : ℝ) : ℝ :=
  if h : 0 < lam then Classical.choose (exists_eulerXiRadius h) else 0

/-- For `0 < lam`, `eulerXiRadius lam` lies in `(0, √2 - 1)`. -/
theorem eulerXiRadius_mem_Ioo {lam : ℝ} (hlam : 0 < lam) :
    eulerXiRadius lam ∈ Set.Ioo 0 (Real.sqrt 2 - 1) := by
  rw [eulerXiRadius, dite_eq_left hlam]
  exact (Classical.choose_spec (exists_eulerXiRadius hlam)).1

/-- For `0 < lam`, `eulerXiRadius lam` is a root of `eulerXiPoly lam`. -/
theorem eulerXiPoly_eq_zero {lam : ℝ} (hlam : 0 < lam) :
    eulerXiPoly lam (eulerXiRadius lam) = 0 := by
  rw [eulerXiRadius, dite_eq_left hlam]
  exact (Classical.choose_spec (exists_eulerXiRadius hlam)).2

/-- Uniqueness of `eulerXiRadius lam` in `(0, √2 - 1)` for `0 < lam`. -/
theorem eulerXiRadius_eq_of_mem_Ioo {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo 0 (Real.sqrt 2 - 1)) (h0 : eulerXiPoly lam r = 0) :
    r = eulerXiRadius lam :=
  (eulerXiPoly_strictMonoOn hlam).injOn (Set.Ioo_subset_Icc_self hr)
    (Set.Ioo_subset_Icc_self (eulerXiRadius_mem_Ioo hlam))
    (h0.trans (eulerXiPoly_eq_zero hlam).symm)

/-- For `0 < lam` and `ρ ∈ [0, eulerXiRadius lam]`, `eulerXiPoly lam ρ ≤ 0`. -/
theorem eulerXiPoly_nonpos_of_le {lam ρ : ℝ} (hlam : 0 < lam) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ eulerXiRadius lam) : eulerXiPoly lam ρ ≤ 0 := by
  have hr := eulerXiRadius_mem_Ioo hlam
  have hmono := (eulerXiPoly_strictMonoOn hlam).monotoneOn
  have hle := hmono ⟨hρ0, hρ.trans hr.2.le⟩ ⟨hr.1.le, hr.2.le⟩ hρ
  rwa [eulerXiPoly_eq_zero hlam] at hle

/-- For `0 < lam` and `ρ ∈ (eulerXiRadius lam, 1)`, `0 < eulerXiPoly lam ρ`. -/
theorem eulerXiPoly_pos_of_gt {lam ρ : ℝ} (hlam : 0 < lam) (hρ : eulerXiRadius lam < ρ)
    (hρ1 : ρ < 1) : 0 < eulerXiPoly lam ρ := by
  have hr := eulerXiRadius_mem_Ioo hlam
  by_cases hrt : ρ ≤ Real.sqrt 2 - 1
  · have hlt := eulerXiPoly_strictMonoOn hlam ⟨hr.1.le, hr.2.le⟩ ⟨hr.1.le.trans hρ.le, hrt⟩ hρ
    rwa [eulerXiPoly_eq_zero hlam] at hlt
  · have hgt : Real.sqrt 2 - 1 < ρ := lt_of_not_ge hrt
    have hρ_pos : 0 < ρ := sqrt_two_sub_one_pos.trans hgt
    have hid : eulerXiPoly lam ρ =
        2 * lam * (ρ * (ρ + 1)) ^ 2 + (1 - ρ) * ((ρ + 1) ^ 2 - 2) := by
      rw [eulerXiPoly_apply]
      ring
    have hsq2 : 2 < (ρ + 1) ^ 2 := by
      have h1 : Real.sqrt 2 < ρ + 1 := by linarith
      calc (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        _ < (ρ + 1) ^ 2 := by gcongr
    have hlead : 0 < 2 * lam * (ρ * (ρ + 1)) ^ 2 := by positivity
    have hrem : 0 < (1 - ρ) * ((ρ + 1) ^ 2 - 2) := mul_pos (sub_pos.mpr hρ1) (sub_pos.mpr hsq2)
    linarith

/-- Strict antitonicity of `eulerXiRadius` on `(0, ∞)`. -/
theorem eulerXiRadius_lt_of_lt {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h12 : lam₁ < lam₂) :
    eulerXiRadius lam₂ < eulerXiRadius lam₁ := by
  have h2 : 0 < lam₂ := h1.trans h12
  have hr₂ := eulerXiRadius_mem_Ioo h2
  have hneg : eulerXiPoly lam₁ (eulerXiRadius lam₂) < 0 := by
    have hdiff : eulerXiPoly lam₁ (eulerXiRadius lam₂) =
        eulerXiPoly lam₂ (eulerXiRadius lam₂) -
          2 * (lam₂ - lam₁) * (eulerXiRadius lam₂ * (eulerXiRadius lam₂ + 1)) ^ 2 := by
      rw [eulerXiPoly_apply, eulerXiPoly_apply]
      ring
    rw [hdiff, eulerXiPoly_eq_zero h2, zero_sub]
    have hpos : 0 < 2 * (lam₂ - lam₁) * (eulerXiRadius lam₂ * (eulerXiRadius lam₂ + 1)) ^ 2 := by
      have hsub : 0 < lam₂ - lam₁ := sub_pos.mpr h12
      have hp : 0 < eulerXiRadius lam₂ * (eulerXiRadius lam₂ + 1) := by
        nlinarith [hr₂.1]
      positivity
    linarith
  by_contra hle
  push Not at hle
  have hnonneg : 0 ≤ eulerXiPoly lam₁ (eulerXiRadius lam₂) := by
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [← heq, eulerXiPoly_eq_zero h1]
    · exact (eulerXiPoly_pos_of_gt h1 hgt (hr₂.2.trans sqrt_two_sub_one_lt_one)).le
  linarith

/-- Antitonicity of `eulerXiRadius` on `(0, ∞)`. -/
theorem eulerXiRadius_le_of_le {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h12 : lam₁ ≤ lam₂) :
    eulerXiRadius lam₂ ≤ eulerXiRadius lam₁ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · exact (eulerXiRadius_lt_of_lt h1 hlt).le

/-- The special critical root `r_* = eulerXiRadius (1 / 2)` of `eulerWPoly`. -/
noncomputable def eulerStarRadius : ℝ :=
  eulerXiRadius (1 / 2)

/-- Definitional expansion of `eulerStarRadius`. -/
theorem eulerStarRadius_def : eulerStarRadius = eulerXiRadius (1 / 2) := by
  rw [eulerStarRadius]

/-- `eulerStarRadius` lies in `(0, √2 - 1)`. -/
theorem eulerStarRadius_mem_Ioo : eulerStarRadius ∈ Set.Ioo 0 (Real.sqrt 2 - 1) :=
  eulerXiRadius_mem_Ioo (by norm_num)

/-- `eulerStarRadius` is a root of `eulerWPoly`. -/
theorem eulerWPoly_eulerStarRadius : eulerWPoly eulerStarRadius = 0 := by
  rw [← eulerXiPoly_half, eulerStarRadius_def]
  exact eulerXiPoly_eq_zero (by norm_num)

/-- Numerical enclosure `0.319 < eulerStarRadius < 0.320`. -/
theorem eulerStarRadius_bounds : 319 / 1000 < eulerStarRadius ∧ eulerStarRadius < 320 / 1000 := by
  have hhi_lt : (320 / 1000 : ℝ) < Real.sqrt 2 - 1 := by
    have h : (33 / 25 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hw_lo : eulerWPoly (319 / 1000) < 0 := by
    rw [eulerWPoly_apply]
    norm_num
  have hw_hi : 0 < eulerWPoly (320 / 1000) := by
    rw [eulerWPoly_apply]
    norm_num
  have hs := eulerStarRadius_mem_Ioo
  constructor
  · by_contra hle
    push Not at hle
    have hmono := eulerWPoly_strictMonoOn.monotoneOn
      ⟨hs.1.le, hs.2.le⟩ ⟨by norm_num, by linarith⟩ hle
    rw [eulerWPoly_eulerStarRadius] at hmono
    linarith
  · by_contra hle
    push Not at hle
    have hmono := eulerWPoly_strictMonoOn.monotoneOn
      ⟨by norm_num, hhi_lt.le⟩ ⟨hs.1.le, hs.2.le⟩ hle
    rw [eulerWPoly_eulerStarRadius] at hmono
    linarith

/-- For `0 < lam < 1 / 2`, the true critical root `eulerXiRadius lam` strictly exceeds
`eulerStarRadius`. -/
theorem eulerStarRadius_lt_eulerXiRadius_of_lt_half {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < 1 / 2) : eulerStarRadius < eulerXiRadius lam := by
  rw [eulerStarRadius_def]
  exact eulerXiRadius_lt_of_lt hlam0 hlam

/-- For `1 / 2 ≤ lam`, `eulerXiRadius lam ≤ eulerStarRadius`. -/
theorem eulerXiRadius_le_eulerStarRadius_of_half_le {lam : ℝ} (hlam : 1 / 2 ≤ lam) :
    eulerXiRadius lam ≤ eulerStarRadius := by
  rw [eulerStarRadius_def]
  exact eulerXiRadius_le_of_le (by norm_num) hlam

/-- The piecewise Euler-operator Bohr radius stated in the paper: `eulerXiRadius lam` for
`1 / 2 < lam` and `eulerStarRadius` for `lam ≤ 1 / 2`. -/
noncomputable def eulerBohrRadiusPaper (lam : ℝ) : ℝ :=
  @ite ℝ (1 / 2 < lam) (Classical.propDecidable _) (eulerXiRadius lam) eulerStarRadius

/-- Definitional expansion of `eulerBohrRadiusPaper`. -/
theorem eulerBohrRadiusPaper_def (lam : ℝ) [inst : Decidable (1 / 2 < lam)] :
    eulerBohrRadiusPaper lam =
      if 1 / 2 < lam then eulerXiRadius lam else eulerStarRadius := by
  rw [eulerBohrRadiusPaper, Subsingleton.elim (Classical.propDecidable (1 / 2 < lam)) inst]

/-- Evaluation lemma for `eulerBohrRadiusPaper`. -/
@[simp, grind =]
theorem eulerBohrRadiusPaper_apply (lam : ℝ) [inst : Decidable (1 / 2 < lam)] :
    eulerBohrRadiusPaper lam =
      if 1 / 2 < lam then eulerXiRadius lam else eulerStarRadius := by
  rw [eulerBohrRadiusPaper, Subsingleton.elim (Classical.propDecidable (1 / 2 < lam)) inst]

/-- For `1 / 2 < lam`, `eulerBohrRadiusPaper lam` equals `eulerXiRadius lam`. -/
theorem eulerBohrRadiusPaper_of_half_lt {lam : ℝ} (hlam : 1 / 2 < lam) :
    eulerBohrRadiusPaper lam = eulerXiRadius lam := by
  classical
  rw [eulerBohrRadiusPaper_apply, ite_eq_left_iff]
  intro hnot
  exact absurd hlam hnot

/-- For `lam ≤ 1 / 2`, `eulerBohrRadiusPaper lam` equals `eulerStarRadius`. -/
theorem eulerBohrRadiusPaper_of_le_half {lam : ℝ} (hlam : lam ≤ 1 / 2) :
    eulerBohrRadiusPaper lam = eulerStarRadius := by
  classical
  rw [eulerBohrRadiusPaper_apply, ite_eq_right_iff]
  intro hlt
  linarith

/-- For every `0 < lam`, `eulerBohrRadiusPaper lam ≤ eulerXiRadius lam`. -/
theorem eulerBohrRadiusPaper_le_eulerXiRadius {lam : ℝ} (hlam : 0 < lam) :
    eulerBohrRadiusPaper lam ≤ eulerXiRadius lam := by
  rcases lt_or_ge (1 / 2) lam with hgt | hle
  · rw [eulerBohrRadiusPaper_of_half_lt hgt]
  · rw [eulerBohrRadiusPaper_of_le_half hle]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [eulerStarRadius_def]
    · exact (eulerStarRadius_lt_eulerXiRadius_of_lt_half hlam hlt).le

/-- Positivity of `eulerBohrRadiusPaper lam`. -/
theorem eulerBohrRadiusPaper_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < eulerBohrRadiusPaper lam := by
  rcases lt_or_ge (1 / 2) lam with hgt | hle
  · rw [eulerBohrRadiusPaper_of_half_lt hgt]
    exact (eulerXiRadius_mem_Ioo hlam).1
  · rw [eulerBohrRadiusPaper_of_le_half hle]
    exact eulerStarRadius_mem_Ioo.1

end Radii

/-! ### Section 2: Multidimensional Euler-Operator Bohr Inequality -/

section MultidimInequality

private lemma eulerBohrSum_le_one_of_tail_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {lam : ℝ} (hlam : 0 < lam) {z : Fin n → ℂ}
    {s : ℝ} (hzs : ‖z‖ ≤ s) (hs_le : s ≤ eulerXiRadius lam)
    (htail : (∑' k : ℕ, ∑ α ∈ Complex.degreeEqFinset n (k + 2),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin n, ‖z j‖ ^ α j) ≤
        (1 - ‖f 0‖ ^ 2) * s ^ 2 / (1 - s)) :
    eulerBohrSum f lam z ≤ 1 := by
  have hr_mem := eulerXiRadius_mem_Ioo hlam
  have hs_lt_sqrt : s ≤ Real.sqrt 2 - 1 := hs_le.trans hr_mem.2.le
  have hs0 : 0 ≤ s := (norm_nonneg z).trans hzs
  have hs1 : s < 1 := hs_lt_sqrt.trans_lt sqrt_two_sub_one_lt_one
  have hz_ball : z ∈ ball (0 : Fin n → ℂ) 1 := mem_ball_zero_iff.mpr (hzs.trans_lt hs1)
  have hs_sq_lt : s ^ 2 < 1 := by nlinarith
  have hz_sq_lt : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  have h1s2_pos : 0 < 1 - s ^ 2 := sub_pos.mpr hs_sq_lt
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := sub_pos.mpr hz_sq_lt
  set a₀ : ℝ := ‖f 0‖
  have ha₀_0 : 0 ≤ a₀ := norm_nonneg _
  have ha₀_1 : a₀ ≤ 1 := hf.norm_apply_zero_le_one
  set X : ℝ := ‖f z‖
  have hX_0 : 0 ≤ X := norm_nonneg _
  have hX_1 : X ≤ 1 := hf.norm_le_one hz_ball
  have h1X2_0 : 0 ≤ 1 - X ^ 2 := by nlinarith
  have hed_s : ‖Complex.eulerDeriv f z‖ ≤ s / (1 - s ^ 2) * (1 - X ^ 2) := by
    have hed := norm_eulerDeriv_le_norm hf hz_ball
    have hstep1 : ‖z‖ * (1 - X ^ 2) / (1 - ‖z‖ ^ 2) ≤ s * (1 - X ^ 2) / (1 - ‖z‖ ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hzs h1X2_0) h1z2_pos.le
    have h1z2_ge : 1 - s ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hstep2 : s * (1 - X ^ 2) / (1 - ‖z‖ ^ 2) ≤ s * (1 - X ^ 2) / (1 - s ^ 2) :=
      div_le_div_of_nonneg_left (mul_nonneg hs0 h1X2_0) h1s2_pos h1z2_ge
    rw [div_mul_eq_mul_div]
    exact hed.trans (hstep1.trans hstep2)
  set μ : ℝ := s / (1 - s ^ 2)
  have hμ0 : 0 ≤ μ := div_nonneg hs0 h1s2_pos.le
  have hμ_half : μ ≤ 1 / 2 := by
    rw [div_le_iff₀ h1s2_pos]
    have hsp1 : s + 1 ≤ Real.sqrt 2 := by linarith
    have hsq2 : (s + 1) ^ 2 ≤ 2 := by
      calc (s + 1) ^ 2 ≤ Real.sqrt 2 ^ 2 := by gcongr
        _ = 2 := Real.sq_sqrt (by norm_num)
    linarith
  set X₀ : ℝ := (a₀ + s) / (1 + a₀ * s)
  have hden_z_pos : 0 < 1 + a₀ * ‖z‖ := by nlinarith [norm_nonneg z]
  have hden_s_pos : 0 < 1 + a₀ * s := by nlinarith
  have hX_le_X₀ : X ≤ X₀ := by
    refine (hf.norm_le_add_div_one_add_mul hz_ball).trans ?_
    rw [div_le_div_iff₀ hden_z_pos hden_s_pos]
    have hdiff : (a₀ + s) * (1 + a₀ * ‖z‖) - (a₀ + ‖z‖) * (1 + a₀ * s) =
        (1 - a₀ ^ 2) * (s - ‖z‖) := by
      ring
    have h1a2 : 0 ≤ 1 - a₀ ^ 2 := by nlinarith
    linarith [mul_nonneg h1a2 (sub_nonneg.mpr hzs)]
  have hX₀_le_1 : X₀ ≤ 1 := by
    rw [div_le_one hden_s_pos]
    have hdiff : 1 + a₀ * s - (a₀ + s) = (1 - a₀) * (1 - s) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr ha₀_1) h1s_pos.le]
  have hΦ : X + μ * (1 - X ^ 2) ≤ X₀ + μ * (1 - X₀ ^ 2) := by
    have hdiff : X₀ + μ * (1 - X₀ ^ 2) - (X + μ * (1 - X ^ 2)) =
        (X₀ - X) * (1 - μ * (X₀ + X)) := by
      ring
    have h1 : 0 ≤ 1 - μ * (X₀ + X) := by nlinarith
    linarith [mul_nonneg (sub_nonneg.mpr hX_le_X₀) h1]
  have hX₀_id : X₀ + μ * (1 - X₀ ^ 2) =
      (a₀ + s) / (1 + a₀ * s) + s * (1 - a₀ ^ 2) / (1 + a₀ * s) ^ 2 := by
    dsimp [X₀, μ]
    field_simp [h1s2_pos.ne', hden_s_pos.ne']
    ring
  have hsum_le : eulerBohrSum f lam z ≤
      (a₀ + s) / (1 + a₀ * s) + s * (1 - a₀ ^ 2) / (1 + a₀ * s) ^ 2 +
        lam * ((1 - a₀ ^ 2) * s ^ 2 / (1 - s)) := by
    rw [eulerBohrSum_apply]
    linarith [hed_s, hΦ, hX₀_id, mul_le_mul_of_nonneg_left htail hlam.le]
  let D : ℝ := (1 + a₀ * s) ^ 2 * (1 - s)
  let δ : ℝ := (1 - a₀) *
    ((1 - s) * (a₀ * s ^ 2 + 2 * s - 1) + lam * s ^ 2 * (1 + a₀) * (1 + a₀ * s) ^ 2)
  have hD_pos : 0 < D := by positivity
  have hrhs_id : (a₀ + s) / (1 + a₀ * s) + s * (1 - a₀ ^ 2) / (1 + a₀ * s) ^ 2 +
      lam * ((1 - a₀ ^ 2) * s ^ 2 / (1 - s)) = 1 + δ / D := by
    dsimp [δ, D]
    field_simp [hden_s_pos.ne', h1s_pos.ne']
    ring
  have hterm1 : (1 - s) * (a₀ * s ^ 2 + 2 * s - 1) ≤ (1 - s) * (s ^ 2 + 2 * s - 1) := by
    have has : a₀ * s ^ 2 ≤ s ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right ha₀_1 (sq_nonneg s)
    gcongr
  have hterm2 : lam * s ^ 2 * (1 + a₀) * (1 + a₀ * s) ^ 2 ≤
      lam * s ^ 2 * 2 * (1 + s) ^ 2 := by
    have h1a : 1 + a₀ ≤ 2 := by linarith
    have h1as : 1 + a₀ * s ≤ 1 + s := by nlinarith
    have h1as2 : (1 + a₀ * s) ^ 2 ≤ (1 + s) ^ 2 := by gcongr
    gcongr
  have hbrack : (1 - s) * (a₀ * s ^ 2 + 2 * s - 1) +
      lam * s ^ 2 * (1 + a₀) * (1 + a₀ * s) ^ 2 ≤ eulerXiPoly lam s := by
    have hxi : eulerXiPoly lam s =
        (1 - s) * (s ^ 2 + 2 * s - 1) + lam * s ^ 2 * 2 * (1 + s) ^ 2 := by
      rw [eulerXiPoly_apply]
      ring
    linarith
  have hδ_le : δ ≤ 0 := by
    have hxi_le : eulerXiPoly lam s ≤ 0 := eulerXiPoly_nonpos_of_le hlam hs0 hs_le
    calc δ ≤ (1 - a₀) * eulerXiPoly lam s :=
          mul_le_mul_of_nonneg_left hbrack (sub_nonneg.mpr ha₀_1)
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha₀_1) hxi_le
  have hdiv_le : δ / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg hδ_le hD_pos.le
  linarith

/-- Sharp Euler-operator Bohr inequality on the polydisc up to the critical root
`eulerXiRadius lam`: for `1 ≤ n`, `0 < lam`, `f ∈ Complex.IsPolydiscSchur n`, and
`(n : ℝ) * ‖z‖ ≤ eulerXiRadius lam`, we have `eulerBohrSum f lam z ≤ 1`. -/
theorem eulerBohrSum_le_one {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {z : Fin n → ℂ} (hz : (n : ℝ) * ‖z‖ ≤ eulerXiRadius lam) :
    eulerBohrSum f lam z ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hzs : ‖z‖ ≤ (n : ℝ) * ‖z‖ := le_mul_of_one_le_left (norm_nonneg z) hn1
  have hs1 : (n : ℝ) * ‖z‖ < 1 :=
    hz.trans_lt ((eulerXiRadius_mem_Ioo hlam).2.trans sqrt_two_sub_one_lt_one)
  exact eulerBohrSum_le_one_of_tail_le hf hlam hzs hz (bohrTail_le hf (by norm_num) hs1)

/-- The Euler-operator Bohr inequality on the polydisc for `(n : ℝ) * ‖z‖ ≤
eulerBohrRadiusPaper lam`. -/
theorem eulerBohrSum_le_one_of_le_paper {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {z : Fin n → ℂ} (hz : (n : ℝ) * ‖z‖ ≤ eulerBohrRadiusPaper lam) :
    eulerBohrSum f lam z ≤ 1 :=
  eulerBohrSum_le_one hf hn hlam (hz.trans (eulerBohrRadiusPaper_le_eulerXiRadius hlam))

/-- Improved $\sqrt{n}$-scaled Euler-operator Bohr inequality on the polydisc via the
Boas--Khavinson $L^2$ tail bound: `eulerBohrSum f lam z ≤ 1` holds whenever `1 ≤ n` and
`Real.sqrt n * ‖z‖ ≤ eulerXiRadius lam`. -/
theorem eulerBohrSum_le_one_of_sqrt_mul_norm_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {z : Fin n → ℂ} (hz : Real.sqrt n * ‖z‖ ≤ eulerXiRadius lam) :
    eulerBohrSum f lam z ≤ 1 := by
  have h1n : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hzs : ‖z‖ ≤ Real.sqrt n * ‖z‖ := le_mul_of_one_le_left (norm_nonneg z) h1n
  have hs1 : Real.sqrt n * ‖z‖ < 1 :=
    hz.trans_lt ((eulerXiRadius_mem_Ioo hlam).2.trans sqrt_two_sub_one_lt_one)
  exact eulerBohrSum_le_one_of_tail_le hf hlam hzs hz (bohrTail_le_sqrt hf (by norm_num) hs1)

end MultidimInequality

/-! ### Section 3: Univariate Sharpness via Extremal Möbius Maps -/

section UnivariateSharpness

private lemma hasDerivAt_bohrExtremal {a : ℝ} {ζ : ℂ} (hden : 1 - (a : ℂ) * ζ ≠ 0) :
    HasDerivAt (Complex.bohrExtremal a) (-((1 - a ^ 2 : ℝ) : ℂ) / (1 - (a : ℂ) * ζ) ^ 2) ζ := by
  have hnum : HasDerivAt (fun w : ℂ ↦ (a : ℂ) - w) (-1) ζ := by
    simpa using (hasDerivAt_const ζ (a : ℂ)).fun_sub (hasDerivAt_id ζ)
  have hden' : HasDerivAt (fun w : ℂ ↦ 1 - (a : ℂ) * w) (-(a : ℂ)) ζ := by
    simpa using (hasDerivAt_const ζ (1 : ℂ)).fun_sub
      ((hasDerivAt_const ζ (a : ℂ)).fun_mul (hasDerivAt_id ζ))
  have hdiv := hnum.fun_div hden' hden
  have hfun : (fun w : ℂ ↦ ((a : ℂ) - w) / (1 - (a : ℂ) * w)) = Complex.bohrExtremal a := by
    funext w
    rw [Complex.bohrExtremal_apply]
  have hval : ((-1) * (1 - (a : ℂ) * ζ) - ((a : ℂ) - ζ) * (-(a : ℂ))) / (1 - (a : ℂ) * ζ) ^ 2 =
      -((1 - a ^ 2 : ℝ) : ℂ) / (1 - (a : ℂ) * ζ) ^ 2 := by
    push_cast
    ring
  rw [hfun, hval] at hdiv
  exact hdiv

private lemma eulerBohrSum_multidimBohrExtremal_finOne {a r lam : ℝ}
    (ha : a ∈ Set.Ico 0 1) (hr : r ∈ Set.Ioo 0 1) :
    eulerBohrSum (multidimBohrExtremal 1 a) lam (fun _ ↦ -(r : ℂ)) =
      (a + r) / (1 + a * r) + (1 - a ^ 2) * r / (1 + a * r) ^ 2 +
        lam * ((1 - a ^ 2) * a * r ^ 2 / (1 - a * r)) := by
  let f := multidimBohrExtremal 1 a
  let z : Fin 1 → ℂ := fun _ ↦ -(r : ℂ)
  have hf_strict : Complex.IsPolydiscStrictSchur 1 f :=
    isPolydiscStrictSchur_multidimBohrExtremal_finOne ha
  have hf : Complex.IsPolydiscSchur 1 f := hf_strict.isPolydiscSchur
  have hz_norm : ‖z‖ = r := by
    rw [pi_norm_const]
    simp [Real.norm_of_nonneg hr.1.le]
  have hz_ball : z ∈ ball (0 : Fin 1 → ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]
    exact hr.2
  have hden_pos : 0 < 1 + a * r := by nlinarith [ha.1, hr.1]
  have hf_norm : ‖f z‖ = (a + r) / (1 + a * r) := by
    have hval : f z = ((a + r : ℝ) : ℂ) / ((1 + a * r : ℝ) : ℂ) := by
      dsimp [f, z]
      rw [multidimBohrExtremal_def, Fin.sum_univ_one]
      push_cast
      ring
    rw [hval, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ha.1, hr.1]), Real.norm_of_nonneg hden_pos.le]
  have hed_norm : ‖Complex.eulerDeriv f z‖ = (1 - a ^ 2) * r / (1 + a * r) ^ 2 := by
    have h1d : (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) = Complex.bohrExtremal a := by
      funext ζ
      dsimp [f]
      rw [multidimBohrExtremal_def, Fin.sum_univ_one]
    have hden_c : 1 - (a : ℂ) * (-(r : ℂ)) ≠ 0 := by
      have heq : 1 - (a : ℂ) * (-(r : ℂ)) = ((1 + a * r : ℝ) : ℂ) := by push_cast; ring
      rw [heq]
      exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hderiv := (hasDerivAt_bohrExtremal hden_c).deriv
    have hed := eulerDeriv_finOne hf.differentiableOn hz_ball
    rw [h1d, show z 0 = -(r : ℂ) from rfl, hderiv] at hed
    have hval : (-(r : ℂ)) * (-((1 - a ^ 2 : ℝ) : ℂ) / (1 - (a : ℂ) * (-(r : ℂ))) ^ 2) =
        (((1 - a ^ 2) * r / (1 + a * r) ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hed, hval, Complex.norm_real, Real.norm_of_nonneg]
    have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
    exact div_nonneg (mul_nonneg ha2 hr.1.le) (sq_nonneg _)
  have htail : (∑' k : ℕ, ∑ α ∈ Complex.degreeEqFinset 1 (k + 2),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin 1, ‖z j‖ ^ α j) =
      (1 - a ^ 2) * a * r ^ 2 / (1 - a * r) := by
    have hterm : ∀ k : ℕ, (∑ α ∈ Complex.degreeEqFinset 1 (k + 2),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin 1, ‖z j‖ ^ α j) =
        ((1 - a ^ 2) * a * r ^ 2) * (a * r) ^ k := fun k ↦ by
      have hdeg : Complex.degreeEqFinset 1 (k + 2) = {fun _ ↦ k + 2} := by
        ext α
        rw [Complex.mem_degreeEqFinset_iff, Finset.mem_singleton, MultiIndex.degree_def,
          Fin.sum_univ_one]
        exact ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ by rw [h]⟩
      have h1d : (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) = Complex.bohrExtremal a := by
        funext ζ
        dsimp [f]
        rw [multidimBohrExtremal_def, Fin.sum_univ_one]
      rw [hdeg, Finset.sum_singleton, Fin.prod_univ_one,
        holomorphicTaylorCoeff_finOne hf.differentiableOn (k + 2), h1d,
        Complex.norm_taylorCoeffAtZero_bohrExtremal_succ ha (k + 1)]
      have hzn : ‖z 0‖ = r := by simp [z, Real.norm_of_nonneg hr.1.le]
      rw [hzn, pow_succ, pow_add, pow_add]
      ring
    simp_rw [hterm, tsum_mul_left]
    rw [tsum_geometric_of_lt_one (mul_nonneg ha.1 hr.1.le)
      (by nlinarith [ha.1, ha.2, hr.1, hr.2])]
    ring
  rw [eulerBohrSum_apply]
  change ‖f z‖ + ‖Complex.eulerDeriv f z‖ + lam * ∑' k : ℕ,
      ∑ α ∈ Complex.degreeEqFinset 1 (k + 2),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin 1, ‖z j‖ ^ α j = _
  rw [hf_norm, hed_norm, htail]

private def eulerSharpAuxK (a lam r : ℝ) : ℝ :=
  lam * r ^ 4 * a ^ 4 + (lam * r ^ 4 + 2 * lam * r ^ 3) * a ^ 3 +
    ((2 * lam - 1) * r ^ 3 + lam * r ^ 2) * a ^ 2 +
    ((lam - 1) * r ^ 2 + r) * a + 2 * r - 1

private lemma eulerSharpAuxK_one (lam r : ℝ) :
    eulerSharpAuxK 1 lam r = eulerXiPoly lam r := by
  rw [eulerSharpAuxK, eulerXiPoly_apply]
  ring

/-- For `n = 1` and every `0 < lam`, `eulerXiRadius lam` is sharp: for any
`r ∈ (eulerXiRadius lam, 1)`, there exist `f ∈ Complex.IsPolydiscStrictSchur 1` and `z` with
`‖z‖ = r` such that `1 < eulerBohrSum f lam z`. -/
theorem exists_isPolydiscStrictSchur_one_lt_eulerBohrSum_finOne {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (eulerXiRadius lam) 1) :
    ∃ f : (Fin 1 → ℂ) → ℂ, Complex.IsPolydiscStrictSchur 1 f ∧
      ∃ z : Fin 1 → ℂ, ‖z‖ = r ∧ 1 < eulerBohrSum f lam z := by
  have hr0 : 0 < r := (eulerXiRadius_mem_Ioo hlam).1.trans hr.1
  have hr_oo : r ∈ Set.Ioo 0 1 := ⟨hr0, hr.2⟩
  have hK1 : 0 < eulerSharpAuxK 1 lam r := by
    rw [eulerSharpAuxK_one]
    exact eulerXiPoly_pos_of_gt hlam hr.1 hr.2
  have hcont : Continuous (fun a : ℝ ↦ eulerSharpAuxK a lam r) := by
    have heq : (fun a : ℝ ↦ eulerSharpAuxK a lam r) = fun a : ℝ ↦
        lam * r ^ 4 * a ^ 4 + (lam * r ^ 4 + 2 * lam * r ^ 3) * a ^ 3 +
          ((2 * lam - 1) * r ^ 3 + lam * r ^ 2) * a ^ 2 +
          ((lam - 1) * r ^ 2 + r) * a + 2 * r - 1 := by
      funext a
      rw [eulerSharpAuxK]
    rw [heq]
    fun_prop
  have hev : ∀ᶠ a : ℝ in 𝓝 1, 0 < eulerSharpAuxK a lam r :=
    hcont.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hK1)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, ha_ev⟩
  let ε : ℝ := min (1 / 2) (δ / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_δ : ε < δ := (min_le_right _ _).trans_lt (by linarith)
  let a : ℝ := 1 - ε
  have ha_mem : a ∈ Set.Ico 0 1 := ⟨by linarith, by linarith⟩
  have hdist : dist a 1 < δ := by
    rw [Real.dist_eq, show a - 1 = -ε by ring, abs_neg, abs_of_pos hε0]
    exact hε_δ
  have hKa : 0 < eulerSharpAuxK a lam r := ha_ev hdist
  let z : Fin 1 → ℂ := fun _ ↦ -(r : ℂ)
  refine ⟨multidimBohrExtremal 1 a, isPolydiscStrictSchur_multidimBohrExtremal_finOne ha_mem,
    z, ?_, ?_⟩
  · rw [pi_norm_const]
    simp [Real.norm_of_nonneg hr0.le]
  · rw [eulerBohrSum_multidimBohrExtremal_finOne ha_mem hr_oo]
    have h1ar : 0 < 1 + a * r := by nlinarith [ha_mem.1, hr0]
    have h1mar : 0 < 1 - a * r := by nlinarith [ha_mem.1, ha_mem.2, hr0, hr.2]
    have hid : (a + r) / (1 + a * r) + (1 - a ^ 2) * r / (1 + a * r) ^ 2 +
        lam * ((1 - a ^ 2) * a * r ^ 2 / (1 - a * r)) - 1 =
        (1 - a) * eulerSharpAuxK a lam r / ((1 + a * r) ^ 2 * (1 - a * r)) := by
      rw [eulerSharpAuxK]
      field_simp [h1ar.ne', h1mar.ne']
      ring
    have hpos : 0 < (1 - a) * eulerSharpAuxK a lam r / ((1 + a * r) ^ 2 * (1 - a * r)) := by
      have h1a : 0 < 1 - a := sub_pos.mpr ha_mem.2
      positivity
    linarith

end UnivariateSharpness

/-! ### Section 4: Univariate Specialization and Non-Sharpness Results -/

section UnivariateAndNonSharpness

private lemma eulerBohrSum_finOne_eq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (lam : ℝ) :
    eulerBohrSum (fun w : Fin 1 → ℂ ↦ f (w 0)) lam (fun _ ↦ z) =
      ‖f z‖ + ‖deriv f z‖ * ‖z‖ +
        lam * ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 2)‖ * ‖z‖ ^ (k + 2) := by
  let F : (Fin 1 → ℂ) → ℂ := fun w ↦ f (w 0)
  let w : Fin 1 → ℂ := fun _ ↦ z
  have hF_diff : DifferentiableOn ℂ F (ball (0 : Fin 1 → ℂ) 1) :=
    hf.comp (differentiable_apply 0).differentiableOn fun u hu ↦
      mem_ball_zero_iff.mpr ((norm_le_pi_norm u 0).trans_lt (mem_ball_zero_iff.mp hu))
  have hw_ball : w ∈ ball (0 : Fin 1 → ℂ) 1 := by
    rw [mem_ball_zero_iff, pi_norm_const]
    exact mem_ball_zero_iff.mp hz
  have hed : ‖Complex.eulerDeriv F w‖ = ‖deriv f z‖ * ‖z‖ := by
    have h1 := eulerDeriv_finOne hF_diff hw_ball
    have h1d : (fun ζ : ℂ ↦ F (fun _ ↦ ζ)) = f := rfl
    rw [h1d, show w 0 = z from rfl] at h1
    rw [h1, norm_mul, mul_comm]
  have htail : (∑' k : ℕ, ∑ α ∈ Complex.degreeEqFinset 1 (k + 2),
      ‖Complex.holomorphicTaylorCoeff F 0 α‖ * ∏ j : Fin 1, ‖w j‖ ^ α j) =
      ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 2)‖ * ‖z‖ ^ (k + 2) := by
    refine tsum_congr fun k ↦ ?_
    have hdeg : Complex.degreeEqFinset 1 (k + 2) = {fun _ ↦ k + 2} := by
      ext α
      rw [Complex.mem_degreeEqFinset_iff, Finset.mem_singleton, MultiIndex.degree_def,
        Fin.sum_univ_one]
      exact ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ by rw [h]⟩
    have h1d : (fun ζ : ℂ ↦ F (fun _ ↦ ζ)) = f := rfl
    rw [hdeg, Finset.sum_singleton, Fin.prod_univ_one,
      holomorphicTaylorCoeff_finOne hF_diff (k + 2), h1d]
  rw [eulerBohrSum_apply]
  change ‖F w‖ + ‖Complex.eulerDeriv F w‖ + lam * ∑' k : ℕ,
      ∑ α ∈ Complex.degreeEqFinset 1 (k + 2),
        ‖Complex.holomorphicTaylorCoeff F 0 α‖ * ∏ j : Fin 1, ‖w j‖ ^ α j = _
  rw [hed, htail]

/-- Univariate Euler-operator Bohr inequality on the unit disc up to the sharp critical root
`eulerXiRadius lam`. -/
theorem theoremE_finOne {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f) {lam : ℝ}
    (hlam : 0 < lam) {z : ℂ} (hz : ‖z‖ ≤ eulerXiRadius lam) :
    ‖f z‖ + ‖deriv f z‖ * ‖z‖ +
        lam * ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 2)‖ * ‖z‖ ^ (k + 2) ≤ 1 := by
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact hz.trans_lt ((eulerXiRadius_mem_Ioo hlam).2.trans sqrt_two_sub_one_lt_one)
  rw [← eulerBohrSum_finOne_eq hf.differentiableOn hz_ball lam]
  have hschur1 : Complex.IsDiskSchur f :=
    Complex.isDiskSchur_iff.mpr ⟨hf.differentiableOn, fun ζ hζ ↦ (hf.norm_lt_one hζ).le⟩
  have hF : Complex.IsPolydiscSchur 1 (fun w : Fin 1 → ℂ ↦ f (w 0)) := by
    rw [isPolydiscSchur_finOne_iff]
    exact hschur1
  have hw_norm : ((1 : ℕ) : ℝ) * ‖fun _ : Fin 1 ↦ z‖ ≤ eulerXiRadius lam := by
    rw [Nat.cast_one, one_mul, pi_norm_const]
    exact hz
  exact eulerBohrSum_le_one hF le_rfl hlam hw_norm

/-- Univariate Euler-operator Bohr inequality on the unit disc for
`‖z‖ ≤ eulerBohrRadiusPaper lam`. -/
theorem theoremE_finOne_of_le_paper {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f) {lam : ℝ}
    (hlam : 0 < lam) {z : ℂ} (hz : ‖z‖ ≤ eulerBohrRadiusPaper lam) :
    ‖f z‖ + ‖deriv f z‖ * ‖z‖ +
        lam * ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 2)‖ * ‖z‖ ^ (k + 2) ≤ 1 :=
  theoremE_finOne hf hlam (hz.trans (eulerBohrRadiusPaper_le_eulerXiRadius hlam))

/-- Sharpness of `theoremE_finOne` at `eulerXiRadius lam` for all `0 < lam`. -/
theorem exists_isUnitDiscSelfMap_one_lt_theoremE_finOne {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (eulerXiRadius lam) 1) :
    ∃ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f ∧
      ∃ z : ℂ, ‖z‖ = r ∧
        1 < ‖f z‖ + ‖deriv f z‖ * ‖z‖ +
          lam * ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 2)‖ * ‖z‖ ^ (k + 2) := by
  rcases exists_isPolydiscStrictSchur_one_lt_eulerBohrSum_finOne hlam hr with
    ⟨F, hF_strict, w, hw_norm, hlt⟩
  let f : ℂ → ℂ := fun ζ ↦ F (fun _ ↦ ζ)
  let z : ℂ := w 0
  have hf : Complex.IsUnitDiscSelfMap f := by
    rw [Complex.isUnitDiscSelfMap_iff]
    refine ⟨?_, fun ζ hζ ↦ mem_ball_zero_iff.mpr (hF_strict.norm_lt_one ?_)⟩
    · exact hF_strict.differentiableOn.comp
        (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn fun ζ hζ ↦ by
          simpa [mem_ball_zero_iff, pi_norm_const] using hζ
    · simpa [mem_ball_zero_iff, pi_norm_const] using hζ
  have hz_norm : ‖z‖ = r := by
    have hw0 : ‖w‖ = ‖w 0‖ := by
      refine le_antisymm ?_ (norm_le_pi_norm w 0)
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg (w 0))]
      intro i
      fin_cases i
      exact le_rfl
    exact hw0.symm.trans hw_norm
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]
    exact hr.2
  have hw_eq : w = fun _ ↦ z := by
    ext i
    fin_cases i
    rfl
  have hF_eq : F = fun u : Fin 1 → ℂ ↦ f (u 0) := by
    funext u
    dsimp [f]
    congr 1
    ext i
    fin_cases i
    rfl
  refine ⟨f, hf, z, hz_norm, ?_⟩
  rw [← eulerBohrSum_finOne_eq hf.differentiableOn hz_ball lam, ← hF_eq, ← hw_eq]
  exact hlt

/-- For `1 / 2 ≤ lam`, the piecewise radius `eulerBohrRadiusPaper lam` is sharp in 1D. -/
theorem theoremE_finOne_sharp_of_half_le {lam r : ℝ} (hlam : 1 / 2 ≤ lam)
    (hr : r ∈ Set.Ioo (eulerBohrRadiusPaper lam) 1) :
    ∃ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f ∧
      ∃ z : ℂ, ‖z‖ = r ∧
        1 < ‖f z‖ + ‖deriv f z‖ * ‖z‖ +
          lam * ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 2)‖ * ‖z‖ ^ (k + 2) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) hlam
  have hrad : eulerBohrRadiusPaper lam = eulerXiRadius lam := by
    rcases eq_or_lt_of_le hlam with rfl | hgt
    · rw [eulerBohrRadiusPaper_of_le_half le_rfl, eulerStarRadius_def]
    · exact eulerBohrRadiusPaper_of_half_lt hgt
  rw [hrad] at hr
  exact exists_isUnitDiscSelfMap_one_lt_theoremE_finOne hlam_pos hr

/-- Failure of sharpness at `eulerStarRadius` for `0 < lam < 1 / 2`, even in dimension `n = 1`. -/
theorem not_sharp_eulerStarRadius_of_lt_half {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < 1 / 2) :
    ∃ r ∈ Set.Ioo eulerStarRadius 1,
      ∀ f : (Fin 1 → ℂ) → ℂ, Complex.IsPolydiscSchur 1 f →
        ∀ z : Fin 1 → ℂ, ‖z‖ ≤ r → eulerBohrSum f lam z ≤ 1 := by
  refine ⟨eulerXiRadius lam, ⟨eulerStarRadius_lt_eulerXiRadius_of_lt_half hlam0 hlam,
    (eulerXiRadius_mem_Ioo hlam0).2.trans sqrt_two_sub_one_lt_one⟩, fun f hf z hz ↦ ?_⟩
  exact eulerBohrSum_le_one hf le_rfl hlam0 (by rwa [Nat.cast_one, one_mul])

/-- Failure of sharpness of `eulerXiRadius lam` (and hence of `eulerBohrRadiusPaper lam`) in
dimension `2 ≤ n`: the Boas--Khavinson bound yields `eulerBohrSum f lam z ≤ 1` up to
`(n : ℝ) * ‖z‖ ≤ Real.sqrt 2 * eulerXiRadius lam > eulerXiRadius lam`. -/
theorem not_sharp_eulerXiRadius_of_two_le_dim {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ r ∈ Set.Ioo (eulerXiRadius lam) 1,
      ∀ f : (Fin n → ℂ) → ℂ, Complex.IsPolydiscSchur n f →
        ∀ z : Fin n → ℂ, (n : ℝ) * ‖z‖ ≤ r → eulerBohrSum f lam z ≤ 1 := by
  have hr_mem := eulerXiRadius_mem_Ioo hlam
  have h1_lt_s2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  refine ⟨Real.sqrt 2 * eulerXiRadius lam, ⟨?_, ?_⟩, fun f hf z hz ↦ ?_⟩
  · exact lt_mul_of_one_lt_left hr_mem.1 h1_lt_s2
  · have hmul : Real.sqrt 2 * eulerXiRadius lam < Real.sqrt 2 * (Real.sqrt 2 - 1) :=
      mul_lt_mul_of_pos_left hr_mem.2 hs2_pos
    have hval : Real.sqrt 2 * (Real.sqrt 2 - 1) = 2 - Real.sqrt 2 := by
      rw [mul_sub, mul_one, Real.mul_self_sqrt (by norm_num)]
    linarith
  · have hn0 : 0 < (n : ℝ) := by positivity
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
    have hs2_le : Real.sqrt 2 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hsq_eq : Real.sqrt n * ‖z‖ = ((n : ℝ) * ‖z‖) / Real.sqrt n := by
      rw [eq_div_iff hsn_pos.ne', mul_assoc, mul_comm ‖z‖ (Real.sqrt n), ← mul_assoc,
        Real.mul_self_sqrt hn0.le]
    have hle : Real.sqrt n * ‖z‖ ≤ eulerXiRadius lam := by
      rw [hsq_eq]
      calc ((n : ℝ) * ‖z‖) / Real.sqrt n
          ≤ (Real.sqrt 2 * eulerXiRadius lam) / Real.sqrt n :=
            div_le_div_of_nonneg_right hz hsn_pos.le
        _ ≤ (Real.sqrt 2 * eulerXiRadius lam) / Real.sqrt 2 :=
            div_le_div_of_nonneg_left (mul_nonneg hs2_pos.le hr_mem.1.le) hs2_pos hs2_le
        _ = eulerXiRadius lam := by field_simp [hs2_pos.ne']
    exact eulerBohrSum_le_one_of_sqrt_mul_norm_le hf (by omega) hlam hle

end UnivariateAndNonSharpness

end Papers.arxiv_2601_06630
