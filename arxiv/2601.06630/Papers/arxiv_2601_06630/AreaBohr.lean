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
# Area-Weighted Bohr Inequality (Theorem 2.5 and Theorem F)

Formalization of the area-weighted Bohr inequality on the unit polydisc (Theorem 2.5,
`areaBohrSum_le_one`), its `t = 1` reduction to the classical Bohr inequality
(`bohrSum_le_one_of_areaBohr`), its univariate specialization (Theorem F, `theoremF_finOne`),
1D sharpness at `t = 1` (`exists_isUnitDiscSelfMap_one_lt_theoremF_finOne_one`), and non-sharpness
results for `t ∈ (0, 1)` (`not_sharp_areaBohrRadius_of_lt_one`) and dimension `2 ≤ n`
(`not_sharp_areaBohrRadius_of_two_le_dim`), from `arXiv:2601.06630v1`, proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2601_06630.areaBohrPoly`, `Papers.arxiv_2601_06630.areaBohrRoot`,
  `Papers.arxiv_2601_06630.areaBohrRadius`: the cubic polynomial
  `t * ρ ^ 3 + t * ρ ^ 2 + (4 - 5 * t) * ρ - t`, its unique root in `(0, 1 / 3)` for
  `t ∈ (0, 9 / 17)`, and the piecewise radius `areaBohrRadius t`.
* `Papers.arxiv_2601_06630.areaBohrSum_le_one`: Theorem 2.5 on the unit polydisc for
  `(n : ℝ) * ‖z‖ ≤ areaBohrRadius t`.
* `Papers.arxiv_2601_06630.areaBohrSum_le_one_of_sqrt_mul_norm_le`: Boas--Khavinson
  `√n`-scaled improvement of the area-weighted Bohr inequality.
* `Papers.arxiv_2601_06630.theoremF_finOne`: univariate specialization (Theorem F).
* `Papers.arxiv_2601_06630.not_sharp_areaBohrRadius_of_lt_one`,
  `Papers.arxiv_2601_06630.not_sharp_areaBohrRadius_of_two_le_dim`: non-sharpness of
  `areaBohrRadius t` for `t ∈ (0, 1)` and of `areaBohrRadius t / n` for `2 ≤ n`.
-/

public section

open Filter Finset Metric Set Topology

namespace Papers.arxiv_2601_06630

/-! ### Section 1: Characteristic Polynomial and Area-Bohr Radius -/

section Radii

/-- The characteristic cubic polynomial
`ψ(t, ρ) = t * ρ ^ 3 + t * ρ ^ 2 + (4 - 5 * t) * ρ - t`
governing the area-weighted Bohr radius. -/
def areaBohrPoly (t ρ : ℝ) : ℝ :=
  t * ρ ^ 3 + t * ρ ^ 2 + (4 - 5 * t) * ρ - t

/-- Definitional expansion of `areaBohrPoly`. -/
theorem areaBohrPoly_def (t ρ : ℝ) :
    areaBohrPoly t ρ = t * ρ ^ 3 + t * ρ ^ 2 + (4 - 5 * t) * ρ - t := by
  rw [areaBohrPoly]

/-- Evaluation lemma for `areaBohrPoly`. -/
@[simp, grind =]
theorem areaBohrPoly_apply (t ρ : ℝ) :
    areaBohrPoly t ρ = t * ρ ^ 3 + t * ρ ^ 2 + (4 - 5 * t) * ρ - t := by
  rw [areaBohrPoly]

/-- Value of `areaBohrPoly t` at `0`. -/
theorem areaBohrPoly_zero (t : ℝ) : areaBohrPoly t 0 = -t := by
  rw [areaBohrPoly_apply]
  ring

/-- Value of `areaBohrPoly t` at `1 / 3`. -/
theorem areaBohrPoly_one_third (t : ℝ) :
    areaBohrPoly t (1 / 3) = 4 / 3 - 68 / 27 * t := by
  rw [areaBohrPoly_apply]
  ring

/-- Factored value of `areaBohrPoly t` at `1 / 3`, vanishing at `t = 9 / 17`. -/
theorem areaBohrPoly_one_third_eq (t : ℝ) :
    areaBohrPoly t (1 / 3) = 4 * (9 - 17 * t) / 27 := by
  rw [areaBohrPoly_one_third]
  ring

/-- Value of `areaBohrPoly t` at `1`. -/
theorem areaBohrPoly_one (t : ℝ) : areaBohrPoly t 1 = 4 * (1 - t) := by
  rw [areaBohrPoly_apply]
  ring

/-- For `t ∈ (0, 4 / 5]`, `areaBohrPoly t` is strictly increasing on `[0, ∞)`. -/
theorem areaBohrPoly_strictMonoOn {t : ℝ} (ht0 : 0 < t) (ht45 : t ≤ 4 / 5) :
    StrictMonoOn (areaBohrPoly t) (Set.Ici 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ h12
  have hρ₁0 : 0 ≤ ρ₁ := hρ₁
  have hρ₂pos : 0 < ρ₂ := hρ₁0.trans_lt h12
  have hdiff : areaBohrPoly t ρ₂ - areaBohrPoly t ρ₁ =
      (ρ₂ - ρ₁) * (t * (ρ₂ ^ 2 + ρ₁ * ρ₂ + ρ₁ ^ 2 + ρ₂ + ρ₁) + (4 - 5 * t)) := by
    rw [areaBohrPoly_apply, areaBohrPoly_apply]
    ring
  have hsum_pos : 0 < ρ₂ ^ 2 + ρ₁ * ρ₂ + ρ₁ ^ 2 + ρ₂ + ρ₁ := by
    nlinarith [sq_nonneg ρ₁, sq_nonneg ρ₂, mul_nonneg hρ₁0 hρ₂pos.le]
  have hfac_pos : 0 < t * (ρ₂ ^ 2 + ρ₁ * ρ₂ + ρ₁ ^ 2 + ρ₂ + ρ₁) + (4 - 5 * t) := by
    linarith [mul_pos ht0 hsum_pos]
  linarith [mul_pos (sub_pos.mpr h12) hfac_pos]

/-- For fixed `ρ ∈ [0, 1 / 3]`, `t ↦ areaBohrPoly t ρ` is strictly decreasing. -/
theorem areaBohrPoly_lt_of_lt_t {t₁ t₂ ρ : ℝ} (ht : t₁ < t₂)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    areaBohrPoly t₂ ρ < areaBohrPoly t₁ ρ := by
  have hdiff : areaBohrPoly t₁ ρ - areaBohrPoly t₂ ρ =
      (t₂ - t₁) * (1 + 5 * ρ - ρ ^ 2 - ρ ^ 3) := by
    rw [areaBohrPoly_apply, areaBohrPoly_apply]
    ring
  have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith [hρ.1, hρ.2]
  have hρ3 : ρ ^ 3 ≤ ρ ^ 2 := by nlinarith [hρ.1, hρ.2, sq_nonneg ρ]
  have hbr : 0 < 1 + 5 * ρ - ρ ^ 2 - ρ ^ 3 := by linarith [hρ.1]
  linarith [mul_pos (sub_pos.mpr ht) hbr]

/-- For `9 / 17 ≤ t` and `ρ ∈ [0, 1 / 3]`, `areaBohrPoly t ρ ≤ 0`. -/
theorem areaBohrPoly_nonpos_of_nine_seventeenths_le {t ρ : ℝ} (ht : 9 / 17 ≤ t)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 3)) : areaBohrPoly t ρ ≤ 0 := by
  have hid : areaBohrPoly t ρ =
      (3 * ρ - 1) * (3 * ρ ^ 2 + 4 * ρ + 9) / 17 -
        (t - 9 / 17) * (1 + 5 * ρ - ρ ^ 2 - ρ ^ 3) := by
    rw [areaBohrPoly_apply]
    ring
  have h1 : (3 * ρ - 1) * (3 * ρ ^ 2 + 4 * ρ + 9) / 17 ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ?_ ?_) (by norm_num)
    · linarith [hρ.2]
    · nlinarith [hρ.1]
  have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith [hρ.1, hρ.2]
  have hρ3 : ρ ^ 3 ≤ ρ ^ 2 := by nlinarith [hρ.1, hρ.2, sq_nonneg ρ]
  have h2 : 0 ≤ (t - 9 / 17) * (1 + 5 * ρ - ρ ^ 2 - ρ ^ 3) :=
    mul_nonneg (sub_nonneg.mpr ht) (by linarith [hρ.1])
  linarith

/-- The critical root `r_t` of `areaBohrPoly t` in `(0, 1 / 3]`. -/
noncomputable def areaBohrRoot (t : ℝ) : ℝ :=
  sSup {ρ : ℝ | ρ ∈ Set.Icc (0 : ℝ) (1 / 3) ∧ areaBohrPoly t ρ ≤ 0}

/-- Definitional expansion of `areaBohrRoot`. -/
theorem areaBohrRoot_def (t : ℝ) :
    areaBohrRoot t = sSup {ρ : ℝ | ρ ∈ Set.Icc (0 : ℝ) (1 / 3) ∧ areaBohrPoly t ρ ≤ 0} := by
  rw [areaBohrRoot]

private lemma areaBohrPoly_continuous (t : ℝ) : Continuous (areaBohrPoly t) := by
  have heq : areaBohrPoly t = fun ρ : ℝ ↦
      t * ρ ^ 3 + t * ρ ^ 2 + (4 - 5 * t) * ρ - t :=
    funext (areaBohrPoly_apply t)
  rw [heq]
  fun_prop

private lemma exists_areaBohrRoot {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (9 / 17)) :
    ∃ ρ₀ ∈ Set.Ioo (0 : ℝ) (1 / 3), areaBohrPoly t ρ₀ = 0 := by
  have h0 : areaBohrPoly t 0 < 0 := by
    rw [areaBohrPoly_zero]
    linarith [ht.1]
  have h13 : 0 < areaBohrPoly t (1 / 3) := by
    rw [areaBohrPoly_one_third_eq]
    have hpos : 0 < 9 - 17 * t := by linarith [ht.2]
    positivity
  have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (areaBohrPoly_continuous t).continuousOn ⟨h0.le, h13.le⟩
  rcases hivt with ⟨ρ₀, hρ₀, hzero⟩
  refine ⟨ρ₀, ⟨lt_of_le_of_ne hρ₀.1 ?_, lt_of_le_of_ne hρ₀.2 ?_⟩, hzero⟩
  · intro h
    rw [← h, areaBohrPoly_zero] at hzero
    linarith [ht.1]
  · intro h
    rw [← h, hzero] at h13
    exact lt_irrefl 0 h13

private lemma areaBohrRoot_eq_of_root {t ρ₀ : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (9 / 17))
    (hρ₀ : ρ₀ ∈ Set.Ioo (0 : ℝ) (1 / 3)) (hzero : areaBohrPoly t ρ₀ = 0) :
    areaBohrRoot t = ρ₀ := by
  have hmono := (areaBohrPoly_strictMonoOn ht.1 (ht.2.le.trans (by norm_num))).mono
    (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) (1 / 3) ⊆ Set.Ici 0)
  have hset : {ρ : ℝ | ρ ∈ Set.Icc (0 : ℝ) (1 / 3) ∧ areaBohrPoly t ρ ≤ 0} = Set.Icc 0 ρ₀ := by
    ext ρ
    constructor
    · rintro ⟨hρ_icc, hnonpos⟩
      refine ⟨hρ_icc.1, ?_⟩
      by_contra hgt
      push Not at hgt
      linarith [hmono ⟨hρ₀.1.le, hρ₀.2.le⟩ hρ_icc hgt]
    · intro hρ_icc
      have hρ13 : ρ ≤ 1 / 3 := hρ_icc.2.trans hρ₀.2.le
      refine ⟨⟨hρ_icc.1, hρ13⟩, ?_⟩
      rcases eq_or_lt_of_le hρ_icc.2 with rfl | hlt
      · exact hzero.le
      · exact (hmono ⟨hρ_icc.1, hρ13⟩ ⟨hρ₀.1.le, hρ₀.2.le⟩ hlt).le.trans hzero.le
  rw [areaBohrRoot_def, hset, csSup_Icc hρ₀.1.le]

/-- For `t ∈ (0, 9 / 17)`, `areaBohrRoot t` lies in `(0, 1 / 3)`. -/
theorem areaBohrRoot_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (9 / 17)) :
    areaBohrRoot t ∈ Set.Ioo (0 : ℝ) (1 / 3) := by
  obtain ⟨ρ₀, hρ₀, hzero⟩ := exists_areaBohrRoot ht
  rwa [areaBohrRoot_eq_of_root ht hρ₀ hzero]

/-- For `t ∈ (0, 9 / 17)`, `areaBohrRoot t` is a root of `areaBohrPoly t`. -/
theorem areaBohrPoly_eq_zero {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (9 / 17)) :
    areaBohrPoly t (areaBohrRoot t) = 0 := by
  obtain ⟨ρ₀, hρ₀, hzero⟩ := exists_areaBohrRoot ht
  rwa [areaBohrRoot_eq_of_root ht hρ₀ hzero]

/-- Uniqueness of `areaBohrRoot t` among roots of `areaBohrPoly t` in `[0, 1 / 3]` for
`t ∈ (0, 9 / 17)`. -/
theorem eq_areaBohrRoot_of_mem_Icc {t ρ : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (9 / 17))
    (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 3)) (hzero : areaBohrPoly t ρ = 0) :
    ρ = areaBohrRoot t := by
  have hr := areaBohrRoot_mem_Ioo ht
  have hmono := (areaBohrPoly_strictMonoOn ht.1 (ht.2.le.trans (by norm_num))).mono
    (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) (1 / 3) ⊆ Set.Ici 0)
  exact hmono.injOn hρ ⟨hr.1.le, hr.2.le⟩ (hzero.trans (areaBohrPoly_eq_zero ht).symm)

/-- For `t ∈ (0, 9 / 17)` and `ρ ∈ [0, areaBohrRoot t]`, `areaBohrPoly t ρ ≤ 0`. -/
theorem areaBohrPoly_nonpos_of_le {t ρ : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (9 / 17))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ areaBohrRoot t) : areaBohrPoly t ρ ≤ 0 := by
  have hr := areaBohrRoot_mem_Ioo ht
  have hmono := (areaBohrPoly_strictMonoOn ht.1 (ht.2.le.trans (by norm_num))).monotoneOn
  have hle := hmono hρ0 hr.1.le hρ
  rwa [areaBohrPoly_eq_zero ht] at hle

/-- For `t ∈ (0, 9 / 17)` and `areaBohrRoot t < ρ`, `0 < areaBohrPoly t ρ`. -/
theorem areaBohrPoly_pos_of_gt {t ρ : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (9 / 17))
    (hρ : areaBohrRoot t < ρ) : 0 < areaBohrPoly t ρ := by
  have hr := areaBohrRoot_mem_Ioo ht
  have hmono := areaBohrPoly_strictMonoOn ht.1 (ht.2.le.trans (by norm_num))
  have hlt := hmono hr.1.le (hr.1.le.trans hρ.le) hρ
  rwa [areaBohrPoly_eq_zero ht] at hlt

/-- Strict monotonicity of `areaBohrRoot` on `(0, 9 / 17)`. -/
theorem areaBohrRoot_lt_of_lt {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂)
    (ht₂ : t₂ < 9 / 17) : areaBohrRoot t₁ < areaBohrRoot t₂ := by
  have h1_mem : t₁ ∈ Set.Ioo (0 : ℝ) (9 / 17) := ⟨ht₁, ht₁₂.trans ht₂⟩
  have h2_mem : t₂ ∈ Set.Ioo (0 : ℝ) (9 / 17) := ⟨ht₁.trans ht₁₂, ht₂⟩
  have hr₁ := areaBohrRoot_mem_Ioo h1_mem
  have hneg : areaBohrPoly t₂ (areaBohrRoot t₁) < 0 := by
    rw [← areaBohrPoly_eq_zero h1_mem]
    exact areaBohrPoly_lt_of_lt_t ht₁₂ ⟨hr₁.1.le, hr₁.2.le⟩
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · rw [← heq, areaBohrPoly_eq_zero h2_mem] at hneg
    exact lt_irrefl 0 hneg
  · linarith [areaBohrPoly_pos_of_gt h2_mem hgt]

/-- Monotonicity of `areaBohrRoot` on `(0, 9 / 17)`. -/
theorem areaBohrRoot_le_of_le {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂ : t₂ < 9 / 17) : areaBohrRoot t₁ ≤ areaBohrRoot t₂ := by
  rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
  · exact le_rfl
  · exact (areaBohrRoot_lt_of_lt ht₁ hlt ht₂).le

/-- For `9 / 17 ≤ t`, `areaBohrRoot t = 1 / 3`. -/
theorem areaBohrRoot_of_le {t : ℝ} (ht : 9 / 17 ≤ t) : areaBohrRoot t = 1 / 3 := by
  have hset : {ρ : ℝ | ρ ∈ Set.Icc (0 : ℝ) (1 / 3) ∧ areaBohrPoly t ρ ≤ 0} =
      Set.Icc (0 : ℝ) (1 / 3) := by
    ext ρ
    exact ⟨fun h ↦ h.1, fun hρ ↦ ⟨hρ, areaBohrPoly_nonpos_of_nine_seventeenths_le ht hρ⟩⟩
  rw [areaBohrRoot_def, hset, csSup_Icc (by norm_num)]

/-- The repaired critical threshold `areaBohrRadius t` for `(n : ℝ) * ‖z‖` in Theorem 2.5
(equal to `areaBohrRoot t` for `t < 9 / 17` and `1 / 3` for `9 / 17 ≤ t`). -/
noncomputable def areaBohrRadius (t : ℝ) : ℝ :=
  @ite ℝ (t < 9 / 17) (Classical.propDecidable _) (areaBohrRoot t) (1 / 3)

/-- Definitional expansion of `areaBohrRadius`. -/
theorem areaBohrRadius_def (t : ℝ) [inst : Decidable (t < 9 / 17)] :
    areaBohrRadius t = if t < 9 / 17 then areaBohrRoot t else 1 / 3 := by
  rw [areaBohrRadius, Subsingleton.elim (Classical.propDecidable (t < 9 / 17)) inst]

/-- Evaluation lemma for `areaBohrRadius`. -/
@[simp, grind =]
theorem areaBohrRadius_apply (t : ℝ) [inst : Decidable (t < 9 / 17)] :
    areaBohrRadius t = if t < 9 / 17 then areaBohrRoot t else 1 / 3 := by
  rw [areaBohrRadius, Subsingleton.elim (Classical.propDecidable (t < 9 / 17)) inst]

/-- For `t < 9 / 17`, `areaBohrRadius t = areaBohrRoot t`. -/
theorem areaBohrRadius_of_lt {t : ℝ} (ht : t < 9 / 17) :
    areaBohrRadius t = areaBohrRoot t := by
  classical
  rw [areaBohrRadius_apply, ite_eq_left_iff]
  intro hnot
  exact absurd ht hnot

/-- For `9 / 17 ≤ t`, `areaBohrRadius t = 1 / 3`. -/
theorem areaBohrRadius_of_le {t : ℝ} (ht : 9 / 17 ≤ t) :
    areaBohrRadius t = 1 / 3 := by
  classical
  rw [areaBohrRadius_apply, ite_eq_right_iff]
  intro hlt
  linarith

/-- At `t = 1`, `areaBohrRadius 1 = 1 / 3`. -/
theorem areaBohrRadius_one : areaBohrRadius 1 = 1 / 3 :=
  areaBohrRadius_of_le (by norm_num)

/-- For every `0 < t`, `areaBohrRadius t ∈ (0, 1 / 3]`. -/
theorem areaBohrRadius_mem_Ioc {t : ℝ} (ht : 0 < t) :
    areaBohrRadius t ∈ Set.Ioc (0 : ℝ) (1 / 3) := by
  rcases lt_or_ge t (9 / 17) with hlt | hle
  · rw [areaBohrRadius_of_lt hlt]
    have hmem := areaBohrRoot_mem_Ioo ⟨ht, hlt⟩
    exact ⟨hmem.1, hmem.2.le⟩
  · rw [areaBohrRadius_of_le hle]
    exact ⟨by norm_num, le_rfl⟩

/-- Positivity of `areaBohrRadius t` for `0 < t`. -/
theorem areaBohrRadius_pos {t : ℝ} (ht : 0 < t) : 0 < areaBohrRadius t :=
  (areaBohrRadius_mem_Ioc ht).1

/-- Upper bound `areaBohrRadius t ≤ 1 / 3` for `0 < t`. -/
theorem areaBohrRadius_le_one_third {t : ℝ} (ht : 0 < t) : areaBohrRadius t ≤ 1 / 3 :=
  (areaBohrRadius_mem_Ioc ht).2

/-- Monotonicity of `areaBohrRadius` on `(0, ∞)`. -/
theorem areaBohrRadius_le_of_le {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h : t₁ ≤ t₂) :
    areaBohrRadius t₁ ≤ areaBohrRadius t₂ := by
  rcases lt_or_ge t₂ (9 / 17) with ht₂ | ht₂
  · rw [areaBohrRadius_of_lt (h.trans_lt ht₂), areaBohrRadius_of_lt ht₂]
    exact areaBohrRoot_le_of_le ht₁ h ht₂
  · rw [areaBohrRadius_of_le ht₂]
    exact areaBohrRadius_le_one_third ht₁

/-- For `0 < t` and `ρ ∈ [0, areaBohrRadius t]`, `areaBohrPoly t ρ ≤ 0`. -/
theorem areaBohrPoly_nonpos_of_le_areaBohrRadius {t ρ : ℝ} (ht : 0 < t) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ areaBohrRadius t) : areaBohrPoly t ρ ≤ 0 := by
  rcases lt_or_ge t (9 / 17) with hlt | hle
  · rw [areaBohrRadius_of_lt hlt] at hρ
    exact areaBohrPoly_nonpos_of_le ⟨ht, hlt⟩ hρ0 hρ
  · rw [areaBohrRadius_of_le hle] at hρ
    exact areaBohrPoly_nonpos_of_nine_seventeenths_le hle ⟨hρ0, hρ⟩

/-- The literal piecewise threshold stated in Theorem 2.5 of the paper, which writes
`1 / (3 * n)` instead of `1 / 3` for `t ∈ [9 / 17, 1]`. -/
noncomputable def areaBohrRadiusPaper (n : ℕ) (t : ℝ) : ℝ :=
  @ite ℝ (t < 9 / 17) (Classical.propDecidable _) (areaBohrRoot t) (1 / (3 * (n : ℝ)))

/-- Definitional expansion of `areaBohrRadiusPaper`. -/
theorem areaBohrRadiusPaper_def (n : ℕ) (t : ℝ) [inst : Decidable (t < 9 / 17)] :
    areaBohrRadiusPaper n t =
      if t < 9 / 17 then areaBohrRoot t else 1 / (3 * (n : ℝ)) := by
  rw [areaBohrRadiusPaper, Subsingleton.elim (Classical.propDecidable (t < 9 / 17)) inst]

/-- Evaluation lemma for `areaBohrRadiusPaper`. -/
@[simp, grind =]
theorem areaBohrRadiusPaper_apply (n : ℕ) (t : ℝ) [inst : Decidable (t < 9 / 17)] :
    areaBohrRadiusPaper n t =
      if t < 9 / 17 then areaBohrRoot t else 1 / (3 * (n : ℝ)) := by
  rw [areaBohrRadiusPaper, Subsingleton.elim (Classical.propDecidable (t < 9 / 17)) inst]

/-- For `1 ≤ n`, `areaBohrRadiusPaper n t ≤ areaBohrRadius t`. -/
theorem areaBohrRadiusPaper_le_areaBohrRadius {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    areaBohrRadiusPaper n t ≤ areaBohrRadius t := by
  classical
  rw [areaBohrRadiusPaper_apply, areaBohrRadius_apply]
  split_ifs with ht
  · exact le_rfl
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hle : (3 : ℝ) ≤ 3 * (n : ℝ) := by linarith
    exact one_div_le_one_div_of_le (by norm_num) hle

/-- For `2 ≤ n` and `9 / 17 ≤ t`, `areaBohrRadiusPaper n t < areaBohrRadius t`. -/
theorem areaBohrRadiusPaper_lt_areaBohrRadius {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 9 / 17 ≤ t) :
    areaBohrRadiusPaper n t < areaBohrRadius t := by
  classical
  rw [areaBohrRadiusPaper_apply, areaBohrRadius_apply, ite_eq_right (not_lt.mpr ht),
    ite_eq_right (not_lt.mpr ht)]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : (3 : ℝ) < 3 * (n : ℝ) := by linarith
  exact one_div_lt_one_div_of_lt (by norm_num) hlt

end Radii

/-! ### Section 2: Multidimensional Area-Weighted Bohr Inequality (Theorem 2.5) -/

section MultidimInequality

private lemma areaTail_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {z : Fin n → ℂ} {s : ℝ} (hzs : ‖z‖ ≤ s)
    (hs1 : s < 1) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ∑ α ∈ Complex.degreeEqFinset n (k + 1),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j : Fin n, ‖z j‖ ^ (2 * α j)) ≤
      (1 - ‖f 0‖ ^ 2) ^ 2 * s ^ 2 / (1 - s ^ 2) ^ 2 := by
  have hs0 : 0 ≤ s := (norm_nonneg z).trans hzs
  have hs2_lt : s ^ 2 < 1 := by nlinarith
  have hnorm_s2 : ‖s ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg s)]
    exact hs2_lt
  have hchoose := hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm_s2
  have hgeom : HasSum (fun k : ℕ ↦
      ((1 - ‖f 0‖ ^ 2) ^ 2 * s ^ 2) * (((k + 1).choose 1 : ℝ) * (s ^ 2) ^ k))
      (((1 - ‖f 0‖ ^ 2) ^ 2 * s ^ 2) * (1 / (1 - s ^ 2) ^ (1 + 1))) :=
    hchoose.mul_left _
  have hterm : ∀ k : ℕ,
      ((k + 1 : ℕ) : ℝ) * ∑ α ∈ Complex.degreeEqFinset n (k + 1),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j : Fin n, ‖z j‖ ^ (2 * α j) ≤
      ((1 - ‖f 0‖ ^ 2) ^ 2 * s ^ 2) * (((k + 1).choose 1 : ℝ) * (s ^ 2) ^ k) := fun k ↦ by
    have hprod_le : ∀ α ∈ Complex.degreeEqFinset n (k + 1),
        ∏ j : Fin n, ‖z j‖ ^ (2 * α j) ≤ (s ^ 2) ^ (k + 1) := fun α hα ↦ by
      have hdeg : MultiIndex.degree α = k + 1 := Complex.mem_degreeEqFinset_iff.mp hα
      calc ∏ j : Fin n, ‖z j‖ ^ (2 * α j)
          = ∏ j : Fin n, (‖z j‖ ^ 2) ^ α j :=
            Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ ∏ j : Fin n, (s ^ 2) ^ α j := by
            gcongr with j _
            exact (norm_le_pi_norm z j).trans hzs
        _ = (s ^ 2) ^ (k + 1) := by
            rw [Finset.prod_pow_eq_pow_sum, ← MultiIndex.degree_def, hdeg]
    have hsum_sq : ∑ α ∈ Complex.degreeEqFinset n (k + 1),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 ≤ (1 - ‖f 0‖ ^ 2) ^ 2 :=
      sum_sq_holomorphicTaylorCoeff_degreeEq_le hf (Nat.succ_pos k)
    calc ((k + 1 : ℕ) : ℝ) * ∑ α ∈ Complex.degreeEqFinset n (k + 1),
          ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j : Fin n, ‖z j‖ ^ (2 * α j)
        ≤ ((k + 1 : ℕ) : ℝ) * ∑ α ∈ Complex.degreeEqFinset n (k + 1),
            ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 * (s ^ 2) ^ (k + 1) := by
          gcongr with α hα
          exact hprod_le α hα
      _ = ((k + 1 : ℕ) : ℝ) * ((∑ α ∈ Complex.degreeEqFinset n (k + 1),
            ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2) * (s ^ 2) ^ (k + 1)) := by
          rw [Finset.sum_mul]
      _ ≤ ((k + 1 : ℕ) : ℝ) * ((1 - ‖f 0‖ ^ 2) ^ 2 * (s ^ 2) ^ (k + 1)) := by gcongr
      _ = ((1 - ‖f 0‖ ^ 2) ^ 2 * s ^ 2) * (((k + 1).choose 1 : ℝ) * (s ^ 2) ^ k) := by
          rw [Nat.choose_one_right, pow_succ']
          ring
  have hsumm : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
      ∑ α ∈ Complex.degreeEqFinset n (k + 1),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j : Fin n, ‖z j‖ ^ (2 * α j)) :=
    hgeom.summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity))
      hterm
  calc ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ∑ α ∈ Complex.degreeEqFinset n (k + 1),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ ^ 2 * ∏ j : Fin n, ‖z j‖ ^ (2 * α j)
      ≤ ∑' k : ℕ, ((1 - ‖f 0‖ ^ 2) ^ 2 * s ^ 2) *
          (((k + 1).choose 1 : ℝ) * (s ^ 2) ^ k) :=
        hsumm.tsum_le_tsum hterm hgeom.summable
    _ = ((1 - ‖f 0‖ ^ 2) ^ 2 * s ^ 2) * (1 / (1 - s ^ 2) ^ (1 + 1)) := hgeom.tsum_eq
    _ = (1 - ‖f 0‖ ^ 2) ^ 2 * s ^ 2 / (1 - s ^ 2) ^ 2 := by
        rw [show (1 + 1 : ℕ) = 2 from rfl, mul_one_div]

private lemma areaBohrUpper_le_one {t s x : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hs0 : 0 ≤ s) (hs : s ≤ areaBohrRadius t) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    t * (x + (1 - x ^ 2) * s / (1 - s)) +
      (1 - t) * ((1 - x ^ 2) ^ 2 * s ^ 2 / (1 - s ^ 2) ^ 2) ≤ 1 := by
  have hs3 : s ≤ 1 / 3 := hs.trans (areaBohrRadius_le_one_third ht.1)
  have hs1 : s < 1 := hs3.trans_lt (by norm_num)
  have hs2_lt : s ^ 2 < 1 := by nlinarith
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  have h1s2_pos : 0 < 1 - s ^ 2 := sub_pos.mpr hs2_lt
  let φ : ℝ := (1 - s ^ 2) ^ 2 * (t * x - 1) +
    t * s * (1 + s) * (1 - s ^ 2) * (1 - x ^ 2) + s ^ 2 * (1 - t) * (1 - x ^ 2) ^ 2
  have hpsi : areaBohrPoly t s ≤ 0 :=
    areaBohrPoly_nonpos_of_le_areaBohrRadius ht.1 hs0 hs
  have hdiff : (t - 1) * (1 - s ^ 2) ^ 2 - φ =
      (1 - x) * (t * (1 + s) * (1 - s ^ 2) * (1 - 3 * s) -
        s * areaBohrPoly t s * (1 - x) + s ^ 2 * (1 - t) * (1 - x) ^ 2 * (3 + x)) := by
    dsimp [φ]
    rw [areaBohrPoly_apply]
    ring
  have hterm1 : 0 ≤ t * (1 + s) * (1 - s ^ 2) * (1 - 3 * s) :=
    mul_nonneg (mul_nonneg (mul_nonneg ht.1.le (by linarith)) h1s2_pos.le) (by linarith)
  have hterm2 : 0 ≤ -(s * areaBohrPoly t s * (1 - x)) := by
    have hnonpos : s * areaBohrPoly t s * (1 - x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs0 hpsi)
        (sub_nonneg.mpr hx.2)
    linarith
  have hterm3 : 0 ≤ s ^ 2 * (1 - t) * (1 - x) ^ 2 * (3 + x) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg s) (sub_nonneg.mpr ht.2))
      (sq_nonneg (1 - x))) (by linarith [hx.1])
  have hrhs_nonneg : 0 ≤ (1 - x) * (t * (1 + s) * (1 - s ^ 2) * (1 - 3 * s) -
      s * areaBohrPoly t s * (1 - x) + s ^ 2 * (1 - t) * (1 - x) ^ 2 * (3 + x)) :=
    mul_nonneg (sub_nonneg.mpr hx.2) (by linarith)
  have hphi_one : (t - 1) * (1 - s ^ 2) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) (sq_nonneg _)
  have hphi_nonpos : φ ≤ 0 := by linarith
  have hid : t * (x + (1 - x ^ 2) * s / (1 - s)) +
      (1 - t) * ((1 - x ^ 2) ^ 2 * s ^ 2 / (1 - s ^ 2) ^ 2) - 1 =
      φ / (1 - s ^ 2) ^ 2 := by
    dsimp [φ]
    field_simp [h1s_pos.ne', h1s2_pos.ne']
    ring
  have hdiv_nonpos : φ / (1 - s ^ 2) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hphi_nonpos (sq_nonneg _)
  linarith

private lemma areaBohrSum_le_one_of_bohrSum_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    {z : Fin n → ℂ} {s : ℝ} (hzs : ‖z‖ ≤ s) (hs : s ≤ areaBohrRadius t)
    (hbs : bohrSum f z ≤ ‖f 0‖ + (1 - ‖f 0‖ ^ 2) * s / (1 - s)) :
    areaBohrSum f t z ≤ 1 := by
  have hs0 : 0 ≤ s := (norm_nonneg z).trans hzs
  have hs1 : s < 1 := hs.trans_lt ((areaBohrRadius_le_one_third ht.1).trans_lt (by norm_num))
  have htail := areaTail_le hf hzs hs1
  have hcomb : areaBohrSum f t z ≤
      t * (‖f 0‖ + (1 - ‖f 0‖ ^ 2) * s / (1 - s)) +
        (1 - t) * ((1 - ‖f 0‖ ^ 2) ^ 2 * s ^ 2 / (1 - s ^ 2) ^ 2) := by
    rw [areaBohrSum_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left hbs ht.1.le)
      (mul_le_mul_of_nonneg_left htail (sub_nonneg.mpr ht.2))
  exact hcomb.trans (areaBohrUpper_le_one ht hs0 hs ⟨norm_nonneg _, hf.norm_apply_zero_le_one⟩)

/-- **Theorem 2.5 (Area-weighted multidimensional Bohr inequality)**: for `1 ≤ n`,
`t ∈ (0, 1]`, `f ∈ Complex.IsPolydiscSchur n`, and `z : Fin n → ℂ` satisfying
`(n : ℝ) * ‖z‖ ≤ areaBohrRadius t`, we have `areaBohrSum f t z ≤ 1`. -/
theorem areaBohrSum_le_one {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    {f : (Fin n → ℂ) → ℂ} (hf : Complex.IsPolydiscSchur n f) {z : Fin n → ℂ}
    (hz : (n : ℝ) * ‖z‖ ≤ areaBohrRadius t) :
    areaBohrSum f t z ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hzs : ‖z‖ ≤ (n : ℝ) * ‖z‖ := le_mul_of_one_le_left (norm_nonneg z) hn1
  have hs1 : (n : ℝ) * ‖z‖ < 1 :=
    hz.trans_lt ((areaBohrRadius_le_one_third ht.1).trans_lt (by norm_num))
  exact areaBohrSum_le_one_of_bohrSum_le hf ht hzs hz (bohrSum_le_add_mul hf hs1)

/-- Theorem 2.5 at the paper's literal threshold `(n : ℝ) * ‖z‖ ≤ areaBohrRadiusPaper n t`. -/
theorem areaBohrSum_le_one_of_le_paper {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) {f : (Fin n → ℂ) → ℂ} (hf : Complex.IsPolydiscSchur n f)
    {z : Fin n → ℂ} (hz : (n : ℝ) * ‖z‖ ≤ areaBohrRadiusPaper n t) :
    areaBohrSum f t z ≤ 1 :=
  areaBohrSum_le_one hn ht hf (hz.trans (areaBohrRadiusPaper_le_areaBohrRadius hn t))

/-- Improved `√n`-scaled area-weighted Bohr inequality on the unit polydisc via the
Boas--Khavinson `L²` tail bound: `areaBohrSum f t z ≤ 1` holds whenever `1 ≤ n`,
`t ∈ (0, 1]`, `f ∈ Complex.IsPolydiscSchur n`, and `Real.sqrt n * ‖z‖ ≤ areaBohrRadius t`. -/
theorem areaBohrSum_le_one_of_sqrt_mul_norm_le {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {z : Fin n → ℂ}
    (hz : Real.sqrt n * ‖z‖ ≤ areaBohrRadius t) :
    areaBohrSum f t z ≤ 1 := by
  have h1n : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hzs : ‖z‖ ≤ Real.sqrt n * ‖z‖ := le_mul_of_one_le_left (norm_nonneg z) h1n
  have hs1 : Real.sqrt n * ‖z‖ < 1 :=
    hz.trans_lt ((areaBohrRadius_le_one_third ht.1).trans_lt (by norm_num))
  have hz_ball : z ∈ ball (0 : Fin n → ℂ) 1 := mem_ball_zero_iff.mpr (hzs.trans_lt hs1)
  have hbs : bohrSum f z ≤
      ‖f 0‖ + (1 - ‖f 0‖ ^ 2) * (Real.sqrt n * ‖z‖) / (1 - Real.sqrt n * ‖z‖) := by
    rw [bohrSum_eq_norm_zero_add_tsum hf hz_ball]
    gcongr
    simpa only [pow_one] using bohrTail_le_sqrt hf le_rfl hs1
  exact areaBohrSum_le_one_of_bohrSum_le hf ht hzs hz hbs

/-- At `t = 1`, `areaBohrSum f 1 z = bohrSum f z`. -/
theorem areaBohrSum_one {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    areaBohrSum f 1 z = bohrSum f z := by
  simp [areaBohrSum_apply]

/-- Remark (`t = 1`): specializing `areaBohrSum_le_one` at `t = 1` recovers the classical
polydisc Bohr inequality `bohrSum f z ≤ 1` for `(n : ℝ) * ‖z‖ ≤ 1 / 3`. -/
theorem bohrSum_le_one_of_areaBohr {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : Complex.IsPolydiscSchur n f) {z : Fin n → ℂ} (hz : (n : ℝ) * ‖z‖ ≤ 1 / 3) :
    bohrSum f z ≤ 1 := by
  rw [← areaBohrSum_one f z]
  exact areaBohrSum_le_one hn ⟨zero_lt_one, le_rfl⟩ hf (by rwa [areaBohrRadius_one])

end MultidimInequality

/-! ### Section 3: Theorem F, 1D Sharpness at `t = 1`, and Non-Sharpness -/

section UnivariateAndSharpness

/-- **Theorem F (Bounded-by-one variant)**: for `g ∈ Complex.IsBoundedByOneOnDisc`,
`t ∈ (0, 1]`, and `0 ≤ r ≤ areaBohrRadius t`,
`t * Complex.bohrMajorant g r + (1 - t) * (Complex.discSubdiskArea g r / Real.pi) ≤ 1`. -/
theorem theoremF_finOne_of_isBoundedByOneOnDisc {g : ℂ → ℂ}
    (hg : Complex.IsBoundedByOneOnDisc g) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ areaBohrRadius t) :
    t * Complex.bohrMajorant g r + (1 - t) * (Complex.discSubdiskArea g r / Real.pi) ≤ 1 := by
  let F : (Fin 1 → ℂ) → ℂ := fun z ↦ g (z 0)
  let z : Fin 1 → ℂ := fun _ ↦ (r : ℂ)
  have hF : Complex.IsPolydiscSchur 1 F := by
    rw [isPolydiscSchur_finOne_iff]
    exact Complex.isDiskSchur_iff.mpr ⟨hg.differentiableOn, fun ζ hζ ↦ hg.norm_le_one hζ⟩
  have hzn : ‖z‖ = r := by
    dsimp [z]
    rw [pi_norm_const, Complex.norm_of_nonneg hr0]
  have hr1 : r < 1 := hr.trans_lt ((areaBohrRadius_le_one_third ht.1).trans_lt (by norm_num))
  have hz_ball : z ∈ ball (0 : Fin 1 → ℂ) 1 := by
    rw [mem_ball_zero_iff, hzn]
    exact hr1
  have hzr : ((1 : ℕ) : ℝ) * ‖z‖ ≤ areaBohrRadius t := by
    rw [Nat.cast_one, one_mul, hzn]
    exact hr
  have hle := areaBohrSum_le_one le_rfl ht hF hzr
  have heq := areaBohrSum_finOne hF.differentiableOn hz_ball t
  have h1d : (fun ζ : ℂ ↦ F (fun _ ↦ ζ)) = g := rfl
  have hz0 : ‖z 0‖ = r := by
    dsimp [z]
    exact Complex.norm_of_nonneg hr0
  rw [h1d, hz0] at heq
  linarith

/-- **Theorem F (1D area-weighted Bohr inequality)**: for `g ∈ Complex.IsUnitDiscSelfMap`,
`t ∈ (0, 1]`, and `0 ≤ r ≤ areaBohrRadius t`,
`t * Complex.bohrMajorant g r + (1 - t) * (Complex.discSubdiskArea g r / Real.pi) ≤ 1`. -/
theorem theoremF_finOne {g : ℂ → ℂ} (hg : Complex.IsUnitDiscSelfMap g)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ areaBohrRadius t) :
    t * Complex.bohrMajorant g r + (1 - t) * (Complex.discSubdiskArea g r / Real.pi) ≤ 1 :=
  theoremF_finOne_of_isBoundedByOneOnDisc hg.isBoundedByOneOnDisc ht hr0 hr

/-- Sharpness of `theoremF_finOne` at `t = 1`: for every `r ∈ (areaBohrRadius 1, 1)`, there
exists `g ∈ Complex.IsUnitDiscSelfMap` with `1 < Complex.bohrMajorant g r`. -/
theorem exists_isUnitDiscSelfMap_one_lt_theoremF_finOne_one {r : ℝ}
    (hr : r ∈ Set.Ioo (areaBohrRadius 1) 1) :
    ∃ g : ℂ → ℂ, Complex.IsUnitDiscSelfMap g ∧
      1 < 1 * Complex.bohrMajorant g r + (1 - 1) * (Complex.discSubdiskArea g r / Real.pi) := by
  have hr3 : 1 / 3 < r := by
    have h := hr.1
    rwa [areaBohrRadius_one] at h
  have hr_pos : 0 < r := (by norm_num : (0 : ℝ) < 1 / 3).trans hr3
  let a : ℝ := (r + 1) / (4 * r)
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := by
    dsimp [a]
    rw [div_lt_one (by positivity)]
    linarith
  have ha_abs : |a| < 1 := by
    rw [abs_of_nonneg ha0]
    exact ha1
  have hbm := Complex.bohrMajorant_bohrExtremal ⟨ha0, ha1⟩ hr_pos.le hr.2
  have h1ar : 0 < 1 - a * r := by
    nlinarith [ha0, ha1, hr_pos, hr.2]
  have hid : a + (1 - a ^ 2) * r / (1 - a * r) - 1 =
      (1 - a) * ((2 * r) * a + r - 1) / (1 - a * r) := by
    field_simp [h1ar.ne']
    ring
  have hlin : (2 * r) * a + r - 1 = (3 * r - 1) / 2 := by
    dsimp [a]
    field_simp [hr_pos.ne']
    ring
  have hgt : 1 < Complex.bohrMajorant (Complex.bohrExtremal a) r := by
    have hpos : 0 < (1 - a) * ((3 * r - 1) / 2) / (1 - a * r) := by
      have h1a : 0 < 1 - a := sub_pos.mpr ha1
      have h3r : 0 < 3 * r - 1 := by linarith
      positivity
    rw [hlin] at hid
    linarith [hbm, hid]
  refine ⟨Complex.bohrExtremal a, Complex.isUnitDiscSelfMap_bohrExtremal ha_abs, ?_⟩
  simpa using hgt

/-- Sharpness of `areaBohrSum` in dimension `n = 1` at `t = 1`: for every
`r ∈ (areaBohrRadius 1, 1)`, there exist `f ∈ Complex.IsPolydiscStrictSchur 1` and
`z : Fin 1 → ℂ` with `‖z‖ = r` such that `1 < areaBohrSum f 1 z`. -/
theorem exists_isPolydiscStrictSchur_one_lt_areaBohrSum_finOne_one {r : ℝ}
    (hr : r ∈ Set.Ioo (areaBohrRadius 1) 1) :
    ∃ f : (Fin 1 → ℂ) → ℂ, Complex.IsPolydiscStrictSchur 1 f ∧
      ∃ z : Fin 1 → ℂ, ‖z‖ = r ∧ 1 < areaBohrSum f 1 z := by
  have hr3 : 1 / 3 < r := by
    have h := hr.1
    rwa [areaBohrRadius_one] at h
  have hr_pos : 0 < r := (by norm_num : (0 : ℝ) < 1 / 3).trans hr3
  let a : ℝ := (r + 1) / (4 * r)
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := by
    dsimp [a]
    rw [div_lt_one (by positivity)]
    linarith
  have ha_mem : a ∈ Set.Ico (0 : ℝ) 1 := ⟨ha0, ha1⟩
  let f : (Fin 1 → ℂ) → ℂ := multidimBohrExtremal 1 a
  let z : Fin 1 → ℂ := fun _ ↦ (r : ℂ)
  have hf : Complex.IsPolydiscStrictSchur 1 f :=
    isPolydiscStrictSchur_multidimBohrExtremal_finOne ha_mem
  have hzn : ‖z‖ = r := by
    dsimp [z]
    rw [pi_norm_const, Complex.norm_of_nonneg hr_pos.le]
  have h1d : (fun ζ : ℂ ↦ f (fun _ ↦ ζ)) = Complex.bohrExtremal a := by
    funext ζ
    simp [f]
  have h1ar : 0 < 1 - a * r := by
    nlinarith [ha0, ha1, hr_pos, hr.2]
  have hbm := Complex.bohrMajorant_bohrExtremal ha_mem hr_pos.le hr.2
  have hid : a + (1 - a ^ 2) * r / (1 - a * r) - 1 =
      (1 - a) * ((2 * r) * a + r - 1) / (1 - a * r) := by
    field_simp [h1ar.ne']
    ring
  have hlin : (2 * r) * a + r - 1 = (3 * r - 1) / 2 := by
    dsimp [a]
    field_simp [hr_pos.ne']
    ring
  have hgt : 1 < areaBohrSum f 1 z := by
    rw [areaBohrSum_one, bohrSum_finOne hf.differentiableOn z, h1d,
      show ‖z 0‖ = r from Complex.norm_of_nonneg hr_pos.le]
    have hpos : 0 < (1 - a) * ((3 * r - 1) / 2) / (1 - a * r) := by
      have h1a : 0 < 1 - a := sub_pos.mpr ha1
      have h3r : 0 < 3 * r - 1 := by linarith
      positivity
    rw [hlin] at hid
    linarith [hbm, hid]
  exact ⟨f, hf, z, hzn, hgt⟩

private lemma areaBohrUpper_lt_one_bound {t s R x : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hs0 : 0 ≤ s) (hsR : s ≤ R) (h3R : 1 / 3 < R) (hR_half : R ≤ 1 / 2)
    (hR_frac : R ≤ (5 + 4 * t) / (5 + 22 * t)) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    t * (x + (1 - x ^ 2) * s / (1 - s)) +
      (1 - t) * ((1 - x ^ 2) ^ 2 * s ^ 2 / (1 - s ^ 2) ^ 2) ≤ 1 := by
  have hden_pos : 0 < 5 + 22 * t := by linarith [ht.1]
  have hs1 : s < 1 := (hsR.trans hR_half).trans_lt (by norm_num)
  have hR1 : R < 1 := hR_half.trans_lt (by norm_num)
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  have h1R_pos : 0 < 1 - R := sub_pos.mpr hR1
  have h1x2_nonneg : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsR_div : s / (1 - s) ≤ R / (1 - R) := by
    rw [div_le_div_iff₀ h1s_pos h1R_pos]
    linarith [hsR]
  have hbohr_R : x + (1 - x ^ 2) * s / (1 - s) ≤ 1 + (3 * R - 1) / (1 - R) := by
    have h1 : x + (1 - x ^ 2) * s / (1 - s) ≤ x + (1 - x ^ 2) * R / (1 - R) := by
      have hm := mul_le_mul_of_nonneg_left hsR_div h1x2_nonneg
      linarith [mul_div_assoc (1 - x ^ 2) s (1 - s), mul_div_assoc (1 - x ^ 2) R (1 - R)]
    have heq : x + (1 - x ^ 2) * R / (1 - R) - 1 =
        (1 - x) * ((1 + x) * R - (1 - R)) / (1 - R) := by
      field_simp [h1R_pos.ne']
      ring
    have hnum : (1 - x) * ((1 + x) * R - (1 - R)) ≤ 3 * R - 1 := by
      have h3 : (1 + x) * R - (1 - R) ≤ 3 * R - 1 := by
        nlinarith [hx.2, h3R]
      have hpos : 0 ≤ 3 * R - 1 := by linarith
      nlinarith [hx.1, hx.2]
    have hdiv : (1 - x) * ((1 + x) * R - (1 - R)) / (1 - R) ≤ (3 * R - 1) / (1 - R) :=
      div_le_div_of_nonneg_right hnum h1R_pos.le
    linarith
  have harea_49 : (1 - x ^ 2) ^ 2 * s ^ 2 / (1 - s ^ 2) ^ 2 ≤ 4 / 9 := by
    have hs_half : s ≤ 1 / 2 := hsR.trans hR_half
    have hnum : (1 - x ^ 2) ^ 2 * s ^ 2 ≤ 1 / 4 := by
      have h1x2_le : (1 - x ^ 2) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hs2_le : s ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [sq_nonneg (1 - x ^ 2), sq_nonneg s]
    have hden_ge : 9 / 16 ≤ (1 - s ^ 2) ^ 2 := by
      have h1s2_ge : 3 / 4 ≤ 1 - s ^ 2 := by nlinarith
      nlinarith
    rw [div_le_div_iff₀ (sq_pos_of_pos (by nlinarith : 0 < 1 - s ^ 2)) (by norm_num)]
    linarith
  have hcomb : t * (x + (1 - x ^ 2) * s / (1 - s)) +
      (1 - t) * ((1 - x ^ 2) ^ 2 * s ^ 2 / (1 - s ^ 2) ^ 2) ≤
      t * (1 + (3 * R - 1) / (1 - R)) + (1 - t) * (4 / 9) :=
    add_le_add (mul_le_mul_of_nonneg_left hbohr_R ht.1.le)
      (mul_le_mul_of_nonneg_left harea_49 (sub_nonneg.mpr ht.2.le))
  have hid_fin : t * (1 + (3 * R - 1) / (1 - R)) + (1 - t) * (4 / 9) - 1 =
      ((5 + 22 * t) * R - (5 + 4 * t)) / (9 * (1 - R)) := by
    field_simp [h1R_pos.ne']
    ring
  have hR_mul : (5 + 22 * t) * R ≤ 5 + 4 * t := by
    linarith [(le_div_iff₀ hden_pos).mp hR_frac]
  have hfin_nonpos : ((5 + 22 * t) * R - (5 + 4 * t)) / (9 * (1 - R)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hR_mul) (by positivity)
  linarith

/-- Non-sharpness of `areaBohrRadius t` for `t ∈ (0, 1)` (including `n = 1`): for every
`1 ≤ n` and `t ∈ (0, 1)`, there exists `R ∈ (areaBohrRadius t, 1)` (strictly exceeding `1 / 3`)
such that `areaBohrSum f t z ≤ 1` holds for all `f ∈ Complex.IsPolydiscSchur n` and
`(n : ℝ) * ‖z‖ ≤ R`. -/
theorem not_sharp_areaBohrRadius_of_lt_one {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ R : ℝ, areaBohrRadius t < R ∧ R < 1 ∧
      ∀ {f : (Fin n → ℂ) → ℂ}, Complex.IsPolydiscSchur n f →
        ∀ {z : Fin n → ℂ}, (n : ℝ) * ‖z‖ ≤ R → areaBohrSum f t z ≤ 1 := by
  let R : ℝ := min (1 / 2) ((5 + 4 * t) / (5 + 22 * t))
  have hden_pos : 0 < 5 + 22 * t := by linarith [ht.1]
  have h3_lt : 1 / 3 < (5 + 4 * t) / (5 + 22 * t) := by
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    linarith [ht.2]
  have h3R : 1 / 3 < R := lt_min (by norm_num) h3_lt
  have hR_le_half : R ≤ 1 / 2 := min_le_left _ _
  have hR_le_frac : R ≤ (5 + 4 * t) / (5 + 22 * t) := min_le_right _ _
  have hR_lt_one : R < 1 := hR_le_half.trans_lt (by norm_num)
  have hrad_lt : areaBohrRadius t < R :=
    (areaBohrRadius_le_one_third ht.1).trans_lt h3R
  refine ⟨R, hrad_lt, hR_lt_one, fun {f} hf {z} hz ↦ ?_⟩
  let s : ℝ := (n : ℝ) * ‖z‖
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hzs : ‖z‖ ≤ s := le_mul_of_one_le_left (norm_nonneg z) hn1
  have hs0 : 0 ≤ s := (norm_nonneg z).trans hzs
  have hs1 : s < 1 := hz.trans_lt hR_lt_one
  have hbs := bohrSum_le_add_mul hf hs1
  have htail := areaTail_le hf hzs hs1
  have hcomb : areaBohrSum f t z ≤
      t * (‖f 0‖ + (1 - ‖f 0‖ ^ 2) * s / (1 - s)) +
        (1 - t) * ((1 - ‖f 0‖ ^ 2) ^ 2 * s ^ 2 / (1 - s ^ 2) ^ 2) := by
    rw [areaBohrSum_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left hbs ht.1.le)
      (mul_le_mul_of_nonneg_left htail (sub_nonneg.mpr ht.2.le))
  exact hcomb.trans (areaBohrUpper_lt_one_bound ht hs0 hz h3R hR_le_half hR_le_frac
    ⟨norm_nonneg _, hf.norm_apply_zero_le_one⟩)

/-- Non-sharpness of `areaBohrRadius t / n` in dimension `2 ≤ n`: for every `2 ≤ n` and
`t ∈ (0, 1]`, `areaBohrSum f t z ≤ 1` holds on the strictly larger polydisc
`‖z‖ ≤ areaBohrRadius t / Real.sqrt n`. -/
theorem not_sharp_areaBohrRadius_of_two_le_dim {n : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ R : ℝ, areaBohrRadius t / (n : ℝ) < R ∧ R < 1 ∧
      ∀ {f : (Fin n → ℂ) → ℂ}, Complex.IsPolydiscSchur n f →
        ∀ {z : Fin n → ℂ}, ‖z‖ ≤ R → areaBohrSum f t z ≤ 1 := by
  let R : ℝ := areaBohrRadius t / Real.sqrt n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsn_gt : 1 < Real.sqrt n := by
    rw [Real.lt_sqrt zero_le_one, one_pow]
    exact_mod_cast (by omega : 1 < n)
  have hsn_pos : 0 < Real.sqrt n := zero_lt_one.trans hsn_gt
  have hrad_pos : 0 < areaBohrRadius t := areaBohrRadius_pos ht.1
  have hrad_le : areaBohrRadius t ≤ 1 / 3 := areaBohrRadius_le_one_third ht.1
  have hlt : areaBohrRadius t / (n : ℝ) < R := by
    dsimp [R]
    gcongr
    calc Real.sqrt n = 1 * Real.sqrt n := (one_mul _).symm
      _ < Real.sqrt n * Real.sqrt n := by gcongr
      _ = n := Real.mul_self_sqrt hn_pos.le
  have hR1 : R < 1 := by
    dsimp [R]
    rw [div_lt_one hsn_pos]
    exact hrad_le.trans_lt (by linarith)
  refine ⟨R, hlt, hR1, fun {f} hf {z} hz ↦ ?_⟩
  have hsqrt_le : Real.sqrt n * ‖z‖ ≤ areaBohrRadius t := by
    calc Real.sqrt n * ‖z‖
        ≤ Real.sqrt n * R := mul_le_mul_of_nonneg_left hz hsn_pos.le
      _ = areaBohrRadius t := mul_div_cancel₀ _ hsn_pos.ne'
  exact areaBohrSum_le_one_of_sqrt_mul_norm_le (by omega) ht hf hsqrt_le

end UnivariateAndSharpness

end Papers.arxiv_2601_06630
