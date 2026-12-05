module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Pruss, "A simple integral
   representation of single-event scoring rules", arXiv:2603.00750 (v1),
   https://arxiv.org/abs/2603.00750. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00750.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Existence, Difference Corollaries, and Scoring-Rule Benchmarks

This module formalizes the remaining corollaries (existence of proper completions and linearity
for differences of continuous proper scoring rules) and verifies both discontinuous step-rule and
classical smooth/unbounded benchmark examples from Alexander R. Pruss, "A simple integral
representation of single-event scoring rules" (`arXiv:2603.00750v1`), under standard Lean axioms.

## Main declarations

- `exists_isProperScoringRule_first_iff`, `exists_isProperScoringRule_second_iff`:
  sharp existence characterizations showing which functions $T$ (resp. $F$) occur as the first
  (resp. second) component of a proper single-event scoring rule, together with the bounded-below
  corollaries `exists_isProperScoringRule_first_of_zero_ne_bot` and
  `exists_isProperScoringRule_second_of_one_ne_bot` and the strictly negative codomain
  specializations `exists_isProperScoringRule_first_lt_zero` and
  `exists_isProperScoringRule_second_lt_zero`.
- `isProperScoringRule_sub_iff`, `isProperScoringRule_sub_iff_real`: difference
  characterization showing that for any two proper scoring rules $(T_1, F_1)$ and $(T_2, F_2)$
  continuous at $0$ and $1$ (without requiring endpoint finiteness), $(T_1 - T_2, F_1 - F_2)$ is
  proper if and only if either $T_1 - T_2$ is monotone non-decreasing or $F_1 - F_2$ is antitone
  non-increasing.
- `stepFirst`, `stepSecond`, `not_continuousAt_stepFirst_one`, `stepSecond_one`,
  `isProperScoringRule_step`, `halfStepFirst`, `halfStepSecond`,
  `not_continuousAt_halfStepFirst_half`, `isProperScoringRule_halfStep`:
  discontinuous indicator step proper scoring rules (at $x = 1$ and at $x = 1/2$).
- `brierFirst`, `brierSecond`, `isProperScoringRule_brier`, `brierSecond_eq_reprSecond`,
  `brierFirst_eq_reprFirst`: Brier (quadratic) scoring rule benchmark.
- `logFirst`, `logSecond`, `isProperScoringRule_log`, `logSecond_eq_reprSecond`,
  `logFirst_eq_reprFirst`: logarithmic scoring rule benchmark (unbounded at both $0$ and $1$, yet
  continuous at $0$ and $1$).

## Source correspondence

- Component existence corollaries (`representation.tex`, lines 195–199):
  `exists_isProperScoringRule_first_iff`, `exists_isProperScoringRule_first_of_zero_ne_bot`,
  `exists_isProperScoringRule_first_lt_zero`, `exists_isProperScoringRule_second_iff`,
  `exists_isProperScoringRule_second_of_one_ne_bot`, `exists_isProperScoringRule_second_lt_zero`.
- Difference characterization (`representation.tex`, lines 201–205):
  `isProperScoringRule_sub_iff`, `isProperScoringRule_sub_iff_real`.
- Derivative- and continuity-free scope and indicator step rules (`representation.tex`,
  lines 137–138, 164, and 266–283): `stepFirst`, `stepSecond`, `not_continuousAt_stepFirst_one`,
  `stepSecond_one`, `isProperScoringRule_step`, `halfStepFirst`, `halfStepSecond`,
  `not_continuousAt_halfStepFirst_half`, `isProperScoringRule_halfStep`.
- Classical benchmarks: `brierFirst`, `brierSecond`, `isProperScoringRule_brier`,
  `brierSecond_eq_reprSecond`, `brierFirst_eq_reprFirst`, `logFirst`, `logSecond`,
  `isProperScoringRule_log`, `logSecond_eq_reprSecond`, `logFirst_eq_reprFirst`.

## Formalization Notes

- In `representation.tex` (lines 195–199, `arXiv:2603.00750v1`), as with `\label{thm:repr}` and
  `\label{cor:F}`, existence of a proper companion `(T, F)` for a monotone $T$ (resp. antitone $F$)
  finite on $(0, 1)$ requires Lebesgue integrability over $(0, 1)$ (`IsIntegrableRule`), which
  holds automatically whenever $T(0) \neq -\infty$ (resp. $F(1) \neq -\infty$).
- In `representation.tex` (line 143 vs. lines 201–205, `arXiv:2603.00750v1`), following the
  $[-\infty, \infty)$ codomain convention of `Defs`, `isProperScoringRule_sub_iff` holds for all
  proper scoring rules continuous at $0$ and $1$, including rules taking $-\infty$ at an endpoint.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2603_00750

/-! ### Existence corollaries -/

/-- Sharp characterization of first components of proper single-event scoring rules:
`T` is the first element of some proper scoring rule `(T, F)` if and only if `T` is monotone
non-decreasing, never takes `⊤`, is finite on `(0, 1)`, and is Lebesgue-integrable over `(0, 1)`. -/
theorem exists_isProperScoringRule_first_iff (T : unitInterval → EReal) :
    (∃ F, IsProperScoringRule T F) ↔
      Monotone T ∧ (∀ x, T x ≠ ⊤) ∧
        (∀ x : unitInterval, 0 < x → x < 1 → T x ≠ ⊥) ∧ IsIntegrableRule T := by
  constructor
  · rintro ⟨F, h⟩
    exact ⟨h.monotone_first, h.first_ne_top, fun _ hx0 hx1 ↦ h.first_ne_bot hx0 hx1,
      h.isIntegrableRule_first⟩
  · rintro ⟨hmono, htop, hbot, hint⟩
    exact ⟨reprSecond T 0 (0 : EReal), isProperScoringRule_reprSecond hmono htop hbot hint 0 le_rfl⟩

/-- Bounded-below existence for the first component: any monotone non-decreasing
$T : [0, 1] \to [-\infty, \infty)$ with $T(0) \neq -\infty$ is the first element of a proper
scoring rule `(T, F)`. -/
theorem exists_isProperScoringRule_first_of_zero_ne_bot {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ x, T x ≠ ⊤) (h0 : T 0 ≠ ⊥) :
    ∃ F, IsProperScoringRule T F :=
  ⟨reprSecond T 0 (0 : ℝ),
    isProperScoringRule_reprSecond_of_first_zero_ne_bot hmono htop h0 0 le_rfl⟩

/-- Sharp characterization of second components of proper single-event scoring rules:
`F` is the second element of some proper scoring rule `(T, F)` if and only if `F` is antitone
non-increasing, never takes `⊤`, is finite on `(0, 1)`, and is Lebesgue-integrable over `(0, 1)`. -/
theorem exists_isProperScoringRule_second_iff (F : unitInterval → EReal) :
    (∃ T, IsProperScoringRule T F) ↔
      Antitone F ∧ (∀ x, F x ≠ ⊤) ∧
        (∀ x : unitInterval, 0 < x → x < 1 → F x ≠ ⊥) ∧ IsIntegrableRule F := by
  constructor
  · rintro ⟨T, h⟩
    exact ⟨h.antitone_second, h.second_ne_top, fun _ hx0 hx1 ↦ h.second_ne_bot hx0 hx1,
      h.isIntegrableRule_second⟩
  · rintro ⟨hanti, htop, hbot, hint⟩
    exact ⟨reprFirst F 0 (0 : EReal), isProperScoringRule_reprFirst hanti htop hbot hint 0 le_rfl⟩

/-- Bounded-below existence for the second component: any antitone non-increasing
$F : [0, 1] \to [-\infty, \infty)$ with $F(1) \neq -\infty$ is the second element of a proper
scoring rule `(T, F)`. -/
theorem exists_isProperScoringRule_second_of_one_ne_bot {F : unitInterval → EReal}
    (hanti : Antitone F) (htop : ∀ x, F x ≠ ⊤) (h1 : F 1 ≠ ⊥) :
    ∃ T, IsProperScoringRule T F :=
  ⟨reprFirst F 0 (0 : ℝ), isProperScoringRule_reprFirst_of_second_one_ne_bot hanti htop h1 0 le_rfl⟩

/-- Strictly negative (`[-\infty, 0)`) existence for the first component: any monotone
non-decreasing $T : [0, 1] \to [-\infty, 0)$ finite on $(0, 1)$ and integrable over $(0, 1)$
admits a strictly negative companion $F : [0, 1] \to [-\infty, 0)$ making `(T, F)` proper. -/
theorem exists_isProperScoringRule_first_lt_zero {T : unitInterval → EReal}
    (hmono : Monotone T) (hneg : ∀ x, T x < 0)
    (hbot : ∀ x : unitInterval, 0 < x → x < 1 → T x ≠ ⊥) (hint : IsIntegrableRule T) :
    ∃ F, (∀ x, F x < 0) ∧ IsProperScoringRule T F := by
  have htop : ∀ x, T x ≠ ⊤ := fun x ↦ (hneg x).ne_top
  let F₀ := reprSecond T 0 (0 : EReal)
  let C : ℝ := -(F₀ 0).toReal - 1
  let F := reprSecond T C (0 : EReal)
  have hF : IsProperScoringRule T F :=
    isProperScoringRule_reprSecond hmono htop hbot hint C le_rfl
  have hF0_eq : F 0 = ((-1 : ℝ) : EReal) := by
    dsimp only [F, C]
    rw [reprSecond_eq_coe_add_baseReprReal hmono htop hbot hint _ 0 zero_lt_one,
      show (F₀ 0).toReal = baseReprReal T 0 by
        rw [show F₀ 0 = ((0 + baseReprReal T 0 : ℝ) : EReal) from
            reprSecond_eq_coe_add_baseReprReal hmono htop hbot hint 0 0 zero_lt_one,
          EReal.toReal_coe, zero_add]]
    congr 1; ring
  refine ⟨F, fun x ↦ ?_, hF⟩
  exact lt_of_le_of_lt (hF.le_second_zero x) (hF0_eq ▸ by norm_num)

/-- Strictly negative (`[-\infty, 0)`) existence for the second component: any antitone
non-increasing $F : [0, 1] \to [-\infty, 0)$ finite on $(0, 1)$ and integrable over $(0, 1)$
admits a strictly negative companion $T : [0, 1] \to [-\infty, 0)$ making `(T, F)` proper. -/
theorem exists_isProperScoringRule_second_lt_zero {F : unitInterval → EReal}
    (hanti : Antitone F) (hneg : ∀ x, F x < 0)
    (hbot : ∀ x : unitInterval, 0 < x → x < 1 → F x ≠ ⊥) (hint : IsIntegrableRule F) :
    ∃ T, (∀ x, T x < 0) ∧ IsProperScoringRule T F := by
  have hneg_d : ∀ x, dualRule F x < 0 := fun x ↦ by
    rw [dualRule_apply]; exact hneg (unitInterval.symm x)
  have hbot_d : ∀ x : unitInterval, 0 < x → x < 1 → dualRule F x ≠ ⊥ := fun x hx0 hx1 ↦ by
    rw [dualRule_apply]
    have hsx0 : 0 < unitInterval.symm x := by
      rw [← unitInterval.symm_one]; exact unitInterval.strictAnti_symm hx1
    have hsx1 : unitInterval.symm x < 1 := by
      rw [← unitInterval.symm_zero]; exact unitInterval.strictAnti_symm hx0
    exact hbot (unitInterval.symm x) hsx0 hsx1
  obtain ⟨T₀, hT₀_neg, hT₀_prop⟩ := exists_isProperScoringRule_first_lt_zero
    (monotone_dualRule_iff.mpr hanti) hneg_d hbot_d (isIntegrableRule_dualRule_iff.mpr hint)
  refine ⟨dualRule T₀, fun x ↦ ?_, ?_⟩
  · rw [dualRule_apply]; exact hT₀_neg (unitInterval.symm x)
  · rwa [← isProperScoringRule_dualRule_iff, dualRule_dualRule]

/-! ### Difference of continuous proper scoring rules -/

private lemma ereal_sub_coe_toReal {a b : EReal}
    (ha_bot : a ≠ ⊥) (ha_top : a ≠ ⊤) (hb_bot : b ≠ ⊥) (hb_top : b ≠ ⊤) :
    a - b = (((a.toReal - b.toReal : ℝ) : EReal)) := by
  conv_lhs =>
    rw [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_toReal hb_top hb_bot, ← EReal.coe_sub]

private lemma continuousAt_ereal_sub_of_mem_nhds {g₁ g₂ : unitInterval → EReal} {x₀ : unitInterval}
    {s : Set unitInterval} (hs : s ∈ 𝓝 x₀)
    (h₁ : ContinuousAt g₁ x₀) (h₂ : ContinuousAt g₂ x₀)
    (h₁_bot : ∀ x ∈ s, g₁ x ≠ ⊥) (h₁_top : ∀ x ∈ s, g₁ x ≠ ⊤)
    (h₂_bot : ∀ x ∈ s, g₂ x ≠ ⊥) (h₂_top : ∀ x ∈ s, g₂ x ≠ ⊤) :
    ContinuousAt (g₁ - g₂) x₀ := by
  have hx₀ : x₀ ∈ s := mem_of_mem_nhds hs
  have ht₁ : Tendsto (fun x ↦ (g₁ x).toReal) (𝓝 x₀) (𝓝 (g₁ x₀).toReal) :=
    (EReal.tendsto_toReal (h₁_top x₀ hx₀) (h₁_bot x₀ hx₀)).comp h₁.tendsto
  have ht₂ : Tendsto (fun x ↦ (g₂ x).toReal) (𝓝 x₀) (𝓝 (g₂ x₀).toReal) :=
    (EReal.tendsto_toReal (h₂_top x₀ hx₀) (h₂_bot x₀ hx₀)).comp h₂.tendsto
  have hcoe_t : Tendsto (fun x ↦ (((g₁ x).toReal - (g₂ x).toReal : ℝ) : EReal)) (𝓝 x₀)
      (𝓝 ((g₁ - g₂) x₀)) := by
    change Tendsto _ (𝓝 x₀) (𝓝 (g₁ x₀ - g₂ x₀))
    rw [ereal_sub_coe_toReal (h₁_bot x₀ hx₀) (h₁_top x₀ hx₀) (h₂_bot x₀ hx₀) (h₂_top x₀ hx₀)]
    exact EReal.tendsto_coe.mpr (ht₁.sub ht₂)
  refine hcoe_t.congr' ?_
  filter_upwards [hs] with x hx
  change _ = g₁ x - g₂ x
  exact (ereal_sub_coe_toReal (h₁_bot x hx) (h₁_top x hx) (h₂_bot x hx) (h₂_top x hx)).symm

private lemma isProperScoringRule_sub_of_monotone {T₁ F₁ T₂ F₂ : unitInterval → EReal}
    (h₁ : IsProperScoringRule T₁ F₁) (h₂ : IsProperScoringRule T₂ F₂)
    (hT₁1_cont : ContinuousAt T₁ 1) (hT₂1_cont : ContinuousAt T₂ 1)
    (hF₁0_cont : ContinuousAt F₁ 0) (hF₂0_cont : ContinuousAt F₂ 0)
    (hF₁1_cont : ContinuousAt F₁ 1) (hF₂1_cont : ContinuousAt F₂ 1)
    (hmono : Monotone (T₁ - T₂)) :
    IsProperScoringRule (T₁ - T₂) (F₁ - F₂) := by
  have hT₁_pos_bot : ∀ {x : unitInterval}, 0 < x → T₁ x ≠ ⊥ := fun {x} hx0 ↦ by
    rcases lt_or_eq_of_le unitInterval.le_one' with hx1 | hx1
    · exact h₁.first_ne_bot hx0 hx1
    · exact hx1 ▸ h₁.first_one_ne_bot
  have hT₂_pos_bot : ∀ {x : unitInterval}, 0 < x → T₂ x ≠ ⊥ := fun {x} hx0 ↦ by
    rcases lt_or_eq_of_le unitInterval.le_one' with hx1 | hx1
    · exact h₂.first_ne_bot hx0 hx1
    · exact hx1 ▸ h₂.first_one_ne_bot
  have hF₁_lt1_bot : ∀ {x : unitInterval}, x < 1 → F₁ x ≠ ⊥ := fun {x} hx1 ↦ by
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := x)) with h0 | hx0
    · exact h0 ▸ h₁.second_zero_ne_bot
    · exact h₁.second_ne_bot hx0 hx1
  have hF₂_lt1_bot : ∀ {x : unitInterval}, x < 1 → F₂ x ≠ ⊥ := fun {x} hx1 ↦ by
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := x)) with h0 | hx0
    · exact h0 ▸ h₂.second_zero_ne_bot
    · exact h₂.second_ne_bot hx0 hx1
  have hTsub_one_top : (T₁ - T₂) 1 ≠ ⊤ := by
    change T₁ 1 - T₂ 1 ≠ ⊤
    rw [ereal_sub_coe_toReal h₁.first_one_ne_bot (h₁.first_ne_top 1)
      h₂.first_one_ne_bot (h₂.first_ne_top 1)]
    exact EReal.coe_ne_top _
  have hTsub_top : ∀ x, (T₁ - T₂) x ≠ ⊤ := fun x ↦
    ne_top_of_le_ne_top hTsub_one_top (hmono x.2.2)
  have hTsub_bot : ∀ x : unitInterval, 0 < x → x < 1 → (T₁ - T₂) x ≠ ⊥ := fun x hx0 hx1 ↦ by
    change T₁ x - T₂ x ≠ ⊥
    rw [ereal_sub_coe_toReal (h₁.first_ne_bot hx0 hx1) (h₁.first_ne_top x)
      (h₂.first_ne_bot hx0 hx1) (h₂.first_ne_top x)]
    exact EReal.coe_ne_bot _
  have hTsub_cont1 : ContinuousAt (T₁ - T₂) 1 :=
    continuousAt_ereal_sub_of_mem_nhds
      (isOpen_Ioi.mem_nhds (zero_lt_one : (0 : unitInterval) < 1))
      hT₁1_cont hT₂1_cont (fun _ hx ↦ hT₁_pos_bot hx) (fun x _ ↦ h₁.first_ne_top x)
      (fun _ hx ↦ hT₂_pos_bot hx) (fun x _ ↦ h₂.first_ne_top x)
  have hFsub_cont0 : ContinuousAt (F₁ - F₂) 0 :=
    continuousAt_ereal_sub_of_mem_nhds
      (isOpen_Iio.mem_nhds (zero_lt_one : (0 : unitInterval) < 1))
      hF₁0_cont hF₂0_cont (fun _ hx ↦ hF₁_lt1_bot hx) (fun x _ ↦ h₁.second_ne_top x)
      (fun _ hx ↦ hF₂_lt1_bot hx) (fun x _ ↦ h₂.second_ne_top x)
  have h1_int := h₁.isIntegrableRule_first
  have h2_int := h₂.isIntegrableRule_first
  have hTsub_int : IsIntegrableRule (T₁ - T₂) := by
    rw [isIntegrableRule_iff] at h1_int h2_int ⊢
    refine (h1_int.sub h2_int).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    have hu_mem : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
    let z := projIcc 0 1 zero_le_one u
    have hz0 : 0 < z := by
      dsimp only [z]; rw [projIcc_of_mem zero_le_one hu_mem]; exact Subtype.coe_lt_coe.mp hu.1
    have hz1 : z < 1 := by
      dsimp only [z]; rw [projIcc_of_mem zero_le_one hu_mem]; exact Subtype.coe_lt_coe.mp hu.2
    change (T₁ z).toReal - (T₂ z).toReal = (T₁ z - T₂ z).toReal
    rw [ereal_sub_coe_toReal (h₁.first_ne_bot hz0 hz1) (h₁.first_ne_top z)
      (h₂.first_ne_bot hz0 hz1) (h₂.first_ne_top z), EReal.toReal_coe]
  obtain ⟨C₁, c₁, _, hEq₁⟩ := eq_reprSecond_of_isProperScoringRule_of_continuousAt_zero h₁ hF₁0_cont
  obtain ⟨C₂, c₂, _, hEq₂⟩ := eq_reprSecond_of_isProperScoringRule_of_continuousAt_zero h₂ hF₂0_cont
  have hbot₁ : ∀ z : unitInterval, 0 < z → z < 1 → T₁ z ≠ ⊥ :=
    fun _ hx0 hx1 ↦ h₁.first_ne_bot hx0 hx1
  have hbot₂ : ∀ z : unitInterval, 0 < z → z < 1 → T₂ z ≠ ⊥ :=
    fun _ hx0 hx1 ↦ h₂.first_ne_bot hx0 hx1
  have hint₁ := h₁.isIntegrableRule_first
  have hint₂ := h₂.isIntegrableRule_first
  have hIoo_eq : ∀ x : unitInterval, 0 < x → x < 1 →
      (F₁ - F₂) x = reprSecond (T₁ - T₂) (C₁ - C₂) (0 : EReal) x := by
    intro x hx0 hx1
    have hk₁ := intervalIntegrable_kernelIntegrand_of_pos_of_lt_one h₁.monotone_first
      h₁.first_ne_top hbot₁ hx0 hx1
    have hk₂ := intervalIntegrable_kernelIntegrand_of_pos_of_lt_one h₂.monotone_first
      h₂.first_ne_top hbot₂ hx0 hx1
    have hker_eq : EqOn (kernelIntegrand (T₁ - T₂))
        (fun u ↦ kernelIntegrand T₁ u - kernelIntegrand T₂ u) (uIcc (1 / 2 : ℝ) (x : ℝ)) := by
      intro u hu
      have hx0' : (0 : ℝ) < (x : ℝ) := unitInterval.coe_pos.mpr hx0
      have hx1' : (x : ℝ) < 1 := unitInterval.coe_lt_one.mpr hx1
      rw [mem_uIcc] at hu
      have hu0 : 0 < u := by rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have hu1 : u < 1 := by rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, hu1.le⟩
      let z := projIcc 0 1 zero_le_one u
      have hz0 : 0 < z := by
        dsimp only [z]; rw [projIcc_of_mem zero_le_one hu_mem]; exact Subtype.coe_lt_coe.mp hu0
      have hz1 : z < 1 := by
        dsimp only [z]; rw [projIcc_of_mem zero_le_one hu_mem]; exact Subtype.coe_lt_coe.mp hu1
      simp only [kernelIntegrand_apply]
      have hz : ((T₁ - T₂) z).toReal = (T₁ z).toReal - (T₂ z).toReal := by
        change (T₁ z - T₂ z).toReal = _
        rw [ereal_sub_coe_toReal (h₁.first_ne_bot hz0 hz1) (h₁.first_ne_top z)
          (h₂.first_ne_bot hz0 hz1) (h₂.first_ne_top z), EReal.toReal_coe]
      rw [hz, sub_div]
    have hk_sub : IntervalIntegrable (kernelIntegrand (T₁ - T₂)) volume (1 / 2) (x : ℝ) :=
      (hk₁.sub hk₂).congr (fun u hu ↦ (hker_eq (uIoc_subset_uIcc hu)).symm)
    have hint_eq : ∫ u in (1 / 2 : ℝ)..(x : ℝ), kernelIntegrand (T₁ - T₂) u =
        (∫ u in (1 / 2 : ℝ)..(x : ℝ), kernelIntegrand T₁ u) -
          ∫ u in (1 / 2 : ℝ)..(x : ℝ), kernelIntegrand T₂ u := by
      rw [intervalIntegral.integral_congr hker_eq, intervalIntegral.integral_sub hk₁ hk₂]
    have h1x : F₁ x = ((C₁ + baseReprReal T₁ x : ℝ) : EReal) := by
      rw [hEq₁, reprSecond_eq_coe_add_baseReprReal h₁.monotone_first h₁.first_ne_top hbot₁ hint₁
        C₁ c₁ hx1]
    have h2x : F₂ x = ((C₂ + baseReprReal T₂ x : ℝ) : EReal) := by
      rw [hEq₂, reprSecond_eq_coe_add_baseReprReal h₂.monotone_first h₂.first_ne_top hbot₂ hint₂
        C₂ c₂ hx1]
    have hTx : ((T₁ - T₂) x).toReal = (T₁ x).toReal - (T₂ x).toReal := by
      change (T₁ x - T₂ x).toReal = _
      rw [ereal_sub_coe_toReal (h₁.first_ne_bot hx0 hx1) (h₁.first_ne_top x)
        (h₂.first_ne_bot hx0 hx1) (h₂.first_ne_top x), EReal.toReal_coe]
    rw [reprSecond_eq_coe_add_baseReprReal hmono hTsub_top hTsub_bot hTsub_int (C₁ - C₂) 0 hx1]
    change F₁ x - F₂ x = _
    rw [h1x, h2x, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    simp only [baseReprReal_def, hint_eq, hTx]
    ring
  have hIco_eq : ∀ x : unitInterval, x < 1 →
      (F₁ - F₂) x = reprSecond (T₁ - T₂) (C₁ - C₂) (0 : EReal) x := by
    intro x hx1
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := x)) with h0 | hx0
    · rw [← h0]
      have hrepr_cont0 : ContinuousAt (reprSecond (T₁ - T₂) (C₁ - C₂) (0 : EReal)) 0 :=
        continuousAt_reprSecond_zero hmono hTsub_top hTsub_bot hTsub_int (C₁ - C₂) (0 : EReal)
      have hne0 : NeBot (𝓝[>] (0 : unitInterval)) :=
        nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
      have hev : (F₁ - F₂) =ᶠ[𝓝[>] (0 : unitInterval)]
          reprSecond (T₁ - T₂) (C₁ - C₂) (0 : EReal) := by
        have hlt1_nhds : {y : unitInterval | y < 1} ∈ 𝓝[>] (0 : unitInterval) :=
          nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (zero_lt_one : (0 : unitInterval) < 1))
        filter_upwards [self_mem_nhdsWithin, hlt1_nhds] with y hy0 hy1
        exact hIoo_eq y hy0 hy1
      exact tendsto_nhds_unique (hFsub_cont0.tendsto.mono_left nhdsWithin_le_nhds)
        ((hrepr_cont0.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
    · exact hIoo_eq x hx0 hx1
  obtain ⟨L, _, hL_tend⟩ :=
    tendsto_reprSecond_nhdsWithin_one hmono hTsub_top hTsub_bot hTsub_int (C₁ - C₂) (0 : EReal)
  have hne1 : NeBot (𝓝[<] (1 : unitInterval)) := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hlim_eq : ∀ c : EReal,
      limUnder (𝓝[<] (1 : unitInterval)) (reprSecond (T₁ - T₂) (C₁ - C₂) c) = L := by
    intro c
    have hev : reprSecond (T₁ - T₂) (C₁ - C₂) (0 : EReal) =ᶠ[𝓝[<] (1 : unitInterval)]
        reprSecond (T₁ - T₂) (C₁ - C₂) c := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [reprSecond_eq_coe_add_baseReprReal hmono hTsub_top hTsub_bot hTsub_int (C₁ - C₂) 0 hy,
        reprSecond_eq_coe_add_baseReprReal hmono hTsub_top hTsub_bot hTsub_int (C₁ - C₂) c hy]
    exact (hL_tend.congr' hev).limUnder_eq
  by_cases hF₁1_bot : F₁ 1 = ⊥
  · let c : EReal := if L = ⊥ then 0 else ⊤
    have hc : 0 ≤ c := by dsimp only [c]; split_ifs <;> simp
    have hEq : F₁ - F₂ = reprSecond (T₁ - T₂) (C₁ - C₂) c := by
      ext x
      by_cases hx1 : x < 1
      · rw [hIco_eq x hx1,
          reprSecond_eq_coe_add_baseReprReal hmono hTsub_top hTsub_bot hTsub_int (C₁ - C₂) 0 hx1,
          reprSecond_eq_coe_add_baseReprReal hmono hTsub_top hTsub_bot hTsub_int (C₁ - C₂) c hx1]
      · have hx_eq : x = 1 := le_antisymm x.2.2 (not_lt.mp hx1)
        subst hx_eq
        change F₁ 1 - F₂ 1 = _
        rw [hF₁1_bot, EReal.bot_sub, reprSecond_one_of_continuousAt (C₁ - C₂) c hTsub_cont1,
          hlim_eq c]
        dsimp only [c]
        split_ifs with hL
        · simp [hL]
        · simp
    rw [hEq]
    exact isProperScoringRule_reprSecond hmono hTsub_top hTsub_bot hTsub_int (C₁ - C₂) hc
  · have hF₂1_ne : F₂ 1 ≠ ⊥ := by
      intro hF₂1_bot
      let mid : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
      have hmid_lt1 : mid < 1 := by change (1 / 2 : ℝ) < 1; norm_num
      let M : ℝ := (F₁ mid).toReal - (F₂ mid).toReal
      have hF₂_tend : Tendsto F₂ (𝓝[<] (1 : unitInterval)) (𝓝 ⊥) :=
        hF₂1_bot ▸ hF₂1_cont.tendsto.mono_left nhdsWithin_le_nhds
      have hF₁_tend : Tendsto F₁ (𝓝[<] (1 : unitInterval)) (𝓝 ⊥) := by
        rw [EReal.tendsto_nhds_bot_iff_real]
        intro r
        have hlt : ∀ᶠ x in 𝓝[<] (1 : unitInterval), F₂ x < ((r - M : ℝ) : EReal) :=
          EReal.tendsto_nhds_bot_iff_real.mp hF₂_tend (r - M)
        have hmid_mem : {x : unitInterval | mid < x} ∈ 𝓝[<] (1 : unitInterval) :=
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hmid_lt1)
        filter_upwards [hlt, hmid_mem, self_mem_nhdsWithin] with x hx_lt hx_mid hx1
        have hanti_sub : (F₁ - F₂) x ≤ (F₁ - F₂) mid := by
          rw [hIco_eq x hx1, hIco_eq mid hmid_lt1]
          exact antitoneOn_reprSecond_Iio_one hmono hTsub_top hTsub_bot hTsub_int (C₁ - C₂) 0
            hmid_lt1 hx1 hx_mid.le
        have hx_sub : (F₁ - F₂) x = (((F₁ x).toReal - (F₂ x).toReal : ℝ) : EReal) :=
          ereal_sub_coe_toReal (hF₁_lt1_bot hx1) (h₁.second_ne_top x)
            (hF₂_lt1_bot hx1) (h₂.second_ne_top x)
        have hmid_sub : (F₁ - F₂) mid = (M : EReal) :=
          ereal_sub_coe_toReal (hF₁_lt1_bot hmid_lt1) (h₁.second_ne_top mid)
            (hF₂_lt1_bot hmid_lt1) (h₂.second_ne_top mid)
        rw [hx_sub, hmid_sub, EReal.coe_le_coe_iff] at hanti_sub
        have hF₂_coe : F₂ x = ((F₂ x).toReal : EReal) :=
          (EReal.coe_toReal (h₂.second_ne_top x) (hF₂_lt1_bot hx1)).symm
        have hF₁_coe : F₁ x = ((F₁ x).toReal : EReal) :=
          (EReal.coe_toReal (h₁.second_ne_top x) (hF₁_lt1_bot hx1)).symm
        rw [hF₂_coe, EReal.coe_lt_coe_iff] at hx_lt
        rw [hF₁_coe, EReal.coe_lt_coe_iff]
        linarith
      exact hF₁1_bot (tendsto_nhds_unique (hF₁1_cont.tendsto.mono_left nhdsWithin_le_nhds) hF₁_tend)
    have hF₁_bot : ∀ x, F₁ x ≠ ⊥ := fun x ↦ ne_bot_of_le_ne_bot hF₁1_bot (h₁.antitone_second x.2.2)
    have hF₂_bot : ∀ x, F₂ x ≠ ⊥ := fun x ↦ ne_bot_of_le_ne_bot hF₂1_ne (h₂.antitone_second x.2.2)
    have hFsub_cont1 : ContinuousAt (F₁ - F₂) 1 :=
      continuousAt_ereal_sub_of_mem_nhds univ_mem hF₁1_cont hF₂1_cont
        (fun x _ ↦ hF₁_bot x) (fun x _ ↦ h₁.second_ne_top x)
        (fun x _ ↦ hF₂_bot x) (fun x _ ↦ h₂.second_ne_top x)
    have hev : (F₁ - F₂) =ᶠ[𝓝[<] (1 : unitInterval)]
        reprSecond (T₁ - T₂) (C₁ - C₂) (0 : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hIco_eq y hy
    have hL_eq : L = (F₁ - F₂) 1 :=
      tendsto_nhds_unique hL_tend ((hFsub_cont1.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
    have hEq : F₁ - F₂ = reprSecond (T₁ - T₂) (C₁ - C₂) (0 : EReal) := by
      ext x
      by_cases hx1 : x < 1
      · exact hIco_eq x hx1
      · have hx_eq : x = 1 := le_antisymm x.2.2 (not_lt.mp hx1)
        subst hx_eq
        rw [reprSecond_one_of_continuousAt (C₁ - C₂) (0 : EReal) hTsub_cont1, hlim_eq 0, neg_zero,
          zero_add, hL_eq]
    rw [hEq]
    exact isProperScoringRule_reprSecond hmono hTsub_top hTsub_bot hTsub_int (C₁ - C₂) le_rfl

/-- Difference characterization for continuous proper scoring rules: if `(T₁, F₁)` and `(T₂, F₂)`
are proper scoring rules that are continuous at `0` and `1` (without assuming endpoint finiteness),
then `(T₁ - T₂, F₁ - F₂)` is a proper scoring rule if and only if either `T₁ - T₂` is monotone
non-decreasing or `F₁ - F₂` is antitone non-increasing. -/
theorem isProperScoringRule_sub_iff {T₁ F₁ T₂ F₂ : unitInterval → EReal}
    (h₁ : IsProperScoringRule T₁ F₁) (h₂ : IsProperScoringRule T₂ F₂)
    (hT₁0_cont : ContinuousAt T₁ 0) (hT₁1_cont : ContinuousAt T₁ 1)
    (hF₁0_cont : ContinuousAt F₁ 0) (hF₁1_cont : ContinuousAt F₁ 1)
    (hT₂0_cont : ContinuousAt T₂ 0) (hT₂1_cont : ContinuousAt T₂ 1)
    (hF₂0_cont : ContinuousAt F₂ 0) (hF₂1_cont : ContinuousAt F₂ 1) :
    IsProperScoringRule (T₁ - T₂) (F₁ - F₂) ↔ Monotone (T₁ - T₂) ∨ Antitone (F₁ - F₂) := by
  constructor
  · intro hsub
    exact Or.inl hsub.monotone_first
  · rintro (hmono | hanti)
    · exact isProperScoringRule_sub_of_monotone h₁ h₂ hT₁1_cont hT₂1_cont hF₁0_cont hF₂0_cont
        hF₁1_cont hF₂1_cont hmono
    · have hd₁ : IsProperScoringRule (dualRule F₁) (dualRule T₁) :=
        isProperScoringRule_dualRule_iff.mpr h₁
      have hd₂ : IsProperScoringRule (dualRule F₂) (dualRule T₂) :=
        isProperScoringRule_dualRule_iff.mpr h₂
      have h1 : dualRule T₁ - dualRule T₂ = dualRule (T₁ - T₂) := by
        ext x; change dualRule T₁ x - dualRule T₂ x = _; simp only [dualRule_apply]; rfl
      have h2 : dualRule F₁ - dualRule F₂ = dualRule (F₁ - F₂) := by
        ext x; change dualRule F₁ x - dualRule F₂ x = _; simp only [dualRule_apply]; rfl
      have hmono_d : Monotone (dualRule F₁ - dualRule F₂) := by
        rw [h2]; exact monotone_dualRule_iff.mpr hanti
      have hprop_d := isProperScoringRule_sub_of_monotone hd₁ hd₂
        (continuousAt_dualRule_one_iff.mpr hF₁0_cont)
        (continuousAt_dualRule_one_iff.mpr hF₂0_cont)
        (continuousAt_dualRule_zero_iff.mpr hT₁1_cont)
        (continuousAt_dualRule_zero_iff.mpr hT₂1_cont)
        (continuousAt_dualRule_one_iff.mpr hT₁0_cont)
        (continuousAt_dualRule_one_iff.mpr hT₂0_cont) hmono_d
      rwa [h1, h2, isProperScoringRule_dualRule_iff] at hprop_d

/-- Real-valued specialization of `isProperScoringRule_sub_iff` for pairs of continuous
real-valued proper scoring rules `(T₁, F₁)` and `(T₂, F₂)`. -/
theorem isProperScoringRule_sub_iff_real {T₁ F₁ T₂ F₂ : unitInterval → ℝ}
    (h₁ : IsProperScoringRule (fun x ↦ (T₁ x : EReal)) (fun x ↦ (F₁ x : EReal)))
    (h₂ : IsProperScoringRule (fun x ↦ (T₂ x : EReal)) (fun x ↦ (F₂ x : EReal)))
    (hT₁0 : ContinuousAt T₁ 0) (hT₁1 : ContinuousAt T₁ 1)
    (hF₁0 : ContinuousAt F₁ 0) (hF₁1 : ContinuousAt F₁ 1)
    (hT₂0 : ContinuousAt T₂ 0) (hT₂1 : ContinuousAt T₂ 1)
    (hF₂0 : ContinuousAt F₂ 0) (hF₂1 : ContinuousAt F₂ 1) :
    IsProperScoringRule (fun x ↦ ((T₁ x - T₂ x : ℝ) : EReal))
        (fun x ↦ ((F₁ x - F₂ x : ℝ) : EReal)) ↔
      Monotone (T₁ - T₂) ∨ Antitone (F₁ - F₂) := by
  have hsubT : (fun x ↦ ((T₁ x - T₂ x : ℝ) : EReal)) =
      (fun x ↦ (T₁ x : EReal)) - (fun x ↦ (T₂ x : EReal)) := by
    ext x; simp [EReal.coe_sub]
  have hsubF : (fun x ↦ ((F₁ x - F₂ x : ℝ) : EReal)) =
      (fun x ↦ (F₁ x : EReal)) - (fun x ↦ (F₂ x : EReal)) := by
    ext x; simp [EReal.coe_sub]
  have hmono_iff : Monotone (T₁ - T₂) ↔
      Monotone ((fun x ↦ (T₁ x : EReal)) - (fun x ↦ (T₂ x : EReal))) := by
    constructor <;> intro hm x y hxy
    · change (T₁ x : EReal) - (T₂ x : EReal) ≤ (T₁ y : EReal) - (T₂ y : EReal)
      rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact hm hxy
    · have := hm hxy
      change (T₁ x : EReal) - (T₂ x : EReal) ≤ (T₁ y : EReal) - (T₂ y : EReal) at this
      rwa [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at this
  have hanti_iff : Antitone (F₁ - F₂) ↔
      Antitone ((fun x ↦ (F₁ x : EReal)) - (fun x ↦ (F₂ x : EReal))) := by
    constructor <;> intro ha x y hxy
    · change (F₁ y : EReal) - (F₂ y : EReal) ≤ (F₁ x : EReal) - (F₂ x : EReal)
      rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact ha hxy
    · have := ha hxy
      change (F₁ y : EReal) - (F₂ y : EReal) ≤ (F₁ x : EReal) - (F₂ x : EReal) at this
      rwa [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at this
  rw [hsubT, hsubF, hmono_iff, hanti_iff]
  exact isProperScoringRule_sub_iff h₁ h₂
    (EReal.tendsto_coe.mpr hT₁0.tendsto) (EReal.tendsto_coe.mpr hT₁1.tendsto)
    (EReal.tendsto_coe.mpr hF₁0.tendsto) (EReal.tendsto_coe.mpr hF₁1.tendsto)
    (EReal.tendsto_coe.mpr hT₂0.tendsto) (EReal.tendsto_coe.mpr hT₂1.tendsto)
    (EReal.tendsto_coe.mpr hF₂0.tendsto) (EReal.tendsto_coe.mpr hF₂1.tendsto)

/-! ### Discontinuous step scoring-rule benchmarks -/

private lemma integral_inv_one_sub_sq_local {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    ∫ u in a..b, (1 : ℝ) / (1 - u) ^ 2 = (b - a) / ((1 - a) * (1 - b)) := by
  have hsub : ∀ u ∈ uIcc a b, u < 1 := by
    intro u hu
    rw [mem_uIcc] at hu
    rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) ((1 : ℝ) / (1 - u) ^ 2) u := by
    intro u hu
    have hne : 1 - u ≠ 0 := sub_ne_zero.mpr (hsub u hu).ne'
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := (hasDerivAt_id u).const_sub (1 : ℝ)
    convert hd.inv hne using 1
    ring
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 : ℝ) / (1 - u) ^ 2) (uIcc a b) := by
    refine continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) ?_
    intro u hu
    exact pow_ne_zero 2 (sub_ne_zero.mpr (hsub u hu).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have ha' : 1 - a ≠ 0 := sub_ne_zero.mpr ha.ne'
  have hb' : 1 - b ≠ 0 := sub_ne_zero.mpr hb.ne'
  field_simp
  ring

/-- First component of an endpoint-discontinuous indicator step rule: $T(x) = -1$ on $[0, 1)$
and $T(1) = 0$. -/
def stepFirst (x : unitInterval) : EReal :=
  if x < 1 then ((-1 : ℝ) : EReal) else 0

theorem stepFirst_def :
    stepFirst = fun x : unitInterval ↦ if x < 1 then ((-1 : ℝ) : EReal) else 0 := by rfl

@[simp, grind =]
theorem stepFirst_apply (x : unitInterval) :
    stepFirst x = if x < 1 then -1 else 0 := by
  simp [stepFirst]

/-- Second component associated to `stepFirst` via the integral representation with `C = 0` and
`c = 0`. -/
def stepSecond (x : unitInterval) : EReal :=
  reprSecond stepFirst 0 (0 : ℝ) x

theorem stepSecond_def : stepSecond = reprSecond stepFirst 0 (0 : ℝ) := by rfl

private lemma monotone_stepFirst : Monotone stepFirst := by
  intro x y hxy
  rw [stepFirst_apply, stepFirst_apply]
  split_ifs with hx hy hy
  · exact le_rfl
  · exact EReal.coe_le_coe_iff.mpr (by norm_num)
  · exact absurd (lt_of_le_of_lt hxy hy) hx
  · exact le_rfl

private lemma stepFirst_ne_top (x : unitInterval) : stepFirst x ≠ ⊤ := by
  rw [stepFirst_apply]
  split_ifs
  · exact EReal.coe_ne_top (-1)
  · exact EReal.coe_ne_top 0

private lemma stepFirst_zero_ne_bot : stepFirst 0 ≠ ⊥ := by
  rw [stepFirst_apply, ite_eq_left (zero_lt_one : (0 : unitInterval) < 1)]
  exact EReal.coe_ne_bot (-1)

/-- `stepFirst` is genuinely discontinuous at the right endpoint `1`. -/
theorem not_continuousAt_stepFirst_one : ¬ ContinuousAt stepFirst 1 := by
  intro hcont
  have hne : NeBot (𝓝[<] (1 : unitInterval)) := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hev : stepFirst =ᶠ[𝓝[<] (1 : unitInterval)] fun _ ↦ (-1 : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [stepFirst_apply, ite_eq_left (mem_Iio.mp hy)]
  have ht1 : Tendsto stepFirst (𝓝[<] (1 : unitInterval)) (𝓝 (-1 : EReal)) :=
    tendsto_const_nhds.congr' hev.symm
  have ht2 : Tendsto stepFirst (𝓝[<] (1 : unitInterval)) (𝓝 (stepFirst 1)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique ht1 ht2
  rw [stepFirst_apply, ite_eq_right (lt_irrefl _)] at heq
  norm_num at heq

@[simp, grind =]
theorem stepSecond_apply (x : unitInterval) :
    stepSecond x = if x < 1 then 1 else ⊥ := by
  have hbot : ∀ z : unitInterval, 0 < z → z < 1 → stepFirst z ≠ ⊥ := fun z _ _ ↦
    ne_bot_of_le_ne_bot stepFirst_zero_ne_bot (monotone_stepFirst z.2.1)
  have hint : IsIntegrableRule stepFirst :=
    isIntegrableRule_of_monotone_of_zero_ne_bot monotone_stepFirst stepFirst_ne_top
      stepFirst_zero_ne_bot
  by_cases hx1 : x < 1
  · rw [ite_eq_left hx1, stepSecond_def,
      reprSecond_eq_coe_add_baseReprReal monotone_stepFirst stepFirst_ne_top hbot hint 0
        (0 : ℝ) hx1]
    have hx1' : (x : ℝ) < 1 := unitInterval.coe_lt_one.mpr hx1
    have hne : 1 - (x : ℝ) ≠ 0 := sub_ne_zero.mpr hx1'.ne'
    have hk_eq : EqOn (kernelIntegrand stepFirst) (fun u : ℝ ↦ -((1 : ℝ) / (1 - u) ^ 2))
        (uIcc (1 / 2 : ℝ) (x : ℝ)) := by
      intro u hu
      have hu1 : u < 1 := by
        rw [mem_uIcc] at hu
        rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have hu01 : u ∈ Icc (0 : ℝ) 1 := by
        rw [mem_uIcc] at hu
        rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith [x.2.1], hu1.le⟩
      have hu_lt1 : projIcc 0 1 zero_le_one u < 1 := by
        rw [projIcc_of_mem zero_le_one hu01]; exact Subtype.coe_lt_coe.mp hu1
      simp only [kernelIntegrand_apply, stepFirst_apply, ite_eq_left hu_lt1]
      norm_num [neg_div]
    have hk_int : ∫ u in (1 / 2 : ℝ)..(x : ℝ), kernelIntegrand stepFirst u =
        -(((x : ℝ) - 1 / 2) / ((1 - 1 / 2) * (1 - (x : ℝ)))) := by
      rw [intervalIntegral.integral_congr hk_eq, intervalIntegral.integral_neg,
        integral_inv_one_sub_sq_local (by norm_num) hx1']
    have hTx : (stepFirst x).toReal = -1 := by
      rw [stepFirst_apply, ite_eq_left hx1]; simp
    rw [zero_add, baseReprReal_def, hTx, hk_int]
    have hval : -((x : ℝ) * (-1)) / (1 - (x : ℝ)) +
        -(((x : ℝ) - 1 / 2) / ((1 - 1 / 2) * (1 - (x : ℝ)))) = 1 := by
      field_simp; ring
    rw [hval, EReal.coe_one]
  · have hx_eq : x = 1 := le_antisymm x.2.2 (not_lt.mp hx1)
    subst hx_eq
    rw [ite_eq_right (lt_irrefl _), stepSecond_def,
      reprSecond_one_of_not_continuousAt 0 ((0 : ℝ) : EReal) not_continuousAt_stepFirst_one]

/-- At the right endpoint `1`, the discontinuous step rule forces `stepSecond 1 = ⊥`. -/
theorem stepSecond_one : stepSecond 1 = ⊥ := by simp

/-- Propriety of the endpoint-discontinuous indicator step rule `(stepFirst, stepSecond)`. -/
theorem isProperScoringRule_step : IsProperScoringRule stepFirst stepSecond := by
  rw [stepSecond_def]
  exact isProperScoringRule_reprSecond_of_first_zero_ne_bot monotone_stepFirst stepFirst_ne_top
    stepFirst_zero_ne_bot 0 le_rfl

/-- First component of an interior-discontinuous indicator step rule: $T(x) = 1_{[1/2, 1]}(x)$. -/
def halfStepFirst (x : unitInterval) : EReal :=
  if (1 / 2 : ℝ) ≤ (x : ℝ) then 1 else 0

theorem halfStepFirst_def :
    halfStepFirst = fun x : unitInterval ↦ if (1 / 2 : ℝ) ≤ (x : ℝ) then 1 else 0 := by rfl

@[simp, grind =]
theorem halfStepFirst_apply (x : unitInterval) :
    halfStepFirst x = if (2⁻¹ : ℝ) ≤ (x : ℝ) then 1 else 0 := by
  simp [halfStepFirst]

/-- Second component associated to `halfStepFirst` via the integral representation with `C = 0`
and `c = 0`. -/
def halfStepSecond (x : unitInterval) : EReal :=
  reprSecond halfStepFirst 0 (0 : ℝ) x

theorem halfStepSecond_def : halfStepSecond = reprSecond halfStepFirst 0 (0 : ℝ) := by rfl

private lemma monotone_halfStepFirst : Monotone halfStepFirst := by
  intro x y hxy
  rw [halfStepFirst_apply, halfStepFirst_apply]
  split_ifs with hx hy hy
  · exact le_rfl
  · exact absurd (le_trans hx hxy) hy
  · exact zero_le_one
  · exact le_rfl

private lemma halfStepFirst_ne_top (x : unitInterval) : halfStepFirst x ≠ ⊤ := by
  rw [halfStepFirst_apply]
  split_ifs
  · exact EReal.coe_ne_top 1
  · exact EReal.coe_ne_top 0

private lemma halfStepFirst_zero_ne_bot : halfStepFirst 0 ≠ ⊥ := by
  rw [halfStepFirst_apply, ite_eq_right (by change ¬ (2⁻¹ : ℝ) ≤ 0; norm_num)]
  exact EReal.zero_ne_bot

/-- `halfStepFirst` is genuinely discontinuous at the interior point `1 / 2`. -/
theorem not_continuousAt_halfStepFirst_half :
    ¬ ContinuousAt halfStepFirst ⟨1 / 2, by constructor <;> norm_num⟩ := by
  intro hcont
  let mid : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hmid_pos : (0 : unitInterval) < mid := by change (0 : ℝ) < 1 / 2; norm_num
  have hne : NeBot (𝓝[<] mid) := nhdsLT_neBot_of_exists_lt ⟨0, hmid_pos⟩
  have hev : halfStepFirst =ᶠ[𝓝[<] mid] fun _ ↦ (0 : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy_coe : (y : ℝ) < 1 / 2 := Subtype.coe_lt_coe.mpr (mem_Iio.mp hy)
    have hy' : ¬ (2⁻¹ : ℝ) ≤ (y : ℝ) := by linarith
    rw [halfStepFirst_apply, ite_eq_right hy']
  have ht1 : Tendsto halfStepFirst (𝓝[<] mid) (𝓝 (0 : EReal)) :=
    tendsto_const_nhds.congr' hev.symm
  have ht2 : Tendsto halfStepFirst (𝓝[<] mid) (𝓝 (halfStepFirst mid)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique ht1 ht2
  rw [halfStepFirst_apply, ite_eq_left (by change (2⁻¹ : ℝ) ≤ 1 / 2; norm_num)] at heq
  norm_num at heq

@[simp, grind =]
theorem halfStepSecond_apply (x : unitInterval) :
    halfStepSecond x = if (2⁻¹ : ℝ) ≤ (x : ℝ) then -1 else 0 := by
  have hbot : ∀ z : unitInterval, 0 < z → z < 1 → halfStepFirst z ≠ ⊥ := fun z _ _ ↦
    ne_bot_of_le_ne_bot halfStepFirst_zero_ne_bot (monotone_halfStepFirst z.2.1)
  have hint : IsIntegrableRule halfStepFirst :=
    isIntegrableRule_of_monotone_of_zero_ne_bot monotone_halfStepFirst halfStepFirst_ne_top
      halfStepFirst_zero_ne_bot
  have hIco : ∀ y : unitInterval, y < 1 →
      halfStepSecond y = if (2⁻¹ : ℝ) ≤ (y : ℝ) then -1 else 0 := by
    intro y hy1
    have hy1' : (y : ℝ) < 1 := unitInterval.coe_lt_one.mpr hy1
    rw [halfStepSecond_def,
      reprSecond_eq_coe_add_baseReprReal monotone_halfStepFirst halfStepFirst_ne_top hbot hint 0
        (0 : ℝ) hy1,
      zero_add, baseReprReal_def]
    by_cases hy_half : (2⁻¹ : ℝ) ≤ (y : ℝ)
    · rw [ite_eq_left hy_half]
      have hk_eq : EqOn (kernelIntegrand halfStepFirst) (fun u : ℝ ↦ (1 : ℝ) / (1 - u) ^ 2)
          (uIcc (1 / 2 : ℝ) (y : ℝ)) := by
        intro u hu
        rw [mem_uIcc] at hu
        have hu01 : u ∈ Icc (0 : ℝ) 1 := by
          rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith [y.2.1], by linarith [y.2.2]⟩
        have hu_ge : (2⁻¹ : ℝ) ≤ (projIcc 0 1 zero_le_one u : ℝ) := by
          rw [projIcc_of_mem zero_le_one hu01]
          rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        simp only [kernelIntegrand_apply, halfStepFirst_apply, ite_eq_left hu_ge,
          EReal.toReal_one]
      have hk_int : ∫ u in (1 / 2 : ℝ)..(y : ℝ), kernelIntegrand halfStepFirst u =
          ((y : ℝ) - 1 / 2) / ((1 - 1 / 2) * (1 - (y : ℝ))) := by
        rw [intervalIntegral.integral_congr hk_eq,
          integral_inv_one_sub_sq_local (by norm_num) hy1']
      have hTy : (halfStepFirst y).toReal = 1 := by
        rw [halfStepFirst_apply, ite_eq_left hy_half, EReal.toReal_one]
      have hne : 1 - (y : ℝ) ≠ 0 := sub_ne_zero.mpr hy1'.ne'
      rw [hTy, hk_int]
      have hval : -((y : ℝ) * 1) / (1 - (y : ℝ)) +
          ((y : ℝ) - 1 / 2) / ((1 - 1 / 2) * (1 - (y : ℝ))) = -1 := by
        field_simp; ring
      rw [hval, EReal.coe_neg, EReal.coe_one]
    · rw [ite_eq_right hy_half]
      have hy_lt : (y : ℝ) < 1 / 2 := by linarith [not_le.mp hy_half]
      have hk_int : ∫ u in (1 / 2 : ℝ)..(y : ℝ), kernelIntegrand halfStepFirst u = 0 := by
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hy_lt.le,
          integral_Ioc_eq_integral_Ioo]
        have hzero : EqOn (kernelIntegrand halfStepFirst) (fun _ : ℝ ↦ (0 : ℝ))
            (Ioo (y : ℝ) (1 / 2 : ℝ)) := by
          intro u hu
          have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨le_trans y.2.1 hu.1.le, by linarith [hu.2]⟩
          have hu_lt : ¬ (2⁻¹ : ℝ) ≤ (projIcc 0 1 zero_le_one u : ℝ) := by
            rw [projIcc_of_mem zero_le_one hu01]; linarith [hu.2]
          simp [kernelIntegrand_apply, halfStepFirst_apply, ite_eq_right hu_lt]
        rw [setIntegral_congr_fun measurableSet_Ioo hzero, integral_zero, neg_zero]
      have hTy : (halfStepFirst y).toReal = 0 := by
        rw [halfStepFirst_apply, ite_eq_right hy_half, EReal.toReal_zero]
      rw [hTy, hk_int]
      norm_num
  by_cases hx1 : x < 1
  · exact hIco x hx1
  · have hx_eq : x = 1 := le_antisymm x.2.2 (not_lt.mp hx1)
    subst hx_eq
    have hmem : {y : unitInterval | (2⁻¹ : ℝ) < (y : ℝ)} ∈ 𝓝 (1 : unitInterval) :=
      (isOpen_Ioi.preimage continuous_subtype_val).mem_nhds (by change (2⁻¹ : ℝ) < 1; norm_num)
    have hT_cont : ContinuousAt halfStepFirst 1 := by
      have hev : (fun _ : unitInterval ↦ (1 : EReal)) =ᶠ[𝓝 (1 : unitInterval)]
          halfStepFirst := by
        filter_upwards [hmem] with y hy
        rw [halfStepFirst_apply, ite_eq_left hy.le]
      exact continuousAt_const.congr hev
    have hev_F : halfStepSecond =ᶠ[𝓝[<] (1 : unitInterval)] fun _ ↦ (-1 : EReal) := by
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with y hy_gt hy1
      rw [hIco y hy1, ite_eq_left hy_gt.le]
    have hne : NeBot (𝓝[<] (1 : unitInterval)) := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
    have hlim : limUnder (𝓝[<] (1 : unitInterval)) halfStepSecond = -1 :=
      (tendsto_const_nhds.congr' hev_F.symm).limUnder_eq
    rw [halfStepSecond_def, reprSecond_one_of_continuousAt 0 ((0 : ℝ) : EReal) hT_cont,
      ← halfStepSecond_def, hlim,
      ite_eq_left (by change (2⁻¹ : ℝ) ≤ (1 : ℝ); norm_num)]
    simp

/-- Propriety of the interior-discontinuous indicator step rule
`(halfStepFirst, halfStepSecond)`. -/
theorem isProperScoringRule_halfStep : IsProperScoringRule halfStepFirst halfStepSecond := by
  rw [halfStepSecond_def]
  exact isProperScoringRule_reprSecond_of_first_zero_ne_bot monotone_halfStepFirst
    halfStepFirst_ne_top halfStepFirst_zero_ne_bot 0 le_rfl

/-! ### Classical proper scoring-rule benchmarks -/

/-- First component of the Brier (quadratic) scoring rule: $T(x) = -(1 - x)^2$. -/
def brierFirst (x : unitInterval) : EReal :=
  ((-(1 - (x : ℝ)) ^ 2 : ℝ) : EReal)

theorem brierFirst_def :
    brierFirst = fun x : unitInterval ↦ ((-(1 - (x : ℝ)) ^ 2 : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem brierFirst_apply (x : unitInterval) :
    brierFirst x = -(((1 - (x : ℝ)) ^ 2 : ℝ) : EReal) := by
  simp [brierFirst]

/-- Second component of the Brier (quadratic) scoring rule: $F(x) = -x^2$. -/
def brierSecond (x : unitInterval) : EReal :=
  ((-(x : ℝ) ^ 2 : ℝ) : EReal)

theorem brierSecond_def :
    brierSecond = fun x : unitInterval ↦ ((-(x : ℝ) ^ 2 : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem brierSecond_apply (x : unitInterval) :
    brierSecond x = -(((x : ℝ) ^ 2 : ℝ) : EReal) := by
  simp [brierSecond]

/-- Propriety of the Brier (quadratic) scoring rule `(brierFirst, brierSecond)`. -/
theorem isProperScoringRule_brier : IsProperScoringRule brierFirst brierSecond := by
  rw [isProperScoringRule_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x _ _ ↦ ⟨?_, ?_⟩, fun p q ↦ ?_⟩
  · rw [congrFun brierFirst_def x]; exact EReal.coe_ne_top _
  · rw [congrFun brierSecond_def x]; exact EReal.coe_ne_top _
  · rw [congrFun brierFirst_def x]; exact EReal.coe_ne_bot _
  · rw [congrFun brierSecond_def x]; exact EReal.coe_ne_bot _
  · rw [expectedScore_coe (congrFun brierFirst_def q) (congrFun brierSecond_def q),
      expectedScore_coe (congrFun brierFirst_def p) (congrFun brierSecond_def p),
      EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg ((p : ℝ) - (q : ℝ))]

/-- Exact integral representation formula for the Brier scoring rule:
`brierSecond = reprSecond brierFirst (-1 / 2) 0`. -/
theorem brierSecond_eq_reprSecond :
    brierSecond = reprSecond brierFirst (-1 / 2) (0 : EReal) := by
  have hbot : ∀ z : unitInterval, 0 < z → z < 1 → brierFirst z ≠ ⊥ := fun z _ _ ↦ by
    rw [congrFun brierFirst_def z]; exact EReal.coe_ne_bot _
  have hint := isProperScoringRule_brier.isIntegrableRule_first
  have hmono := isProperScoringRule_brier.monotone_first
  have htop := isProperScoringRule_brier.first_ne_top
  have hIco : ∀ x : unitInterval, x < 1 →
      brierSecond x = reprSecond brierFirst (-1 / 2) (0 : EReal) x := by
    intro x hx1
    have hx1' : (x : ℝ) < 1 := unitInterval.coe_lt_one.mpr hx1
    have hne : 1 - (x : ℝ) ≠ 0 := sub_ne_zero.mpr hx1'.ne'
    have hk_eq : EqOn (kernelIntegrand brierFirst) (fun _ : ℝ ↦ (-1 : ℝ))
        (uIcc (1 / 2 : ℝ) (x : ℝ)) := by
      intro u hu
      have hu01 : u ∈ Icc (0 : ℝ) 1 := by
        rw [mem_uIcc] at hu
        rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
      have hu1 : u < 1 := by
        rw [mem_uIcc] at hu
        rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have hu_ne : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.ne'
      simp only [kernelIntegrand_apply, brierFirst_apply, EReal.toReal_neg_eq, EReal.toReal_coe,
        projIcc_of_mem zero_le_one hu01]
      field_simp
    have hk_int : ∫ u in (1 / 2 : ℝ)..(x : ℝ), kernelIntegrand brierFirst u =
        -((x : ℝ) - 1 / 2) := by
      rw [intervalIntegral.integral_congr hk_eq, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [reprSecond_eq_coe_add_baseReprReal hmono htop hbot hint (-1 / 2) (0 : EReal) hx1,
      brierSecond_apply, ← EReal.coe_neg, EReal.coe_eq_coe_iff, baseReprReal_def,
      brierFirst_apply, EReal.toReal_neg_eq, EReal.toReal_coe, hk_int]
    field_simp
    ring
  ext x
  by_cases hx1 : x < 1
  · exact hIco x hx1
  · have hx_eq : x = 1 := le_antisymm x.2.2 (not_lt.mp hx1)
    subst hx_eq
    have hT_cont : ContinuousAt brierFirst 1 := by
      rw [brierFirst_def]
      exact EReal.tendsto_coe.mpr
        ((continuous_const.sub continuous_subtype_val).pow 2).neg.continuousAt.tendsto
    have hF_cont : ContinuousAt brierSecond 1 := by
      have hF : brierSecond = fun x : unitInterval ↦ ((-(x : ℝ) ^ 2 : ℝ) : EReal) := brierSecond_def
      rw [hF]
      exact EReal.tendsto_coe.mpr (continuous_subtype_val.pow 2).neg.continuousAt.tendsto
    have hne : NeBot (𝓝[<] (1 : unitInterval)) :=
      nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
    have hev : brierSecond =ᶠ[𝓝[<] (1 : unitInterval)]
        reprSecond brierFirst (-1 / 2) (0 : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hIco y hy
    have hlim : limUnder (𝓝[<] (1 : unitInterval))
        (reprSecond brierFirst (-1 / 2) (0 : EReal)) = brierSecond 1 :=
      ((hF_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev).limUnder_eq
    rw [reprSecond_one_of_continuousAt (-1 / 2) (0 : EReal) hT_cont, hlim, neg_zero, zero_add]

/-- First component of the logarithmic scoring rule: $T(x) = \log x$ on $(0, 1]$,
$T(0) = -\infty$. -/
def logFirst (x : unitInterval) : EReal :=
  if x = 0 then ⊥ else ((Real.log (x : ℝ) : ℝ) : EReal)

theorem logFirst_def :
    logFirst = fun x : unitInterval ↦ if x = 0 then ⊥ else ((Real.log (x : ℝ) : ℝ) : EReal) := by
  rfl

@[simp, grind =]
theorem logFirst_apply (x : unitInterval) :
    logFirst x = if x = 0 then ⊥ else ((Real.log (x : ℝ) : ℝ) : EReal) := by rfl

/-- Second component of the logarithmic scoring rule: $F(x) = \log(1 - x)$ on $[0, 1)$,
$F(1) = -\infty$. -/
def logSecond (x : unitInterval) : EReal :=
  if x = 1 then ⊥ else ((Real.log (1 - (x : ℝ)) : ℝ) : EReal)

theorem logSecond_def :
    logSecond = fun x : unitInterval ↦
      if x = 1 then ⊥ else ((Real.log (1 - (x : ℝ)) : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem logSecond_apply (x : unitInterval) :
    logSecond x = if x = 1 then ⊥ else ((Real.log (1 - (x : ℝ)) : ℝ) : EReal) := by rfl

private lemma log_propriety_real {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    p * Real.log q + (1 - p) * Real.log (1 - q) ≤
      p * Real.log p + (1 - p) * Real.log (1 - p) := by
  have h1 : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
  have h2 : Real.log ((1 - q) / (1 - p)) ≤ (1 - q) / (1 - p) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hq1) (sub_pos.mpr hp1))
  rw [Real.log_div hq0.ne' hp0.ne'] at h1
  rw [Real.log_div (sub_pos.mpr hq1).ne' (sub_pos.mpr hp1).ne'] at h2
  have hm1 := mul_le_mul_of_nonneg_left h1 hp0.le
  have hm2 := mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hp1).le
  have hdiv1 : p * (q / p - 1) = q - p := by field_simp
  have hdiv2 : (1 - p) * ((1 - q) / (1 - p) - 1) = p - q := by field_simp; ring
  linarith

/-- Propriety of the logarithmic scoring rule `(logFirst, logSecond)`. -/
theorem isProperScoringRule_log : IsProperScoringRule logFirst logSecond := by
  rw [isProperScoringRule_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x hx0 hx1 ↦ ?_, fun p q ↦ ?_⟩
  · rw [logFirst_apply]; split_ifs
    · exact bot_ne_top
    · exact EReal.coe_ne_top _
  · rw [logSecond_apply]; split_ifs
    · exact bot_ne_top
    · exact EReal.coe_ne_top _
  · rw [logFirst_apply, logSecond_apply,
      ite_eq_right (unitInterval.pos_iff_ne_zero.mp hx0),
      ite_eq_right (unitInterval.lt_one_iff_ne_one.mp hx1)]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩
  · by_cases hp0 : p = 0
    · subst hp0; rw [expectedScore_zero_left, expectedScore_zero_left]
      rw [logSecond_apply, logSecond_apply, ite_eq_right zero_ne_one]
      by_cases hq1 : q = 1
      · rw [ite_eq_left hq1]; exact bot_le
      · rw [ite_eq_right hq1, EReal.coe_le_coe_iff, Icc.coe_zero, sub_zero, Real.log_one]
        exact Real.log_nonpos (sub_nonneg.mpr q.2.2) (by linarith [q.2.1])
    · by_cases hp1 : p = 1
      · subst hp1; rw [expectedScore_one_left, expectedScore_one_left]
        rw [logFirst_apply, logFirst_apply, ite_eq_right one_ne_zero]
        by_cases hq0 : q = 0
        · rw [ite_eq_left hq0]; exact bot_le
        · rw [ite_eq_right hq0, EReal.coe_le_coe_iff, Icc.coe_one, Real.log_one]
          exact Real.log_nonpos q.2.1 q.2.2
      · have hp_pos : 0 < (p : ℝ) :=
          unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp0)
        have hp_lt1 : (p : ℝ) < 1 :=
          unitInterval.coe_lt_one.mpr (unitInterval.lt_one_iff_ne_one.mpr hp1)
        have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt1
        by_cases hq0 : q = 0
        · subst hq0; rw [expectedScore_def, show logFirst 0 = ⊥ by simp,
            EReal.coe_mul_bot_of_pos hp_pos, EReal.bot_add]
          exact bot_le
        · by_cases hq1 : q = 1
          · subst hq1; rw [expectedScore_def, show logSecond 1 = ⊥ by simp,
              EReal.coe_mul_bot_of_pos h1p_pos, EReal.add_bot]
            exact bot_le
          · have hq_pos : 0 < (q : ℝ) :=
              unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hq0)
            have hq_lt1 : (q : ℝ) < 1 :=
              unitInterval.coe_lt_one.mpr (unitInterval.lt_one_iff_ne_one.mpr hq1)
            have hTp : logFirst p = ((Real.log (p : ℝ) : ℝ) : EReal) := by
              rw [logFirst_apply, ite_eq_right hp0]
            have hFp : logSecond p = ((Real.log (1 - (p : ℝ)) : ℝ) : EReal) := by
              rw [logSecond_apply, ite_eq_right hp1]
            have hTq : logFirst q = ((Real.log (q : ℝ) : ℝ) : EReal) := by
              rw [logFirst_apply, ite_eq_right hq0]
            have hFq : logSecond q = ((Real.log (1 - (q : ℝ)) : ℝ) : EReal) := by
              rw [logSecond_apply, ite_eq_right hq1]
            rw [expectedScore_coe hTq hFq, expectedScore_coe hTp hFp, EReal.coe_le_coe_iff]
            exact log_propriety_real hp_pos hp_lt1 hq_pos hq_lt1

/-- Exact representation theorem applied to the unbounded logarithmic scoring rule:
`logSecond` is continuous at `0`, so there exist `C` and `c ≥ 0` with
`logSecond = reprSecond logFirst C c`. -/
theorem logSecond_eq_reprSecond :
    ∃ C : ℝ, ∃ c : EReal, 0 ≤ c ∧ logSecond = reprSecond logFirst C c := by
  have hF0 : ContinuousAt logSecond 0 := by
    have hmem : {x : unitInterval | x < 1} ∈ 𝓝 (0 : unitInterval) :=
      isOpen_Iio.mem_nhds (zero_lt_one : (0 : unitInterval) < 1)
    have hev : (fun x : unitInterval ↦ ((Real.log (1 - (x : ℝ)) : ℝ) : EReal)) =ᶠ[𝓝 0]
        logSecond := by
      filter_upwards [hmem] with x hx
      rw [logSecond_apply, ite_eq_right (unitInterval.lt_one_iff_ne_one.mp hx)]
    have hcont : ContinuousAt (fun x : unitInterval ↦ ((Real.log (1 - (x : ℝ)) : ℝ) : EReal))
        0 := by
      refine EReal.tendsto_coe.mpr ?_
      refine (Real.continuousAt_log (by simp [Icc.coe_zero])).comp ?_
      exact (continuous_const.sub continuous_subtype_val).continuousAt.tendsto
    exact hcont.congr hev
  exact eq_reprSecond_of_isProperScoringRule_of_continuousAt_zero isProperScoringRule_log hF0

/-- Exact dual integral representation formula for the Brier scoring rule:
`brierFirst = reprFirst brierSecond (-1 / 2) 0`. -/
theorem brierFirst_eq_reprFirst :
    brierFirst = reprFirst brierSecond (-1 / 2) (0 : EReal) := by
  have hdual : dualRule brierSecond = brierFirst := by
    ext x; simp [dualRule_apply, brierSecond_apply, brierFirst_apply]
  rw [reprFirst_eq_dualRule_reprSecond, hdual, ← brierSecond_eq_reprSecond, hdual]

/-- Exact dual integral representation applied to the unbounded logarithmic scoring rule:
`logFirst` is continuous at `1`, so there exist `C` and `c ≥ 0` with
`logFirst = reprFirst logSecond C c`. -/
theorem logFirst_eq_reprFirst :
    ∃ C : ℝ, ∃ c : EReal, 0 ≤ c ∧ logFirst = reprFirst logSecond C c := by
  have hdual : dualRule logSecond = logFirst := by
    ext x
    by_cases hx0 : x = 0
    · subst hx0; simp [dualRule_apply, logSecond_apply, logFirst_apply]
    · have hsx1 : unitInterval.symm x ≠ 1 := by
        intro h; exact hx0 (by simpa using congrArg unitInterval.symm h)
      simp [dualRule_apply, logSecond_apply, logFirst_apply, hx0, hsx1]
  obtain ⟨C, c, hc, hEq⟩ := logSecond_eq_reprSecond
  refine ⟨C, c, hc, ?_⟩
  rw [reprFirst_eq_dualRule_reprSecond, hdual, ← hEq, hdual]

end Papers.arxiv_2603_00750
