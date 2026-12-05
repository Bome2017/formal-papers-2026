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

public import Papers.arxiv_2603_00750.Representation
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Converse Integral Representation and Sharpness Counterexamples

This module establishes the converse integral representation theorems and endpoint/integrability
sharpness counterexamples from Alexander R. Pruss, "A simple integral representation of
single-event scoring rules" (`arXiv:2603.00750v1`), under standard Lean axioms.

## Main declarations

- `eq_reprSecond_of_isProperScoringRule_of_continuousAt_zero`: sharp converse representation
  showing $F = \mathrm{reprSecond}\,T\,C\,c$ whenever $(T, F)$ is proper and $F$ is continuous
  at $0$.
- `eq_reprSecond_of_isProperScoringRule_of_first_zero_ne_bot`: converse representation when
  $T(0) \neq -\infty$.
- `eq_reprSecond_real_of_isProperScoringRule`: real-constant converse under finiteness at $1$
  when $T$ is continuous at $1$ and $\lim_{y \to 1^-} F(y) \neq -\infty$.
- `exists_reprSecond_jump_of_isProperScoringRule`: unconditional converse for arbitrary proper
  scoring rules, isolating the possible nonnegative jump $c_0 \ge 0$ at $x = 0$ when
  $T(0) = -\infty$.
- `negInvRule`, `reprSecond_negInvRule_zero_eq_top`, `not_exists_isProperScoringRule_negInvRule`:
  counterexample demonstrating necessity of integrability of $T$ over $(0, 1)$.
- `exists_proper_continuousAt_one_not_reprSecond_real`: counterexample demonstrating necessity of
  allowing $c = +\infty$ at $x = 1$.
- `exists_proper_finite_not_reprSecond_of_first_zero_eq_bot`: counterexample demonstrating
  necessity of the continuity hypothesis at $0$ (or $T(0) \neq -\infty$).

## Source correspondence

- Converse direction of `\label{thm:repr}` (`representation.tex`, lines 175–177 and 355–370):
  `eq_reprSecond_of_isProperScoringRule_of_continuousAt_zero`,
  `eq_reprSecond_of_isProperScoringRule_of_first_zero_ne_bot`,
  `eq_reprSecond_real_of_isProperScoringRule`, `exists_reprSecond_jump_of_isProperScoringRule`.
- Sharpness counterexamples illustrating the exact hypotheses of `\label{thm:repr}` and
  `\label{lem:unique}` (`representation.tex`, lines 166–177 and 209–211):
  `negInvRule`, `reprSecond_negInvRule_zero_eq_top`, `not_exists_isProperScoringRule_negInvRule`,
  `exists_proper_continuousAt_one_not_reprSecond_real`,
  `exists_proper_finite_not_reprSecond_of_first_zero_eq_bot`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2603_00750

private def midpointUnitC : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private lemma midpointUnitC_pos : (0 : unitInterval) < midpointUnitC := by
  change (0 : ℝ) < 1 / 2; norm_num

private lemma midpointUnitC_lt_one : midpointUnitC < (1 : unitInterval) := by
  change (1 / 2 : ℝ) < 1; norm_num

/-! ### Converse integral representation theorems -/

private lemma limUnder_reprSecond_eq_of_lt {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ z, T z ≠ ⊤)
    (hbot : ∀ z : unitInterval, 0 < z → z < 1 → T z ≠ ⊥) (hint : IsIntegrableRule T)
    (C : ℝ) (c₁ c₂ : EReal) {L : EReal}
    (hL : Tendsto (reprSecond T C c₁) (𝓝[<] (1 : unitInterval)) (𝓝 L)) :
    limUnder (𝓝[<] (1 : unitInterval)) (reprSecond T C c₂) = L := by
  have hne : NeBot (𝓝[<] (1 : unitInterval)) :=
    nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hev : reprSecond T C c₁ =ᶠ[𝓝[<] (1 : unitInterval)] reprSecond T C c₂ := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [reprSecond_eq_coe_add_baseReprReal hmono htop hbot hint C c₁ hy,
      reprSecond_eq_coe_add_baseReprReal hmono htop hbot hint C c₂ hy]
  exact (hL.congr' hev).limUnder_eq

/-- Sharp converse integral representation: if $(T, F)$ is a proper single-event scoring rule and
$F$ is continuous at $0$ (including whenever $T(0) \neq -\infty$), then
$F = \mathrm{reprSecond}\,T\,C\,c$ for some real constant $C \in \mathbb{R}$ and
$c \in [0, \infty]$. -/
theorem eq_reprSecond_of_isProperScoringRule_of_continuousAt_zero {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) (hF0 : ContinuousAt F 0) :
    ∃ C : ℝ, ∃ c : EReal, 0 ≤ c ∧ F = reprSecond T C c := by
  have hT_int := h.isIntegrableRule_first
  have hT_bot : ∀ x : unitInterval, 0 < x → x < 1 → T x ≠ ⊥ :=
    fun x hx0 hx1 ↦ h.first_ne_bot hx0 hx1
  let G0 : unitInterval → EReal := reprSecond T 0 (0 : EReal)
  have hG0_prop : IsProperScoringRule T G0 :=
    isProperScoringRule_reprSecond h.monotone_first h.first_ne_top hT_bot hT_int 0 le_rfl
  have hG0_cont0 : ContinuousAt G0 0 :=
    continuousAt_reprSecond_zero h.monotone_first h.first_ne_top hT_bot hT_int 0 (0 : EReal)
  obtain ⟨C, hC_Ico⟩ := sub_eq_const_on_Ico_of_continuousAt_zero h hG0_prop hF0 hG0_cont0
  have hFC_Ico : ∀ x : unitInterval, x < 1 → F x = reprSecond T C (0 : EReal) x := by
    intro x hx
    rw [reprSecond_eq_coe_add_baseReprReal h.monotone_first h.first_ne_top hT_bot hT_int C 0 hx,
      hC_Ico x hx]
    have hG0x := reprSecond_eq_coe_add_baseReprReal h.monotone_first h.first_ne_top hT_bot hT_int
      0 0 hx
    dsimp only [G0]
    rw [hG0x, zero_add, ← EReal.coe_add, add_comm]
  by_cases hT1_cont : ContinuousAt T 1
  · obtain ⟨L, hL_top, hL_tend⟩ :=
      tendsto_reprSecond_nhdsWithin_one h.monotone_first h.first_ne_top hT_bot hT_int C (0 : EReal)
    have hne : NeBot (𝓝[<] (1 : unitInterval)) :=
      nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
    have hlim_eq : limUnder (𝓝[<] (1 : unitInterval)) (reprSecond T C (0 : EReal)) = L :=
      hL_tend.limUnder_eq
    have hGC0_one : reprSecond T C (0 : EReal) 1 = L := by
      rw [reprSecond_one_of_continuousAt C (0 : EReal) hT1_cont, hlim_eq, neg_zero, zero_add]
    have hF_nhds_L : Tendsto F (𝓝[<] (1 : unitInterval)) (𝓝 L) :=
      hL_tend.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (hFC_Ico y hy).symm)
    have hF1_le_L : F 1 ≤ L := by
      have h_ev : ∀ᶠ y in 𝓝[<] (1 : unitInterval), F 1 ≤ F y := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact h.antitone_second hy.le
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hF_nhds_L h_ev
    rcases eq_or_ne (F 1) ⊥ with hF1_bot | hF1_ne_bot
    · by_cases hL_bot : L = ⊥
      · refine ⟨C, 0, le_rfl, funext fun x ↦ ?_⟩
        by_cases hx1 : x < 1
        · exact hFC_Ico x hx1
        · have hx_eq : x = 1 := le_antisymm x.2.2 (not_lt.mp hx1)
          subst hx_eq; rw [hF1_bot, hGC0_one, hL_bot]
      · refine ⟨C, ⊤, le_top, funext fun x ↦ ?_⟩
        by_cases hx1 : x < 1
        · rw [hFC_Ico x hx1,
            reprSecond_eq_coe_add_baseReprReal h.monotone_first h.first_ne_top hT_bot hT_int C
              0 hx1,
            reprSecond_eq_coe_add_baseReprReal h.monotone_first h.first_ne_top hT_bot hT_int C
              ⊤ hx1]
        · have hx_eq : x = 1 := le_antisymm x.2.2 (not_lt.mp hx1)
          subst hx_eq
          have hlim_top := limUnder_reprSecond_eq_of_lt h.monotone_first h.first_ne_top hT_bot
            hT_int C (0 : EReal) ⊤ hL_tend
          rw [hF1_bot, reprSecond_one_of_continuousAt C ⊤ hT1_cont, hlim_top, EReal.neg_top,
            EReal.bot_add L]
    · have hL_bot : L ≠ ⊥ := ne_bot_of_le_ne_bot hF1_ne_bot hF1_le_L
      let c : ℝ := L.toReal - (F 1).toReal
      have hc0 : 0 ≤ c := sub_nonneg.mpr (EReal.toReal_le_toReal hF1_le_L hF1_ne_bot hL_top)
      refine ⟨C, (c : EReal), EReal.coe_nonneg.mpr hc0, funext fun x ↦ ?_⟩
      by_cases hx1 : x < 1
      · rw [hFC_Ico x hx1,
          reprSecond_eq_coe_add_baseReprReal h.monotone_first h.first_ne_top hT_bot hT_int C
            0 hx1,
          reprSecond_eq_coe_add_baseReprReal h.monotone_first h.first_ne_top hT_bot hT_int C
            (c : EReal) hx1]
      · have hx_eq : x = 1 := le_antisymm x.2.2 (not_lt.mp hx1)
        subst hx_eq
        have hlim_c := limUnder_reprSecond_eq_of_lt h.monotone_first h.first_ne_top hT_bot
          hT_int C (0 : EReal) (c : EReal) hL_tend
        rw [reprSecond_one_of_continuousAt C (c : EReal) hT1_cont, hlim_c,
          ← EReal.coe_toReal (h.second_ne_top 1) hF1_ne_bot,
          ← EReal.coe_toReal hL_top hL_bot, ← EReal.coe_neg, ← EReal.coe_add]
        congr 1; dsimp only [c]; ring
  · have hF1_bot : F 1 = ⊥ := h.second_one_eq_bot_of_not_continuousAt_first_one hT1_cont
    refine ⟨C, (0 : EReal), le_rfl, funext fun x ↦ ?_⟩
    by_cases hx1 : x < 1
    · exact hFC_Ico x hx1
    · have hx_eq : x = 1 := le_antisymm x.2.2 (not_lt.mp hx1)
      subst hx_eq
      rw [hF1_bot, reprSecond_one_of_not_continuousAt C (0 : EReal) hT1_cont]

/-- Converse integral representation when $T(0) \neq -\infty$: every proper scoring rule
`(T, F)` with $T(0) \neq -\infty$ satisfies $F = \mathrm{reprSecond}\,T\,C\,c$ for some
$C \in \mathbb{R}$ and $c \in [0, \infty]$. -/
theorem eq_reprSecond_of_isProperScoringRule_of_first_zero_ne_bot {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) (hT0 : T 0 ≠ ⊥) :
    ∃ C : ℝ, ∃ c : EReal, 0 ≤ c ∧ F = reprSecond T C c := by
  exact eq_reprSecond_of_isProperScoringRule_of_continuousAt_zero h
    (h.continuousAt_second_zero_of_first_zero_ne_bot hT0)

/-- Finite-codomain / real-$c$ converse: if $(T, F)$ is a proper scoring rule such that $F$ is
continuous at $0$ and $F(1) \neq -\infty$ whenever both $T$ is continuous at $1$ and
$\lim_{x \to 1^-} F(x) \neq -\infty$, then $F = \mathrm{reprSecond}\,T\,C\,c$ for real constants
$C \in \mathbb{R}$ and $c \ge 0$. -/
theorem eq_reprSecond_real_of_isProperScoringRule {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) (hF0 : ContinuousAt F 0)
    (hfin1 : F 1 = ⊥ → ¬ ContinuousAt T 1 ∨
      limUnder (𝓝[<] (1 : unitInterval)) F = ⊥) :
    ∃ C c : ℝ, 0 ≤ c ∧ F = reprSecond T C (c : EReal) := by
  obtain ⟨C, cE, hcE, hEq⟩ := eq_reprSecond_of_isProperScoringRule_of_continuousAt_zero h hF0
  have hT_int := h.isIntegrableRule_first
  have hT_bot : ∀ x : unitInterval, 0 < x → x < 1 → T x ≠ ⊥ :=
    fun x hx0 hx1 ↦ h.first_ne_bot hx0 hx1
  by_cases hT1 : ContinuousAt T 1
  · obtain ⟨L, hL_top, hL_tend⟩ :=
      tendsto_reprSecond_nhdsWithin_one h.monotone_first h.first_ne_top hT_bot hT_int C cE
    have hne : NeBot (𝓝[<] (1 : unitInterval)) :=
      nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
    have hlim_F : limUnder (𝓝[<] (1 : unitInterval)) F = L := by
      rw [hEq]; exact hL_tend.limUnder_eq
    have hlim_0 := limUnder_reprSecond_eq_of_lt h.monotone_first h.first_ne_top hT_bot hT_int
      C cE (0 : ℝ) hL_tend
    by_cases hF1_bot : F 1 = ⊥
    · have hL_bot : L = ⊥ := by
        rcases hfin1 hF1_bot with hnc | hlim_bot
        · exact absurd hT1 hnc
        · rwa [hlim_F] at hlim_bot
      refine ⟨C, 0, le_rfl, funext fun x ↦ ?_⟩
      by_cases hx1 : x < 1
      · rw [hEq,
          reprSecond_eq_coe_add_baseReprReal h.monotone_first h.first_ne_top hT_bot hT_int C cE hx1,
          reprSecond_eq_coe_add_baseReprReal h.monotone_first h.first_ne_top hT_bot hT_int C
            (0 : ℝ) hx1]
      · have hx_eq : x = 1 := le_antisymm x.2.2 (not_lt.mp hx1)
        subst hx_eq
        rw [hF1_bot, reprSecond_one_of_continuousAt C ((0 : ℝ) : EReal) hT1, hlim_0, hL_bot]
        simp
    · have hF1_eq : F 1 = -cE + L := by
        rw [hEq, reprSecond_one_of_continuousAt C cE hT1, hL_tend.limUnder_eq]
      have hcE_top : cE ≠ ⊤ := by
        intro htop; rw [htop, EReal.neg_top, EReal.bot_add L] at hF1_eq; exact hF1_bot hF1_eq
      have hcE_bot : cE ≠ ⊥ := by
        intro hbot; rw [hbot] at hcE; exact not_le_of_gt (by simp : (⊥ : EReal) < 0) hcE
      refine ⟨C, cE.toReal, EReal.toReal_nonneg hcE, ?_⟩
      rwa [EReal.coe_toReal hcE_top hcE_bot]
  · refine ⟨C, 0, le_rfl, funext fun x ↦ ?_⟩
    by_cases hx1 : x < 1
    · rw [hEq,
        reprSecond_eq_coe_add_baseReprReal h.monotone_first h.first_ne_top hT_bot hT_int C cE hx1,
        reprSecond_eq_coe_add_baseReprReal h.monotone_first h.first_ne_top hT_bot hT_int C
          (0 : ℝ) hx1]
    · have hx_eq : x = 1 := le_antisymm x.2.2 (not_lt.mp hx1)
      subst hx_eq
      rw [h.second_one_eq_bot_of_not_continuousAt_first_one hT1,
        reprSecond_one_of_not_continuousAt C ((0 : ℝ) : EReal) hT1]

private lemma c0_eq_zero_of_continuousAt_zero {T F G0 : unitInterval → EReal}
    (hG0_prop : IsProperScoringRule T G0) (h : IsProperScoringRule T F)
    (hG0_cont0 : ContinuousAt G0 0) (hF0_cont : ContinuousAt F 0)
    {C c₀ : ℝ} (hC_Ioo : ∀ x : unitInterval, 0 < x → x < 1 → F x = G0 x + (C : EReal))
    (h0 : F 0 = G0 0 + (C : EReal) + (c₀ : EReal)) : c₀ = 0 := by
  obtain ⟨C', hC'⟩ := sub_eq_const_on_Ico_of_continuousAt_zero hG0_prop h hG0_cont0 hF0_cont
  have hmid := hC_Ioo midpointUnitC midpointUnitC_pos midpointUnitC_lt_one
  have hmid' := hC' midpointUnitC midpointUnitC_lt_one
  have h0' := hC' 0 zero_lt_one
  have hGmid_coe : G0 midpointUnitC = (((G0 midpointUnitC).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (hG0_prop.second_ne_top _)
      (hG0_prop.second_ne_bot midpointUnitC_pos midpointUnitC_lt_one)).symm
  have hFmid_coe : F midpointUnitC = (((F midpointUnitC).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (h.second_ne_top _)
      (h.second_ne_bot midpointUnitC_pos midpointUnitC_lt_one)).symm
  have hG0_coe : G0 0 = (((G0 0).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (hG0_prop.second_ne_top 0) hG0_prop.second_zero_ne_bot).symm
  rw [hGmid_coe, hFmid_coe] at hmid hmid'
  rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at hmid hmid'
  have hCC' : C = -C' := by linarith
  rw [h0, hG0_coe, hCC', ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_eq_coe_iff] at h0'
  linarith

/-- Complete unconditional converse for all proper single-event scoring rules `(T, F)` (without
assuming continuity at `0` or $T(0) \neq -\infty$): `F` equals `reprSecond T C c` everywhere on
`(0, 1]`, and at `x = 0` equals `reprSecond T C c 0 + c₀` for some jump `c₀ ≥ 0`, with
`c₀ = 0` whenever $T(0) \neq -\infty$. -/
theorem exists_reprSecond_jump_of_isProperScoringRule {T F : unitInterval → EReal}
    (h : IsProperScoringRule T F) :
    ∃ C c₀ : ℝ, ∃ c : EReal, 0 ≤ c₀ ∧ 0 ≤ c ∧ (T 0 ≠ ⊥ → c₀ = 0) ∧
      (∀ x : unitInterval, x ≠ 0 → F x = reprSecond T C c x) ∧
      F 0 = reprSecond T C c 0 + (c₀ : EReal) := by
  have hT_int := h.isIntegrableRule_first
  have hT_bot : ∀ x : unitInterval, 0 < x → x < 1 → T x ≠ ⊥ :=
    fun x hx0 hx1 ↦ h.first_ne_bot hx0 hx1
  let G0 : unitInterval → EReal := reprSecond T 0 (0 : EReal)
  have hG0_prop : IsProperScoringRule T G0 :=
    isProperScoringRule_reprSecond h.monotone_first h.first_ne_top hT_bot hT_int 0 le_rfl
  have hG0_cont0 : ContinuousAt G0 0 :=
    continuousAt_reprSecond_zero h.monotone_first h.first_ne_top hT_bot hT_int 0 (0 : EReal)
  obtain ⟨C, c₀, hc₀, hC_Ioo, h0⟩ :=
    exists_const_and_jump_at_zero_of_continuousAt_zero hG0_prop h hG0_cont0
  let Ftilde : unitInterval → EReal := fun x ↦ if x = 0 then G0 0 + (C : EReal) else F x
  have hFt_eq : ∀ x : unitInterval, x < 1 → Ftilde x = reprSecond T C (0 : EReal) x := by
    intro x hx1
    have hG0x := reprSecond_eq_coe_add_baseReprReal h.monotone_first h.first_ne_top hT_bot hT_int
      0 (0 : EReal) hx1
    have hGCx := reprSecond_eq_coe_add_baseReprReal h.monotone_first h.first_ne_top hT_bot hT_int
      C (0 : EReal) hx1
    by_cases hx0 : x = 0
    · subst hx0; dsimp only [Ftilde, G0]
      rw [ite_eq_left rfl, hG0x, hGCx, zero_add, ← EReal.coe_add, add_comm]
    · dsimp only [Ftilde]
      rw [ite_eq_right hx0, hC_Ioo x (unitInterval.pos_iff_ne_zero.mpr hx0) hx1]
      dsimp only [G0]
      rw [hG0x, hGCx, zero_add, ← EReal.coe_add, add_comm]
  have hFt_cont0 : ContinuousAt Ftilde 0 := by
    have hGC0_cont : ContinuousAt (reprSecond T C (0 : EReal)) 0 :=
      continuousAt_reprSecond_zero h.monotone_first h.first_ne_top hT_bot hT_int C (0 : EReal)
    refine hGC0_cont.congr ?_
    filter_upwards [isOpen_Iio.mem_nhds (zero_lt_one : (0 : unitInterval) < 1)] with x hx1
    exact (hFt_eq x hx1).symm
  have hFt_prop : IsProperScoringRule T Ftilde := by
    rw [isProperScoringRule_iff]
    refine ⟨h.first_ne_top, fun x ↦ ?_, fun x hx0 hx1 ↦ ?_, fun p q ↦ ?_⟩
    · by_cases hx0 : x = 0
      · subst hx0
        rw [hFt_eq 0 zero_lt_one,
          reprSecond_eq_coe_add_baseReprReal h.monotone_first h.first_ne_top hT_bot hT_int C 0
            zero_lt_one]
        exact EReal.coe_ne_top _
      · dsimp only [Ftilde]; rw [ite_eq_right hx0]; exact h.second_ne_top x
    · dsimp only [Ftilde]; rw [ite_eq_right (unitInterval.pos_iff_ne_zero.mp hx0)]
      exact ⟨h.first_ne_bot hx0 hx1, h.second_ne_bot hx0 hx1⟩
    · by_cases hp0 : p = 0
      · subst hp0
        rw [expectedScore_zero_left, expectedScore_zero_left]
        by_cases hq0 : q = 0
        · rw [hq0]
        · dsimp only [Ftilde]; rw [ite_eq_left rfl, ite_eq_right hq0]
          have hq_pos : 0 < q := unitInterval.pos_iff_ne_zero.mpr hq0
          by_cases hq1 : q < 1
          · rw [hC_Ioo q hq_pos hq1]
            simpa only [add_comm _ (C : EReal)] using
              add_le_add_right (hG0_prop.le_second_zero q) (C : EReal)
          · have hq_eq : q = 1 := le_antisymm q.2.2 (not_lt.mp hq1)
            subst hq_eq
            have hle_mid := h.antitone_second midpointUnitC_lt_one.le
            have hmid_eq := hC_Ioo midpointUnitC midpointUnitC_pos midpointUnitC_lt_one
            have hGmid := hG0_prop.le_second_zero midpointUnitC
            have hadd : G0 midpointUnitC + (C : EReal) ≤ G0 0 + (C : EReal) :=
              add_le_add_left hGmid (C : EReal)
            rw [hmid_eq] at hle_mid
            exact hle_mid.trans hadd
      · have hp_pos : 0 < (p : ℝ) :=
          unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp0)
        have hFtp_eq : Ftilde p = F p := ite_eq_right hp0
        by_cases hq0 : q = 0
        · subst hq0
          by_cases hT0 : T 0 = ⊥
          · rw [expectedScore_def, hT0, EReal.coe_mul_bot_of_pos hp_pos, EReal.bot_add]
            exact bot_le
          · have hc0_zero := c0_eq_zero_of_continuousAt_zero hG0_prop h hG0_cont0
              (h.continuousAt_second_zero_of_first_zero_ne_bot hT0) hC_Ioo h0
            have hFt0_eq : Ftilde 0 = F 0 := by
              dsimp only [Ftilde]; rw [ite_eq_left rfl, h0, hc0_zero, EReal.coe_zero, add_zero]
            simpa only [expectedScore_def, hFt0_eq, hFtp_eq] using h.propriety p 0
        · have hFtq_eq : Ftilde q = F q := ite_eq_right hq0
          simpa only [expectedScore_def, hFtp_eq, hFtq_eq] using h.propriety p q
  obtain ⟨C', c, hc, hEq⟩ :=
    eq_reprSecond_of_isProperScoringRule_of_continuousAt_zero hFt_prop hFt_cont0
  have hCC' : C = C' := by
    have hm1 := hFt_eq midpointUnitC midpointUnitC_lt_one
    have hm2 : Ftilde midpointUnitC = reprSecond T C' c midpointUnitC := congrFun hEq midpointUnitC
    rw [hm1, reprSecond_eq_coe_add_baseReprReal h.monotone_first h.first_ne_top hT_bot hT_int C 0
      midpointUnitC_lt_one,
      reprSecond_eq_coe_add_baseReprReal h.monotone_first h.first_ne_top hT_bot hT_int C' c
      midpointUnitC_lt_one, EReal.coe_eq_coe_iff] at hm2
    linarith
  subst hCC'
  have hF0_eq : F 0 = reprSecond T C c 0 + (c₀ : EReal) := by
    have hFt0 : Ftilde 0 = reprSecond T C c 0 := congrFun hEq 0
    have hFt0' : Ftilde 0 = G0 0 + (C : EReal) := ite_eq_left rfl
    rw [h0, ← hFt0', hFt0]
  have hT0_imp : T 0 ≠ ⊥ → c₀ = 0 := fun hT0 ↦
    c0_eq_zero_of_continuousAt_zero hG0_prop h hG0_cont0
      (h.continuousAt_second_zero_of_first_zero_ne_bot hT0) hC_Ioo h0
  refine ⟨C, c₀, c, hc₀, hc, hT0_imp, fun x hx0 ↦ ?_, hF0_eq⟩
  have hFtx : Ftilde x = F x := ite_eq_right hx0
  rw [← hFtx]
  exact congrFun hEq x

/-! ### Counterexamples illustrating sharpness of integrability and endpoint conditions -/

/-- Non-integrable monotone rule $T(x) = -1/x$ on $(0, 1]$ with $T(0) = -\infty$. -/
def negInvRule (x : unitInterval) : EReal :=
  if x = 0 then ⊥ else ((-1 / (x : ℝ) : ℝ) : EReal)

theorem negInvRule_def :
    negInvRule = fun x : unitInterval ↦ if x = 0 then ⊥ else ((-1 / (x : ℝ) : ℝ) : EReal) := by
  rfl

@[simp, grind =]
theorem negInvRule_apply (x : unitInterval) :
    negInvRule x = if x = 0 then ⊥ else -(((x : ℝ)⁻¹ : ℝ) : EReal) := by
  rw [negInvRule_def]
  dsimp only
  simp [neg_div]

/-- `negInvRule` is monotone non-decreasing on `[0, 1]`. -/
theorem monotone_negInvRule : Monotone negInvRule := by
  intro x y hxy
  by_cases hx0 : x = 0
  · subst hx0; rw [negInvRule_apply, ite_eq_left rfl]; exact bot_le
  · have hy0 : y ≠ 0 := fun hy ↦ hx0 (le_antisymm (hy ▸ hxy) x.2.1)
    rw [negInvRule_apply, ite_eq_right hx0, negInvRule_apply, ite_eq_right hy0,
      ← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_le_coe_iff, neg_le_neg_iff]
    have hx_pos : 0 < (x : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hx0)
    exact inv_anti₀ hx_pos hxy

/-- `negInvRule` takes strictly negative values everywhere on `[0, 1]`. -/
theorem negInvRule_lt_zero (x : unitInterval) : negInvRule x < 0 := by
  by_cases hx0 : x = 0
  · subst hx0; rw [negInvRule_apply, ite_eq_left rfl]; exact EReal.bot_lt_coe _
  · rw [negInvRule_apply, ite_eq_right hx0, EReal.neg_lt_zero, EReal.coe_pos]
    have hx_pos : 0 < (x : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hx0)
    exact inv_pos.mpr hx_pos

/-- `negInvRule` is finite (not `⊥`) on `(0, 1)`. -/
theorem negInvRule_ne_bot {x : unitInterval} (hx0 : 0 < x) : negInvRule x ≠ ⊥ := by
  rw [negInvRule_apply, ite_eq_right (unitInterval.pos_iff_ne_zero.mp hx0), ← EReal.coe_neg]
  exact EReal.coe_ne_bot _

/-- The extended-real integral representation of `negInvRule` evaluates to `+∞` at `x = 0` for
all choices of constants `C` and `c`. -/
theorem reprSecond_negInvRule_zero_eq_top (C : ℝ) (c : EReal) :
    reprSecond negInvRule C c 0 = ⊤ := by
  have htop : ∀ z, negInvRule z ≠ ⊤ := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [negInvRule_apply, ite_eq_left rfl]; exact bot_ne_top
    · rw [negInvRule_apply, ite_eq_right hz0, ← EReal.coe_neg]; exact EReal.coe_ne_top _
  have hbot : ∀ z : unitInterval, 0 < z → z < 1 → negInvRule z ≠ ⊥ :=
    fun z hz0 _ ↦ negInvRule_ne_bot hz0
  have hnot_int : ¬ IsIntegrableRule negInvRule := by
    intro hint
    rw [isIntegrableRule_iff] at hint
    have hfun : EqOn (fun u : ℝ ↦ (negInvRule (projIcc 0 1 zero_le_one u)).toReal)
        (fun u : ℝ ↦ -u⁻¹) (Ioo 0 1) := by
      intro u hu
      have hu_mem : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
      have hne0 : projIcc 0 1 zero_le_one u ≠ 0 := by
        rw [projIcc_of_mem zero_le_one hu_mem]
        exact unitInterval.pos_iff_ne_zero.mp (Subtype.coe_lt_coe.mp hu.1)
      dsimp only
      rw [negInvRule_apply, ite_eq_right hne0, EReal.toReal_neg_eq, EReal.toReal_coe,
        projIcc_of_mem zero_le_one hu_mem]
    have hinv_int : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioo 0 1) volume := by
      simpa using (hint.congr_fun hfun measurableSet_Ioo).neg
    have h_oc : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
        integrableOn_Ioc_iff_integrableOn_Ioo]
      exact hinv_int
    have := intervalIntegrable_inv_iff.mp h_oc
    rcases this with h0 | hmem
    · norm_num at h0
    · simp at hmem
  rw [reprSecond_of_lt_one (zero_lt_one : (0 : unitInterval) < 1),
    orientedKernelIntegral_zero_eq_top_of_not_isIntegrableRule monotone_negInvRule htop hbot
      hnot_int]
  simp [Icc.coe_zero]

/-- Counterexample: `negInvRule` is monotone non-decreasing, strictly negative, and finite on
`(0, 1]`, yet is not integrable over `(0, 1)` and hence admits no `F` making `(negInvRule, F)`
a proper scoring rule. -/
theorem not_exists_isProperScoringRule_negInvRule :
    ¬ ∃ F, IsProperScoringRule negInvRule F := by
  rintro ⟨F, hF⟩
  have hint := hF.isIntegrableRule_first
  have htop : ∀ z, negInvRule z ≠ ⊤ := fun z ↦ hF.first_ne_top z
  have hbot : ∀ z : unitInterval, 0 < z → z < 1 → negInvRule z ≠ ⊥ :=
    fun z hz0 hz1 ↦ hF.first_ne_bot hz0 hz1
  have h0_eq := reprSecond_negInvRule_zero_eq_top 0 0
  rw [reprSecond_of_lt_one (zero_lt_one : (0 : unitInterval) < 1)] at h0_eq
  have hki := (intervalIntegrable_kernelIntegrand_zero_iff monotone_negInvRule htop hbot).mpr hint
  rw [orientedKernelIntegral_eq_intervalIntegral hki] at h0_eq
  simp [Icc.coe_zero] at h0_eq

/-- Counterexample showing necessity of allowing $c = +\infty$ at $x = 1$ even when $T$ is
continuous at $1$ and both $T$ and $F$ are strictly negative: constant $T = -1$ with
$F(x) = -2$ on $[0, 1)$ and $F(1) = -\infty$ is proper, yet has no representation
`reprSecond T C (c : EReal)` with real $c$. -/
theorem exists_proper_continuousAt_one_not_reprSecond_real :
    ∃ T F : unitInterval → EReal,
      (∀ x, T x < 0 ∧ F x < 0) ∧ ContinuousAt T 1 ∧ IsProperScoringRule T F ∧
      ¬ ∃ C c : ℝ, 0 ≤ c ∧ F = reprSecond T C (c : EReal) := by
  let T : unitInterval → EReal := fun _ ↦ ((-1 : ℝ) : EReal)
  let F : unitInterval → EReal := fun x ↦ if x < 1 then ((-2 : ℝ) : EReal) else ⊥
  refine ⟨T, F, fun x ↦ ⟨by simp [T], ?_⟩, continuousAt_const, ?_, ?_⟩
  · dsimp only [F]; split_ifs <;> simp
  · rw [isProperScoringRule_iff]
    refine ⟨fun _ ↦ EReal.coe_ne_top _, fun x ↦ ?_, fun x _ hx1 ↦ ?_, fun p q ↦ ?_⟩
    · dsimp only [F]; split_ifs
      · exact EReal.coe_ne_top _
      · exact bot_ne_top
    · dsimp only [F]; rw [ite_eq_left hx1]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩
    · by_cases hp1 : p = 1
      · subst hp1; simp [T, expectedScore_one_left]
      · have hp_lt1 : p < 1 := unitInterval.lt_one_iff_ne_one.mpr hp1
        by_cases hq1 : q < 1
        · simp [T, F, hp_lt1, hq1, expectedScore_def]
        · have hq_eq : q = 1 := le_antisymm q.2.2 (not_lt.mp hq1)
          subst hq_eq
          have hsub_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hp_lt1)
          rw [expectedScore_def, show F 1 = ⊥ by simp [F],
            EReal.coe_mul_bot_of_pos hsub_pos, EReal.add_bot]
          exact bot_le
  · rintro ⟨C, c, _, hEq⟩
    have h1 := congrFun hEq 1
    have hF1 : F 1 = ⊥ := by simp [F]
    have hrepr1 : reprSecond T C (c : EReal) 1 = -((c : ℝ) : EReal) +
        limUnder (𝓝[<] (1 : unitInterval)) (reprSecond T C (c : EReal)) :=
      reprSecond_one_of_continuousAt C (c : EReal) continuousAt_const
    have hev : (fun _ : unitInterval ↦ ((-2 : ℝ) : EReal)) =ᶠ[𝓝[<] (1 : unitInterval)]
        reprSecond T C (c : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hFy : F y = ((-2 : ℝ) : EReal) := ite_eq_left hy
      rw [← hFy, hEq]
    have hne : NeBot (𝓝[<] (1 : unitInterval)) :=
      nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
    have hlim : limUnder (𝓝[<] (1 : unitInterval)) (reprSecond T C (c : EReal)) =
        ((-2 : ℝ) : EReal) :=
      (tendsto_const_nhds.congr' hev).limUnder_eq
    rw [hF1, hrepr1, hlim, ← EReal.coe_neg, ← EReal.coe_add] at h1
    exact EReal.bot_ne_coe _ h1

/-- Counterexample showing necessity of the `ContinuousAt F 0` (or `T 0 ≠ ⊥`) hypothesis in
the converse representation: when `T 0 = ⊥`, a finite proper rule `(T, K)` may jump strictly
at `0`, so `K` is not of the form `reprSecond T C c` for any `C` and `c`. -/
theorem exists_proper_finite_not_reprSecond_of_first_zero_eq_bot :
    ∃ T K : unitInterval → EReal,
      (∀ x, T x < 0 ∧ K x < 0) ∧ (∀ x, K x ≠ ⊥) ∧ IsProperScoringRule T K ∧
      ¬ ∃ C : ℝ, ∃ c : EReal, K = reprSecond T C c := by
  let T : unitInterval → EReal := fun x ↦ if x = 0 then ⊥ else ((-1 : ℝ) : EReal)
  let K : unitInterval → EReal := fun x ↦ if x = 0 then ((-1 : ℝ) : EReal) else ((-2 : ℝ) : EReal)
  have hT_mono : Monotone T := by
    intro x y hxy
    dsimp only [T]
    by_cases hx : x = 0
    · subst hx; rw [ite_eq_left rfl]; exact bot_le
    · have hy : y ≠ 0 := fun h ↦ hx (le_antisymm (h ▸ hxy) x.2.1)
      rw [ite_eq_right hx, ite_eq_right hy]
  have hK_prop : IsProperScoringRule T K := by
    rw [isProperScoringRule_iff]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x hx0 _ ↦ ?_, fun p q ↦ ?_⟩
    · dsimp only [T]; split_ifs
      · exact bot_ne_top
      · exact EReal.coe_ne_top _
    · dsimp only [K]; split_ifs <;> exact EReal.coe_ne_top _
    · dsimp only [T, K]
      rw [ite_eq_right (unitInterval.pos_iff_ne_zero.mp hx0),
        ite_eq_right (unitInterval.pos_iff_ne_zero.mp hx0)]
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩
    · by_cases hp0 : p = 0
      · subst hp0; rw [expectedScore_zero_left, expectedScore_zero_left]
        dsimp only [K]
        by_cases hq0 : q = 0
        · simp [hq0]
        · rw [ite_eq_left rfl, ite_eq_right hq0, EReal.coe_le_coe_iff]; norm_num
      · have hp_pos : 0 < (p : ℝ) :=
          unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp0)
        by_cases hq0 : q = 0
        · subst hq0
          rw [expectedScore_def, show T 0 = ⊥ by simp [T],
            EReal.coe_mul_bot_of_pos hp_pos, EReal.bot_add]
          exact bot_le
        · simp [expectedScore_def, T, K, hp0, hq0]
  refine ⟨T, K, fun x ↦ ⟨?_, ?_⟩, fun x ↦ ?_, hK_prop, ?_⟩
  · dsimp only [T]; split_ifs <;> simp
  · dsimp only [K]; split_ifs <;> simp
  · dsimp only [K]; split_ifs <;> exact EReal.coe_ne_bot _
  · rintro ⟨C, c, hEq⟩
    have hcont : ContinuousAt K 0 := by
      rw [hEq]
      exact continuousAt_reprSecond_zero hT_mono hK_prop.first_ne_top
        (fun x hx0 hx1 ↦ hK_prop.first_ne_bot hx0 hx1) hK_prop.isIntegrableRule_first C c
    have hK0 : K 0 = ((-1 : ℝ) : EReal) := by simp [K]
    let seq : ℕ → unitInterval := fun n ↦ ⟨1 / ((n : ℝ) + 2), by positivity,
      div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have hK_right : Tendsto (fun n : ℕ ↦ K (seq n)) atTop (𝓝 (K 0)) := by
      refine hcont.tendsto.comp (tendsto_subtype_rng.mpr ?_)
      have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
      exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
    have hconst_seq : (fun n : ℕ ↦ K (seq n)) = fun _ ↦ ((-2 : ℝ) : EReal) := by
      ext n
      have hne : seq n ≠ 0 := by
        intro h0
        have hval := congrArg Subtype.val h0
        change 1 / ((n : ℝ) + 2) = 0 at hval
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        exact hpos.ne' hval
      exact ite_eq_right hne
    rw [hconst_seq, hK0] at hK_right
    have hval := tendsto_nhds_unique hK_right tendsto_const_nhds
    rw [EReal.coe_eq_coe_iff] at hval
    norm_num at hval

end Papers.arxiv_2603_00750
