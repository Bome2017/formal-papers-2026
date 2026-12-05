module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ozer, A.R.M. Wolfert, "Preference-Based
   Constraint Handling for Multi-Objective Design-Decision Optimisation: Acceptability
   Relaxation and Feasibility Guidance", arXiv:2611.12503 (v1),
   https://arxiv.org/abs/2611.12503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12503.Defs
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Acceptability Relaxation and Opportunity Analysis

Formalization of the acceptability-relaxation theory from `arXiv:2611.12503v1`:

- Analytical properties (bounds, antitonicity, strict antitonicity on `[a, U]`, continuity) of
  the Approach 2 modified preference curve `modifiedPref`.
- Optimality of the minimum required relaxation `fun i ↦ requiredRelaxation (L i) (y x i)` for a
  fixed design in Approach 1.
- Exact equivalence between Approach 1 (explicit relaxation) and Approach 2 (integrated
  relaxation with `combinedCurve`), plus a concrete 2-design separation witness when the
  Approach 2 curve is specified directly as `modifiedPref`.
- Dominance and non-stalemate opportunity analysis: strictly better relaxed designs cannot
  simultaneously violate both original limits, widening the feasible region preserves or improves
  the optimum, and verification of the concrete five-alternative opportunity case study.
-/

public section

namespace Papers.arxiv_2611_12503

section ModifiedPreferenceProperties

private lemma modifiedPref_eq_linear_on_Icc {a L U s κ y : ℝ}
    (hay : a ≤ y) (hyL : y ≤ L) :
    modifiedPref a L U s κ y = 100 - (100 - s) * ((y - a) / (L - a)) := by
  rcases eq_or_lt_of_le hay with rfl | hya
  · rw [modifiedPref_at_best, sub_self, zero_div, mul_zero, sub_zero]
  · exact modifiedPref_of_best_lt_le_limit hya hyL

private lemma modifiedPref_eq_exp_on_Icc {a L U s κ y : ℝ} (haL : a < L) (hLU : L < U)
    (hκ : 0 < κ) (hLy : L ≤ y) (hyU : y ≤ U) :
    modifiedPref a L U s κ y =
      s * ((Real.exp (-κ * ((y - L) / (U - L))) - Real.exp (-κ)) / (1 - Real.exp (-κ))) := by
  have h1e : 1 - Real.exp (-κ) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ)).ne'
  rcases eq_or_lt_of_le hLy with rfl | hLy'
  · rw [modifiedPref_at_limit haL, sub_self, zero_div, mul_zero, Real.exp_zero, div_self h1e,
      mul_one]
  · rcases eq_or_lt_of_le hyU with rfl | hyU'
    · rw [modifiedPref_at_upper haL hLU, div_self (sub_ne_zero.mpr hLU.ne'), mul_one, sub_self,
        zero_div, mul_zero]
    · exact modifiedPref_of_limit_lt_lt_upper haL hLy' hyU'

private lemma modifiedPref_linear_mem_Icc {a L s y : ℝ} (haL : a < L)
    (hs100 : s ≤ 100) (hay : a ≤ y) (hyL : y ≤ L) :
    s ≤ 100 - (100 - s) * ((y - a) / (L - a)) ∧
      100 - (100 - s) * ((y - a) / (L - a)) ≤ 100 := by
  have hLa : 0 < L - a := sub_pos.mpr haL
  have hfrac0 : 0 ≤ (y - a) / (L - a) := div_nonneg (sub_nonneg.mpr hay) hLa.le
  have hfrac1 : (y - a) / (L - a) ≤ 1 := (div_le_one hLa).mpr (sub_le_sub_right hyL a)
  have h100s : 0 ≤ 100 - s := sub_nonneg.mpr hs100
  have hmul0 : 0 ≤ (100 - s) * ((y - a) / (L - a)) := mul_nonneg h100s hfrac0
  have hmul1 : (100 - s) * ((y - a) / (L - a)) ≤ 100 - s := by
    calc (100 - s) * ((y - a) / (L - a))
        ≤ (100 - s) * 1 := mul_le_mul_of_nonneg_left hfrac1 h100s
      _ = 100 - s := mul_one _
  constructor <;> linarith

private lemma modifiedPref_exp_mem_Icc {L U s κ y : ℝ} (hLU : L < U) (hκ : 0 < κ)
    (hs0 : 0 ≤ s) (hLy : L ≤ y) (hyU : y ≤ U) :
    0 ≤ s * ((Real.exp (-κ * ((y - L) / (U - L))) - Real.exp (-κ)) / (1 - Real.exp (-κ))) ∧
      s * ((Real.exp (-κ * ((y - L) / (U - L))) - Real.exp (-κ)) / (1 - Real.exp (-κ))) ≤ s := by
  have hUL : 0 < U - L := sub_pos.mpr hLU
  have hfrac0 : 0 ≤ (y - L) / (U - L) := div_nonneg (sub_nonneg.mpr hLy) hUL.le
  have hfrac1 : (y - L) / (U - L) ≤ 1 := (div_le_one hUL).mpr (sub_le_sub_right hyU L)
  have hexp_lt : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ)
  have hden : 0 < 1 - Real.exp (-κ) := sub_pos.mpr hexp_lt
  have harg_le : -κ * ((y - L) / (U - L)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) hfrac0
  have harg_ge : -κ ≤ -κ * ((y - L) / (U - L)) := by nlinarith
  have hexp_ge : Real.exp (-κ) ≤ Real.exp (-κ * ((y - L) / (U - L))) :=
    Real.exp_le_exp.mpr harg_ge
  have hexp_le : Real.exp (-κ * ((y - L) / (U - L))) ≤ 1 := Real.exp_le_one_iff.mpr harg_le
  have hq0 : 0 ≤ (Real.exp (-κ * ((y - L) / (U - L))) - Real.exp (-κ)) / (1 - Real.exp (-κ)) :=
    div_nonneg (sub_nonneg.mpr hexp_ge) hden.le
  have hq1 : (Real.exp (-κ * ((y - L) / (U - L))) - Real.exp (-κ)) / (1 - Real.exp (-κ)) ≤ 1 :=
    (div_le_one hden).mpr (sub_le_sub_right hexp_le _)
  constructor
  · exact mul_nonneg hs0 hq0
  · calc s * ((Real.exp (-κ * ((y - L) / (U - L))) - Real.exp (-κ)) / (1 - Real.exp (-κ)))
        ≤ s * 1 := mul_le_mul_of_nonneg_left hq1 hs0
      _ = s := mul_one s

/-- The modified preference curve `modifiedPref` takes values in `[0, 100]` everywhere on `ℝ`. -/
theorem modifiedPref_mem_Icc {a L U s κ : ℝ} (haL : a < L) (hLU : L < U) (hκ : 0 < κ)
    (hs0 : 0 ≤ s) (hs100 : s ≤ 100) (y : ℝ) :
    0 ≤ modifiedPref a L U s κ y ∧ modifiedPref a L U s κ y ≤ 100 := by
  rcases le_or_gt y a with hya | hya
  · rw [modifiedPref_of_le_best hya]
    norm_num
  · rcases le_or_gt y L with hyL | hyL
    · rw [modifiedPref_of_best_lt_le_limit hya hyL]
      have hlin := modifiedPref_linear_mem_Icc haL hs100 hya.le hyL
      exact ⟨le_trans hs0 hlin.1, hlin.2⟩
    · rcases lt_or_ge y U with hyU | hyU
      · rw [modifiedPref_of_limit_lt_lt_upper haL hyL hyU]
        have hexp := modifiedPref_exp_mem_Icc hLU hκ hs0 hyL.le hyU.le
        exact ⟨hexp.1, le_trans hexp.2 hs100⟩
      · rw [modifiedPref_of_upper_le haL hLU hyU]
        norm_num

/-- The modified preference curve `modifiedPref` is always nonnegative. -/
theorem modifiedPref_nonneg {a L U s κ : ℝ} (haL : a < L) (hLU : L < U) (hκ : 0 < κ)
    (hs0 : 0 ≤ s) (hs100 : s ≤ 100) (y : ℝ) :
    0 ≤ modifiedPref a L U s κ y :=
  (modifiedPref_mem_Icc haL hLU hκ hs0 hs100 y).1

/-- The modified preference curve `modifiedPref` never exceeds `100`. -/
theorem modifiedPref_le_hundred {a L U s κ : ℝ} (haL : a < L) (hLU : L < U) (hκ : 0 < κ)
    (hs0 : 0 ≤ s) (hs100 : s ≤ 100) (y : ℝ) :
    modifiedPref a L U s κ y ≤ 100 :=
  (modifiedPref_mem_Icc haL hLU hκ hs0 hs100 y).2

private lemma modifiedPref_ge_limit_of_le {a L U s κ y : ℝ} (haL : a < L)
    (hs100 : s ≤ 100) (hyL : y ≤ L) :
    s ≤ modifiedPref a L U s κ y := by
  rcases le_or_gt y a with hya | hya
  · rw [modifiedPref_of_le_best hya]
    exact hs100
  · rw [modifiedPref_of_best_lt_le_limit hya hyL]
    exact (modifiedPref_linear_mem_Icc haL hs100 hya.le hyL).1

private lemma modifiedPref_le_limit_of_le {a L U s κ y : ℝ} (haL : a < L) (hLU : L < U)
    (hκ : 0 < κ) (hs0 : 0 ≤ s) (hLy : L ≤ y) :
    modifiedPref a L U s κ y ≤ s := by
  rcases le_or_gt y U with hyU | hyU
  · rw [modifiedPref_eq_exp_on_Icc haL hLU hκ hLy hyU]
    exact (modifiedPref_exp_mem_Icc hLU hκ hs0 hLy hyU).2
  · rw [modifiedPref_of_upper_le haL hLU hyU.le]
    exact hs0

/-- The modified preference curve `modifiedPref` is antitone on `ℝ`. -/
theorem modifiedPref_antitone {a L U s κ : ℝ} (haL : a < L) (hLU : L < U) (hκ : 0 < κ)
    (hs0 : 0 ≤ s) (hs100 : s ≤ 100) :
    Antitone (modifiedPref a L U s κ) := by
  intro x y hxy
  rcases le_or_gt x a with hxa | hxa
  · rw [modifiedPref_of_le_best hxa]
    exact modifiedPref_le_hundred haL hLU hκ hs0 hs100 y
  · rcases le_or_gt U y with hUy | hUy
    · rw [modifiedPref_of_upper_le haL hLU hUy]
      exact modifiedPref_nonneg haL hLU hκ hs0 hs100 x
    · rcases le_or_gt y L with hyL | hyL
      · have hxL : x ≤ L := le_trans hxy hyL
        rw [modifiedPref_eq_linear_on_Icc hxa.le hxL, modifiedPref_eq_linear_on_Icc
          (le_trans hxa.le hxy) hyL]
        have hLa : 0 < L - a := sub_pos.mpr haL
        have hdiv : (x - a) / (L - a) ≤ (y - a) / (L - a) :=
          div_le_div_of_nonneg_right (sub_le_sub_right hxy a) hLa.le
        have h100s : 0 ≤ 100 - s := sub_nonneg.mpr hs100
        have hmul : (100 - s) * ((x - a) / (L - a)) ≤ (100 - s) * ((y - a) / (L - a)) :=
          mul_le_mul_of_nonneg_left hdiv h100s
        linarith
      · rcases le_or_gt x L with hxL | hxL
        · exact le_trans (modifiedPref_le_limit_of_le haL hLU hκ hs0 hyL.le)
            (modifiedPref_ge_limit_of_le haL hs100 hxL)
        · rw [modifiedPref_of_limit_lt_lt_upper haL hxL (lt_of_le_of_lt hxy hUy),
            modifiedPref_of_limit_lt_lt_upper haL hyL hUy]
          have hUL : 0 < U - L := sub_pos.mpr hLU
          have hdiv : (x - L) / (U - L) ≤ (y - L) / (U - L) :=
            div_le_div_of_nonneg_right (sub_le_sub_right hxy L) hUL.le
          have harg : -κ * ((y - L) / (U - L)) ≤ -κ * ((x - L) / (U - L)) :=
            mul_le_mul_of_nonpos_left hdiv (neg_nonpos.mpr hκ.le)
          have hexp : Real.exp (-κ * ((y - L) / (U - L))) ≤ Real.exp (-κ * ((x - L) / (U - L))) :=
            Real.exp_le_exp.mpr harg
          have hden : 0 < 1 - Real.exp (-κ) :=
            sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ))
          have hq :
              (Real.exp (-κ * ((y - L) / (U - L))) - Real.exp (-κ)) / (1 - Real.exp (-κ)) ≤
                (Real.exp (-κ * ((x - L) / (U - L))) - Real.exp (-κ)) / (1 - Real.exp (-κ)) :=
            div_le_div_of_nonneg_right (sub_le_sub_right hexp _) hden.le
          exact mul_le_mul_of_nonneg_left hq hs0

private lemma modifiedPref_linear_strictAnti {a L U s κ x y : ℝ} (haL : a < L)
    (hs100 : s < 100) (hax : a ≤ x) (hxy : x < y) (hyL : y ≤ L) :
    modifiedPref a L U s κ y < modifiedPref a L U s κ x := by
  rw [modifiedPref_eq_linear_on_Icc hax (le_trans hxy.le hyL),
    modifiedPref_eq_linear_on_Icc (le_trans hax hxy.le) hyL]
  have hLa : 0 < L - a := sub_pos.mpr haL
  have hdiv : (x - a) / (L - a) < (y - a) / (L - a) :=
    div_lt_div_of_pos_right (sub_lt_sub_right hxy a) hLa
  have hmul :
      (100 - s) * ((x - a) / (L - a)) < (100 - s) * ((y - a) / (L - a)) :=
    mul_lt_mul_of_pos_left hdiv (sub_pos.mpr hs100)
  linarith

private lemma modifiedPref_exp_strictAnti {a L U s κ x y : ℝ} (haL : a < L) (hLU : L < U)
    (hκ : 0 < κ) (hs0 : 0 < s) (hLx : L ≤ x) (hxy : x < y) (hyU : y ≤ U) :
    modifiedPref a L U s κ y < modifiedPref a L U s κ x := by
  rw [modifiedPref_eq_exp_on_Icc haL hLU hκ hLx (le_trans hxy.le hyU),
    modifiedPref_eq_exp_on_Icc haL hLU hκ (le_trans hLx hxy.le) hyU]
  have hUL : 0 < U - L := sub_pos.mpr hLU
  have hdiv : (x - L) / (U - L) < (y - L) / (U - L) :=
    div_lt_div_of_pos_right (sub_lt_sub_right hxy L) hUL
  have harg : -κ * ((y - L) / (U - L)) < -κ * ((x - L) / (U - L)) :=
    mul_lt_mul_of_neg_left hdiv (neg_lt_zero.mpr hκ)
  have hexp : Real.exp (-κ * ((y - L) / (U - L))) < Real.exp (-κ * ((x - L) / (U - L))) :=
    Real.exp_lt_exp.mpr harg
  have hden : 0 < 1 - Real.exp (-κ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ))
  have hq :
      (Real.exp (-κ * ((y - L) / (U - L))) - Real.exp (-κ)) / (1 - Real.exp (-κ)) <
        (Real.exp (-κ * ((x - L) / (U - L))) - Real.exp (-κ)) / (1 - Real.exp (-κ)) :=
    div_lt_div_of_pos_right (sub_lt_sub_right hexp _) hden
  exact mul_lt_mul_of_pos_left hq hs0

/-- On `[a, U]`, `modifiedPref` is strictly decreasing when `0 < s < 100`. -/
theorem modifiedPref_strictAntiOn {a L U s κ : ℝ} (haL : a < L) (hLU : L < U) (hκ : 0 < κ)
    (hs0 : 0 < s) (hs100 : s < 100) :
    StrictAntiOn (modifiedPref a L U s κ) (Set.Icc a U) := by
  intro x hx y hy hxy
  rcases le_or_gt y L with hyL | hyL
  · exact modifiedPref_linear_strictAnti haL hs100 hx.1 hxy hyL
  · rcases le_or_gt L x with hLx | hLx
    · exact modifiedPref_exp_strictAnti haL hLU hκ hs0 hLx hxy hy.2
    · calc modifiedPref a L U s κ y
          < modifiedPref a L U s κ L :=
            modifiedPref_exp_strictAnti haL hLU hκ hs0 le_rfl hyL hy.2
        _ < modifiedPref a L U s κ x :=
            modifiedPref_linear_strictAnti haL hs100 hx.1 hLx le_rfl

/-- The modified preference curve `modifiedPref` is continuous on all of `ℝ`. -/
theorem modifiedPref_continuous {a L U s κ : ℝ} (haL : a < L) (hLU : L < U) (hκ : 0 < κ) :
    Continuous (modifiedPref a L U s κ) := by
  rw [← continuousOn_univ]
  have h_ic : ContinuousOn (modifiedPref a L U s κ) (Set.Iic a) := by
    refine (continuousOn_const (c := (100 : ℝ))).congr fun y hy ↦ ?_
    exact modifiedPref_of_le_best hy
  have h_lin : ContinuousOn (modifiedPref a L U s κ) (Set.Icc a L) := by
    have hcont : Continuous fun y : ℝ ↦ 100 - (100 - s) * ((y - a) / (L - a)) := by
      fun_prop
    refine hcont.continuousOn.congr fun y hy ↦ ?_
    exact modifiedPref_eq_linear_on_Icc hy.1 hy.2
  have h_exp : ContinuousOn (modifiedPref a L U s κ) (Set.Icc L U) := by
    have hcont : Continuous fun y : ℝ ↦
        s * ((Real.exp (-κ * ((y - L) / (U - L))) - Real.exp (-κ)) / (1 - Real.exp (-κ))) := by
      fun_prop
    refine hcont.continuousOn.congr fun y hy ↦ ?_
    exact modifiedPref_eq_exp_on_Icc haL hLU hκ hy.1 hy.2
  have h_ci : ContinuousOn (modifiedPref a L U s κ) (Set.Ici U) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun y hy ↦ ?_
    exact modifiedPref_of_upper_le haL hLU hy
  have h_leL : ContinuousOn (modifiedPref a L U s κ) (Set.Iic L) := by
    have hunion : Set.Iic L = Set.Iic a ∪ Set.Icc a L := by
      ext y
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
      constructor
      · intro hy
        rcases le_or_gt y a with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.le, hy⟩
      · rintro (h | ⟨_, h⟩)
        · exact le_trans h haL.le
        · exact h
    rw [hunion]
    exact h_ic.union_of_isClosed h_lin isClosed_Iic isClosed_Icc
  have h_geL : ContinuousOn (modifiedPref a L U s κ) (Set.Ici L) := by
    have hunion : Set.Ici L = Set.Icc L U ∪ Set.Ici U := by
      ext y
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
      constructor
      · intro hy
        rcases le_or_gt y U with h | h
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr h.le
      · rintro (⟨h, _⟩ | h)
        · exact h
        · exact le_trans hLU.le h
    rw [hunion]
    exact h_exp.union_of_isClosed h_ci isClosed_Icc isClosed_Ici
  have huniv : (Set.univ : Set ℝ) = Set.Iic L ∪ Set.Ici L := by
    ext y
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ici, true_iff]
    exact le_total y L
  rw [huniv]
  exact h_leL.union_of_isClosed h_geL isClosed_Iic isClosed_Ici

end ModifiedPreferenceProperties

section Approach1OptimalRelaxation

/-- Assigning `Δ_i = requiredRelaxation (L i) (y x i)` to an Approach 2 feasible design
`x` yields an Approach 1 feasible pair `(x, Δ)`. -/
theorem approach1_optimal_relaxation_mem {X ι : Type*} {g : X → ℝ} {gmin : ℝ}
    {y : X → ι → ℝ} {L Δbar : ι → ℝ} {x : X}
    (hx : x ∈ approach2Feasible g gmin y (fun i ↦ L i + Δbar i))
    (hΔbar : ∀ i, 0 ≤ Δbar i) :
    (x, fun i ↦ requiredRelaxation (L i) (y x i)) ∈ approach1Feasible g gmin y L Δbar := by
  rw [mem_approach2Feasible_iff] at hx
  rw [mem_approach1Feasible_iff]
  refine ⟨hx.1, fun i ↦ ?_⟩
  have hnn : 0 ≤ requiredRelaxation (L i) (y x i) := requiredRelaxation_nonneg (L i) (y x i)
  refine ⟨(le_add_iff_requiredRelaxation_le (L i) (y x i) _ hnn).mpr le_rfl, ?_, hnn⟩
  have hle : requiredRelaxation (L i) (y x i) ≤ Δbar i :=
    (le_add_iff_requiredRelaxation_le (L i) (y x i) (Δbar i) (hΔbar i)).mp (hx.2 i)
  linarith

/-- For any Approach 1 feasible pair `(x, Δ)`, replacing `Δ` with the minimum required
relaxation `fun i ↦ requiredRelaxation (L i) (y x i)` never decreases the Approach 1 objective. -/
theorem approach1_optimal_relaxation_le {X ι : Type*} [Fintype ι] {g : X → ℝ} {gmin : ℝ}
    {y : X → ι → ℝ} {L Δbar w wΔ : ι → ℝ} {p : ι → ℝ → ℝ} {x : X} {Δ : ι → ℝ}
    (hxΔ : (x, Δ) ∈ approach1Feasible g gmin y L Δbar)
    (hΔbar : ∀ i, 0 < Δbar i) (hwΔ : ∀ i, 0 ≤ wΔ i) :
    approach1Obj w wΔ p Δbar y (x, Δ) ≤
      approach1Obj w wΔ p Δbar y (x, fun i ↦ requiredRelaxation (L i) (y x i)) := by
  rw [mem_approach1Feasible_iff] at hxΔ
  simp only [approach1Obj_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hreq : requiredRelaxation (L i) (y x i) ≤ Δ i :=
    (le_add_iff_requiredRelaxation_le (L i) (y x i) (Δ i) (hxΔ.2 i).2.2).mp (hxΔ.2 i).1
  have hanti : relaxPref (Δbar i) (Δ i) ≤ relaxPref (Δbar i) (requiredRelaxation (L i) (y x i)) :=
    (relaxPref_strictAnti (hΔbar i)).antitone hreq
  have hmul : wΔ i * relaxPref (Δbar i) (Δ i) ≤
      wΔ i * relaxPref (Δbar i) (requiredRelaxation (L i) (y x i)) :=
    mul_le_mul_of_nonneg_left hanti (hwΔ i)
  linarith

/-- If some relaxation variable `Δ i` differs from `requiredRelaxation (L i) (y x i)` on an
index with positive weight `0 < wΔ i`, then the minimum required relaxation achieves a strictly
higher Approach 1 objective. -/
theorem approach1_optimal_relaxation_lt {X ι : Type*} [Fintype ι] {g : X → ℝ} {gmin : ℝ}
    {y : X → ι → ℝ} {L Δbar w wΔ : ι → ℝ} {p : ι → ℝ → ℝ} {x : X} {Δ : ι → ℝ}
    (hxΔ : (x, Δ) ∈ approach1Feasible g gmin y L Δbar)
    (hΔbar : ∀ i, 0 < Δbar i) (hwΔ : ∀ i, 0 ≤ wΔ i)
    (hstrict : ∃ i, 0 < wΔ i ∧ Δ i ≠ requiredRelaxation (L i) (y x i)) :
    approach1Obj w wΔ p Δbar y (x, Δ) <
      approach1Obj w wΔ p Δbar y (x, fun i ↦ requiredRelaxation (L i) (y x i)) := by
  rw [mem_approach1Feasible_iff] at hxΔ
  simp only [approach1Obj_apply]
  rcases hstrict with ⟨i₀, hw0, hne⟩
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hreq : requiredRelaxation (L i) (y x i) ≤ Δ i :=
      (le_add_iff_requiredRelaxation_le (L i) (y x i) (Δ i) (hxΔ.2 i).2.2).mp (hxΔ.2 i).1
    have hanti : relaxPref (Δbar i) (Δ i) ≤
        relaxPref (Δbar i) (requiredRelaxation (L i) (y x i)) :=
      (relaxPref_strictAnti (hΔbar i)).antitone hreq
    have hmul : wΔ i * relaxPref (Δbar i) (Δ i) ≤
        wΔ i * relaxPref (Δbar i) (requiredRelaxation (L i) (y x i)) :=
      mul_le_mul_of_nonneg_left hanti (hwΔ i)
    linarith
  · have hreq : requiredRelaxation (L i₀) (y x i₀) < Δ i₀ :=
      lt_of_le_of_ne
        ((le_add_iff_requiredRelaxation_le (L i₀) (y x i₀) (Δ i₀) (hxΔ.2 i₀).2.2).mp
          (hxΔ.2 i₀).1)
        hne.symm
    have hpref : relaxPref (Δbar i₀) (Δ i₀) <
        relaxPref (Δbar i₀) (requiredRelaxation (L i₀) (y x i₀)) :=
      relaxPref_strictAnti (hΔbar i₀) hreq
    have hmul : wΔ i₀ * relaxPref (Δbar i₀) (Δ i₀) <
        wΔ i₀ * relaxPref (Δbar i₀) (requiredRelaxation (L i₀) (y x i₀)) :=
      mul_lt_mul_of_pos_left hpref hw0
    linarith

end Approach1OptimalRelaxation

section ApproachEquivalence

/-- A design `x` is Approach 2 feasible under upper limits `L + Δbar` if and only if there
exists an Approach 1 feasible relaxation `Δ` paired with `x`. -/
theorem mem_approach2Feasible_iff_exists_approach1Feasible {X ι : Type*} {g : X → ℝ} {gmin : ℝ}
    {y : X → ι → ℝ} {L Δbar : ι → ℝ} (hΔbar : ∀ i, 0 ≤ Δbar i) (x : X) :
    x ∈ approach2Feasible g gmin y (fun i ↦ L i + Δbar i) ↔
      ∃ Δ, (x, Δ) ∈ approach1Feasible g gmin y L Δbar := by
  constructor
  · intro hx
    exact ⟨fun i ↦ requiredRelaxation (L i) (y x i), approach1_optimal_relaxation_mem hx hΔbar⟩
  · rintro ⟨Δ, hxΔ⟩
    rw [mem_approach1Feasible_iff] at hxΔ
    rw [mem_approach2Feasible_iff]
    exact ⟨hxΔ.1, fun i ↦ le_trans (hxΔ.2 i).1 (hxΔ.2 i).2.1⟩

/-- At the optimal relaxation `fun i ↦ requiredRelaxation (L i) (y x i)`, the Approach 1
objective coincides with the Approach 2 objective using `v_i = w_i + w_{\Delta i}` and
`combinedCurve`. -/
theorem approach1Obj_optimal_eq_approach2Obj {X ι : Type*} [Fintype ι] (w wΔ : ι → ℝ)
    (p : ι → ℝ → ℝ) (Δbar L : ι → ℝ) (y : X → ι → ℝ) (x : X)
    (hv : ∀ i, w i + wΔ i ≠ 0) :
    approach1Obj w wΔ p Δbar y (x, fun i ↦ requiredRelaxation (L i) (y x i)) =
      approach2Obj (fun i ↦ w i + wΔ i) (combinedCurve w wΔ p Δbar L) y x := by
  simp only [approach1Obj_apply, approach2Obj_apply, combinedCurve_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hv i]

/-- Equivalence of optimal solutions between Approach 1 and Approach 2 with `combinedCurve` and
induced weights `w + wΔ`: a feasible Approach 1 pair `(xStar, ΔStar)` is optimal iff `xStar` is a
feasible Approach 2 optimum and `ΔStar` equals the minimum required relaxation at `xStar`. -/
theorem isMaxOn_approach1_iff_approach2 {X ι : Type*} [Fintype ι] {g : X → ℝ} {gmin : ℝ}
    {y : X → ι → ℝ} {L Δbar w wΔ : ι → ℝ} {p : ι → ℝ → ℝ}
    (hΔbar : ∀ i, 0 < Δbar i) (hwΔ : ∀ i, 0 < wΔ i) (hv : ∀ i, 0 < w i + wΔ i)
    (xStar : X) (ΔStar : ι → ℝ) :
    ((xStar, ΔStar) ∈ approach1Feasible g gmin y L Δbar ∧
      IsMaxOn (approach1Obj w wΔ p Δbar y) (approach1Feasible g gmin y L Δbar) (xStar, ΔStar)) ↔
      (xStar ∈ approach2Feasible g gmin y (fun i ↦ L i + Δbar i) ∧
        IsMaxOn (approach2Obj (fun i ↦ w i + wΔ i) (combinedCurve w wΔ p Δbar L) y)
          (approach2Feasible g gmin y (fun i ↦ L i + Δbar i)) xStar) ∧
        ΔStar = fun i ↦ requiredRelaxation (L i) (y xStar i) := by
  have hΔbar_nn : ∀ i, 0 ≤ Δbar i := fun i ↦ (hΔbar i).le
  have hwΔ_nn : ∀ i, 0 ≤ wΔ i := fun i ↦ (hwΔ i).le
  have hv_ne : ∀ i, w i + wΔ i ≠ 0 := fun i ↦ (hv i).ne'
  constructor
  · rintro ⟨hmem1, hmax1⟩
    have hx2 : xStar ∈ approach2Feasible g gmin y (fun i ↦ L i + Δbar i) :=
      (mem_approach2Feasible_iff_exists_approach1Feasible hΔbar_nn xStar).mpr ⟨ΔStar, hmem1⟩
    have hΔeq : ΔStar = fun i ↦ requiredRelaxation (L i) (y xStar i) := by
      by_contra hne
      have hidx : ∃ i, ΔStar i ≠ requiredRelaxation (L i) (y xStar i) := by
        by_contra hforall
        apply hne
        ext i
        by_contra hne_i
        exact hforall ⟨i, hne_i⟩
      rcases hidx with ⟨i, hi⟩
      have hlt : approach1Obj w wΔ p Δbar y (xStar, ΔStar) <
          approach1Obj w wΔ p Δbar y (xStar, fun j ↦ requiredRelaxation (L j) (y xStar j)) :=
        approach1_optimal_relaxation_lt hmem1 hΔbar hwΔ_nn ⟨i, hwΔ i, hi⟩
      have hmem_opt : (xStar, fun j ↦ requiredRelaxation (L j) (y xStar j)) ∈
          approach1Feasible g gmin y L Δbar :=
        approach1_optimal_relaxation_mem hx2 hΔbar_nn
      exact not_lt_of_ge (hmax1 hmem_opt) hlt
    refine ⟨⟨hx2, fun x hx ↦ ?_⟩, hΔeq⟩
    have hmem_x : (x, fun i ↦ requiredRelaxation (L i) (y x i)) ∈
        approach1Feasible g gmin y L Δbar :=
      approach1_optimal_relaxation_mem hx hΔbar_nn
    have hle1 :
        approach1Obj w wΔ p Δbar y (x, fun i ↦ requiredRelaxation (L i) (y x i)) ≤
          approach1Obj w wΔ p Δbar y (xStar, ΔStar) :=
      hmax1 hmem_x
    rw [approach1Obj_optimal_eq_approach2Obj w wΔ p Δbar L y x hv_ne] at hle1
    rw [hΔeq, approach1Obj_optimal_eq_approach2Obj w wΔ p Δbar L y xStar hv_ne] at hle1
    exact hle1
  · rintro ⟨⟨hx2, hmax2⟩, rfl⟩
    refine ⟨approach1_optimal_relaxation_mem hx2 hΔbar_nn, ?_⟩
    rintro ⟨x, Δ⟩ hxΔ
    have hle_opt : approach1Obj w wΔ p Δbar y (x, Δ) ≤
        approach1Obj w wΔ p Δbar y (x, fun i ↦ requiredRelaxation (L i) (y x i)) :=
      approach1_optimal_relaxation_le hxΔ hΔbar hwΔ_nn
    have hx_feas : x ∈ approach2Feasible g gmin y (fun i ↦ L i + Δbar i) :=
      (mem_approach2Feasible_iff_exists_approach1Feasible hΔbar_nn x).mpr ⟨Δ, hxΔ⟩
    have hle2 :
        approach2Obj (fun i ↦ w i + wΔ i) (combinedCurve w wΔ p Δbar L) y x ≤
          approach2Obj (fun i ↦ w i + wΔ i) (combinedCurve w wΔ p Δbar L) y xStar :=
      hmax2 hx_feas
    rw [← approach1Obj_optimal_eq_approach2Obj w wΔ p Δbar L y x hv_ne,
      ← approach1Obj_optimal_eq_approach2Obj w wΔ p Δbar L y xStar hv_ne] at hle2
    exact le_trans hle_opt hle2

/-- Projection equivalence: there exists an optimal relaxation `ΔStar` making `(xStar, ΔStar)`
optimal for Approach 1 if and only if `xStar` is optimal for Approach 2 with `combinedCurve`. -/
theorem isMaxOn_approach1_proj_iff {X ι : Type*} [Fintype ι] {g : X → ℝ} {gmin : ℝ}
    {y : X → ι → ℝ} {L Δbar w wΔ : ι → ℝ} {p : ι → ℝ → ℝ}
    (hΔbar : ∀ i, 0 < Δbar i) (hwΔ : ∀ i, 0 < wΔ i) (hv : ∀ i, 0 < w i + wΔ i) (xStar : X) :
    (∃ ΔStar, (xStar, ΔStar) ∈ approach1Feasible g gmin y L Δbar ∧
      IsMaxOn (approach1Obj w wΔ p Δbar y) (approach1Feasible g gmin y L Δbar) (xStar, ΔStar)) ↔
      (xStar ∈ approach2Feasible g gmin y (fun i ↦ L i + Δbar i) ∧
        IsMaxOn (approach2Obj (fun i ↦ w i + wΔ i) (combinedCurve w wΔ p Δbar L) y)
          (approach2Feasible g gmin y (fun i ↦ L i + Δbar i)) xStar) := by
  constructor
  · rintro ⟨ΔStar, h⟩
    exact ((isMaxOn_approach1_iff_approach2 hΔbar hwΔ hv xStar ΔStar).mp h).1
  · intro h
    refine ⟨fun i ↦ requiredRelaxation (L i) (y xStar i), ?_⟩
    exact (isMaxOn_approach1_iff_approach2 hΔbar hwΔ hv xStar _).mpr ⟨h, rfl⟩

/-- Numerical check of the default four-objective weights `(0.2, 0.2, 0.3, 0.3)`: total weight is
`1` and the induced Approach 2 weights are `0.5` and `0.5`. -/
theorem default_weights_check :
    (0.2 : ℝ) + 0.2 + 0.3 + 0.3 = 1 ∧ (0.2 : ℝ) + 0.3 = 0.5 ∧ (0.2 : ℝ) + 0.3 = 0.5 := by
  norm_num

/-- Numerical check of the required relaxations for Design C (`c = 139.24`, `t = 11.68`) relative
to limits `B = 110` and `T = 10`. -/
theorem designC_requiredRelaxation_check :
    requiredRelaxation 110 139.24 = 29.24 ∧ requiredRelaxation 10 11.68 = 1.68 := by
  simp only [requiredRelaxation_apply]
  constructor <;> norm_num

/-- Finite 2-design separation witness showing that when Approach 2 uses a directly specified
`modifiedPref` curve rather than `combinedCurve`, Approach 1 and Approach 2 can select different
optimal designs. -/
theorem separation_direct_modifiedPref_vs_approach1 :
    let w : Fin 2 → ℝ := ![0.2, 0.2]
    let wΔ : Fin 2 → ℝ := ![0.3, 0.3]
    let v : Fin 2 → ℝ := fun i ↦ w i + wΔ i
    let a : Fin 2 → ℝ := ![50, 5]
    let L : Fin 2 → ℝ := ![110, 10]
    let Δbar : Fin 2 → ℝ := ![30, 3]
    let U : Fin 2 → ℝ := fun i ↦ L i + Δbar i
    let p : Fin 2 → ℝ → ℝ := ![fun c ↦ 100 * (140 - c) / 90, fun t ↦ 100 * (13 - t) / 8]
    let q : Fin 2 → ℝ → ℝ := fun i val ↦ modifiedPref (a i) (L i) (U i) 40 3 val
    let y : Fin 2 → Fin 2 → ℝ := ![ ![110, 10], ![50, 11.5] ]
    let g : Fin 2 → ℝ := fun _ ↦ 1
    IsMaxOn (approach1Obj w wΔ p Δbar y) (approach1Feasible g 0 y L Δbar)
      (0, fun i ↦ requiredRelaxation (L i) (y 0 i)) ∧
      ¬ IsMaxOn (approach2Obj v q y) (approach2Feasible g 0 y U) 0 ∧
      IsMaxOn (approach2Obj v q y) (approach2Feasible g 0 y U) 1 := by
  intro w wΔ v a L Δbar U p q y g
  have hy00 : y 0 0 = 110 := rfl
  have hy01 : y 0 1 = 10 := rfl
  have hy10 : y 1 0 = 50 := rfl
  have hy11 : y 1 1 = 11.5 := rfl
  have h1_zero : approach1Obj w wΔ p Δbar y (0, fun i ↦ requiredRelaxation (L i) (y 0 i)) =
      445 / 6 := by
    simp only [approach1Obj_apply, Fin.sum_univ_two, requiredRelaxation_apply, relaxPref_apply]
    simp only [w, wΔ, L, Δbar, p, hy00, hy01]
    norm_num
  have h1_one : approach1Obj w wΔ p Δbar y (1, fun i ↦ requiredRelaxation (L i) (y 1 i)) =
      275 / 4 := by
    simp only [approach1Obj_apply, Fin.sum_univ_two, requiredRelaxation_apply, relaxPref_apply]
    simp only [w, wΔ, L, Δbar, p, hy10, hy11]
    norm_num
  have h1_max : IsMaxOn (approach1Obj w wΔ p Δbar y) (approach1Feasible g 0 y L Δbar)
      (0, fun i ↦ requiredRelaxation (L i) (y 0 i)) := by
    rintro ⟨x, Δ⟩ hxΔ
    have hΔbar : ∀ i, 0 < Δbar i := by
      intro i
      fin_cases i <;> simp only [Δbar] <;> norm_num
    have hwΔ : ∀ i, 0 ≤ wΔ i := by
      intro i
      fin_cases i <;> simp only [wΔ] <;> norm_num
    have hle := approach1_optimal_relaxation_le (w := w) (p := p) hxΔ hΔbar hwΔ
    rcases Fin.exists_fin_two.mp ⟨x, rfl⟩ with rfl | rfl
    · exact le_trans hle (by rfl)
    · refine le_trans hle ?_
      rw [h1_one, h1_zero]
      norm_num
  have h2_zero : approach2Obj v q y 0 = 40 := by
    simp only [approach2Obj_apply, Fin.sum_univ_two, v, w, wΔ, q]
    rw [hy00, hy01]
    have hq0 : modifiedPref (a 0) (L 0) (U 0) 40 3 110 = 40 := by
      change modifiedPref 50 110 (110 + 30) 40 3 110 = 40
      exact modifiedPref_at_limit (by norm_num)
    have hq1 : modifiedPref (a 1) (L 1) (U 1) 40 3 10 = 40 := by
      change modifiedPref 5 10 (10 + 3) 40 3 10 = 40
      exact modifiedPref_at_limit (by norm_num)
    rw [hq0, hq1]
    norm_num
  have h2_one_ge : 50 ≤ approach2Obj v q y 1 := by
    simp only [approach2Obj_apply, Fin.sum_univ_two, v, w, wΔ, q]
    rw [hy10, hy11]
    have hq0 : modifiedPref (a 0) (L 0) (U 0) 40 3 50 = 100 := by
      change modifiedPref 50 110 (110 + 30) 40 3 50 = 100
      exact modifiedPref_at_best 50 110 (110 + 30) 40 3
    have hq1_nn : 0 ≤ modifiedPref (a 1) (L 1) (U 1) 40 3 11.5 := by
      change 0 ≤ modifiedPref 5 10 (10 + 3) 40 3 11.5
      exact modifiedPref_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) 11.5
    rw [hq0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have hfeas1 : (1 : Fin 2) ∈ approach2Feasible g 0 y U := by
    rw [mem_approach2Feasible_iff]
    refine ⟨by norm_num [g], fun i ↦ ?_⟩
    fin_cases i <;> simp only [y, U, L, Δbar] <;> norm_num
  refine ⟨h1_max, ?_, ?_⟩
  · intro hmax0
    have hle : approach2Obj v q y 1 ≤ approach2Obj v q y 0 := hmax0 hfeas1
    linarith
  · rw [isMaxOn_iff]
    intro x _
    rcases Fin.exists_fin_two.mp ⟨x, rfl⟩ with rfl | rfl
    · linarith
    · exact le_rfl

end ApproachEquivalence

section OpportunityAnalysis

/-- Dominance in the red region: if an alternative `x` is at least as costly and as slow as `x₀`
with antitone criterion preferences `qc`, `qt` and nonnegative weights `vc`, `vt`, then `x`
cannot outscore `x₀`. -/
theorem dominates_score_le {X : Type*} {c t : X → ℝ} {qc qt : ℝ → ℝ} {vc vt : ℝ}
    (hqc : Antitone qc) (hqt : Antitone qt) (hvc : 0 ≤ vc) (hvt : 0 ≤ vt)
    {x₀ x : X} (hc : c x₀ ≤ c x) (ht : t x₀ ≤ t x) :
    vc * qc (c x) + vt * qt (t x) ≤ vc * qc (c x₀) + vt * qt (t x₀) := by
  have h1 : vc * qc (c x) ≤ vc * qc (c x₀) := mul_le_mul_of_nonneg_left (hqc hc) hvc
  have h2 : vt * qt (t x) ≤ vt * qt (t x₀) := mul_le_mul_of_nonneg_left (hqt ht) hvt
  exact add_le_add h1 h2

/-- Any design `x` strictly outscoring an original feasible alternative `x₀` cannot violate both
original limits simultaneously; if `x` violates at least one limit, it lies in either the
cost-only relaxation region or the time-only relaxation region. -/
theorem strictly_better_design_region {X : Type*} {c t : X → ℝ} {qc qt : ℝ → ℝ} {vc vt B T : ℝ}
    (hqc : Antitone qc) (hqt : Antitone qt) (hvc : 0 ≤ vc) (hvt : 0 ≤ vt)
    {x₀ x : X} (hx₀ : c x₀ ≤ B ∧ t x₀ ≤ T)
    (hbetter : vc * qc (c x₀) + vt * qt (t x₀) < vc * qc (c x) + vt * qt (t x)) :
    ¬ (B < c x ∧ T < t x) ∧
      ((B < c x ∨ T < t x) → (B < c x ∧ t x ≤ T) ∨ (c x ≤ B ∧ T < t x)) := by
  have hnot : ¬ (B < c x ∧ T < t x) := by
    rintro ⟨hc, ht⟩
    have hle := dominates_score_le hqc hqt hvc hvt (le_trans hx₀.1 hc.le) (le_trans hx₀.2 ht.le)
    linarith
  refine ⟨hnot, fun hviol ↦ ?_⟩
  rcases hviol with hc | ht
  · rcases le_or_gt (t x) T with ht_le | ht_gt
    · exact Or.inl ⟨hc, ht_le⟩
    · exact absurd ⟨hc, ht_gt⟩ hnot
  · rcases le_or_gt (c x) B with hc_le | hc_gt
    · exact Or.inr ⟨hc_le, ht⟩
    · exact absurd ⟨hc_gt, ht⟩ hnot

/-- Widening a feasible set `S_orig ⊆ S_rel` ensures the relaxed optimum achieves at least the
score of any originally feasible design. -/
theorem isMaxOn_relaxed_ge_original {X : Type*} {score : X → ℝ} {S_orig S_rel : Set X}
    {x_rel x_orig : X} (hsub : S_orig ⊆ S_rel) (hmax : IsMaxOn score S_rel x_rel)
    (hx_orig : x_orig ∈ S_orig) :
    score x_orig ≤ score x_rel :=
  hmax (hsub hx_orig)

/-- Widening Approach 2 upper limits `L ≤ U` yields a superset of feasible designs whose optimum
scores at least as high as any design feasible under `L`. -/
theorem approach2_isMaxOn_relaxed_ge_original {X ι : Type*} [Fintype ι] {g : X → ℝ} {gmin : ℝ}
    {y : X → ι → ℝ} {L U : ι → ℝ} {v : ι → ℝ} {q : ι → ℝ → ℝ} {x_rel x_orig : X}
    (hLU : ∀ i, L i ≤ U i)
    (hmax : IsMaxOn (approach2Obj v q y) (approach2Feasible g gmin y U) x_rel)
    (hx_orig : x_orig ∈ approach2Feasible g gmin y L) :
    approach2Obj v q y x_orig ≤ approach2Obj v q y x_rel := by
  refine isMaxOn_relaxed_ge_original (fun x hx ↦ ?_) hmax hx_orig
  rw [mem_approach2Feasible_iff] at hx ⊢
  exact ⟨hx.1, fun i ↦ le_trans (hx.2 i) (hLU i)⟩

/-- Five named design alternatives from the non-stalemate opportunity case study. -/
inductive OpportunityDesign : Type
  | G
  | H
  | F
  | J
  | K
  deriving DecidableEq

/-- Criterion preference score `(costPref, timePref)` reported in the opportunity study. -/
def opportunityCriterionPref : OpportunityDesign → Fin 2 → ℝ
  | .G, 0 => 58.0
  | .G, 1 => 54.8
  | .H, 0 => 43.0
  | .H, 1 => 67.0
  | .F, 0 => 48.9
  | .F, 1 => 46.1
  | .J, 0 => 94.8
  | .J, 1 => 22.1
  | .K, 0 => 11.4
  | .K, 1 => 89.3

/-- Weighted `(0.6, 0.4)` aggregate score of each named opportunity-study alternative. -/
def opportunityScore (d : OpportunityDesign) : ℝ :=
  Multiobjective.weightedObj ![0.6, 0.4] opportunityCriterionPref d

/-- Evaluation lemma for `opportunityScore`. -/
theorem opportunityScore_apply (d : OpportunityDesign) :
    opportunityScore d =
      0.6 * opportunityCriterionPref d 0 + 0.4 * opportunityCriterionPref d 1 := by
  simp only [opportunityScore, Multiobjective.weightedObj_fin_two]
  rfl

/-- Concrete non-stalemate opportunity verification: under weights `(0.6, 0.4)`, relaxed time
alternative `J` strictly outscores the original optimum `G`, while relaxed budget alternative `K`
scores strictly lower than `G` (and `G` strictly outscores `H` and `F`). -/
theorem opportunity_case_study_scores :
    opportunityScore .G < opportunityScore .J ∧
      opportunityScore .K < opportunityScore .G ∧
      opportunityScore .H < opportunityScore .G ∧
      opportunityScore .F < opportunityScore .G := by
  simp only [opportunityScore_apply, opportunityCriterionPref]
  norm_num

/-- Concrete relaxation check for the opportunity study: `G` (`92` k€, `8.8` days) satisfies both
original limits `(110, 10)`, `J` (`55` k€, `11.0` days) requires `1.0` day of time relaxation,
and `K` (`128` k€) requires `18.0` k€ of budget relaxation. -/
theorem opportunity_case_study_relaxations :
    (92 : ℝ) ≤ 110 ∧ (8.8 : ℝ) ≤ 10 ∧
      ((55 : ℝ) ≤ 110 ∧ (10 : ℝ) < 11.0 ∧ requiredRelaxation 10 11.0 = 1.0) ∧
      requiredRelaxation 110 128 = 18.0 := by
  simp only [requiredRelaxation_apply]
  norm_num

end OpportunityAnalysis

end Papers.arxiv_2611_12503
