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
public import PaperLib.Order.Extension.PreferenceContour
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Feasibility Guidance for Hard Constraints

Formalization of hard-constraint feasibility guidance, scaled violation, infeasible search scoring,
and the modified constraint-dominance relation under standard Lean axioms.

## Main results

- `Papers.«arxiv-2611.12503».scaledViolation_nonneg`,
  `Papers.«arxiv-2611.12503».scaledViolation_eq_zero_of_feasible`: nonnegativity and vanishing of
  the scaled hard-constraint violation on feasible designs.
- `Papers.«arxiv-2611.12503».scaledViolation_zero_not_feasible_counterexample`: counterexample
  showing that `α j ≥ 0` alone does not yield `v(x) = 0 → ∀ j, h x j ≤ 0`.
- `Papers.«arxiv-2611.12503».scaledViolation_eq_zero_iff`,
  `Papers.«arxiv-2611.12503».scaledViolation_pos_iff`: sharp zero/positivity equivalences when
  all weights `α j` are strictly positive.
- `Papers.«arxiv-2611.12503».guidance_const_on_feasible`,
  `Papers.«arxiv-2611.12503».infeasibleSearchScore_mem_Icc`,
  `Papers.«arxiv-2611.12503».infeasibleSearchScore_mono`,
  `Papers.«arxiv-2611.12503».infeasibleSearchScore_smaller_violation_not_dominant`: bounds,
  monotonicity, and trade-off properties of the infeasible search score `Φ`.
- `Papers.«arxiv-2611.12503».feasible_dominates_infeasible`,
  `Papers.«arxiv-2611.12503».constraintDominance_feasible_iff`,
  `Papers.«arxiv-2611.12503».constraintDominance_infeasible_iff`,
  `Papers.«arxiv-2611.12503».constraintWeakPref_isPreferenceRel`,
  `Papers.«arxiv-2611.12503».constraintDominance_eq_strictPart`,
  `Papers.«arxiv-2611.12503».constraintDominance_isStrictWeakOrder`: order-theoretic structure
  and strict weak order property of modified constraint dominance.
- `Papers.«arxiv-2611.12503».constraintDominance_nonvacuity_witness`: concrete three-design
  intended-domain witness combining `scaledViolation`, `infeasibleSearchScore`, and
  `constraintDominance`.

## Source correspondence

- `main.tex` (`arXiv:2611.12503v1`), Section 4
  (`eq:scaled-total-violation`, `eq:infeasible-search-score`, `eq:constraint-dominance`).
-/

public section

namespace Papers.arxiv_2611_12503

section ScaledViolation

/-- Total scaled hard-constraint violation is always nonnegative when combination weights are
nonnegative. -/
theorem scaledViolation_nonneg {X ι : Type*} [Fintype ι] (h : X → ι → ℝ)
    (s α : ι → ℝ) (hα : ∀ j, 0 ≤ α j) (x : X) :
    0 ≤ scaledViolation h s α x := by
  rw [scaledViolation_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hα j) (le_max_left 0 (h x j / s j))

/-- Every feasible design (`∀ j, h x j ≤ 0`) has zero scaled violation when scale factors are
positive. -/
theorem scaledViolation_eq_zero_of_feasible {X ι : Type*} [Fintype ι] (h : X → ι → ℝ)
    (s α : ι → ℝ) (hs : ∀ j, 0 < s j) {x : X} (hx : ∀ j, h x j ≤ 0) :
    scaledViolation h s α x = 0 := by
  rw [scaledViolation_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hdiv : h x j / s j ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hx j) (hs j).le
  rw [max_eq_left hdiv, mul_zero]

/-- Counterexample showing that nonnegative normalized weights (`α j ≥ 0`, `∑ j, α j = 1`) do
not guarantee that zero scaled violation implies feasibility: an infeasible constraint weighted by
`α 1 = 0` contributes nothing to `scaledViolation`. -/
theorem scaledViolation_zero_not_feasible_counterexample :
    let s : Fin 2 → ℝ := ![1, 1]
    let α : Fin 2 → ℝ := ![1, 0]
    let h : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![-1, 1]
    (∀ j, 0 < s j) ∧ (∀ j, 0 ≤ α j) ∧ (∑ j, α j = 1) ∧
      scaledViolation h s α 0 = 0 ∧ ¬ (∀ j, h 0 j ≤ 0) ∧ 0 < h 0 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · intro j
    fin_cases j <;> norm_num
  · simp [Fin.sum_univ_two]
  · simp [scaledViolation_apply, Fin.sum_univ_two]
  · intro hfeas
    have h1 := hfeas 1
    norm_num at h1
  · norm_num

/-- When every scale factor and every weight is strictly positive, scaled violation vanishes if
and only if all hard constraints are satisfied. -/
theorem scaledViolation_eq_zero_iff {X ι : Type*} [Fintype ι] (h : X → ι → ℝ)
    (s α : ι → ℝ) (hs : ∀ j, 0 < s j) (hα : ∀ j, 0 < α j) (x : X) :
    scaledViolation h s α x = 0 ↔ ∀ j, h x j ≤ 0 := by
  rw [scaledViolation_apply,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hα j).le (le_max_left _ _))]
  constructor
  · intro hsum j
    have hterm : α j * max 0 (h x j / s j) = 0 := hsum j (Finset.mem_univ j)
    have hmax : max 0 (h x j / s j) = 0 := (mul_eq_zero.mp hterm).resolve_left (hα j).ne'
    have hdiv : h x j / s j ≤ 0 := max_eq_left_iff.mp hmax
    simpa using (div_le_iff₀ (hs j)).mp hdiv
  · intro hx j _
    have hdiv : h x j / s j ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hx j) (hs j).le
    rw [max_eq_left hdiv, mul_zero]

/-- When every scale factor and every weight is strictly positive, scaled violation is strictly
positive if and only if at least one hard constraint is violated. -/
theorem scaledViolation_pos_iff {X ι : Type*} [Fintype ι] (h : X → ι → ℝ)
    (s α : ι → ℝ) (hs : ∀ j, 0 < s j) (hα : ∀ j, 0 < α j) (x : X) :
    0 < scaledViolation h s α x ↔ ∃ j, 0 < h x j := by
  have hnonneg : 0 ≤ scaledViolation h s α x :=
    scaledViolation_nonneg h s α (fun j ↦ (hα j).le) x
  rw [lt_iff_le_and_ne, and_iff_right hnonneg, ne_comm, ne_eq,
    scaledViolation_eq_zero_iff h s α hs hα x, not_forall]
  simp only [not_le]

end ScaledViolation

section FeasibilityGuidanceScore

/-- Under any guidance function `pv` satisfying `pv 0 = 100`, every feasible design receives the
constant guidance score `100`. -/
theorem guidance_const_on_feasible {X ι : Type*} [Fintype ι] (pv : ℝ → ℝ) (hpv : pv 0 = 100)
    (h : X → ι → ℝ) (s α : ι → ℝ) (hs : ∀ j, 0 < s j) {x : X}
    (hx : ∀ j, h x j ≤ 0) :
    pv (scaledViolation h s α x) = 100 := by
  rw [scaledViolation_eq_zero_of_feasible h s α hs hx, hpv]

/-- If `0 < w_v ≤ 1` and both `Ztilde x` and `pv (v x)` lie in `[0, 100]`, then the infeasible
search score `Φ(x)` also lies in `[0, 100]`. -/
theorem infeasibleSearchScore_mem_Icc {X : Type*} {w_v : ℝ} (hw0 : 0 < w_v) (hw1 : w_v ≤ 1)
    (Ztilde : X → ℝ) (pv : ℝ → ℝ) (v : X → ℝ) {x : X}
    (hZ : Ztilde x ∈ Set.Icc 0 100) (hpv : pv (v x) ∈ Set.Icc 0 100) :
    infeasibleSearchScore w_v Ztilde pv v x ∈ Set.Icc 0 100 := by
  rw [infeasibleSearchScore_apply]
  have hw0' : 0 ≤ w_v := hw0.le
  have hw1' : 0 ≤ 1 - w_v := sub_nonneg.mpr hw1
  constructor <;> nlinarith [hZ.1, hZ.2, hpv.1, hpv.2]

/-- Monotonicity of the infeasible search score: smaller violation (`v x ≤ v y`) and higher
rescaled performance (`Ztilde y ≤ Ztilde x`) yield a higher or equal search score when `pv` is
antitone on `[0, ∞)` and `0 < w_v ≤ 1`. -/
theorem infeasibleSearchScore_mono {X : Type*} {w_v : ℝ} (hw0 : 0 < w_v) (hw1 : w_v ≤ 1)
    (Ztilde : X → ℝ) {pv : ℝ → ℝ} (hpv : AntitoneOn pv (Set.Ici 0)) (v : X → ℝ)
    {x y : X} (hvx : 0 ≤ v x) (hvxy : v x ≤ v y) (hZ : Ztilde y ≤ Ztilde x) :
    infeasibleSearchScore w_v Ztilde pv v y ≤ infeasibleSearchScore w_v Ztilde pv v x := by
  rw [infeasibleSearchScore_apply, infeasibleSearchScore_apply]
  have hvy : 0 ≤ v y := le_trans hvx hvxy
  have hpv_le : pv (v y) ≤ pv (v x) := hpv hvx hvy hvxy
  have hw0' : 0 ≤ w_v := hw0.le
  have hw1' : 0 ≤ 1 - w_v := sub_nonneg.mpr hw1
  nlinarith

/-- For any guidance weight `w_v ∈ (0, 1)`, a smaller scaled violation does not necessarily yield
a higher infeasible search score, because a sufficiently larger rescaled preference score
`Ztilde` can compensate for a larger violation. -/
theorem infeasibleSearchScore_smaller_violation_not_dominant {w_v : ℝ} (hw0 : 0 < w_v)
    (hw1 : w_v < 1) :
    ∃ (Ztilde : Fin 2 → ℝ) (pv : ℝ → ℝ) (v : Fin 2 → ℝ) (x y : Fin 2),
      (∀ u, Ztilde u ∈ Set.Icc 0 100) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), pv t ∈ Set.Icc 0 100) ∧
      pv 0 = 100 ∧
      AntitoneOn pv (Set.Ici 0) ∧
      0 ≤ v x ∧ v x < v y ∧
      infeasibleSearchScore w_v Ztilde pv v x <
        infeasibleSearchScore w_v Ztilde pv v y := by
  let c : ℝ := (1 - w_v) / 2
  have hc_pos : 0 < c := by
    dsimp only [c]
    linarith
  let Ztilde : Fin 2 → ℝ := ![0, 100]
  let pv : ℝ → ℝ := fun t ↦ 100 / (1 + c * t)
  let v : Fin 2 → ℝ := ![0, 1]
  refine ⟨Ztilde, pv, v, 0, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    fin_cases u <;> simp [Ztilde]
  · intro t ht
    have ht0 : 0 ≤ t := ht
    have hden : 1 ≤ 1 + c * t := by nlinarith
    have hden_pos : 0 < 1 + c * t := by linarith
    refine ⟨div_nonneg (by norm_num) hden_pos.le, ?_⟩
    exact (div_le_iff₀ hden_pos).mpr (by nlinarith)
  · simp [pv]
  · intro a ha b hb hab
    have hda : 0 < 1 + c * a := by
      have : 0 ≤ a := ha
      nlinarith
    have hdb : 0 < 1 + c * b := by
      have : 0 ≤ b := hb
      nlinarith
    have hden_le : 1 + c * a ≤ 1 + c * b := by nlinarith
    exact div_le_div_of_nonneg_left (by norm_num) hda hden_le
  · simp [v]
  · simp [v]
  · rw [infeasibleSearchScore_apply, infeasibleSearchScore_apply]
    simp only [Ztilde, pv, v, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
      mul_one, zero_add]
    have h1c : 0 < 1 + c := by linarith
    have hdiff :
        w_v * (100 - 100 / (1 + c)) = 100 * (w_v * c / (1 + c)) := by
      field_simp
      ring
    have hc_lt : c < 1 - w_v := by
      dsimp only [c]
      linarith
    have hbound : w_v * c / (1 + c) < 1 - w_v := by
      rw [div_lt_iff₀ h1c]
      have hwc : w_v * c < c := by nlinarith
      have hmul : (1 - w_v) * (1 + c) = (1 - w_v) + (1 - w_v) * c := by ring
      have hpos : 0 < (1 - w_v) * c := mul_pos (by linarith) hc_pos
      linarith
    nlinarith

end FeasibilityGuidanceScore

section ConstraintDominance

/-- Every feasible design strictly dominates every infeasible design, and no infeasible design
dominates a feasible design. -/
theorem feasible_dominates_infeasible {X : Type*} {Sf : Set X} {Z Φ : X → ℝ} {x y : X}
    (hx : x ∈ Sf) (hy : y ∉ Sf) :
    constraintDominance Sf Z Φ x y ∧ ¬ constraintDominance Sf Z Φ y x := by
  rw [constraintDominance_iff, constraintDominance_iff]
  refine ⟨Or.inl ⟨hx, hy⟩, ?_⟩
  rintro (⟨hyS, _⟩ | ⟨hyS, _⟩ | ⟨_, hxS, _⟩)
  · exact hy hyS
  · exact hy hyS
  · exact hxS hx

/-- Between two feasible designs, modified constraint dominance reduces strictly to comparison
of the original preference score `Z`, independent of `Φ`. -/
theorem constraintDominance_feasible_iff {X : Type*} {Sf : Set X} {Z Φ : X → ℝ} {x y : X}
    (hx : x ∈ Sf) (hy : y ∈ Sf) :
    constraintDominance Sf Z Φ x y ↔ Z y < Z x := by
  rw [constraintDominance_iff]
  constructor
  · rintro (⟨_, hyN⟩ | ⟨_, _, hZ⟩ | ⟨hxN, _⟩)
    · exact absurd hy hyN
    · exact hZ
    · exact absurd hx hxN
  · intro hZ
    exact Or.inr (Or.inl ⟨hx, hy, hZ⟩)

/-- Between two infeasible designs, modified constraint dominance reduces strictly to comparison
of the infeasible search score `Φ`. -/
theorem constraintDominance_infeasible_iff {X : Type*} {Sf : Set X} {Z Φ : X → ℝ} {x y : X}
    (hx : x ∉ Sf) (hy : y ∉ Sf) :
    constraintDominance Sf Z Φ x y ↔ Φ y < Φ x := by
  rw [constraintDominance_iff]
  constructor
  · rintro (⟨hxS, _⟩ | ⟨hxS, _⟩ | ⟨_, _, hΦ⟩)
    · exact absurd hxS hx
    · exact absurd hxS hx
    · exact hΦ
  · intro hΦ
    exact Or.inr (Or.inr ⟨hx, hy, hΦ⟩)

/-- Modified constraint dominance is irreflexive. -/
theorem constraintDominance_irrefl {X : Type*} (Sf : Set X) (Z Φ : X → ℝ) (x : X) :
    ¬ constraintDominance Sf Z Φ x x := by
  rw [constraintDominance_iff]
  rintro (⟨hx, hxN⟩ | ⟨_, _, hZ⟩ | ⟨_, _, hΦ⟩)
  · exact hxN hx
  · exact lt_irrefl _ hZ
  · exact lt_irrefl _ hΦ

/-- Modified constraint dominance is asymmetric. -/
theorem constraintDominance_asymm {X : Type*} {Sf : Set X} {Z Φ : X → ℝ} {x y : X}
    (hxy : constraintDominance Sf Z Φ x y) :
    ¬ constraintDominance Sf Z Φ y x := by
  rw [constraintDominance_iff] at hxy ⊢
  rintro (⟨hyS, hxN⟩ | ⟨hyS, hxS, hZyx⟩ | ⟨hyN, hxN, hΦyx⟩)
  · rcases hxy with ⟨hxS, _⟩ | ⟨hxS, _⟩ | ⟨_, hyN, _⟩
    · exact hxN hxS
    · exact hxN hxS
    · exact hyN hyS
  · rcases hxy with ⟨_, hyN⟩ | ⟨_, _, hZxy⟩ | ⟨hxN, _⟩
    · exact hyN hyS
    · exact lt_asymm hZxy hZyx
    · exact hxN hxS
  · rcases hxy with ⟨hxS, _⟩ | ⟨hxS, _⟩ | ⟨_, _, hΦxy⟩
    · exact hxN hxS
    · exact hxN hxS
    · exact lt_asymm hΦxy hΦyx

/-- Modified constraint dominance is transitive. -/
theorem constraintDominance_trans {X : Type*} {Sf : Set X} {Z Φ : X → ℝ} {x y z : X}
    (hxy : constraintDominance Sf Z Φ x y) (hyz : constraintDominance Sf Z Φ y z) :
    constraintDominance Sf Z Φ x z := by
  rw [constraintDominance_iff] at hxy hyz ⊢
  rcases hxy with ⟨hxS, hyN⟩ | ⟨hxS, hyS, hZxy⟩ | ⟨hxN, hyN, hΦxy⟩
  · rcases hyz with ⟨hyS, _⟩ | ⟨hyS, _⟩ | ⟨_, hzN, _⟩
    · exact absurd hyS hyN
    · exact absurd hyS hyN
    · exact Or.inl ⟨hxS, hzN⟩
  · rcases hyz with ⟨_, hzN⟩ | ⟨_, hzS, hZyz⟩ | ⟨hyN, _⟩
    · exact Or.inl ⟨hxS, hzN⟩
    · exact Or.inr (Or.inl ⟨hxS, hzS, lt_trans hZyz hZxy⟩)
    · exact absurd hyS hyN
  · rcases hyz with ⟨hyS, _⟩ | ⟨hyS, _⟩ | ⟨_, hzN, hΦyz⟩
    · exact absurd hyS hyN
    · exact absurd hyS hyN
    · exact Or.inr (Or.inr ⟨hxN, hzN, lt_trans hΦyz hΦxy⟩)

/-- The weak preference companion `constraintWeakPref Sf Z Φ` is a complete and transitive
preference relation (`Order.IsPreferenceRel`). -/
theorem constraintWeakPref_isPreferenceRel {X : Type*} (Sf : Set X) (Z Φ : X → ℝ) :
    Order.IsPreferenceRel (constraintWeakPref Sf Z Φ) := by
  rw [Order.isPreferenceRel_iff]
  refine ⟨?_, ?_⟩
  · intro x y
    rw [constraintWeakPref_iff, constraintWeakPref_iff]
    by_cases h : constraintDominance Sf Z Φ y x
    · exact Or.inr (constraintDominance_asymm h)
    · exact Or.inl h
  · intro x y z hxy hyz
    rw [constraintWeakPref_iff] at hxy hyz ⊢
    intro hzx
    by_cases hx : x ∈ Sf <;> by_cases hy : y ∈ Sf <;> by_cases hz : z ∈ Sf
    · rw [constraintDominance_feasible_iff hz hx] at hzx
      rw [constraintDominance_feasible_iff hy hx] at hxy
      rw [constraintDominance_feasible_iff hz hy] at hyz
      linarith
    · rw [constraintDominance_iff] at hzx
      rcases hzx with ⟨hzS, _⟩ | ⟨hzS, _⟩ | ⟨_, hxN, _⟩
      · exact hz hzS
      · exact hz hzS
      · exact hxN hx
    · exact hyz (feasible_dominates_infeasible hz hy).1
    · rw [constraintDominance_iff] at hzx
      rcases hzx with ⟨hzS, _⟩ | ⟨hzS, _⟩ | ⟨_, hxN, _⟩
      · exact hz hzS
      · exact hz hzS
      · exact hxN hx
    · exact hxy (feasible_dominates_infeasible hy hx).1
    · exact hxy (feasible_dominates_infeasible hy hx).1
    · exact hyz (feasible_dominates_infeasible hz hy).1
    · rw [constraintDominance_infeasible_iff hz hx] at hzx
      rw [constraintDominance_infeasible_iff hy hx] at hxy
      rw [constraintDominance_infeasible_iff hz hy] at hyz
      linarith

/-- Modified constraint dominance equals the strict part `Order.StrictPart` of its weak
preference companion `constraintWeakPref`. -/
theorem constraintDominance_eq_strictPart {X : Type*} (Sf : Set X) (Z Φ : X → ℝ) :
    Order.StrictPart (constraintWeakPref Sf Z Φ) = constraintDominance Sf Z Φ := by
  funext x y
  apply propext
  rw [(constraintWeakPref_isPreferenceRel Sf Z Φ).strictPart_iff_not, constraintWeakPref_iff,
    not_not]

/-- Modified constraint dominance is a strict weak order (`IsStrictWeakOrder`). -/
theorem constraintDominance_isStrictWeakOrder {X : Type*} (Sf : Set X) (Z Φ : X → ℝ) :
    IsStrictWeakOrder X (constraintDominance Sf Z Φ) := by
  rw [← constraintDominance_eq_strictPart Sf Z Φ]
  exact (constraintWeakPref_isPreferenceRel Sf Z Φ).isStrictWeakOrder_strictPart

/-- Concrete intended-domain witness with three designs (`d₀`, `d₁` feasible with
`Z d₁ < Z d₀`, and `d₂` infeasible with high `Z` and high `Φ`) combining `scaledViolation`,
`infeasibleSearchScore`, and `constraintDominance` (`d₀ ≻ d₁ ≻ d₂`, `d₀ ≻ d₂`, and
`¬ (d₂ ≻ d₁)`). -/
theorem constraintDominance_nonvacuity_witness :
    let h : Fin 3 → Fin 2 → ℝ := ![ ![-2, -1], ![-1, -1], ![1, -1] ]
    let s : Fin 2 → ℝ := ![1, 1]
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let Sf : Set (Fin 3) := {d | ∀ j, h d j ≤ 0}
    let Z : Fin 3 → ℝ := ![80, 60, 95]
    let pv : ℝ → ℝ := fun t ↦ 100 / (1 + t)
    let Φ : Fin 3 → ℝ := infeasibleSearchScore (1 / 2) Z pv (scaledViolation h s α)
    (0 ∈ Sf) ∧ (1 ∈ Sf) ∧ (2 ∉ Sf) ∧
      scaledViolation h s α 0 = 0 ∧ scaledViolation h s α 1 = 0 ∧
      0 < scaledViolation h s α 2 ∧ Φ 1 < Φ 2 ∧
      constraintDominance Sf Z Φ 0 1 ∧
      constraintDominance Sf Z Φ 1 2 ∧
      constraintDominance Sf Z Φ 0 2 ∧
      ¬ constraintDominance Sf Z Φ 2 1 := by
  dsimp only
  have hs : ∀ j : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) j := by
    intro j; fin_cases j <;> norm_num
  have h0_feas : (0 : Fin 3) ∈ {d : Fin 3 | ∀ j, (![ ![-2, -1], ![-1, -1], ![1, -1] ] :
      Fin 3 → Fin 2 → ℝ) d j ≤ 0} := by
    intro j; fin_cases j <;> norm_num
  have h1_feas : (1 : Fin 3) ∈ {d : Fin 3 | ∀ j, (![ ![-2, -1], ![-1, -1], ![1, -1] ] :
      Fin 3 → Fin 2 → ℝ) d j ≤ 0} := by
    intro j; fin_cases j <;> norm_num
  have h2_infeas : (2 : Fin 3) ∉ {d : Fin 3 | ∀ j, (![ ![-2, -1], ![-1, -1], ![1, -1] ] :
      Fin 3 → Fin 2 → ℝ) d j ≤ 0} := by
    intro hmem
    have := hmem 0
    norm_num at this
  have hv0 : scaledViolation (![ ![-2, -1], ![-1, -1], ![1, -1] ] : Fin 3 → Fin 2 → ℝ)
      ![1, 1] ![1 / 2, 1 / 2] 0 = 0 :=
    scaledViolation_eq_zero_of_feasible _ _ _ hs h0_feas
  have hv1 : scaledViolation (![ ![-2, -1], ![-1, -1], ![1, -1] ] : Fin 3 → Fin 2 → ℝ)
      ![1, 1] ![1 / 2, 1 / 2] 1 = 0 :=
    scaledViolation_eq_zero_of_feasible _ _ _ hs h1_feas
  have hv2_val : scaledViolation (![ ![-2, -1], ![-1, -1], ![1, -1] ] : Fin 3 → Fin 2 → ℝ)
      ![1, 1] ![1 / 2, 1 / 2] 2 = 1 / 2 := by
    simp [scaledViolation_apply, Fin.sum_univ_two]
  have hv2_pos : 0 < scaledViolation (![ ![-2, -1], ![-1, -1], ![1, -1] ] : Fin 3 → Fin 2 → ℝ)
      ![1, 1] ![1 / 2, 1 / 2] 2 := by
    linarith
  have hΦ12 : infeasibleSearchScore (1 / 2) ![80, 60, 95] (fun t ↦ 100 / (1 + t))
      (scaledViolation (![ ![-2, -1], ![-1, -1], ![1, -1] ] : Fin 3 → Fin 2 → ℝ)
        ![1, 1] ![1 / 2, 1 / 2]) 1 <
      infeasibleSearchScore (1 / 2) ![80, 60, 95] (fun t ↦ 100 / (1 + t))
      (scaledViolation (![ ![-2, -1], ![-1, -1], ![1, -1] ] : Fin 3 → Fin 2 → ℝ)
        ![1, 1] ![1 / 2, 1 / 2]) 2 := by
    rw [infeasibleSearchScore_apply, infeasibleSearchScore_apply, hv1, hv2_val]
    norm_num
  refine ⟨h0_feas, h1_feas, h2_infeas, hv0, hv1, hv2_pos, hΦ12, ?_, ?_, ?_, ?_⟩
  · rw [constraintDominance_feasible_iff h0_feas h1_feas]
    norm_num
  · exact (feasible_dominates_infeasible h1_feas h2_infeas).1
  · exact (feasible_dominates_infeasible h0_feas h2_infeas).1
  · exact (feasible_dominates_infeasible h1_feas h2_infeas).2

end ConstraintDominance

end Papers.arxiv_2611_12503
