module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Adhikary, Md Abu Talhamainuddin
   Ansary, "One-parameter Filled Function Method for Non-convex Multi-objective Optimization
   Problems", arXiv:2603.29338, https://arxiv.org/abs/2603.29338. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_29338.FilledFunction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Condition (F3) Existence near Strict Local Efficient Solutions and Counterexamples

This module formalizes Section 3, Theorem 3.4 (`\label{theorem_f3}`) and Remark 3.4 of Bikram
Adhikary and Md Abu Talhamainuddin Ansary, *"One-parameter Filled Function Method for Non-convex
Multi-objective Optimization Problems"* (`arXiv:2603.29338`, `3rd_paper_OMAS.tex`, lines
848–958), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Strict local efficiency**: `IsStrictlyLocallyEfficient` and its API connecting it to
  `Multiobjective.IsLocallyEfficient` and `Multiobjective.IsLocallyWeaklyEfficient`.
- **Sharp repaired Theorem 3.4**: `filledFunc_exists_localWeaklyEfficient_near_strict` proves
  that near any interior strict local Pareto-efficient solution `yStar2` strictly improving on
  `yStar` by at least `τ ≥ 0` in a proper normed group `[ProperSpace E]`, for every sufficiently
  small `ε > 0` and sufficiently small `μ > 0`, `filledFunc Φ yStar μ` admits a *local* weak
  efficient solution `y' ∈ Metric.ball yStar2 ε ⊆ Ω` with `∀ j, Φ y' j < Φ yStar j - τ`;
  `filledFunc_satisfies_F3_of_frontSeparation` specializes this to `IsFrontSeparation`.
- **Remark 3.4**: `isWeaklyEfficient_of_no_strict_dominator` and
  `isWeaklyEfficient_of_strictImproveRegion_eq_empty`.
- **Counterexamples to unmodified Theorem 3.4**: `counterexample_theorem_f3_not_global`
  (global vs. local weak efficiency obstruction even at a strict local ideal minimizer) and
  `counterexample_theorem_f3_not_local` (local weak efficiency vs. strict local efficiency
  obstruction on a 5-piece $C^1$ bi-objective problem satisfying all standing assumptions).

## Main declarations

- `IsStrictlyLocallyEfficient`, `isStrictlyLocallyEfficient_def`,
  `isStrictlyLocallyEfficient_iff`, `IsStrictlyLocallyEfficient.mem`,
  `IsStrictlyLocallyEfficient.isLocallyEfficient`,
  `IsStrictlyLocallyEfficient.isLocallyWeaklyEfficient`,
  `isStrictlyLocallyEfficient_of_strictLocalIdeal`.
- `filledFunc_exists_localWeaklyEfficient_near_strict`,
  `filledFunc_satisfies_F3_of_frontSeparation`.
- `isWeaklyEfficient_of_no_strict_dominator`,
  `isWeaklyEfficient_of_strictImproveRegion_eq_empty`.
- `hermiteStep`, `globalCounterexampleObj`, `localCounterexampleObj`,
  `counterexample_theorem_f3_not_global`, `counterexample_theorem_f3_not_local`.

## Source correspondence

Anchored to `3rd_paper_OMAS.tex`, lines 848–958:

- Lines 848–947 (`\label{theorem_f3}`): `IsStrictlyLocallyEfficient`,
  `filledFunc_exists_localWeaklyEfficient_near_strict`,
  `filledFunc_satisfies_F3_of_frontSeparation`, `counterexample_theorem_f3_not_global`,
  `counterexample_theorem_f3_not_local`.
- Lines 953–958 (Remark 3.4): `isWeaklyEfficient_of_no_strict_dominator`,
  `isWeaklyEfficient_of_strictImproveRegion_eq_empty`.

Two statement discrepancies in Theorem 3.4 (lines 848–947 of `3rd_paper_OMAS.tex`,
`arXiv:2603.29338v1`) are illustrated by `counterexample_theorem_f3_not_global` and
`counterexample_theorem_f3_not_local`:
1. The statement asserts *global* weak efficiency of `y'` over `Ω`, whereas the proof compares `y'`
   only on an internal neighborhood; a distant deeper minimum prevents global weak efficiency for
   every `μ > 0`.
2. Weakening the conclusion to *local* weak efficiency also requires strengthening local weak
   efficiency of `yStar2` to strict local efficiency, as shown by
   `counterexample_theorem_f3_not_local`.
-/

public section

namespace Papers.arxiv_2603_29338

open Filter Function Multiobjective Topology
open scoped RealInnerProductSpace

/-! ### Strict local Pareto efficiency -/

section StrictLocalEfficiency

/-- `yStar` is a strict local Pareto efficient solution of `(Ω, Φ)` if `yStar ∈ Ω` and there
exists `r > 0` such that every feasible `y ∈ Ω ∩ Metric.ball yStar r` with `y ≠ yStar` strictly
worsens at least one objective coordinate (`Φ yStar j < Φ y j`). -/
def IsStrictlyLocallyEfficient {U : Type*} [PseudoMetricSpace U] {m : ℕ} (Ω : Set U)
    (Φ : U → Fin m → ℝ) (yStar : U) : Prop :=
  yStar ∈ Ω ∧ ∃ r > 0, ∀ y ∈ Ω ∩ Metric.ball yStar r, y ≠ yStar → ∃ j, Φ yStar j < Φ y j

/-- Definitional equality for `IsStrictlyLocallyEfficient`. -/
theorem isStrictlyLocallyEfficient_def {U : Type*} [PseudoMetricSpace U] {m : ℕ} (Ω : Set U)
    (Φ : U → Fin m → ℝ) (yStar : U) :
    IsStrictlyLocallyEfficient Ω Φ yStar =
      (yStar ∈ Ω ∧ ∃ r > 0,
        ∀ y ∈ Ω ∩ Metric.ball yStar r, y ≠ yStar → ∃ j, Φ yStar j < Φ y j) := by
  rfl

/-- Logical characterization of `IsStrictlyLocallyEfficient`. -/
@[simp, grind =]
theorem isStrictlyLocallyEfficient_iff {U : Type*} [PseudoMetricSpace U] {m : ℕ} {Ω : Set U}
    {Φ : U → Fin m → ℝ} {yStar : U} :
    IsStrictlyLocallyEfficient Ω Φ yStar ↔
      yStar ∈ Ω ∧ ∃ r > 0,
        ∀ y ∈ Ω ∩ Metric.ball yStar r, y ≠ yStar → ∃ j, Φ yStar j < Φ y j := by
  rfl

/-- Feasibility projection for `IsStrictlyLocallyEfficient`. -/
theorem IsStrictlyLocallyEfficient.mem {U : Type*} [PseudoMetricSpace U] {m : ℕ} {Ω : Set U}
    {Φ : U → Fin m → ℝ} {yStar : U} (h : IsStrictlyLocallyEfficient Ω Φ yStar) :
    yStar ∈ Ω := by
  exact h.1

/-- Every strictly locally Pareto efficient solution is locally Pareto efficient. -/
theorem IsStrictlyLocallyEfficient.isLocallyEfficient {U : Type*} [PseudoMetricSpace U] {m : ℕ}
    {Ω : Set U} {Φ : U → Fin m → ℝ} {yStar : U} (h : IsStrictlyLocallyEfficient Ω Φ yStar) :
    IsLocallyEfficient Ω Φ yStar := by
  obtain ⟨hyMem, r, hr, hball⟩ := isStrictlyLocallyEfficient_iff.mp h
  refine isLocallyEfficient_iff_exists_ball_pos.mpr ⟨hyMem, r, hr, ?_⟩
  refine isEfficient_iff_eq_of_le.mpr ⟨⟨hyMem, Metric.mem_ball_self hr⟩, fun y hy hle ↦ ?_⟩
  by_cases heq : y = yStar
  · subst heq; rfl
  · exfalso
    obtain ⟨j, hj⟩ := hball y hy heq
    exact not_lt_of_ge (hle j) hj

/-- For `0 < m`, every strictly locally Pareto efficient solution is locally weakly Pareto
efficient. -/
theorem IsStrictlyLocallyEfficient.isLocallyWeaklyEfficient {U : Type*} [PseudoMetricSpace U]
    {m : ℕ} (hm : 0 < m) {Ω : Set U} {Φ : U → Fin m → ℝ} {yStar : U}
    (h : IsStrictlyLocallyEfficient Ω Φ yStar) :
    IsLocallyWeaklyEfficient Ω Φ yStar := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact h.isLocallyEfficient.isLocallyWeaklyEfficient

/-- A strict local ideal minimizer is strictly locally Pareto efficient when `0 < m`. -/
theorem isStrictlyLocallyEfficient_of_strictLocalIdeal {U : Type*} [PseudoMetricSpace U] {m : ℕ}
    (hm : 0 < m) {Ω : Set U} {Φ : U → Fin m → ℝ} {yStar : U} (hyMem : yStar ∈ Ω)
    (h : ∃ r > 0, ∀ y ∈ Ω ∩ Metric.ball yStar r, y ≠ yStar → ∀ j, Φ yStar j < Φ y j) :
    IsStrictlyLocallyEfficient Ω Φ yStar := by
  obtain ⟨r, hr, hball⟩ := h
  exact isStrictlyLocallyEfficient_iff.mpr
    ⟨hyMem, r, hr, fun y hy hne ↦ ⟨⟨0, hm⟩, hball y hy hne ⟨0, hm⟩⟩⟩

end StrictLocalEfficiency

/-! ### Repaired Theorem 3.4 and Remark 3.4 -/

section RepairedTheoremF3

/-- Continuity of a nonempty finite pointwise `Finset.sup'` of real-valued continuous
functions. -/
private lemma continuous_finset_sup' {E ι : Type*} [TopologicalSpace E] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y ↦ s.sup' hs (fun i ↦ f i y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have hfun : (fun y ↦ (insert a t).sup' hs (fun i ↦ f i y)) =
          fun y ↦ max (f a y) (t.sup' ht (fun i ↦ f i y)) := by
        ext y
        exact Finset.sup'_insert ht (fun i ↦ f i y)
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      have hfun : (fun y ↦ (insert a (∅ : Finset ι)).sup' hs (fun i ↦ f i y)) = f a := by
        ext y
        simp
      rw [hfun]
      exact hf a (Finset.mem_insert_self a ∅)

/-- **Existence of a local weak efficient solution of the filled function near a strict local
Pareto-efficient point**: near any interior strict local Pareto-efficient point `yStar2` strictly
improving on `yStar` by at least `τ ≥ 0`, for every sufficiently small `ε > 0` and every
sufficiently small `μ > 0`, `filledFunc Φ yStar μ` admits a local weak efficient solution
`y' ∈ Metric.ball yStar2 ε ⊆ Ω` with `∀ j, Φ y' j < Φ yStar j - τ`. -/
theorem filledFunc_exists_localWeaklyEfficient_near_strict {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {m : ℕ} (hm : 0 < m) {Ω : Set E} {Φ : E → Fin m → ℝ} {yStar yStar2 : E}
    {τ : ℝ} (hcont : ∀ j, Continuous (fun y ↦ Φ y j)) (hy2Int : yStar2 ∈ interior Ω)
    (hstrict : IsStrictlyLocallyEfficient Ω Φ yStar2) (hτ_nn : 0 ≤ τ)
    (hlt : ∀ j, Φ yStar2 j < Φ yStar j - τ) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      Metric.ball yStar2 ε ⊆ Ω ∧
      (∀ y ∈ Metric.ball yStar2 ε, ∀ j, Φ y j < Φ yStar j - τ) ∧
      (∀ y ∈ Metric.ball yStar2 ε, ∀ j, Φ y j < Φ yStar j) ∧
      ∃ μ₀ > 0, ∀ μ ∈ Set.Ioo 0 μ₀,
        ∃ y' ∈ Metric.ball yStar2 ε,
          IsLocallyWeaklyEfficient Ω (filledFunc Φ yStar μ) y' ∧
          ∀ j, Φ y' j < Φ yStar j - τ := by
  classical
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy2Int)
  obtain ⟨_, r₂, hr₂, hr₂_strict⟩ := isStrictlyLocallyEfficient_iff.mp hstrict
  have hr₃_ex : ∀ j : Fin m, ∃ r > 0, ∀ y ∈ Metric.ball yStar2 r, Φ y j < Φ yStar j - τ := by
    intro j
    have hopen : IsOpen {y : E | Φ y j < Φ yStar j - τ} :=
      isOpen_lt (hcont j) continuous_const
    exact Metric.mem_nhds_iff.mp (hopen.mem_nhds (hlt j))
  choose r₃ hr₃_pos hr₃_lt using hr₃_ex
  let r₃Min : ℝ := Finset.univ.inf' huniv r₃
  have hr₃Min_pos : 0 < r₃Min := (Finset.lt_inf'_iff huniv).mpr fun j _ ↦ hr₃_pos j
  refine ⟨min r₁ (min r₂ r₃Min), lt_min hr₁ (lt_min hr₂ hr₃Min_pos), fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_r₁ : ε < r₁ := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε_r₂ : ε < r₂ := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hε_r₃ : ∀ j, ε < r₃ j := fun j ↦
    lt_of_lt_of_le hε.2 ((min_le_right _ _).trans ((min_le_right _ _).trans
      (Finset.inf'_le r₃ (Finset.mem_univ j))))
  have hball_sub_Ω : Metric.ball yStar2 ε ⊆ Ω :=
    (Metric.ball_subset_ball hε_r₁.le).trans hr₁_sub
  have hball_sub_r₂ : Metric.ball yStar2 ε ⊆ Metric.ball yStar2 r₂ :=
    Metric.ball_subset_ball hε_r₂.le
  have hball_lt_sub : ∀ y ∈ Metric.ball yStar2 ε, ∀ j, Φ y j < Φ yStar j - τ := fun y hy j ↦
    hr₃_lt j y (Metric.ball_subset_ball (hε_r₃ j).le hy)
  have hball_lt : ∀ y ∈ Metric.ball yStar2 ε, ∀ j, Φ y j < Φ yStar j := fun y hy j ↦
    lt_of_lt_of_le (hball_lt_sub y hy j) (by linarith)
  refine ⟨hball_sub_Ω, hball_lt_sub, hball_lt, ?_⟩
  let ρ : ℝ := ε / 2
  have hρ_pos : 0 < ρ := half_pos hε_pos
  have hcball_sub_ball : Metric.closedBall yStar2 ρ ⊆ Metric.ball yStar2 ε :=
    Metric.closedBall_subset_ball (half_lt_self hε_pos)
  let Δ : E → Fin m → ℝ := fun y j ↦
    (Φ yStar j - Φ yStar2 j) ^ 2 - (Φ yStar j - Φ y j) ^ 2
  let Ψ : E → ℝ := fun y ↦ Finset.univ.sup' huniv (fun j ↦ Δ y j)
  have hΨ_cont : Continuous Ψ :=
    continuous_finset_sup' Finset.univ huniv (fun j y ↦ Δ y j) fun j _ ↦
      continuous_const.sub ((continuous_const.sub (hcont j)).pow 2)
  have hΨ_pos : ∀ y ∈ Metric.sphere yStar2 ρ, 0 < Ψ y := by
    intro y hyS
    have hy_ball : y ∈ Metric.ball yStar2 ε :=
      hcball_sub_ball (Metric.sphere_subset_closedBall hyS)
    have hy_ne : y ≠ yStar2 := by
      intro heq
      rw [Metric.mem_sphere, heq, dist_self] at hyS
      exact hρ_pos.ne hyS
    obtain ⟨j₀, hj₀⟩ := hr₂_strict y ⟨hball_sub_Ω hy_ball, hball_sub_r₂ hy_ball⟩ hy_ne
    have hj₀_lt : Φ y j₀ < Φ yStar j₀ := hball_lt y hy_ball j₀
    have hdiff2 : Φ yStar j₀ - Φ y j₀ < Φ yStar j₀ - Φ yStar2 j₀ := by linarith
    have hsq : (Φ yStar j₀ - Φ y j₀) ^ 2 < (Φ yStar j₀ - Φ yStar2 j₀) ^ 2 :=
      sq_lt_sq' (by linarith) hdiff2
    exact lt_of_lt_of_le (sub_pos.mpr hsq) (Finset.le_sup' (fun j ↦ Δ y j) (Finset.mem_univ j₀))
  have hμ₀_ex : ∃ μ₀ > 0, ∀ μ ∈ Set.Ioo 0 μ₀, ∀ y ∈ Metric.sphere yStar2 ρ,
      0 < Finset.univ.sup' huniv
        (fun j ↦ filledFunc Φ yStar μ y j - filledFunc Φ yStar μ yStar2 j) := by
    by_cases hS : (Metric.sphere yStar2 ρ).Nonempty
    · obtain ⟨yₘ, hyₘ_mem, hyₘ_min⟩ :=
        (isCompact_sphere yStar2 ρ).exists_isMinOn hS hΨ_cont.continuousOn
      let α : ℝ := Ψ yₘ
      have hα_pos : 0 < α := hΨ_pos yₘ hyₘ_mem
      let d : E → ℝ := fun y ↦ |‖y - yStar‖ ^ 2 - ‖yStar2 - yStar‖ ^ 2|
      have hd_cont : Continuous d :=
        ((((continuous_id.sub continuous_const).norm.pow 2).sub continuous_const)).abs
      obtain ⟨yM, _, hyM_max⟩ :=
        (isCompact_sphere yStar2 ρ).exists_isMaxOn hS hd_cont.continuousOn
      let M : ℝ := d yM
      have hM_nn : 0 ≤ M := abs_nonneg _
      refine ⟨α / (M + 1), div_pos hα_pos (by linarith), fun μ hμ y hyS ↦ ?_⟩
      have hμ_pos : 0 < μ := hμ.1
      have hμ_lt : μ * M < α := by
        have hmul : μ * (M + 1) < α := (lt_div_iff₀ (by linarith : 0 < M + 1)).mp hμ.2
        nlinarith
      obtain ⟨j₀, _, hj₀_eq⟩ := Finset.exists_mem_eq_sup' huniv (fun j ↦ Δ y j)
      have hy_ball : y ∈ Metric.ball yStar2 ε :=
        hcball_sub_ball (Metric.sphere_subset_closedBall hyS)
      have hmul_eq : μ * (filledFunc Φ yStar μ y j₀ - filledFunc Φ yStar μ yStar2 j₀) =
          Δ y j₀ - μ * (‖y - yStar‖ ^ 2 - ‖yStar2 - yStar‖ ^ 2) := by
        rw [filledFunc_eq_of_lt (hball_lt y hy_ball j₀),
          filledFunc_eq_of_lt (hball_lt yStar2 (Metric.mem_ball_self hε_pos) j₀)]
        dsimp only [Δ]
        field_simp [hμ_pos.ne']
        ring
      have hbd : ‖y - yStar‖ ^ 2 - ‖yStar2 - yStar‖ ^ 2 ≤ M :=
        (le_abs_self _).trans (hyM_max hyS)
      have hα_le : α ≤ Δ y j₀ := hj₀_eq ▸ hyₘ_min hyS
      have hterm_pos : 0 < μ * (filledFunc Φ yStar μ y j₀ - filledFunc Φ yStar μ yStar2 j₀) := by
        rw [hmul_eq]; nlinarith
      exact lt_of_lt_of_le ((mul_pos_iff_of_pos_left hμ_pos).mp hterm_pos)
        (Finset.le_sup' (fun j ↦ filledFunc Φ yStar μ y j - filledFunc Φ yStar μ yStar2 j)
          (Finset.mem_univ j₀))
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      refine ⟨1, zero_lt_one, fun _ _ y hyS ↦ ?_⟩
      rw [hS] at hyS
      exact False.elim hyS
  obtain ⟨μ₀, hμ₀_pos, hS_pos⟩ := hμ₀_ex
  refine ⟨μ₀, hμ₀_pos, fun μ hμ ↦ ?_⟩
  let G : E → ℝ := fun y ↦ Finset.univ.sup' huniv
    (fun j ↦ filledFunc Φ yStar μ y j - filledFunc Φ yStar μ yStar2 j)
  have hG_cont : Continuous G :=
    continuous_finset_sup' Finset.univ huniv
      (fun j y ↦ filledFunc Φ yStar μ y j - filledFunc Φ yStar μ yStar2 j) fun j _ ↦
      (continuous_filledFunc_component (hcont j) yStar μ).sub continuous_const
  obtain ⟨y', hy'_cball, hy'_min⟩ := (isCompact_closedBall yStar2 ρ).exists_isMinOn
    ⟨yStar2, Metric.mem_closedBall_self hρ_pos.le⟩ hG_cont.continuousOn
  have hG_y' : G y' ≤ 0 := by
    have hG_y2 : G yStar2 = 0 := by
      dsimp only [G]; simp only [sub_self]; exact Finset.sup'_const huniv 0
    exact hG_y2 ▸ hy'_min (Metric.mem_closedBall_self hρ_pos.le)
  have hy'_not_S : y' ∉ Metric.sphere yStar2 ρ := fun hy'S ↦
    not_lt_of_ge hG_y' (hS_pos μ hμ y' hy'S)
  have hy'_ball : y' ∈ Metric.ball yStar2 ρ := by
    rw [Metric.mem_closedBall] at hy'_cball
    rw [Metric.mem_sphere] at hy'_not_S
    exact Metric.mem_ball.mpr (lt_of_le_of_ne hy'_cball hy'_not_S)
  have hy'_eps : y' ∈ Metric.ball yStar2 ε := hcball_sub_ball hy'_cball
  refine ⟨y', hy'_eps, ?_, hball_lt_sub y' hy'_eps⟩
  refine isLocallyWeaklyEfficient_iff.mpr ⟨hball_sub_Ω hy'_eps, Metric.ball yStar2 ρ,
    Metric.isOpen_ball.mem_nhds hy'_ball, isWeaklyEfficient_iff.mpr ⟨⟨hball_sub_Ω hy'_eps,
      hy'_ball⟩, fun y hy hdom ↦ ?_⟩⟩
  have hlt_j : ∀ j : Fin m, filledFunc Φ yStar μ y j - filledFunc Φ yStar μ yStar2 j < G y' :=
    fun j ↦ lt_of_lt_of_le (sub_lt_sub_right (hdom j) _)
      (Finset.le_sup' (fun k ↦ filledFunc Φ yStar μ y' k - filledFunc Φ yStar μ yStar2 k)
        (Finset.mem_univ j))
  exact not_lt_of_ge (hy'_min (Metric.ball_subset_closedBall hy.2))
    ((Finset.sup'_lt_iff huniv).mpr fun j _ ↦ hlt_j j)

/-- **Front-separation corollary for condition (F3)**: under `IsFrontSeparation Φ P τ`, if
`yStar ∈ P a`, `yStar2 ∈ P b ∩ strictImproveRegion Ω Φ yStar` (`a ≠ b`), and
`IsStrictlyLocallyEfficient Ω Φ yStar2`, then the full conclusion of
`filledFunc_exists_localWeaklyEfficient_near_strict` holds. -/
theorem filledFunc_satisfies_F3_of_frontSeparation {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {m K : ℕ} (hm : 0 < m) {Ω : Set E} {Φ : E → Fin m → ℝ} {P : Fin K → Set E}
    {τ : ℝ} {a b : Fin K} {yStar yStar2 : E} (hcont : ∀ j, Continuous (fun y ↦ Φ y j))
    (hsep : IsFrontSeparation Φ P τ) (hab : a ≠ b) (hy1 : yStar ∈ P a)
    (hy2 : yStar2 ∈ P b ∩ strictImproveRegion Ω Φ yStar)
    (hstrict : IsStrictlyLocallyEfficient Ω Φ yStar2) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      Metric.ball yStar2 ε ⊆ Ω ∧
      (∀ y ∈ Metric.ball yStar2 ε, ∀ j, Φ y j < Φ yStar j - τ) ∧
      (∀ y ∈ Metric.ball yStar2 ε, ∀ j, Φ y j < Φ yStar j) ∧
      ∃ μ₀ > 0, ∀ μ ∈ Set.Ioo 0 μ₀,
        ∃ y' ∈ Metric.ball yStar2 ε,
          IsLocallyWeaklyEfficient Ω (filledFunc Φ yStar μ) y' ∧
          ∀ j, Φ y' j < Φ yStar j - τ := by
  have hy2Reg := mem_strictImproveRegion_iff.mp hy2.2
  have hτ_pos : 0 < τ := (isFrontSeparation_iff.mp hsep).1
  have hlt : ∀ j, Φ yStar2 j < Φ yStar j - τ :=
    fun j ↦ hsep.lt_sub_of_lt hab hy1 hy2.1 (hy2Reg.2 j)
  exact filledFunc_exists_localWeaklyEfficient_near_strict hm hcont hy2Reg.1 hstrict hτ_pos.le hlt

/-- **Global weak efficiency from absence of strict dominators**: if `yStar ∈ Ω` admits no strictly
dominating feasible point in `Ω`, then `yStar` is already a global weak efficient solution of
`(Ω, Φ)`. -/
theorem isWeaklyEfficient_of_no_strict_dominator {U ι α : Type*} [LT α] {Ω : Set U}
    {Φ : U → ι → α} {yStar : U} (hy : yStar ∈ Ω)
    (hno : ¬ ∃ y ∈ Ω, ∀ j, Φ y j < Φ yStar j) :
    IsWeaklyEfficient Ω Φ yStar := by
  exact isWeaklyEfficient_iff.mpr ⟨hy, fun y hyΩ hdom ↦ hno ⟨y, hyΩ, fun j ↦ hdom j⟩⟩

/-- **Global weak efficiency from empty strict-improvement interior region**: if `yStar ∈ Ω`,
`strictImproveRegion Ω Φ yStar = ∅`, and no boundary point `y ∈ Ω \ interior Ω` strictly dominates
`yStar`, then `yStar` is a global weak efficient solution of `(Ω, Φ)`. -/
theorem isWeaklyEfficient_of_strictImproveRegion_eq_empty {U : Type*} [TopologicalSpace U] {m : ℕ}
    {Ω : Set U} {Φ : U → Fin m → ℝ} {yStar : U} (hy : yStar ∈ Ω)
    (hempty : strictImproveRegion Ω Φ yStar = ∅)
    (hbdr : ∀ y ∈ Ω \ interior Ω, ¬ ∀ j, Φ y j < Φ yStar j) :
    IsWeaklyEfficient Ω Φ yStar := by
  refine isWeaklyEfficient_of_no_strict_dominator hy ?_
  rintro ⟨y, hyΩ, hlt⟩
  by_cases hyInt : y ∈ interior Ω
  · have hmem : y ∈ strictImproveRegion Ω Φ yStar :=
      mem_strictImproveRegion_iff.mpr ⟨hyInt, hlt⟩
    rw [hempty] at hmem
    exact hmem
  · exact hbdr y ⟨hyΩ, hyInt⟩ hlt

end RepairedTheoremF3

/-! ### Compiling counterexamples for unmodified Theorem 3.4 -/

section ErrataCounterexamples

/-- Standard cubic Hermite step polynomial `h(t) = 3 t^2 - 2 t^3`. -/
def hermiteStep (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t ^ 3

/-- Definitional equality for `hermiteStep`. -/
theorem hermiteStep_def (t : ℝ) : hermiteStep t = 3 * t ^ 2 - 2 * t ^ 3 := by rfl

/-- Evaluation formula for `hermiteStep`. -/
@[simp, grind =]
theorem hermiteStep_apply (t : ℝ) : hermiteStep t = 3 * t ^ 2 - 2 * t ^ 3 := by rfl

private abbrev hermiteStepDeriv (t : ℝ) : ℝ := 6 * t * (1 - t)

private lemma hasDerivAt_hermiteStep (t : ℝ) :
    HasDerivAt hermiteStep (hermiteStepDeriv t) t := by
  have hfun : hermiteStep = fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3 := funext hermiteStep_apply
  rw [hfun]
  exact (((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)).congr_deriv
    (by dsimp only [hermiteStepDeriv]; ring)

/-- Gluing two globally differentiable functions with matching value and derivative at `c`. -/
private lemma hasDerivAt_ite_le (c : ℝ) {f f' g g' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hval : f c = g c) (hder : f' c = g' c) (x : ℝ) :
    HasDerivAt (fun t ↦ if t ≤ c then f t else g t) (if x ≤ c then f' x else g' x) x := by
  rcases lt_trichotomy x c with hlt | heq | hgt
  · have hEq : (fun t ↦ if t ≤ c then f t else g t) =ᶠ[𝓝 x] f := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact ite_eq_left_iff.mpr fun h ↦ absurd ht.le h
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    exact (hf x).congr_of_eventuallyEq hEq
  · subst heq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hL : HasDerivWithinAt (fun t ↦ if t ≤ x then f t else g t) (f' x) (Set.Iic x) x :=
      (hf x).hasDerivWithinAt.congr
        (fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp ht) h)
        (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)
    have hR : HasDerivWithinAt (fun t ↦ if t ≤ x then f t else g t) (f' x) (Set.Ici x) x := by
      rw [hder]
      refine (hg x).hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
      · by_cases htx : t ≤ x
        · have heq' : t = x := le_antisymm htx (Set.mem_Ici.mp ht)
          subst heq'; simp [hval]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h htx
      · simp [hval]
    have hU : HasDerivWithinAt (fun t ↦ if t ≤ x then f t else g t) (f' x)
        (Set.Iic x ∪ Set.Ici x) x := by
      rw [hasDerivWithinAt_iff_tendsto_slope] at hL hR ⊢
      rw [Set.union_sdiff_distrib, nhdsWithin_union]
      exact hL.sup hR
    rw [Set.Iic_union_Ici] at hU
    exact hasDerivWithinAt_univ.mp hU
  · have hEq : (fun t ↦ if t ≤ c then f t else g t) =ᶠ[𝓝 x] g := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    exact (hg x).congr_of_eventuallyEq hEq

/-- Continuity of glued derivatives matching at `c`. -/
private lemma continuous_ite_le (c : ℝ) {f' g' : ℝ → ℝ}
    (hf' : Continuous f') (hg' : Continuous g') (hder : f' c = g' c) :
    Continuous (fun t ↦ if t ≤ c then f' t else g' t) := by
  have hdef : (fun t ↦ if t ≤ c then f' t else g' t) =
      fun t ↦ if t ∈ Set.Iic c then f' t else g' t := by
    ext t; simp [Set.mem_Iic]
  rw [hdef]
  refine Continuous.if (fun t ht ↦ ?_) hf' hg'
  have hmem : t ∈ frontier (Set.Iic c) := ht
  rw [frontier_Iic] at hmem
  subst hmem
  exact hder

/-- Disproving local weak efficiency by moving right on `[a, b]` where all objectives strictly
decrease. -/
private lemma not_isLocallyWeaklyEfficient_of_strictAntiOn_right {m : ℕ}
    {Ω : Set ℝ} {Φ : ℝ → Fin m → ℝ} {a b y : ℝ} (hab_sub : Set.Icc a b ⊆ Ω)
    (hy_ge : a ≤ y) (hy_lt : y < b)
    (hdec : ∀ z ∈ Set.Icc a b, y < z → ∀ j, Φ z j < Φ y j) :
    ¬ IsLocallyWeaklyEfficient Ω Φ y := by
  intro hloc
  obtain ⟨_, r, hr, hball⟩ := isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hloc
  let z : ℝ := min b (y + r / 2)
  have hz_gt : y < z := lt_min hy_lt (by linarith)
  have hz_mem : z ∈ Set.Icc a b := ⟨le_trans hy_ge hz_gt.le, min_le_left _ _⟩
  have hz_ball : z ∈ Metric.ball y r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)]
    linarith [min_le_right b (y + r / 2)]
  obtain ⟨j, hj⟩ := (isWeaklyEfficient_iff_exists_le.mp hball).2 z ⟨hab_sub hz_mem, hz_ball⟩
  exact not_lt_of_ge hj (hdec z hz_mem hz_gt j)

/-- Disproving local weak efficiency by moving left on `[a, b]` where all objectives strictly
increase. -/
private lemma not_isLocallyWeaklyEfficient_of_strictMonoOn_left {m : ℕ}
    {Ω : Set ℝ} {Φ : ℝ → Fin m → ℝ} {a b y : ℝ} (hab_sub : Set.Icc a b ⊆ Ω)
    (hy_gt : a < y) (hy_le : y ≤ b)
    (hinc : ∀ z ∈ Set.Icc a b, z < y → ∀ j, Φ z j < Φ y j) :
    ¬ IsLocallyWeaklyEfficient Ω Φ y := by
  intro hloc
  obtain ⟨_, r, hr, hball⟩ := isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hloc
  let z : ℝ := max a (y - r / 2)
  have hz_lt : z < y := max_lt hy_gt (by linarith)
  have hz_mem : z ∈ Set.Icc a b := ⟨le_max_left _ _, le_trans hz_lt.le hy_le⟩
  have hz_ball : z ∈ Metric.ball y r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hz_lt)]
    linarith [le_max_right a (y - r / 2)]
  obtain ⟨j, hj⟩ := (isWeaklyEfficient_iff_exists_le.mp hball).2 z ⟨hab_sub hz_mem, hz_ball⟩
  exact not_lt_of_ge hj (hinc z hz_mem hz_lt j)

/-- Six-piece `C^1` scalar objective for `counterexample_theorem_f3_not_global`, with strict local
minima at `0` (value `0`), `1` (value `-1`), and `3` (global minimum value `-2`). -/
noncomputable def globalCounterexampleObj (y : ℝ) : ℝ :=
  if y ≤ 0 then y ^ 2
  else if y ≤ 1 / 2 then hermiteStep (2 * y)
  else if y ≤ 1 then 1 - 2 * hermiteStep (2 * y - 1)
  else if y ≤ 2 then -1 + 2 * hermiteStep (y - 1)
  else if y ≤ 3 then 1 - 3 * hermiteStep (y - 2)
  else -2 + (y - 3) ^ 2

/-- Definitional equality for `globalCounterexampleObj`. -/
theorem globalCounterexampleObj_def (y : ℝ) :
    globalCounterexampleObj y =
      if y ≤ 0 then y ^ 2
      else if y ≤ 1 / 2 then hermiteStep (2 * y)
      else if y ≤ 1 then 1 - 2 * hermiteStep (2 * y - 1)
      else if y ≤ 2 then -1 + 2 * hermiteStep (y - 1)
      else if y ≤ 3 then 1 - 3 * hermiteStep (y - 2)
      else -2 + (y - 3) ^ 2 := by
  rfl

/-- Evaluation formula for `globalCounterexampleObj`. -/
@[simp, grind =]
theorem globalCounterexampleObj_apply (y : ℝ) :
    globalCounterexampleObj y =
      if y ≤ 0 then y ^ 2
      else if y ≤ 1 / 2 then hermiteStep (2 * y)
      else if y ≤ 1 then 1 - 2 * hermiteStep (2 * y - 1)
      else if y ≤ 2 then -1 + 2 * hermiteStep (y - 1)
      else if y ≤ 3 then 1 - 3 * hermiteStep (y - 2)
      else -2 + (y - 3) ^ 2 := by
  rfl

private noncomputable def globalCounterexampleDeriv (y : ℝ) : ℝ :=
  if y ≤ 0 then 2 * y
  else if y ≤ 1 / 2 then 2 * hermiteStepDeriv (2 * y)
  else if y ≤ 1 then -4 * hermiteStepDeriv (2 * y - 1)
  else if y ≤ 2 then 2 * hermiteStepDeriv (y - 1)
  else if y ≤ 3 then -3 * hermiteStepDeriv (y - 2)
  else 2 * (y - 3)

private lemma hasDerivAt_globalCounterexampleObj (y : ℝ) :
    HasDerivAt globalCounterexampleObj (globalCounterexampleDeriv y) y := by
  have hp0 : ∀ x : ℝ, HasDerivAt (fun t ↦ t ^ 2) (2 * x) x := fun x ↦ by
    simpa using hasDerivAt_pow 2 x
  have hp1 : ∀ x : ℝ, HasDerivAt (fun t ↦ hermiteStep (2 * t))
      (2 * hermiteStepDeriv (2 * x)) x := fun x ↦ by
    have hin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have h1 := (hasDerivAt_hermiteStep (2 * x)).comp x hin
    exact h1.congr_deriv (by ring)
  have hp2 : ∀ x : ℝ, HasDerivAt (fun t ↦ 1 - 2 * hermiteStep (2 * t - 1))
      (-4 * hermiteStepDeriv (2 * x - 1)) x := fun x ↦ by
    have hin : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).sub_const 1
    have h1 := (hasDerivAt_hermiteStep (2 * x - 1)).comp x hin
    exact ((hasDerivAt_const x 1).sub (h1.const_mul 2)).congr_deriv (by ring)
  have hp3 : ∀ x : ℝ, HasDerivAt (fun t ↦ -1 + 2 * hermiteStep (t - 1))
      (2 * hermiteStepDeriv (x - 1)) x := fun x ↦ by
    have h1 := (hasDerivAt_hermiteStep (x - 1)).comp x ((hasDerivAt_id x).sub_const 1)
    exact ((hasDerivAt_const x (-1)).add (h1.const_mul 2)).congr_deriv (by ring)
  have hp4 : ∀ x : ℝ, HasDerivAt (fun t ↦ 1 - 3 * hermiteStep (t - 2))
      (-3 * hermiteStepDeriv (x - 2)) x := fun x ↦ by
    have h1 := (hasDerivAt_hermiteStep (x - 2)).comp x ((hasDerivAt_id x).sub_const 2)
    exact ((hasDerivAt_const x 1).sub (h1.const_mul 3)).congr_deriv (by ring)
  have hp5 : ∀ x : ℝ, HasDerivAt (fun t ↦ -2 + (t - 3) ^ 2) (2 * (x - 3)) x := fun x ↦ by
    have h1 := (hasDerivAt_pow 2 (x - 3)).comp x ((hasDerivAt_id x).sub_const 3)
    exact ((hasDerivAt_const x (-2)).add h1).congr_deriv (by ring)
  have hr4 := hasDerivAt_ite_le 3 hp4 hp5 (by norm_num [hermiteStep]) (by norm_num)
  have hr3 := hasDerivAt_ite_le 2 hp3 hr4 (by norm_num [hermiteStep]) (by norm_num)
  have hr2 := hasDerivAt_ite_le 1 hp2 hr3 (by norm_num [hermiteStep]) (by norm_num)
  have hr1 := hasDerivAt_ite_le (1 / 2) hp1 hr2 (by norm_num [hermiteStep]) (by norm_num)
  have hr0 := hasDerivAt_ite_le 0 hp0 hr1 (by norm_num [hermiteStep]) (by norm_num)
  have hfun : globalCounterexampleObj = fun t ↦
      if t ≤ 0 then t ^ 2
      else if t ≤ 1 / 2 then hermiteStep (2 * t)
      else if t ≤ 1 then 1 - 2 * hermiteStep (2 * t - 1)
      else if t ≤ 2 then -1 + 2 * hermiteStep (t - 1)
      else if t ≤ 3 then 1 - 3 * hermiteStep (t - 2)
      else -2 + (t - 3) ^ 2 := funext globalCounterexampleObj_apply
  rw [hfun]
  dsimp only [globalCounterexampleDeriv]
  exact hr0 y

private lemma contDiff_one_globalCounterexampleObj :
    ContDiff ℝ 1 globalCounterexampleObj := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_globalCounterexampleObj y).differentiableAt, ?_⟩
  have hfun : deriv globalCounterexampleObj = globalCounterexampleDeriv :=
    funext fun y ↦ (hasDerivAt_globalCounterexampleObj y).deriv
  rw [hfun]
  have hc0 : Continuous (fun y : ℝ ↦ 2 * y) := by fun_prop
  have hc1 : Continuous (fun y : ℝ ↦ 2 * hermiteStepDeriv (2 * y)) := by fun_prop
  have hc2 : Continuous (fun y : ℝ ↦ -4 * hermiteStepDeriv (2 * y - 1)) := by fun_prop
  have hc3 : Continuous (fun y : ℝ ↦ 2 * hermiteStepDeriv (y - 1)) := by fun_prop
  have hc4 : Continuous (fun y : ℝ ↦ -3 * hermiteStepDeriv (y - 2)) := by fun_prop
  have hc5 : Continuous (fun y : ℝ ↦ 2 * (y - 3)) := by fun_prop
  have h4 := continuous_ite_le 3 hc4 hc5 (by norm_num)
  have h3 := continuous_ite_le 2 hc3 h4 (by norm_num)
  have h2 := continuous_ite_le 1 hc2 h3 (by norm_num)
  have h1 := continuous_ite_le (1 / 2) hc1 h2 (by norm_num)
  exact continuous_ite_le 0 hc0 h1 (by norm_num)

private lemma globalCounterexampleObj_deriv_eq (y : ℝ) :
    deriv globalCounterexampleObj y = globalCounterexampleDeriv y :=
  (hasDerivAt_globalCounterexampleObj y).deriv

private lemma strictAntiOn_global_Iic_zero :
    StrictAntiOn globalCounterexampleObj (Set.Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 0)
    contDiff_one_globalCounterexampleObj.continuous.continuousOn fun y hy ↦ ?_
  rw [interior_Iic] at hy
  rw [globalCounterexampleObj_deriv_eq, globalCounterexampleDeriv,
    ite_eq_left_iff.mpr fun h ↦ absurd hy.le h]
  linarith [Set.mem_Iio.mp hy]

private lemma strictMonoOn_global_Icc_zero_half :
    StrictMonoOn globalCounterexampleObj (Set.Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    contDiff_one_globalCounterexampleObj.continuous.continuousOn fun y hy ↦ ?_
  rw [interior_Icc] at hy
  rw [globalCounterexampleObj_deriv_eq, globalCounterexampleDeriv]
  simp only [not_le.mpr hy.1, hy.2.le, ↓reduceIte]
  nlinarith [hy.1, hy.2]

private lemma strictAntiOn_global_Icc_half_one :
    StrictAntiOn globalCounterexampleObj (Set.Icc (1 / 2) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 2) 1)
    contDiff_one_globalCounterexampleObj.continuous.continuousOn fun y hy ↦ ?_
  rw [interior_Icc] at hy
  rw [globalCounterexampleObj_deriv_eq, globalCounterexampleDeriv]
  have h0 : ¬ y ≤ 0 := by linarith [hy.1]
  simp only [h0, not_le.mpr hy.1, hy.2.le, ↓reduceIte]
  nlinarith [hy.1, hy.2]

private lemma strictMonoOn_global_Icc_one_two :
    StrictMonoOn globalCounterexampleObj (Set.Icc 1 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 2)
    contDiff_one_globalCounterexampleObj.continuous.continuousOn fun y hy ↦ ?_
  rw [interior_Icc] at hy
  rw [globalCounterexampleObj_deriv_eq, globalCounterexampleDeriv]
  have h0 : ¬ y ≤ 0 := by linarith [hy.1]
  have h12 : ¬ y ≤ 1 / 2 := by linarith [hy.1]
  simp only [h0, h12, not_le.mpr hy.1, hy.2.le, ↓reduceIte]
  nlinarith [hy.1, hy.2]

private lemma strictAntiOn_global_Icc_two_three :
    StrictAntiOn globalCounterexampleObj (Set.Icc 2 3) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 2 3)
    contDiff_one_globalCounterexampleObj.continuous.continuousOn fun y hy ↦ ?_
  rw [interior_Icc] at hy
  rw [globalCounterexampleObj_deriv_eq, globalCounterexampleDeriv]
  have h0 : ¬ y ≤ 0 := by linarith [hy.1]
  have h12 : ¬ y ≤ 1 / 2 := by linarith [hy.1]
  have h1 : ¬ y ≤ 1 := by linarith [hy.1]
  simp only [h0, h12, h1, not_le.mpr hy.1, hy.2.le, ↓reduceIte]
  nlinarith [hy.1, hy.2]

private lemma strictMonoOn_global_Ici_three :
    StrictMonoOn globalCounterexampleObj (Set.Ici 3) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 3)
    contDiff_one_globalCounterexampleObj.continuous.continuousOn fun y hy ↦ ?_
  rw [interior_Ici] at hy
  have hy3 := Set.mem_Ioi.mp hy
  rw [globalCounterexampleObj_deriv_eq, globalCounterexampleDeriv]
  have h0 : ¬ y ≤ 0 := by linarith
  have h12 : ¬ y ≤ 1 / 2 := by linarith
  have h1 : ¬ y ≤ 1 := by linarith
  have h2 : ¬ y ≤ 2 := by linarith
  simp only [h0, h12, h1, h2, not_le.mpr hy3, ↓reduceIte]
  linarith

/-- **Errata Counterexample 1 (Global vs. local weak efficiency)**: on `Ω = [-1, 4]` with `C^1`
identical bi-objective `Φ y _ = globalCounterexampleObj y`, all standing assumptions of the paper
hold (`IsCompact Ω`, `IsConnected Ω`, `(interior Ω).Nonempty`, `HasFiniteLocalWeakParetoFronts`,
`GlobalEfficientInInterior`, `IsFrontSeparation Φ P (1 / 2)`), `yStar2 = 1` is even a strict local
ideal minimizer strictly improving on `yStar = 0`, yet for EVERY admissible `ε > 0` and EVERY
`μ > 0`, NO point in `Metric.ball 1 ε` is globally weakly efficient for `filledFunc Φ 0 μ` over
`Ω`. -/
theorem counterexample_theorem_f3_not_global :
    let Ω : Set ℝ := Set.Icc (-1) 4
    let Φ : ℝ → Fin 2 → ℝ := fun y _ ↦ globalCounterexampleObj y
    let P : Fin 3 → Set ℝ := ![{0}, {1}, {3}]
    let yStar : ℝ := 0
    let yStar2 : ℝ := 1
    let τ : ℝ := 1 / 2
    IsCompact Ω ∧ IsConnected Ω ∧ (interior Ω).Nonempty ∧
      (∀ j, ContDiff ℝ 1 (fun y ↦ Φ y j)) ∧
      HasFiniteLocalWeakParetoFronts Ω Φ 3 P ∧
      GlobalEfficientInInterior Ω Φ ∧
      IsFrontSeparation Φ P τ ∧
      yStar ∈ P 0 ∧ yStar ∈ interior Ω ∧
      yStar2 ∈ P 1 ∩ strictImproveRegion Ω Φ yStar ∧
      IsStrictlyLocallyEfficient Ω Φ yStar2 ∧
      (∀ ε > 0, Metric.ball yStar2 ε ⊆ Ω →
        (∀ y ∈ Metric.ball yStar2 ε, ∀ j, Φ y j < Φ yStar j) →
        ∀ μ > 0, ∀ y' ∈ Metric.ball yStar2 ε,
          ¬ IsWeaklyEfficient Ω (filledFunc Φ yStar μ) y') := by
  intro Ω Φ P yStar yStar2 τ
  have h0_val : globalCounterexampleObj 0 = 0 := by norm_num [globalCounterexampleObj_apply]
  have hhalf_val : globalCounterexampleObj (1 / 2) = 1 := by
    norm_num [globalCounterexampleObj_apply, hermiteStep_apply]
  have h1_val : globalCounterexampleObj 1 = -1 := by
    norm_num [globalCounterexampleObj_apply, hermiteStep_apply]
  have h3_val : globalCounterexampleObj 3 = -2 := by
    norm_num [globalCounterexampleObj_apply, hermiteStep_apply]
  have hInt : interior Ω = Set.Ioo (-1) 4 := interior_Icc
  have h3_strictMin : ∀ y : ℝ, y ≠ 3 → -2 < globalCounterexampleObj y := fun y hy ↦ by
    rcases le_or_gt y 0 with h | h
    · rcases eq_or_lt_of_le h with rfl | hlt
      · linarith [h0_val]
      · have := strictAntiOn_global_Iic_zero hlt.le le_rfl hlt
        linarith [h0_val]
    · rcases le_or_gt y (1 / 2) with h12 | h12
      · have := (strictMonoOn_global_Icc_zero_half (Set.left_mem_Icc.mpr (by norm_num))
          ⟨h.le, h12⟩ h).le
        linarith [h0_val]
      · rcases le_or_gt y 1 with h1 | h1
        · rcases eq_or_lt_of_le h1 with rfl | hlt
          · linarith [h1_val]
          · have := (strictAntiOn_global_Icc_half_one ⟨h12.le, h1⟩
              (Set.right_mem_Icc.mpr (by norm_num)) hlt).le
            linarith [h1_val]
        · rcases le_or_gt y 2 with h2 | h2
          · have := (strictMonoOn_global_Icc_one_two (Set.left_mem_Icc.mpr (by norm_num))
              ⟨h1.le, h2⟩ h1).le
            linarith [h1_val]
          · rcases le_or_gt y 3 with h3 | h3
            · have := strictAntiOn_global_Icc_two_three ⟨h2.le, h3⟩
                (Set.right_mem_Icc.mpr (by norm_num)) (lt_of_le_of_ne h3 hy)
              linarith [h3_val]
            · have := strictMonoOn_global_Ici_three (Set.mem_Ici.mpr le_rfl)
                (Set.mem_Ici.mpr h3.le) h3
              linarith [h3_val]
  have h0_loc : IsLocallyWeaklyEfficient Ω Φ 0 := by
    refine isLocallyWeaklyEfficient_iff_exists_ball_pos.mpr
      ⟨by norm_num [Ω], 1 / 2, by norm_num,
        isWeaklyEfficient_of_isMinOn_coord 0 ⟨by norm_num [Ω], Metric.mem_ball_self (by norm_num)⟩
          fun y hy ↦ ?_⟩
    have hyb : |y| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hy.2
    obtain ⟨hyL, hyR⟩ := abs_lt.mp hyb
    rcases lt_trichotomy y 0 with h | rfl | h
    · exact (strictAntiOn_global_Iic_zero h.le le_rfl h).le
    · exact le_rfl
    · exact (strictMonoOn_global_Icc_zero_half (Set.left_mem_Icc.mpr (by norm_num))
        ⟨h.le, hyR.le⟩ h).le
  have h1_strict : IsStrictlyLocallyEfficient Ω Φ 1 := by
    refine isStrictlyLocallyEfficient_of_strictLocalIdeal (by decide : 0 < 2) (by norm_num [Ω])
      ⟨1 / 2, by norm_num, fun y hy hne _ ↦ ?_⟩
    have hyb : |y - 1| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hy.2
    obtain ⟨hyL, hyR⟩ := abs_lt.mp hyb
    rcases lt_trichotomy y 1 with h | rfl | h
    · exact strictAntiOn_global_Icc_half_one ⟨by linarith, h.le⟩
        (Set.right_mem_Icc.mpr (by norm_num)) h
    · exact False.elim (hne rfl)
    · exact strictMonoOn_global_Icc_one_two (Set.left_mem_Icc.mpr (by norm_num))
        ⟨h.le, by linarith⟩ h
  have h3_eff : IsEfficient Ω Φ 3 := by
    refine isEfficient_iff_eq_of_le.mpr ⟨by norm_num [Ω], fun y _ hle ↦ ?_⟩
    by_cases hy3 : y = 3
    · subst hy3; rfl
    · exfalso
      have := h3_strictMin y hy3
      have h0 : globalCounterexampleObj y ≤ globalCounterexampleObj 3 := hle 0
      linarith [h3_val]
  have hFronts : HasFiniteLocalWeakParetoFronts Ω Φ 3 P := by
    refine hasFiniteLocalWeakParetoFronts_iff.mpr ⟨?_, ?_, ?_⟩
    · intro k; fin_cases k <;> simp [P, Ω]; norm_num
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [P, Function.onFun]
    · ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, P]
      constructor
      · intro hy_loc
        by_contra hnot
        have hnot0 : y ≠ 0 := fun h ↦ hnot ⟨0, by simp [h]⟩
        have hnot1 : y ≠ 1 := fun h ↦ hnot ⟨1, by simp [h]⟩
        have hnot3 : y ≠ 3 := fun h ↦ hnot ⟨2, by simp [h]⟩
        obtain ⟨hyL, hyR⟩ := hy_loc.mem
        rcases lt_or_gt_of_ne hnot0 with hy0 | hy0
        · refine not_isLocallyWeaklyEfficient_of_strictAntiOn_right (a := -1) (b := 0)
            (Set.Icc_subset_Icc_right (by norm_num : (0 : ℝ) ≤ 4)) hyL hy0
            (fun z hz hgt _ ↦ ?_) hy_loc
          exact strictAntiOn_global_Iic_zero (Set.mem_Iic.mpr hy0.le) (Set.mem_Iic.mpr hz.2) hgt
        · rcases le_or_gt y (1 / 2) with hy12 | hy12
          · refine not_isLocallyWeaklyEfficient_of_strictMonoOn_left (a := 0) (b := 1 / 2)
              (Set.Icc_subset_Icc (by norm_num) (by norm_num)) hy0 hy12
              (fun z hz hlt _ ↦ ?_) hy_loc
            exact strictMonoOn_global_Icc_zero_half hz ⟨hy0.le, hy12⟩ hlt
          · rcases lt_or_gt_of_ne hnot1 with hy1 | hy1
            · refine not_isLocallyWeaklyEfficient_of_strictAntiOn_right (a := 1 / 2) (b := 1)
                (Set.Icc_subset_Icc (by norm_num) (by norm_num)) hy12.le hy1
                (fun z hz hgt _ ↦ ?_) hy_loc
              exact strictAntiOn_global_Icc_half_one ⟨hy12.le, hy1.le⟩ hz hgt
            · rcases le_or_gt y 2 with hy2 | hy2
              · refine not_isLocallyWeaklyEfficient_of_strictMonoOn_left (a := 1) (b := 2)
                  (Set.Icc_subset_Icc (by norm_num) (by norm_num)) hy1 hy2
                  (fun z hz hlt _ ↦ ?_) hy_loc
                exact strictMonoOn_global_Icc_one_two hz ⟨hy1.le, hy2⟩ hlt
              · rcases lt_or_gt_of_ne hnot3 with hy3 | hy3
                · refine not_isLocallyWeaklyEfficient_of_strictAntiOn_right (a := 2) (b := 3)
                    (Set.Icc_subset_Icc (by norm_num) (by norm_num)) hy2.le hy3
                    (fun z hz hgt _ ↦ ?_) hy_loc
                  exact strictAntiOn_global_Icc_two_three ⟨hy2.le, hy3.le⟩ hz hgt
                · refine not_isLocallyWeaklyEfficient_of_strictMonoOn_left (a := 3) (b := 4)
                    (Set.Icc_subset_Icc (by norm_num) (by norm_num)) hy3 hyR
                    (fun z hz hlt _ ↦ ?_) hy_loc
                  exact strictMonoOn_global_Ici_three (Set.mem_Ici.mpr hz.1)
                    (Set.mem_Ici.mpr hy3.le) hlt
      · rintro ⟨k, hk⟩
        fin_cases k
        · have hy0 : y = 0 := by simpa [P] using hk
          subst hy0; exact h0_loc
        · have hy1 : y = 1 := by simpa [P] using hk
          subst hy1; exact h1_strict.isLocallyWeaklyEfficient (by decide)
        · have hy3 : y = 3 := by simpa [P] using hk
          subst hy3; exact h3_eff.isWeaklyEfficient.isLocallyWeaklyEfficient
  refine ⟨isCompact_Icc, isConnected_Icc (by norm_num), ⟨0, by rw [hInt]; norm_num⟩,
    fun _ ↦ contDiff_one_globalCounterexampleObj, hFronts, ?_, ?_, rfl, by rw [hInt]; norm_num,
    ⟨rfl, mem_strictImproveRegion_iff.mpr
      ⟨by rw [hInt]; norm_num, fun _ ↦ by linarith [h1_val, h0_val]⟩⟩, h1_strict, ?_⟩
  · refine globalEfficientInInterior_iff.mpr fun y hy ↦ ?_
    rw [mem_paretoSet_iff] at hy
    by_cases hy3 : y = 3
    · subst hy3; rw [hInt]; norm_num
    · exfalso
      have := h3_strictMin y hy3
      have hdom : StronglyDominates (Φ 3) (Φ y) := fun _ ↦ by
        change globalCounterexampleObj 3 < globalCounterexampleObj y
        linarith [h3_val]
      exact hy.not_lt (by norm_num [Ω]) hdom.lt
  · have hP_val : ∀ (k : Fin 3) (y : ℝ), y ∈ P k → Φ y 0 = ![0, -1, -2] k := fun k y hy ↦ by
      fin_cases k
      · change y = 0 at hy; subst hy; exact h0_val
      · change y = 1 at hy; subst hy; exact h1_val
      · change y = 3 at hy; subst hy; exact h3_val
    refine isFrontSeparation_iff.mpr ⟨by norm_num, fun a b hab y₁ hy₁ y₂ hy₂ _ ↦ ?_⟩
    change τ < |Φ y₁ 0 - Φ y₂ 0|
    rw [hP_val a y₁ hy₁, hP_val b y₂ hy₂]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | norm_num [τ]
  · intro ε hε _ hball μ hμ y' hy' hweak
    have hhalf_not : (1 / 2 : ℝ) ∉ Metric.ball yStar2 ε := fun h ↦ by
      have := hball (1 / 2) h 0
      change globalCounterexampleObj (1 / 2) < globalCounterexampleObj 0 at this
      linarith [hhalf_val, h0_val]
    have hε_le : ε ≤ 1 / 2 := by
      by_contra hgt
      push Not at hgt
      exact hhalf_not (Metric.mem_ball.mpr (by rw [Real.dist_eq]; norm_num; linarith))
    have hy'_abs : |y' - 1| < 1 / 2 :=
      lt_of_lt_of_le (by simpa [yStar2, Real.dist_eq] using Metric.mem_ball.mp hy') hε_le
    obtain ⟨hy'L, hy'R⟩ := abs_lt.mp hy'_abs
    have hy'_ge_neg1 : -1 ≤ globalCounterexampleObj y' := by
      rcases le_or_gt y' 1 with h | h
      · rcases eq_or_lt_of_le h with rfl | hlt
        · linarith [h1_val]
        · have := (strictAntiOn_global_Icc_half_one ⟨by linarith, h⟩
            (Set.right_mem_Icc.mpr (by norm_num)) hlt).le
          linarith [h1_val]
      · have := (strictMonoOn_global_Icc_one_two (Set.left_mem_Icc.mpr (by norm_num))
          ⟨h.le, by linarith⟩ h).le
        linarith [h1_val]
    have hy'_lt0 : globalCounterexampleObj y' < 0 := by
      have := hball y' hy' 0
      change globalCounterexampleObj y' < globalCounterexampleObj 0 at this
      linarith [h0_val]
    have h3_lt_y' : ∀ j : Fin 2,
        filledFunc Φ yStar μ 3 j < filledFunc Φ yStar μ y' j := fun j ↦ by
      have hlt3 : Φ 3 j < Φ yStar j := by
        change globalCounterexampleObj 3 < globalCounterexampleObj 0
        linarith [h3_val, h0_val]
      rw [filledFunc_eq_of_lt hlt3, filledFunc_eq_of_lt (hball y' hy' j)]
      have hnorm : ‖y' - yStar‖ ^ 2 < ‖(3 : ℝ) - yStar‖ ^ 2 := by
        simp only [yStar, sub_zero, Real.norm_eq_abs, sq_abs]
        nlinarith
      have hobj : (Φ y' j - Φ yStar j) ^ 2 < (Φ 3 j - Φ yStar j) ^ 2 := by
        simp only [Φ, yStar, h0_val, h3_val, sub_zero]
        nlinarith
      have hmul : 1 / μ * (Φ y' j - Φ yStar j) ^ 2 < 1 / μ * (Φ 3 j - Φ yStar j) ^ 2 :=
        mul_lt_mul_of_pos_left hobj (one_div_pos.mpr hμ)
      exact sub_lt_sub (neg_lt_neg hnorm) hmul
    exact hweak.not_stronglyDominates (by norm_num [Ω]) h3_lt_y'

/-- Five-piece `C^1` first objective for `counterexample_theorem_f3_not_local`, flat `= -1` on
`[3, 4]`. -/
noncomputable def localCounterexampleObj (y : ℝ) : ℝ :=
  if y ≤ 1 then y ^ 2
  else if y ≤ 2 then 2 - (y - 2) ^ 2
  else if y ≤ 3 then 2 - 3 * hermiteStep (y - 2)
  else if y ≤ 4 then -1
  else -1 + (1 / 2 : ℝ) * (y - 4) ^ 2

/-- Definitional equality for `localCounterexampleObj`. -/
theorem localCounterexampleObj_def (y : ℝ) :
    localCounterexampleObj y =
      if y ≤ 1 then y ^ 2
      else if y ≤ 2 then 2 - (y - 2) ^ 2
      else if y ≤ 3 then 2 - 3 * hermiteStep (y - 2)
      else if y ≤ 4 then -1
      else -1 + (1 / 2 : ℝ) * (y - 4) ^ 2 := by
  rfl

/-- Evaluation formula for `localCounterexampleObj`. -/
@[simp, grind =]
theorem localCounterexampleObj_apply (y : ℝ) :
    localCounterexampleObj y =
      if y ≤ 1 then y ^ 2
      else if y ≤ 2 then 2 - (y - 2) ^ 2
      else if y ≤ 3 then 2 - 3 * hermiteStep (y - 2)
      else if y ≤ 4 then -1
      else -1 + (1 / 2 : ℝ) * (y - 4) ^ 2 := by
  rfl

private noncomputable def localCounterexampleDeriv (y : ℝ) : ℝ :=
  if y ≤ 1 then 2 * y
  else if y ≤ 2 then -2 * (y - 2)
  else if y ≤ 3 then -3 * hermiteStepDeriv (y - 2)
  else if y ≤ 4 then 0
  else y - 4

private lemma hasDerivAt_localCounterexampleObj (y : ℝ) :
    HasDerivAt localCounterexampleObj (localCounterexampleDeriv y) y := by
  have hp0 : ∀ x : ℝ, HasDerivAt (fun t ↦ t ^ 2) (2 * x) x := fun x ↦ by
    simpa using hasDerivAt_pow 2 x
  have hp1 : ∀ x : ℝ, HasDerivAt (fun t ↦ 2 - (t - 2) ^ 2) (-2 * (x - 2)) x := fun x ↦ by
    have h1 := (hasDerivAt_pow 2 (x - 2)).comp x ((hasDerivAt_id x).sub_const 2)
    exact ((hasDerivAt_const x 2).sub h1).congr_deriv (by ring)
  have hp2 : ∀ x : ℝ, HasDerivAt (fun t ↦ 2 - 3 * hermiteStep (t - 2))
      (-3 * hermiteStepDeriv (x - 2)) x := fun x ↦ by
    have h1 := (hasDerivAt_hermiteStep (x - 2)).comp x ((hasDerivAt_id x).sub_const 2)
    exact ((hasDerivAt_const x 2).sub (h1.const_mul 3)).congr_deriv (by ring)
  have hp3 : ∀ x : ℝ, HasDerivAt (fun _ : ℝ ↦ (-1 : ℝ)) 0 x := fun x ↦ hasDerivAt_const x (-1)
  have hp4 : ∀ x : ℝ, HasDerivAt (fun t ↦ -1 + (1 / 2 : ℝ) * (t - 4) ^ 2) (x - 4) x :=
    fun x ↦ by
      have h1 := (hasDerivAt_pow 2 (x - 4)).comp x ((hasDerivAt_id x).sub_const 4)
      exact ((hasDerivAt_const x (-1)).add (h1.const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  have hr3 := hasDerivAt_ite_le 4 hp3 hp4 (by norm_num) (by norm_num)
  have hr2 := hasDerivAt_ite_le 3 hp2 hr3 (by norm_num [hermiteStep]) (by norm_num)
  have hr1 := hasDerivAt_ite_le 2 hp1 hr2 (by norm_num [hermiteStep]) (by norm_num)
  have hr0 := hasDerivAt_ite_le 1 hp0 hr1 (by norm_num) (by norm_num)
  have hfun : localCounterexampleObj = fun t ↦
      if t ≤ 1 then t ^ 2
      else if t ≤ 2 then 2 - (t - 2) ^ 2
      else if t ≤ 3 then 2 - 3 * hermiteStep (t - 2)
      else if t ≤ 4 then -1
      else -1 + (1 / 2 : ℝ) * (t - 4) ^ 2 := funext localCounterexampleObj_apply
  rw [hfun]
  dsimp only [localCounterexampleDeriv]
  exact hr0 y

private lemma contDiff_one_localCounterexampleObj :
    ContDiff ℝ 1 localCounterexampleObj := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_localCounterexampleObj y).differentiableAt, ?_⟩
  have hfun : deriv localCounterexampleObj = localCounterexampleDeriv :=
    funext fun y ↦ (hasDerivAt_localCounterexampleObj y).deriv
  rw [hfun]
  have hc0 : Continuous (fun y : ℝ ↦ 2 * y) := by fun_prop
  have hc1 : Continuous (fun y : ℝ ↦ -2 * (y - 2)) := by fun_prop
  have hc2 : Continuous (fun y : ℝ ↦ -3 * hermiteStepDeriv (y - 2)) := by fun_prop
  have hc3 : Continuous (fun _ : ℝ ↦ (0 : ℝ)) := continuous_const
  have hc4 : Continuous (fun y : ℝ ↦ y - 4) := by fun_prop
  have h3 := continuous_ite_le 4 hc3 hc4 (by norm_num)
  have h2 := continuous_ite_le 3 hc2 h3 (by norm_num)
  have h1 := continuous_ite_le 2 hc1 h2 (by norm_num)
  exact continuous_ite_le 1 hc0 h1 (by norm_num)

private lemma localCounterexampleObj_deriv_eq (y : ℝ) :
    deriv localCounterexampleObj y = localCounterexampleDeriv y :=
  (hasDerivAt_localCounterexampleObj y).deriv

private lemma strictAntiOn_local_Iic_zero :
    StrictAntiOn localCounterexampleObj (Set.Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 0)
    contDiff_one_localCounterexampleObj.continuous.continuousOn fun y hy ↦ ?_
  rw [interior_Iic] at hy
  have hy0 := Set.mem_Iio.mp hy
  rw [localCounterexampleObj_deriv_eq, localCounterexampleDeriv,
    ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h]
  linarith

private lemma strictMonoOn_local_Icc_zero_two :
    StrictMonoOn localCounterexampleObj (Set.Icc 0 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 2)
    contDiff_one_localCounterexampleObj.continuous.continuousOn fun y hy ↦ ?_
  rw [interior_Icc] at hy
  rw [localCounterexampleObj_deriv_eq, localCounterexampleDeriv]
  by_cases h1 : y ≤ 1
  · simp only [h1, ↓reduceIte]; linarith [hy.1]
  · simp only [h1, hy.2.le, ↓reduceIte]; linarith [hy.2]

private lemma strictAntiOn_local_Icc_two_three :
    StrictAntiOn localCounterexampleObj (Set.Icc 2 3) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 2 3)
    contDiff_one_localCounterexampleObj.continuous.continuousOn fun y hy ↦ ?_
  rw [interior_Icc] at hy
  rw [localCounterexampleObj_deriv_eq, localCounterexampleDeriv]
  have h1 : ¬ y ≤ 1 := by linarith [hy.1]
  simp only [h1, not_le.mpr hy.1, hy.2.le, ↓reduceIte]
  nlinarith [hy.1, hy.2]

private lemma localCounterexampleObj_eq_neg_one_of_Icc_three_four {y : ℝ}
    (hy : y ∈ Set.Icc 3 4) : localCounterexampleObj y = -1 := by
  rcases eq_or_lt_of_le hy.1 with rfl | h3
  · norm_num [localCounterexampleObj_apply, hermiteStep_apply]
  · have h1 : ¬ y ≤ 1 := by linarith
    have h2 : ¬ y ≤ 2 := by linarith
    simp [localCounterexampleObj_apply, h1, h2, not_le.mpr h3, hy.2]

private lemma strictMonoOn_local_Ici_four :
    StrictMonoOn localCounterexampleObj (Set.Ici 4) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 4)
    contDiff_one_localCounterexampleObj.continuous.continuousOn fun y hy ↦ ?_
  rw [interior_Ici] at hy
  have h4 := Set.mem_Ioi.mp hy
  rw [localCounterexampleObj_deriv_eq, localCounterexampleDeriv]
  have h1 : ¬ y ≤ 1 := by linarith
  have h2 : ¬ y ≤ 2 := by linarith
  have h3 : ¬ y ≤ 3 := by linarith
  simp only [h1, h2, h3, not_le.mpr h4, ↓reduceIte]
  linarith

private lemma strictAntiOn_quad_five_Iic :
    StrictAntiOn (fun y : ℝ ↦ (y - 5) ^ 2 - 25) (Set.Iic 5) := fun x _ y hy hxy ↦ by
  have hy5 : y ≤ 5 := Set.mem_Iic.mp hy
  nlinarith

private lemma strictMonoOn_quad_five_Ici :
    StrictMonoOn (fun y : ℝ ↦ (y - 5) ^ 2 - 25) (Set.Ici 5) := fun x hx y _ hxy ↦ by
  have hx5 : 5 ≤ x := Set.mem_Ici.mp hx
  nlinarith

private lemma real_hasGradientAt_of_hasDerivAt {f : ℝ → ℝ} {d x : ℝ} (hd : HasDerivAt f d x) :
    HasGradientAt f d x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hd.hasFDerivAt using 1
  exact ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]

private noncomputable abbrev localExΩ : Set ℝ := Set.Icc (-1) 6

private noncomputable abbrev localExΦ (y : ℝ) (j : Fin 2) : ℝ :=
  if j = 0 then localCounterexampleObj y else (y - 5) ^ 2 - 25

private noncomputable abbrev localExP : Fin 2 → Set ℝ := ![Set.Ico 0 2, Set.Icc 3 5]

private lemma localEx_ge_neg1_26 :
    ∀ y ∈ Set.Icc (2 : ℝ) 6, -1 ≤ localCounterexampleObj y := fun y hy ↦ by
  rcases le_or_gt y 3 with h3 | h3
  · rcases eq_or_lt_of_le h3 with rfl | hlt
    · norm_num [localCounterexampleObj_apply, hermiteStep_apply]
    · have := (strictAntiOn_local_Icc_two_three ⟨hy.1, h3⟩
        (Set.right_mem_Icc.mpr (by norm_num)) hlt).le
      rw [localCounterexampleObj_eq_neg_one_of_Icc_three_four
        (Set.left_mem_Icc.mpr (by norm_num))] at this
      exact this
  · rcases le_or_gt y 4 with h4 | h4
    · rw [localCounterexampleObj_eq_neg_one_of_Icc_three_four ⟨h3.le, h4⟩]
    · have := (strictMonoOn_local_Ici_four (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr h4.le) h4).le
      rw [localCounterexampleObj_eq_neg_one_of_Icc_three_four
        (Set.right_mem_Icc.mpr (by norm_num))] at this
      exact this

private lemma localEx_loc_02 :
    ∀ y ∈ Set.Ico (0 : ℝ) 2, IsLocallyWeaklyEfficient localExΩ localExΦ y := fun y hy ↦ by
  have h0_val : localCounterexampleObj 0 = 0 := by norm_num [localCounterexampleObj_apply]
  have hΦ0 : ∀ x : ℝ, localExΦ x 0 = localCounterexampleObj x := fun _ ↦ rfl
  have hΦ1 : ∀ x : ℝ, localExΦ x 1 = (x - 5) ^ 2 - 25 := fun _ ↦ rfl
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · refine isLocallyWeaklyEfficient_iff_exists_ball_pos.mpr
      ⟨by norm_num [localExΩ], 1, zero_lt_one,
        isWeaklyEfficient_of_isMinOn_coord 0
          ⟨by norm_num [localExΩ], Metric.mem_ball_self zero_lt_one⟩ fun z hz ↦ ?_⟩
    have hzb : |z| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hz.2
    obtain ⟨hzL, hzR⟩ := abs_lt.mp hzb
    change localExΦ 0 0 ≤ localExΦ z 0
    rw [hΦ0, hΦ0, h0_val]
    rcases lt_trichotomy z 0 with h | rfl | h
    · exact h0_val ▸ (strictAntiOn_local_Iic_zero h.le le_rfl h).le
    · rw [h0_val]
    · exact h0_val ▸ (strictMonoOn_local_Icc_zero_two (Set.left_mem_Icc.mpr (by norm_num))
        ⟨h.le, by linarith⟩ h).le
  · refine isLocallyWeaklyEfficient_iff_exists_ball_pos.mpr
      ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, min y (2 - y), lt_min hy0 (sub_pos.mpr hy.2),
        isWeaklyEfficient_iff_exists_le.mpr
          ⟨⟨⟨by linarith [hy.1], by linarith [hy.2]⟩,
              Metric.mem_ball_self (lt_min hy0 (sub_pos.mpr hy.2))⟩, fun z hz ↦ ?_⟩⟩
    have hzb : |z - y| < min y (2 - y) := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hz.2
    obtain ⟨hzL, hzR⟩ := abs_lt.mp hzb
    have hz0 : 0 < z := by linarith [min_le_left y (2 - y)]
    have hz2 : z < 2 := by linarith [min_le_right y (2 - y)]
    rcases le_or_gt y z with hyz | hzy
    · refine ⟨0, ?_⟩
      rw [hΦ0, hΦ0]
      rcases eq_or_lt_of_le hyz with rfl | hlt
      · exact le_rfl
      · exact (strictMonoOn_local_Icc_zero_two ⟨hy0.le, hy.2.le⟩ ⟨hz0.le, hz2.le⟩ hlt).le
    · refine ⟨1, ?_⟩
      rw [hΦ1, hΦ1]
      exact (strictAntiOn_quad_five_Iic (by linarith : z ≤ 5) (by linarith [hy.2] : y ≤ 5)
        hzy).le

private lemma localEx_loc_35 :
    ∀ y ∈ Set.Icc (3 : ℝ) 5, IsLocallyWeaklyEfficient localExΩ localExΦ y := fun y hy ↦ by
  have hΦ0 : ∀ x : ℝ, localExΦ x 0 = localCounterexampleObj x := fun _ ↦ rfl
  have hΦ1 : ∀ x : ℝ, localExΦ x 1 = (x - 5) ^ 2 - 25 := fun _ ↦ rfl
  rcases le_or_gt y 4 with hy4 | hy4
  · refine isLocallyWeaklyEfficient_iff_exists_ball_pos.mpr
      ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, 1, zero_lt_one,
        isWeaklyEfficient_of_isMinOn_coord 0
          ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, Metric.mem_ball_self zero_lt_one⟩
          fun z hz ↦ ?_⟩
    have hzb : |z - y| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hz.2
    obtain ⟨hzL, hzR⟩ := abs_lt.mp hzb
    change localExΦ y 0 ≤ localExΦ z 0
    rw [hΦ0, hΦ0, localCounterexampleObj_eq_neg_one_of_Icc_three_four ⟨hy.1, hy4⟩]
    exact localEx_ge_neg1_26 z ⟨by linarith [hy.1], by linarith [hy4]⟩
  · rcases lt_or_eq_of_le hy.2 with hy5 | rfl
    · refine isLocallyWeaklyEfficient_iff_exists_ball_pos.mpr
        ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, min (y - 4) (5 - y),
          lt_min (sub_pos.mpr hy4) (sub_pos.mpr hy5),
          isWeaklyEfficient_iff_exists_le.mpr
            ⟨⟨⟨by linarith [hy.1], by linarith [hy.2]⟩,
                Metric.mem_ball_self (lt_min (sub_pos.mpr hy4) (sub_pos.mpr hy5))⟩,
              fun z hz ↦ ?_⟩⟩
      have hzb : |z - y| < min (y - 4) (5 - y) := by
        simpa only [Metric.mem_ball, Real.dist_eq] using hz.2
      obtain ⟨hzL, hzR⟩ := abs_lt.mp hzb
      have hz4 : 4 < z := by linarith [min_le_left (y - 4) (5 - y)]
      have hz5 : z < 5 := by linarith [min_le_right (y - 4) (5 - y)]
      rcases le_or_gt y z with hyz | hzy
      · refine ⟨0, ?_⟩
        rw [hΦ0, hΦ0]
        rcases eq_or_lt_of_le hyz with rfl | hlt
        · exact le_rfl
        · exact (strictMonoOn_local_Ici_four hy4.le hz4.le hlt).le
      · refine ⟨1, ?_⟩
        rw [hΦ1, hΦ1]
        exact (strictAntiOn_quad_five_Iic hz5.le hy5.le hzy).le
    · refine (isWeaklyEfficient_of_isMinOn_coord 1 (by norm_num [localExΩ])
        fun z _ ↦ ?_).isLocallyWeaklyEfficient
      change localExΦ 5 1 ≤ localExΦ z 1
      rw [hΦ1, hΦ1]
      nlinarith [sq_nonneg (z - 5)]

private lemma localEx_fronts :
    HasFiniteLocalWeakParetoFronts localExΩ localExΦ 2 localExP := by
  refine hasFiniteLocalWeakParetoFronts_iff.mpr ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc (by norm_num) (by norm_num))
    · exact Set.Icc_subset_Icc (by norm_num) (by norm_num)
  · intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      change x ∈ Set.Ico (0 : ℝ) 2 at hx1
      change x ∈ Set.Icc (3 : ℝ) 5 at hx2
      linarith [hx1.2, hx2.1]
    · refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      change x ∈ Set.Icc (3 : ℝ) 5 at hx1
      change x ∈ Set.Ico (0 : ℝ) 2 at hx2
      linarith [hx1.1, hx2.2]
    · exact absurd rfl hab
  · ext y
    rw [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hy_loc
      by_contra hnot
      have hnot02 : ¬ (0 ≤ y ∧ y < 2) := fun h ↦ hnot ⟨0, h⟩
      have hnot35 : ¬ (3 ≤ y ∧ y ≤ 5) := fun h ↦ hnot ⟨1, h⟩
      obtain ⟨hyL, hyR⟩ := hy_loc.mem
      rcases lt_or_ge y 0 with hy0 | hy0
      · refine not_isLocallyWeaklyEfficient_of_strictAntiOn_right (a := -1) (b := 0)
          (Set.Icc_subset_Icc_right (by norm_num : (0 : ℝ) ≤ 6)) hyL hy0 (fun z hz hgt j ↦ ?_)
          hy_loc
        fin_cases j
        · exact strictAntiOn_local_Iic_zero (Set.mem_Iic.mpr hy0.le) (Set.mem_Iic.mpr hz.2) hgt
        · exact strictAntiOn_quad_five_Iic (by linarith : y ≤ 5) (by linarith [hz.2] : z ≤ 5)
            hgt
      · rcases le_or_gt 2 y with hy2 | hy2
        · rcases lt_or_ge y 3 with hy3 | hy3
          · refine not_isLocallyWeaklyEfficient_of_strictAntiOn_right (a := 2) (b := 3)
              (Set.Icc_subset_Icc (by norm_num) (by norm_num)) hy2 hy3
              (fun z hz hgt j ↦ ?_) hy_loc
            fin_cases j
            · exact strictAntiOn_local_Icc_two_three ⟨hy2, hy3.le⟩ hz hgt
            · exact strictAntiOn_quad_five_Iic (by linarith : y ≤ 5)
                (by linarith [hz.2] : z ≤ 5) hgt
          · have hy5 : 5 < y := by
              by_contra hle; push Not at hle; exact hnot35 ⟨hy3, hle⟩
            refine not_isLocallyWeaklyEfficient_of_strictMonoOn_left (a := 5) (b := 6)
              (Set.Icc_subset_Icc (by norm_num) (by norm_num)) hy5 hyR
              (fun z hz hlt j ↦ ?_) hy_loc
            fin_cases j
            · exact strictMonoOn_local_Ici_four (Set.mem_Ici.mpr (by linarith [hz.1]))
                (Set.mem_Ici.mpr (by linarith)) hlt
            · exact strictMonoOn_quad_five_Ici (Set.mem_Ici.mpr hz.1)
                (Set.mem_Ici.mpr hy5.le) hlt
        · exact hnot02 ⟨hy0, hy2⟩
    · rintro ⟨k, hk⟩
      fin_cases k
      · exact localEx_loc_02 y hk
      · exact localEx_loc_35 y hk

private lemma localEx_global : GlobalEfficientInInterior localExΩ localExΦ := by
  have hInt : interior localExΩ = Set.Ioo (-1) 6 := interior_Icc
  have h0_val : localCounterexampleObj 0 = 0 := by norm_num [localCounterexampleObj_apply]
  have hΦ1 : ∀ x : ℝ, localExΦ x 1 = (x - 5) ^ 2 - 25 := fun _ ↦ rfl
  refine globalEfficientInInterior_iff.mpr fun y hy ↦ ?_
  rw [mem_paretoSet_iff] at hy
  obtain ⟨hyL, hyR⟩ := hy.mem
  have hy4 : 4 ≤ y := by
    by_contra hlt4
    push Not at hlt4
    have h4_val : localCounterexampleObj 4 = -1 :=
      localCounterexampleObj_eq_neg_one_of_Icc_three_four (Set.right_mem_Icc.mpr (by norm_num))
    have h0_le : localCounterexampleObj 4 ≤ localCounterexampleObj y := by
      rw [h4_val]
      rcases le_or_gt y 0 with h0 | h0
      · rcases eq_or_lt_of_le h0 with rfl | hlt0
        · linarith [h0_val]
        · have := (strictAntiOn_local_Iic_zero hlt0.le le_rfl hlt0).le
          linarith [h0_val]
      · rcases le_or_gt y 2 with h2 | h2
        · have := (strictMonoOn_local_Icc_zero_two (Set.left_mem_Icc.mpr (by norm_num))
            ⟨h0.le, h2⟩ h0).le
          linarith [h0_val]
        · exact localEx_ge_neg1_26 y ⟨h2.le, by linarith⟩
    have h1_lt : localExΦ 4 1 < localExΦ y 1 := by
      rw [hΦ1, hΦ1]
      exact strictAntiOn_quad_five_Iic (by linarith : y ≤ 5) (by linarith : (4 : ℝ) ≤ 5) hlt4
    have hlt_vec : localExΦ 4 < localExΦ y := Pi.lt_def.mpr
      ⟨fun j ↦ by fin_cases j <;> [exact h0_le; exact h1_lt.le], 1, h1_lt⟩
    exact hy.not_lt (by norm_num [localExΩ]) hlt_vec
  have hy5 : y ≤ 5 := by
    by_contra hgt5
    push Not at hgt5
    have hdom : StronglyDominates (localExΦ 5) (localExΦ y) := fun j ↦ by
      fin_cases j
      · exact strictMonoOn_local_Ici_four (Set.mem_Ici.mpr (by norm_num))
          (Set.mem_Ici.mpr (by linarith)) hgt5
      · exact strictMonoOn_quad_five_Ici (Set.mem_Ici.mpr le_rfl)
          (Set.mem_Ici.mpr hgt5.le) hgt5
    exact hy.not_lt (by norm_num [localExΩ]) hdom.lt
  rw [hInt]
  exact ⟨by linarith, by linarith⟩

private lemma localEx_sep : IsFrontSeparation localExΦ localExP (1 / 4) := by
  have hΦ0 : ∀ x : ℝ, localExΦ x 0 = localCounterexampleObj x := fun _ ↦ rfl
  have hΦ1 : ∀ x : ℝ, localExΦ x 1 = (x - 5) ^ 2 - 25 := fun _ ↦ rfl
  have hP0 : ∀ x ∈ Set.Ico (0 : ℝ) 2, 0 ≤ localCounterexampleObj x ∧
      -16 < (x - 5) ^ 2 - 25 := fun x hx ↦ by
    refine ⟨?_, by nlinarith [hx.1, hx.2]⟩
    have h0_val : localCounterexampleObj 0 = 0 := by norm_num [localCounterexampleObj_apply]
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · exact h0_val.ge
    · have hlt := strictMonoOn_local_Icc_zero_two (Set.left_mem_Icc.mpr (by norm_num))
        ⟨hx.1, hx.2.le⟩ hx0
      linarith
  have hP1 : ∀ x ∈ Set.Icc (3 : ℝ) 5, localCounterexampleObj x ≤ -1 / 2 ∧
      (x - 5) ^ 2 - 25 ≤ -21 := fun x hx ↦ by
    refine ⟨?_, by nlinarith [hx.1, hx.2]⟩
    rcases le_or_gt x 4 with hx4 | hx4
    · rw [localCounterexampleObj_eq_neg_one_of_Icc_three_four ⟨hx.1, hx4⟩]
      norm_num
    · have h5_val : localCounterexampleObj 5 = -1 / 2 := by
        norm_num [localCounterexampleObj_apply]
      rcases eq_or_lt_of_le hx.2 with rfl | hx5
      · exact h5_val.le
      · have hlt := strictMonoOn_local_Ici_four (Set.mem_Ici.mpr hx4.le)
          (Set.mem_Ici.mpr (by norm_num)) hx5
        linarith
  refine isFrontSeparation_iff.mpr ⟨by norm_num, fun a b hab y₁ hy₁ y₂ hy₂ j ↦ ?_⟩
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  · change y₁ ∈ Set.Ico (0 : ℝ) 2 at hy₁
    change y₂ ∈ Set.Icc (3 : ℝ) 5 at hy₂
    fin_cases j
    · have := (hP0 y₁ hy₁).1; have := (hP1 y₂ hy₂).1
      change 1 / 4 < |localExΦ y₁ 0 - localExΦ y₂ 0|
      rw [hΦ0, hΦ0, abs_of_pos (by linarith)]; linarith
    · have := (hP0 y₁ hy₁).2; have := (hP1 y₂ hy₂).2
      change 1 / 4 < |localExΦ y₁ 1 - localExΦ y₂ 1|
      rw [hΦ1, hΦ1, abs_of_pos (by linarith)]; linarith
  · change y₁ ∈ Set.Icc (3 : ℝ) 5 at hy₁
    change y₂ ∈ Set.Ico (0 : ℝ) 2 at hy₂
    fin_cases j
    · have := (hP1 y₁ hy₁).1; have := (hP0 y₂ hy₂).1
      change 1 / 4 < |localExΦ y₁ 0 - localExΦ y₂ 0|
      rw [hΦ0, hΦ0, abs_of_neg (by linarith)]; linarith
    · have := (hP1 y₁ hy₁).2; have := (hP0 y₂ hy₂).2
      change 1 / 4 < |localExΦ y₁ 1 - localExΦ y₂ 1|
      rw [hΦ1, hΦ1, abs_of_neg (by linarith)]; linarith

/-- **Errata Counterexample 2 (Local weak efficiency vs. strict local efficiency)**: on
`Ω = [-1, 6]` with 5-piece `C^1` bi-objective `Φ y 0 = localCounterexampleObj y` and
`Φ y 1 = (y - 5)^2 - 25`, ALL standing assumptions of the paper hold (`IsCompact Ω`,
`IsConnected Ω`, `(interior Ω).Nonempty`, `∀ j, ContDiff ℝ 1 (Φ · j)`,
`HasFiniteLocalWeakParetoFronts Ω Φ 2 ![Set.Ico 0 2, Set.Icc 3 5]`,
`GlobalEfficientInInterior Ω Φ`, and `IsFrontSeparation Φ P (1 / 4)`), with `0 ∈ P 0 ∩ interior Ω`
and `13 / 4 ∈ P 1 ∩ strictImproveRegion Ω Φ 0` satisfying `∀ j, Φ (13 / 4) j < Φ 0 j - 1 / 4`,
yet for EVERY admissible `ε > 0` and EVERY `μ > 0`, NO point `y' ∈ Metric.ball (13 / 4) ε` is
even *locally* weakly efficient for `filledFunc Φ 0 μ` over `Ω`. -/
theorem counterexample_theorem_f3_not_local :
    let Ω : Set ℝ := Set.Icc (-1) 6
    let Φ : ℝ → Fin 2 → ℝ :=
      fun y j ↦ if j = 0 then localCounterexampleObj y else (y - 5) ^ 2 - 25
    let P : Fin 2 → Set ℝ := ![Set.Ico 0 2, Set.Icc 3 5]
    let yStar : ℝ := 0
    let yStar2 : ℝ := 13 / 4
    let τ : ℝ := 1 / 4
    IsCompact Ω ∧ IsConnected Ω ∧ (interior Ω).Nonempty ∧
      (∀ j, ContDiff ℝ 1 (fun y ↦ Φ y j)) ∧
      HasFiniteLocalWeakParetoFronts Ω Φ 2 P ∧
      GlobalEfficientInInterior Ω Φ ∧
      IsFrontSeparation Φ P τ ∧
      yStar ∈ P 0 ∧ yStar ∈ interior Ω ∧
      yStar2 ∈ P 1 ∩ strictImproveRegion Ω Φ yStar ∧
      (∀ j, Φ yStar2 j < Φ yStar j - τ) ∧
      (∀ ε > 0, Metric.ball yStar2 ε ⊆ Ω →
        (∀ y ∈ Metric.ball yStar2 ε, ∀ j, Φ y j < Φ yStar j) →
        ∀ μ > 0, ∀ y' ∈ Metric.ball yStar2 ε,
          ¬ IsLocallyWeaklyEfficient Ω (filledFunc Φ yStar μ) y') := by
  intro Ω Φ P yStar yStar2 τ
  have hInt : interior Ω = Set.Ioo (-1) 6 := interior_Icc
  have hΦ_contDiff : ∀ j : Fin 2, ContDiff ℝ 1 (fun y ↦ Φ y j) := fun j ↦ by
    fin_cases j
    · change ContDiff ℝ 1 localCounterexampleObj
      exact contDiff_one_localCounterexampleObj
    · change ContDiff ℝ 1 (fun y : ℝ ↦ (y - 5) ^ 2 - 25)
      fun_prop
  have hyStar2_lt : ∀ j : Fin 2, Φ yStar2 j < Φ yStar j - τ := fun j ↦ by
    fin_cases j <;>
      norm_num [Φ, yStar, yStar2, τ, localCounterexampleObj_apply, hermiteStep_apply]
  refine ⟨isCompact_Icc, isConnected_Icc (by norm_num), ⟨0, by rw [hInt]; norm_num⟩,
    hΦ_contDiff, localEx_fronts, localEx_global, localEx_sep,
    ⟨le_rfl, by norm_num⟩, by rw [hInt]; norm_num,
    ⟨⟨by norm_num, by norm_num⟩, mem_strictImproveRegion_iff.mpr
      ⟨by rw [hInt]; norm_num, fun j ↦ lt_trans (hyStar2_lt j) (by norm_num [τ])⟩⟩,
    hyStar2_lt, ?_⟩
  intro ε hε _ hball μ hμ y' hy' hloc
  have h52_not : (5 / 2 : ℝ) ∉ Metric.ball yStar2 ε := fun h ↦ by
    have hlt := hball (5 / 2) h 0
    norm_num [Φ, yStar, localCounterexampleObj_apply, hermiteStep_apply] at hlt
  have hε_le : ε ≤ 3 / 4 := by
    by_contra hgt; push Not at hgt
    exact h52_not (Metric.mem_ball.mpr (by rw [Real.dist_eq]; norm_num [yStar2]; linarith))
  have hy'_abs : |y' - 13 / 4| < 3 / 4 :=
    lt_of_lt_of_le (by simpa only [yStar2, Metric.mem_ball, Real.dist_eq] using hy') hε_le
  obtain ⟨hy'_lo, hy'_hi⟩ := abs_lt.mp hy'_abs
  have hy'_int : y' ∈ interior Ω := by rw [hInt]; exact ⟨by linarith, by linarith⟩
  have hderiv0 : localCounterexampleDeriv y' ≤ 0 := by
    rw [localCounterexampleDeriv]
    have h1 : ¬ y' ≤ 1 := by linarith
    have h2 : ¬ y' ≤ 2 := by linarith
    by_cases h3 : y' ≤ 3
    · simp only [h1, h2, h3, ↓reduceIte]; nlinarith
    · push Not at h3
      simp only [h1, h2, not_le.mpr h3, (by linarith : y' ≤ 4), ↓reduceIte, le_rfl]
  have hgrad0 : gradient (fun z ↦ Φ z 0) y' = localCounterexampleDeriv y' := by
    have hd : HasDerivAt (fun z ↦ Φ z 0) (localCounterexampleDeriv y') y' := by
      change HasDerivAt localCounterexampleObj (localCounterexampleDeriv y') y'
      exact hasDerivAt_localCounterexampleObj y'
    exact (real_hasGradientAt_of_hasDerivAt hd).gradient
  have hgrad1 : gradient (fun z ↦ Φ z 1) y' = 2 * (y' - 5) := by
    have hd : HasDerivAt (fun z ↦ Φ z 1) (2 * (y' - 5)) y' := by
      change HasDerivAt (fun z : ℝ ↦ (z - 5) ^ 2 - 25) (2 * (y' - 5)) y'
      have hpow := (hasDerivAt_pow 2 (y' - 5)).comp y' ((hasDerivAt_id y').sub_const 5)
      exact (hpow.sub_const 25).congr_deriv (by ring)
    exact (real_hasGradientAt_of_hasDerivAt hd).gradient
  have hgy' : -2 * (y' - yStar) < 0 := by dsimp [yStar]; linarith
  have hFgrad0 : gradient (fun y ↦ filledFunc Φ yStar μ y 0) y' < 0 := by
    have hdiff0 : DifferentiableAt ℝ (fun z ↦ Φ z 0) y' :=
      (hΦ_contDiff 0).differentiable (by decide) y'
    rw [gradient_filledFunc_of_lt hdiff0 (hball y' hy' 0), smul_eq_mul, smul_eq_mul, hgrad0]
    have htd : 0 < -(2 / μ) * (Φ y' 0 - Φ yStar 0) :=
      mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos (by norm_num) hμ))
        (sub_neg.mpr (hball y' hy' 0))
    nlinarith
  have hFgrad1 : gradient (fun y ↦ filledFunc Φ yStar μ y 1) y' < 0 := by
    have hdiff1 : DifferentiableAt ℝ (fun z ↦ Φ z 1) y' :=
      (hΦ_contDiff 1).differentiable (by decide) y'
    rw [gradient_filledFunc_of_lt hdiff1 (hball y' hy' 1), smul_eq_mul, smul_eq_mul, hgrad1]
    have htd : 0 < -(2 / μ) * (Φ y' 1 - Φ yStar 1) :=
      mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos (by norm_num) hμ))
        (sub_neg.mpr (hball y' hy' 1))
    have hg1 : 2 * (y' - 5) < 0 := by linarith
    nlinarith
  have hFdiff : ∀ k : Fin 2, DifferentiableAt ℝ (fun z ↦ filledFunc Φ yStar μ z k) y' := fun k ↦
    (contDiff_one_filledFunc_component (hΦ_contDiff k) yStar μ).differentiable (by decide) y'
  obtain ⟨η, hη_mem, hη_ne, hη_sum⟩ :=
    firstOrder_necessary_localWeaklyEfficient (by decide : 2 ≤ 2) hy'_int hloc hFdiff
  rw [Fin.sum_univ_two] at hη_sum
  simp only [smul_eq_mul] at hη_sum
  have hη0 := mem_nonnegOrthant_iff.mp hη_mem 0
  have hη1 := mem_nonnegOrthant_iff.mp hη_mem 1
  have hη0_le : η 0 * gradient (fun y ↦ filledFunc Φ yStar μ y 0) y' ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hη0 hFgrad0.le
  have hη1_le : η 1 * gradient (fun y ↦ filledFunc Φ yStar μ y 1) y' ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hη1 hFgrad1.le
  have hprod0 : η 0 * gradient (fun y ↦ filledFunc Φ yStar μ y 0) y' = 0 := by
    linarith [hη0_le, hη1_le, hη_sum]
  have hprod1 : η 1 * gradient (fun y ↦ filledFunc Φ yStar μ y 1) y' = 0 := by
    linarith [hη0_le, hη1_le, hη_sum]
  have h0 : η 0 = 0 := (mul_eq_zero.mp hprod0).resolve_right hFgrad0.ne
  have h1 : η 1 = 0 := (mul_eq_zero.mp hprod1).resolve_right hFgrad1.ne
  exact hη_ne (funext fun k ↦ by fin_cases k <;> assumption)

end ErrataCounterexamples

end Papers.arxiv_2603_29338
