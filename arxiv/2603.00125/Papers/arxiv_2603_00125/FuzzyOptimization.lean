module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Rinne, Yury Nikulin, Marko M. Mäkelä,
   "KKT conditions for optimization with generalized invex fuzzy functions", arXiv:2603.00125v1,
   https://arxiv.org/abs/2603.00125v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00125.FuzzyDefs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Fuzzy Intervals, `α`-Cuts, and Biobjective `VMP_α` Reductions (`arXiv:2603.00125v1`, Section 5)

Structural theory of `α`-level sets, compact convex closed-interval representations of fuzzy
intervals `ũ ∈ ℱ(ℝ)`, endpoint curve constructors, triangular fuzzy numbers and linear fuzzy-valued
examples, fuzzy invexity characterizations, and biobjective (`VMP_α`) and weighted-sum
(`P_α(λ(α))`) reductions of fuzzy-valued optimization problems (FOP) for `arXiv:2603.00125v1`.

## Main declarations

- **`α`-cuts and intervals**: `fuzzyAlphaCut_subset_of_pos_of_le`, `fuzzyAlphaCut_subset_zero`,
  `fuzzyAlphaCut_antitoneOn`, `FuzzyInterval.nonempty_alphaCut`, `FuzzyInterval.convex_alphaCut`,
  `FuzzyInterval.left_mem_alphaCut`, `FuzzyInterval.right_mem_alphaCut`,
  `FuzzyInterval.left_le_right`, `FuzzyInterval.alphaCut_eq_Icc`, `fuzzyLeft_le_fuzzyRight`,
  `FuzzyInterval.ofEndpoints`.
- **Triangular and linear examples**: `triangularMem`, `triangularFuzzyNumber`,
  `triangularFuzzyNumber_alphaCut`, `figOneTFN`, `figOneTFN_alphaCut`, `fuzzyThree`,
  `fuzzyLinearExample`, `fuzzyLinearExample_alphaCut_of_nonneg`,
  `fuzzyLinearExample_alphaCut_of_neg`.
- **Fuzzy invexity & `VMP_α` bridges**: `isFuzzyInvexAtWRT_iff_forall_isInvexAtWRT_of_diag_zero`,
  `IsFuzzyInvexAtWRT.isInvexAtWRT_updateDiag`, `isFuzzyInvexOn_iff_exists_forall_isInvexAtWRT`,
  `IsStrictlyFuzzyInvexAtWRT.isFuzzyInvexAtWRT`, `IsStrictlyFuzzyInvexOn.isFuzzyInvexOn`,
  `FuzzyOptProblem.IsFNondominated.isWeaklyFNondominated`, `vmpAlphaObj_lt_iff`,
  `scalarizedFuzzyObj_eq_weightedObj`, `FuzzyOptProblem.IsFNondominated.exists_alpha_not_dominates`,
  `FuzzyOptProblem.IsFNondominated.isEfficient_vmpAlpha_of_comonotone`,
  `isFNondominated_of_forall_isEfficient_vmpAlpha`,
  `isWeaklyFNondominated_of_exists_isEfficient_vmpAlpha`,
  `isWeaklyEfficient_vmpAlpha_of_isMinOn_scalarized`,
  `isEfficient_vmpAlpha_of_isMinOn_scalarized_pos`,
  `isEfficient_vmpAlpha_of_unique_isMinOn_scalarized`.

## Source correspondence

Anchored to `paper1__1___1_.tex` (`arXiv:2603.00125v1`):

- `α`-level sets & closed-interval representation (L700–708, L792–815):
  `fuzzyAlphaCut_subset_of_pos_of_le`, `fuzzyAlphaCut_subset_zero`, `fuzzyAlphaCut_antitoneOn`,
  `FuzzyInterval.nonempty_alphaCut`, `FuzzyInterval.convex_alphaCut`,
  `FuzzyInterval.left_mem_alphaCut`, `FuzzyInterval.right_mem_alphaCut`,
  `FuzzyInterval.left_le_right`, `FuzzyInterval.alphaCut_eq_Icc`, `fuzzyLeft_le_fuzzyRight`,
  `FuzzyInterval.ofEndpoints`.
- `\label{ex:TFN}`, `\label{fig:TFN}` (L713–789): `triangularMem`,
  `triangularMem_left`, `triangularMem_right`, `triangularFuzzyNumber`,
  `triangularFuzzyNumber_alphaCut`, `triangularFuzzyNumber_left`, `triangularFuzzyNumber_right`,
  `figOneTFN`, `figOneTFN_alphaCut`, `figOneTFN_left`, `figOneTFN_right`.
- `\label{ex:fuzzyLinear}` (L817–833): `fuzzyThree`, `fuzzyLinearExample`,
  `fuzzyLinearExample_alphaCut_of_nonneg`, `fuzzyLinearExample_alphaCut_of_neg`.
- `\label{def:fuzzyInvex}` (L835–860): `isFuzzyInvexAtWRT_iff_forall_isInvexAtWRT_of_diag_zero`,
  `IsFuzzyInvexAtWRT.isInvexAtWRT_updateDiag`, `isFuzzyInvexOn_iff_exists_forall_isInvexAtWRT`,
  `IsStrictlyFuzzyInvexAtWRT.isFuzzyInvexAtWRT`, `IsStrictlyFuzzyInvexOn.isFuzzyInvexOn`.
- `\label{subFO}` & `\label{prop:weakFtoWeakPareto}` (L888–963):
  `FuzzyOptProblem.IsFNondominated.isWeaklyFNondominated`, `vmpAlphaObj_lt_iff`,
  `stronglyDominates_vmpAlphaObj_iff`, `scalarizedFuzzyObj_eq_weightedObj`,
  `FuzzyOptProblem.IsFNondominated.exists_alpha_not_dominates`,
  `FuzzyOptProblem.IsWeaklyFNondominated.exists_alpha_not_component_dominates`,
  `FuzzyOptProblem.IsFNondominated.isEfficient_vmpAlpha_of_comonotone`,
  `FuzzyOptProblem.IsWeaklyFNondominated.isWeaklyEfficient_vmpAlpha_of_comonotone`.
- `\label{prop:ParetoFamilyToF}` & `\label{prop:WeaklyParetoFamilyToF}` (L965–973):
  `isFNondominated_of_forall_isEfficient_vmpAlpha`,
  `isWeaklyFNondominated_of_exists_isEfficient_vmpAlpha`.
- `\label{prop:scalarToParetoFixed}` (L985–999):
  `isWeaklyEfficient_vmpAlpha_of_isMinOn_scalarized`,
  `isEfficient_vmpAlpha_of_isMinOn_scalarized_pos`,
  `isEfficient_vmpAlpha_of_unique_isMinOn_scalarized`.

## Formalization Notes

- `\label{prop:weakFtoWeakPareto}` (L960–963): `IsFNondominated` has quantifier structure
  `∀ x ∈ X, ∃ α ∈ [0, 1], ¬ (vmpAlphaObj P.obj α x < vmpAlphaObj P.obj α u)` rather than
  `∀ α ∈ [0, 1], IsEfficient P.feasibleSet (vmpAlphaObj P.obj α) u`; both the level-existential
  consequences and the uniform `∀ α ∈ [0, 1]` efficiency consequences under `α`-comonotone
  endpoints are proved below (see `README.md#formalization-notes`).
- `\label{prop:scalarToParetoFixed}`(1) (L989–991): Weak Pareto optimality under
  `λ(α) ∈ [0, 1]²` requires `λ(α) ≠ 0` so the scalarized objective does not vanish identically
  (matching `λ ∈ ℝ^p_{≥ 0} \ {0}` in Section 4; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2603_00125

open Filter Set VariationalAnalysis Multiobjective
open scoped Topology Pointwise InnerProductSpace BigOperators

/-! ### 1. `α`-Level Sets and Closed-Interval Structure of `FuzzyInterval` -/

/-- Antitonicity of positive `α`-cuts: for `0 < α ≤ β`, `[μ]^β ⊆ [μ]^α`. -/
theorem fuzzyAlphaCut_subset_of_pos_of_le {E : Type*} [TopologicalSpace E] (μ : E → ℝ)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    fuzzyAlphaCut μ β ⊆ fuzzyAlphaCut μ α := by
  rw [fuzzyAlphaCut_of_ne_zero μ (hα.trans_le hαβ).ne', fuzzyAlphaCut_of_ne_zero μ hα.ne']
  exact fun _ hx ↦ hαβ.trans hx

/-- Every positive `α`-cut (`0 < α`) is contained in the `0`-level support closure `[μ]^0`. -/
theorem fuzzyAlphaCut_subset_zero {E : Type*} [TopologicalSpace E] (μ : E → ℝ)
    {α : ℝ} (hα : 0 < α) :
    fuzzyAlphaCut μ α ⊆ fuzzyAlphaCut μ 0 := by
  rw [fuzzyAlphaCut_of_ne_zero μ hα.ne', fuzzyAlphaCut_zero]
  exact fun _ hx ↦ subset_closure (Set.mem_biUnion hα hx)

/-- Antitonicity of `fuzzyAlphaCut μ` on `[0, ∞)`. -/
theorem fuzzyAlphaCut_antitoneOn {E : Type*} [TopologicalSpace E] (μ : E → ℝ) :
    AntitoneOn (fuzzyAlphaCut μ) (Set.Ici (0 : ℝ)) := by
  intro α hα β _ hαβ
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hα) with rfl | hα_pos
  · rcases eq_or_lt_of_le hαβ with rfl | hβ_pos
    · exact Subset.rfl
    · exact fuzzyAlphaCut_subset_zero μ hβ_pos
  · exact fuzzyAlphaCut_subset_of_pos_of_le μ hα_pos hαβ

/-- Antitonicity of `u.alphaCut` on `[0, ∞)` for a `FuzzyInterval`. -/
theorem FuzzyInterval.alphaCut_antitoneOn (u : FuzzyInterval) :
    AntitoneOn u.alphaCut (Set.Ici (0 : ℝ)) := by
  intro α hα β hβ hαβ
  rw [FuzzyInterval.alphaCut_def, FuzzyInterval.alphaCut_def]
  exact fuzzyAlphaCut_antitoneOn u.mem hα hβ hαβ

/-- Every `α`-cut of a `FuzzyInterval` is nonempty for `α ∈ [0, 1]`. -/
theorem FuzzyInterval.nonempty_alphaCut (u : FuzzyInterval) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : (u.alphaCut α).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := u.exists_mem_eq_one
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · rw [FuzzyInterval.alphaCut_def, fuzzyAlphaCut_zero]
    refine ⟨x₀, subset_closure (Set.mem_biUnion (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0) ?_)⟩
    change (1 / 2 : ℝ) ≤ u.mem x₀; linarith
  · rw [FuzzyInterval.alphaCut_def, fuzzyAlphaCut_of_ne_zero _ hα_pos.ne']
    exact ⟨x₀, by change α ≤ u.mem x₀; linarith [hα.2]⟩

/-- Every `α`-cut of a `FuzzyInterval` is convex over `ℝ` for `α ∈ [0, 1]`. -/
theorem FuzzyInterval.convex_alphaCut (u : FuzzyInterval) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : Convex ℝ (u.alphaCut α) := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · rw [FuzzyInterval.alphaCut_def, fuzzyAlphaCut_zero]
    refine Convex.closure fun x hx y hy a b ha hb hab ↦ ?_
    obtain ⟨β₁, hβ₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨β₂, hβ₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
    refine Set.mem_iUnion₂.mpr ⟨min β₁ β₂, lt_min hβ₁ hβ₂, ?_⟩
    change min β₁ β₂ ≤ u.mem (a * x + b * y)
    rw [show a = 1 - b by linarith]
    exact (min_le_min hx₁ hy₂).trans (u.quasiconcave hb (by linarith))
  · rw [FuzzyInterval.alphaCut_def, fuzzyAlphaCut_of_ne_zero _ hα_pos.ne']
    intro x hx y hy a b ha hb hab
    change α ≤ u.mem (a * x + b * y)
    rw [show a = 1 - b by linarith]
    exact (le_min hx hy).trans (u.quasiconcave hb (by linarith))

/-- The left endpoint `u.left α = inf [u]^α` belongs to `u.alphaCut α` for `α ∈ [0, 1]`. -/
theorem FuzzyInterval.left_mem_alphaCut (u : FuzzyInterval) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : u.left α ∈ u.alphaCut α := by
  have hne := u.nonempty_alphaCut hα
  rw [FuzzyInterval.left_def, FuzzyInterval.alphaCut_def] at *
  exact (u.isCompact_alphaCut α hα).sInf_mem hne

/-- The right endpoint `u.right α = sup [u]^α` belongs to `u.alphaCut α` for `α ∈ [0, 1]`. -/
theorem FuzzyInterval.right_mem_alphaCut (u : FuzzyInterval) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : u.right α ∈ u.alphaCut α := by
  have hne := u.nonempty_alphaCut hα
  rw [FuzzyInterval.right_def, FuzzyInterval.alphaCut_def] at *
  exact (u.isCompact_alphaCut α hα).sSup_mem hne

/-- Lower-bound property `u.left α ≤ x` for `x ∈ u.alphaCut α` and `α ∈ [0, 1]`. -/
theorem FuzzyInterval.left_le_of_mem (u : FuzzyInterval) {α x : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ u.alphaCut α) : u.left α ≤ x := by
  rw [FuzzyInterval.left_def, FuzzyInterval.alphaCut_def] at *
  exact csInf_le (u.isCompact_alphaCut α hα).bddBelow hx

/-- Upper-bound property `x ≤ u.right α` for `x ∈ u.alphaCut α` and `α ∈ [0, 1]`. -/
theorem FuzzyInterval.le_right_of_mem (u : FuzzyInterval) {α x : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ u.alphaCut α) : x ≤ u.right α := by
  rw [FuzzyInterval.right_def, FuzzyInterval.alphaCut_def] at *
  exact le_csSup (u.isCompact_alphaCut α hα).bddAbove hx

/-- Endpoint ordering `u.left α ≤ u.right α` for every `α ∈ [0, 1]`. -/
theorem FuzzyInterval.left_le_right (u : FuzzyInterval) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : u.left α ≤ u.right α :=
  u.left_le_of_mem hα (u.right_mem_alphaCut hα)

/-- Closed-interval representation `[ũ]^α = [ũ^L(α), ũ^R(α)]` for every `α ∈ [0, 1]`. -/
theorem FuzzyInterval.alphaCut_eq_Icc (u : FuzzyInterval) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : u.alphaCut α = Set.Icc (u.left α) (u.right α) :=
  Subset.antisymm (fun _ hx ↦ ⟨u.left_le_of_mem hα hx, u.le_right_of_mem hα hx⟩)
    ((u.convex_alphaCut hα).ordConnected.out (u.left_mem_alphaCut hα) (u.right_mem_alphaCut hα))

/-- Identification of `u.left α` when `u.alphaCut α = Set.Icc a b` with `a ≤ b`. -/
theorem FuzzyInterval.left_eq_of_alphaCut_eq_Icc (u : FuzzyInterval) {α a b : ℝ}
    (h : u.alphaCut α = Set.Icc a b) (hab : a ≤ b) : u.left α = a := by
  rw [FuzzyInterval.left_def, h, csInf_Icc hab]

/-- Identification of `u.right α` when `u.alphaCut α = Set.Icc a b` with `a ≤ b`. -/
theorem FuzzyInterval.right_eq_of_alphaCut_eq_Icc (u : FuzzyInterval) {α a b : ℝ}
    (h : u.alphaCut α = Set.Icc a b) (hab : a ≤ b) : u.right α = b := by
  rw [FuzzyInterval.right_def, h, csSup_Icc hab]

/-- Monotonicity of the left endpoint `u.left` on `[0, 1]`. -/
theorem FuzzyInterval.left_monotoneOn (u : FuzzyInterval) :
    MonotoneOn u.left (Set.Icc (0 : ℝ) 1) := fun _ hα _ hβ hαβ ↦
  u.left_le_of_mem hα (u.alphaCut_antitoneOn (Set.mem_Ici.mpr hα.1) (Set.mem_Ici.mpr hβ.1)
    hαβ (u.left_mem_alphaCut hβ))

/-- Antitonicity of the right endpoint `u.right` on `[0, 1]`. -/
theorem FuzzyInterval.right_antitoneOn (u : FuzzyInterval) :
    AntitoneOn u.right (Set.Icc (0 : ℝ) 1) := fun _ hα _ hβ hαβ ↦
  u.le_right_of_mem hα (u.alphaCut_antitoneOn (Set.mem_Ici.mpr hα.1) (Set.mem_Ici.mpr hβ.1)
    hαβ (u.right_mem_alphaCut hβ))

/-- Endpoint inequality `f^L(x, α) ≤ f^R(x, α)` for any fuzzy-valued function `f` and
level `α ∈ [0, 1]`. -/
theorem fuzzyLeft_le_fuzzyRight {X : Type*} (f : X → FuzzyInterval) (x : X) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : fuzzyLeft f x α ≤ fuzzyRight f x α := by
  rw [fuzzyLeft_apply, fuzzyRight_apply]; exact (f x).left_le_right hα

/-- Closed-interval formula `(f x).alphaCut α = [f^L(x, α), f^R(x, α)]` for `α ∈ [0, 1]`. -/
theorem fuzzyAlphaCut_eq_Icc_fuzzyLeft_fuzzyRight {X : Type*} (f : X → FuzzyInterval) (x : X)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (f x).alphaCut α = Set.Icc (fuzzyLeft f x α) (fuzzyRight f x α) := by
  rw [fuzzyLeft_apply, fuzzyRight_apply]; exact (f x).alphaCut_eq_Icc hα

/-! ### 2. Constructing Fuzzy Intervals from Continuous Monotone Endpoint Curves -/

/-- Supremum-over-levels membership function `sup {α ∈ [0, 1] | x ∈ [aL α, aR α]}` induced by
left and right endpoint curves `aL, aR : ℝ → ℝ`. -/
noncomputable def endpointMem (aL aR : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup {α ∈ Set.Icc (0 : ℝ) 1 | x ∈ Set.Icc (aL α) (aR α)}

private lemma endpointMem_mem_Icc (aL aR : ℝ → ℝ) (x : ℝ) :
    endpointMem aL aR x ∈ Set.Icc (0 : ℝ) 1 := by
  set S : Set ℝ := {α ∈ Set.Icc (0 : ℝ) 1 | x ∈ Set.Icc (aL α) (aR α)} with hS_def
  rw [endpointMem, ← hS_def]
  rcases S.eq_empty_or_nonempty with hEmpty | ⟨α₀, hα₀⟩
  · simp [hEmpty]
  · exact ⟨hα₀.1.1.trans (le_csSup ⟨1, fun _ hα ↦ hα.1.2⟩ hα₀),
      csSup_le ⟨α₀, hα₀⟩ fun _ hα ↦ hα.1.2⟩

private lemma endpointMem_superlevel_eq_Icc {aL aR : ℝ → ℝ}
    (haL_mono : MonotoneOn aL (Set.Icc (0 : ℝ) 1)) (haR_anti : AntitoneOn aR (Set.Icc (0 : ℝ) 1))
    (haL_cont : ContinuousOn aL (Set.Icc (0 : ℝ) 1))
    (haR_cont : ContinuousOn aR (Set.Icc (0 : ℝ) 1)) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    {x : ℝ | α ≤ endpointMem aL aR x} = Set.Icc (aL α) (aR α) := by
  have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
  ext x; rw [Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, fun hx ↦ le_csSup ⟨1, fun _ hβ ↦ hβ.1.2⟩ ⟨hα_Icc, hx⟩⟩
  set S : Set ℝ := {β ∈ Set.Icc (0 : ℝ) 1 | x ∈ Set.Icc (aL β) (aR β)} with hS_def
  have hne : S.Nonempty := by
    by_contra hEmpty; rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have h0 : endpointMem aL aR x = 0 := by rw [endpointMem, ← hS_def, hEmpty, Real.sSup_empty]
    linarith [hα.1, hx]
  have hS_eq : S = (Set.Icc (0 : ℝ) 1 ∩ aL ⁻¹' Set.Iic x) ∩
      (Set.Icc (0 : ℝ) 1 ∩ aR ⁻¹' Set.Ici x) := by ext β; simp [S]; tauto
  have hcomp : IsCompact S := IsCompact.of_isClosed_subset isCompact_Icc
    (hS_eq ▸ (haL_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).inter
      (haR_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)) (fun _ hβ ↦ hβ.1)
  have hsup : endpointMem aL aR x ∈ S := by rw [endpointMem, ← hS_def]; exact hcomp.sSup_mem hne
  exact ⟨(haL_mono hα_Icc hsup.1 hx).trans hsup.2.1, hsup.2.2.trans (haR_anti hα_Icc hsup.1 hx)⟩

private lemma quasiconcave_of_superlevel_eq_Icc {μ aL aR : ℝ → ℝ}
    (hμ : ∀ x, μ x ∈ Set.Icc (0 : ℝ) 1)
    (hcut : ∀ α ∈ Set.Ioc (0 : ℝ) 1, {x : ℝ | α ≤ μ x} = Set.Icc (aL α) (aR α)) :
    ∀ ⦃x y t : ℝ⦄, 0 ≤ t → t ≤ 1 → min (μ x) (μ y) ≤ μ ((1 - t) * x + t * y) := by
  intro x y t ht0 ht1
  set α := min (μ x) (μ y)
  have hα0 : 0 ≤ α := le_min (hμ x).1 (hμ y).1
  have hα1 : α ≤ 1 := (min_le_left _ _).trans (hμ x).2
  rcases eq_or_lt_of_le hα0 with h0 | hα_pos
  · exact h0 ▸ (hμ ((1 - t) * x + t * y)).1
  · have hEq := hcut α ⟨hα_pos, hα1⟩
    have hx_mem : x ∈ Set.Icc (aL α) (aR α) := by
      rw [← hEq, Set.mem_ofPred_eq]; exact min_le_left (μ x) (μ y)
    have hy_mem : y ∈ Set.Icc (aL α) (aR α) := by
      rw [← hEq, Set.mem_ofPred_eq]; exact min_le_right (μ x) (μ y)
    have hconv : (1 - t) * x + t * y ∈ Set.Icc (aL α) (aR α) :=
      ⟨by nlinarith [hx_mem.1, hy_mem.1], by nlinarith [hx_mem.2, hy_mem.2]⟩
    have hmem : (1 - t) * x + t * y ∈ {z : ℝ | α ≤ μ z} := hEq ▸ hconv
    exact hmem

private lemma fuzzyAlphaCut_eq_Icc_of_superlevel {μ aL aR : ℝ → ℝ}
    (hμ : ∀ x, μ x ∈ Set.Icc (0 : ℝ) 1)
    (haL_mono : MonotoneOn aL (Set.Icc (0 : ℝ) 1)) (haR_anti : AntitoneOn aR (Set.Icc (0 : ℝ) 1))
    (haL_cont : ContinuousOn aL (Set.Icc (0 : ℝ) 1))
    (haR_cont : ContinuousOn aR (Set.Icc (0 : ℝ) 1)) (hle : aL 1 ≤ aR 1)
    (hcut : ∀ α ∈ Set.Ioc (0 : ℝ) 1, {x : ℝ | α ≤ μ x} = Set.Icc (aL α) (aR α))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    fuzzyAlphaCut μ α = Set.Icc (aL α) (aR α) := by
  have hle_on : ∀ t ∈ Set.Icc (0 : ℝ) 1, aL t ≤ aR t := fun t ht ↦
    (haL_mono ht ⟨zero_le_one, le_rfl⟩ ht.2).trans
      (hle.trans (haR_anti ht ⟨zero_le_one, le_rfl⟩ ht.2))
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · rw [fuzzyAlphaCut_zero]
    refine Subset.antisymm (closure_minimal (Set.iUnion₂_subset fun β hβ ↦ ?_) isClosed_Icc) ?_
    · have hβ0 : 0 < β := hβ
      by_cases hβ1 : β ≤ 1
      · rw [hcut β ⟨hβ0, hβ1⟩]
        exact Set.Icc_subset_Icc (haL_mono ⟨le_rfl, zero_le_one⟩ ⟨hβ0.le, hβ1⟩ hβ0.le)
          (haR_anti ⟨le_rfl, zero_le_one⟩ ⟨hβ0.le, hβ1⟩ hβ0.le)
      · exact fun x hx ↦ False.elim (by linarith [(hμ x).2, show β ≤ μ x from hx])
    · intro x hx
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hneBot : (𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (zero_ne_one' ℝ)]; exact h0_mem)
      have htL : Tendsto aL (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (aL 0)) :=
        (haL_cont.continuousWithinAt h0_mem).tendsto.mono_left
          (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
      have htR : Tendsto aR (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (aR 0)) :=
        (haR_cont.continuousWithinAt h0_mem).tendsto.mono_left
          (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
      have htend : Tendsto (fun t ↦ max (aL t) (min x (aR t)))
          (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 x) := by
        have ht0 : Tendsto (fun t ↦ max (aL t) (min x (aR t)))
            (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (max (aL 0) (min x (aR 0)))) :=
          htL.max (tendsto_const_nhds.min htR)
        rwa [min_eq_left hx.2, max_eq_right hx.1] at ht0
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      refine Set.mem_biUnion ht.1 ?_
      rw [hcut t ⟨ht.1, ht.2.le⟩]
      exact ⟨le_max_left _ _, max_le (hle_on t ⟨ht.1.le, ht.2.le⟩) (min_le_right _ _)⟩
  · rw [fuzzyAlphaCut_of_ne_zero _ hα_pos.ne']
    exact hcut α ⟨hα_pos, hα.2⟩

/-- Build a `FuzzyInterval` whose `α`-cut for every `α ∈ [0, 1]` is `[aL α, aR α]`, given
continuous `MonotoneOn` left and `AntitoneOn` right endpoint curves on `[0, 1]` with
`aL 1 ≤ aR 1`. -/
noncomputable def FuzzyInterval.ofEndpoints (aL aR : ℝ → ℝ)
    (haL_mono : MonotoneOn aL (Set.Icc (0 : ℝ) 1)) (haR_anti : AntitoneOn aR (Set.Icc (0 : ℝ) 1))
    (haL_cont : ContinuousOn aL (Set.Icc (0 : ℝ) 1))
    (haR_cont : ContinuousOn aR (Set.Icc (0 : ℝ) 1)) (hle : aL 1 ≤ aR 1) : FuzzyInterval where
  mem := endpointMem aL aR
  mem_Icc := endpointMem_mem_Icc aL aR
  exists_mem_eq_one := by
    refine ⟨aL 1, le_antisymm (endpointMem_mem_Icc aL aR (aL 1)).2 ?_⟩
    have hEq := endpointMem_superlevel_eq_Icc haL_mono haR_anti haL_cont haR_cont
      ⟨zero_lt_one, le_rfl⟩
    have hmem : aL 1 ∈ {x : ℝ | (1 : ℝ) ≤ endpointMem aL aR x} := hEq ▸ ⟨le_rfl, hle⟩
    exact hmem
  quasiconcave := quasiconcave_of_superlevel_eq_Icc (endpointMem_mem_Icc aL aR)
    fun _ hα ↦ endpointMem_superlevel_eq_Icc haL_mono haR_anti haL_cont haR_cont hα
  isCompact_alphaCut α hα := by
    rw [fuzzyAlphaCut_eq_Icc_of_superlevel (endpointMem_mem_Icc aL aR) haL_mono haR_anti haL_cont
      haR_cont hle (fun _ hβ ↦ endpointMem_superlevel_eq_Icc haL_mono haR_anti haL_cont haR_cont hβ)
      hα]
    exact isCompact_Icc

/-- The `α`-cut of `FuzzyInterval.ofEndpoints` equals `Set.Icc (aL α) (aR α)` for `α ∈ [0, 1]`. -/
theorem FuzzyInterval.alphaCut_ofEndpoints (aL aR : ℝ → ℝ)
    (haL_mono : MonotoneOn aL (Set.Icc (0 : ℝ) 1)) (haR_anti : AntitoneOn aR (Set.Icc (0 : ℝ) 1))
    (haL_cont : ContinuousOn aL (Set.Icc (0 : ℝ) 1))
    (haR_cont : ContinuousOn aR (Set.Icc (0 : ℝ) 1))
    (hle : aL 1 ≤ aR 1) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (FuzzyInterval.ofEndpoints aL aR haL_mono haR_anti haL_cont haR_cont hle).alphaCut α =
      Set.Icc (aL α) (aR α) := by
  rw [FuzzyInterval.alphaCut_def]
  exact fuzzyAlphaCut_eq_Icc_of_superlevel (endpointMem_mem_Icc aL aR) haL_mono haR_anti haL_cont
    haR_cont hle (fun _ hβ ↦ endpointMem_superlevel_eq_Icc haL_mono haR_anti haL_cont haR_cont hβ)
    hα

/-- Left endpoint of `FuzzyInterval.ofEndpoints` at `α ∈ [0, 1]`. -/
theorem FuzzyInterval.left_ofEndpoints (aL aR : ℝ → ℝ)
    (haL_mono : MonotoneOn aL (Set.Icc (0 : ℝ) 1)) (haR_anti : AntitoneOn aR (Set.Icc (0 : ℝ) 1))
    (haL_cont : ContinuousOn aL (Set.Icc (0 : ℝ) 1))
    (haR_cont : ContinuousOn aR (Set.Icc (0 : ℝ) 1))
    (hle : aL 1 ≤ aR 1) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (FuzzyInterval.ofEndpoints aL aR haL_mono haR_anti haL_cont haR_cont hle).left α = aL α :=
  FuzzyInterval.left_eq_of_alphaCut_eq_Icc _
    (FuzzyInterval.alphaCut_ofEndpoints aL aR haL_mono haR_anti haL_cont haR_cont hle hα)
    ((haL_mono hα ⟨zero_le_one, le_rfl⟩ hα.2).trans
      (hle.trans (haR_anti hα ⟨zero_le_one, le_rfl⟩ hα.2)))

/-- Right endpoint of `FuzzyInterval.ofEndpoints` at `α ∈ [0, 1]`. -/
theorem FuzzyInterval.right_ofEndpoints (aL aR : ℝ → ℝ)
    (haL_mono : MonotoneOn aL (Set.Icc (0 : ℝ) 1)) (haR_anti : AntitoneOn aR (Set.Icc (0 : ℝ) 1))
    (haL_cont : ContinuousOn aL (Set.Icc (0 : ℝ) 1))
    (haR_cont : ContinuousOn aR (Set.Icc (0 : ℝ) 1))
    (hle : aL 1 ≤ aR 1) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (FuzzyInterval.ofEndpoints aL aR haL_mono haR_anti haL_cont haR_cont hle).right α = aR α :=
  FuzzyInterval.right_eq_of_alphaCut_eq_Icc _
    (FuzzyInterval.alphaCut_ofEndpoints aL aR haL_mono haR_anti haL_cont haR_cont hle hα)
    ((haL_mono hα ⟨zero_le_one, le_rfl⟩ hα.2).trans
      (hle.trans (haR_anti hα ⟨zero_le_one, le_rfl⟩ hα.2)))

/-! ### 3. Triangular Fuzzy Numbers, Figure 1, and Linear Fuzzy Functions -/

/-- Piecewise-linear membership function of the triangular fuzzy number `(u₁, u₂, u₃)` with
`u₁ ≤ u₂ ≤ u₃`, taking value `1` at `x = u₂` so degenerate crisp endpoints (`u₁ = u₂` or
`u₂ = u₃`) remain normal without zero-division artifacts. -/
noncomputable def triangularMem (u₁ u₂ u₃ x : ℝ) : ℝ :=
  if x = u₂ then 1
  else if u₁ ≤ x ∧ x < u₂ then (x - u₁) / (u₂ - u₁)
  else if u₂ < x ∧ x ≤ u₃ then (u₃ - x) / (u₃ - u₂)
  else 0

theorem triangularMem_def (u₁ u₂ u₃ x : ℝ) :
    triangularMem u₁ u₂ u₃ x =
      if x = u₂ then 1
      else if u₁ ≤ x ∧ x < u₂ then (x - u₁) / (u₂ - u₁)
      else if u₂ < x ∧ x ≤ u₃ then (u₃ - x) / (u₃ - u₂)
      else 0 := by rfl

@[simp]
theorem triangularMem_peak (u₁ u₂ u₃ : ℝ) : triangularMem u₁ u₂ u₃ u₂ = 1 := by
  simp [triangularMem]

/-- Left-ramp formula `triangularMem u₁ u₂ u₃ x = (x - u₁) / (u₂ - u₁)` when `u₁ < u₂` and
`x ∈ [u₁, u₂]`. -/
theorem triangularMem_left {u₁ u₂ u₃ x : ℝ} (h₁₂ : u₁ < u₂) (hx : x ∈ Set.Icc u₁ u₂) :
    triangularMem u₁ u₂ u₃ x = (x - u₁) / (u₂ - u₁) := by
  by_cases hxu : x = u₂
  · rw [hxu, triangularMem_peak, div_self (sub_ne_zero.mpr h₁₂.ne')]
  · simp [triangularMem, hxu, hx.1, lt_of_le_of_ne hx.2 hxu]

/-- Right-ramp formula `triangularMem u₁ u₂ u₃ x = (u₃ - x) / (u₃ - u₂)` when `u₂ < u₃` and
`x ∈ [u₂, u₃]`. -/
theorem triangularMem_right {u₁ u₂ u₃ x : ℝ} (h₂₃ : u₂ < u₃) (hx : x ∈ Set.Icc u₂ u₃) :
    triangularMem u₁ u₂ u₃ x = (u₃ - x) / (u₃ - u₂) := by
  by_cases hxu : x = u₂
  · rw [hxu, triangularMem_peak, div_self (sub_ne_zero.mpr h₂₃.ne')]
  · simp [triangularMem, hxu, not_lt.mpr hx.1, lt_of_le_of_ne hx.1 (Ne.symm hxu), hx.2]

/-- Vanishing of `triangularMem u₁ u₂ u₃ x` outside `[u₁, u₃]` when `u₁ ≤ u₂ ≤ u₃`. -/
theorem triangularMem_eq_zero_of_notMem {u₁ u₂ u₃ x : ℝ} (h₁₂ : u₁ ≤ u₂) (h₂₃ : u₂ ≤ u₃)
    (hx : x ∉ Set.Icc u₁ u₃) : triangularMem u₁ u₂ u₃ x = 0 := by
  have hx1 : x ≠ u₂ := fun h ↦ hx ⟨h ▸ h₁₂, h ▸ h₂₃⟩
  have hx2 : ¬ (u₁ ≤ x ∧ x < u₂) := fun h ↦ hx ⟨h.1, h.2.le.trans h₂₃⟩
  have hx3 : ¬ (u₂ < x ∧ x ≤ u₃) := fun h ↦ hx ⟨h₁₂.trans h.1.le, h.2⟩
  simp [triangularMem, hx1, hx2, hx3]

private lemma triangularMem_mem_Icc (u₁ u₂ u₃ x : ℝ) :
    triangularMem u₁ u₂ u₃ x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx0 : x = u₂
  · simp [triangularMem, hx0]
  · by_cases hx1 : u₁ ≤ x ∧ x < u₂
    · simp only [triangularMem, hx0, ↓reduceIte, hx1, and_self]
      have hpos : 0 < u₂ - u₁ := by linarith
      exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    · by_cases hx2 : u₂ < x ∧ x ≤ u₃
      · simp only [triangularMem, hx0, ↓reduceIte, hx1, hx2, and_self]
        have hpos : 0 < u₃ - u₂ := by linarith
        exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
      · simp [triangularMem, hx0, hx1, hx2]

private lemma triangularMem_superlevel_eq_Icc {u₁ u₂ u₃ α : ℝ}
    (h₁₂ : u₁ ≤ u₂) (h₂₃ : u₂ ≤ u₃) (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    {x : ℝ | α ≤ triangularMem u₁ u₂ u₃ x} =
      Set.Icc ((1 - α) * u₁ + α * u₂) ((1 - α) * u₃ + α * u₂) := by
  ext x; rw [Set.mem_ofPred_eq]
  by_cases hx0 : x = u₂
  · rw [hx0, triangularMem_peak]
    simp [hα.2, show (1 - α) * u₁ + α * u₂ ≤ u₂ by nlinarith [hα.2],
      show u₂ ≤ (1 - α) * u₃ + α * u₂ by nlinarith [hα.2]]
  · by_cases hx1 : u₁ ≤ x ∧ x < u₂
    · simp only [triangularMem, hx0, ↓reduceIte, hx1, and_self, Set.mem_Icc]
      rw [le_div_iff₀ (by linarith : 0 < u₂ - u₁)]
      exact ⟨fun h ↦ ⟨by linarith, by nlinarith [hα.2]⟩, fun h ↦ by linarith⟩
    · by_cases hx2 : u₂ < x ∧ x ≤ u₃
      · simp only [triangularMem, hx0, ↓reduceIte, hx1, hx2, and_self, Set.mem_Icc]
        rw [le_div_iff₀ (by linarith : 0 < u₃ - u₂)]
        exact ⟨fun h ↦ ⟨by nlinarith [hα.2], by linarith⟩, fun h ↦ by linarith⟩
      · simp only [triangularMem, hx0, ↓reduceIte, hx1, hx2, Set.mem_Icc]
        refine ⟨fun h ↦ absurd h (not_le_of_gt hα.1), fun h ↦ False.elim ?_⟩
        rcases lt_trichotomy x u₂ with hlt | heq | hgt
        · exact hx1 ⟨by nlinarith [h.1, hα.1, hα.2], hlt⟩
        · exact hx0 heq
        · exact hx2 ⟨hgt, by nlinarith [h.2, hα.1, hα.2]⟩

private lemma fuzzyAlphaCut_triangularMem {u₁ u₂ u₃ α : ℝ}
    (h₁₂ : u₁ ≤ u₂) (h₂₃ : u₂ ≤ u₃) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    fuzzyAlphaCut (triangularMem u₁ u₂ u₃) α =
      Set.Icc ((1 - α) * u₁ + α * u₂) ((1 - α) * u₃ + α * u₂) :=
  fuzzyAlphaCut_eq_Icc_of_superlevel (triangularMem_mem_Icc u₁ u₂ u₃)
    (fun _ _ _ _ h ↦ by nlinarith) (fun _ _ _ _ h ↦ by nlinarith)
    (by fun_prop) (by fun_prop) (by linarith)
    (fun _ hβ ↦ triangularMem_superlevel_eq_Icc h₁₂ h₂₃ hβ) hα

/-- Triangular fuzzy number `ũ = (u₁, u₂, u₃)` with `u₁ ≤ u₂ ≤ u₃` as a `FuzzyInterval`. -/
noncomputable def triangularFuzzyNumber (u₁ u₂ u₃ : ℝ) (h₁₂ : u₁ ≤ u₂) (h₂₃ : u₂ ≤ u₃) :
    FuzzyInterval where
  mem := triangularMem u₁ u₂ u₃
  mem_Icc := triangularMem_mem_Icc u₁ u₂ u₃
  exists_mem_eq_one := ⟨u₂, triangularMem_peak u₁ u₂ u₃⟩
  quasiconcave := quasiconcave_of_superlevel_eq_Icc (triangularMem_mem_Icc u₁ u₂ u₃)
    fun _ hα ↦ triangularMem_superlevel_eq_Icc h₁₂ h₂₃ hα
  isCompact_alphaCut α hα := by rw [fuzzyAlphaCut_triangularMem h₁₂ h₂₃ hα]; exact isCompact_Icc

@[simp]
theorem triangularFuzzyNumber_mem (u₁ u₂ u₃ : ℝ) (h₁₂ : u₁ ≤ u₂) (h₂₃ : u₂ ≤ u₃) :
    (triangularFuzzyNumber u₁ u₂ u₃ h₁₂ h₂₃).mem = triangularMem u₁ u₂ u₃ := by rfl

/-- Exact `α`-cut formula `[(1 - α) u₁ + α u₂, (1 - α) u₃ + α u₂]` for a triangular fuzzy number
with `u₁ ≤ u₂ ≤ u₃` and `α ∈ [0, 1]`. -/
theorem triangularFuzzyNumber_alphaCut (u₁ u₂ u₃ : ℝ) (h₁₂ : u₁ ≤ u₂) (h₂₃ : u₂ ≤ u₃)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (triangularFuzzyNumber u₁ u₂ u₃ h₁₂ h₂₃).alphaCut α =
      Set.Icc ((1 - α) * u₁ + α * u₂) ((1 - α) * u₃ + α * u₂) := by
  rw [FuzzyInterval.alphaCut_def]; exact fuzzyAlphaCut_triangularMem h₁₂ h₂₃ hα

/-- Left endpoint `ũ^L(α) = (1 - α) u₁ + α u₂` of a triangular fuzzy number for `α ∈ [0, 1]`. -/
theorem triangularFuzzyNumber_left (u₁ u₂ u₃ : ℝ) (h₁₂ : u₁ ≤ u₂) (h₂₃ : u₂ ≤ u₃)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (triangularFuzzyNumber u₁ u₂ u₃ h₁₂ h₂₃).left α = (1 - α) * u₁ + α * u₂ :=
  FuzzyInterval.left_eq_of_alphaCut_eq_Icc _
    (triangularFuzzyNumber_alphaCut u₁ u₂ u₃ h₁₂ h₂₃ hα) (by nlinarith [hα.1, hα.2])

/-- Right endpoint `ũ^R(α) = (1 - α) u₃ + α u₂` of a triangular fuzzy number for `α ∈ [0, 1]`. -/
theorem triangularFuzzyNumber_right (u₁ u₂ u₃ : ℝ) (h₁₂ : u₁ ≤ u₂) (h₂₃ : u₂ ≤ u₃)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (triangularFuzzyNumber u₁ u₂ u₃ h₁₂ h₂₃).right α = (1 - α) * u₃ + α * u₂ :=
  FuzzyInterval.right_eq_of_alphaCut_eq_Icc _
    (triangularFuzzyNumber_alphaCut u₁ u₂ u₃ h₁₂ h₂₃ hα) (by nlinarith [hα.1, hα.2])

/-- Concrete triangular fuzzy number `ũ = (1, 3, 6)` plotted at level `α = 3 / 5`. -/
noncomputable def figOneTFN : FuzzyInterval :=
  triangularFuzzyNumber 1 3 6 (by norm_num) (by norm_num)

/-- At `α = 3 / 5`, the `(1, 3, 6)` triangular fuzzy number has `α`-cut `[11 / 5, 21 / 5]`. -/
theorem figOneTFN_alphaCut : figOneTFN.alphaCut (3 / 5) = Set.Icc (11 / 5) (21 / 5) := by
  rw [figOneTFN, triangularFuzzyNumber_alphaCut 1 3 6 _ _ (by norm_num)]; norm_num

/-- Left endpoint `11 / 5` of `figOneTFN` at `α = 3 / 5`. -/
theorem figOneTFN_left : figOneTFN.left (3 / 5) = 11 / 5 := by
  rw [figOneTFN, triangularFuzzyNumber_left 1 3 6 _ _ (by norm_num)]; norm_num

/-- Right endpoint `21 / 5` of `figOneTFN` at `α = 3 / 5`. -/
theorem figOneTFN_right : figOneTFN.right (3 / 5) = 21 / 5 := by
  rw [figOneTFN, triangularFuzzyNumber_right 1 3 6 _ _ (by norm_num)]; norm_num

/-- Symmetric triangular fuzzy number `3̃ = (1, 3, 5)`. -/
noncomputable def fuzzyThree : FuzzyInterval :=
  triangularFuzzyNumber 1 3 5 (by norm_num) (by norm_num)

/-- Linear fuzzy-valued function `f̃(x) = 3̃ x₁ + x₂` on `ℝ²` with `3̃ = (1, 3, 5)`, whose support
and endpoints swap orientation when `x₁ < 0`. -/
noncomputable def fuzzyLinearExample (x : EuclideanSpace ℝ (Fin 2)) : FuzzyInterval :=
  if h : 0 ≤ x 0 then
    triangularFuzzyNumber (1 * x 0 + x 1) (3 * x 0 + x 1) (5 * x 0 + x 1)
      (by linarith) (by linarith)
  else
    triangularFuzzyNumber (5 * x 0 + x 1) (3 * x 0 + x 1) (1 * x 0 + x 1)
      (by linarith) (by linarith)

/-- For `x₁ ≥ 0` and `α ∈ [0, 1]`, `(fuzzyLinearExample x).alphaCut α =
[(1 + 2 α) x₁ + x₂, (5 - 2 α) x₁ + x₂]`. -/
theorem fuzzyLinearExample_alphaCut_of_nonneg {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 0)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (fuzzyLinearExample x).alphaCut α =
      Set.Icc ((1 + 2 * α) * x 0 + x 1) ((5 - 2 * α) * x 0 + x 1) := by
  simp only [fuzzyLinearExample, hx, ↓reduceDIte]
  rw [triangularFuzzyNumber_alphaCut _ _ _ _ _ hα]; congr 1 <;> ring

/-- For `x₁ < 0` and `α ∈ [0, 1]`, the endpoints swap: `(fuzzyLinearExample x).alphaCut α =
[(5 - 2 α) x₁ + x₂, (1 + 2 α) x₁ + x₂]`. -/
theorem fuzzyLinearExample_alphaCut_of_neg {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 < 0)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (fuzzyLinearExample x).alphaCut α =
      Set.Icc ((5 - 2 * α) * x 0 + x 1) ((1 + 2 * α) * x 0 + x 1) := by
  have hnot : ¬ 0 ≤ x 0 := not_le.mpr hx
  simp only [fuzzyLinearExample, hnot, ↓reduceDIte]
  rw [triangularFuzzyNumber_alphaCut _ _ _ _ _ hα]; congr 1 <;> ring

/-- Left and right endpoints of `fuzzyLinearExample` when `x₁ ≥ 0` and `α ∈ [0, 1]`. -/
theorem fuzzyLinearExample_endpoints_of_nonneg {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 0)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    fuzzyLeft fuzzyLinearExample x α = (1 + 2 * α) * x 0 + x 1 ∧
      fuzzyRight fuzzyLinearExample x α = (5 - 2 * α) * x 0 + x 1 := by
  rw [fuzzyLeft_apply, fuzzyRight_apply]
  have hcut := fuzzyLinearExample_alphaCut_of_nonneg hx hα
  have hle : (1 + 2 * α) * x 0 + x 1 ≤ (5 - 2 * α) * x 0 + x 1 := by nlinarith [hα.1, hα.2]
  exact ⟨FuzzyInterval.left_eq_of_alphaCut_eq_Icc _ hcut hle,
    FuzzyInterval.right_eq_of_alphaCut_eq_Icc _ hcut hle⟩

/-- Swapped left and right endpoints of `fuzzyLinearExample` when `x₁ < 0` and `α ∈ [0, 1]`. -/
theorem fuzzyLinearExample_endpoints_of_neg {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 < 0)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    fuzzyLeft fuzzyLinearExample x α = (5 - 2 * α) * x 0 + x 1 ∧
      fuzzyRight fuzzyLinearExample x α = (1 + 2 * α) * x 0 + x 1 := by
  rw [fuzzyLeft_apply, fuzzyRight_apply]
  have hcut := fuzzyLinearExample_alphaCut_of_neg hx hα
  have hle : (5 - 2 * α) * x 0 + x 1 ≤ (1 + 2 * α) * x 0 + x 1 := by nlinarith [hα.1, hα.2]
  exact ⟨FuzzyInterval.left_eq_of_alphaCut_eq_Icc _ hcut hle,
    FuzzyInterval.right_eq_of_alphaCut_eq_Icc _ hcut hle⟩

/-! ### 4. Fuzzy Invexity Bridges -/

/-- Endpoint invexity `IsInvexAtWRT` for every `α ∈ [0, 1]` implies `IsFuzzyInvexAtWRT`. -/
theorem isFuzzyInvexAtWRT_of_forall_isInvexAtWRT {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → FuzzyInterval}
    {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      IsInvexAtWRT X₀ (fun x ↦ fuzzyLeft f x α) u η ∧
      IsInvexAtWRT X₀ (fun x ↦ fuzzyRight f x α) u η) :
    IsFuzzyInvexAtWRT X₀ f u η := by
  rw [isFuzzyInvexAtWRT_iff]; intro α hα
  obtain ⟨hL, hR⟩ := h α hα; rw [isInvexAtWRT_iff] at hL hR
  exact ⟨hL.1, hR.1, fun x hx _ ↦ ⟨hL.2 x hx, hR.2 x hx⟩⟩

/-- When `η u u = 0`, `IsFuzzyInvexAtWRT X₀ f u η` is equivalent to scalar `IsInvexAtWRT` of
both endpoint functions `f^L(·, α)` and `f^R(·, α)` for every `α ∈ [0, 1]`. -/
theorem isFuzzyInvexAtWRT_iff_forall_isInvexAtWRT_of_diag_zero {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → FuzzyInterval}
    {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hη : η u u = 0) :
    IsFuzzyInvexAtWRT X₀ f u η ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        IsInvexAtWRT X₀ (fun x ↦ fuzzyLeft f x α) u η ∧
        IsInvexAtWRT X₀ (fun x ↦ fuzzyRight f x α) u η := by
  refine ⟨fun hf α hα ↦ ?_, isFuzzyInvexAtWRT_of_forall_isInvexAtWRT⟩
  rw [isFuzzyInvexAtWRT_iff] at hf; obtain ⟨hLL, hLR, hineq⟩ := hf α hα
  rw [isInvexAtWRT_iff, isInvexAtWRT_iff]
  refine ⟨⟨hLL, fun x hx ξ hξ ↦ ?_⟩, ⟨hLR, fun x hx ξ hξ ↦ ?_⟩⟩ <;> by_cases hxu : x = u
  · simp [hxu, hη]
  · exact (hineq x hx hxu).1 ξ hξ
  · simp [hxu, hη]
  · exact (hineq x hx hxu).2 ξ hξ

/-- Modifying `η` to vanish on the diagonal turns `IsFuzzyInvexAtWRT` on `X₀ \ {u}` into full
scalar `IsInvexAtWRT` on all of `X₀` for every `α ∈ [0, 1]`. -/
theorem IsFuzzyInvexAtWRT.isInvexAtWRT_updateDiag {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → FuzzyInterval}
    {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsFuzzyInvexAtWRT X₀ f u η) :
    let η' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x y ↦ by classical exact if x = y then 0 else η x y
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      IsInvexAtWRT X₀ (fun x ↦ fuzzyLeft f x α) u η' ∧
      IsInvexAtWRT X₀ (fun x ↦ fuzzyRight f x α) u η' := by
  classical
  dsimp only; rw [isFuzzyInvexAtWRT_iff] at hf; intro α hα
  obtain ⟨hLL, hLR, hineq⟩ := hf α hα; rw [isInvexAtWRT_iff, isInvexAtWRT_iff]
  refine ⟨⟨hLL, fun x hx ξ hξ ↦ ?_⟩, ⟨hLR, fun x hx ξ hξ ↦ ?_⟩⟩ <;> by_cases hxu : x = u
  · simp [hxu]
  · simpa [hxu] using (hineq x hx hxu).1 ξ hξ
  · simp [hxu]
  · simpa [hxu] using (hineq x hx hxu).2 ξ hξ

/-- Global fuzzy invexity `IsFuzzyInvexOn X₀ f` is equivalent to `IsFuzzyLLCOn X₀ f` together with
a common kernel `η` under which both `f^L(·, α)` and `f^R(·, α)` satisfy `IsInvexAtWRT` on `X₀` at
every `u ∈ X₀` and `α ∈ [0, 1]`. -/
theorem isFuzzyInvexOn_iff_exists_forall_isInvexAtWRT {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → FuzzyInterval} :
    IsFuzzyInvexOn X₀ f ↔
      IsFuzzyLLCOn X₀ f ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ u ∈ X₀, ∀ α ∈ Set.Icc (0 : ℝ) 1,
            IsInvexAtWRT X₀ (fun x ↦ fuzzyLeft f x α) u η ∧
            IsInvexAtWRT X₀ (fun x ↦ fuzzyRight f x α) u η := by
  rw [isFuzzyInvexOn_iff]
  refine ⟨fun ⟨hllc, η, hη⟩ ↦ ⟨hllc, ?_⟩, fun ⟨hllc, η, hη⟩ ↦
    ⟨hllc, η, fun u hu ↦ isFuzzyInvexAtWRT_of_forall_isInvexAtWRT (hη u hu)⟩⟩
  classical
  exact ⟨fun x y ↦ if x = y then 0 else η x y, fun u hu ↦ (hη u hu).isInvexAtWRT_updateDiag⟩

/-- Pointwise strict fuzzy invexity implies fuzzy invexity with respect to the same kernel `η`. -/
theorem IsStrictlyFuzzyInvexAtWRT.isFuzzyInvexAtWRT {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → FuzzyInterval}
    {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsStrictlyFuzzyInvexAtWRT X₀ f u η) : IsFuzzyInvexAtWRT X₀ f u η := by
  rw [isStrictlyFuzzyInvexAtWRT_iff] at h; rw [isFuzzyInvexAtWRT_iff]; intro α hα
  obtain ⟨hL, hR⟩ := h α hα; rw [isStrictlyInvexAtWRT_iff] at hL hR
  exact ⟨hL.1, hR.1, fun x hx hxu ↦
    ⟨fun ξL hξL ↦ (hL.2 x hx hxu ξL hξL).le, fun ξR hξR ↦ (hR.2 x hx hxu ξR hξR).le⟩⟩

/-- Global strict fuzzy invexity on `X₀` implies global fuzzy invexity on `X₀`. -/
theorem IsStrictlyFuzzyInvexOn.isFuzzyInvexOn {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → FuzzyInterval}
    (h : IsStrictlyFuzzyInvexOn X₀ f) : IsFuzzyInvexOn X₀ f := by
  rw [isStrictlyFuzzyInvexOn_iff] at h; rw [isFuzzyInvexOn_iff]
  exact ⟨h.1, let ⟨η, hη⟩ := h.2; ⟨η, fun u hu ↦ (hη u hu).isFuzzyInvexAtWRT⟩⟩

/-- Local Lipschitz continuity of a fuzzy-valued function `f` on `X₀` implies vector LLC of the
biobjective map `vmpAlphaObj f α` for every `α ∈ [0, 1]`. -/
theorem IsFuzzyLLCOn.isVectorLLCOn_vmpAlphaObj {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → FuzzyInterval}
    (hf : IsFuzzyLLCOn X₀ f) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsVectorLLCOn X₀ (vmpAlphaObj f α) := by
  rw [isFuzzyLLCOn_iff] at hf; rw [isVectorLLCOn_iff, Fin.forall_fin_two]; simpa using hf α hα

/-! ### 5. Biobjective `VMP_α` Dominance, Scalarization, and Nondominance Bridges -/

/-- Every `f̃`-nondominated solution of a fuzzy optimization problem is weakly `f̃`-nondominated. -/
theorem FuzzyOptProblem.IsFNondominated.isWeaklyFNondominated {n m r : ℕ}
    {P : FuzzyOptProblem n m r} {u : EuclideanSpace ℝ (Fin n)} (h : P.IsFNondominated u) :
    P.IsWeaklyFNondominated u := by
  rw [FuzzyOptProblem.isFNondominated_iff] at h; rw [FuzzyOptProblem.isWeaklyFNondominated_iff]
  refine ⟨h.1, ?_⟩
  rintro ⟨x, hx, hL | hR⟩
  · exact h.2 ⟨x, hx, fun α hα ↦ Or.inl (hL α hα)⟩
  · exact h.2 ⟨x, hx, fun α hα ↦ Or.inr (hR α hα)⟩

/-- Strict product dominance `vmpAlphaObj f α x < vmpAlphaObj f α u` is equivalent to the
two-branch endpoint strict/weak dominance condition on `(f^L(·, α), f^R(·, α))`. -/
theorem vmpAlphaObj_lt_iff {X : Type*} {f : X → FuzzyInterval} {α : ℝ} {x u : X} :
    vmpAlphaObj f α x < vmpAlphaObj f α u ↔
      (fuzzyLeft f x α < fuzzyLeft f u α ∧ fuzzyRight f x α ≤ fuzzyRight f u α) ∨
      (fuzzyLeft f x α ≤ fuzzyLeft f u α ∧ fuzzyRight f x α < fuzzyRight f u α) := by
  rw [Pi.lt_def, Pi.le_def, Fin.forall_fin_two, Fin.exists_fin_two]
  simp only [vmpAlphaObj_zero, vmpAlphaObj_one]
  exact ⟨fun ⟨⟨hL, hR⟩, h⟩ ↦ h.elim (fun hL' ↦ Or.inl ⟨hL', hR⟩) (fun hR' ↦ Or.inr ⟨hL, hR'⟩),
    fun h ↦ h.elim (fun ⟨hL, hR⟩ ↦ ⟨⟨hL.le, hR⟩, Or.inl hL⟩)
      (fun ⟨hL, hR⟩ ↦ ⟨⟨hL, hR.le⟩, Or.inr hR⟩)⟩

/-- Strong dominance `StronglyDominates (vmpAlphaObj f α x) (vmpAlphaObj f α u)` means strict
inequality on both left and right endpoints at level `α`. -/
theorem stronglyDominates_vmpAlphaObj_iff {X : Type*} {f : X → FuzzyInterval} {α : ℝ}
    {x u : X} :
    StronglyDominates (vmpAlphaObj f α x) (vmpAlphaObj f α u) ↔
      fuzzyLeft f x α < fuzzyLeft f u α ∧ fuzzyRight f x α < fuzzyRight f u α := by
  rw [stronglyDominates_fin_two]; simp only [vmpAlphaObj_zero, vmpAlphaObj_one]

/-- Identification of `scalarizedFuzzyObj f α lam` with `Multiobjective.weightedObj lam` applied
to `vmpAlphaObj f α`. -/
theorem scalarizedFuzzyObj_eq_weightedObj {X : Type*} (f : X → FuzzyInterval) (α : ℝ)
    (lam : Fin 2 → ℝ) : scalarizedFuzzyObj f α lam = weightedObj lam (vmpAlphaObj f α) := by
  ext x; rw [scalarizedFuzzyObj_apply, weightedObj_fin_two, vmpAlphaObj_zero, vmpAlphaObj_one]

/-- Characterization of `P.IsFNondominated u` via `vmpAlphaObj` dominance across `[0, 1]`. -/
theorem FuzzyOptProblem.isFNondominated_iff_vmpAlphaObj {n m r : ℕ}
    {P : FuzzyOptProblem n m r} {u : EuclideanSpace ℝ (Fin n)} :
    P.IsFNondominated u ↔
      u ∈ P.feasibleSet ∧ ∀ x ∈ P.feasibleSet, ∃ α ∈ Set.Icc (0 : ℝ) 1,
        ¬ (vmpAlphaObj P.obj α x < vmpAlphaObj P.obj α u) := by
  simp only [FuzzyOptProblem.isFNondominated_iff, vmpAlphaObj_lt_iff.symm]; push Not; rfl

/-- If `u` is `f̃`-nondominated, then for every feasible `x ∈ P.feasibleSet` there exists a level
`α ∈ [0, 1]` at which `x` does not Pareto-dominate `u` in `VMP_α`. -/
theorem FuzzyOptProblem.IsFNondominated.exists_alpha_not_dominates {n m r : ℕ}
    {P : FuzzyOptProblem n m r} {u x : EuclideanSpace ℝ (Fin n)}
    (h : P.IsFNondominated u) (hx : x ∈ P.feasibleSet) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, ¬ (vmpAlphaObj P.obj α x < vmpAlphaObj P.obj α u) :=
  (FuzzyOptProblem.isFNondominated_iff_vmpAlphaObj.mp h).2 x hx

/-- If `u` is weakly `f̃`-nondominated, then for every feasible `x ∈ P.feasibleSet` each uniform
endpoint dominance branch fails at some level `α ∈ [0, 1]`. -/
theorem FuzzyOptProblem.IsWeaklyFNondominated.exists_alpha_not_component_dominates {n m r : ℕ}
    {P : FuzzyOptProblem n m r} {u x : EuclideanSpace ℝ (Fin n)}
    (h : P.IsWeaklyFNondominated u) (hx : x ∈ P.feasibleSet) :
    (∃ α ∈ Set.Icc (0 : ℝ) 1,
      ¬ (fuzzyLeft P.obj x α < fuzzyLeft P.obj u α ∧
        fuzzyRight P.obj x α ≤ fuzzyRight P.obj u α)) ∧
    (∃ α ∈ Set.Icc (0 : ℝ) 1,
      ¬ (fuzzyLeft P.obj x α ≤ fuzzyLeft P.obj u α ∧
        fuzzyRight P.obj x α < fuzzyRight P.obj u α)) := by
  have hnot := (FuzzyOptProblem.isWeaklyFNondominated_iff.mp h).2
  exact ⟨by by_contra hL; push Not at hL; exact hnot ⟨x, hx, Or.inl hL⟩,
    by by_contra hR; push Not at hR; exact hnot ⟨x, hx, Or.inr hR⟩⟩

/-- If `u` is weakly `f̃`-nondominated, then for every feasible `x ∈ P.feasibleSet` there exists
`α ∈ [0, 1]` at which `x` does not strongly dominate `u` in `VMP_α`. -/
theorem FuzzyOptProblem.IsWeaklyFNondominated.exists_alpha_not_stronglyDominates {n m r : ℕ}
    {P : FuzzyOptProblem n m r} {u x : EuclideanSpace ℝ (Fin n)}
    (h : P.IsWeaklyFNondominated u) (hx : x ∈ P.feasibleSet) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1,
      ¬ StronglyDominates (vmpAlphaObj P.obj α x) (vmpAlphaObj P.obj α u) := by
  obtain ⟨⟨α, hα, hnotL⟩, _⟩ := h.exists_alpha_not_component_dominates hx
  exact ⟨α, hα, fun hdom ↦ hnotL ⟨(stronglyDominates_vmpAlphaObj_iff.mp hdom).1,
    (stronglyDominates_vmpAlphaObj_iff.mp hdom).2.le⟩⟩

/-- Under `α`-comonotone endpoint comparisons across `α, β ∈ [0, 1]`, any `f̃`-nondominated
solution `u` is Pareto efficient for `VMP_α` at every `α ∈ [0, 1]`. -/
theorem FuzzyOptProblem.IsFNondominated.isEfficient_vmpAlpha_of_comonotone {n m r : ℕ}
    {P : FuzzyOptProblem n m r} {u : EuclideanSpace ℝ (Fin n)} (h : P.IsFNondominated u)
    (hcomo : ∀ x ∈ P.feasibleSet, ∀ y ∈ P.feasibleSet,
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
        (fuzzyLeft P.obj x α ≤ fuzzyLeft P.obj y α ↔
          fuzzyLeft P.obj x β ≤ fuzzyLeft P.obj y β) ∧
        (fuzzyRight P.obj x α ≤ fuzzyRight P.obj y α ↔
          fuzzyRight P.obj x β ≤ fuzzyRight P.obj y β)) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1, IsEfficient P.feasibleSet (vmpAlphaObj P.obj α) u := by
  have hu : u ∈ P.feasibleSet := (FuzzyOptProblem.isFNondominated_iff.mp h).1
  intro α hα; refine ⟨hu, fun x hx hlt ↦ ?_⟩
  obtain ⟨β, hβ, hnotβ⟩ := h.exists_alpha_not_dominates hx; apply hnotβ
  have hxy := hcomo x hx u hu α hα β hβ
  have hyx := hcomo u hu x hx α hα β hβ
  rw [vmpAlphaObj_lt_iff] at hlt ⊢
  rcases hlt with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · exact Or.inl ⟨lt_of_le_not_ge (hxy.1.mp hL.le) (fun hge ↦ not_le_of_gt hL (hyx.1.mpr hge)),
      hxy.2.mp hR⟩
  · exact Or.inr ⟨hxy.1.mp hL,
      lt_of_le_not_ge (hxy.2.mp hR.le) (fun hge ↦ not_le_of_gt hR (hyx.2.mpr hge))⟩

/-- Under `α`-comonotone endpoint comparisons across `α, β ∈ [0, 1]`, any weakly `f̃`-nondominated
solution `u` is weakly Pareto efficient for `VMP_α` at every `α ∈ [0, 1]`. -/
theorem FuzzyOptProblem.IsWeaklyFNondominated.isWeaklyEfficient_vmpAlpha_of_comonotone {n m r : ℕ}
    {P : FuzzyOptProblem n m r} {u : EuclideanSpace ℝ (Fin n)} (h : P.IsWeaklyFNondominated u)
    (hcomo : ∀ x ∈ P.feasibleSet, ∀ y ∈ P.feasibleSet,
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
        (fuzzyLeft P.obj x α ≤ fuzzyLeft P.obj y α ↔
          fuzzyLeft P.obj x β ≤ fuzzyLeft P.obj y β) ∧
        (fuzzyRight P.obj x α ≤ fuzzyRight P.obj y α ↔
          fuzzyRight P.obj x β ≤ fuzzyRight P.obj y β)) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1, IsWeaklyEfficient P.feasibleSet (vmpAlphaObj P.obj α) u := by
  have hu : u ∈ P.feasibleSet := (FuzzyOptProblem.isWeaklyFNondominated_iff.mp h).1
  intro α hα; refine ⟨hu, fun x hx hdom ↦ ?_⟩
  obtain ⟨β, hβ, hnotβ⟩ := h.exists_alpha_not_stronglyDominates hx; apply hnotβ
  rw [stronglyDominates_vmpAlphaObj_iff] at hdom ⊢
  have hxy := hcomo x hx u hu α hα β hβ
  have hyx := hcomo u hu x hx α hα β hβ
  exact ⟨lt_of_le_not_ge (hxy.1.mp hdom.1.le) (fun hge ↦ not_le_of_gt hdom.1 (hyx.1.mpr hge)),
    lt_of_le_not_ge (hxy.2.mp hdom.2.le) (fun hge ↦ not_le_of_gt hdom.2 (hyx.2.mpr hge))⟩

/-- If `u` is Pareto efficient for `VMP_α` at every `α ∈ [0, 1]`, then `u` is an
`f̃`-nondominated solution of `P`. -/
theorem isFNondominated_of_forall_isEfficient_vmpAlpha {n m r : ℕ}
    {P : FuzzyOptProblem n m r} {u : EuclideanSpace ℝ (Fin n)}
    (h : ∀ α ∈ Set.Icc (0 : ℝ) 1, IsEfficient P.feasibleSet (vmpAlphaObj P.obj α) u) :
    P.IsFNondominated u := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [FuzzyOptProblem.isFNondominated_iff_vmpAlphaObj]
  exact ⟨(h 0 h0).mem, fun x hx ↦ ⟨0, h0, (h 0 h0).not_lt hx⟩⟩

/-- If `u` is Pareto efficient for `VMP_α` at some `α ∈ [0, 1]`, then `u` is a weakly
`f̃`-nondominated solution of `P`. -/
theorem isWeaklyFNondominated_of_exists_isEfficient_vmpAlpha {n m r : ℕ}
    {P : FuzzyOptProblem n m r} {u : EuclideanSpace ℝ (Fin n)}
    (h : ∃ α ∈ Set.Icc (0 : ℝ) 1, IsEfficient P.feasibleSet (vmpAlphaObj P.obj α) u) :
    P.IsWeaklyFNondominated u := by
  obtain ⟨α, hα, heff⟩ := h
  refine FuzzyOptProblem.IsFNondominated.isWeaklyFNondominated ?_
  rw [FuzzyOptProblem.isFNondominated_iff_vmpAlphaObj]
  exact ⟨heff.mem, fun x hx ↦ ⟨α, hα, heff.not_lt hx⟩⟩

/-- A feasible minimizer `u ∈ X` of `scalarizedFuzzyObj f α lam` with nonzero weight vector
`lam ∈ [0, 1]²`, `lam ≠ 0`, is weakly Pareto efficient for `VMP_α`. -/
theorem isWeaklyEfficient_vmpAlpha_of_isMinOn_scalarized {E : Type*} {X : Set E}
    {f : E → FuzzyInterval} {α : ℝ} {lam : Fin 2 → ℝ} {u : E}
    (hu : u ∈ X) (hlam : ∀ i : Fin 2, lam i ∈ Set.Icc (0 : ℝ) 1) (hlam_ne : lam ≠ 0)
    (hmin : IsMinOn (scalarizedFuzzyObj f α lam) X u) :
    IsWeaklyEfficient X (vmpAlphaObj f α) u := by
  rw [scalarizedFuzzyObj_eq_weightedObj] at hmin
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hlam_ne
  exact isWeaklyEfficient_of_isMinOn_weightedObj hu (fun i ↦ (hlam i).1)
    ⟨i₀, lt_of_le_of_ne (hlam i₀).1 (Ne.symm hi₀)⟩ hmin

/-- A feasible minimizer `u ∈ X` of `scalarizedFuzzyObj f α lam` with strictly positive weights
`lam ∈ (0, 1)²` is Pareto efficient for `VMP_α`. -/
theorem isEfficient_vmpAlpha_of_isMinOn_scalarized_pos {E : Type*} {X : Set E}
    {f : E → FuzzyInterval} {α : ℝ} {lam : Fin 2 → ℝ} {u : E}
    (hu : u ∈ X) (hlam : ∀ i : Fin 2, lam i ∈ Set.Ioo (0 : ℝ) 1)
    (hmin : IsMinOn (scalarizedFuzzyObj f α lam) X u) :
    IsEfficient X (vmpAlphaObj f α) u := by
  rw [scalarizedFuzzyObj_eq_weightedObj] at hmin
  exact isEfficient_of_isMinOn_weightedObj hu (fun i ↦ (hlam i).1) hmin

/-- A unique feasible minimizer `u ∈ X` of `scalarizedFuzzyObj f α lam` with weights
`lam ∈ [0, 1]²` is Pareto efficient for `VMP_α` (including when `lam = 0`, in which case
uniqueness forces `X = {u}`). -/
theorem isEfficient_vmpAlpha_of_unique_isMinOn_scalarized {E : Type*} {X : Set E}
    {f : E → FuzzyInterval} {α : ℝ} {lam : Fin 2 → ℝ} {u : E}
    (hu : u ∈ X) (hlam : ∀ i : Fin 2, lam i ∈ Set.Icc (0 : ℝ) 1)
    (hmin : IsMinOn (scalarizedFuzzyObj f α lam) X u)
    (huniq : ∀ x ∈ X, IsMinOn (scalarizedFuzzyObj f α lam) X x → x = u) :
    IsEfficient X (vmpAlphaObj f α) u := by
  simp only [scalarizedFuzzyObj_eq_weightedObj] at hmin huniq
  exact isEfficient_of_unique_isMinOn_weightedObj hu (fun i ↦ (hlam i).1) hmin huniq

end Papers.arxiv_2603_00125
