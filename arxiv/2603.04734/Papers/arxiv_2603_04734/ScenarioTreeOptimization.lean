module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Mastropietro, Vyacheslav Kungurtsev,
   "Multistage Stochastic Programming for Rare Event Risk Mitigation in Power Systems
   Management", arXiv:2603.04734 (v2), https://arxiv.org/abs/2603.04734v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.SampleAverage
public import PaperLib.Statistics.TimeSeries.ARMAFilter
public import PaperLib.Statistics.TimeSeries.GaussianLinearProcess
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2603_04734.ProblemFormulation

import Mathlib.Algebra.Ring.GeomSum

/-!
# Scenario Tree Optimization and Stationary AR(2) Wind Model

Formalization of scenario-tree combinatorics, automatic non-anticipativity, the Eq. (3)--(4)
scenario-tree Sample Average Approximation (SAA) reformulation, finite-sample concentration bounds,
and the stationary Gaussian AR(2) wind-power difference process for `arXiv:2603.04734v2`.

## Main declarations

- `TreeNode`, `Scenario`, `rootNode`, `childNode`, `parentNode`, `scenarioPrefix`,
  `treeFiltration`, `card_treeNode`, `card_treeNode_mul_one_sub`, `card_scenario`,
  `paper_tree_card`, `paper_scenario_card`, `paper_tree_variable_count`: scenario tree structure,
  automatic non-anticipativity, and exact node/scenario/variable counts.
- `planOfTree`, `processOfTree`, `TreeBinary`, `TreeSingleState`, `TreeTemporal`,
  `TreeHardPower`, `IsTreeFeasible`, `treeEmpiricalCost`,
  `treeEmpiricalCost_eq_saaIndexedObjective`, `treeEmpiricalCost_eq_expectedTotalCost`,
  `isStochasticFeasiblePolicy_of_isTreeFeasible`, `iid_all_scenarios_satisfy_le_exp`,
  `iid_finite_policy_class_chance_guarantee`: Eq. (3)--(4) scenario-tree LP/MILP formulation,
  conservativeness over the chance constraint, and finite-sample concentration bounds.
- `ar2Companion`, `isExpStableMatrix_ar2Companion`, `ar2Poly`, `ar2TransferCoeff`,
  `tsum_ar2TransferCoeff`, `ar2WindDiffProcess`, `ar2WindDiffProcess_recurrence_ae`,
  `ar2Innovation_indepFun_past`, `cov_ar2WindDiffProcess_innovation`: stationary causal AR(2)
  wind-power difference model $Z_t = 0.90 Z_{t-1} + 0.05 Z_{t-2} + \varepsilon_t$.

## Source correspondence

Anchored to `main_withbib.tex` (`arXiv:2603.04734v2`),
Sections 3, 4.1, and 4.2:
- Section 3: Eq. (3)--(4), tree node/scenario counts, and concentration
  remark (line 182).
- Section 4.1: stationary AR(2) wind-difference model
  (line 313) and 5-stage branching setup ($H = 5, B = 20$).
- Section 4.2: constraint matrix size and MILP counts (lines 354--355;
  line 354 gives $4V = 673{,}684$ binary variables while line 355 writes `637,684` columns,
  disambiguated by `paper_tree_variable_count`).
-/

public section

open MeasureTheory Filter Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory Matrix Topology

namespace Papers.arxiv_2603_04734

/-! ### 1. Scenario tree combinatorics and non-anticipativity -/

section ScenarioTreeCombinatorics

/-- A node in a regular scenario tree of horizon `H` and branching factor `B`: a stage `h : Fin H`
paired with the `h`-step branch path `Fin h.val → Fin B` from the root. -/
abbrev TreeNode (H B : ℕ) : Type := Σ h : Fin H, (Fin h.val → Fin B)

/-- A full scenario leaf in a regular scenario tree of horizon `H` and branching factor `B`,
indexed by the `H - 1` branch transitions across consecutive stages. -/
abbrev Scenario (H B : ℕ) : Type := Fin (H - 1) → Fin B

/-- Extensionality principle for `TreeNode H B` (matching stage index and branch path). -/
lemma treeNode_ext {H B : ℕ} {m n : TreeNode H B} (h1 : m.1 = n.1)
    (h2 : ∀ (i : ℕ) (hm : i < m.1.val) (hn : i < n.1.val),
      m.2 ⟨i, hm⟩ = n.2 ⟨i, hn⟩) : m = n := by
  rcases m with ⟨⟨hm, hmlt⟩, pm⟩
  rcases n with ⟨⟨hn, hnlt⟩, pn⟩
  have hval : hm = hn := congrArg Fin.val h1
  subst hval
  refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ h2 i.val i.isLt i.isLt))

/-- The unique root node at stage `0` for horizon `H > 0`. -/
@[expose] def rootNode {H B : ℕ} (hH : 0 < H) : TreeNode H B :=
  ⟨⟨0, hH⟩, Fin.elim0⟩

/-- The `b`-th child of a non-leaf node `n` at stage `n.1.val + 1 < H`. -/
@[expose] def childNode {H B : ℕ} (n : TreeNode H B) (hn : n.1.val + 1 < H) (b : Fin B) :
    TreeNode H B :=
  ⟨⟨n.1.val + 1, hn⟩, Fin.snoc n.2 b⟩

theorem childNode_def {H B : ℕ} (n : TreeNode H B) (hn : n.1.val + 1 < H) (b : Fin B) :
    childNode n hn b = ⟨⟨n.1.val + 1, hn⟩, Fin.snoc n.2 b⟩ :=
  rfl

@[simp]
theorem childNode_fst {H B : ℕ} (n : TreeNode H B) (hn : n.1.val + 1 < H) (b : Fin B) :
    (childNode n hn b).1 = ⟨n.1.val + 1, hn⟩ :=
  rfl

@[simp]
theorem childNode_snd {H B : ℕ} (n : TreeNode H B) (hn : n.1.val + 1 < H) (b : Fin B) :
    (childNode n hn b).2 = Fin.snoc n.2 b :=
  rfl

/-- The unique parent of a non-root node `n` at stage `0 < n.1.val`. -/
def parentNode {H B : ℕ} (n : TreeNode H B) : TreeNode H B :=
  ⟨⟨n.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.1.isLt⟩,
    fun i : Fin (n.1.val - 1) ↦ n.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩⟩

/-- Taking the parent of `childNode n hn b` recovers `n`. -/
@[simp]
theorem parentNode_childNode {H B : ℕ} (n : TreeNode H B) (hn : n.1.val + 1 < H) (b : Fin B) :
    parentNode (childNode n hn b) = n := by
  refine treeNode_ext (Fin.ext (by simp [parentNode, childNode])) fun i hm hn' ↦ ?_
  change Fin.snoc (α := fun _ : Fin (n.1.val + 1) ↦ Fin B) n.2 b ⟨i, by omega⟩ = n.2 ⟨i, hn'⟩
  have hcast : (⟨i, by omega⟩ : Fin (n.1.val + 1)) = (⟨i, hn'⟩ : Fin n.1.val).castSucc :=
    Fin.ext rfl
  rw [hcast, Fin.snoc_castSucc]

/-- Injectivity of `childNode` in the `(parent, branch)` pair. -/
theorem childNode_injective {H B : ℕ} {n₁ n₂ : TreeNode H B}
    {h₁ : n₁.1.val + 1 < H} {h₂ : n₂.1.val + 1 < H} {b₁ b₂ : Fin B}
    (heq : childNode n₁ h₁ b₁ = childNode n₂ h₂ b₂) : n₁ = n₂ ∧ b₁ = b₂ := by
  have hp : n₁ = n₂ := by
    have hpar := congrArg parentNode heq
    simpa [parentNode_childNode] using hpar
  subst hp
  have hb : b₁ = b₂ := by
    have hlast := congrArg (fun x : TreeNode H B ↦
      if hlt : n₁.1.val < x.1.val then x.2 ⟨n₁.1.val, hlt⟩ else b₁) heq
    split_ifs at hlast with hlt1 hlt2
    · have hidx : ∀ (h : n₁.1.val + 1 < H) (b : Fin B)
          (hlt : n₁.1.val < (childNode n₁ h b).1.val),
          (childNode n₁ h b).2 ⟨n₁.1.val, hlt⟩ = b := fun h b hlt ↦ by
        change Fin.snoc (α := fun _ : Fin (n₁.1.val + 1) ↦ Fin B) n₁.2 b
            (Fin.last n₁.1.val) = b
        exact Fin.snoc_last (α := fun _ : Fin (n₁.1.val + 1) ↦ Fin B) b n₁.2
      rwa [hidx h₁ b₁ hlt1, hidx h₂ b₂ hlt2] at hlast
    · exfalso; exact hlt2 (by simp [childNode])
    · exfalso; exact hlt1 (by simp [childNode])
    · exfalso; exact hlt1 (by simp [childNode])
  exact ⟨rfl, hb⟩

/-- The tree node visited by scenario `s` at stage `h : Fin H`. -/
@[expose] def scenarioPrefix {H B : ℕ} (s : Scenario H B) (h : Fin H) : TreeNode H B :=
  ⟨h, fun i : Fin h.val ↦ s ⟨i.val, by omega⟩⟩

theorem scenarioPrefix_def {H B : ℕ} (s : Scenario H B) (h : Fin H) :
    scenarioPrefix s h = ⟨h, fun i : Fin h.val ↦ s ⟨i.val, by omega⟩⟩ :=
  rfl

@[simp]
theorem scenarioPrefix_zero {H B : ℕ} (hH : 0 < H) (s : Scenario H B) :
    scenarioPrefix s ⟨0, hH⟩ = rootNode hH :=
  treeNode_ext rfl fun _ hm _ ↦ (Nat.not_lt_zero _ hm).elim

@[simp]
theorem scenarioPrefix_succ {H B : ℕ} (s : Scenario H B) {h : ℕ} (h1 : h + 1 < H) :
    scenarioPrefix s ⟨h + 1, h1⟩ =
      childNode (scenarioPrefix s ⟨h, Nat.lt_of_succ_lt h1⟩) h1 (s ⟨h, by omega⟩) := by
  refine treeNode_ext (Fin.ext rfl) fun i hm hn ↦ ?_
  have hn' : i < h + 1 := by simpa [childNode, scenarioPrefix] using hn
  have hle : i ≤ h := Nat.lt_succ_iff.mp hn'
  change s ⟨i, by omega⟩ =
    Fin.snoc (α := fun _ : Fin (h + 1) ↦ Fin B)
      (fun j : Fin h ↦ s ⟨j.val, by omega⟩) (s ⟨h, by omega⟩) ⟨i, hn'⟩
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · have hcast : (⟨i, hn'⟩ : Fin (h + 1)) = (⟨i, hlt⟩ : Fin h).castSucc := Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc]
  · have hlast : (⟨i, hn'⟩ : Fin (h + 1)) = Fin.last h := Fin.ext heq
    rw [hlast, Fin.snoc_last]
    congr 1
    exact Fin.ext heq

/-- Non-anticipativity on the scenario tree: two scenarios agreeing on stages `< h` visit the
exact same node at stage `h`. -/
theorem scenarioPrefix_eq_of_prefix_eq {H B : ℕ} {s₁ s₂ : Scenario H B} {h : Fin H}
    (heq : ∀ k : Fin (H - 1), k.val < h.val → s₁ k = s₂ k) :
    scenarioPrefix s₁ h = scenarioPrefix s₂ h :=
  treeNode_ext rfl fun i hm _ ↦ heq ⟨i, by omega⟩ hm

/-- Exact characterization of shared tree nodes at stage `h`: equality of prefixes up to `h`. -/
theorem scenarioPrefix_eq_iff {H B : ℕ} (s₁ s₂ : Scenario H B) (h : Fin H) :
    scenarioPrefix s₁ h = scenarioPrefix s₂ h ↔
      ∀ k : Fin (H - 1), k.val < h.val → s₁ k = s₂ k := by
  constructor
  · intro heq k hk
    have hi := congrArg (fun x : TreeNode H B ↦
      if hlt : k.val < x.1.val then x.2 ⟨k.val, hlt⟩ else s₁ k) heq
    split_ifs at hi with hlt1 hlt2
    · exact hi
    · exfalso; exact hlt2 (by simpa [scenarioPrefix] using hk)
    · exfalso; exact hlt1 (by simpa [scenarioPrefix] using hk)
    · exfalso; exact hlt1 (by simpa [scenarioPrefix] using hk)
  · exact scenarioPrefix_eq_of_prefix_eq

/-- When `0 < B`, every node of `TreeNode H B` is visited by at least one scenario `s`. -/
theorem exists_scenario_of_treeNode {H B : ℕ} (hB : 0 < B) (n : TreeNode H B) :
    ∃ s : Scenario H B, scenarioPrefix s n.1 = n := by
  let b0 : Fin B := ⟨0, hB⟩
  refine ⟨fun k ↦ if hk : k.val < n.1.val then n.2 ⟨k.val, hk⟩ else b0, ?_⟩
  refine treeNode_ext rfl fun i hm hn ↦ ?_
  change (if hk : i < n.1.val then n.2 ⟨i, hk⟩ else b0) = n.2 ⟨i, hn⟩
  simp [hn]

/-- Canonical discrete filtration on `Scenario H B` generated at stage `h` by `scenarioPrefix · h`.
-/
def treeFiltration (H B : ℕ) :
    @Filtration (Scenario H B) (Fin H) _ MeasurableSpace.pi where
  seq h := MeasurableSpace.comap
    (fun s : Scenario H B ↦ fun i : Fin h.val ↦ s ⟨i.val, by omega⟩) ⊤
  mono' _ _ hh A hA := by
    rcases hA with ⟨S, _, rfl⟩
    refine ⟨(fun p : Fin _ → Fin B ↦ fun i ↦ p ⟨i.val, lt_of_lt_of_le i.isLt hh⟩) ⁻¹' S,
      trivial, rfl⟩
  le' _ A _ := A.toFinite.measurableSet

/-- Exact node cardinality formula `Fintype.card (TreeNode H B) = ∑ h : Fin H, B ^ h.val`. -/
theorem card_treeNode (H B : ℕ) :
    Fintype.card (TreeNode H B) = ∑ h : Fin H, B ^ h.val := by
  simp only [TreeNode, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]

/-- Geometric-series identity `(1 - B) * V = 1 - B ^ H` for the scenario-tree node count. -/
theorem card_treeNode_mul_one_sub (H B : ℕ) :
    (1 - (B : ℤ)) * (Fintype.card (TreeNode H B) : ℤ) = 1 - (B : ℤ) ^ H := by
  rw [card_treeNode]
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun h : ℕ ↦ (B : ℤ) ^ h)]
  have hgeom := geom_sum_mul (B : ℤ) H
  linarith

/-- Exact scenario (leaf) cardinality `Fintype.card (Scenario H B) = B ^ (H - 1)`. -/
theorem card_scenario (H B : ℕ) :
    Fintype.card (Scenario H B) = B ^ (H - 1) := by
  simp only [Scenario, Fintype.card_fun, Fintype.card_fin]

/-- Paper node count (`H = 5, B = 20`): `V = 168421`. -/
theorem paper_tree_card : Fintype.card (TreeNode 5 20) = 168421 := by
  rw [card_treeNode, Fin.sum_univ_five]
  norm_num

/-- Paper scenario count (`H = 5, B = 20`): `S = 160000`. -/
theorem paper_scenario_card : Fintype.card (Scenario 5 20) = 160000 := by
  rw [card_scenario]
  norm_num

/-- Paper binary decision variable count (`H = 5, B = 20`): `4 * V = 673684 ≠ 637684` (recording
the digit transposition in Section 4.2 of the source). -/
theorem paper_tree_variable_count :
    4 * Fintype.card (TreeNode 5 20) = 673684 ∧ 4 * Fintype.card (TreeNode 5 20) ≠ 637684 := by
  rw [paper_tree_card]
  omega

end ScenarioTreeCombinatorics

/-! ### 2. Scenario-tree optimization problem (Eq. 3--4) and concentration -/

section ScenarioTreeOptimization

/-- Scenario-path decision plan induced by tree-indexed node decisions `x`. -/
@[expose] def planOfTree {H B : ℕ} (x : TreeNode H B → Fin 4 → ℝ) (s : Scenario H B) (h : Fin H) :
    Fin 4 → ℝ :=
  x (scenarioPrefix s h)

theorem planOfTree_def {H B : ℕ} (x : TreeNode H B → Fin 4 → ℝ) :
    planOfTree x = fun s h ↦ x (scenarioPrefix s h) :=
  rfl

@[simp, grind =]
theorem planOfTree_apply {H B : ℕ} (x : TreeNode H B → Fin 4 → ℝ) (s : Scenario H B) (h : Fin H) :
    planOfTree x s h = x (scenarioPrefix s h) :=
  rfl

/-- Scenario-indexed process `h ↦ s ↦ f (scenarioPrefix s h)` induced by a tree quantity `f`. -/
@[expose] def processOfTree {H B : ℕ} (f : TreeNode H B → ℝ) (h : Fin H) (s : Scenario H B) : ℝ :=
  f (scenarioPrefix s h)

theorem processOfTree_def {H B : ℕ} (f : TreeNode H B → ℝ) :
    processOfTree f = fun h s ↦ f (scenarioPrefix s h) :=
  rfl

@[simp, grind =]
theorem processOfTree_apply {H B : ℕ} (f : TreeNode H B → ℝ) (h : Fin H) (s : Scenario H B) :
    processOfTree f h s = f (scenarioPrefix s h) :=
  rfl

/-- Any tree-indexed decision `x` induces a policy automatically `IsNonAnticipative` with respect
to `treeFiltration H B`. -/
theorem isNonAnticipative_planOfTree {H B : ℕ} (x : TreeNode H B → Fin 4 → ℝ) :
    IsNonAnticipative (treeFiltration H B) (fun h s ↦ planOfTree x s h) := by
  intro h
  refine Measurable.stronglyMeasurable ?_
  have hcomp : (fun s : Scenario H B ↦ planOfTree x s h) =
      (fun p : Fin h.val → Fin B ↦ x ⟨h, p⟩) ∘
        (fun s : Scenario H B ↦ fun i : Fin h.val ↦ s ⟨i.val, by omega⟩) :=
    rfl
  change Measurable[treeFiltration H B h] (fun s : Scenario H B ↦ planOfTree x s h)
  rw [hcomp]
  have hm1 : @Measurable (Fin h.val → Fin B) (Fin 4 → ℝ) ⊤ inferInstance
      (fun p : Fin h.val → Fin B ↦ x ⟨h, p⟩) := fun _ _ ↦ trivial
  exact hm1.comp ((@measurable_iff_comap_le (Scenario H B) (Fin h.val → Fin B)
    (treeFiltration H B h) ⊤ _).mpr le_rfl)

/-- Node-wise binary constraint on tree decisions. -/
@[expose] def TreeBinary {H B : ℕ} (x : TreeNode H B → Fin 4 → ℝ) : Prop :=
  ∀ (n : TreeNode H B) (j : Fin 4), x n j = 0 ∨ x n j = 1

theorem treeBinary_def {H B : ℕ} (x : TreeNode H B → Fin 4 → ℝ) :
    TreeBinary x ↔ ∀ (n : TreeNode H B) (j : Fin 4), x n j = 0 ∨ x n j = 1 :=
  Iff.rfl

@[simp, grind =]
theorem treeBinary_iff {H B : ℕ} (x : TreeNode H B → Fin 4 → ℝ) :
    TreeBinary x ↔ ∀ (n : TreeNode H B) (j : Fin 4), x n j = 0 ∨ x n j = 1 :=
  Iff.rfl

/-- Node-wise single-state constraint on tree decisions. -/
@[expose] def TreeSingleState {H B : ℕ} (x : TreeNode H B → Fin 4 → ℝ) : Prop :=
  ∀ n : TreeNode H B, ∑ j : Fin 4, x n j = 1

theorem treeSingleState_def {H B : ℕ} (x : TreeNode H B → Fin 4 → ℝ) :
    TreeSingleState x ↔ ∀ n : TreeNode H B, ∑ j : Fin 4, x n j = 1 :=
  Iff.rfl

@[simp, grind =]
theorem treeSingleState_iff {H B : ℕ} (x : TreeNode H B → Fin 4 → ℝ) :
    TreeSingleState x ↔ ∀ n : TreeNode H B, ∑ j : Fin 4, x n j = 1 :=
  Iff.rfl

/-- Parent-child temporal feasibility across all edges of a scenario tree. -/
@[expose] def TreeTemporal {H B : ℕ} (x : TreeNode H B → Fin 4 → ℝ) : Prop :=
  ∀ (n : TreeNode H B) (hn : n.1.val + 1 < H) (b : Fin B),
    let c := childNode n hn b
    x n 0 ≤ x c 0 + x c 1 ∧
      x n 1 ≤ x c 2 + x c 3 ∧
      x n 2 ≤ x c 2 + x c 3 ∧
      x n 3 ≤ x c 0 + x c 1

theorem treeTemporal_def {H B : ℕ} (x : TreeNode H B → Fin 4 → ℝ) :
    TreeTemporal x ↔
      ∀ (n : TreeNode H B) (hn : n.1.val + 1 < H) (b : Fin B),
        let c := childNode n hn b
        x n 0 ≤ x c 0 + x c 1 ∧ x n 1 ≤ x c 2 + x c 3 ∧
          x n 2 ≤ x c 2 + x c 3 ∧ x n 3 ≤ x c 0 + x c 1 :=
  Iff.rfl

@[simp, grind =]
theorem treeTemporal_iff {H B : ℕ} (x : TreeNode H B → Fin 4 → ℝ) :
    TreeTemporal x ↔
      ∀ (n : TreeNode H B) (hn : n.1.val + 1 < H) (b : Fin B),
        let c := childNode n hn b
        x n 0 ≤ x c 0 + x c 1 ∧ x n 1 ≤ x c 2 + x c 3 ∧
          x n 2 ≤ x c 2 + x c 3 ∧ x n 3 ≤ x c 0 + x c 1 :=
  Iff.rfl

/-- Hard-constraint substitution (Eq. (4)): `p_h(n) * x^3(n) = p_h(n)` at every node `n`. -/
@[expose] def TreeHardPower {H B : ℕ} (pMax : ℝ) (D W : TreeNode H B → ℝ)
    (x : TreeNode H B → Fin 4 → ℝ) : Prop :=
  ∀ n : TreeNode H B, coalPower pMax (D n) (W n) * x n 2 = coalPower pMax (D n) (W n)

theorem treeHardPower_def {H B : ℕ} (pMax : ℝ) (D W : TreeNode H B → ℝ)
    (x : TreeNode H B → Fin 4 → ℝ) :
    TreeHardPower pMax D W x ↔
      ∀ n : TreeNode H B, coalPower pMax (D n) (W n) * x n 2 = coalPower pMax (D n) (W n) :=
  Iff.rfl

@[simp, grind =]
theorem treeHardPower_iff {H B : ℕ} (pMax : ℝ) (D W : TreeNode H B → ℝ)
    (x : TreeNode H B → Fin 4 → ℝ) :
    TreeHardPower pMax D W x ↔
      ∀ n : TreeNode H B, coalPower pMax (D n) (W n) * x n 2 = coalPower pMax (D n) (W n) :=
  Iff.rfl

/-- Complete scenario-tree feasibility combining binary, single-state, temporal, and Eq. (4) hard
power constraints across all tree nodes. -/
@[expose] def IsTreeFeasible (H B : ℕ) (pMax : ℝ) (D W : TreeNode H B → ℝ)
    (x : TreeNode H B → Fin 4 → ℝ) : Prop :=
  TreeBinary x ∧ TreeSingleState x ∧ TreeTemporal x ∧ TreeHardPower pMax D W x

theorem isTreeFeasible_def (H B : ℕ) (pMax : ℝ) (D W : TreeNode H B → ℝ)
    (x : TreeNode H B → Fin 4 → ℝ) :
    IsTreeFeasible H B pMax D W x ↔
      TreeBinary x ∧ TreeSingleState x ∧ TreeTemporal x ∧ TreeHardPower pMax D W x :=
  Iff.rfl

@[simp, grind =]
theorem isTreeFeasible_iff (H B : ℕ) (pMax : ℝ) (D W : TreeNode H B → ℝ)
    (x : TreeNode H B → Fin 4 → ℝ) :
    IsTreeFeasible H B pMax D W x ↔
      TreeBinary x ∧ TreeSingleState x ∧ TreeTemporal x ∧ TreeHardPower pMax D W x :=
  Iff.rfl

/-- Equivalence between node-wise tree operational constraints and scenario-wise `IsFeasiblePlan`
for every branching factor `B > 0`. -/
theorem tree_operational_iff_forall_scenario {H B : ℕ} (hB : 0 < B)
    (x : TreeNode H B → Fin 4 → ℝ) :
    (TreeBinary x ∧ TreeSingleState x ∧ TreeTemporal x) ↔
      ∀ s : Scenario H B, IsFeasiblePlan (planOfTree x s) := by
  constructor
  · rintro ⟨hbin, hss, htemp⟩ s
    refine ⟨fun h j ↦ hbin (scenarioPrefix s h) j, fun h ↦ hss (scenarioPrefix s h),
      fun h h1 ↦ ?_⟩
    dsimp only [planOfTree]
    rw [scenarioPrefix_succ s h1]
    exact htemp (scenarioPrefix s ⟨h, Nat.lt_of_succ_lt h1⟩) h1 (s ⟨h, by omega⟩)
  · intro hs
    refine ⟨fun n j ↦ ?_, fun n ↦ ?_, fun n hn b ↦ ?_⟩
    · obtain ⟨s, hsn⟩ := exists_scenario_of_treeNode hB n
      have := (hs s).1 n.1 j
      dsimp only [planOfTree] at this
      rwa [hsn] at this
    · obtain ⟨s, hsn⟩ := exists_scenario_of_treeNode hB n
      have := (hs s).2.1 n.1
      dsimp only [planOfTree] at this
      rwa [hsn] at this
    · let s : Scenario H B := fun k ↦
        if hk : k.val < n.1.val then n.2 ⟨k.val, hk⟩
        else if k.val = n.1.val then b else ⟨0, hB⟩
      have hn_eq : scenarioPrefix s ⟨n.1.val, Nat.lt_of_succ_lt hn⟩ = n := by
        refine treeNode_ext (Fin.ext rfl) fun i hm hi ↦ ?_
        change (if hk : i < n.1.val then n.2 ⟨i, hk⟩ else if i = n.1.val then b else ⟨0, hB⟩) =
          n.2 ⟨i, hi⟩
        simp [hi]
      have hsucc : scenarioPrefix s ⟨n.1.val + 1, hn⟩ = childNode n hn b := by
        refine treeNode_ext (Fin.ext rfl) fun i hm hi ↦ ?_
        change (if hk : i < n.1.val then n.2 ⟨i, hk⟩ else if i = n.1.val then b else ⟨0, hB⟩) =
          Fin.snoc (α := fun _ : Fin (n.1.val + 1) ↦ Fin B) n.2 b ⟨i, hi⟩
        have hi' : i < n.1.val + 1 := by simpa [childNode] using hi
        have hle : i ≤ n.1.val := Nat.lt_succ_iff.mp hi'
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · have hcast : (⟨i, hi⟩ : Fin (n.1.val + 1)) = (⟨i, hlt⟩ : Fin n.1.val).castSucc :=
            Fin.ext rfl
          rw [hcast, Fin.snoc_castSucc]
          simp [hlt]
        · have hlast : (⟨i, hi⟩ : Fin (n.1.val + 1)) = Fin.last n.1.val := Fin.ext heq
          rw [hlast, Fin.snoc_last]
          simp [heq]
      have hst := (hs s).2.2 n.1.val hn
      dsimp only [planOfTree] at hst
      rwa [hn_eq, hsucc] at hst

/-- Eq. (4) forces the coal plant to operate (`x n 2 = 1`) whenever positive power `coalPower` is
required at node `n`. -/
theorem eq_one_of_treeHardPower_of_pos {H B : ℕ} {pMax : ℝ} {D W : TreeNode H B → ℝ}
    {x : TreeNode H B → Fin 4 → ℝ} (hpow : TreeHardPower pMax D W x) (n : TreeNode H B)
    (hpos : 0 < coalPower pMax (D n) (W n)) : x n 2 = 1 := by
  have heq := hpow n
  nlinarith

/-- Under capacity sufficiency (`D n - W n ≤ pMax`), Eq. (4) implies pathwise power balance
`SatisfiesPowerConstraintAt` along every scenario `s`. -/
theorem satisfiesPowerConstraintAt_of_treeHardPower {H B : ℕ} {pMax : ℝ} (hp : 0 ≤ pMax)
    {D W : TreeNode H B → ℝ} (hcap : ∀ n : TreeNode H B, D n - W n ≤ pMax)
    {x : TreeNode H B → Fin 4 → ℝ} (hpow : TreeHardPower pMax D W x) (s : Scenario H B) :
    SatisfiesPowerConstraintAt pMax (processOfTree D) (processOfTree W)
      (fun h s' ↦ planOfTree x s' h) s := by
  intro h
  dsimp only [processOfTree, planOfTree]
  rw [hpow (scenarioPrefix s h)]
  exact sub_le_coalPower (hcap (scenarioPrefix s h)) hp

/-- Total operational cost accumulated along a single scenario `s` under tree policy `x`. -/
def scenarioTotalCost {H B : ℕ} (c2 c3 c4 c pMax : ℝ) (D W : TreeNode H B → ℝ)
    (x : TreeNode H B → Fin 4 → ℝ) (s : Scenario H B) : ℝ :=
  ∑ h : Fin H, stageCost c2 c3 c4 c pMax (x (scenarioPrefix s h))
    (D (scenarioPrefix s h)) (W (scenarioPrefix s h))

/-- Scenario-tree Sample Average Approximation objective (Eq. (3)): uniform average of
`scenarioTotalCost` across all `S = B ^ (H - 1)` scenarios. -/
noncomputable def treeEmpiricalCost {H B : ℕ} (c2 c3 c4 c pMax : ℝ) (D W : TreeNode H B → ℝ)
    (x : TreeNode H B → Fin 4 → ℝ) : ℝ :=
  (Fintype.card (Scenario H B) : ℝ)⁻¹ *
    ∑ s : Scenario H B, scenarioTotalCost c2 c3 c4 c pMax D W x s

theorem treeEmpiricalCost_def {H B : ℕ} (c2 c3 c4 c pMax : ℝ) (D W : TreeNode H B → ℝ)
    (x : TreeNode H B → Fin 4 → ℝ) :
    treeEmpiricalCost c2 c3 c4 c pMax D W x =
      (Fintype.card (Scenario H B) : ℝ)⁻¹ *
        ∑ s : Scenario H B, scenarioTotalCost c2 c3 c4 c pMax D W x s := by
  rfl

/-- Exact bridge between `treeEmpiricalCost` (Eq. (3)) and
`ProbabilityTheory.saaIndexedObjective`. -/
theorem treeEmpiricalCost_eq_saaIndexedObjective {H B : ℕ} (c2 c3 c4 c pMax : ℝ)
    (D W : TreeNode H B → ℝ) (x : TreeNode H B → Fin 4 → ℝ) :
    treeEmpiricalCost c2 c3 c4 c pMax D W x =
      ProbabilityTheory.saaIndexedObjective
        (fun x' s' ↦ scenarioTotalCost c2 c3 c4 c pMax D W x' s') id x := by
  rfl

/-- Uniform empirical probability measure on `Scenario H B`. -/
noncomputable def uniformScenarioMeasure (H B : ℕ) : Measure (Scenario H B) :=
  (TauCeti.Probability.empiricalFiniteMeasure (id : Scenario H B → Scenario H B) :
    Measure (Scenario H B))

/-- `uniformScenarioMeasure H B` is a probability measure whenever `B > 0`. -/
lemma isProbabilityMeasure_uniformScenarioMeasure {H B : ℕ} (hB : 0 < B) :
    IsProbabilityMeasure (uniformScenarioMeasure H B) := by
  have : Nonempty (Scenario H B) := ⟨fun _ ↦ ⟨0, hB⟩⟩
  rw [uniformScenarioMeasure]
  infer_instance

/-- Exact equality between `treeEmpiricalCost` and `expectedTotalCost` under
`uniformScenarioMeasure H B`. -/
theorem treeEmpiricalCost_eq_expectedTotalCost {H B : ℕ} (c2 c3 c4 c pMax : ℝ)
    (D W : TreeNode H B → ℝ) (x : TreeNode H B → Fin 4 → ℝ) :
    treeEmpiricalCost c2 c3 c4 c pMax D W x =
      expectedTotalCost (uniformScenarioMeasure H B) c2 c3 c4 c pMax
        (processOfTree D) (processOfTree W) (fun h s ↦ planOfTree x s h) := by
  rw [expectedTotalCost_def, uniformScenarioMeasure,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    smul_eq_mul]
  rfl

/-- Any tree-feasible decision `x` under capacity sufficiency yields a policy satisfying
`IsStochasticFeasiblePolicy` on `uniformScenarioMeasure H B` for every `ε ≥ 0` (in particular
`ε = 0`). -/
theorem isStochasticFeasiblePolicy_of_isTreeFeasible {H B : ℕ} (hB : 0 < B) {pMax : ℝ}
    (hp : 0 ≤ pMax) {D W : TreeNode H B → ℝ} (hcap : ∀ n : TreeNode H B, D n - W n ≤ pMax)
    {x : TreeNode H B → Fin 4 → ℝ} (hx : IsTreeFeasible H B pMax D W x)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsStochasticFeasiblePolicy (uniformScenarioMeasure H B) (treeFiltration H B) ε pMax
      (processOfTree D) (processOfTree W) (fun h s ↦ planOfTree x s h) := by
  have hprob : IsProbabilityMeasure (uniformScenarioMeasure H B) :=
    isProbabilityMeasure_uniformScenarioMeasure hB
  have hscen : ∀ s : Scenario H B, IsFeasiblePlan (planOfTree x s) :=
    (tree_operational_iff_forall_scenario hB x).mp ⟨hx.1, hx.2.1, hx.2.2.1⟩
  have hpow_all : {s : Scenario H B | SatisfiesPowerConstraintAt pMax
      (processOfTree D) (processOfTree W) (fun h s' ↦ planOfTree x s' h) s} = Set.univ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact satisfiesPowerConstraintAt_of_treeHardPower hp hcap hx.2.2.2 s
  refine ⟨isNonAnticipative_planOfTree x, fun s ↦ hscen s, ?_⟩
  rw [satisfiesChanceConstraint_iff, hpow_all, measureReal_def, hprob.measure_univ,
    ENNReal.toReal_one]
  linarith

/-- Under `N` i.i.d. draws from `(Ω, P)`, the probability that all `N` scenarios satisfy the hard
power constraint equals `(P.real G) ^ N`, where `G` is the pathwise satisfaction event. -/
theorem iid_all_scenarios_satisfy_prob {H N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (pMax : ℝ) (D W : Fin H → Ω → ℝ)
    (x : Fin H → Ω → Fin 4 → ℝ) :
    (Measure.pi (fun _ : Fin N ↦ P)).real
        {ξ : Fin N → Ω | ∀ i : Fin N, SatisfiesPowerConstraintAt pMax D W x (ξ i)} =
      (P.real {ω | SatisfiesPowerConstraintAt pMax D W x ω}) ^ N := by
  let G : Set Ω := {ω | SatisfiesPowerConstraintAt pMax D W x ω}
  have hset : {ξ : Fin N → Ω | ∀ i : Fin N, SatisfiesPowerConstraintAt pMax D W x (ξ i)} =
      Set.univ.pi fun _ ↦ G := by
    ext ξ
    simp [G]
  rw [hset, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
    ENNReal.toReal_pow, measureReal_def]

/-- Single-policy concentration bound (Section 3, line 182): if `x` fails
`SatisfiesChanceConstraint` at risk level `ε`, the probability under `P^{\otimes N}` that `x`
satisfies the hard constraint on all `N` i.i.d. scenarios is at most
`(1 - ε) ^ N ≤ exp (-ε * N)` (without needing `ε ≤ 1` since `P.real ... ≥ 0` implies `0 < 1 - ε`
whenever `¬ SatisfiesChanceConstraint` holds). -/
theorem iid_all_scenarios_satisfy_le_exp {H N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ε pMax : ℝ}
    (D W : Fin H → Ω → ℝ) (x : Fin H → Ω → Fin 4 → ℝ)
    (hfail : ¬ SatisfiesChanceConstraint P ε pMax D W x) :
    (Measure.pi (fun _ : Fin N ↦ P)).real
        {ξ : Fin N → Ω | ∀ i : Fin N, SatisfiesPowerConstraintAt pMax D W x (ξ i)} ≤
      Real.exp (-ε * (N : ℝ)) := by
  rw [iid_all_scenarios_satisfy_prob]
  rw [satisfiesChanceConstraint_iff, not_le] at hfail
  have h1 : (P.real {ω | SatisfiesPowerConstraintAt pMax D W x ω}) ^ N ≤ (1 - ε) ^ N :=
    pow_le_pow_left₀ measureReal_nonneg hfail.le N
  have h2 : (1 - ε) ^ N ≤ (Real.exp (-ε)) ^ N :=
    pow_le_pow_left₀ (le_trans measureReal_nonneg hfail.le)
      (by simpa [sub_eq_neg_add] using Real.add_one_le_exp (-ε)) N
  have h3 : (Real.exp (-ε)) ^ N = Real.exp (-ε * (N : ℝ)) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  exact h1.trans (h2.trans_eq h3)

/-- Finite-policy-class sample-complexity guarantee: if `log (#𝒟 / δ) ≤ ε * N` for
`δ > 0`, and each candidate event is measurable, then with `P^{\otimes N}`-probability at least
`1 - δ`, every `x ∈ 𝒟` satisfying the hard power constraint across all `N` i.i.d. scenarios
satisfies `SatisfiesChanceConstraint P ε pMax D W x`. -/
theorem iid_finite_policy_class_chance_guarantee {H N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ε δ pMax : ℝ}
    (hδ : 0 < δ) (D W : Fin H → Ω → ℝ) (𝒟 : Finset (Fin H → Ω → Fin 4 → ℝ))
    (hm : ∀ x ∈ 𝒟, MeasurableSet {ω | SatisfiesPowerConstraintAt pMax D W x ω})
    (hN : Real.log ((𝒟.card : ℝ) / δ) ≤ ε * (N : ℝ)) :
    1 - δ ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {ξ : Fin N → Ω | ∀ x ∈ 𝒟,
        (∀ i : Fin N, SatisfiesPowerConstraintAt pMax D W x (ξ i)) →
        SatisfiesChanceConstraint P ε pMax D W x} := by
  classical
  let μN := Measure.pi (fun _ : Fin N ↦ P)
  let badX : Finset (Fin H → Ω → Fin 4 → ℝ) :=
    𝒟.filter fun x ↦ ¬ SatisfiesChanceConstraint P ε pMax D W x
  let badEvent (x : Fin H → Ω → Fin 4 → ℝ) : Set (Fin N → Ω) :=
    {ξ | ∀ i : Fin N, SatisfiesPowerConstraintAt pMax D W x (ξ i)}
  let good : Set (Fin N → Ω) :=
    {ξ | ∀ x ∈ 𝒟, (∀ i : Fin N, SatisfiesPowerConstraintAt pMax D W x (ξ i)) →
      SatisfiesChanceConstraint P ε pMax D W x}
  let unionBad : Set (Fin N → Ω) := ⋃ x ∈ badX, badEvent x
  have hsub : unionBadᶜ ⊆ good := by
    intro ξ hξ x hx hall
    by_contra hcc
    exact hξ (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hx, hcc⟩) hall)
  have hmeas_union : MeasurableSet unionBad := by
    refine MeasurableSet.biUnion badX.countable_toSet fun x hx ↦ ?_
    have hpi : badEvent x = Set.univ.pi fun _ : Fin N ↦
        {ω | SatisfiesPowerConstraintAt pMax D W x ω} := by
      ext ξ
      simp [badEvent]
    rw [hpi]
    exact MeasurableSet.univ_pi fun _ ↦ hm x (Finset.mem_filter.mp hx).1
  have hbad_le : μN.real unionBad ≤ δ := by
    rcases Nat.eq_zero_or_pos 𝒟.card with h0 | hpos
    · have hemp : 𝒟 = ∅ := Finset.card_eq_zero.mp h0
      have hbad_emp : unionBad = ∅ := by simp [unionBad, badX, hemp]
      rw [hbad_emp, measureReal_empty]
      exact hδ.le
    · have hcard_pos : (0 : ℝ) < 𝒟.card := Nat.cast_pos.mpr hpos
      have hexp_le : (𝒟.card : ℝ) * Real.exp (-ε * (N : ℝ)) ≤ δ := by
        have hlog_neg : -ε * (N : ℝ) ≤ -Real.log ((𝒟.card : ℝ) / δ) := by linarith
        calc (𝒟.card : ℝ) * Real.exp (-ε * (N : ℝ))
            ≤ (𝒟.card : ℝ) * Real.exp (-Real.log ((𝒟.card : ℝ) / δ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog_neg) hcard_pos.le
          _ = (𝒟.card : ℝ) * ((𝒟.card : ℝ) / δ)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log (div_pos hcard_pos hδ)]
          _ = δ := by field_simp [hcard_pos.ne', hδ.ne']
      calc μN.real unionBad
          ≤ ∑ x ∈ badX, μN.real (badEvent x) := measureReal_biUnion_finset_le badX badEvent
        _ ≤ ∑ _x ∈ badX, Real.exp (-ε * (N : ℝ)) := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            exact iid_all_scenarios_satisfy_le_exp P D W x (Finset.mem_filter.mp hx).2
        _ = (badX.card : ℝ) * Real.exp (-ε * (N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (𝒟.card : ℝ) * Real.exp (-ε * (N : ℝ)) := by
            have hle_card : badX.card ≤ 𝒟.card := Finset.card_filter_le _ _
            gcongr
        _ ≤ δ := hexp_le
  have hcompl : μN.real unionBadᶜ = 1 - μN.real unionBad := by
    have hle1 : μN unionBad ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    rw [measureReal_def, measure_compl hmeas_union (measure_ne_top μN unionBad), measure_univ,
      ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one, measureReal_def]
  have hmono : μN.real unionBadᶜ ≤ μN.real good := measureReal_mono hsub
  linarith

end ScenarioTreeOptimization

/-! ### 3. Stationary Gaussian AR(2) wind-power difference process (Section 4.1) -/

section AR2WindModel

/-- Companion matrix `[[0.90, 0.05], [1, 0]]` of the AR(2) wind-power difference process
`Z_h = 0.90 Z_{h-1} + 0.05 Z_{h-2} + ε_h`. -/
noncomputable def ar2Companion : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 9 / 10
    | 0, 1 => 1 / 20
    | 1, 0 => 1
    | 1, 1 => 0

private noncomputable def ar2Weight : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 51 / 50

private noncomputable def ar2Scaled : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (ar2Weight i)⁻¹ * ar2Companion i j * ar2Weight j

private lemma ar2Scaled_pow (k : ℕ) :
    ar2Scaled ^ k = Matrix.of fun i j ↦ (ar2Weight i)⁻¹ * (ar2Companion ^ k) i j * ar2Weight j := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ar2Weight]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, ar2Scaled, Matrix.of_apply, Fin.sum_univ_two]
    have hw0 : ar2Weight 0 ≠ 0 := by simp [ar2Weight]
    have hw1 : ar2Weight 1 ≠ 0 := by simp [ar2Weight]
    fin_cases i <;> fin_cases j <;> field_simp [hw0, hw1]

/-- The AR(2) companion matrix `ar2Companion` is exponentially stable in the sense of
`ProbabilityTheory.IsExpStableMatrix`. -/
theorem isExpStableMatrix_ar2Companion : ProbabilityTheory.IsExpStableMatrix ar2Companion := by
  have hscaled : ProbabilityTheory.IsExpStableMatrix ar2Scaled := by
    refine ProbabilityTheory.isExpStableMatrix_of_rowSum_lt_one fun i ↦ ?_
    fin_cases i <;> norm_num [Fin.sum_univ_two, ar2Scaled, ar2Weight, ar2Companion]
  obtain ⟨C, hC, ρ, hρ, hbound⟩ := hscaled
  refine ⟨C * (51 / 50), by positivity, ρ, hρ, fun k i j ↦ ?_⟩
  have hij := hbound k i j
  rw [ar2Scaled_pow, Matrix.of_apply] at hij
  have hw_pos : ∀ l : Fin 2, 0 < ar2Weight l := fun l ↦ by
    fin_cases l <;> norm_num [ar2Weight]
  have hw_le : ∀ l : Fin 2, ar2Weight l ≤ 51 / 50 := fun l ↦ by
    fin_cases l <;> norm_num [ar2Weight]
  have hw_inv_le : ∀ l : Fin 2, (ar2Weight l)⁻¹ ≤ 1 := fun l ↦ by
    fin_cases l <;> norm_num [ar2Weight]
  have h1 : |(ar2Companion ^ k) i j| =
      ar2Weight i * |(ar2Weight i)⁻¹ * (ar2Companion ^ k) i j * ar2Weight j| * (ar2Weight j)⁻¹ := by
    rw [abs_mul, abs_mul, abs_inv, abs_of_pos (hw_pos i), abs_of_pos (hw_pos j)]
    field_simp [(hw_pos i).ne', (hw_pos j).ne']
  rw [h1]
  have hstep1 : ar2Weight i * |(ar2Weight i)⁻¹ * (ar2Companion ^ k) i j * ar2Weight j| ≤
      (51 / 50) * (C * ρ ^ k) :=
    mul_le_mul (hw_le i) hij (abs_nonneg _) (by norm_num)
  have hstep2 : ar2Weight i * |(ar2Weight i)⁻¹ * (ar2Companion ^ k) i j * ar2Weight j| *
      (ar2Weight j)⁻¹ ≤ (51 / 50) * (C * ρ ^ k) * 1 :=
    mul_le_mul hstep1 (hw_inv_le j) (inv_nonneg.mpr (hw_pos j).le)
      (mul_nonneg (by norm_num) (mul_nonneg hC.le (pow_nonneg hρ.1.le k)))
  linarith

/-- AR(2) lag polynomial `1 - 0.90 X - 0.05 X^2`. -/
noncomputable def ar2Poly : Polynomial ℝ :=
  1 - Polynomial.C (9 / 10 : ℝ) * Polynomial.X - Polynomial.C (1 / 20 : ℝ) * Polynomial.X ^ 2

@[simp]
theorem ar2Poly_coeff_zero : ar2Poly.coeff 0 = 1 := by
  simp [ar2Poly, Polynomial.coeff_X, Polynomial.coeff_X_pow]

@[simp]
theorem ar2Poly_coeff_one : ar2Poly.coeff 1 = -(9 / 10 : ℝ) := by
  simp [ar2Poly, Polynomial.coeff_X_pow, Polynomial.coeff_one]

@[simp]
theorem ar2Poly_coeff_two : ar2Poly.coeff 2 = -(1 / 20 : ℝ) := by
  simp [ar2Poly, Polynomial.coeff_X_pow, Polynomial.coeff_one]

/-- All coefficients of `ar2Poly` of degree `≥ 3` vanish. -/
theorem ar2Poly_coeff_of_three_le {j : ℕ} (hj : 3 ≤ j) : ar2Poly.coeff j = 0 := by
  simp [ar2Poly, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
    show j ≠ 0 by omega, show 1 ≠ j by omega, show j ≠ 2 by omega]

/-- Causal transfer coefficients `h_k` of the AR(2) filter `1 / (1 - 0.90 X - 0.05 X^2)`. -/
noncomputable def ar2TransferCoeff (k : ℕ) : ℝ :=
  ProbabilityTheory.armaTransferCoeff ar2Poly 1 k

@[simp]
theorem ar2TransferCoeff_zero : ar2TransferCoeff 0 = 1 := by
  simp [ar2TransferCoeff, ProbabilityTheory.armaTransferCoeff_zero ar2Poly_coeff_zero]

@[simp]
theorem ar2TransferCoeff_one : ar2TransferCoeff 1 = 9 / 10 := by
  have hconv := ProbabilityTheory.sum_coeff_mul_armaTransferCoeff
    (ar2Poly_coeff_zero ▸ one_ne_zero) (1 : Polynomial ℝ) 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
    ar2Poly_coeff_zero, ar2Poly_coeff_one, ProbabilityTheory.armaTransferCoeff_zero
    ar2Poly_coeff_zero] at hconv
  have h11 : (1 : Polynomial ℝ).coeff 1 = 0 := by simp [Polynomial.coeff_one]
  have h10 : (1 : Polynomial ℝ).coeff 0 = 1 := by simp
  rw [h11, h10] at hconv
  change 1 * ar2TransferCoeff 1 + -(9 / 10 : ℝ) * 1 = 0 at hconv
  linarith

/-- Exact second-order linear recurrence `h_{k+2} = 0.90 h_{k+1} + 0.05 h_k`. -/
theorem ar2TransferCoeff_succ_succ (k : ℕ) :
    ar2TransferCoeff (k + 2) =
      (9 / 10 : ℝ) * ar2TransferCoeff (k + 1) + (1 / 20 : ℝ) * ar2TransferCoeff k := by
  have hconv := ProbabilityTheory.sum_coeff_mul_armaTransferCoeff
    (ar2Poly_coeff_zero ▸ one_ne_zero) (1 : Polynomial ℝ) (k + 2)
  have hsum :
      ∑ j ∈ Finset.range (k + 3), ar2Poly.coeff j * ProbabilityTheory.armaTransferCoeff ar2Poly 1
        (k + 2 - j) =
        ar2Poly.coeff 0 * ar2TransferCoeff (k + 2) +
          ar2Poly.coeff 1 * ar2TransferCoeff (k + 1) +
          ar2Poly.coeff 2 * ar2TransferCoeff k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 3),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 3),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < k + 3),
      Finset.sum_eq_zero fun j hj ↦ by
        rw [ar2Poly_coeff_of_three_le (Finset.mem_Ico.mp hj).1, zero_mul],
      add_zero]
    simp [ar2TransferCoeff, show k + 2 - 1 = k + 1 by omega]
    ring
  rw [hsum, ar2Poly_coeff_zero, ar2Poly_coeff_one, ar2Poly_coeff_two, Polynomial.coeff_one] at hconv
  simp only [show k + 2 ≠ 0 by omega, ↓reduceIte] at hconv
  linarith

/-- Nonnegativity of every AR(2) transfer coefficient `h_k ≥ 0`. -/
theorem ar2TransferCoeff_nonneg (k : ℕ) : 0 ≤ ar2TransferCoeff k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · rw [ar2TransferCoeff_zero]; norm_num
    · rw [ar2TransferCoeff_one]; norm_num
    · rw [ar2TransferCoeff_succ_succ]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      linarith

/-- Exact identification of `ar2TransferCoeff k` with the `(0, 0)` entry of `ar2Companion ^ k`. -/
theorem ar2TransferCoeff_eq_companion_pow (k : ℕ) :
    ar2TransferCoeff k = (ar2Companion ^ k) 0 0 := by
  have hrec : ∀ m : ℕ, (ar2Companion ^ (m + 1)) 1 0 = (ar2Companion ^ m) 0 0 ∧
      (ar2Companion ^ (m + 2)) 0 0 =
        (9 / 10 : ℝ) * (ar2Companion ^ (m + 1)) 0 0 + (1 / 20 : ℝ) * (ar2Companion ^ m) 0 0 := by
    intro m
    have h10 : (ar2Companion ^ (m + 1)) 1 0 = (ar2Companion ^ m) 0 0 := by
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
      simp [ar2Companion]
    refine ⟨h10, ?_⟩
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, h10]
    simp [ar2Companion]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · simp
    · simp [ar2Companion]
    · rw [ar2TransferCoeff_succ_succ, (hrec k).2, ih (k + 1) (by omega), ih k (by omega)]

/-- Geometric decay, absolute summability, and square-summability of `ar2TransferCoeff`. -/
theorem summable_ar2TransferCoeff :
    Summable (fun k : ℕ ↦ |ar2TransferCoeff k|) ∧
      Summable (fun k : ℕ ↦ (ar2TransferCoeff k) ^ 2) := by
  obtain ⟨C, _, ρ, ⟨hρ0, hρ1⟩, hbound⟩ := isExpStableMatrix_ar2Companion
  have hle : ∀ k : ℕ, |ar2TransferCoeff k| ≤ C * ρ ^ k := fun k ↦ by
    rw [ar2TransferCoeff_eq_companion_pow]
    exact hbound k 0 0
  have h1 : Summable (fun k : ℕ ↦ |ar2TransferCoeff k|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle
      ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left C)
  have h2 : Summable (fun k : ℕ ↦ (ar2TransferCoeff k) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (sq_nonneg ρ) (by nlinarith)).mul_left (C ^ 2))
    rw [← sq_abs]
    calc |ar2TransferCoeff k| ^ 2 ≤ (C * ρ ^ k) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hle k) 2
      _ = C ^ 2 * (ρ ^ 2) ^ k := by ring
  exact ⟨h1, h2⟩

/-- Exact transfer sum `∑' k, ar2TransferCoeff k = 1 / (1 - 0.90 - 0.05) = 20`. -/
theorem tsum_ar2TransferCoeff : ∑' k : ℕ, ar2TransferCoeff k = 20 := by
  have hs : Summable ar2TransferCoeff := summable_ar2TransferCoeff.1.of_abs
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range (N + 2), ar2TransferCoeff k =
        20 - 20 * ar2TransferCoeff (N + 2) - ar2TransferCoeff (N + 1) := by
    intro N
    induction N with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        ar2TransferCoeff_zero, ar2TransferCoeff_one, ar2TransferCoeff_succ_succ 0,
        ar2TransferCoeff_zero, ar2TransferCoeff_one]
      norm_num
    | succ N ih =>
      have hsucc : (∑ k ∈ Finset.range (N + 3), ar2TransferCoeff k) =
          (∑ k ∈ Finset.range (N + 2), ar2TransferCoeff k) + ar2TransferCoeff (N + 2) :=
        Finset.sum_range_succ _ (N + 2)
      rw [show N + 1 + 2 = N + 3 by omega, hsucc, ih, show N + 1 + 1 = N + 2 by omega,
        ar2TransferCoeff_succ_succ (N + 1)]
      ring
  have hlim0 : Tendsto (fun N : ℕ ↦ ar2TransferCoeff (N + 2)) atTop (𝓝 0) :=
    (hs.tendsto_atTop_zero).comp (tendsto_add_atTop_nat 2)
  have hlim1 : Tendsto (fun N : ℕ ↦ ar2TransferCoeff (N + 1)) atTop (𝓝 0) :=
    (hs.tendsto_atTop_zero).comp (tendsto_add_atTop_nat 1)
  have hrhs : Tendsto
      (fun N : ℕ ↦ 20 - 20 * ar2TransferCoeff (N + 2) - ar2TransferCoeff (N + 1))
      atTop (𝓝 20) := by
    have := ((tendsto_const_nhds (x := (20 : ℝ))).sub (hlim0.const_mul 20)).sub hlim1
    simpa using this
  have hlhs : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 2), ar2TransferCoeff k)
      atTop (𝓝 (∑' k : ℕ, ar2TransferCoeff k)) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  exact tendsto_nhds_unique hlhs (hrhs.congr' (Eventually.of_forall fun N ↦ (hpart N).symm))

/-- Stationary zero-mean causal Gaussian AR(2) wind-power difference process
`Z_t = ∑_{j=0}^∞ h_j ε_{t-j}` on `(ℤ → ℝ, stdGaussianSeqMeasure)`. -/
noncomputable def ar2WindDiffProcess (t : ℤ) (ω : ℤ → ℝ) : ℝ :=
  ProbabilityTheory.gaussianLinearProcess ar2TransferCoeff t ω

/-- Mean zero of `ar2WindDiffProcess`. -/
theorem integral_ar2WindDiffProcess_eq_zero (t : ℤ) :
    ∫ ω, ar2WindDiffProcess t ω ∂ProbabilityTheory.stdGaussianSeqMeasure = 0 :=
  ProbabilityTheory.integral_gaussianLinearProcess_eq_zero summable_ar2TransferCoeff.2 t

/-- Variance lower bound `1 ≤ Var(Z_t)` (indeed `h_0^2 = 1`). -/
theorem one_le_variance_ar2WindDiffProcess (t : ℤ) :
    1 ≤ Var[ar2WindDiffProcess t; ProbabilityTheory.stdGaussianSeqMeasure] := by
  change 1 ≤ Var[ProbabilityTheory.gaussianLinearProcess ar2TransferCoeff t;
    ProbabilityTheory.stdGaussianSeqMeasure]
  rw [ProbabilityTheory.variance_gaussianLinearProcess_eq summable_ar2TransferCoeff.2 t]
  have h0 : (1 : ℝ) = ar2TransferCoeff 0 ^ 2 := by simp
  rw [h0]
  exact summable_ar2TransferCoeff.2.le_tsum 0 fun _ _ ↦ sq_nonneg _

/-- Exact univariate Gaussian law of `ar2WindDiffProcess t`. -/
theorem hasLaw_ar2WindDiffProcess (t : ℤ) :
    ProbabilityTheory.HasLaw (ar2WindDiffProcess t)
      (ProbabilityTheory.gaussianReal 0
        ⟨∑' j : ℕ, (ar2TransferCoeff j) ^ 2, tsum_nonneg fun _ ↦ sq_nonneg _⟩)
      ProbabilityTheory.stdGaussianSeqMeasure :=
  ProbabilityTheory.hasLaw_gaussianLinearProcess summable_ar2TransferCoeff.2 t

private lemma measurePreserving_coord_stdGaussian (t : ℤ) :
    MeasurePreserving (fun ω : ℤ → ℝ ↦ ω t) ProbabilityTheory.stdGaussianSeqMeasure
      (ProbabilityTheory.gaussianReal 0 1) := by
  rw [ProbabilityTheory.stdGaussianSeqMeasure_def]
  exact measurePreserving_eval_infinitePi (fun _ : ℤ ↦ ProbabilityTheory.gaussianReal 0 1) t

private lemma eLpNorm_coord_stdGaussian (t : ℤ) :
    eLpNorm (fun ω : ℤ → ℝ ↦ ω t) 2 ProbabilityTheory.stdGaussianSeqMeasure =
      eLpNorm (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal 0 1) :=
  eLpNorm_comp_measurePreserving aestronglyMeasurable_id (measurePreserving_coord_stdGaussian t)

private lemma ar2WindDiffProcess_ae_eq_causalLinearProcess (t : ℤ) :
    ar2WindDiffProcess t =ᵐ[ProbabilityTheory.stdGaussianSeqMeasure]
      ProbabilityTheory.causalLinearProcess ar2TransferCoeff (fun s ω ↦ ω s) t := by
  let M := eLpNorm (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal 0 1)
  have hM : M ≠ ⊤ := (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).eLpNorm_ne_top
  have hae_sum := ProbabilityTheory.ae_summable_abs_mul_lag_of_eLpNorm_le (μ :=
    ProbabilityTheory.stdGaussianSeqMeasure) (p := 2) (M := M) (h := ar2TransferCoeff)
    (ε := fun s ω ↦ ω s) one_le_two hM summable_ar2TransferCoeff.1
    (fun s ↦ (measurable_pi_apply s).aestronglyMeasurable)
    (fun s ↦ (eLpNorm_coord_stdGaussian s).le) t
  filter_upwards [ProbabilityTheory.ae_tendsto_linearPartialSum summable_ar2TransferCoeff.2 t,
    hae_sum] with ω hlim hsum
  have hlim' : Tendsto (fun N ↦ ProbabilityTheory.linearPartialSum ar2TransferCoeff t N ω) atTop
      (𝓝 (∑' j : ℕ, ar2TransferCoeff j * ω (t - (j : ℤ)))) :=
    hsum.of_abs.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hlim hlim'

/-- Exact AR(2) stochastic difference equation `Z_t = 0.90 Z_{t-1} + 0.05 Z_{t-2} + ε_t`
almost surely under `stdGaussianSeqMeasure`. -/
theorem ar2WindDiffProcess_recurrence_ae (t : ℤ) :
    ∀ᵐ ω ∂ProbabilityTheory.stdGaussianSeqMeasure,
      ar2WindDiffProcess t ω =
        (9 / 10 : ℝ) * ar2WindDiffProcess (t - 1) ω +
          (1 / 20 : ℝ) * ar2WindDiffProcess (t - 2) ω + ω t := by
  let M := eLpNorm (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal 0 1)
  have hM : M ≠ ⊤ := (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).eLpNorm_ne_top
  have harma :=
    ProbabilityTheory.polyLagFilter_causalLinearProcess_armaTransferCoeff_ae_of_eLpNorm_le
      (μ := ProbabilityTheory.stdGaussianSeqMeasure) (p := 2) (M := M) (C := ar2Poly) (D := 1)
      (ε := fun s ω ↦ ω s) one_le_two hM (ar2Poly_coeff_zero ▸ one_ne_zero)
      summable_ar2TransferCoeff.1 (fun s ↦ (measurable_pi_apply s).aestronglyMeasurable)
      (fun s ↦ (eLpNorm_coord_stdGaussian s).le) t
  filter_upwards [harma, ar2WindDiffProcess_ae_eq_causalLinearProcess t,
    ar2WindDiffProcess_ae_eq_causalLinearProcess (t - 1),
    ar2WindDiffProcess_ae_eq_causalLinearProcess (t - 2)] with ω hω h0 h1 h2
  rw [ProbabilityTheory.polyLagFilter_fun_apply, ProbabilityTheory.polyLagFilter_fun_apply,
    ProbabilityTheory.polyLagFilter_one] at hω
  have hpoly : ProbabilityTheory.polyLagFilter ar2Poly
      (fun s ↦ ProbabilityTheory.causalLinearProcess
        (ProbabilityTheory.armaTransferCoeff ar2Poly 1) (fun r ω' ↦ ω' r) s ω) t =
      ProbabilityTheory.causalLinearProcess ar2TransferCoeff (fun r ω' ↦ ω' r) t ω -
        (9 / 10 : ℝ) * ProbabilityTheory.causalLinearProcess ar2TransferCoeff (fun r ω' ↦ ω' r)
          (t - 1) ω -
        (1 / 20 : ℝ) * ProbabilityTheory.causalLinearProcess ar2TransferCoeff (fun r ω' ↦ ω' r)
          (t - 2) ω := by
    let u : ℤ → ℝ := fun s ↦
      ProbabilityTheory.causalLinearProcess ar2TransferCoeff (fun r ω' ↦ ω' r) s ω
    have hu : (fun s ↦ ProbabilityTheory.causalLinearProcess
        (ProbabilityTheory.armaTransferCoeff ar2Poly 1) (fun r ω' ↦ ω' r) s ω) = u := rfl
    rw [hu, ar2Poly, ProbabilityTheory.polyLagFilter_sub, ProbabilityTheory.polyLagFilter_sub,
      ProbabilityTheory.polyLagFilter_one]
    have hX : ProbabilityTheory.polyLagFilter (Polynomial.C (9 / 10 : ℝ) * Polynomial.X) u t =
        (9 / 10 : ℝ) * u (t - 1) := by
      rw [Polynomial.C_mul_X_eq_monomial, ProbabilityTheory.polyLagFilter_monomial, smul_eq_mul]
      rfl
    have hX2 : ProbabilityTheory.polyLagFilter (Polynomial.C (1 / 20 : ℝ) * Polynomial.X ^ 2) u
        t = (1 / 20 : ℝ) * u (t - 2) := by
      rw [Polynomial.C_mul_X_pow_eq_monomial, ProbabilityTheory.polyLagFilter_monomial, smul_eq_mul]
      rfl
    rw [hX, hX2]
  change ProbabilityTheory.polyLagFilter ar2Poly
      (fun s ↦ ProbabilityTheory.causalLinearProcess
        (ProbabilityTheory.armaTransferCoeff ar2Poly 1) (fun r ω' ↦ ω' r) s ω) t = ω t at hω
  rw [hpoly] at hω
  rw [h0, h1, h2]
  linarith

/-- The innovation `ε_t(ω) = ω t` is independent of the entire past wind-difference history
`(Z_{t-1}, Z_{t-2}, ...)` (and in particular independent of `(Z_{t-1}, Z_{t-2})`), clarifying the
stationarity/causality statement at line 313 of the source. -/
theorem ar2Innovation_indepFun_past (t : ℤ) :
    ProbabilityTheory.IndepFun (fun ω : ℤ → ℝ ↦ ω t)
      (fun ω : ℤ → ℝ ↦ (ar2WindDiffProcess (t - 1) ω, ar2WindDiffProcess (t - 2) ω))
      ProbabilityTheory.stdGaussianSeqMeasure := by
  have hind := ProbabilityTheory.indep_innovationFiltration_futureInnovationFiltration
    (fun _ : ℤ ↦ ProbabilityTheory.gaussianReal 0 1) (t - 1)
  have hfut : Measurable[ProbabilityTheory.futureInnovationFiltration ℝ (t - 1)]
      (fun ω : ℤ → ℝ ↦ ω t) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i (ω : ℤ → ℝ) ↦ ω i) (S := Set.Ioi (t - 1)) (Set.mem_Ioi.mpr (by omega))
  have hm1 : Measurable[ProbabilityTheory.innovationFiltration ℝ (t - 1)]
      (ar2WindDiffProcess (t - 1)) :=
    ProbabilityTheory.measurable_innovationFiltration_gaussianLinearProcess ar2TransferCoeff (t - 1)
  have hm2 : Measurable[ProbabilityTheory.innovationFiltration ℝ (t - 1)]
      (ar2WindDiffProcess (t - 2)) :=
    (ProbabilityTheory.measurable_innovationFiltration_gaussianLinearProcess
      ar2TransferCoeff (t - 2)).mono
      (ProbabilityTheory.innovationFiltration_mono ℝ (by omega : t - 2 ≤ t - 1)) le_rfl
  have hpast : Measurable[ProbabilityTheory.innovationFiltration ℝ (t - 1)]
      (fun ω : ℤ → ℝ ↦ (ar2WindDiffProcess (t - 1) ω, ar2WindDiffProcess (t - 2) ω)) :=
    hm1.prodMk hm2
  exact ProbabilityTheory.indep_of_indep_of_le_right
    (ProbabilityTheory.indep_of_indep_of_le_left hind.symm hfut.comap_le) hpast.comap_le

/-- Covariance between `Z_t` and `ε_t` equals `Var(ε_t) = 1 ≠ 0` (so `ε_t` is independent of
past values `Z_{t-1}, Z_{t-2}`, not of `Z_t` itself). -/
theorem cov_ar2WindDiffProcess_innovation (t : ℤ) :
    cov[ar2WindDiffProcess t, fun ω : ℤ → ℝ ↦ ω t;
      ProbabilityTheory.stdGaussianSeqMeasure] = 1 := by
  let μ := ProbabilityTheory.stdGaussianSeqMeasure
  let εt : (ℤ → ℝ) → ℝ := fun ω ↦ ω t
  let pastLin : (ℤ → ℝ) → ℝ := fun ω ↦
    (9 / 10 : ℝ) * ar2WindDiffProcess (t - 1) ω + (1 / 20 : ℝ) * ar2WindDiffProcess (t - 2) ω
  have hεt_mp : MeasurePreserving εt μ (ProbabilityTheory.gaussianReal 0 1) :=
    measurePreserving_coord_stdGaussian t
  have hεt_mem : MemLp εt 2 μ :=
    (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hεt_mp
  have hpast_mem : MemLp pastLin 2 μ :=
    ((ProbabilityTheory.memLp_two_gaussianLinearProcess summable_ar2TransferCoeff.2
      (t - 1)).const_mul _).add
      ((ProbabilityTheory.memLp_two_gaussianLinearProcess summable_ar2TransferCoeff.2
        (t - 2)).const_mul _)
  have hae : ar2WindDiffProcess t =ᵐ[μ] pastLin + εt :=
    ar2WindDiffProcess_recurrence_ae t
  have hcov_congr : cov[ar2WindDiffProcess t, εt; μ] = cov[pastLin + εt, εt; μ] := by
    change cov[ProbabilityTheory.gaussianLinearProcess ar2TransferCoeff t, εt; μ] =
      cov[pastLin + εt, εt; μ]
    rw [ProbabilityTheory.covariance_eq_sub
      (ProbabilityTheory.memLp_two_gaussianLinearProcess summable_ar2TransferCoeff.2 t) hεt_mem,
      ProbabilityTheory.covariance_eq_sub (hpast_mem.add hεt_mem) hεt_mem]
    have hm1 : ∫ ω, ProbabilityTheory.gaussianLinearProcess ar2TransferCoeff t ω ∂μ =
        ∫ ω, (pastLin + εt) ω ∂μ :=
      integral_congr_ae hae
    have hm2 : ∫ ω, (ProbabilityTheory.gaussianLinearProcess ar2TransferCoeff t * εt) ω ∂μ =
        ∫ ω, ((pastLin + εt) * εt) ω ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω hω
      simp only [Pi.mul_apply]
      have hω' : ProbabilityTheory.gaussianLinearProcess ar2TransferCoeff t ω = (pastLin + εt) ω :=
        hω
      rw [hω']
    change ∫ x, (ProbabilityTheory.gaussianLinearProcess ar2TransferCoeff t * εt) x ∂μ -
        (∫ x, ProbabilityTheory.gaussianLinearProcess ar2TransferCoeff t x ∂μ) *
          ∫ x, εt x ∂μ =
      ∫ x, ((pastLin + εt) * εt) x ∂μ -
        (∫ x, (pastLin + εt) x ∂μ) * ∫ x, εt x ∂μ
    rw [hm1, hm2]
  have hind_past : ProbabilityTheory.IndepFun pastLin εt μ := by
    have hcomp : pastLin =
        (fun p : ℝ × ℝ ↦ (9 / 10 : ℝ) * p.1 + (1 / 20 : ℝ) * p.2) ∘
          (fun ω : ℤ → ℝ ↦ (ar2WindDiffProcess (t - 1) ω, ar2WindDiffProcess (t - 2) ω)) :=
      rfl
    rw [hcomp]
    refine (ar2Innovation_indepFun_past t).symm.comp ?_ measurable_id
    fun_prop
  have hcov_past : cov[pastLin, εt; μ] = 0 :=
    hind_past.covariance_eq_zero hpast_mem hεt_mem
  have hvar_εt : Var[εt; μ] = 1 := by
    have hlaw : ProbabilityTheory.HasLaw εt (ProbabilityTheory.gaussianReal 0 1) μ :=
      ⟨(measurable_pi_apply t).aemeasurable, hεt_mp.map_eq⟩
    rw [hlaw.variance_eq, ProbabilityTheory.variance_id_gaussianReal]
    simp
  rw [hcov_congr, ProbabilityTheory.covariance_add_left hpast_mem hεt_mem hεt_mem, hcov_past,
    zero_add, ProbabilityTheory.covariance_self (measurable_pi_apply t).aemeasurable, hvar_εt]

end AR2WindModel

end Papers.arxiv_2603_04734
