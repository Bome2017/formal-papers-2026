module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, Gregory Cousins, Haitz
   Sáez de Ocáriz Borde, Bum Jun Kim, Simone Brugiapaglia, "Every Feedforward Neural Network
   Definable in an o-Minimal Structure Has Finite Sample Complexity", arXiv:2605.07097 (v1),
   https://arxiv.org/abs/2605.07097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import PaperLib.Analysis.AnalyticOMinimality.SpeisseggerProof
public import PaperLib.Analysis.AnalyticOMinimality.WilkieExponential
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort

/-!
# Directed Acyclic Graphs, O-Minimal Definable Maps, and Feedforward `𝔾`-Neural Networks

Formalizes Section 2 (`Background and Preliminaries`) and Appendix B.1 (`Proof of the Key Insight`)
of Kratsios, Cousins, Sáez de Ocáriz Borde, Kim, and Brugiapaglia (`arXiv:2605.07097v1`), proving
joint definability of feedforward `𝔾`-neural networks in inputs and parameters over any o-minimal
structure expanding the real field, together with the partial-domain extension for gates defined on
definable subsets.

## Main declarations

- **Indicators and intervals**: `setIndicator`, `propIndicator`, `posIndicator`, `IsPaperInterval`.
- **Directed acyclic graphs**: `IsDAG`, `dagParents`, `dagInputNodes`, `dagCompNodes`,
  `dagOutputNodes`, `dagReachLe`, `dagParentFinset`, `dagInputFinset`, `dagCompFinset`,
  `dagOutputFinset`, `isDAG_of_adj_lt`, `IsDAG.exists_topologicalIso`.
- **O-minimal structures and definable maps**: `isDefinable_of_le`,
  `isDefinable_of_isSemialgebraic`,
  `semialgebraicOMinimalStructure_le`, `isDefinable_image_init`,
  `exists_finite_points_and_paperIntervals_of_definable_one`, `semialgebraic_le_exp_le_anExp`,
  `isDefinableFun_exp_expOMinimalStructure`, `isPfaffianClosureOf_pfaffianClosureMin`,
  `isDefinableMap_iff_definable_graph`, `fintypeBlockConcat`, `finsetBlockConcat`,
  `isDefinableMap_fintypeBlockConcat`, `isDefinableMap_finsetBlockConcat`.
- **Gate dictionaries and `𝔾`-neural networks**: `ParametricGate`, `GateDictionary`,
  `DefinableGateDictionary`, `GNeuralNetwork`, `IsGNeuralNetwork`,
  `isDefinableMap_of_isGNeuralNetwork`, `PartialParametricGate`, `PartialGateDictionary`,
  `DefinablePartialGateDictionary`, `PartialGNeuralNetwork`, `IsPartialGNeuralNetwork`,
  `isDefinableMap_of_isPartialGNeuralNetwork`.

## Source correspondence

- `00___arxiv.tex` (`arXiv:2605.07097v1`):
  - Section 2.1 (`L268-278`): `setIndicator`, `propIndicator`, `posIndicator`, `IsPaperInterval`.
  - `\label{def:dag}` (`L280-291`, `L407-415`): `IsDAG`, `isDAG_iff_nonempty_and_isAcyclic`,
    `dagParents`, `dagInputNodes`, `dagCompNodes`, `dagOutputNodes`, `dagReachLe`,
    `isPartialOrder_dagReachLe`, `IsDAG.exists_topologicalIso`.
  - `\label{def:o-minimal-structure}` (`L302-332`): `isDefinable_of_isSemialgebraic`,
    `semialgebraicOMinimalStructure_le`, `definableSets_boolean_closure`, `isDefinable_prod`,
    `isDefinable_image_init`, `exists_finite_points_and_paperIntervals_of_definable_one`,
    `semialgebraic_le_exp_le_anExp`, `isPfaffianClosureOf_pfaffianClosureMin`.
  - `\label{def:definable-map}` (`L334-350`): `isDefinableMap_iff_definable_graph`,
    `isDefinableMap_finAppend`, `isDefinableMap_fintypeBlockConcat`,
    `isDefinableMap_finsetBlockConcat`.
  - `\label{eq:layer_dict}`, `\label{defn:ANN}` (`L364-491`): `ParametricGate`, `GateDictionary`,
    `GNeuralNetwork`, `IsGNeuralNetwork`.
  - `\label{prop:key_insight}` (`L496-500`, proof `L1357-1405`):
    `GNeuralNetwork.isDefinableMap_jointEval`, `isDefinableMap_of_isGNeuralNetwork`.
  - `\label{ass:bigass}` (`L503-506`): `DefinableGateDictionary`.
  - Appendix B.1 partial-domain remark (`L490`, `L1406-1408`): `PartialParametricGate`,
    `PartialGNeuralNetwork`, `IsPartialGNeuralNetwork`,
    `PartialGNeuralNetwork.isDefinable_jointDom`, `PartialGNeuralNetwork.isDefinableMap_jointEval`,
    `isDefinableMap_of_isPartialGNeuralNetwork`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_07097

open Set Finset Function Relation
open Real (OMinimalStructure)

/-! ### 1. Indicators and Real Open Intervals -/

/-- Real-valued `{0, 1}`-indicator function `I_A : α → ℝ` of a subset `A ⊆ α`. -/
def setIndicator {α : Type*} (A : Set α) (x : α) : ℝ := A.indicator (1 : α → ℝ) x
lemma setIndicator_def {α : Type*} (A : Set α) (x : α) :
    setIndicator A x = A.indicator (1 : α → ℝ) x := by rfl

@[simp] theorem setIndicator_of_mem {α : Type*} {A : Set α} {x : α} (hx : x ∈ A) :
    setIndicator A x = 1 := by simp [setIndicator, hx]
@[simp] theorem setIndicator_of_notMem {α : Type*} {A : Set α} {x : α} (hx : x ∉ A) :
    setIndicator A x = 0 := by simp [setIndicator, hx]
theorem setIndicator_univ {α : Type*} (x : α) : setIndicator Set.univ x = 1 := by
  simp [setIndicator]
theorem setIndicator_empty {α : Type*} (x : α) : setIndicator (∅ : Set α) x = 0 := by
  simp [setIndicator]

theorem setIndicator_eq_one_or_zero {α : Type*} (A : Set α) (x : α) :
    setIndicator A x = 1 ∨ setIndicator A x = 0 := by
  by_cases hx : x ∈ A <;> [exact .inl (setIndicator_of_mem hx);
    exact .inr (setIndicator_of_notMem hx)]

@[simp] theorem setIndicator_eq_one_iff {α : Type*} {A : Set α} {x : α} :
    setIndicator A x = 1 ↔ x ∈ A := by by_cases hx : x ∈ A <;> simp [hx]
@[simp] theorem setIndicator_eq_zero_iff {α : Type*} {A : Set α} {x : α} :
    setIndicator A x = 0 ↔ x ∉ A := by by_cases hx : x ∈ A <;> simp [hx]

theorem setIndicator_nonneg {α : Type*} (A : Set α) (x : α) : 0 ≤ setIndicator A x := by
  rcases setIndicator_eq_one_or_zero A x with h0 | h0 <;> linarith
theorem setIndicator_le_one {α : Type*} (A : Set α) (x : α) : setIndicator A x ≤ 1 := by
  rcases setIndicator_eq_one_or_zero A x with h0 | h0 <;> linarith
theorem setIndicator_mem_Icc {α : Type*} (A : Set α) (x : α) :
    setIndicator A x ∈ Set.Icc (0 : ℝ) 1 := ⟨setIndicator_nonneg A x, setIndicator_le_one A x⟩

/-- Boolean-to-real `{0, 1}`-indicator `I(P)` sending true propositions to `1` and false to `0`. -/
def propIndicator (P : Prop) : ℝ := by classical exact if P then 1 else 0
lemma propIndicator_def (P : Prop) [Decidable P] : propIndicator P = if P then 1 else 0 := by
  unfold propIndicator; split_ifs <;> rfl

theorem propIndicator_of_true {P : Prop} (hP : P) : propIndicator P = 1 := by
  classical simp [propIndicator_def, hP]
theorem propIndicator_of_false {P : Prop} (hP : ¬ P) : propIndicator P = 0 := by
  classical simp [propIndicator_def, hP]

@[simp] theorem propIndicator_true : propIndicator True = 1 := propIndicator_of_true trivial
@[simp] theorem propIndicator_false : propIndicator False = 0 := propIndicator_of_false not_false

@[simp] theorem propIndicator_eq_one_iff {P : Prop} : propIndicator P = 1 ↔ P := by
  refine ⟨fun h1 ↦ by_contra fun hnP ↦ ?_, propIndicator_of_true⟩
  linarith [propIndicator_of_false hnP]
@[simp] theorem propIndicator_eq_zero_iff {P : Prop} : propIndicator P = 0 ↔ ¬ P := by
  refine ⟨fun h0 hP ↦ ?_, propIndicator_of_false⟩
  linarith [propIndicator_of_true hP]

theorem propIndicator_eq_one_or_zero (P : Prop) : propIndicator P = 1 ∨ propIndicator P = 0 := by
  by_cases hP : P <;> [exact .inl (propIndicator_of_true hP);
    exact .inr (propIndicator_of_false hP)]
theorem propIndicator_nonneg (P : Prop) : 0 ≤ propIndicator P := by
  rcases propIndicator_eq_one_or_zero P with h0 | h0 <;> linarith
theorem propIndicator_le_one (P : Prop) : propIndicator P ≤ 1 := by
  rcases propIndicator_eq_one_or_zero P with h0 | h0 <;> linarith
theorem setIndicator_eq_propIndicator {α : Type*} (A : Set α) (x : α) :
    setIndicator A x = propIndicator (x ∈ A) := by
  by_cases hx : x ∈ A <;> [rw [setIndicator_of_mem hx, propIndicator_of_true hx];
    rw [setIndicator_of_notMem hx, propIndicator_of_false hx]]

/-- Strict positivity threshold indicator `I_{(0, ∞)} : ℝ → ℝ`. -/
def posIndicator (t : ℝ) : ℝ := setIndicator (Set.Ioi 0) t
lemma posIndicator_def (t : ℝ) : posIndicator t = setIndicator (Set.Ioi 0) t := by rfl

theorem posIndicator_of_pos {t : ℝ} (ht : 0 < t) : posIndicator t = 1 := setIndicator_of_mem ht
theorem posIndicator_of_nonpos {t : ℝ} (ht : t ≤ 0) : posIndicator t = 0 :=
  setIndicator_of_notMem (not_lt.mpr ht)
@[simp] theorem posIndicator_zero : posIndicator 0 = 0 := posIndicator_of_nonpos le_rfl
@[simp] theorem posIndicator_eq_one_iff {t : ℝ} : posIndicator t = 1 ↔ 0 < t := by
  exact setIndicator_eq_one_iff
@[simp] theorem posIndicator_eq_zero_iff {t : ℝ} : posIndicator t = 0 ↔ t ≤ 0 := by
  rw [posIndicator_def, setIndicator_eq_zero_iff, Set.mem_Ioi, not_lt]
theorem posIndicator_eq_one_or_zero (t : ℝ) : posIndicator t = 1 ∨ posIndicator t = 0 :=
  setIndicator_eq_one_or_zero (Set.Ioi 0) t
theorem posIndicator_nonneg (t : ℝ) : 0 ≤ posIndicator t := setIndicator_nonneg (Set.Ioi 0) t
theorem posIndicator_le_one (t : ℝ) : posIndicator t ≤ 1 := setIndicator_le_one (Set.Ioi 0) t
theorem posIndicator_preimage_singleton_zero : posIndicator ⁻¹' ({0} : Set ℝ) = Set.Iic 0 := by
  ext t; simp
theorem posIndicator_preimage_singleton_one : posIndicator ⁻¹' ({1} : Set ℝ) = Set.Ioi 0 := by
  ext t; simp

/-- Open interval in `ℝ` of one of the three forms `(a, b)`, `(-∞, a)`, or `(b, ∞)` (`a, b ∈ ℝ`). -/
def IsPaperInterval (I : Set ℝ) : Prop :=
  (∃ a b : ℝ, I = Set.Ioo a b) ∨ (∃ a : ℝ, I = Set.Iio a) ∨ (∃ b : ℝ, I = Set.Ioi b)
lemma isPaperInterval_def (I : Set ℝ) :
    IsPaperInterval I =
      ((∃ a b : ℝ, I = Set.Ioo a b) ∨ (∃ a : ℝ, I = Set.Iio a) ∨ (∃ b : ℝ, I = Set.Ioi b)) := by
  rfl
@[simp] theorem isPaperInterval_iff {I : Set ℝ} :
    IsPaperInterval I ↔
      (∃ a b : ℝ, I = Set.Ioo a b) ∨ (∃ a : ℝ, I = Set.Iio a) ∨ (∃ b : ℝ, I = Set.Ioi b) := by
  rfl

/-! ### 2. Directed Acyclic Graphs and Topological Node Orderings -/

/-- A directed graph `G` on `V` is a *directed acyclic graph (DAG)* if `V` is nonempty, `G` is
loopless, and `G` has no nonempty directed closed walks. -/
def IsDAG (V : Type*) (G : Digraph V) : Prop := Nonempty V ∧ G.IsLoopless ∧ G.IsAcyclic
lemma isDAG_def (V : Type*) (G : Digraph V) :
    IsDAG V G = (Nonempty V ∧ G.IsLoopless ∧ G.IsAcyclic) := by rfl
@[simp] theorem isDAG_iff {V : Type*} {G : Digraph V} :
    IsDAG V G ↔ Nonempty V ∧ G.IsLoopless ∧ G.IsAcyclic := by rfl

/-- Since `Digraph.IsAcyclic` implies `IsLoopless`, `IsDAG V G` is equivalent to `Nonempty V` and
`G.IsAcyclic`. -/
theorem isDAG_iff_nonempty_and_isAcyclic {V : Type*} {G : Digraph V} :
    IsDAG V G ↔ Nonempty V ∧ G.IsAcyclic := by
  rw [isDAG_iff]
  exact ⟨fun ⟨hne, _, hacyc⟩ ↦ ⟨hne, hacyc⟩, fun ⟨hne, hacyc⟩ ↦ ⟨hne, hacyc.isLoopless, hacyc⟩⟩

theorem IsDAG.nonempty {V : Type*} {G : Digraph V} (hG : IsDAG V G) : Nonempty V :=
  (isDAG_iff.mp hG).1
theorem IsDAG.isLoopless {V : Type*} {G : Digraph V} (hG : IsDAG V G) : G.IsLoopless :=
  (isDAG_iff.mp hG).2.1
theorem IsDAG.isAcyclic {V : Type*} {G : Digraph V} (hG : IsDAG V G) : G.IsAcyclic :=
  (isDAG_iff.mp hG).2.2

/-- The parent set `Pa_G(v) = {u ∈ V | (u, v) ∈ E}` of a node `v` in `G`. -/
def dagParents {V : Type*} (G : Digraph V) (v : V) : Set V := G.inNeighborSet v
lemma dagParents_def {V : Type*} (G : Digraph V) (v : V) :
    dagParents G v = G.inNeighborSet v := by rfl
@[simp] theorem mem_dagParents_iff {V : Type*} {G : Digraph V} {u v : V} :
    u ∈ dagParents G v ↔ G.Adj u v := by rfl

/-- The set `in(G)` of input (parentless / source) nodes of `G`. -/
def dagInputNodes {V : Type*} (G : Digraph V) : Set V := {v | G.IsSource v}
lemma dagInputNodes_def {V : Type*} (G : Digraph V) :
    dagInputNodes G = {v | G.IsSource v} := by rfl
@[simp] theorem mem_dagInputNodes_iff {V : Type*} {G : Digraph V} {v : V} :
    v ∈ dagInputNodes G ↔ G.IsSource v := by rfl
theorem mem_dagInputNodes_iff_dagParents_eq_empty {V : Type*} {G : Digraph V} {v : V} :
    v ∈ dagInputNodes G ↔ dagParents G v = ∅ := by
  rw [mem_dagInputNodes_iff, dagParents_def, Digraph.isSource_iff_inNeighborSet_eq_empty]

/-- The set `comp(G)` of computation (non-input) nodes of `G`. -/
def dagCompNodes {V : Type*} (G : Digraph V) : Set V := {v | ¬ G.IsSource v}
lemma dagCompNodes_def {V : Type*} (G : Digraph V) :
    dagCompNodes G = {v | ¬ G.IsSource v} := by rfl
@[simp] theorem mem_dagCompNodes_iff {V : Type*} {G : Digraph V} {v : V} :
    v ∈ dagCompNodes G ↔ ¬ G.IsSource v := by rfl

theorem dagInputNodes_union_dagCompNodes {V : Type*} (G : Digraph V) :
    dagInputNodes G ∪ dagCompNodes G = Set.univ := by
  ext v; simp only [Set.mem_union, mem_dagInputNodes_iff, mem_dagCompNodes_iff, Set.mem_univ]
  exact ⟨fun _ ↦ trivial, fun _ ↦ em (G.IsSource v)⟩
theorem disjoint_dagInputNodes_dagCompNodes {V : Type*} (G : Digraph V) :
    Disjoint (dagInputNodes G) (dagCompNodes G) := by
  refine Set.disjoint_left.mpr fun _ h₁ h₂ ↦ ?_
  exact (mem_dagCompNodes_iff.mp h₂) (mem_dagInputNodes_iff.mp h₁)

/-- The set `out(G)` of output (childless / sink) nodes of `G`. -/
def dagOutputNodes {V : Type*} (G : Digraph V) : Set V := {v | G.IsSink v}
lemma dagOutputNodes_def {V : Type*} (G : Digraph V) :
    dagOutputNodes G = {v | G.IsSink v} := by rfl
@[simp] theorem mem_dagOutputNodes_iff {V : Type*} {G : Digraph V} {v : V} :
    v ∈ dagOutputNodes G ↔ G.IsSink v := by rfl

/-- Reflexive-transitive reachability relation `u ≲ v` specifying the forward-pass partial order. -/
def dagReachLe {V : Type*} (G : Digraph V) (u v : V) : Prop := ReflTransGen G.Adj u v
lemma dagReachLe_def {V : Type*} (G : Digraph V) (u v : V) :
    dagReachLe G u v = ReflTransGen G.Adj u v := by rfl
@[simp] theorem dagReachLe_iff {V : Type*} {G : Digraph V} {u v : V} :
    dagReachLe G u v ↔ ReflTransGen G.Adj u v := by rfl
theorem dagReachLe_iff_eq_or_transGen {V : Type*} {G : Digraph V} {u v : V} :
    dagReachLe G u v ↔ u = v ∨ TransGen G.Adj u v := by
  rw [dagReachLe_iff, reflTransGen_iff_eq_or_transGen, eq_comm]
theorem isPartialOrder_dagReachLe {V : Type*} {G : Digraph V} (hG : G.IsAcyclic) :
    IsPartialOrder V (dagReachLe G) := by
  change IsPartialOrder V (ReflTransGen G.Adj); exact hG.isPartialOrder_reflTransGen

/-- Finite `Finset` of parents `Pa_G(v)` of `v` on a finite vertex type. -/
def dagParentFinset {V : Type*} [Fintype V] (G : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter (fun u ↦ G.Adj u v)
lemma dagParentFinset_def {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    dagParentFinset G v = Finset.univ.filter (fun u ↦ G.Adj u v) := by unfold dagParentFinset; congr
@[simp] theorem mem_dagParentFinset_iff {V : Type*} [Fintype V] {G : Digraph V} {u v : V} :
    u ∈ dagParentFinset G v ↔ G.Adj u v := by classical simp [dagParentFinset]
@[simp] theorem coe_dagParentFinset {V : Type*} [Fintype V] (G : Digraph V) (v : V) :
    (dagParentFinset G v : Set V) = dagParents G v := by ext u; simp

/-- Finite `Finset` of input nodes `in(G)` on a finite vertex type. -/
def dagInputFinset {V : Type*} [Fintype V] (G : Digraph V) : Finset V := by
  classical exact Finset.univ.filter (fun v ↦ G.IsSource v)
lemma dagInputFinset_def {V : Type*} [Fintype V] (G : Digraph V) [DecidablePred G.IsSource] :
    dagInputFinset G = Finset.univ.filter (fun v ↦ G.IsSource v) := by unfold dagInputFinset; congr
@[simp] theorem mem_dagInputFinset_iff {V : Type*} [Fintype V] {G : Digraph V} {v : V} :
    v ∈ dagInputFinset G ↔ G.IsSource v := by classical simp [dagInputFinset]
@[simp] theorem coe_dagInputFinset {V : Type*} [Fintype V] (G : Digraph V) :
    (dagInputFinset G : Set V) = dagInputNodes G := by ext v; simp

/-- Finite `Finset` of computation nodes `comp(G)` on a finite vertex type. -/
def dagCompFinset {V : Type*} [Fintype V] (G : Digraph V) : Finset V := by
  classical exact Finset.univ.filter (fun v ↦ ¬ G.IsSource v)
lemma dagCompFinset_def {V : Type*} [Fintype V] (G : Digraph V) [DecidablePred G.IsSource] :
    dagCompFinset G = Finset.univ.filter (fun v ↦ ¬ G.IsSource v) := by unfold dagCompFinset; congr
@[simp] theorem mem_dagCompFinset_iff {V : Type*} [Fintype V] {G : Digraph V} {v : V} :
    v ∈ dagCompFinset G ↔ ¬ G.IsSource v := by classical simp [dagCompFinset]
@[simp] theorem coe_dagCompFinset {V : Type*} [Fintype V] (G : Digraph V) :
    (dagCompFinset G : Set V) = dagCompNodes G := by ext v; simp

/-- Finite `Finset` of output nodes `out(G)` on a finite vertex type. -/
def dagOutputFinset {V : Type*} [Fintype V] (G : Digraph V) : Finset V := by
  classical exact Finset.univ.filter (fun v ↦ G.IsSink v)
lemma dagOutputFinset_def {V : Type*} [Fintype V] (G : Digraph V) [DecidablePred G.IsSink] :
    dagOutputFinset G = Finset.univ.filter (fun v ↦ G.IsSink v) := by unfold dagOutputFinset; congr
@[simp] theorem mem_dagOutputFinset_iff {V : Type*} [Fintype V] {G : Digraph V} {v : V} :
    v ∈ dagOutputFinset G ↔ G.IsSink v := by classical simp [dagOutputFinset]
@[simp] theorem coe_dagOutputFinset {V : Type*} [Fintype V] (G : Digraph V) :
    (dagOutputFinset G : Set V) = dagOutputNodes G := by ext v; simp

/-- Any digraph on `Fin n` (`0 < n`) whose directed arcs strictly increase indices is a DAG. -/
theorem isDAG_of_adj_lt {n : ℕ} (hn : 0 < n) {G : Digraph (Fin n)}
    (hlt : ∀ ⦃u v : Fin n⦄, G.Adj u v → u < v) : IsDAG (Fin n) G := by
  refine isDAG_iff_nonempty_and_isAcyclic.mpr ⟨⟨⟨0, hn⟩⟩, Digraph.isAcyclic_iff.mpr fun v hvv ↦ ?_⟩
  have hlt_tr : ∀ {x y : Fin n}, TransGen G.Adj x y → x < y := by
    intro x y htr; induction htr with
    | single hadj => exact hlt hadj
    | tail _ hadj ih => exact ih.trans (hlt hadj)
  exact lt_irrefl v (hlt_tr hvv)

/-- Every finite DAG `(W, G)` is isomorphic via `Digraph.Iso` to a topologically numbered DAG on
`Fin (Fintype.card W)` in which every directed arc satisfies `i < j`. -/
theorem IsDAG.exists_topologicalIso {W : Type*} [Fintype W] {G : Digraph W} (hG : IsDAG W G) :
    0 < Fintype.card W ∧ ∃ (G' : Digraph (Fin (Fintype.card W))) (φ : G.Iso G'),
      (∀ ⦃u v : W⦄, G.Adj u v → φ u < φ v) ∧ ∀ ⦃i j : Fin (Fintype.card W)⦄, G'.Adj i j → i < j :=
  by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hG.isAcyclic
  let G' : Digraph (Fin (Fintype.card W)) := ⟨fun i j ↦ G.Adj (σ.symm i) (σ.symm j)⟩
  exact ⟨@Fintype.card_pos W _ hG.nonempty, G',
    { toEquiv := σ, map_rel_iff' := fun {u v} ↦ by change G.Adj (σ.symm (σ u)) _ ↔ _; simp },
    fun _ _ huv ↦ hσ huv, fun _ _ hij ↦ by simpa using hσ hij⟩

/-! ### 3. O-Minimal Structures, Concrete Expansions, and Definable Map Calculus -/

theorem isDefinable_of_le {S₁ S₂ : OMinimalStructure} (hle : S₁ ≤ S₂) {n : ℕ}
    {A : Set (Fin n → ℝ)} (hA : S₁.IsDefinable A) : S₂.IsDefinable A :=
  OMinimalStructure.le_iff.mp hle n A hA

theorem isDefinableFun_of_le {S₁ S₂ : OMinimalStructure} (hle : S₁ ≤ S₂) {n : ℕ}
    {A : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hf : S₁.IsDefinableFun A f) :
    S₂.IsDefinableFun A f := isDefinable_of_le hle hf

theorem isDefinableMap_of_le {S₁ S₂ : OMinimalStructure} (hle : S₁ ≤ S₂) {n p : ℕ}
    {A : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin p → ℝ)} (hf : S₁.IsDefinableMap A f) :
    S₂.IsDefinableMap A f := ⟨isDefinable_of_le hle hf.1, fun i ↦ isDefinableFun_of_le hle (hf.2 i)⟩

/-- Every semialgebraic subset of `ℝ^n` is definable in every o-minimal structure on `ℝ`. -/
theorem isDefinable_of_isSemialgebraic (S : OMinimalStructure) {n : ℕ}
    {A : Set (Fin n → ℝ)} (hA : TauCeti.IsSemialgebraic A) : S.IsDefinable A :=
  TauCeti.IsSemialgebraic.induction
    (fun P ↦ OMinimalStructure.IsDefinable.poly_zero S P)
    (fun P ↦ (OMinimalStructure.IsDefinable.poly_le S P 0).compl.of_eq (by ext x; simp))
    (fun _ _ ih ↦ ih.compl) (fun _ _ _ _ ih₁ ih₂ ↦ ih₁.union ih₂) hA

/-- `Real.semialgebraicOMinimalStructure` is the least element of `Real.OMinimalStructure`. -/
theorem semialgebraicOMinimalStructure_le (S : OMinimalStructure) :
    Real.semialgebraicOMinimalStructure ≤ S :=
  OMinimalStructure.le_iff.mpr fun _ _ hA ↦ isDefinable_of_isSemialgebraic S
    (Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mp hA)

theorem isDefinableFun_of_semialgebraic (S : OMinimalStructure) {n : ℕ} {A : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : Real.semialgebraicOMinimalStructure.IsDefinableFun A f) :
    S.IsDefinableFun A f := isDefinableFun_of_le (semialgebraicOMinimalStructure_le S) hf

theorem isDefinableMap_of_semialgebraic (S : OMinimalStructure) {n p : ℕ} {A : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin p → ℝ)}
    (hf : Real.semialgebraicOMinimalStructure.IsDefinableMap A f) :
    S.IsDefinableMap A f := isDefinableMap_of_le (semialgebraicOMinimalStructure_le S) hf

/-- Boolean algebra closure of `S.definableSets n` for any `S : Real.OMinimalStructure`. -/
theorem definableSets_boolean_closure (S : OMinimalStructure) (n : ℕ) :
    (∅ : Set (Fin n → ℝ)) ∈ S.definableSets n ∧
      (Set.univ : Set (Fin n → ℝ)) ∈ S.definableSets n ∧
      (∀ A ∈ S.definableSets n, Aᶜ ∈ S.definableSets n) ∧
      (∀ A ∈ S.definableSets n, ∀ B ∈ S.definableSets n, A ∪ B ∈ S.definableSets n) ∧
      (∀ A ∈ S.definableSets n, ∀ B ∈ S.definableSets n, A ∩ B ∈ S.definableSets n) :=
  ⟨OMinimalStructure.IsDefinable.empty S n, OMinimalStructure.IsDefinable.univ S n,
    fun _ hA ↦ (OMinimalStructure.isDefinable_iff.mpr hA).compl,
    fun _ hA _ hB ↦ (OMinimalStructure.isDefinable_iff.mpr hA).union
      (OMinimalStructure.isDefinable_iff.mpr hB),
    fun _ hA _ hB ↦ (OMinimalStructure.isDefinable_iff.mpr hA).inter
      (OMinimalStructure.isDefinable_iff.mpr hB)⟩

/-- Product closure of definable sets in `Real.OMinimalStructure`. -/
theorem isDefinable_prod (S : OMinimalStructure) {m n : ℕ}
    {A : Set (Fin m → ℝ)} {B : Set (Fin n → ℝ)} (hA : S.IsDefinable A) (hB : S.IsDefinable B) :
    S.IsDefinable {z : Fin (m + n) → ℝ |
      OMinimalStructure.splitLeft z ∈ A ∧ OMinimalStructure.splitRight z ∈ B} := hA.prod hB

/-- Coordinate projection closure onto the first `n` coordinates (`Fin.init '' A`). -/
theorem isDefinable_image_init (S : OMinimalStructure) {n : ℕ}
    {A : Set (Fin (n + 1) → ℝ)} (hA : S.IsDefinable A) : S.IsDefinable (Fin.init '' A) := by
  refine hA.exists_snoc.of_eq (Set.ext fun x ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨Fin.snoc x t, ht, by simp⟩,
    fun ⟨z, hz, hzx⟩ ↦ ⟨z (Fin.last n), by rwa [← hzx, Fin.snoc_init_self]⟩⟩

/-- Equivalence between `Set.IsFiniteUnionOfPointsAndIntervals` on `ℝ` and finite unions of points
and open intervals of the forms `(a, b)`, `(-∞, a)`, or `(b, ∞)`. -/
theorem isFiniteUnionOfPointsAndIntervals_iff_paperIntervals {E : Set ℝ} :
    E.IsFiniteUnionOfPointsAndIntervals ↔
      ∃ (pts : Finset ℝ) (ivs : Finset (Set ℝ)),
        (∀ I ∈ ivs, IsPaperInterval I) ∧ E = (pts : Set ℝ) ∪ ⋃ I ∈ ivs, I := by
  classical
  rw [Set.isFiniteUnionOfPointsAndIntervals_iff_biUnion]
  constructor
  · rintro ⟨ptsS, ivsS, hptsS, hivsS, hivs_ray, hE⟩
    let pts : Finset ℝ := hptsS.toFinset
    let ivs0 : Finset (Set ℝ) := hivsS.toFinset
    let ivs' : Finset (Set ℝ) := (ivs0.erase ∅).biUnion fun I ↦
      if I = Set.univ then ({Set.Iio (1 : ℝ), Set.Ioi (0 : ℝ)} : Finset (Set ℝ)) else {I}
    refine ⟨pts, ivs', fun J hJ ↦ ?_, hE.trans ?_⟩
    · obtain ⟨I, hI, hJI⟩ := Finset.mem_biUnion.mp hJ
      have hI_ne : I ≠ ∅ := (Finset.mem_erase.mp hI).1
      have hI_ray : I.IsOpenIntervalOrRay :=
        hivs_ray I (hivsS.mem_toFinset.mp (Finset.mem_erase.mp hI).2)
      rw [isPaperInterval_iff]
      split_ifs at hJI with hI_univ
      · rcases Finset.mem_insert.mp hJI with rfl | hJ0
        · exact .inr (.inl ⟨1, rfl⟩)
        · rw [Finset.mem_singleton.mp hJ0]; exact .inr (.inr ⟨0, rfl⟩)
      · rw [Finset.mem_singleton.mp hJI]
        rcases Set.isOpenIntervalOrRay_iff.mp hI_ray with rfl | rfl | hlt | hgt | hoo
        · exact (hI_ne rfl).elim
        · exact (hI_univ rfl).elim
        · exact .inr (.inl hlt)
        · exact .inr (.inr hgt)
        · exact .inl hoo
    · ext x
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe, pts, Set.Finite.mem_toFinset]
      refine or_congr_right ⟨fun ⟨I, hI, hxI⟩ ↦ ?_, fun ⟨J, hJ, hxJ⟩ ↦ ?_⟩
      · have hne : I ≠ ∅ := fun h0 ↦ by simp [h0] at hxI
        have hIe : I ∈ ivs0.erase ∅ := Finset.mem_erase.mpr ⟨hne, hivsS.mem_toFinset.mpr hI⟩
        by_cases huniv : I = Set.univ
        · by_cases hx1 : x < 1
          · exact ⟨Set.Iio 1, Finset.mem_biUnion.mpr ⟨I, hIe, by simp [huniv]⟩, hx1⟩
          · exact ⟨Set.Ioi 0, Finset.mem_biUnion.mpr ⟨I, hIe, by simp [huniv]⟩,
              Set.mem_Ioi.mpr (by linarith)⟩
        · exact ⟨I, Finset.mem_biUnion.mpr ⟨I, hIe, by simp [huniv]⟩, hxI⟩
      · obtain ⟨I, hI, hJI⟩ := Finset.mem_biUnion.mp hJ
        have hIS : I ∈ ivsS := hivsS.mem_toFinset.mp (Finset.mem_erase.mp hI).2
        split_ifs at hJI with huniv
        · exact ⟨I, hIS, by simp [huniv]⟩
        · exact ⟨J, (Finset.mem_singleton.mp hJI) ▸ hIS, hxJ⟩
  · rintro ⟨pts, ivs, hivs, hE⟩
    refine ⟨(pts : Set ℝ), (ivs : Set (Set ℝ)), pts.finite_toSet, ivs.finite_toSet,
      fun I hI ↦ ?_, ?_⟩
    · rcases isPaperInterval_iff.mp (hivs I (Finset.mem_coe.mp hI)) with
        ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact .Ioo a b
      · exact .Iio a
      · exact .Ioi b
    · simpa only [Finset.mem_coe] using hE

/-- One-dimensional o-minimality of `S` in terms of points and open intervals `(a, b)`, `(-∞, a)`,
`(b, ∞)`. -/
theorem exists_finite_points_and_paperIntervals_of_definable_one (S : OMinimalStructure)
    {A : Set (Fin 1 → ℝ)} (hA : S.IsDefinable A) :
    ∃ (pts : Finset ℝ) (ivs : Finset (Set ℝ)),
      (∀ I ∈ ivs, IsPaperInterval I) ∧ {t : ℝ | ![t] ∈ A} = (pts : Set ℝ) ∪ ⋃ I ∈ ivs, I :=
  isFiniteUnionOfPointsAndIntervals_iff_paperIntervals.mp
    hA.isFiniteUnionOfPointsAndIntervals_fin_one

/-- Hierarchy of concrete o-minimal structures `ℝ_alg ≤ ℝ_exp ≤ ℝ_{an,exp}` on `ℝ`. -/
theorem semialgebraic_le_exp_le_anExp :
    Real.semialgebraicOMinimalStructure ≤ Real.expOMinimalStructure ∧
      Real.expOMinimalStructure ≤ Real.anExpOMinimalStructure :=
  ⟨semialgebraicOMinimalStructure_le Real.expOMinimalStructure, Real.expOMinimalStructure_le_anExp⟩

/-- Global exponential `x ↦ exp(x_0)` is definable on `ℝ` in `ℝ_exp` and `ℝ_{an,exp}`. -/
theorem isDefinableFun_exp_expOMinimalStructure :
    Real.expOMinimalStructure.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) :=
  Real.expUnaryFun_def ▸
    Real.isExpansion_expOMinimalStructure Real.expUnaryFun_mem_expFunctionFamily

theorem isDefinableFun_exp_anExpOMinimalStructure :
    Real.anExpOMinimalStructure.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) :=
  isDefinableFun_of_le Real.expOMinimalStructure_le_anExp isDefinableFun_exp_expOMinimalStructure

/-- `Real.pfaffianClosureMin S` is the minimal Pfaffian-closed o-minimal expansion `𝒫(S)` of `S`. -/
theorem isPfaffianClosureOf_pfaffianClosureMin (S : OMinimalStructure) :
    S.IsPfaffianClosureOf (Real.pfaffianClosureMin S) := by
  obtain ⟨P, hP⟩ := Real.speissegger_pfaffianClosure_proof S
  have hle₁ : Real.pfaffianClosureMin S ≤ P := OMinimalStructure.le_iff.mpr fun _ _ hA ↦
    Set.mem_iInter₂.mp hA P ⟨hP.1.1, hP.1.2⟩
  have hS_le : S ≤ Real.pfaffianClosureMin S := OMinimalStructure.le_iff.mpr fun n A hA ↦
    Set.mem_iInter₂.mpr fun Q hQ ↦ OMinimalStructure.le_iff.mp hQ.1 n A hA
  have hPf : (Real.pfaffianClosureMin S).IsPfaffianClosed :=
    OMinimalStructure.isPfaffianClosed_iff.mpr fun n U a L hUo hUd hac had hanz hL ↦
      Set.mem_iInter₂.mpr fun Q hQ ↦ OMinimalStructure.isPfaffianClosed_iff.mp hQ.2 n U a L hUo
        (Set.mem_iInter₂.mp hUd Q hQ) hac
        ⟨Set.mem_iInter₂.mp hUd Q hQ, fun i ↦ Set.mem_iInter₂.mp (had.2 i) Q hQ⟩ hanz hL
  rwa [le_antisymm (hP.2 _ ⟨hS_le, hPf⟩) hle₁] at hP

theorem le_pfaffianClosureMin (S : OMinimalStructure) : S ≤ Real.pfaffianClosureMin S :=
  (isPfaffianClosureOf_pfaffianClosureMin S).1.1
theorem isPfaffianClosed_pfaffianClosureMin (S : OMinimalStructure) :
    (Real.pfaffianClosureMin S).IsPfaffianClosed := (isPfaffianClosureOf_pfaffianClosureMin S).1.2

/-- Graph characterization of definable maps: `f : A → ℝ^p` (`A ⊆ ℝ^n`) is `S`-definable on `A` iff
its graph `Γ_f = {(x, f(x)) ∈ ℝ^{n + p} : x ∈ A}` is definable in `S`. -/
theorem isDefinableMap_iff_definable_graph (S : OMinimalStructure) {n p : ℕ}
    {A : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin p → ℝ)} :
    S.IsDefinableMap A f ↔ S.IsDefinable {z : Fin (n + p) → ℝ |
      OMinimalStructure.splitLeft z ∈ A ∧
        OMinimalStructure.splitRight z = f (OMinimalStructure.splitLeft z)} := by
  refine ⟨fun hf ↦ OMinimalStructure.IsDefinable.graph_map hf, fun hG ↦ ?_⟩
  have hA : S.IsDefinable A := hG.exists_append.of_eq <| Set.ext fun x ↦ by
    simp only [Set.mem_ofPred_eq, OMinimalStructure.splitLeft_append,
      OMinimalStructure.splitRight_append]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨f x, hx, rfl⟩⟩
  refine ⟨hA, fun i ↦ ?_⟩
  let σ : Fin (n + p) → Fin ((n + 1) + p) :=
    Fin.addCases (fun j ↦ Fin.castAdd p j.castSucc) (fun k ↦ Fin.natAdd (n + 1) k)
  refine ((hG.preimage_coord σ).inter
    (OMinimalStructure.IsDefinable.eq_coord S (Fin.castAdd p (Fin.last n))
      (Fin.natAdd (n + 1) i))).exists_append.of_eq (Set.ext fun w ↦ ?_)
  have hL : ∀ y : Fin p → ℝ, OMinimalStructure.splitLeft (Fin.append w y ∘ σ) = Fin.init w :=
    fun y ↦ funext fun j ↦ by
      change Fin.append w y (σ (Fin.castAdd p j)) = w j.castSucc; simp [σ, Fin.append_left]
  have hR : ∀ y : Fin p → ℝ, OMinimalStructure.splitRight (Fin.append w y ∘ σ) = y :=
    fun y ↦ funext fun k ↦ by
      change Fin.append w y (σ (Fin.natAdd n k)) = y k; simp [σ, Fin.append_right]
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hL, hR, Fin.append_left, Fin.append_right]
  exact ⟨fun ⟨_, ⟨hwA, hfy⟩, hwi⟩ ↦ ⟨hwA, hwi.trans (congrFun hfy i)⟩,
    fun ⟨hwA, hwi⟩ ↦ ⟨f (Fin.init w), ⟨hwA, rfl⟩, hwi⟩⟩

/-! ### 4. Algebraic, Indicator, and Block-Concatenation Combinators for Definable Maps -/

theorem isDefinableMap_id (S : OMinimalStructure) {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : S.IsDefinable U) : S.IsDefinableMap U id :=
  ⟨hU, fun i ↦ OMinimalStructure.IsDefinableFun.proj hU i⟩

theorem isDefinableMap_const (S : OMinimalStructure) {n p : ℕ} {U : Set (Fin n → ℝ)}
    (hU : S.IsDefinable U) (c : Fin p → ℝ) : S.IsDefinableMap U (fun _ ↦ c) :=
  ⟨hU, fun i ↦ OMinimalStructure.IsDefinableFun.const hU (c i)⟩

theorem isDefinableMap_mono {S : OMinimalStructure} {n p : ℕ} {U V : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin p → ℝ)} (hf : S.IsDefinableMap U f)
    (hV : S.IsDefinable V) (hVU : V ⊆ U) : S.IsDefinableMap V f :=
  ⟨hV, fun i ↦ (hf.2 i).mono hV hVU⟩

theorem isDefinableMap_congr {S : OMinimalStructure} {n p : ℕ} {U : Set (Fin n → ℝ)}
    {f g : (Fin n → ℝ) → (Fin p → ℝ)} (hf : S.IsDefinableMap U f) (hfg : Set.EqOn f g U) :
    S.IsDefinableMap U g := ⟨hf.1, fun i ↦ (hf.2 i).congr fun _ hx ↦ congrFun (hfg hx) i⟩

theorem isDefinableMap_add {S : OMinimalStructure} {n p : ℕ} {U : Set (Fin n → ℝ)}
    {f g : (Fin n → ℝ) → (Fin p → ℝ)} (hf : S.IsDefinableMap U f) (hg : S.IsDefinableMap U g) :
    S.IsDefinableMap U (fun x ↦ f x + g x) := ⟨hf.1, fun i ↦ (hf.2 i).add (hg.2 i)⟩

theorem isDefinableMap_sub {S : OMinimalStructure} {n p : ℕ} {U : Set (Fin n → ℝ)}
    {f g : (Fin n → ℝ) → (Fin p → ℝ)} (hf : S.IsDefinableMap U f) (hg : S.IsDefinableMap U g) :
    S.IsDefinableMap U (fun x ↦ f x - g x) := ⟨hf.1, fun i ↦ (hf.2 i).sub (hg.2 i)⟩

theorem isDefinableMap_smul {S : OMinimalStructure} {n p : ℕ} {U : Set (Fin n → ℝ)}
    (c : ℝ) {f : (Fin n → ℝ) → (Fin p → ℝ)} (hf : S.IsDefinableMap U f) :
    S.IsDefinableMap U (fun x ↦ c • f x) :=
  ⟨hf.1, fun i ↦ (OMinimalStructure.IsDefinableFun.const hf.1 c).mul (hf.2 i)⟩

theorem isDefinableFun_sum {S : OMinimalStructure} {ι : Type*} {n : ℕ} (s : Finset ι)
    {U : Set (Fin n → ℝ)} (hU : S.IsDefinable U) {F : ι → (Fin n → ℝ) → ℝ}
    (hF : ∀ i ∈ s, S.IsDefinableFun U (F i)) : S.IsDefinableFun U (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OMinimalStructure.IsDefinableFun.const hU 0
  | insert a s ha ih =>
    refine ((hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ ?_
    simp [Finset.sum_insert ha]

theorem isDefinableMap_splitLeft (S : OMinimalStructure) {p n : ℕ} {U : Set (Fin (p + n) → ℝ)}
    (hU : S.IsDefinable U) : S.IsDefinableMap U OMinimalStructure.splitLeft :=
  ⟨hU, fun i ↦ OMinimalStructure.IsDefinableFun.proj hU (Fin.castAdd n i)⟩

theorem isDefinableMap_splitRight (S : OMinimalStructure) {p n : ℕ} {U : Set (Fin (p + n) → ℝ)}
    (hU : S.IsDefinable U) : S.IsDefinableMap U OMinimalStructure.splitRight :=
  ⟨hU, fun j ↦ OMinimalStructure.IsDefinableFun.proj hU (Fin.natAdd p j)⟩

theorem isDefinableMap_reindex {S : OMinimalStructure} {n m₁ m₂ : ℕ} {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m₁ → ℝ)} (hf : S.IsDefinableMap U f) (σ : Fin m₂ → Fin m₁) :
    S.IsDefinableMap U (fun x ↦ f x ∘ σ) := ⟨hf.1, fun j ↦ hf.2 (σ j)⟩

/-- Coordinatewise concatenation `x ↦ Fin.append (f₁ x) (f₂ x)` of two `S`-definable maps on `U`. -/
theorem isDefinableMap_finAppend {S : OMinimalStructure} {n m₁ m₂ : ℕ} {U : Set (Fin n → ℝ)}
    {f₁ : (Fin n → ℝ) → (Fin m₁ → ℝ)} {f₂ : (Fin n → ℝ) → (Fin m₂ → ℝ)}
    (hf₁ : S.IsDefinableMap U f₁) (hf₂ : S.IsDefinableMap U f₂) :
    S.IsDefinableMap U (fun x ↦ Fin.append (f₁ x) (f₂ x)) :=
  ⟨hf₁.1, Fin.addCases
    (fun i ↦ (hf₁.2 i).congr fun x _ ↦ (Fin.append_left (f₁ x) (f₂ x) i).symm)
    (fun j ↦ (hf₂.2 j).congr fun x _ ↦ (Fin.append_right (f₁ x) (f₂ x) j).symm)⟩

/-- Indicator `setIndicator A` of an `S`-definable set `A` is `S`-definable on `U`. -/
theorem isDefinableFun_setIndicator {S : OMinimalStructure} {n : ℕ} {U A : Set (Fin n → ℝ)}
    (hU : S.IsDefinable U) (hA : S.IsDefinable A) : S.IsDefinableFun U (setIndicator A) := by
  have hglue := (OMinimalStructure.IsDefinableFun.const (hU.inter hA) 1).glue
    (OMinimalStructure.IsDefinableFun.const hU 0) (h := setIndicator A)
    (fun _ hx ↦ setIndicator_of_mem hx.2)
    (fun _ hx ↦ setIndicator_of_notMem fun hxA ↦ hx.2 ⟨hx.1, hxA⟩)
  rwa [Set.union_eq_right.mpr Set.inter_subset_left] at hglue

/-- Composition `x ↦ posIndicator (g x)` (`I_{(0, ∞)} ∘ g`) preserves `S`-definability. -/
theorem isDefinableFun_posIndicator_comp {S : OMinimalStructure} {n : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg : S.IsDefinableFun U g) :
    S.IsDefinableFun U (fun x ↦ posIndicator (g x)) := by
  have hpos : S.IsDefinable {x : Fin n → ℝ | x ∈ U ∧ 0 < g x} :=
    OMinimalStructure.IsDefinable.lt_fun
      (OMinimalStructure.IsDefinableFun.const hg.definable_domain (0 : ℝ)) hg
  refine (isDefinableFun_setIndicator hg.definable_domain hpos).congr fun x hxU ↦ ?_
  by_cases hgx : 0 < g x
  · rw [setIndicator_of_mem (A := {x : Fin n → ℝ | x ∈ U ∧ 0 < g x}) ⟨hxU, hgx⟩,
      posIndicator_of_pos hgx]
  · rw [setIndicator_of_notMem (A := {x : Fin n → ℝ | x ∈ U ∧ 0 < g x}) (fun h1 ↦ hgx h1.2),
      posIndicator_of_nonpos (not_lt.mp hgx)]

/-- Canonical order-respecting block-index bijection `(Σ i : ι, Fin (d i)) ≃ Fin (∑ i : ι, d i)`. -/
def fintypeBlockEquiv (ι : Type*) [Fintype ι] [LinearOrder ι] (d : ι → ℕ) :
    (Σ i : ι, Fin (d i)) ≃ Fin (∑ i : ι, d i) :=
  let eι : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  (Equiv.sigmaCongrLeft eι.toEquiv).symm.trans <|
    finSigmaFinEquiv.trans <| finCongr (eι.toEquiv.sum_comp d)

lemma fintypeBlockEquiv_def (ι : Type*) [Fintype ι] [LinearOrder ι] (d : ι → ℕ) :
    fintypeBlockEquiv ι d =
      let eι : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
      (Equiv.sigmaCongrLeft eι.toEquiv).symm.trans
        (finSigmaFinEquiv.trans (finCongr (eι.toEquiv.sum_comp d))) := by rfl

/-- Flatten a family `v : ∀ i : ι, Fin (d i) → ℝ` of blocks into `Fin (∑ i : ι, d i) → ℝ`. -/
def fintypeBlockConcat (ι : Type*) [Fintype ι] [LinearOrder ι] {d : ι → ℕ}
    (v : ∀ i : ι, Fin (d i) → ℝ) : Fin (∑ i : ι, d i) → ℝ :=
  fun k ↦ v ((fintypeBlockEquiv ι d).symm k).1 ((fintypeBlockEquiv ι d).symm k).2

lemma fintypeBlockConcat_def (ι : Type*) [Fintype ι] [LinearOrder ι] {d : ι → ℕ}
    (v : ∀ i : ι, Fin (d i) → ℝ) (k : Fin (∑ i : ι, d i)) :
    fintypeBlockConcat ι v k = v ((fintypeBlockEquiv ι d).symm k).1
      ((fintypeBlockEquiv ι d).symm k).2 := by rfl

@[simp] theorem fintypeBlockConcat_apply_equiv (ι : Type*) [Fintype ι] [LinearOrder ι] {d : ι → ℕ}
    (v : ∀ i : ι, Fin (d i) → ℝ) (i : ι) (j : Fin (d i)) :
    fintypeBlockConcat ι v (fintypeBlockEquiv ι d ⟨i, j⟩) = v i j := by
  unfold fintypeBlockConcat; rw [Equiv.symm_apply_apply]

/-- Block concatenation over a finite linearly ordered index type `ι` preserves `S`-definability. -/
theorem isDefinableMap_fintypeBlockConcat {S : OMinimalStructure} (ι : Type*) [Fintype ι]
    [LinearOrder ι] {n : ℕ} {d : ι → ℕ} {U : Set (Fin n → ℝ)} (hU : S.IsDefinable U)
    {F : ∀ i : ι, (Fin n → ℝ) → (Fin (d i) → ℝ)} (hF : ∀ i : ι, S.IsDefinableMap U (F i)) :
    S.IsDefinableMap U (fun x ↦ fintypeBlockConcat ι (fun i ↦ F i x)) :=
  ⟨hU, fun k ↦ (hF ((fintypeBlockEquiv ι d).symm k).1).2 ((fintypeBlockEquiv ι d).symm k).2⟩

/-- Canonical order-respecting block-index bijection `(Σ u : ↥s, Fin (d u.1)) ≃ Fin (∑ u ∈ s, d u)`.
-/
def finsetBlockEquiv {α : Type*} [LinearOrder α] (s : Finset α) (d : α → ℕ) :
    (Σ u : ↥s, Fin (d u.1)) ≃ Fin (∑ u ∈ s, d u) :=
  let es : Fin #s ≃o ↥s := s.orderIsoOfFin rfl
  (Equiv.sigmaCongrLeft es.toEquiv).symm.trans <| finSigmaFinEquiv.trans <|
    finCongr ((es.toEquiv.sum_comp (fun u : ↥s ↦ d u.1)).trans (Finset.sum_coe_sort s d))

lemma finsetBlockEquiv_def {α : Type*} [LinearOrder α] (s : Finset α) (d : α → ℕ) :
    finsetBlockEquiv s d =
      let es : Fin #s ≃o ↥s := s.orderIsoOfFin rfl
      (Equiv.sigmaCongrLeft es.toEquiv).symm.trans (finSigmaFinEquiv.trans
        (finCongr ((es.toEquiv.sum_comp (fun u : ↥s ↦ d u.1)).trans (Finset.sum_coe_sort s d)))) :=
  by rfl

/-- Flatten a family `v : ∀ u ∈ s, Fin (d u) → ℝ` along `s : Finset α` into
`Fin (∑ u ∈ s, d u) → ℝ`. -/
def finsetBlockConcat {α : Type*} [LinearOrder α] (s : Finset α) {d : α → ℕ}
    (v : ∀ u ∈ s, Fin (d u) → ℝ) : Fin (∑ u ∈ s, d u) → ℝ :=
  fun k ↦ let p := (finsetBlockEquiv s d).symm k; v p.1.1 p.1.2 p.2

lemma finsetBlockConcat_def {α : Type*} [LinearOrder α] (s : Finset α) {d : α → ℕ}
    (v : ∀ u ∈ s, Fin (d u) → ℝ) (k : Fin (∑ u ∈ s, d u)) :
    finsetBlockConcat s v k = v ((finsetBlockEquiv s d).symm k).1.1
      ((finsetBlockEquiv s d).symm k).1.2 ((finsetBlockEquiv s d).symm k).2 := by rfl

@[simp] theorem finsetBlockConcat_apply_equiv {α : Type*} [LinearOrder α] (s : Finset α)
    {d : α → ℕ} (v : ∀ u ∈ s, Fin (d u) → ℝ) (u : ↥s) (j : Fin (d u.1)) :
    finsetBlockConcat s v (finsetBlockEquiv s d ⟨u, j⟩) = v u.1 u.2 j :=
  congrArg (fun p : Σ u : ↥s, Fin (d u.1) ↦ v p.1.1 p.1.2 p.2)
    (Equiv.symm_apply_apply (finsetBlockEquiv s d) ⟨u, j⟩)

/-- Block concatenation over `s : Finset α` preserves `S`-definability. -/
theorem isDefinableMap_finsetBlockConcat {S : OMinimalStructure} {α : Type*} [LinearOrder α]
    (s : Finset α) {n : ℕ} {d : α → ℕ} {U : Set (Fin n → ℝ)} (hU : S.IsDefinable U)
    {F : ∀ u ∈ s, (Fin n → ℝ) → (Fin (d u) → ℝ)}
    (hF : ∀ u (hu : u ∈ s), S.IsDefinableMap U (F u hu)) :
    S.IsDefinableMap U (fun x ↦ finsetBlockConcat s (fun u hu ↦ F u hu x)) :=
  ⟨hU, fun k ↦ let p := (finsetBlockEquiv s d).symm k; (hF p.1.1 p.1.2).2 p.2⟩

/-! ### 5. Gate Dictionaries, Partial and Total `𝔾`-Neural Networks, and Joint Definability -/

/-- A finite-dimensional parametric gate `g : ℝ^n × ℝ^p → ℝ^m` (`n, p, m ∈ ℕ_+`). -/
structure ParametricGate where
  /-- Input dimension `n ∈ ℕ_+`. -/
  inDim : ℕ
  /-- Parameter dimension `p ∈ ℕ_+`. -/
  paramDim : ℕ
  /-- Output dimension `m ∈ ℕ_+`. -/
  outDim : ℕ
  /-- Strict positivity of `inDim`. -/
  inDim_pos : 0 < inDim
  /-- Strict positivity of `paramDim`. -/
  paramDim_pos : 0 < paramDim
  /-- Strict positivity of `outDim`. -/
  outDim_pos : 0 < outDim
  /-- Parametric evaluation map `(z, θ) ↦ g_θ(z)`. -/
  eval : (Fin inDim → ℝ) → (Fin paramDim → ℝ) → (Fin outDim → ℝ)

/-- Uncurried joint evaluation map `ℝ^{inDim + paramDim} → ℝ^{outDim}` of a `ParametricGate`. -/
def ParametricGate.jointEval (g : ParametricGate) (z : Fin (g.inDim + g.paramDim) → ℝ) :
    Fin g.outDim → ℝ := g.eval (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)
lemma ParametricGate.jointEval_def (g : ParametricGate) (z : Fin (g.inDim + g.paramDim) → ℝ) :
    g.jointEval z = g.eval (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) := by
  rfl
@[simp] theorem ParametricGate.jointEval_append (g : ParametricGate)
    (x : Fin g.inDim → ℝ) (θ : Fin g.paramDim → ℝ) :
    g.jointEval (Fin.append x θ) = g.eval x θ := by simp [ParametricGate.jointEval]

/-- Joint definability of `g : ParametricGate` over all of `ℝ^{inDim + paramDim}` in `S`. -/
def ParametricGate.IsDefinableIn (S : OMinimalStructure) (g : ParametricGate) : Prop :=
  S.IsDefinableMap Set.univ g.jointEval
lemma ParametricGate.isDefinableIn_def (S : OMinimalStructure) (g : ParametricGate) :
    g.IsDefinableIn S = S.IsDefinableMap Set.univ g.jointEval := by rfl
@[simp] theorem ParametricGate.isDefinableIn_iff {S : OMinimalStructure} {g : ParametricGate} :
    g.IsDefinableIn S ↔ S.IsDefinableMap Set.univ g.jointEval := by rfl

/-- A *gate dictionary* `𝔾` is a collection of finite-dimensional `ParametricGate`s. -/
abbrev GateDictionary : Type := Set ParametricGate

/-- Standing gate-definability assumption: every gate `g ∈ 𝔾` is jointly definable in `S`. -/
def DefinableGateDictionary (S : OMinimalStructure) (𝔾 : GateDictionary) : Prop :=
  ∀ g ∈ 𝔾, g.IsDefinableIn S
lemma definableGateDictionary_def (S : OMinimalStructure) (𝔾 : GateDictionary) :
    DefinableGateDictionary S 𝔾 = ∀ g ∈ 𝔾, g.IsDefinableIn S := by rfl
@[simp] theorem definableGateDictionary_iff {S : OMinimalStructure} {𝔾 : GateDictionary} :
    DefinableGateDictionary S 𝔾 ↔ ∀ g ∈ 𝔾, g.IsDefinableIn S := by rfl

/-- A finite-dimensional parametric gate `g : dom(g) ⊆ ℝ^n × ℝ^p → ℝ^m` on a domain `dom`. -/
structure PartialParametricGate where
  /-- Input dimension `n ∈ ℕ_+`. -/
  inDim : ℕ
  /-- Parameter dimension `p ∈ ℕ_+`. -/
  paramDim : ℕ
  /-- Output dimension `m ∈ ℕ_+`. -/
  outDim : ℕ
  /-- Strict positivity of `inDim`. -/
  inDim_pos : 0 < inDim
  /-- Strict positivity of `paramDim`. -/
  paramDim_pos : 0 < paramDim
  /-- Strict positivity of `outDim`. -/
  outDim_pos : 0 < outDim
  /-- Joint domain `dom(g) ⊆ ℝ^{inDim + paramDim}` on which `g` is defined. -/
  dom : Set (Fin (inDim + paramDim) → ℝ)
  /-- Parametric evaluation map `(z, θ) ↦ g_θ(z)` on `dom(g)`. -/
  eval : (Fin inDim → ℝ) → (Fin paramDim → ℝ) → (Fin outDim → ℝ)

/-- Uncurried joint evaluation map of a `PartialParametricGate`. -/
def PartialParametricGate.jointEval (g : PartialParametricGate)
    (z : Fin (g.inDim + g.paramDim) → ℝ) : Fin g.outDim → ℝ :=
  g.eval (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)
lemma PartialParametricGate.jointEval_def (g : PartialParametricGate)
    (z : Fin (g.inDim + g.paramDim) → ℝ) :
    g.jointEval z = g.eval (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) := by
  rfl
@[simp] theorem PartialParametricGate.jointEval_append (g : PartialParametricGate)
    (x : Fin g.inDim → ℝ) (θ : Fin g.paramDim → ℝ) :
    g.jointEval (Fin.append x θ) = g.eval x θ := by simp [PartialParametricGate.jointEval]

/-- Joint definability of `g : PartialParametricGate` on `g.dom` in `S`. -/
def PartialParametricGate.IsDefinableIn (S : OMinimalStructure) (g : PartialParametricGate) :
    Prop := S.IsDefinableMap g.dom g.jointEval
lemma PartialParametricGate.isDefinableIn_def (S : OMinimalStructure) (g : PartialParametricGate) :
    g.IsDefinableIn S = S.IsDefinableMap g.dom g.jointEval := by rfl
@[simp] theorem PartialParametricGate.isDefinableIn_iff {S : OMinimalStructure}
    {g : PartialParametricGate} : g.IsDefinableIn S ↔ S.IsDefinableMap g.dom g.jointEval := by rfl

/-- View a total `ParametricGate` as a `PartialParametricGate` with domain `Set.univ`. -/
@[expose] def ParametricGate.toPartial (g : ParametricGate) : PartialParametricGate :=
  { g with dom := Set.univ }
lemma ParametricGate.toPartial_def (g : ParametricGate) :
    g.toPartial = { g with dom := Set.univ } := by rfl
theorem ParametricGate.isDefinableIn_toPartial_iff {S : OMinimalStructure}
    {g : ParametricGate} : g.toPartial.IsDefinableIn S ↔ g.IsDefinableIn S := by rfl

/-- Dictionary of partial-domain parametric gates. -/
abbrev PartialGateDictionary : Type := Set PartialParametricGate

/-- Standing definability condition on a partial gate dictionary. -/
def DefinablePartialGateDictionary (S : OMinimalStructure) (𝔾 : PartialGateDictionary) : Prop :=
  ∀ g ∈ 𝔾, g.IsDefinableIn S
lemma definablePartialGateDictionary_def (S : OMinimalStructure) (𝔾 : PartialGateDictionary) :
    DefinablePartialGateDictionary S 𝔾 = ∀ g ∈ 𝔾, g.IsDefinableIn S := by rfl
@[simp] theorem definablePartialGateDictionary_iff {S : OMinimalStructure}
    {𝔾 : PartialGateDictionary} :
    DefinablePartialGateDictionary S 𝔾 ↔ ∀ g ∈ 𝔾, g.IsDefinableIn S := by rfl

/-- State dimension `m_v` at node `v` (`1` on `in(G)` and `gateOutDim v` on `comp(G)`). -/
@[expose] def dagNodeDim {n : ℕ} (G : Digraph (Fin n))
    (gateOutDim : ∀ v : Fin n, ¬ G.IsSource v → ℕ) (v : Fin n) : ℕ := by
  classical exact if hv : G.IsSource v then 1 else gateOutDim v hv

lemma dagNodeDim_of_isSource {n : ℕ} {G : Digraph (Fin n)}
    {gateOutDim : ∀ v : Fin n, ¬ G.IsSource v → ℕ} {v : Fin n} (hv : G.IsSource v) :
    dagNodeDim G gateOutDim v = 1 := by unfold dagNodeDim; simp [hv]

lemma dagNodeDim_of_not_isSource {n : ℕ} {G : Digraph (Fin n)}
    {gateOutDim : ∀ v : Fin n, ¬ G.IsSource v → ℕ} {v : Fin n} (hv : ¬ G.IsSource v) :
    dagNodeDim G gateOutDim v = gateOutDim v hv := by unfold dagNodeDim; simp [hv]

/-- Architectural representation of a partial-domain feedforward `𝔾`-neural network whose
computation gates `g_v ∈ 𝔾` are defined on subsets `dom(g_v) ⊆ ℝ^{M_v + p_v}`. -/
structure PartialGNeuralNetwork (𝔾 : PartialGateDictionary) (d_in P d_out : ℕ) where
  /-- Total number of nodes `|V| ∈ ℕ_+` in the computational DAG. -/
  numNodes : ℕ
  /-- Nonemptiness of the node set. -/
  numNodes_pos : 0 < numNodes
  /-- Underlying directed computational graph on `Fin numNodes`. -/
  dag : Digraph (Fin numNodes)
  /-- Compatibility of the node numbering with the DAG partial order (`(u, v) ∈ E → u < v`). -/
  adj_lt : ∀ ⦃u v : Fin numNodes⦄, dag.Adj u v → u < v
  /-- Binary input-lifting matrix `Π ∈ {0, 1}^{|in(G)| × d_in}`. -/
  liftMatrix : ∀ v : Fin numNodes, dag.IsSource v → Fin d_in → ℝ
  /-- Every entry of `Π` takes values in `{0, 1}`. -/
  liftMatrix_binary : ∀ (v : Fin numNodes) (hv : dag.IsSource v) (j : Fin d_in),
    liftMatrix v hv j = 0 ∨ liftMatrix v hv j = 1
  /-- Partial gate `g_v` assigned to each computation node `v ∈ comp(G)`. -/
  gate : ∀ v : Fin numNodes, ¬ dag.IsSource v → PartialParametricGate
  /-- Every node gate belongs to `𝔾`. -/
  gate_mem : ∀ (v : Fin numNodes) (hv : ¬ dag.IsSource v), gate v hv ∈ 𝔾
  /-- Input dimension `M_v` of `g_v` equals `∑_{u ∈ Pa_G(v)} m_u`. -/
  gate_inDim : ∀ (v : Fin numNodes) (hv : ¬ dag.IsSource v),
    (gate v hv).inDim =
      ∑ u ∈ dagParentFinset dag v, dagNodeDim dag (fun w hw ↦ (gate w hw).outDim) u
  /-- Total parameter dimension `P = d_out * M_out + ∑_{v ∈ comp(G)} p_v`. -/
  paramDim_eq :
    d_out * (∑ v ∈ dagOutputFinset dag, dagNodeDim dag (fun w hw ↦ (gate w hw).outDim) v) +
      ∑ v ∈ (dagCompFinset dag).attach,
        (gate v.1 (mem_dagCompFinset_iff.mp v.2)).paramDim = P

namespace PartialGNeuralNetwork

variable {𝔾 : PartialGateDictionary} {d_in P d_out : ℕ}
  (net : PartialGNeuralNetwork 𝔾 d_in P d_out)

/-- Latent state dimension `m_v` at node `v`. -/
@[expose] def stateDim (v : Fin net.numNodes) : ℕ :=
  dagNodeDim net.dag (fun w hw ↦ (net.gate w hw).outDim) v
lemma stateDim_def (v : Fin net.numNodes) :
    net.stateDim v = dagNodeDim net.dag (fun w hw ↦ (net.gate w hw).outDim) v := by rfl
@[simp] theorem stateDim_of_isSource {v : Fin net.numNodes} (hv : net.dag.IsSource v) :
    net.stateDim v = 1 := dagNodeDim_of_isSource hv
@[simp] theorem stateDim_of_not_isSource {v : Fin net.numNodes} (hv : ¬ net.dag.IsSource v) :
    net.stateDim v = (net.gate v hv).outDim := dagNodeDim_of_not_isSource hv

/-- Concatenated parent state dimension `M_v = ∑_{u ∈ Pa_G(v)} m_u`. -/
@[expose] def parentDim (v : Fin net.numNodes) : ℕ :=
  ∑ u ∈ dagParentFinset net.dag v, net.stateDim u
lemma parentDim_def (v : Fin net.numNodes) :
    net.parentDim v = ∑ u ∈ dagParentFinset net.dag v, net.stateDim u := by rfl

/-- Total output-node dimension `M_out = ∑_{v ∈ out(G)} m_v`. -/
@[expose] def outStateDim : ℕ := ∑ v ∈ dagOutputFinset net.dag, net.stateDim v
lemma outStateDim_def : net.outStateDim = ∑ v ∈ dagOutputFinset net.dag, net.stateDim v := by rfl

/-- Total computation-gate parameter dimension `∑_{v ∈ comp(G)} p_v`. -/
@[expose] def compParamDim : ℕ :=
  ∑ v ∈ (dagCompFinset net.dag).attach, (net.gate v.1 (mem_dagCompFinset_iff.mp v.2)).paramDim
lemma compParamDim_def : net.compParamDim =
    ∑ v ∈ (dagCompFinset net.dag).attach, (net.gate v.1 (mem_dagCompFinset_iff.mp v.2)).paramDim :=
  by rfl

lemma outStateDim_compParamDim_eq : d_out * net.outStateDim + net.compParamDim = P :=
  net.paramDim_eq

/-- Node-wise gate parameter dimension (`p_v` on `comp(G)` and `0` on `in(G)`). -/
def compGateParamDim (v : Fin net.numNodes) : ℕ := by
  classical exact if hv : ¬ net.dag.IsSource v then (net.gate v hv).paramDim else 0
lemma compGateParamDim_of_not_isSource {v : Fin net.numNodes} (hv : ¬ net.dag.IsSource v) :
    net.compGateParamDim v = (net.gate v hv).paramDim := by unfold compGateParamDim; simp [hv]
lemma sum_compGateParamDim_eq :
    ∑ v ∈ dagCompFinset net.dag, net.compGateParamDim v = net.compParamDim := by
  rw [compParamDim, ← Finset.sum_attach (dagCompFinset net.dag)]
  exact Finset.sum_congr rfl fun v _ ↦
    net.compGateParamDim_of_not_isSource (mem_dagCompFinset_iff.mp v.2)

/-- Linear readout matrix `A_out` unpacked from `θ`. -/
def readoutMatrix (θ : Fin P → ℝ) (i : Fin d_out) (k : Fin net.outStateDim) : ℝ :=
  OMinimalStructure.splitLeft (θ ∘ Fin.cast net.outStateDim_compParamDim_eq)
    (finProdFinEquiv (i, k))
lemma readoutMatrix_def (θ : Fin P → ℝ) (i : Fin d_out) (k : Fin net.outStateDim) :
    net.readoutMatrix θ i k =
      θ (Fin.cast net.outStateDim_compParamDim_eq
        (Fin.castAdd net.compParamDim (finProdFinEquiv (i, k)))) := by rfl

/-- Gate parameter vector `θ_v` unpacked from `θ`. -/
def gateParam (θ : Fin P → ℝ) (v : Fin net.numNodes) (hv : ¬ net.dag.IsSource v)
    (j : Fin (net.gate v hv).paramDim) : ℝ :=
  OMinimalStructure.splitRight (θ ∘ Fin.cast net.outStateDim_compParamDim_eq)
    (Fin.cast net.sum_compGateParamDim_eq
      (finsetBlockEquiv (dagCompFinset net.dag) net.compGateParamDim
        ⟨⟨v, mem_dagCompFinset_iff.mpr hv⟩,
          Fin.cast (net.compGateParamDim_of_not_isSource hv).symm j⟩))
lemma gateParam_def (θ : Fin P → ℝ) (v : Fin net.numNodes) (hv : ¬ net.dag.IsSource v)
    (j : Fin (net.gate v hv).paramDim) :
    net.gateParam θ v hv j =
      OMinimalStructure.splitRight (θ ∘ Fin.cast net.outStateDim_compParamDim_eq)
        (Fin.cast net.sum_compGateParamDim_eq
          (finsetBlockEquiv (dagCompFinset net.dag) net.compGateParamDim
            ⟨⟨v, mem_dagCompFinset_iff.mpr hv⟩,
              Fin.cast (net.compGateParamDim_of_not_isSource hv).symm j⟩)) := by rfl

/-- Pack a readout matrix `A` and node gate parameters `ϑ` into a parameter vector `θ ∈ ℝ^P`. -/
def packParams (A : Fin d_out → Fin net.outStateDim → ℝ)
    (ϑ : ∀ (v : Fin net.numNodes) (hv : ¬ net.dag.IsSource v),
      Fin (net.gate v hv).paramDim → ℝ) : Fin P → ℝ :=
  Fin.append (fun m ↦ A (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2)
    (finsetBlockConcat (dagCompFinset net.dag)
      (fun u hu ↦ ϑ u (mem_dagCompFinset_iff.mp hu) ∘
        Fin.cast (net.compGateParamDim_of_not_isSource (mem_dagCompFinset_iff.mp hu))) ∘
      Fin.cast net.sum_compGateParamDim_eq.symm) ∘
    Fin.cast net.outStateDim_compParamDim_eq.symm

lemma packParams_def (A : Fin d_out → Fin net.outStateDim → ℝ)
    (ϑ : ∀ (v : Fin net.numNodes) (hv : ¬ net.dag.IsSource v),
      Fin (net.gate v hv).paramDim → ℝ) :
    net.packParams A ϑ =
      Fin.append (fun m ↦ A (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2)
        (finsetBlockConcat (dagCompFinset net.dag)
          (fun u hu ↦ ϑ u (mem_dagCompFinset_iff.mp hu) ∘
            Fin.cast (net.compGateParamDim_of_not_isSource (mem_dagCompFinset_iff.mp hu))) ∘
          Fin.cast net.sum_compGateParamDim_eq.symm) ∘
        Fin.cast net.outStateDim_compParamDim_eq.symm := by rfl

@[simp] theorem readoutMatrix_packParams (A : Fin d_out → Fin net.outStateDim → ℝ)
    (ϑ : ∀ (v : Fin net.numNodes) (hv : ¬ net.dag.IsSource v),
      Fin (net.gate v hv).paramDim → ℝ) :
    net.readoutMatrix (net.packParams A ϑ) = A := by
  ext i k; unfold readoutMatrix packParams
  have hcomp : ∀ f : Fin (d_out * net.outStateDim + net.compParamDim) → ℝ,
      (f ∘ Fin.cast net.outStateDim_compParamDim_eq.symm) ∘
        Fin.cast net.outStateDim_compParamDim_eq = f :=
    fun f ↦ funext fun _ ↦ congrArg f (Fin.ext rfl)
  rw [hcomp, OMinimalStructure.splitLeft_append]; simp

@[simp] theorem gateParam_packParams (A : Fin d_out → Fin net.outStateDim → ℝ)
    (ϑ : ∀ (v : Fin net.numNodes) (hv : ¬ net.dag.IsSource v),
      Fin (net.gate v hv).paramDim → ℝ)
    (v : Fin net.numNodes) (hv : ¬ net.dag.IsSource v) :
    net.gateParam (net.packParams A ϑ) v hv = ϑ v hv := by
  ext j; unfold gateParam packParams
  have hcomp : ∀ f : Fin (d_out * net.outStateDim + net.compParamDim) → ℝ,
      (f ∘ Fin.cast net.outStateDim_compParamDim_eq.symm) ∘
        Fin.cast net.outStateDim_compParamDim_eq = f :=
    fun f ↦ funext fun _ ↦ congrArg f (Fin.ext rfl)
  rw [hcomp, OMinimalStructure.splitRight_append]
  dsimp only [Function.comp_apply]
  have hcast₁ : ∀ idx : Fin (∑ u ∈ dagCompFinset net.dag, net.compGateParamDim u),
      Fin.cast net.sum_compGateParamDim_eq.symm (Fin.cast net.sum_compGateParamDim_eq idx) = idx :=
    fun _ ↦ Fin.ext rfl
  rw [hcast₁, finsetBlockConcat_apply_equiv]
  exact congrArg (ϑ v hv) (Fin.ext rfl)

/-- Latent node state `z_v(x, θ) ∈ ℝ^{m_v}` propagated along the DAG. -/
def nodeState (x : Fin d_in → ℝ) (θ : Fin P → ℝ) :
    ∀ v : Fin net.numNodes, Fin (net.stateDim v) → ℝ :=
  WellFounded.fix (WellFoundedRelation.wf (α := Fin net.numNodes)) fun v recState ↦ by
    classical
    exact if hv : net.dag.IsSource v then
      fun _ ↦ ∑ j : Fin d_in, net.liftMatrix v hv j * x j
    else
      let parVec : Fin (net.parentDim v) → ℝ :=
        finsetBlockConcat (dagParentFinset net.dag v) fun u hu ↦
          recState u (net.adj_lt (mem_dagParentFinset_iff.mp hu))
      (net.gate v hv).eval (parVec ∘ Fin.cast (net.gate_inDim v hv))
        (net.gateParam θ v hv) ∘ Fin.cast (net.stateDim_of_not_isSource hv)

/-- Concatenated parent state `(z_u(x, θ))_{u ∈ Pa_G(v)}` at node `v`. -/
def parentState (x : Fin d_in → ℝ) (θ : Fin P → ℝ) (v : Fin net.numNodes) :
    Fin (net.parentDim v) → ℝ :=
  finsetBlockConcat (dagParentFinset net.dag v) fun u _ ↦ net.nodeState x θ u
lemma parentState_def (x : Fin d_in → ℝ) (θ : Fin P → ℝ) (v : Fin net.numNodes) :
    net.parentState x θ v =
      finsetBlockConcat (dagParentFinset net.dag v) fun u _ ↦ net.nodeState x θ u := by rfl

@[simp] theorem nodeState_of_isSource (x : Fin d_in → ℝ) (θ : Fin P → ℝ)
    {v : Fin net.numNodes} (hv : net.dag.IsSource v) (i : Fin (net.stateDim v)) :
    net.nodeState x θ v i = ∑ j : Fin d_in, net.liftMatrix v hv j * x j := by
  unfold nodeState; rw [WellFounded.fix_eq]; simp [hv]

@[simp] theorem nodeState_of_not_isSource (x : Fin d_in → ℝ) (θ : Fin P → ℝ)
    {v : Fin net.numNodes} (hv : ¬ net.dag.IsSource v) :
    net.nodeState x θ v =
      (net.gate v hv).eval (net.parentState x θ v ∘ Fin.cast (net.gate_inDim v hv))
        (net.gateParam θ v hv) ∘ Fin.cast (net.stateDim_of_not_isSource hv) := by
  conv_lhs => unfold nodeState; rw [WellFounded.fix_eq]
  split_ifs; rfl

/-- Recursive predicate certifying that node `v` and its ancestors evaluate inside gate domains. -/
def nodeWellDefined (x : Fin d_in → ℝ) (θ : Fin P → ℝ) : Fin net.numNodes → Prop :=
  WellFounded.fix (WellFoundedRelation.wf (α := Fin net.numNodes)) fun v recDom ↦ by
    classical
    exact if hv : net.dag.IsSource v then
      True
    else
      (∀ u (hu : u ∈ dagParentFinset net.dag v),
        recDom u (net.adj_lt (mem_dagParentFinset_iff.mp hu))) ∧
        Fin.append (net.parentState x θ v ∘ Fin.cast (net.gate_inDim v hv))
          (net.gateParam θ v hv) ∈ (net.gate v hv).dom

@[simp] theorem nodeWellDefined_of_isSource (x : Fin d_in → ℝ) (θ : Fin P → ℝ)
    {v : Fin net.numNodes} (hv : net.dag.IsSource v) : net.nodeWellDefined x θ v ↔ True := by
  unfold nodeWellDefined; rw [WellFounded.fix_eq]; simp [hv]

@[simp] theorem nodeWellDefined_of_not_isSource (x : Fin d_in → ℝ) (θ : Fin P → ℝ)
    {v : Fin net.numNodes} (hv : ¬ net.dag.IsSource v) :
    net.nodeWellDefined x θ v ↔ (∀ u ∈ dagParentFinset net.dag v, net.nodeWellDefined x θ u) ∧
      Fin.append (net.parentState x θ v ∘ Fin.cast (net.gate_inDim v hv))
        (net.gateParam θ v hv) ∈ (net.gate v hv).dom := by
  conv_lhs => unfold nodeWellDefined; rw [WellFounded.fix_eq]
  split_ifs; rfl

/-- Joint domain `dom(f) ⊆ ℝ^{d_in + P}` on which all gate compositions are well-defined. -/
def jointDom : Set (Fin (d_in + P) → ℝ) :=
  {z | ∀ v : Fin net.numNodes,
    net.nodeWellDefined (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) v}
lemma jointDom_def : net.jointDom = {z | ∀ v : Fin net.numNodes,
    net.nodeWellDefined (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) v} := by
  rfl
@[simp] theorem mem_jointDom_iff {z : Fin (d_in + P) → ℝ} :
    z ∈ net.jointDom ↔ ∀ v : Fin net.numNodes,
      net.nodeWellDefined (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) v := by
  rfl

/-- Input fiber domain `dom(f_θ) ⊆ ℝ^{d_in}` for a fixed parameter vector `θ ∈ ℝ^P`. -/
def paramDom (θ : Fin P → ℝ) : Set (Fin d_in → ℝ) := {x | Fin.append x θ ∈ net.jointDom}
lemma paramDom_def (θ : Fin P → ℝ) : net.paramDom θ = {x | Fin.append x θ ∈ net.jointDom} := by rfl
@[simp] theorem mem_paramDom_iff {θ : Fin P → ℝ} {x : Fin d_in → ℝ} :
    x ∈ net.paramDom θ ↔ ∀ v : Fin net.numNodes, net.nodeWellDefined x θ v := by simp [paramDom]

/-- Concatenated output-node state `(z_v(x, θ))_{v ∈ out(G)}`. -/
def outputState (x : Fin d_in → ℝ) (θ : Fin P → ℝ) : Fin net.outStateDim → ℝ :=
  finsetBlockConcat (dagOutputFinset net.dag) fun v _ ↦ net.nodeState x θ v
lemma outputState_def (x : Fin d_in → ℝ) (θ : Fin P → ℝ) :
    net.outputState x θ =
      finsetBlockConcat (dagOutputFinset net.dag) fun v _ ↦ net.nodeState x θ v := by rfl

/-- Forward-pass readout `f_θ(x) = A_out (z_v(x, θ))_{v ∈ out(G)}`. -/
def eval (x : Fin d_in → ℝ) (θ : Fin P → ℝ) : Fin d_out → ℝ :=
  fun i ↦ ∑ k : Fin net.outStateDim, net.readoutMatrix θ i k * net.outputState x θ k
lemma eval_def (x : Fin d_in → ℝ) (θ : Fin P → ℝ) :
    net.eval x θ =
      fun i ↦ ∑ k : Fin net.outStateDim, net.readoutMatrix θ i k * net.outputState x θ k := by rfl
@[simp] theorem eval_apply (x : Fin d_in → ℝ) (θ : Fin P → ℝ) (i : Fin d_out) :
    net.eval x θ i = ∑ k : Fin net.outStateDim, net.readoutMatrix θ i k * net.outputState x θ k :=
  by rfl

/-- Uncurried joint evaluation `(x, θ) ↦ net.eval x θ` on `ℝ^{d_in + P}`. -/
def jointEval (z : Fin (d_in + P) → ℝ) : Fin d_out → ℝ :=
  net.eval (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)
lemma jointEval_def (z : Fin (d_in + P) → ℝ) :
    net.jointEval z = net.eval (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) :=
  by rfl
@[simp] theorem jointEval_append (x : Fin d_in → ℝ) (θ : Fin P → ℝ) :
    net.jointEval (Fin.append x θ) = net.eval x θ := by simp [jointEval]

private theorem isDefinable_and_nodeState {S : OMinimalStructure}
    (h𝔾 : DefinablePartialGateDictionary S 𝔾) (v : Fin net.numNodes) :
    S.IsDefinable
      {z : Fin (d_in + P) → ℝ |
        net.nodeWellDefined (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) v} ∧
    S.IsDefinableMap
      {z : Fin (d_in + P) → ℝ |
        net.nodeWellDefined (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) v}
      (fun z ↦ net.nodeState (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) v) :=
  by
  have hUniv : S.IsDefinable (Set.univ : Set (Fin (d_in + P) → ℝ)) :=
    OMinimalStructure.IsDefinable.univ S (d_in + P)
  refine @WellFounded.induction (Fin net.numNodes) _
    (WellFoundedRelation.wf (α := Fin net.numNodes))
    (fun v ↦
      S.IsDefinable
        {z : Fin (d_in + P) → ℝ |
          net.nodeWellDefined (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) v} ∧
      S.IsDefinableMap
        {z : Fin (d_in + P) → ℝ |
          net.nodeWellDefined (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) v}
        (fun z ↦ net.nodeState (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) v))
    v fun w ih ↦ ?_
  by_cases hw : net.dag.IsSource w
  · have hDw_eq : {z : Fin (d_in + P) → ℝ | net.nodeWellDefined
        (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) w} = Set.univ := by
      ext z; simp [hw]
    rw [hDw_eq]; refine ⟨hUniv, hUniv, fun i ↦ (isDefinableFun_sum Finset.univ hUniv fun j _ ↦
      (OMinimalStructure.IsDefinableFun.const hUniv (net.liftMatrix w hw j)).mul
        (OMinimalStructure.IsDefinableFun.proj hUniv (Fin.castAdd P j))).congr fun z _ ↦
          (net.nodeState_of_isSource _ _ hw i).symm⟩
  · let Ew : Set (Fin (d_in + P) → ℝ) := ⋂ u ∈ dagParentFinset net.dag w,
      {z | net.nodeWellDefined (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) u}
    have hEw : S.IsDefinable Ew :=
      OMinimalStructure.IsDefinable.biInter_finset (dagParentFinset net.dag w) fun u hu ↦
        (ih u (net.adj_lt (mem_dagParentFinset_iff.mp hu))).1
    have hpar := isDefinableMap_finsetBlockConcat (dagParentFinset net.dag w) hEw fun u hu ↦
      isDefinableMap_mono (ih u (net.adj_lt (mem_dagParentFinset_iff.mp hu))).2 hEw
        fun z hz ↦ by simp only [Ew, Set.mem_iInter] at hz; exact hz u hu
    have hθw : S.IsDefinableMap Ew (fun z : Fin (d_in + P) → ℝ ↦
        net.gateParam (OMinimalStructure.splitRight z) w hw) :=
      ⟨hEw, fun j ↦ OMinimalStructure.IsDefinableFun.proj hEw (Fin.natAdd d_in
        (Fin.cast net.outStateDim_compParamDim_eq (Fin.natAdd (d_out * net.outStateDim)
          (Fin.cast net.sum_compGateParamDim_eq
            (finsetBlockEquiv (dagCompFinset net.dag) net.compGateParamDim
              ⟨⟨w, mem_dagCompFinset_iff.mpr hw⟩,
                Fin.cast (net.compGateParamDim_of_not_isSource hw).symm j⟩)))))⟩
    have hin : S.IsDefinableMap Ew (fun z : Fin (d_in + P) → ℝ ↦
        Fin.append
          (net.parentState (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) w ∘
            Fin.cast (net.gate_inDim w hw))
          (net.gateParam (OMinimalStructure.splitRight z) w hw)) :=
      isDefinableMap_finAppend (isDefinableMap_reindex hpar (Fin.cast (net.gate_inDim w hw))) hθw
    have hgate : S.IsDefinableMap (net.gate w hw).dom (net.gate w hw).jointEval :=
      PartialParametricGate.isDefinableIn_iff.mp (h𝔾 (net.gate w hw) (net.gate_mem w hw))
    have hDw_eq : {z : Fin (d_in + P) → ℝ | net.nodeWellDefined
        (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) w} =
        {z | z ∈ Ew ∧ Fin.append
          (net.parentState (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) w ∘
            Fin.cast (net.gate_inDim w hw))
          (net.gateParam (OMinimalStructure.splitRight z) w hw) ∈ (net.gate w hw).dom} := by
      ext z; simp [Ew, hw]
    have hDw := (OMinimalStructure.IsDefinable.preimage_map hin hgate.1).of_eq hDw_eq.symm
    refine ⟨hDw, isDefinableMap_congr (isDefinableMap_reindex (hgate.comp
      (isDefinableMap_mono hin hDw fun z hz ↦ ((Set.ext_iff.mp hDw_eq z).mp hz).1)
      (fun z hz ↦ ((Set.ext_iff.mp hDw_eq z).mp hz).2))
      (Fin.cast (net.stateDim_of_not_isSource hw))) fun z _ ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [PartialParametricGate.jointEval_append, net.nodeState_of_not_isSource _ _ hw]

/-- When all gates in `𝔾` are definable on definable domains in `S`, `net.jointDom` is definable. -/
theorem isDefinable_jointDom {S : OMinimalStructure}
    (h𝔾 : DefinablePartialGateDictionary S 𝔾) : S.IsDefinable net.jointDom :=
  (OMinimalStructure.IsDefinable.iInter_fin fun v : Fin net.numNodes ↦
    (net.isDefinable_and_nodeState h𝔾 v).1).of_eq (by ext z; simp)

/-- Every parameter fiber domain `net.paramDom θ ⊆ ℝ^{d_in}` is `S`-definable. -/
theorem isDefinable_paramDom {S : OMinimalStructure}
    (h𝔾 : DefinablePartialGateDictionary S 𝔾) (θ : Fin P → ℝ) :
    S.IsDefinable (net.paramDom θ) := (net.isDefinable_jointDom h𝔾).fiber_right θ

/-- When all gates in `𝔾` are definable on definable domains in `S`, `net.jointEval` is jointly
`S`-definable on `net.jointDom`. -/
theorem isDefinableMap_jointEval {S : OMinimalStructure}
    (h𝔾 : DefinablePartialGateDictionary S 𝔾) : S.IsDefinableMap net.jointDom net.jointEval := by
  have hdom := net.isDefinable_jointDom h𝔾
  have hout := isDefinableMap_finsetBlockConcat (dagOutputFinset net.dag) hdom fun v _ ↦
    isDefinableMap_mono (net.isDefinable_and_nodeState h𝔾 v).2 hdom fun z hz ↦ hz v
  exact ⟨hdom, fun i ↦ isDefinableFun_sum Finset.univ hdom fun k _ ↦
    (OMinimalStructure.IsDefinableFun.proj hdom (Fin.natAdd d_in
      (Fin.cast net.outStateDim_compParamDim_eq
        (Fin.castAdd net.compParamDim (finProdFinEquiv (i, k)))))).mul (hout.2 k)⟩

/-- For every fixed `θ ∈ ℝ^P`, `x ↦ net.eval x θ` is `S`-definable on `net.paramDom θ`. -/
theorem isDefinableMap_eval_paramDom {S : OMinimalStructure}
    (h𝔾 : DefinablePartialGateDictionary S 𝔾) (θ : Fin P → ℝ) :
    S.IsDefinableMap (net.paramDom θ) (fun x ↦ net.eval x θ) := by
  have hdom := net.isDefinable_paramDom h𝔾 θ
  have hin := isDefinableMap_finAppend (isDefinableMap_id S hdom) (isDefinableMap_const S hdom θ)
  exact isDefinableMap_congr ((net.isDefinableMap_jointEval h𝔾).comp hin (fun _ hx ↦ hx))
    fun _ _ ↦ by simp

end PartialGNeuralNetwork

/-- Concrete architectural representation of a total feedforward `𝔾`-neural network
`f : ℝ^{d_in} × ℝ^P → ℝ^{d_out}` over a topologically ordered finite DAG `G` on `Fin numNodes`. -/
structure GNeuralNetwork (𝔾 : GateDictionary) (d_in P d_out : ℕ) where
  /-- Total number of nodes `|V| ∈ ℕ_+` in the computational DAG. -/
  numNodes : ℕ
  /-- Nonemptiness of the node set. -/
  numNodes_pos : 0 < numNodes
  /-- Underlying directed computational graph on `Fin numNodes`. -/
  dag : Digraph (Fin numNodes)
  /-- Compatibility of the node numbering with the DAG partial order (`(u, v) ∈ E → u < v`). -/
  adj_lt : ∀ ⦃u v : Fin numNodes⦄, dag.Adj u v → u < v
  /-- Binary input-lifting matrix `Π ∈ {0, 1}^{|in(G)| × d_in}`. -/
  liftMatrix : ∀ v : Fin numNodes, dag.IsSource v → Fin d_in → ℝ
  /-- Every entry of `Π` takes values in `{0, 1}`. -/
  liftMatrix_binary : ∀ (v : Fin numNodes) (hv : dag.IsSource v) (j : Fin d_in),
    liftMatrix v hv j = 0 ∨ liftMatrix v hv j = 1
  /-- Gate `g_v` assigned to each computation node `v ∈ comp(G)`. -/
  gate : ∀ v : Fin numNodes, ¬ dag.IsSource v → ParametricGate
  /-- Every node gate belongs to `𝔾`. -/
  gate_mem : ∀ (v : Fin numNodes) (hv : ¬ dag.IsSource v), gate v hv ∈ 𝔾
  /-- Input dimension `M_v` of `g_v` equals `∑_{u ∈ Pa_G(v)} m_u`. -/
  gate_inDim : ∀ (v : Fin numNodes) (hv : ¬ dag.IsSource v),
    (gate v hv).inDim =
      ∑ u ∈ dagParentFinset dag v, dagNodeDim dag (fun w hw ↦ (gate w hw).outDim) u
  /-- Total parameter dimension `P = d_out * M_out + ∑_{v ∈ comp(G)} p_v`. -/
  paramDim_eq :
    d_out * (∑ v ∈ dagOutputFinset dag, dagNodeDim dag (fun w hw ↦ (gate w hw).outDim) v) +
      ∑ v ∈ (dagCompFinset dag).attach,
        (gate v.1 (mem_dagCompFinset_iff.mp v.2)).paramDim = P

namespace GNeuralNetwork

variable {𝔾 : GateDictionary} {d_in P d_out : ℕ} (net : GNeuralNetwork 𝔾 d_in P d_out)

/-- Embed `net` as a `PartialGNeuralNetwork` whose gates have domain `Set.univ`. -/
@[expose] def toPartial : PartialGNeuralNetwork (ParametricGate.toPartial '' 𝔾) d_in P d_out where
  numNodes := net.numNodes
  numNodes_pos := net.numNodes_pos
  dag := net.dag
  adj_lt := net.adj_lt
  liftMatrix := net.liftMatrix
  liftMatrix_binary := net.liftMatrix_binary
  gate v hv := (net.gate v hv).toPartial
  gate_mem v hv := ⟨net.gate v hv, net.gate_mem v hv, rfl⟩
  gate_inDim := net.gate_inDim
  paramDim_eq := net.paramDim_eq

lemma toPartial_def : net.toPartial =
    { numNodes := net.numNodes, numNodes_pos := net.numNodes_pos, dag := net.dag,
      adj_lt := net.adj_lt, liftMatrix := net.liftMatrix,
      liftMatrix_binary := net.liftMatrix_binary,
      gate := fun v hv ↦ (net.gate v hv).toPartial,
      gate_mem := fun v hv ↦ ⟨net.gate v hv, net.gate_mem v hv, rfl⟩,
      gate_inDim := net.gate_inDim, paramDim_eq := net.paramDim_eq } := by rfl

theorem isDAG_dag : IsDAG (Fin net.numNodes) net.dag := isDAG_of_adj_lt net.numNodes_pos net.adj_lt
theorem isAcyclic_dag : net.dag.IsAcyclic := net.isDAG_dag.isAcyclic

/-- Latent state dimension `m_v` at node `v` (`1` on `in(G)` and `(gate v).outDim` on `comp(G)`). -/
@[expose] def stateDim (v : Fin net.numNodes) : ℕ := net.toPartial.stateDim v
lemma stateDim_def (v : Fin net.numNodes) : net.stateDim v = net.toPartial.stateDim v := by rfl
@[simp] theorem stateDim_of_isSource {v : Fin net.numNodes} (hv : net.dag.IsSource v) :
    net.stateDim v = 1 := net.toPartial.stateDim_of_isSource hv
@[simp] theorem stateDim_of_not_isSource {v : Fin net.numNodes} (hv : ¬ net.dag.IsSource v) :
    net.stateDim v = (net.gate v hv).outDim := net.toPartial.stateDim_of_not_isSource hv
theorem stateDim_pos (v : Fin net.numNodes) : 0 < net.stateDim v := by
  by_cases hv : net.dag.IsSource v
  · simp [hv]
  · simp [hv, (net.gate v hv).outDim_pos]

/-- Parent state dimension `M_v` at node `v`. -/
@[expose] def parentDim (v : Fin net.numNodes) : ℕ := net.toPartial.parentDim v
lemma parentDim_def (v : Fin net.numNodes) :
    net.parentDim v = ∑ u ∈ dagParentFinset net.dag v, net.stateDim u := by rfl
/-- Total output state dimension `M_out` summed over sink nodes. -/
@[expose] def outStateDim : ℕ := net.toPartial.outStateDim
lemma outStateDim_def : net.outStateDim = ∑ v ∈ dagOutputFinset net.dag, net.stateDim v := by rfl
/-- Total gate parameter dimension summed over computation nodes. -/
@[expose] def compParamDim : ℕ := net.toPartial.compParamDim
lemma compParamDim_def : net.compParamDim =
    ∑ v ∈ (dagCompFinset net.dag).attach, (net.gate v.1 (mem_dagCompFinset_iff.mp v.2)).paramDim :=
  by rfl

theorem outStateDim_pos : 0 < net.outStateDim := by
  have : Nonempty (Fin net.numNodes) := ⟨⟨0, net.numNodes_pos⟩⟩
  obtain ⟨v, hv⟩ := net.isAcyclic_dag.exists_isSink
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    ⟨v, mem_dagOutputFinset_iff.mpr hv, net.stateDim_pos v⟩

/-- Linear readout matrix `A_out` extracted from parameter vector `θ`. -/
def readoutMatrix (θ : Fin P → ℝ) : Fin d_out → Fin net.outStateDim → ℝ :=
  net.toPartial.readoutMatrix θ
lemma readoutMatrix_def (θ : Fin P → ℝ) (i : Fin d_out) (k : Fin net.outStateDim) :
    net.readoutMatrix θ i k = net.toPartial.readoutMatrix θ i k := by rfl

/-- Local gate parameter vector `θ_v` extracted for computation node `v`. -/
def gateParam (θ : Fin P → ℝ) (v : Fin net.numNodes) (hv : ¬ net.dag.IsSource v) :
    Fin (net.gate v hv).paramDim → ℝ := net.toPartial.gateParam θ v hv
lemma gateParam_def (θ : Fin P → ℝ) (v : Fin net.numNodes) (hv : ¬ net.dag.IsSource v) :
    net.gateParam θ v hv = net.toPartial.gateParam θ v hv := by rfl

/-- Pack readout matrix `A` and node gate parameters `ϑ` into a single vector in `Fin P → ℝ`. -/
def packParams (A : Fin d_out → Fin net.outStateDim → ℝ)
    (ϑ : ∀ (v : Fin net.numNodes) (hv : ¬ net.dag.IsSource v),
      Fin (net.gate v hv).paramDim → ℝ) : Fin P → ℝ :=
  net.toPartial.packParams A ϑ
lemma packParams_def (A : Fin d_out → Fin net.outStateDim → ℝ)
    (ϑ : ∀ (v : Fin net.numNodes) (hv : ¬ net.dag.IsSource v),
      Fin (net.gate v hv).paramDim → ℝ) :
    net.packParams A ϑ = net.toPartial.packParams A ϑ := by rfl

@[simp] theorem readoutMatrix_packParams (A : Fin d_out → Fin net.outStateDim → ℝ)
    (ϑ : ∀ (v : Fin net.numNodes) (hv : ¬ net.dag.IsSource v),
      Fin (net.gate v hv).paramDim → ℝ) :
    net.readoutMatrix (net.packParams A ϑ) = A :=
  net.toPartial.readoutMatrix_packParams A ϑ

@[simp] theorem gateParam_packParams (A : Fin d_out → Fin net.outStateDim → ℝ)
    (ϑ : ∀ (v : Fin net.numNodes) (hv : ¬ net.dag.IsSource v),
      Fin (net.gate v hv).paramDim → ℝ)
    (v : Fin net.numNodes) (hv : ¬ net.dag.IsSource v) :
    net.gateParam (net.packParams A ϑ) v hv = ϑ v hv :=
  net.toPartial.gateParam_packParams A ϑ v hv

/-- Lifted scalar input `(Π x)_v` at input node `v`. -/
def liftedInput (x : Fin d_in → ℝ) (v : Fin net.numNodes) (hv : net.dag.IsSource v) : ℝ :=
  ∑ j : Fin d_in, net.liftMatrix v hv j * x j
lemma liftedInput_def (x : Fin d_in → ℝ) (v : Fin net.numNodes) (hv : net.dag.IsSource v) :
    net.liftedInput x v hv = ∑ j : Fin d_in, net.liftMatrix v hv j * x j := by rfl

/-- Latent state `z_v` computed recursively along the DAG at node `v`. -/
def nodeState (x : Fin d_in → ℝ) (θ : Fin P → ℝ) (v : Fin net.numNodes) :
    Fin (net.stateDim v) → ℝ := net.toPartial.nodeState x θ v
lemma nodeState_def (x : Fin d_in → ℝ) (θ : Fin P → ℝ) (v : Fin net.numNodes) :
    net.nodeState x θ v = net.toPartial.nodeState x θ v := by rfl

/-- Concatenated parent latent state `(z_u)_{u ∈ Pa_G(v)}` at node `v`. -/
def parentState (x : Fin d_in → ℝ) (θ : Fin P → ℝ) (v : Fin net.numNodes) :
    Fin (net.parentDim v) → ℝ := net.toPartial.parentState x θ v
lemma parentState_def (x : Fin d_in → ℝ) (θ : Fin P → ℝ) (v : Fin net.numNodes) :
    net.parentState x θ v =
      finsetBlockConcat (dagParentFinset net.dag v) fun u _ ↦ net.nodeState x θ u := by rfl

@[simp] theorem nodeState_of_isSource (x : Fin d_in → ℝ) (θ : Fin P → ℝ)
    {v : Fin net.numNodes} (hv : net.dag.IsSource v) (i : Fin (net.stateDim v)) :
    net.nodeState x θ v i = net.liftedInput x v hv := net.toPartial.nodeState_of_isSource x θ hv i

@[simp] theorem nodeState_of_not_isSource (x : Fin d_in → ℝ) (θ : Fin P → ℝ)
    {v : Fin net.numNodes} (hv : ¬ net.dag.IsSource v) :
    net.nodeState x θ v =
      (net.gate v hv).eval (net.parentState x θ v ∘ Fin.cast (net.gate_inDim v hv))
        (net.gateParam θ v hv) ∘ Fin.cast (net.stateDim_of_not_isSource hv) :=
  net.toPartial.nodeState_of_not_isSource x θ hv

/-- Concatenated output node states `(z_v)_{v ∈ out(G)}`. -/
def outputState (x : Fin d_in → ℝ) (θ : Fin P → ℝ) : Fin net.outStateDim → ℝ :=
  net.toPartial.outputState x θ
lemma outputState_def (x : Fin d_in → ℝ) (θ : Fin P → ℝ) :
    net.outputState x θ =
      finsetBlockConcat (dagOutputFinset net.dag) fun v _ ↦ net.nodeState x θ v := by rfl

/-- Forward-pass readout `f_θ(x) = A_out (z_v)_{v ∈ out(G)}` of `net`. -/
def eval (x : Fin d_in → ℝ) (θ : Fin P → ℝ) : Fin d_out → ℝ := net.toPartial.eval x θ
lemma eval_def (x : Fin d_in → ℝ) (θ : Fin P → ℝ) :
    net.eval x θ =
      fun i ↦ ∑ k : Fin net.outStateDim, net.readoutMatrix θ i k * net.outputState x θ k := by rfl
@[simp] theorem eval_apply (x : Fin d_in → ℝ) (θ : Fin P → ℝ) (i : Fin d_out) :
    net.eval x θ i = ∑ k : Fin net.outStateDim, net.readoutMatrix θ i k * net.outputState x θ k :=
  by rfl

/-- Uncurried joint forward-pass map `z ↦ f_{splitRight z}(splitLeft z)` on `Fin (d_in + P) → ℝ`. -/
def jointEval (z : Fin (d_in + P) → ℝ) : Fin d_out → ℝ := net.toPartial.jointEval z
lemma jointEval_def (z : Fin (d_in + P) → ℝ) :
    net.jointEval z = net.eval (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) :=
  by rfl
@[simp] theorem jointEval_append (x : Fin d_in → ℝ) (θ : Fin P → ℝ) :
    net.jointEval (Fin.append x θ) = net.eval x θ := by
  rw [jointEval_def, OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append]

@[simp] theorem jointDom_toPartial : net.toPartial.jointDom = Set.univ := by
  ext z; simp only [PartialGNeuralNetwork.mem_jointDom_iff, Set.mem_univ, iff_true]
  intro v
  refine WellFounded.induction (WellFoundedRelation.wf (α := Fin net.numNodes)) v fun w ih ↦ ?_
  by_cases hw : net.dag.IsSource w
  · exact (PartialGNeuralNetwork.nodeWellDefined_of_isSource net.toPartial _ _ hw).mpr trivial
  · rw [PartialGNeuralNetwork.nodeWellDefined_of_not_isSource net.toPartial _ _ hw]
    exact ⟨fun u hu ↦ ih u (net.adj_lt (mem_dagParentFinset_iff.mp hu)), Set.mem_univ _⟩

/-- Joint definability of `net.jointEval` on `ℝ^{d_in + P}` when all gates in `𝔾` are definable. -/
theorem isDefinableMap_jointEval {S : OMinimalStructure} (h𝔾 : DefinableGateDictionary S 𝔾) :
    S.IsDefinableMap Set.univ net.jointEval := by
  have hpart : DefinablePartialGateDictionary S (ParametricGate.toPartial '' 𝔾) := by
    rintro _ ⟨g, hg, rfl⟩; exact h𝔾 g hg
  have hdef := net.toPartial.isDefinableMap_jointEval hpart
  rw [jointDom_toPartial] at hdef
  exact isDefinableMap_congr hdef fun _ _ ↦ rfl

end GNeuralNetwork

/-- A map `f : ℝ^{d_in} → ℝ^P → ℝ^{d_out}` is a *`𝔾`-neural network* if `d_in, P, d_out ∈ ℕ_+` and
`f` is represented by the forward pass of some `GNeuralNetwork 𝔾 d_in P d_out`. -/
def IsGNeuralNetwork (𝔾 : GateDictionary) {d_in P d_out : ℕ}
    (f : (Fin d_in → ℝ) → (Fin P → ℝ) → (Fin d_out → ℝ)) : Prop :=
  0 < d_in ∧ 0 < P ∧ 0 < d_out ∧ ∃ net : GNeuralNetwork 𝔾 d_in P d_out, net.eval = f
lemma isGNeuralNetwork_def (𝔾 : GateDictionary) {d_in P d_out : ℕ}
    (f : (Fin d_in → ℝ) → (Fin P → ℝ) → (Fin d_out → ℝ)) :
    IsGNeuralNetwork 𝔾 f =
      (0 < d_in ∧ 0 < P ∧ 0 < d_out ∧ ∃ net : GNeuralNetwork 𝔾 d_in P d_out, net.eval = f) := by
  rfl
@[simp] theorem isGNeuralNetwork_iff {𝔾 : GateDictionary} {d_in P d_out : ℕ}
    {f : (Fin d_in → ℝ) → (Fin P → ℝ) → (Fin d_out → ℝ)} :
    IsGNeuralNetwork 𝔾 f ↔
      0 < d_in ∧ 0 < P ∧ 0 < d_out ∧ ∃ net : GNeuralNetwork 𝔾 d_in P d_out, net.eval = f := by rfl

/-- **Definable gates imply jointly definable `𝔾`-neural networks**: if every gate in `𝔾` is
definable in `S`, then every `𝔾`-neural network `f` is definable in `S` jointly in `(x, θ)`. -/
theorem isDefinableMap_of_isGNeuralNetwork {S : OMinimalStructure} {𝔾 : GateDictionary}
    (h𝔾 : DefinableGateDictionary S 𝔾) {d_in P d_out : ℕ}
    {f : (Fin d_in → ℝ) → (Fin P → ℝ) → (Fin d_out → ℝ)} (hf : IsGNeuralNetwork 𝔾 f) :
    S.IsDefinableMap Set.univ (fun z : Fin (d_in + P) → ℝ ↦
      f (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)) := by
  obtain ⟨_, _, _, net, rfl⟩ := isGNeuralNetwork_iff.mp hf
  exact net.isDefinableMap_jointEval h𝔾

/-- For every fixed `θ ∈ ℝ^P`, the realized map `x ↦ f x θ` of a `𝔾`-neural network is definable. -/
theorem isDefinableMap_paramFiber_of_isGNeuralNetwork {S : OMinimalStructure} {𝔾 : GateDictionary}
    (h𝔾 : DefinableGateDictionary S 𝔾) {d_in P d_out : ℕ}
    {f : (Fin d_in → ℝ) → (Fin P → ℝ) → (Fin d_out → ℝ)} (hf : IsGNeuralNetwork 𝔾 f)
    (θ : Fin P → ℝ) : S.IsDefinableMap Set.univ (fun x : Fin d_in → ℝ ↦ f x θ) := by
  have hU := OMinimalStructure.IsDefinable.univ S d_in
  have hin := isDefinableMap_finAppend (isDefinableMap_id S hU) (isDefinableMap_const S hU θ)
  exact isDefinableMap_congr ((isDefinableMap_of_isGNeuralNetwork h𝔾 hf).comp hin
    (fun _ _ ↦ trivial)) fun _ _ ↦ by simp

/-- Non-vacuity witness: any gate `g ∈ 𝔾` (`g.inDim = d_in`) yields a multi-node
`GNeuralNetwork`. -/
theorem exists_isGNeuralNetwork_of_gate {𝔾 : GateDictionary} {d_in d_out : ℕ}
    (hd_in : 0 < d_in) (hd_out : 0 < d_out) {g : ParametricGate} (hg : g ∈ 𝔾)
    (hin : g.inDim = d_in) :
    ∃ f : (Fin d_in → ℝ) → (Fin (d_out * g.outDim + g.paramDim) → ℝ) → (Fin d_out → ℝ),
      IsGNeuralNetwork 𝔾 f := by
  let D : Digraph (Fin (d_in + 1)) := ⟨fun u v ↦ u.1 < d_in ∧ v = Fin.last d_in⟩
  have hsrc : ∀ v : Fin (d_in + 1), D.IsSource v ↔ v.1 < d_in := fun v ↦
    Digraph.isSource_iff.trans ⟨fun hs ↦ by_contra fun hge ↦ hs ⟨0, Nat.lt_succ_of_lt hd_in⟩
      ⟨hd_in, Fin.ext (by have := v.2; simp [Fin.last]; omega)⟩,
      fun hv _ ⟨_, huv⟩ ↦ by subst huv; exact lt_irrefl d_in hv⟩
  have hsink : ∀ v : Fin (d_in + 1), D.IsSink v ↔ v = Fin.last d_in := fun v ↦
    Digraph.isSink_iff.trans ⟨fun hs ↦ by_contra fun hne ↦ hs (Fin.last d_in)
      ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ v.2) (fun heq ↦ hne (Fin.ext heq)), rfl⟩,
      fun hv _ ⟨hvw, _⟩ ↦ by subst hv; exact lt_irrefl d_in hvw⟩
  have hpar_last : dagParentFinset D (Fin.last d_in) =
      Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective d_in⟩ := by
    ext u; simp only [mem_dagParentFinset_iff, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    change (u.1 < d_in ∧ Fin.last d_in = Fin.last d_in) ↔ ∃ a : Fin d_in, a.castSucc = u
    exact ⟨fun ⟨hu, _⟩ ↦ ⟨⟨u.1, hu⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ ⟨by subst hi; exact i.2, rfl⟩⟩
  have hout_set : dagOutputFinset D = {Fin.last d_in} := by ext v; simp [hsink]
  have hcomp_set : dagCompFinset D = {Fin.last d_in} := by
    ext v; rw [mem_dagCompFinset_iff, Finset.mem_singleton, hsrc]
    exact ⟨fun hv ↦ Fin.ext (by have := v.2; simp [Fin.last]; omega), fun hv ↦ by subst hv; simp⟩
  let net : GNeuralNetwork 𝔾 d_in (d_out * g.outDim + g.paramDim) d_out :=
    { numNodes := d_in + 1, numNodes_pos := Nat.succ_pos d_in, dag := D
      adj_lt := fun _ _ ⟨hu, hv⟩ ↦ by subst hv; exact Fin.lt_def.mpr hu
      liftMatrix := fun v _ j ↦ if v.1 = j.1 then 1 else 0
      liftMatrix_binary := fun _ _ _ ↦ by split_ifs <;> [exact .inr rfl; exact .inl rfl]
      gate := fun _ _ ↦ g, gate_mem := fun _ _ ↦ hg
      gate_inDim := fun v hv ↦ by
        have hv_eq : v = Fin.last d_in := Fin.ext (by
          have := mt (hsrc v).mpr hv; have := v.2; simp [Fin.last]; omega)
        subst hv_eq; rw [hpar_last, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        have h1 : ∀ i ∈ (Finset.univ : Finset (Fin d_in)),
            dagNodeDim D (fun _ _ ↦ g.outDim) (Fin.castSucc i) = 1 :=
          fun i _ ↦ dagNodeDim_of_isSource ((hsrc (Fin.castSucc i)).mpr i.2)
        rw [Finset.sum_congr rfl h1]; simp [hin]
      paramDim_eq := by
        rw [hout_set, Finset.sum_singleton, dagNodeDim_of_not_isSource (by rw [hsrc]; simp),
          Finset.sum_const, Finset.card_attach, hcomp_set, Finset.card_singleton, one_smul] }
  exact ⟨net.eval, isGNeuralNetwork_iff.mpr
    ⟨hd_in, Nat.add_pos_right _ g.paramDim_pos, hd_out, net, rfl⟩⟩

/-- Predicate asserting that `f` is represented on `dom_f ⊆ ℝ^{d_in + P}` by a
`PartialGNeuralNetwork 𝔾 d_in P d_out`. -/
def IsPartialGNeuralNetwork (𝔾 : PartialGateDictionary) {d_in P d_out : ℕ}
    (dom_f : Set (Fin (d_in + P) → ℝ))
    (f : (Fin d_in → ℝ) → (Fin P → ℝ) → (Fin d_out → ℝ)) : Prop :=
  0 < d_in ∧ 0 < P ∧ 0 < d_out ∧ ∃ net : PartialGNeuralNetwork 𝔾 d_in P d_out,
    net.jointDom = dom_f ∧ ∀ z ∈ dom_f,
      net.eval (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) =
        f (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)
lemma isPartialGNeuralNetwork_def (𝔾 : PartialGateDictionary) {d_in P d_out : ℕ}
    (dom_f : Set (Fin (d_in + P) → ℝ))
    (f : (Fin d_in → ℝ) → (Fin P → ℝ) → (Fin d_out → ℝ)) :
    IsPartialGNeuralNetwork 𝔾 dom_f f =
      (0 < d_in ∧ 0 < P ∧ 0 < d_out ∧ ∃ net : PartialGNeuralNetwork 𝔾 d_in P d_out,
        net.jointDom = dom_f ∧ ∀ z ∈ dom_f,
          net.eval (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) =
            f (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)) := by rfl
@[simp] theorem isPartialGNeuralNetwork_iff {𝔾 : PartialGateDictionary} {d_in P d_out : ℕ}
    {dom_f : Set (Fin (d_in + P) → ℝ)} {f : (Fin d_in → ℝ) → (Fin P → ℝ) → (Fin d_out → ℝ)} :
    IsPartialGNeuralNetwork 𝔾 dom_f f ↔
      0 < d_in ∧ 0 < P ∧ 0 < d_out ∧ ∃ net : PartialGNeuralNetwork 𝔾 d_in P d_out,
        net.jointDom = dom_f ∧ ∀ z ∈ dom_f,
          net.eval (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) =
            f (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z) := by rfl

/-- Partial-domain analogue of joint definability: if every gate in `𝔾` is definable on an
`S`-definable domain, then any partial `𝔾`-neural network `(dom_f, f)` has `S`-definable joint
domain `dom_f` and is jointly `S`-definable on `dom_f`. -/
theorem isDefinableMap_of_isPartialGNeuralNetwork {S : OMinimalStructure}
    {𝔾 : PartialGateDictionary} (h𝔾 : DefinablePartialGateDictionary S 𝔾) {d_in P d_out : ℕ}
    {dom_f : Set (Fin (d_in + P) → ℝ)} {f : (Fin d_in → ℝ) → (Fin P → ℝ) → (Fin d_out → ℝ)}
    (hf : IsPartialGNeuralNetwork 𝔾 dom_f f) :
    S.IsDefinable dom_f ∧ S.IsDefinableMap dom_f (fun z : Fin (d_in + P) → ℝ ↦
      f (OMinimalStructure.splitLeft z) (OMinimalStructure.splitRight z)) := by
  obtain ⟨_, _, _, net, rfl, heq⟩ := isPartialGNeuralNetwork_iff.mp hf
  exact ⟨net.isDefinable_jointDom h𝔾, isDefinableMap_congr (net.isDefinableMap_jointEval h𝔾) heq⟩

end Papers.arxiv_2605_07097
