module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Claramunt, "Combinatorial
   approximations of dynamical systems: a separated graph approach", arXiv:2603.14540v1,
   https://arxiv.org/abs/2603.14540v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Quiver.Subpath
public import Mathlib.Order.Partition.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Set.Finite.Range

/-!
# Separated Graphs and Separated Bratteli Diagrams

This module formalizes directed paths, separated graphs, bipartite separated graphs, the concrete
two-vertex and five-vertex separated graph examples, and separated Bratteli graphs from
Joan Claramunt, *Combinatorial approximations of dynamical systems: a separated graph approach*
(`arXiv:2603.14540v1`), Section 2.2 and Section 4.2.

Directed multigraphs $E = (E^0, E^1, r, s)$ are modeled via `Quiver.{v} V`, where for
`g : Quiver.Total V` (`g.hom : g.left ⟶ g.right`), `g.left` is $s(g)$ and `g.right` is $r(g)$.

## Main declarations

* `Papers.arxiv_2603_14540.incomingEdges`, `Papers.arxiv_2603_14540.outgoingEdges`,
  `Papers.arxiv_2603_14540.totalPathIncomingEdgeList`,
  `Papers.arxiv_2603_14540.reachable_iff_exists_totalPath`: edge fibers, path edge lists, and
  $w \leadsto v$.
* `Papers.arxiv_2603_14540.InfPath`, `Papers.arxiv_2603_14540.InfPath.range`,
  `Papers.arxiv_2603_14540.InfPath.drop`, `Papers.arxiv_2603_14540.InfPath.cons`,
  `Papers.arxiv_2603_14540.InfPath.truncPath`,
  `Papers.arxiv_2603_14540.InfPath.truncTotalPath`: infinite paths.
* `Papers.arxiv_2603_14540.SetPartition.ofPair`,
  `Papers.arxiv_2603_14540.SetPartition.ofFibers`, `Papers.arxiv_2603_14540.Separation`,
  `Papers.arxiv_2603_14540.Separation.globalPartition`,
  `Papers.arxiv_2603_14540.IsBipartiteSeparated`.
* `Papers.arxiv_2603_14540.ModelSeparatedGraph`,
  `Papers.arxiv_2603_14540.modelSeparation`,
  `Papers.arxiv_2603_14540.isBipartiteSeparated_modelSeparatedGraph`,
  `Papers.arxiv_2603_14540.FiveVertexSeparatedGraph`,
  `Papers.arxiv_2603_14540.fiveVertexSeparation`,
  `Papers.arxiv_2603_14540.not_isBipartiteSeparated_fiveVertexSeparatedGraph`.
* `Papers.arxiv_2603_14540.BratteliGrading`,
  `Papers.arxiv_2603_14540.BratteliGrading.level`,
  `Papers.arxiv_2603_14540.BratteliGrading.LevelSlice`,
  `Papers.arxiv_2603_14540.BratteliGrading.isBipartiteSeparated_levelSlice`,
  `Papers.arxiv_2603_14540.TelescopedTwoColorGraph`.

## Source correspondence

* `sep_graphs_dynam_syst.tex`,
  `\label{subsection-separated.Bratteli.diagrams}`:
  - Paths and separations: `incomingEdges`, `outgoingEdges`, `totalPathIncomingEdgeList`,
    `InfPath`, `Separation`, `Separation.globalPartition`.
  - `\label{examples-separated.graphs}`: `ModelSeparatedGraph`, `modelSeparation`,
    `isBipartiteSeparated_modelSeparatedGraph`, `FiveVertexSeparatedGraph`, `fiveVertexSeparation`,
    `not_isBipartiteSeparated_fiveVertexSeparatedGraph`, `IsBipartiteSeparated`.
  - `\label{definition:separated_Bratteli}`: `BratteliGrading`, `BratteliGrading.level`,
    `BratteliGrading.LevelSlice`, `BratteliGrading.isBipartiteSeparated_levelSlice`,
    `TelescopedTwoColorGraph`.
* `sep_graphs_dynam_syst.tex`, Section 4.2:
  - Reachability $w \leadsto v$: `reachable_iff_exists_totalPath`,
    `BratteliGrading.level_le_of_reachable`, `BratteliGrading.eq_of_reachable_of_level_eq`.

## Formalization Notes

* In `examples-separated.graphs`.2 (`sep_graphs_dynam_syst.tex:1054`), the prose defines $C_{v_1}$
  to contain one blue edge and three red edges, whereas TikZ `figure-separated.graph.2`
  (`L1068–1069`) draws only two red arrows $w_2 \to v_1$ (and `L1082` writes $v_3$ for $w_3$).
  `FiveVertexSeparatedGraph` follows the prose (`FiveVertexArrow.v₁Red (i : Fin 3)`); see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_14540

open Function TauCeti.Quiver
universe u v

/-! ### 1. Incoming/outgoing edges, finite paths, reachability, and infinite paths -/

section EdgesAndReachability
variable {V : Type u} [Quiver.{v} V]

/-- The set $r^{-1}(v)$ of bundled edges in `V` whose range (`right`) is `v`. -/
def incomingEdges (v : V) : Set (Quiver.Total V) := Quiver.Total.right ⁻¹' {v}

theorem incomingEdges_def (v : V) : incomingEdges v = Quiver.Total.right ⁻¹' {v} := by rfl

@[simp, grind =] theorem mem_incomingEdges_iff {v : V} {g : Quiver.Total V} :
    g ∈ incomingEdges v ↔ g.right = v := Iff.rfl

/-- Incoming edge sets at distinct vertices are disjoint. -/
theorem disjoint_incomingEdges {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    Disjoint (incomingEdges v₁) (incomingEdges v₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- The family `incomingEdges` is pairwise disjoint across `V`. -/
theorem pairwiseDisjoint_incomingEdges : Pairwise (Disjoint on (incomingEdges (V := V))) :=
  fun _ _ hne ↦ disjoint_incomingEdges hne

@[simp] theorem iUnion_incomingEdges : (⋃ v : V, incomingEdges v) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun g ↦ Set.mem_iUnion.mpr ⟨g.right, rfl⟩

/-- The set $s^{-1}(v)$ of bundled edges in `V` whose source (`left`) is `v`. -/
def outgoingEdges (v : V) : Set (Quiver.Total V) := Quiver.Total.left ⁻¹' {v}

theorem outgoingEdges_def (v : V) : outgoingEdges v = Quiver.Total.left ⁻¹' {v} := by rfl

@[simp, grind =] theorem mem_outgoingEdges_iff {v : V} {g : Quiver.Total V} :
    g ∈ outgoingEdges v ↔ g.left = v := Iff.rfl

/-- Outgoing edge sets at distinct vertices are disjoint. -/
theorem disjoint_outgoingEdges {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    Disjoint (outgoingEdges v₁) (outgoingEdges v₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- The family `outgoingEdges` is pairwise disjoint across `V`. -/
theorem pairwiseDisjoint_outgoingEdges : Pairwise (Disjoint on (outgoingEdges (V := V))) :=
  fun _ _ hne ↦ disjoint_outgoingEdges hne

@[simp] theorem iUnion_outgoingEdges : (⋃ v : V, outgoingEdges v) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun g ↦ Set.mem_iUnion.mpr ⟨g.left, rfl⟩

/-- `Quiver.Reachable w v` ($w \leadsto v$) holds iff there is an indexed finite path with
$s(\mu) = w$ and $r(\mu) = v$. -/
theorem reachable_iff_exists_totalPath {w v : V} :
    Quiver.Reachable w v ↔ ∃ μ : TauCeti.Quiver.TotalPath V, μ.1 = w ∧ μ.2.1 = v :=
  ⟨fun ⟨p⟩ ↦ ⟨⟨w, v, p⟩, rfl, rfl⟩, fun ⟨⟨_, _, p⟩, hw, hv⟩ ↦ hw ▸ hv ▸ p.reachable⟩

end EdgesAndReachability

section IncomingEdgeList
variable {V : Type u} [Quiver.{v} V]

/-- The sequence of edges $g_0 g_1 \cdots g_n$ of an indexed finite path $\mu$, ordered from its
range $r(\mu) = r(g_0)$ down to its source $s(\mu) = s(g_n)$. -/
@[expose] def totalPathIncomingEdgeList (μ : TauCeti.Quiver.TotalPath V) : List (Quiver.Total V) :=
  μ.2.2.toTotalList.reverse

theorem totalPathIncomingEdgeList_def (μ : TauCeti.Quiver.TotalPath V) :
    totalPathIncomingEdgeList μ = μ.2.2.toTotalList.reverse := by rfl

@[simp, grind =] theorem totalPathIncomingEdgeList_mk {w v : V} (p : Quiver.Path w v) :
    totalPathIncomingEdgeList (⟨w, v, p⟩ : TotalPath V) = p.toTotalList.reverse := by rfl

@[simp, grind =] theorem totalPathIncomingEdgeList_nil (v : V) :
    totalPathIncomingEdgeList (TotalPath.nil v) = [] := by
  rw [TotalPath.nil_def, totalPathIncomingEdgeList_mk, Quiver.Path.toTotalList_nil,
    List.reverse_nil]

@[simp, grind =] theorem totalPathIncomingEdgeList_ofHom {w v : V} (e : w ⟶ v) :
    totalPathIncomingEdgeList (TotalPath.ofHom e) = [⟨w, v, e⟩] := by
  rw [TotalPath.ofHom_def, totalPathIncomingEdgeList_mk, Quiver.Path.toTotalList_toPath,
    List.reverse_singleton]

@[simp, grind =] theorem length_totalPathIncomingEdgeList (μ : TotalPath V) :
    (totalPathIncomingEdgeList μ).length = μ.2.2.length := by
  rw [totalPathIncomingEdgeList_def, List.length_reverse, Quiver.Path.length_toTotalList]

/-- Concatenation `x.mul? y = some z` concatenates `totalPathIncomingEdgeList x` and
`totalPathIncomingEdgeList y`. -/
theorem totalPathIncomingEdgeList_mul? {x y z : TotalPath V} (h : x.mul? y = some z) :
    totalPathIncomingEdgeList z = totalPathIncomingEdgeList x ++ totalPathIncomingEdgeList y := by
  have hl := TotalPath.toTotalList_mul? h
  simp only [TotalPath.toTotalList_def] at hl
  rw [totalPathIncomingEdgeList_def, totalPathIncomingEdgeList_def,
    totalPathIncomingEdgeList_def, hl, List.reverse_append]

private lemma isChain_reverse_toTotalList {w v : V} :
    (p : Quiver.Path w v) → p.toTotalList.reverse.IsChain (fun g₁ g₂ ↦ g₁.left = g₂.right)
  | .nil | .cons .nil _ => by simp
  | .cons (.cons q e') e => by
    have ih := isChain_reverse_toTotalList (q.cons e')
    simp only [Quiver.Path.toTotalList_cons, List.reverse_append, List.reverse_singleton,
      List.singleton_append] at ih ⊢
    exact List.IsChain.cons_cons rfl ih

/-- Consecutive edges $g_i, g_{i+1}$ in `totalPathIncomingEdgeList μ` satisfy
$s(g_i) = r(g_{i+1})$. -/
theorem isChain_totalPathIncomingEdgeList (μ : TotalPath V) :
    (totalPathIncomingEdgeList μ).IsChain (fun g₁ g₂ ↦ g₁.left = g₂.right) := by
  rw [totalPathIncomingEdgeList_def]; exact isChain_reverse_toTotalList μ.2.2

@[simp, grind =] theorem head_totalPathIncomingEdgeList_right (μ : TotalPath V)
    (h : totalPathIncomingEdgeList μ ≠ []) :
    ((totalPathIncomingEdgeList μ).head h).right = μ.2.1 := by
  obtain ⟨w, v, p⟩ := μ
  cases p with
  | nil => simp at h
  | cons q e => simp [totalPathIncomingEdgeList]

private lemma getLast_reverse_toTotalList_left {w v : V} :
    (p : Quiver.Path w v) → (h : p.toTotalList.reverse ≠ []) →
      (p.toTotalList.reverse.getLast h).left = w
  | .nil, h => by simp at h
  | .cons .nil _, _ => by simp
  | .cons (.cons q e') e, h => by
    have h' : (q.cons e').toTotalList.reverse ≠ [] := by simp
    have hstep : ((q.cons e').cons e).toTotalList.reverse =
        ⟨_, v, e⟩ :: (q.cons e').toTotalList.reverse := by simp
    have hlast : (((q.cons e').cons e).toTotalList.reverse.getLast h) =
        ((q.cons e').toTotalList.reverse.getLast h') := by
      simp only [hstep, List.getLast_cons h']
    exact hlast ▸ getLast_reverse_toTotalList_left (q.cons e') h'

@[simp, grind =] theorem getLast_totalPathIncomingEdgeList_left (μ : TotalPath V)
    (h : totalPathIncomingEdgeList μ ≠ []) :
    ((totalPathIncomingEdgeList μ).getLast h).left = μ.1 :=
  getLast_reverse_toTotalList_left μ.2.2 h

end IncomingEdgeList

/-- An *infinite path* $\gamma = g_0 g_1 \cdots \in \mathrm{Path}_\infty(E^1)$ in `V`, given by
edges `edge : ℕ → Quiver.Total V` satisfying $s(g_n) = r(g_{n+1})$ for all $n \ge 0$. -/
@[ext]
structure InfPath (V : Type u) [Quiver.{v} V] : Type (max u v) where
  /-- The `n`-th directed edge $g_n$ of the infinite path $\gamma = g_0 g_1 \cdots$. -/
  edge : ℕ → Quiver.Total V
  /-- Composability $s(g_n) = r(g_{n+1})$ for all $n \ge 0$. -/
  source_eq_range : ∀ n : ℕ, (edge n).left = (edge (n + 1)).right

namespace InfPath
variable {V : Type u} [Quiver.{v} V]

/-- The range $r(\gamma) := r(g_0)$ of an infinite path $\gamma = g_0 g_1 \cdots$. -/
@[expose] def range (γ : InfPath V) : V := (γ.edge 0).right

theorem range_def (γ : InfPath V) : γ.range = (γ.edge 0).right := by rfl

@[simp, grind =] theorem range_mk (edge : ℕ → Quiver.Total V)
    (h : ∀ n : ℕ, (edge n).left = (edge (n + 1)).right) :
    (InfPath.mk edge h).range = (edge 0).right := by rfl

/-- Shift an infinite path by `k` steps, dropping $g_0 \cdots g_{k-1}$. -/
def drop (γ : InfPath V) (k : ℕ) : InfPath V where
  edge n := γ.edge (n + k)
  source_eq_range n := Nat.add_right_comm n 1 k ▸ γ.source_eq_range (n + k)

theorem drop_def (γ : InfPath V) (k : ℕ) :
    γ.drop k = ⟨fun n ↦ γ.edge (n + k), fun n ↦
      Nat.add_right_comm n 1 k ▸ γ.source_eq_range (n + k)⟩ := by rfl

@[simp, grind =] theorem drop_edge (γ : InfPath V) (k n : ℕ) :
    (γ.drop k).edge n = γ.edge (n + k) := by rfl

@[simp, grind =] theorem drop_zero (γ : InfPath V) : γ.drop 0 = γ :=
  InfPath.ext (funext fun n ↦ by simp)

/-- Shifting by `j + k` steps equals shifting by `j` steps and then by `k` steps. -/
theorem drop_add (γ : InfPath V) (j k : ℕ) : γ.drop (j + k) = (γ.drop j).drop k :=
  InfPath.ext (funext fun n ↦ by simp [Nat.add_left_comm, Nat.add_comm])

@[simp, grind =] theorem range_drop (γ : InfPath V) (k : ℕ) :
    (γ.drop k).range = (γ.edge k).right := by simp [range_def]

/-- Prepend a single bundled edge `g₀` with $s(g_0) = r(\gamma)$ onto $\gamma$. -/
def cons (g₀ : Quiver.Total V) (γ : InfPath V) (h : g₀.left = γ.range) : InfPath V where
  edge | 0 => g₀ | n + 1 => γ.edge n
  source_eq_range | 0 => h | n + 1 => γ.source_eq_range n

@[simp, grind =] theorem cons_edge_zero (g₀ : Quiver.Total V) (γ : InfPath V)
    (h : g₀.left = γ.range) : (cons g₀ γ h).edge 0 = g₀ := by rfl

@[simp, grind =] theorem cons_edge_succ (g₀ : Quiver.Total V) (γ : InfPath V)
    (h : g₀.left = γ.range) (n : ℕ) : (cons g₀ γ h).edge (n + 1) = γ.edge n := by rfl

@[simp, grind =] theorem range_cons (g₀ : Quiver.Total V) (γ : InfPath V)
    (h : g₀.left = γ.range) : (cons g₀ γ h).range = g₀.right := by
  rw [range_def, cons_edge_zero]

@[simp, grind =] theorem drop_one_cons (g₀ : Quiver.Total V) (γ : InfPath V)
    (h : g₀.left = γ.range) : (cons g₀ γ h).drop 1 = γ :=
  InfPath.ext (funext fun n ↦ by rw [drop_edge]; rfl)

private lemma length_cast_toPath_comp {w₁ w₂ : V} (g : Quiver.Total V) (h : g.right = w₁)
    (p : Quiver.Path w₁ w₂) :
    (((h ▸ g.hom : g.left ⟶ w₁).toPath).comp p).length = p.length + 1 := by
  obtain ⟨a, b, f⟩ := g; dsimp only at h ⊢; subst h; simpa using Nat.add_comm 1 p.length

private lemma toTotalList_cast_toPath_comp {w₁ w₂ : V} (g : Quiver.Total V) (h : g.right = w₁)
    (p : Quiver.Path w₁ w₂) :
    (((h ▸ g.hom : g.left ⟶ w₁).toPath).comp p).toTotalList = g :: p.toTotalList := by
  obtain ⟨a, b, f⟩ := g; dsimp only at h ⊢; subst h; simp

/-- The finite truncation $g_0 g_1 \cdots g_n$ of $\gamma$ as a `Quiver.Path` of length $n + 1$.
-/
def truncPath (γ : InfPath V) : ∀ n : ℕ, Quiver.Path (γ.edge n).left γ.range
  | 0 => (γ.edge 0).hom.toPath
  | n + 1 => (((γ.source_eq_range n).symm ▸ (γ.edge (n + 1)).hom :
      (γ.edge (n + 1)).left ⟶ (γ.edge n).left).toPath).comp (γ.truncPath n)

@[simp, grind =] theorem truncPath_zero (γ : InfPath V) :
    γ.truncPath 0 = (γ.edge 0).hom.toPath := by rfl

@[simp, grind =] theorem length_truncPath (γ : InfPath V) (n : ℕ) :
    (γ.truncPath n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [truncPath, length_cast_toPath_comp, ih]

@[simp, grind =] theorem reverse_toTotalList_truncPath (γ : InfPath V) (n : ℕ) :
    (γ.truncPath n).toTotalList.reverse = List.ofFn (fun i : Fin (n + 1) ↦ γ.edge i) := by
  induction n with
  | zero =>
    rw [truncPath_zero]; dsimp only [range]
    rw [Quiver.Path.toTotalList_toPath, List.reverse_singleton, List.ofFn_succ, List.ofFn_zero,
      Fin.val_zero]
  | succ n ih =>
    rw [truncPath, toTotalList_cast_toPath_comp, List.reverse_cons, ih]
    conv_rhs => rw [List.ofFn_succ', List.concat_eq_append]
    rfl

/-- The `n`-th truncation $g_0 g_1 \cdots g_n$ bundled in `TauCeti.Quiver.TotalPath V`. -/
def truncTotalPath (γ : InfPath V) (n : ℕ) : TauCeti.Quiver.TotalPath V :=
  ⟨(γ.edge n).left, γ.range, γ.truncPath n⟩

theorem truncTotalPath_def (γ : InfPath V) (n : ℕ) :
    γ.truncTotalPath n = ⟨(γ.edge n).left, γ.range, γ.truncPath n⟩ := by rfl

@[simp, grind =] theorem truncTotalPath_fst (γ : InfPath V) (n : ℕ) :
    (γ.truncTotalPath n).1 = (γ.edge n).left := by rfl

@[simp, grind =] theorem truncTotalPath_snd_fst (γ : InfPath V) (n : ℕ) :
    (γ.truncTotalPath n).2.1 = γ.range := by rfl

@[simp, grind =] theorem length_truncTotalPath (γ : InfPath V) (n : ℕ) :
    (γ.truncTotalPath n).2.2.length = n + 1 := γ.length_truncPath n

@[simp, grind =] theorem totalPathIncomingEdgeList_truncTotalPath (γ : InfPath V) (n : ℕ) :
    totalPathIncomingEdgeList (γ.truncTotalPath n) =
      List.ofFn (fun i : Fin (n + 1) ↦ γ.edge i) := by
  rw [truncTotalPath_def, totalPathIncomingEdgeList_mk, γ.reverse_toTotalList_truncPath]

/-- Every source vertex $s(g_n)$ along $\gamma$ is connected to $r(\gamma)$. -/
theorem reachable_range (γ : InfPath V) (n : ℕ) : Quiver.Reachable (γ.edge n).left γ.range :=
  (γ.truncPath n).reachable

/-- Whenever $i \le j$, the vertex $r(g_j)$ is connected to $r(g_i)$ along $\gamma$. -/
theorem reachable_edge_right (γ : InfPath V) {i j : ℕ} (hij : i ≤ j) :
    Quiver.Reachable (γ.edge j).right (γ.edge i).right := by
  induction j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; exact Quiver.Reachable.refl _
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Quiver.Reachable.refl _
    · exact (γ.source_eq_range m ▸ (γ.edge m).hom.reachable).trans (ih (Nat.le_of_lt_succ hlt))

end InfPath

/-! ### 2. Multi-block set partitions, separated graphs, and bipartite separated graphs -/

namespace SetPartition
section FiniteBlockConstructors
variable {α : Type*} {S B R : Set α}

/-- Any partition of an empty set has empty part set. -/
theorem coe_of_eq_empty (hs : S = ∅) (P : Partition S) : (P : Set (Set α)) = ∅ := by
  subst hs; ext X; simp only [SetLike.mem_coe, Set.mem_empty_iff_false, iff_false]
  exact P.notMem_of_bot X

/-- Any partition of a singleton set `{a}` has `Nat.card` equal to `1`. -/
theorem card_of_eq_singleton {a : α} (hs : S = {a}) (P : Partition S) : Nat.card P = 1 := by
  subst hs
  have hmem : {a} ∈ P := by
    obtain ⟨X, hX, haX⟩ := P.mem_iff_exists.mp (Set.mem_singleton a)
    exact Set.Subset.antisymm (P.subset_of_mem hX) (Set.singleton_subset_iff.mpr haX) ▸ hX
  have huniq : ∀ Y : P, Y = ⟨{a}, hmem⟩ := fun ⟨Y, hY⟩ ↦ Subtype.ext <| by
    obtain ⟨x, hx⟩ := P.nonempty_of_mem hY; have hxa : x = a := P.subset_of_mem hY hx
    exact Set.Subset.antisymm (P.subset_of_mem hY) (Set.singleton_subset_iff.mpr (hxa ▸ hx))
  have : Unique P := ⟨⟨⟨{a}, hmem⟩⟩, huniq⟩; exact Nat.card_unique

private theorem ne_of_nonempty_of_disjoint (hB : B.Nonempty) (hdj : Disjoint B R) : B ≠ R := by
  rintro rfl; exact hB.ne_empty (disjoint_self.mp hdj)

/-- Two-block partition `{B, R}` of `S : Set α` from nonempty disjoint `B, R` with `B ∪ R = S`.
-/
def ofPair (hB : B.Nonempty) (hR : R.Nonempty) (hdj : Disjoint B R) (hcov : B ∪ R = S) :
    Partition S where
  parts := {B, R}
  sSupIndep' := sSupIndep_iff_pairwiseDisjoint.mpr fun _ hx _ hy hne ↦ by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    all_goals first | exact (hne rfl).elim | exact hdj | exact hdj.symm
  bot_notMem' := by rintro (h | h); exacts [hB.ne_empty h.symm, hR.ne_empty h.symm]
  sSup_eq' := by rw [Set.sSup_eq_sUnion, Set.sUnion_insert, Set.sUnion_singleton, hcov]

@[simp, grind =] theorem coe_ofPair (hB : B.Nonempty) (hR : R.Nonempty) (hdj : Disjoint B R)
    (hcov : B ∪ R = S) :
    ((ofPair hB hR hdj hcov : Partition S) : Set (Set α)) = {B, R} := by rfl

@[simp, grind =] theorem mem_ofPair_iff {X : Set α} (hB : B.Nonempty) (hR : R.Nonempty)
    (hdj : Disjoint B R) (hcov : B ∪ R = S) :
    X ∈ ofPair hB hR hdj hcov ↔ X = B ∨ X = R := Iff.rfl

/-- A two-block partition built via `SetPartition.ofPair` has cardinality `2`. -/
theorem card_ofPair (hB : B.Nonempty) (hR : R.Nonempty) (hdj : Disjoint B R)
    (hcov : B ∪ R = S) : Nat.card (ofPair hB hR hdj hcov) = 2 := by
  have hne : B ≠ R := ne_of_nonempty_of_disjoint hB hdj
  let e : Fin 2 ≃ ofPair hB hR hdj hcov :=
    { toFun := fun | 0 => ⟨B, Or.inl rfl⟩ | 1 => ⟨R, Or.inr rfl⟩
      invFun := fun X ↦ by classical exact if X.1 = B then 0 else 1
      left_inv := fun | 0 => by simp | 1 => by simp [hne.symm]
      right_inv := by rintro ⟨X, rfl | rfl⟩ <;> simp [hne.symm] }
  exact Nat.card_congr e.symm |>.trans (Nat.card_fin 2)

/-- Partition of `S : Set α` into the nonempty fibers of a coloring `c : α → β`. -/
def ofFibers {β : Type*} (S : Set α) (c : α → β) : Partition S :=
  Partition.removeBot (Set.range fun b : β ↦ {x ∈ S | c x = b})
    (sSupIndep_iff_pairwiseDisjoint.mpr fun _ ⟨b₁, hb₁⟩ _ ⟨b₂, hb₂⟩ hne ↦
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne <| by
        rw [← hb₁] at hx₁ ⊢; rw [← hb₂] at hx₂ ⊢; rw [hx₁.2.symm.trans hx₂.2])
    (by
      rw [Set.sSup_eq_sUnion]; ext x; simp only [Set.mem_sUnion, Set.mem_range]
      exact ⟨fun ⟨_, ⟨_, rfl⟩, hx, _⟩ ↦ hx, fun hx ↦ ⟨_, ⟨c x, rfl⟩, hx, rfl⟩⟩)

/-- When every fiber of `c` on `S` is nonempty, `ofFibers S c` bijects with `β`. -/
noncomputable def equivOfFibers {β : Type*} {S : Set α} {c : α → β}
    (h : ∀ b : β, ∃ x ∈ S, c x = b) : β ≃ ofFibers S c :=
  Equiv.ofBijective
    (fun b ↦ ⟨{x ∈ S | c x = b}, ⟨b, rfl⟩,
      let ⟨x, hxS, hcx⟩ := h b; Set.nonempty_iff_ne_empty.mp ⟨x, hxS, hcx⟩⟩)
    ⟨fun b₁ b₂ heq ↦ by
      obtain ⟨x, hxS, hcx⟩ := h b₁
      have hx₂ : x ∈ {y ∈ S | c y = b₂} := (Subtype.ext_iff.mp heq).subset ⟨hxS, hcx⟩
      exact hcx.symm.trans hx₂.2,
     fun ⟨_, ⟨b, rfl⟩, _⟩ ↦ ⟨b, rfl⟩⟩

end FiniteBlockConstructors
end SetPartition

/-- A *separation* $C = \bigsqcup_{v \in E^0} C_v$ on a quiver `V`, assigning to each vertex `v`
a partition $C_v$ of the incoming edges $r^{-1}(v)$. -/
@[ext]
structure Separation (V : Type u) [Quiver.{v} V] : Type (max u v) where
  /-- The local partition $C_v$ of the incoming edges $r^{-1}(v)$ at each vertex $v$. -/
  atVertex : ∀ v : V, Partition (incomingEdges v)

namespace Separation
variable {V : Type u} [Quiver.{v} V]

/-- Trivial top separation placing each nonempty $r^{-1}(v)$ in a single block. -/
instance instInhabited : Inhabited (Separation V) := ⟨⟨fun _ ↦ ⊤⟩⟩

/-- Every block $X \in C_v$ consists solely of incoming edges at `v`. -/
theorem subset_incomingEdges (C : Separation V) {v : V} {X : Set (Quiver.Total V)}
    (hX : X ∈ C.atVertex v) : X ⊆ incomingEdges v := (C.atVertex v).subset_of_mem hX

/-- A block $X$ cannot belong to both $C_{v_1}$ and $C_{v_2}$ for distinct vertices. -/
theorem vertex_eq_of_mem_atVertex (C : Separation V) {v₁ v₂ : V} {X : Set (Quiver.Total V)}
    (h₁ : X ∈ C.atVertex v₁) (h₂ : X ∈ C.atVertex v₂) : v₁ = v₂ := by
  obtain ⟨g, hg⟩ := (C.atVertex v₁).nonempty_of_mem h₁
  exact (C.subset_incomingEdges h₁ hg).symm.trans (C.subset_incomingEdges h₂ hg)

/-- For $v_1 \ne v_2$, the part collections $C_{v_1}$ and $C_{v_2}$ are disjoint. -/
theorem disjoint_atVertex (C : Separation V) {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    Disjoint (C.atVertex v₁ : Set (Set (Quiver.Total V)))
      (C.atVertex v₂ : Set (Set (Quiver.Total V))) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (C.vertex_eq_of_mem_atVertex h₁ h₂)

/-- The family `v ↦ (C.atVertex v : Set _)` is pairwise disjoint across `V`. -/
theorem pairwiseDisjoint_atVertex (C : Separation V) :
    Pairwise (Disjoint on fun v : V ↦ (C.atVertex v : Set (Set (Quiver.Total V)))) :=
  fun _ _ hne ↦ C.disjoint_atVertex hne

/-- Blocks at distinct vertices are disjoint sets of edges. -/
theorem disjoint_parts_of_ne (C : Separation V) {v₁ v₂ : V} (hne : v₁ ≠ v₂)
    {X Y : Set (Quiver.Total V)} (hX : X ∈ C.atVertex v₁) (hY : Y ∈ C.atVertex v₂) :
    Disjoint X Y :=
  (disjoint_incomingEdges hne).mono (C.subset_incomingEdges hX) (C.subset_incomingEdges hY)

/-- Global edge partition $C = \bigsqcup_{v \in E^0} C_v$ of
`Set.univ : Set (Quiver.Total V)`. -/
def globalPartition (C : Separation V) : Partition (Set.univ : Set (Quiver.Total V)) where
  parts := ⋃ v : V, (C.atVertex v : Set (Set (Quiver.Total V)))
  sSupIndep' := sSupIndep_iff_pairwiseDisjoint.mpr fun _ hX _ hY hne ↦ by
    obtain ⟨v₁, hv₁⟩ := Set.mem_iUnion.mp hX; obtain ⟨v₂, hv₂⟩ := Set.mem_iUnion.mp hY
    by_cases hv : v₁ = v₂
    · subst hv; exact (C.atVertex v₁).disjoint hv₁ hv₂ hne
    · exact C.disjoint_parts_of_ne hv hv₁ hv₂
  bot_notMem' := fun h ↦ let ⟨v, hv⟩ := Set.mem_iUnion.mp h; (C.atVertex v).empty_notMem hv
  sSup_eq' := by
    rw [Set.sSup_eq_sUnion]; refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
    obtain ⟨X, hX, hgX⟩ :=
      (C.atVertex g.right).mem_iff_exists.mp (rfl : g ∈ incomingEdges g.right)
    exact Set.mem_sUnion.mpr ⟨X, Set.mem_iUnion.mpr ⟨g.right, hX⟩, hgX⟩

@[simp, grind =] theorem coe_globalPartition (C : Separation V) :
    (C.globalPartition : Set (Set (Quiver.Total V))) =
      ⋃ v : V, (C.atVertex v : Set (Set (Quiver.Total V))) := by rfl

@[simp, grind =] theorem mem_globalPartition_iff (C : Separation V) {X : Set (Quiver.Total V)} :
    X ∈ C.globalPartition ↔ ∃ v : V, X ∈ C.atVertex v := by
  rw [← SetLike.mem_coe, coe_globalPartition, Set.mem_iUnion]; rfl

end Separation

/-- A quiver (underlying a separated graph) is *bipartite* if $E^0 = E^{0,0} \sqcup E^{0,1}$ with
$E^{0,0}, E^{0,1} \ne \emptyset$, $s(E^1) = E^{0,1}$, and $r(E^1) = E^{0,0}$. -/
def IsBipartiteSeparated (V : Type u) [Quiver.{v} V] : Prop :=
  ∃ E00 E01 : Set V, E00.Nonempty ∧ E01.Nonempty ∧ Disjoint E00 E01 ∧ E00 ∪ E01 = Set.univ ∧
    Set.range (Quiver.Total.left (V := V)) = E01 ∧
    Set.range (Quiver.Total.right (V := V)) = E00

theorem isBipartiteSeparated_def (V : Type u) [Quiver.{v} V] :
    IsBipartiteSeparated V =
      ∃ E00 E01 : Set V, E00.Nonempty ∧ E01.Nonempty ∧ Disjoint E00 E01 ∧
        E00 ∪ E01 = Set.univ ∧ Set.range (Quiver.Total.left (V := V)) = E01 ∧
        Set.range (Quiver.Total.right (V := V)) = E00 := by rfl

@[grind =] theorem isBipartiteSeparated_iff {V : Type u} [Quiver.{v} V] :
    IsBipartiteSeparated V ↔
      ∃ E00 E01 : Set V, E00.Nonempty ∧ E01.Nonempty ∧ Disjoint E00 E01 ∧
        E00 ∪ E01 = Set.univ ∧ Set.range (Quiver.Total.left (V := V)) = E01 ∧
        Set.range (Quiver.Total.right (V := V)) = E00 := Iff.rfl

/-- In a bipartite separated graph, no two edges are composable ($s(g_1) \ne r(g_2)$). -/
theorem IsBipartiteSeparated.not_composable {V : Type u} [Quiver.{v} V]
    (h : IsBipartiteSeparated V) (g₁ g₂ : Quiver.Total V) : g₁.left ≠ g₂.right := by
  obtain ⟨E00, E01, -, -, hdj, -, hleft, hright⟩ := h
  exact fun heq ↦ Set.disjoint_left.mp hdj (hright ▸ Set.mem_range_self g₂)
    (heq ▸ hleft ▸ Set.mem_range_self g₁)

/-- A bipartite separated graph admits no self-loops. -/
theorem IsBipartiteSeparated.left_ne_right {V : Type u} [Quiver.{v} V]
    (h : IsBipartiteSeparated V) (g : Quiver.Total V) : g.left ≠ g.right := h.not_composable g g

/-! ### 3. Concrete separated graph examples -/

section Examples

/-- Two-vertex carrier $E(m, n)^0 = \{v, w\}$ of the model separated graph $(E(m, n), C(m, n))$.
-/
@[nolint unusedArguments]
inductive ModelSeparatedGraph (m n : ℕ) : Type
  | /-- The range vertex $v$. -/ v
  | /-- The source vertex $w$. -/ w
  deriving DecidableEq

/-- Quiver structure on `ModelSeparatedGraph m n` with `Fin n ⊕ Fin m` arrows from `w` to `v`
and `PEmpty` otherwise. -/
instance instQuiverModelSeparatedGraph (m n : ℕ) : Quiver (ModelSeparatedGraph m n) where
  Hom | .w, .v => Fin n ⊕ Fin m | _, _ => PEmpty

/-- The $i$-th red edge $\alpha_{i+1} : w \to v$ of $E(m, n)$. -/
def modelRedEdge (m n : ℕ) (i : Fin n) : Quiver.Total (ModelSeparatedGraph m n) :=
  ⟨.w, .v, Sum.inl i⟩

/-- The $j$-th blue edge $\beta_{j+1} : w \to v$ of $E(m, n)$. -/
def modelBlueEdge (m n : ℕ) (j : Fin m) : Quiver.Total (ModelSeparatedGraph m n) :=
  ⟨.w, .v, Sum.inr j⟩

/-- The block $R = \{\alpha_1, \dots, \alpha_n\}$ of red edges in $E(m, n)$. -/
def modelRedEdges (m n : ℕ) : Set (Quiver.Total (ModelSeparatedGraph m n)) :=
  Set.range (modelRedEdge m n)

/-- The block $B = \{\beta_1, \dots, \beta_m\}$ of blue edges in $E(m, n)$. -/
def modelBlueEdges (m n : ℕ) : Set (Quiver.Total (ModelSeparatedGraph m n)) :=
  Set.range (modelBlueEdge m n)

/-- The red edge block $R$ of $E(m, n)$ is finite. -/
theorem finite_modelRedEdges (m n : ℕ) : (modelRedEdges m n).Finite :=
  Set.finite_range (modelRedEdge m n)

/-- The blue edge block $B$ of $E(m, n)$ is finite. -/
theorem finite_modelBlueEdges (m n : ℕ) : (modelBlueEdges m n).Finite :=
  Set.finite_range (modelBlueEdge m n)

/-- The red edge block $R$ of $E(m, n)$ has cardinality $n$. -/
theorem card_modelRedEdges (m n : ℕ) : Nat.card (modelRedEdges m n) = n :=
  Nat.card_congr (Equiv.ofInjective (modelRedEdge m n) fun _ _ h ↦ by cases h; rfl).symm
    |>.trans (Nat.card_fin n)

/-- The blue edge block $B$ of $E(m, n)$ has cardinality $m$. -/
theorem card_modelBlueEdges (m n : ℕ) : Nat.card (modelBlueEdges m n) = m :=
  Nat.card_congr (Equiv.ofInjective (modelBlueEdge m n) fun _ _ h ↦ by cases h; rfl).symm
    |>.trans (Nat.card_fin m)

/-- Every edge of `ModelSeparatedGraph m n` has source `w` and range `v`. -/
theorem endpoints_of_total_modelSeparatedGraph {m n : ℕ}
    (g : Quiver.Total (ModelSeparatedGraph m n)) : g.left = .w ∧ g.right = .v := by
  obtain ⟨a, b, f⟩ := g; cases a <;> cases b
  · cases f
  · cases f
  · exact ⟨rfl, rfl⟩
  · cases f

@[simp] theorem incomingEdges_modelSeparatedGraph_w (m n : ℕ) :
    incomingEdges (.w : ModelSeparatedGraph m n) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ by
    rw [mem_incomingEdges_iff, (endpoints_of_total_modelSeparatedGraph g).2] at hg; cases hg

/-- The red and blue edge blocks of $E(m, n)$ are disjoint. -/
theorem disjoint_modelRedEdges_modelBlueEdges (m n : ℕ) :
    Disjoint (modelRedEdges m n) (modelBlueEdges m n) :=
  Set.disjoint_left.mpr fun _ ⟨_, hi⟩ ⟨_, hj⟩ ↦ by cases hi.trans hj.symm

/-- The red and blue edge blocks partition all incoming edges at `v` in $E(m, n)$. -/
theorem modelRedEdges_union_modelBlueEdges (m n : ℕ) :
    modelRedEdges m n ∪ modelBlueEdges m n = incomingEdges (.v : ModelSeparatedGraph m n) := by
  ext ⟨a, b, f⟩
  refine ⟨by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h <;> rfl, fun _ ↦ ?_⟩
  cases a <;> cases b
  · cases f
  · cases f
  · rcases f with i | j; exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨j, rfl⟩]
  · cases f

/-- The motivating separation $C(m, n)$ on $E(m, n)$ for $m, n \ge 1$, with $C(m, n)_w = \emptyset$
and $C(m, n)_v = \{R, B\}$. -/
def modelSeparation {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Separation (ModelSeparatedGraph m n) where
  atVertex
    | .w => ⊤
    | .v => SetPartition.ofPair
        (B := modelRedEdges m n) (R := modelBlueEdges m n)
        ⟨modelRedEdge m n ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩ ⟨modelBlueEdge m n ⟨0, hm⟩, ⟨0, hm⟩, rfl⟩
        (disjoint_modelRedEdges_modelBlueEdges m n) (modelRedEdges_union_modelBlueEdges m n)

@[simp] theorem coe_modelSeparation_w {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((modelSeparation hm hn).atVertex .w :
      Set (Set (Quiver.Total (ModelSeparatedGraph m n)))) = ∅ :=
  SetPartition.coe_of_eq_empty (incomingEdges_modelSeparatedGraph_w m n) _

@[simp] theorem coe_modelSeparation_v {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((modelSeparation hm hn).atVertex .v :
      Set (Set (Quiver.Total (ModelSeparatedGraph m n)))) =
      {modelRedEdges m n, modelBlueEdges m n} := by rfl

@[simp] theorem card_modelSeparation_v {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nat.card ((modelSeparation hm hn).atVertex .v) = 2 := by
  dsimp only [modelSeparation]; exact SetPartition.card_ofPair _ _ _ _

@[simp] theorem isBipartiteSeparated_modelSeparatedGraph_iff {m n : ℕ} :
    IsBipartiteSeparated (ModelSeparatedGraph m n) ↔ 1 ≤ m ∨ 1 ≤ n := by
  constructor
  · rintro ⟨E00, -, ⟨x, hx⟩, -, -, -, _, hright⟩
    rw [← hright] at hx; obtain ⟨⟨a, b, f⟩, -⟩ := hx; cases a <;> cases b
    · cases f
    · cases f
    · exact f.elim (fun i ↦ Or.inr (Nat.one_le_of_lt i.2)) (fun j ↦ Or.inl (Nat.one_le_of_lt j.2))
    · cases f
  · intro hmn
    have ⟨g₀⟩ : Nonempty (Quiver.Total (ModelSeparatedGraph m n)) :=
      hmn.elim (fun hm ↦ ⟨modelBlueEdge m n ⟨0, hm⟩⟩) (fun hn ↦ ⟨modelRedEdge m n ⟨0, hn⟩⟩)
    refine ⟨{.v}, {.w}, ⟨.v, rfl⟩, ⟨.w, rfl⟩, by simp, by ext x; cases x <;> simp, ?_, ?_⟩
    · ext x; exact ⟨fun ⟨g, hx⟩ ↦ hx ▸ (endpoints_of_total_modelSeparatedGraph g).1,
        fun hx ↦ hx.symm ▸ ⟨g₀, (endpoints_of_total_modelSeparatedGraph g₀).1⟩⟩
    · ext x; exact ⟨fun ⟨g, hx⟩ ↦ hx ▸ (endpoints_of_total_modelSeparatedGraph g).2,
        fun hx ↦ hx.symm ▸ ⟨g₀, (endpoints_of_total_modelSeparatedGraph g₀).2⟩⟩

/-- For $1 \le n$ (in particular whenever $1 \le m \le n$), $E(m, n)$ is bipartite. -/
theorem isBipartiteSeparated_modelSeparatedGraph {m n : ℕ} (hn : 1 ≤ n) :
    IsBipartiteSeparated (ModelSeparatedGraph m n) :=
  isBipartiteSeparated_modelSeparatedGraph_iff.mpr (Or.inr hn)

/-- The five vertices $\{w_1, w_2, w_3, v_1, v_2\}$ of the second separated-graph example. -/
inductive FiveVertexSeparatedGraph : Type
  | /-- Source vertex $w_1$. -/ w₁
  | /-- Source vertex $w_2$. -/ w₂
  | /-- Vertex $w_3$ with five incoming edges in three blocks. -/ w₃
  | /-- Vertex $v_1$ with four incoming edges in two blocks. -/ v₁
  | /-- Vertex $v_2$ with a single red incoming edge from $v_1$. -/ v₂
  deriving DecidableEq

/-- Directed arrows of `FiveVertexSeparatedGraph`, indexed by `(source, range)`. -/
inductive FiveVertexArrow : FiveVertexSeparatedGraph → FiveVertexSeparatedGraph → Type
  | /-- The single red edge $v_2 \to w_3$. -/ w₃Red : FiveVertexArrow .v₂ .w₃
  | /-- The two blue edges $w_2 \to w_3$. -/ w₃Blue (i : Fin 2) : FiveVertexArrow .w₂ .w₃
  | /-- The green edge $v_2 \to w_3$. -/ w₃GreenFromV₂ : FiveVertexArrow .v₂ .w₃
  | /-- The green edge $w_2 \to w_3$. -/ w₃GreenFromW₂ : FiveVertexArrow .w₂ .w₃
  | /-- The single blue edge $w_1 \to v_1$. -/ v₁Blue : FiveVertexArrow .w₁ .v₁
  | /-- The three red edges $w_2 \to v_1$. -/ v₁Red (i : Fin 3) : FiveVertexArrow .w₂ .v₁
  | /-- The single red edge $v_1 \to v_2$. -/ v₂Red : FiveVertexArrow .v₁ .v₂
  deriving DecidableEq

/-- Quiver instance on `FiveVertexSeparatedGraph` induced by `FiveVertexArrow`. -/
instance instQuiverFiveVertexSeparatedGraph : Quiver FiveVertexSeparatedGraph where
  Hom := FiveVertexArrow

@[simp] theorem incomingEdges_fiveVertex_w₁ :
    incomingEdges FiveVertexSeparatedGraph.w₁ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun ⟨_, _, f⟩ h ↦ by
    rw [mem_incomingEdges_iff] at h; dsimp only at h; subst h; nomatch f

@[simp] theorem incomingEdges_fiveVertex_w₂ :
    incomingEdges FiveVertexSeparatedGraph.w₂ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun ⟨_, _, f⟩ h ↦ by
    rw [mem_incomingEdges_iff] at h; dsimp only at h; subst h; nomatch f

/-- Local color index (`0` red, `1` blue, `2` green) of an arrow in `FiveVertexSeparatedGraph`. -/
def fiveVertexColor : ∀ {u v : FiveVertexSeparatedGraph}, FiveVertexArrow u v → Fin 3
  | _, _, .w₃Red | _, _, .v₁Red _ | _, _, .v₂Red => 0
  | _, _, .w₃Blue _ | _, _, .v₁Blue => 1
  | _, _, .w₃GreenFromV₂ | _, _, .w₃GreenFromW₂ => 2

private lemma incomingEdges_fiveVertex_v₂ :
    incomingEdges FiveVertexSeparatedGraph.v₂ = {⟨.v₁, .v₂, FiveVertexArrow.v₂Red⟩} := by
  ext g; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, b, f⟩ := g
    rw [mem_incomingEdges_iff] at h; dsimp only at h; subst h; cases f; rfl
  · rw [Set.mem_singleton_iff] at h; subst h; rfl

/-- The separation $C = C_{w_1} \sqcup C_{w_2} \sqcup C_{w_3} \sqcup C_{v_1} \sqcup C_{v_2}$ on
`FiveVertexSeparatedGraph`. -/
def fiveVertexSeparation : Separation FiveVertexSeparatedGraph where
  atVertex
    | .w₁ | .w₂ | .v₂ => ⊤
    | .w₃ => SetPartition.ofFibers (incomingEdges FiveVertexSeparatedGraph.w₃) fun g ↦
        fiveVertexColor g.hom
    | .v₁ => SetPartition.ofFibers (incomingEdges FiveVertexSeparatedGraph.v₁) fun g ↦
        if fiveVertexColor g.hom = 1 then (0 : Fin 2) else 1

@[simp] theorem coe_fiveVertexSeparation_w₁ :
    (fiveVertexSeparation.atVertex .w₁ : Set (Set (Quiver.Total FiveVertexSeparatedGraph))) = ∅ :=
  SetPartition.coe_of_eq_empty incomingEdges_fiveVertex_w₁ _

@[simp] theorem coe_fiveVertexSeparation_w₂ :
    (fiveVertexSeparation.atVertex .w₂ : Set (Set (Quiver.Total FiveVertexSeparatedGraph))) = ∅ :=
  SetPartition.coe_of_eq_empty incomingEdges_fiveVertex_w₂ _

@[simp] theorem card_fiveVertexSeparation_w₃ :
    Nat.card (fiveVertexSeparation.atVertex .w₃) = 3 := by
  dsimp only [fiveVertexSeparation]
  refine Nat.card_congr (SetPartition.equivOfFibers ?_).symm |>.trans (Nat.card_fin 3)
  intro | 0 => exact ⟨⟨.v₂, .w₃, FiveVertexArrow.w₃Red⟩, rfl, rfl⟩
        | 1 => exact ⟨⟨.w₂, .w₃, FiveVertexArrow.w₃Blue 0⟩, rfl, rfl⟩
        | 2 => exact ⟨⟨.v₂, .w₃, FiveVertexArrow.w₃GreenFromV₂⟩, rfl, rfl⟩

@[simp] theorem card_fiveVertexSeparation_v₁ :
    Nat.card (fiveVertexSeparation.atVertex .v₁) = 2 := by
  dsimp only [fiveVertexSeparation]
  refine Nat.card_congr (SetPartition.equivOfFibers ?_).symm |>.trans (Nat.card_fin 2)
  intro | 0 => exact ⟨⟨.w₁, .v₁, FiveVertexArrow.v₁Blue⟩, rfl, rfl⟩
        | 1 => exact ⟨⟨.w₂, .v₁, FiveVertexArrow.v₁Red 0⟩, rfl, rfl⟩

@[simp] theorem card_fiveVertexSeparation_v₂ :
    Nat.card (fiveVertexSeparation.atVertex .v₂) = 1 :=
  SetPartition.card_of_eq_singleton incomingEdges_fiveVertex_v₂ _

/-- `FiveVertexSeparatedGraph` is not a bipartite separated graph. -/
theorem not_isBipartiteSeparated_fiveVertexSeparatedGraph :
    ¬ IsBipartiteSeparated FiveVertexSeparatedGraph :=
  fun h ↦ h.not_composable ⟨.v₁, .v₂, FiveVertexArrow.v₂Red⟩
    ⟨.w₁, .v₁, FiveVertexArrow.v₁Blue⟩ rfl

end Examples

/-! ### 4. Separated Bratteli graphs -/

/-- A *Bratteli grading* on a quiver `V` (making `(V, D)` a *separated Bratteli graph* for any
separation `D : Separation V`), decomposing vertices and edges into finite, nonempty, pairwise
disjoint levels $F^{0, j}$ and $F^{1, j}$ ($j \ge 0$) with $r(F^{1, j}) = F^{0, j}$ and
$s(F^{1, j}) = F^{0, j + 1}$. -/
@[ext]
structure BratteliGrading (V : Type u) [Quiver.{v} V] : Type (max u v) where
  /-- Vertex set $F^{0, j}$ at level $j \ge 0$. -/
  vertexLevel : ℕ → Set V
  /-- Edge set $F^{1, j}$ at level $j \ge 0$. -/
  edgeLevel : ℕ → Set (Quiver.Total V)
  /-- Each vertex level $F^{0, j}$ is finite. -/
  vertexLevel_finite : ∀ j : ℕ, (vertexLevel j).Finite
  /-- Each vertex level $F^{0, j}$ is nonempty. -/
  vertexLevel_nonempty : ∀ j : ℕ, (vertexLevel j).Nonempty
  /-- Distinct vertex levels are disjoint. -/
  vertexLevel_pairwiseDisjoint : Pairwise (Disjoint on vertexLevel)
  /-- The vertex levels cover the entire vertex set $F^0$. -/
  iUnion_vertexLevel : (⋃ j : ℕ, vertexLevel j) = Set.univ
  /-- Each edge level $F^{1, j}$ is finite. -/
  edgeLevel_finite : ∀ j : ℕ, (edgeLevel j).Finite
  /-- Each edge level $F^{1, j}$ is nonempty. -/
  edgeLevel_nonempty : ∀ j : ℕ, (edgeLevel j).Nonempty
  /-- Distinct edge levels are disjoint. -/
  edgeLevel_pairwiseDisjoint : Pairwise (Disjoint on edgeLevel)
  /-- The edge levels cover the entire edge set $F^1$. -/
  iUnion_edgeLevel : (⋃ j : ℕ, edgeLevel j) = Set.univ
  /-- $r(F^{1, j}) = F^{0, j}$ for all $j \ge 0$. -/
  range_edgeLevel : ∀ j : ℕ, Quiver.Total.right '' edgeLevel j = vertexLevel j
  /-- $s(F^{1, j}) = F^{0, j + 1}$ for all $j \ge 0$. -/
  source_edgeLevel : ∀ j : ℕ, Quiver.Total.left '' edgeLevel j = vertexLevel (j + 1)

namespace BratteliGrading

variable {V : Type u} [Quiver.{v} V]

/-- Every vertex `v : V` belongs to a unique vertex level $F^{0, j}$. -/
theorem existsUnique_vertexLevel (G : BratteliGrading V) (v : V) :
    ∃! j : ℕ, v ∈ G.vertexLevel j := by
  have hv : v ∈ ⋃ j : ℕ, G.vertexLevel j := G.iUnion_vertexLevel.symm ▸ Set.mem_univ v
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
  exact ⟨j, hj, fun _ hi ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (G.vertexLevel_pairwiseDisjoint hne) hi hj⟩

/-- The unique level $j \ge 0$ such that $v \in F^{0, j}$. -/
noncomputable def level (G : BratteliGrading V) (v : V) : ℕ :=
  (G.existsUnique_vertexLevel v).choose

theorem level_def (G : BratteliGrading V) (v : V) :
    G.level v = (G.existsUnique_vertexLevel v).choose := by rfl

/-- Every vertex `v` belongs to `G.vertexLevel (G.level v)`. -/
theorem mem_vertexLevel_level (G : BratteliGrading V) (v : V) :
    v ∈ G.vertexLevel (G.level v) := (G.existsUnique_vertexLevel v).choose_spec.1

/-- If `v ∈ G.vertexLevel j`, then `G.level v = j`. -/
theorem level_eq_of_mem_vertexLevel (G : BratteliGrading V) {v : V} {j : ℕ}
    (hv : v ∈ G.vertexLevel j) : G.level v = j :=
  ((G.existsUnique_vertexLevel v).choose_spec.2 j hv).symm

@[simp, grind =] theorem mem_vertexLevel_iff (G : BratteliGrading V) {v : V} {j : ℕ} :
    v ∈ G.vertexLevel j ↔ G.level v = j :=
  ⟨G.level_eq_of_mem_vertexLevel, fun h ↦ h ▸ G.mem_vertexLevel_level v⟩

/-- Any quiver admitting a `BratteliGrading` has infinitely many vertices. -/
theorem infinite_vertices (G : BratteliGrading V) : Infinite V := by
  refine Infinite.of_injective (fun j : ℕ ↦ (G.vertexLevel_nonempty j).some) fun i j hij ↦ ?_
  have hi := G.level_eq_of_mem_vertexLevel (G.vertexLevel_nonempty i).some_mem
  have hj := G.level_eq_of_mem_vertexLevel (G.vertexLevel_nonempty j).some_mem
  exact hi.symm.trans ((congrArg G.level hij).trans hj)

/-- Any quiver admitting a `BratteliGrading` has infinitely many edges. -/
theorem infinite_edges (G : BratteliGrading V) : Infinite (Quiver.Total V) := by
  let f : ℕ → Quiver.Total V := fun k ↦ (G.edgeLevel_nonempty k).some
  refine Infinite.of_injective f fun i j (hij : f i = f j) ↦ by_contra fun hne ↦ ?_
  have hi : f i ∈ G.edgeLevel i := (G.edgeLevel_nonempty i).some_mem
  have hj : f i ∈ G.edgeLevel j := hij.symm ▸ (G.edgeLevel_nonempty j).some_mem
  exact Set.disjoint_left.mp (G.edgeLevel_pairwiseDisjoint hne) hi hj

private lemma level_endpoints_of_mem_edgeLevel (G : BratteliGrading V) {g : Quiver.Total V} {j : ℕ}
    (hg : g ∈ G.edgeLevel j) : G.level g.right = j ∧ G.level g.left = j + 1 :=
  ⟨G.level_eq_of_mem_vertexLevel (G.range_edgeLevel j ▸ ⟨g, hg, rfl⟩),
    G.level_eq_of_mem_vertexLevel (G.source_edgeLevel j ▸ ⟨g, hg, rfl⟩)⟩

@[simp, grind =] theorem level_left (G : BratteliGrading V) (g : Quiver.Total V) :
    G.level g.left = G.level g.right + 1 := by
  have hg : g ∈ ⋃ j : ℕ, G.edgeLevel j := G.iUnion_edgeLevel.symm ▸ Set.mem_univ g
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hg
  obtain ⟨hr, hs⟩ := G.level_endpoints_of_mem_edgeLevel hj; rw [hs, hr]

/-- For every arrow `e : w ⟶ v`, `G.level w = G.level v + 1`. -/
theorem level_hom (G : BratteliGrading V) {w v : V} (e : w ⟶ v) : G.level w = G.level v + 1 :=
  G.level_left ⟨w, v, e⟩

@[simp, grind =] theorem mem_edgeLevel_iff (G : BratteliGrading V) {g : Quiver.Total V} {j : ℕ} :
    g ∈ G.edgeLevel j ↔ G.level g.right = j := by
  refine ⟨fun hg ↦ (G.level_endpoints_of_mem_edgeLevel hg).1, fun hr ↦ ?_⟩
  have hg : g ∈ ⋃ k : ℕ, G.edgeLevel k := G.iUnion_edgeLevel.symm ▸ Set.mem_univ g
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hg
  exact ((G.level_endpoints_of_mem_edgeLevel hk).1.symm.trans hr) ▸ hk

/-- Along any finite path `p : Quiver.Path w v`, `G.level v + p.length = G.level w`. -/
theorem level_add_length_path (G : BratteliGrading V) {w v : V} (p : Quiver.Path w v) :
    G.level v + p.length = G.level w := by
  induction p with
  | nil => simp
  | cons q e ih =>
    rw [Quiver.Path.length_cons, ← Nat.add_assoc, Nat.add_right_comm, ← G.level_hom e, ih]

/-- Along any `μ : TauCeti.Quiver.TotalPath V`, `G.level μ.2.1 + μ.2.2.length = G.level μ.1`. -/
theorem level_add_length_totalPath (G : BratteliGrading V) (μ : TauCeti.Quiver.TotalPath V) :
    G.level μ.2.1 + μ.2.2.length = G.level μ.1 := G.level_add_length_path μ.2.2

/-- If $w \leadsto v$ (`Quiver.Reachable w v`), then $\mathrm{level}(v) \le \mathrm{level}(w)$. -/
theorem level_le_of_reachable (G : BratteliGrading V) {w v : V} (h : Quiver.Reachable w v) :
    G.level v ≤ G.level w := by
  obtain ⟨p⟩ := h; have hp := G.level_add_length_path p; omega

/-- If $w \leadsto v$ and $v, w$ lie at the same level, then $w = v$. -/
theorem eq_of_reachable_of_level_eq (G : BratteliGrading V) {w v : V} (h : Quiver.Reachable w v)
    (hl : G.level v = G.level w) : w = v := by
  obtain ⟨p⟩ := h; have hp := G.level_add_length_path p; exact p.eq_of_length_zero (by omega)

/-- Directed reachability on a separated Bratteli graph is antisymmetric. -/
theorem eq_of_reachable_of_reachable (G : BratteliGrading V) {w v : V} (hwv : Quiver.Reachable w v)
    (hvw : Quiver.Reachable v w) : w = v :=
  G.eq_of_reachable_of_level_eq hwv
    (Nat.le_antisymm (G.level_le_of_reachable hwv) (G.level_le_of_reachable hvw))

@[simp, grind =] theorem level_infPath_edge_right (G : BratteliGrading V) (γ : InfPath V) (i : ℕ) :
    G.level (γ.edge i).right = G.level γ.range + i := by
  induction i with
  | zero => simp [InfPath.range_def]
  | succ i ih => rw [← γ.source_eq_range i, G.level_left, ih, Nat.add_assoc]

/-- Along an infinite path `γ`, the source of the `i`-th edge lies at level
`G.level γ.range + i + 1`. -/
@[grind =] theorem level_infPath_edge_left (G : BratteliGrading V) (γ : InfPath V) (i : ℕ) :
    G.level (γ.edge i).left = G.level γ.range + i + 1 := by
  rw [G.level_left, G.level_infPath_edge_right]

/-- Vertex carrier `{ v : V // v ∈ G.vertexLevel j ∪ G.vertexLevel (j + 1) }` of the level-`j`
slice subgraph $(F^{0, j} \sqcup F^{0, j + 1}, F^{1, j}, r, s)$. -/
@[expose] def LevelSlice (G : BratteliGrading V) (j : ℕ) : Type u :=
  { v : V // v ∈ G.vertexLevel j ∪ G.vertexLevel (j + 1) }

/-- Quiver structure on `G.LevelSlice j` whose arrows are the edges in `G.edgeLevel j`. -/
instance instQuiverLevelSlice (G : BratteliGrading V) (j : ℕ) : Quiver (G.LevelSlice j) where
  Hom u w := { f : u.1 ⟶ w.1 // (⟨u.1, w.1, f⟩ : Quiver.Total V) ∈ G.edgeLevel j }

/-- Canonical bijection between bundled edges of `G.LevelSlice j` and `G.edgeLevel j`. -/
def levelSliceTotalEquiv (G : BratteliGrading V) (j : ℕ) :
    Quiver.Total (G.LevelSlice j) ≃ G.edgeLevel j where
  toFun g := ⟨⟨g.left.1, g.right.1, g.hom.1⟩, g.hom.2⟩
  invFun e :=
    ⟨⟨e.1.left, Or.inr (G.source_edgeLevel j ▸ ⟨e.1, e.2, rfl⟩)⟩,
      ⟨e.1.right, Or.inl (G.range_edgeLevel j ▸ ⟨e.1, e.2, rfl⟩)⟩, ⟨e.1.hom, e.2⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl

@[simp] theorem levelSliceTotalEquiv_apply_coe (G : BratteliGrading V) (j : ℕ)
    (g : Quiver.Total (G.LevelSlice j)) :
    ((G.levelSliceTotalEquiv j g : G.edgeLevel j) : Quiver.Total V) =
      ⟨g.left.1, g.right.1, g.hom.1⟩ := by rfl

/-- Every level slice $(F^{0, j} \sqcup F^{0, j + 1}, F^{1, j}, r, s)$ of a Bratteli grading is a
bipartite separated graph. -/
theorem isBipartiteSeparated_levelSlice (G : BratteliGrading V) (j : ℕ) :
    IsBipartiteSeparated (G.LevelSlice j) := by
  let E00 : Set (G.LevelSlice j) := {x | x.1 ∈ G.vertexLevel j}
  let E01 : Set (G.LevelSlice j) := {x | x.1 ∈ G.vertexLevel (j + 1)}
  obtain ⟨v₀, hv₀⟩ := G.vertexLevel_nonempty j; obtain ⟨w₀, hw₀⟩ := G.vertexLevel_nonempty (j + 1)
  refine ⟨E00, E01, ⟨⟨v₀, Or.inl hv₀⟩, hv₀⟩, ⟨⟨w₀, Or.inr hw₀⟩, hw₀⟩, ?_,
    Set.eq_univ_iff_forall.mpr fun x ↦ x.2, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun x hx₀ hx₁ ↦ ?_
    have h₀ := G.level_eq_of_mem_vertexLevel hx₀
    have h₁ := G.level_eq_of_mem_vertexLevel hx₁; omega
  · ext x; refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨g, rfl⟩
      exact (G.source_edgeLevel j).subset ⟨⟨g.left.1, g.right.1, g.hom.1⟩, g.hom.2, rfl⟩
    · obtain ⟨e, he, hleft⟩ : x.1 ∈ Quiver.Total.left '' G.edgeLevel j :=
        (G.source_edgeLevel j).symm ▸ hx
      exact ⟨(G.levelSliceTotalEquiv j).symm ⟨e, he⟩, Subtype.ext hleft⟩
  · ext y; refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨g, rfl⟩
      exact (G.range_edgeLevel j).subset ⟨⟨g.left.1, g.right.1, g.hom.1⟩, g.hom.2, rfl⟩
    · obtain ⟨e, he, hright⟩ : y.1 ∈ Quiver.Total.right '' G.edgeLevel j :=
        (G.range_edgeLevel j).symm ▸ hy
      exact ⟨(G.levelSliceTotalEquiv j).symm ⟨e, he⟩, Subtype.ext hright⟩

end BratteliGrading

section TelescopedTwoColorWitness

/-- Infinite vertex carrier of a two-colored separated Bratteli telescope stacking $E(1, 1)$. -/
structure TelescopedTwoColorGraph : Type where
  /-- Level index $j \ge 0$ of the vertex. -/
  lvl : ℕ
  deriving DecidableEq

/-- Quiver on `TelescopedTwoColorGraph` with blue (`false`) and red (`true`) edges from `j + 1`
to `j`. -/
instance instQuiverTelescopedTwoColorGraph : Quiver TelescopedTwoColorGraph where
  Hom u v := Bool × PLift (u.lvl = v.lvl + 1)

/-- Canonical `BratteliGrading` on `TelescopedTwoColorGraph`. -/
def telescopedTwoColorGrading : BratteliGrading TelescopedTwoColorGraph where
  vertexLevel j := {(⟨j⟩ : TelescopedTwoColorGraph)}
  edgeLevel j := {g | g.right = ⟨j⟩}
  vertexLevel_finite j := Set.finite_singleton (⟨j⟩ : TelescopedTwoColorGraph)
  vertexLevel_nonempty j := ⟨⟨j⟩, rfl⟩
  vertexLevel_pairwiseDisjoint _ _ hne := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne (TelescopedTwoColorGraph.mk.inj (h₁.symm.trans h₂))
  iUnion_vertexLevel := Set.eq_univ_iff_forall.mpr fun ⟨j⟩ ↦ Set.mem_iUnion.mpr ⟨j, rfl⟩
  edgeLevel_finite j := by
    refine (Set.Finite.insert ⟨⟨j + 1⟩, ⟨j⟩, (true, ⟨rfl⟩)⟩
      (Set.finite_singleton ⟨⟨j + 1⟩, ⟨j⟩, (false, ⟨rfl⟩)⟩)).subset ?_
    rintro ⟨⟨u⟩, ⟨v⟩, ⟨b, ⟨huv⟩⟩⟩ (hg : (⟨v⟩ : TelescopedTwoColorGraph) = ⟨j⟩)
    cases hg; dsimp only at huv; cases huv; cases b <;> simp
  edgeLevel_nonempty j := ⟨⟨⟨j + 1⟩, ⟨j⟩, (false, ⟨rfl⟩)⟩, rfl⟩
  edgeLevel_pairwiseDisjoint _ _ hne := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne (TelescopedTwoColorGraph.mk.inj (h₁.symm.trans h₂))
  iUnion_edgeLevel := Set.eq_univ_iff_forall.mpr fun g ↦ Set.mem_iUnion.mpr ⟨g.right.lvl, rfl⟩
  range_edgeLevel j := by
    ext x; refine ⟨fun ⟨_, hg, hr⟩ ↦ hr.symm.trans hg, ?_⟩
    rintro rfl; exact ⟨⟨⟨j + 1⟩, ⟨j⟩, (false, ⟨rfl⟩)⟩, rfl, rfl⟩
  source_edgeLevel j := by
    ext ⟨u⟩; refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨w⟩, ⟨v⟩, ⟨_, ⟨huv⟩⟩⟩, hg, hleft⟩
      cases hg; cases hleft; dsimp only at huv; exact congrArg TelescopedTwoColorGraph.mk huv
    · intro hu; cases hu; exact ⟨⟨⟨j + 1⟩, ⟨j⟩, (false, ⟨rfl⟩)⟩, rfl, rfl⟩

/-- Two-color separation on `TelescopedTwoColorGraph`. -/
def telescopedTwoColorSeparation : Separation TelescopedTwoColorGraph where
  atVertex := fun ⟨j⟩ ↦ SetPartition.ofPair
    (B := {⟨⟨j + 1⟩, ⟨j⟩, (false, ⟨rfl⟩)⟩}) (R := {⟨⟨j + 1⟩, ⟨j⟩, (true, ⟨rfl⟩)⟩})
    ⟨_, rfl⟩ ⟨_, rfl⟩ (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by cases h₁.symm.trans h₂)
    (by
      ext ⟨⟨u⟩, ⟨v⟩, ⟨b, ⟨huv⟩⟩⟩; refine ⟨by rintro (h | h) <;> cases h <;> rfl, fun h ↦ ?_⟩
      rw [mem_incomingEdges_iff] at h; cases h; dsimp only at huv; cases huv; cases b <;> simp)

end TelescopedTwoColorWitness

end Papers.arxiv_2603_14540
