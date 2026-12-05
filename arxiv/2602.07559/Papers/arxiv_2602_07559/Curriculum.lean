module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaleem Ullah Qasim, Jiashu Zhang, Hao Li,
   Muhammad Kafeel Shaheen, "VERIFY-RL: Verifiable Recursive Decomposition for Reinforcement
   Learning in Mathematical Reasoning", arXiv:2602.07559 (v1), https://arxiv.org/abs/2602.07559.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07559.DecompositionTree
public import PaperLib.Combinatorics.Digraph.Acyclic

/-!
# Prerequisite Dependency Digraphs and Topological Curriculum Construction

This module formalizes the dependency digraph of verified decompositions, its directed acyclicity
and topological linear-order extensions via `PaperLib.Combinatorics.Digraph.Acyclic`, and the
`BuildCurriculum` algorithm (`fig:algorithms`, right; `sec:training`) for `arXiv:2602.07559v1`
(`VerifyRL.tex`).

## Main declarations

- `decompDigraph`, `prereqDigraph`: the parent-to-child verified decomposition digraph on `Expr`
  and its converse child-to-parent prerequisite digraph (`Digraph.reverse`).
- `decompDigraph_isAcyclic`, `prereqDigraph_isAcyclic`, `prereqDigraph_exists_linearOrder`,
  `prereqDigraph_finite_exists_equiv_fin`: directed acyclicity and universal/finite topological
  orderings established via `PaperLib.Combinatorics.Digraph.Acyclic`.
- `collectCurriculumVertices`, `topoSortByDepth`, `buildCurriculum`: recursive decomposition tree
  union and ascending-depth topological sort (`D_1 ≺ D_2 ≺ ... ≺ D_5`).
- `mem_buildCurriculum_iff`, `buildCurriculum_nodup`, `buildCurriculum_pairwise_depth_le`,
  `buildCurriculum_prerequisite_order`, `buildCurriculum_inDifficultyLevels`: completeness,
  duplicate-freeness, prerequisite ordering, and difficulty-level containment of `buildCurriculum`.
- `buildCurriculum_exprSinCosTanXSq`: concrete curriculum witness `[x^2, tan(x^2), cos(tan(x^2)),
  sin(cos(tan(x^2)))]` (`D_1 → D_2 → D_3 → D_4`).

## Source correspondence

- Figure 2 (`fig:algorithms`, right `BuildCurriculum`): `collectCurriculumVertices`,
  `topoSortByDepth`, `buildCurriculum`.
- Section 3.4.1 (`sec:training`, Equation `C = TopoSort(⋃_{p ∈ P_target} V(T(p)))`):
  `decompDigraph`, `prereqDigraph`, `prereqDigraph_isAcyclic`, `buildCurriculum_pairwise_depth_le`,
  `buildCurriculum_prerequisite_order`, `buildCurriculum_inDifficultyLevels`.
-/

@[expose] public section

namespace Papers.arxiv_2602_07559

/-! ## Verified Decomposition and Prerequisite Digraphs -/

/-- Parent-to-child verified decomposition digraph on `Expr`, with directed arcs `p → c` whenever
`verifyPair p c` holds (`c.depth < p.depth`, solution containment, and calculus rule relation). -/
def decompDigraph : Digraph Expr where
  Adj p c := verifyPair p c

/-- Adjacency in `decompDigraph` unfolds to `verifyPair p c`. -/
@[simp] theorem decompDigraph_adj (p c : Expr) :
    decompDigraph.Adj p c ↔ verifyPair p c :=
  Iff.rfl

/-- Child-to-parent prerequisite digraph `decompDigraph.reverse`, with directed arcs `c → p`
whenever subproblem `c` is a verified prerequisite of parent problem `p`. -/
def prereqDigraph : Digraph Expr :=
  decompDigraph.reverse

/-- Adjacency in `prereqDigraph` holds iff `verifyPair p c` holds. -/
@[simp] theorem prereqDigraph_adj (c p : Expr) :
    prereqDigraph.Adj c p ↔ verifyPair p c :=
  Iff.rfl

/-- Positive-length reachability in `decompDigraph` strictly decreases nesting depth. -/
theorem depth_lt_of_transGen_decompDigraph {p c : Expr}
    (h : Relation.TransGen decompDigraph.Adj p c) : c.depth < p.depth := by
  induction h with
  | single hadj => exact hadj.1
  | tail _ hadj ih => exact Nat.lt_trans hadj.1 ih

/-- Positive-length reachability in `prereqDigraph` strictly increases nesting depth. -/
theorem depth_lt_of_transGen_prereqDigraph {c p : Expr}
    (h : Relation.TransGen prereqDigraph.Adj c p) : c.depth < p.depth := by
  induction h with
  | single hadj => exact hadj.1
  | tail _ hadj ih => exact Nat.lt_trans ih hadj.1

/-- `decompDigraph` is directed acyclic (`Digraph.IsAcyclic`). -/
theorem decompDigraph_isAcyclic : decompDigraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro v hv
  exact Nat.lt_irrefl v.depth (depth_lt_of_transGen_decompDigraph hv)

/-- `prereqDigraph` is directed acyclic (`Digraph.IsAcyclic`) by arc reversal from
`decompDigraph_isAcyclic`. -/
theorem prereqDigraph_isAcyclic : prereqDigraph.IsAcyclic :=
  decompDigraph_isAcyclic.reverse

/-- Existence of a global topological linear order on `Expr` extending `prereqDigraph`, obtained
from `Digraph.isAcyclic_iff_exists_linearOrder`. -/
theorem prereqDigraph_exists_linearOrder :
    ∃ r : LinearOrder Expr, ∀ u v : Expr, prereqDigraph.Adj u v → r.lt u v :=
  Digraph.isAcyclic_iff_exists_linearOrder.mp prereqDigraph_isAcyclic

/-- Any finite subproblem family `ι : V → Expr` admits a bijective topological numbering into
`Fin (Fintype.card V)` respecting all verified prerequisite edges, obtained from
`Digraph.isAcyclic_iff_exists_equiv_fin`. -/
theorem prereqDigraph_finite_exists_equiv_fin {V : Type*} [Fintype V] (ι : V → Expr) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ u v : V, prereqDigraph.Adj (ι u) (ι v) → e u < e v := by
  let D : Digraph V := { Adj := fun u v ↦ prereqDigraph.Adj (ι u) (ι v) }
  have hacyc : D.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    intro v hv
    have hlift : ∀ {a b : V}, Relation.TransGen D.Adj a b →
        Relation.TransGen prereqDigraph.Adj (ι a) (ι b) := by
      intro a b hab
      induction hab with
      | single h => exact .single h
      | tail _ h ih => exact .tail ih h
    exact prereqDigraph_isAcyclic (ι v) (hlift hv)
  exact Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc

/-! ## Constructive Curriculum Builder (Figure 2, Right & Section 3.4.1) -/

/-- Collect all distinct problem expressions appearing in the recursive decomposition trees of a
target problem list `targets`. -/
noncomputable def collectCurriculumVertices (targets : List Expr) : List Expr :=
  @List.dedup Expr (Classical.decEq Expr)
    (targets.flatMap fun p ↦ (buildDecompTree p).vertices)

/-- Membership in `collectCurriculumVertices targets` holds iff the expression appears in the
decomposition tree of at least one target problem. -/
theorem mem_collectCurriculumVertices_iff (targets : List Expr) (x : Expr) :
    x ∈ collectCurriculumVertices targets ↔
      ∃ p ∈ targets, x ∈ (buildDecompTree p).vertices := by
  unfold collectCurriculumVertices
  rw [@List.mem_dedup Expr (Classical.decEq Expr), List.mem_flatMap]

/-- `collectCurriculumVertices targets` contains no duplicate expressions. -/
theorem nodup_collectCurriculumVertices (targets : List Expr) :
    (collectCurriculumVertices targets).Nodup := by
  unfold collectCurriculumVertices
  exact @List.nodup_dedup Expr (Classical.decEq Expr) _

/-- Insert an expression into a list while preserving non-decreasing `Expr.depth`. -/
def insertByDepth (x : Expr) : List Expr → List Expr
  | [] => [x]
  | y :: ys => if x.depth ≤ y.depth then x :: y :: ys else y :: insertByDepth x ys

/-- Topologically sort a list of expressions by ascending nesting depth `a.depth ≤ b.depth`
(`D_1 ≺ D_2 ≺ ... ≺ D_5`). -/
def topoSortByDepth : List Expr → List Expr
  | [] => []
  | x :: xs => insertByDepth x (topoSortByDepth xs)

private theorem insertByDepth_perm (x : Expr) (ys : List Expr) :
    (insertByDepth x ys).Perm (x :: ys) := by
  induction ys with
  | nil => simp [insertByDepth]
  | cons y ys ih =>
      simp only [insertByDepth]
      split_ifs
      · exact List.Perm.refl _
      · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

/-- `topoSortByDepth xs` is a permutation of `xs`. -/
theorem topoSortByDepth_perm (xs : List Expr) : (topoSortByDepth xs).Perm xs := by
  induction xs with
  | nil => simp [topoSortByDepth]
  | cons x xs ih =>
      simp only [topoSortByDepth]
      exact (insertByDepth_perm x _).trans (List.Perm.cons x ih)

private theorem pairwise_insertByDepth (x : Expr) {ys : List Expr}
    (hpw : ys.Pairwise (fun a b ↦ a.depth ≤ b.depth)) :
    (insertByDepth x ys).Pairwise (fun a b ↦ a.depth ≤ b.depth) := by
  induction ys with
  | nil => simp [insertByDepth]
  | cons y ys ih =>
      simp only [insertByDepth]
      rw [List.pairwise_cons] at hpw
      split_ifs with hle
      · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hpw.1, hpw.2⟩⟩
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hmem
        · exact hle
        · exact Nat.le_trans hle (hpw.1 z hmem)
      · refine List.pairwise_cons.mpr ⟨?_, ih hpw.2⟩
        intro z hz
        rw [(insertByDepth_perm x ys).mem_iff, List.mem_cons] at hz
        rcases hz with rfl | hmem
        · omega
        · exact hpw.1 z hmem

/-- `topoSortByDepth xs` is pairwise non-decreasing in nesting depth. -/
theorem topoSortByDepth_pairwise_depth_le (xs : List Expr) :
    (topoSortByDepth xs).Pairwise (fun a b ↦ a.depth ≤ b.depth) := by
  induction xs with
  | nil => simp [topoSortByDepth]
  | cons x xs ih =>
      simp only [topoSortByDepth]
      exact pairwise_insertByDepth x ih

/-- Construct the verified curriculum `C = TopoSort(⋃_{p ∈ targets} V(T(p)))` ordered from easiest
base cases to hardest target problems. -/
noncomputable def buildCurriculum (targets : List Expr) : List Expr :=
  topoSortByDepth (collectCurriculumVertices targets)

/-- `buildCurriculum targets` is a permutation of `collectCurriculumVertices targets`. -/
theorem buildCurriculum_perm (targets : List Expr) :
    (buildCurriculum targets).Perm (collectCurriculumVertices targets) :=
  topoSortByDepth_perm _

/-- Completeness of `buildCurriculum`: an expression belongs to `buildCurriculum targets` iff it
appears in the recursive decomposition tree of some target problem. -/
theorem mem_buildCurriculum_iff (targets : List Expr) (x : Expr) :
    x ∈ buildCurriculum targets ↔
      ∃ p ∈ targets, x ∈ (buildDecompTree p).vertices := by
  rw [(buildCurriculum_perm targets).mem_iff, mem_collectCurriculumVertices_iff]

/-- Every target problem belongs to `buildCurriculum targets`. -/
theorem mem_buildCurriculum_of_mem_targets {targets : List Expr} {p : Expr} (hp : p ∈ targets) :
    p ∈ buildCurriculum targets := by
  rw [mem_buildCurriculum_iff]
  refine ⟨p, hp, ?_⟩
  simpa [root_buildDecompTree] using (buildDecompTree p).root_mem_vertices

/-- `buildCurriculum targets` contains no duplicate problems. -/
theorem buildCurriculum_nodup (targets : List Expr) :
    (buildCurriculum targets).Nodup :=
  (buildCurriculum_perm targets).nodup_iff.mpr (nodup_collectCurriculumVertices targets)

/-- `buildCurriculum targets` is ordered by ascending nesting depth (`D_1 ≺ D_2 ≺ ... ≺ D_5`). -/
theorem buildCurriculum_pairwise_depth_le (targets : List Expr) :
    (buildCurriculum targets).Pairwise (fun a b ↦ a.depth ≤ b.depth) :=
  topoSortByDepth_pairwise_depth_le _

/-- Every verified decomposition tree edge `(u, v, r)` inside any target's tree induces a
prerequisite arc `prereqDigraph.Adj v u`. -/
theorem prereqDigraph_adj_of_mem_buildDecompTree_edges {q u v : Expr} {r : DecompRule}
    (hedge : (u, v, r) ∈ (buildDecompTree q).edges) :
    prereqDigraph.Adj v u := by
  have hprops := (buildDecompTree_isValid q).edge_props hedge
  exact verifyPair_iff_exists_isVerifiableEdge u v |>.mpr ⟨r, hprops.1, hprops.2⟩

/-- **Prerequisite Ordering Guarantee**: for any two curriculum problems `c` and `p` such that
`c` reaches `p` in `prereqDigraph` (in particular, whenever `c` is a direct or transitive
verified subproblem of `p`), `c` appears strictly before `p` in `buildCurriculum targets`. -/
theorem buildCurriculum_prerequisite_order {targets : List Expr} {c p : Expr}
    (hc : c ∈ buildCurriculum targets) (hp : p ∈ buildCurriculum targets)
    (hreach : Relation.TransGen prereqDigraph.Adj c p) :
    ∃ l₁ l₂ l₃ : List Expr, buildCurriculum targets = l₁ ++ c :: l₂ ++ p :: l₃ := by
  have hlt : c.depth < p.depth := depth_lt_of_transGen_prereqDigraph hreach
  have hne : c ≠ p := fun heq ↦ Nat.lt_irrefl c.depth (heq ▸ hlt)
  have hpw := buildCurriculum_pairwise_depth_le targets
  obtain ⟨l₁, l₂', heq⟩ := List.append_of_mem hc
  rw [heq] at hpw hp
  rw [List.pairwise_append] at hpw
  simp only [List.mem_append, List.mem_cons] at hp
  rcases hp with hpl₁ | rfl | hpl₂
  · have hle := hpw.2.2 p hpl₁ c (List.mem_cons_self ..)
    omega
  · exact (hne rfl).elim
  · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hpl₂
    exact ⟨l₁, l₂, l₃, by simpa using heq⟩

/-- **Difficulty-Level Containment**: if every target problem lies in `{D_1, ..., D_5}` (for
instance, `P_target ⊆ D_4 ∪ D_5`), then every problem in `buildCurriculum targets` has depth
at most `5`. -/
theorem buildCurriculum_depth_le_of_targets {targets : List Expr} {k : ℕ}
    (htargets : ∀ p ∈ targets, p.depth ≤ k) {x : Expr} (hx : x ∈ buildCurriculum targets) :
    x.depth ≤ k := by
  rw [mem_buildCurriculum_iff] at hx
  obtain ⟨p, hp, hxv⟩ := hx
  have hle := (buildDecompTree_isValid p).depth_le_root hxv
  rw [root_buildDecompTree] at hle
  exact Nat.le_trans hle (htargets p hp)

/-- If every target problem belongs to `D_4 ∪ D_5`, then every problem in `buildCurriculum targets`
has nesting depth in `{1, 2, 3, 4, 5}` (so `inDifficultyLevels x` holds whenever `1 ≤ x.depth`). -/
theorem buildCurriculum_inDifficultyLevels {targets : List Expr}
    (htargets : ∀ p ∈ targets, p ∈ difficultyPartition 4 ∨ p ∈ difficultyPartition 5)
    {x : Expr} (hx : x ∈ buildCurriculum targets) (hxpos : 1 ≤ x.depth) :
    inDifficultyLevels x := by
  have hle5 : x.depth ≤ 5 := by
    refine buildCurriculum_depth_le_of_targets (fun p hp ↦ ?_) hx
    rcases htargets p hp with h4 | h5
    · rw [mem_difficultyPartition] at h4; omega
    · rw [mem_difficultyPartition] at h5; omega
  rw [inDifficultyLevels_iff]
  omega

/-! ## Concrete Curriculum Witness -/

/-- Table 2 curriculum witness: running `buildCurriculum` on `[sin(cos(tan(x^2)))]` (`D_4`)
produces the prerequisite-ordered sequence `[x^2, tan(x^2), cos(tan(x^2)), sin(cos(tan(x^2)))]`
spanning `D_1 → D_2 → D_3 → D_4`. -/
theorem buildCurriculum_exprSinCosTanXSq :
    buildCurriculum [exprSinCosTanXSq] =
      [exprXSq, exprTanXSq, exprCosTanXSq, exprSinCosTanXSq] := by
  have hverts := buildDecompTree_exprSinCosTanXSq_props.2.2
  have hcol : collectCurriculumVertices [exprSinCosTanXSq] =
      [exprSinCosTanXSq, exprCosTanXSq, exprTanXSq, exprXSq] := by
    unfold collectCurriculumVertices
    rw [List.flatMap_singleton, hverts]
    have hnodup : [exprSinCosTanXSq, exprCosTanXSq, exprTanXSq, exprXSq].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false⟩
      · intro h; have := congrArg Expr.depth h; simp at this
      · intro h; have := congrArg Expr.depth h; simp at this
      · intro h; have := congrArg Expr.depth h; simp at this
      · intro h; have := congrArg Expr.depth h; simp at this
      · intro h; have := congrArg Expr.depth h; simp at this
      · intro h; have := congrArg Expr.depth h; simp at this
    exact @List.Nodup.dedup Expr (Classical.decEq Expr) _ hnodup
  unfold buildCurriculum
  rw [hcol]
  simp [topoSortByDepth, insertByDepth]

end Papers.arxiv_2602_07559
