module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A capacitary
   approach to Lyapunov-type inequalities for elliptic problems on weighted graphs",
   arXiv:2607.08405, https://arxiv.org/abs/2607.08405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure

/-!
# Concrete Regular Trees, Layer Combinatorics, and Geodesic Path Multiplicity

Canonical concrete $q$-regular trees $\mathbb{T}_q$ ($q \ge 3$) together with rooted level
cardinalities, oriented layer-edge sets, and the geodesic path-edge multiplicity identity on
arbitrary locally finite $q$-regular trees (`arXiv:2607.08405`), proved under standard Lean
axioms.

## Main declarations

- **Canonical concrete $q$-regular tree**: `regularTreeDeg`, `RegularTreeVertex`,
  `regularTreeGraph`, `instLocallyFiniteRegularTreeGraph`, `isTree_regularTreeGraph`,
  `infinite_regularTreeVertex`, `isRegularOfDegree_regularTreeGraph`.
- **General regular-tree layer combinatorics and path multiplicity**:
  `card_childrenFinset_tree_root`, `card_childrenFinset_tree_ne`,
  `infinite_of_isRegularOfDegree_tree`, `card_levelFinset_tree_zero`,
  `card_levelFinset_tree_succ`, `treeLayerEdges`, `mem_treeLayerEdges_iff`,
  `card_treeLayerEdges`, `pathVert`, `pathVert_zero`, `pathVert_dist`,
  `sum_levelFinset_path_abs_sub`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.08405`):
- Section 3.4: `regularTreeDeg`, `RegularTreeVertex`, `regularTreeGraph`,
  `instLocallyFiniteRegularTreeGraph`, `isTree_regularTreeGraph`, `infinite_regularTreeVertex`,
  `isRegularOfDegree_regularTreeGraph`.
- Section 5.4: `card_childrenFinset_tree_root`, `card_childrenFinset_tree_ne`,
  `infinite_of_isRegularOfDegree_tree`, `card_levelFinset_tree_zero`,
  `card_levelFinset_tree_succ`, `treeLayerEdges`, `card_treeLayerEdges`, `pathVert`,
  `sum_levelFinset_path_abs_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_08405

/-! ### Canonical Concrete $q$-Regular Tree -/

section ConcreteRegularTree

/-- Level-dependent child count `regularTreeDeg q n` for the canonical $q$-regular tree: `q` at
the root (`n = 0`) and `q - 1` at all positive depths (`n ≥ 1`). -/
def regularTreeDeg (q : ℕ) (n : ℕ) : ℕ :=
  if n = 0 then q else q - 1

lemma regularTreeDeg_def (q n : ℕ) :
    regularTreeDeg q n = if n = 0 then q else q - 1 := by rfl

@[simp]
lemma regularTreeDeg_zero (q : ℕ) : regularTreeDeg q 0 = q := by rfl

@[simp]
lemma regularTreeDeg_succ (q n : ℕ) : regularTreeDeg q (n + 1) = q - 1 := by rfl

/-- Vertex type of the canonical $q$-regular tree $\mathbb{T}_q$, realized as finite sequences of
child indices in `SimpleGraph.SphericallySymmetricVertex (regularTreeDeg q)`. -/
abbrev RegularTreeVertex (q : ℕ) :=
  SimpleGraph.SphericallySymmetricVertex (regularTreeDeg q)

/-- The canonical $q$-regular tree $\mathbb{T}_q$ constructed as a spherically symmetric tree. -/
def regularTreeGraph (q : ℕ) : SimpleGraph (RegularTreeVertex q) :=
  SimpleGraph.sphericallySymmetricTree (regularTreeDeg q)

lemma regularTreeGraph_def (q : ℕ) :
    regularTreeGraph q = SimpleGraph.sphericallySymmetricTree (regularTreeDeg q) := by rfl

/-- The canonical $q$-regular tree `regularTreeGraph q` is locally finite. -/
noncomputable instance instLocallyFiniteRegularTreeGraph (q : ℕ) :
    (regularTreeGraph q).LocallyFinite := by
  rw [regularTreeGraph_def]
  exact SimpleGraph.instLocallyFiniteSphericallySymmetricTree (regularTreeDeg q)

/-- The canonical $q$-regular graph `regularTreeGraph q` is a tree. -/
theorem isTree_regularTreeGraph (q : ℕ) : (regularTreeGraph q).IsTree := by
  rw [regularTreeGraph_def]
  exact SimpleGraph.isTree_sphericallySymmetricTree (regularTreeDeg q)

/-- For every `q ≥ 3`, the vertex type `RegularTreeVertex q` of $\mathbb{T}_q$ is infinite. -/
theorem infinite_regularTreeVertex {q : ℕ} (hq : 3 ≤ q) : Infinite (RegularTreeVertex q) :=
  SimpleGraph.infinite_sphericallySymmetricVertex_of_pos fun n ↦ by
    cases n <;> simp [regularTreeDeg_def] <;> omega

end ConcreteRegularTree

/-! ### General Regular-Tree Layer Combinatorics and Path Multiplicity -/

section TreeLayerCombinatorics

private lemma neighborFinset_tree_root {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] (o : V) : G.neighborFinset o = hG.childrenFinset o o := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, hG.mem_childrenFinset_iff, hG.adj_iff_isChild_or_isChild]
  exact ⟨fun h ↦ h.elim id fun h' ↦ absurd rfl h'.ne_root, Or.inl⟩

private lemma neighborFinset_tree_ne {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] [DecidableEq V] {o w : V} (hw : w ≠ o) :
    G.neighborFinset w = insert (hG.treeParent o w) (hG.childrenFinset o w) ∧
      hG.treeParent o w ∉ hG.childrenFinset o w := by
  refine ⟨?_, ?_⟩
  · ext v
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hG.mem_childrenFinset_iff,
      hG.adj_iff_isChild_or_isChild (o := o)]
    constructor
    · rintro (hc | hp)
      · exact Or.inr hc
      · exact Or.inl (hp.unique_parent (hG.isChild_treeParent hw))
    · rintro (rfl | hc)
      · exact Or.inr (hG.isChild_treeParent hw)
      · exact Or.inl hc
  · rw [hG.mem_childrenFinset_iff]
    intro hchild
    have h1 := (hG.isChild_iff_adj_and_dist_eq.mp hchild).2
    have h2 := hG.vertexLength_treeParent_add_one hw
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h2
    omega

/-- At the root `o` of a locally finite `q`-regular tree, `o` has exactly `q` children. -/
theorem card_childrenFinset_tree_root {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {q : ℕ} (hreg : G.IsRegularOfDegree q) (o : V) :
    (hG.childrenFinset o o).card = q := by
  rw [← neighborFinset_tree_root hG o, G.card_neighborFinset_eq_degree, hreg o]

/-- At any non-root vertex `w ≠ o` of a locally finite `q`-regular tree, `w` has exactly `q - 1`
children. -/
theorem card_childrenFinset_tree_ne {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {q : ℕ} (hreg : G.IsRegularOfDegree q) {o w : V} (hw : w ≠ o) :
    (hG.childrenFinset o w).card = q - 1 := by
  classical
  obtain ⟨hins, hnot⟩ := neighborFinset_tree_ne hG hw
  have hdeg : G.degree w = (hG.childrenFinset o w).card + 1 := by
    rw [← G.card_neighborFinset_eq_degree, hins, Finset.card_insert_of_notMem hnot]
  have hq := hreg w
  omega

/-- For every `q ≥ 3`, the canonical tree `regularTreeGraph q` is `q`-regular. -/
theorem isRegularOfDegree_regularTreeGraph {q : ℕ} (hq : 3 ≤ q) :
    (regularTreeGraph q).IsRegularOfDegree q := by
  classical
  intro v
  let o : RegularTreeVertex q := SimpleGraph.SphericallySymmetricVertex.root (regularTreeDeg q)
  have hcard : ∀ u : RegularTreeVertex q,
      ((isTree_regularTreeGraph q).childrenFinset o u).card = regularTreeDeg q u.1.length :=
    fun u ↦ SimpleGraph.card_childrenFinset_sphericallySymmetricTree (regularTreeDeg q) u
  by_cases hv : v = o
  · subst hv
    rw [← (regularTreeGraph q).card_neighborFinset_eq_degree,
      neighborFinset_tree_root (isTree_regularTreeGraph q) o, hcard o,
      SimpleGraph.SphericallySymmetricVertex.root_val, List.length_nil, regularTreeDeg_zero]
  · obtain ⟨hins, hnot⟩ := neighborFinset_tree_ne (isTree_regularTreeGraph q) hv
    have hlen : v.1.length ≠ 0 := fun h0 ↦ hv (Subtype.ext (List.eq_nil_of_length_eq_zero h0))
    rw [← (regularTreeGraph q).card_neighborFinset_eq_degree, hins,
      Finset.card_insert_of_notMem hnot, hcard v]
    have hdeg : regularTreeDeg q v.1.length = q - 1 := by
      simp [regularTreeDeg_def, hlen]
    rw [hdeg]
    omega

/-- Any locally finite `q`-regular tree with `q ≥ 3` has infinitely many vertices. -/
theorem infinite_of_isRegularOfDegree_tree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {q : ℕ} (hq : 3 ≤ q) (hreg : G.IsRegularOfDegree q) : Infinite V := by
  obtain ⟨o⟩ := hG.connected.nonempty
  have hdeg_pos : 0 < (G.neighborFinset o).card := by
    rw [G.card_neighborFinset_eq_degree, hreg o]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg_pos
  have hnt : Nontrivial V := ⟨o, w, ((G.mem_neighborFinset o w).mp hw).ne⟩
  refine hG.infinite_of_hasNoTerminalVertices ?_
  rw [SimpleGraph.hasNoTerminalVertices_def]
  intro v hv
  rw [SimpleGraph.isTerminalVertex_def] at hv
  obtain ⟨u, hadj, huniq⟩ := hv
  have hset : G.neighborFinset v = {u} := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨huniq x, fun hx ↦ hx ▸ hadj⟩
  have hdeg1 : G.degree v = 1 := by
    rw [← G.card_neighborFinset_eq_degree, hset, Finset.card_singleton]
  have hdegq := hreg v
  omega

/-- Level `0` around any root `o` in a locally finite tree has cardinality `1`. -/
theorem card_levelFinset_tree_zero {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] (o : V) : (hG.levelFinset o 0).card = 1 := by
  rw [hG.levelFinset_zero, Finset.card_singleton]

/-- In a locally finite `q`-regular tree, level `n + 1` around any root `o` has cardinality
`q * (q - 1) ^ n`. -/
theorem card_levelFinset_tree_succ {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {q : ℕ} (hreg : G.IsRegularOfDegree q) (o : V) (n : ℕ) :
    (hG.levelFinset o (n + 1)).card = q * (q - 1) ^ n := by
  induction n with
  | zero =>
    rw [hG.card_levelFinset_succ, hG.levelFinset_zero, Finset.sum_singleton,
      card_childrenFinset_tree_root hG hreg o, pow_zero, mul_one]
  | succ n ih =>
    rw [hG.card_levelFinset_succ, pow_succ, ← mul_assoc, ← ih]
    calc ∑ w ∈ hG.levelFinset o (n + 1), (hG.childrenFinset o w).card
        = ∑ _w ∈ hG.levelFinset o (n + 1), (q - 1) :=
          Finset.sum_congr rfl fun w hw ↦ by
            have hne : w ≠ o := fun h ↦ by
              have hd := hG.mem_levelFinset_iff.mp hw
              rw [h, G.dist_self] at hd; omega
            exact card_childrenFinset_tree_ne hG hreg hne
      _ = (hG.levelFinset o (n + 1)).card * (q - 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- The finite set of oriented edges `(z, z')` joining level `n` to level `n + 1` relative to root
`o` in a locally finite tree `G`. -/
noncomputable def treeLayerEdges {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] (o : V) (n : ℕ) : Finset (V × V) := by
  classical
  exact ((hG.levelFinset o n) ×ˢ (hG.levelFinset o (n + 1))).filter (fun e ↦ G.Adj e.1 e.2)

lemma treeLayerEdges_def {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]
    [DecidableRel G.Adj] (o : V) (n : ℕ) :
    treeLayerEdges hG o n =
      ((hG.levelFinset o n) ×ˢ (hG.levelFinset o (n + 1))).filter (fun e ↦ G.Adj e.1 e.2) := by
  classical ext e; simp [treeLayerEdges]

@[simp, grind =]
lemma mem_treeLayerEdges_iff {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]
    {o : V} {n : ℕ} {e : V × V} :
    e ∈ treeLayerEdges hG o n ↔ G.dist o e.1 = n ∧ G.dist o e.2 = n + 1 ∧ G.Adj e.1 e.2 := by
  classical
  simp only [treeLayerEdges, Finset.mem_filter, Finset.mem_product, hG.mem_levelFinset_iff]
  tauto

private lemma treeLayerEdges_eq_image_treeParent {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] [DecidableEq V] (o : V) (n : ℕ) :
    treeLayerEdges hG o n =
      (hG.levelFinset o (n + 1)).image (fun z' ↦ (hG.treeParent o z', z')) := by
  ext e
  simp only [mem_treeLayerEdges_iff, Finset.mem_image, hG.mem_levelFinset_iff]
  constructor
  · rintro ⟨hd1, hd2, hadj⟩
    have hne : e.2 ≠ o := fun h ↦ by rw [h, G.dist_self] at hd2; omega
    have hchild : hG.IsChild o e.1 e.2 :=
      hG.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, by rw [hd1, hd2]⟩
    refine ⟨e.2, hd2, ?_⟩
    rw [(hG.treeParent_eq_iff hne).mpr hchild]
  · rintro ⟨z', hz', rfl⟩
    have hne : z' ≠ o := fun h ↦ by rw [h, G.dist_self] at hz'; omega
    have hchild := hG.isChild_treeParent hne
    obtain ⟨hadj, hdist⟩ := hG.isChild_iff_adj_and_dist_eq.mp hchild
    have hd_par : G.dist o (hG.treeParent o z') = n := by omega
    exact ⟨hd_par, hz', hadj⟩

/-- In a locally finite `q`-regular tree, the number of oriented layer edges between level `n`
and level `n + 1` is `q * (q - 1) ^ n`. -/
theorem card_treeLayerEdges {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]
    {q : ℕ} (hreg : G.IsRegularOfDegree q) (o : V) (n : ℕ) :
    (treeLayerEdges hG o n).card = q * (q - 1) ^ n := by
  classical
  rw [treeLayerEdges_eq_image_treeParent, Finset.card_image_of_injective _
    (fun a b hab ↦ (Prod.ext_iff.mp hab).2), card_levelFinset_tree_succ hG hreg o n]

/-- The `i`-th vertex along the unique geodesic path from `o` to `y` in a tree `G`. -/
noncomputable def pathVert {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o y : V) (i : ℕ) :
    V :=
  (hG.uniquePath o y).getVert i

lemma pathVert_def {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o y : V) (i : ℕ) :
    pathVert hG o y i = (hG.uniquePath o y).getVert i := by rfl

/-- The initial vertex (`i = 0`) of the unique geodesic path from `o` to `y` is `o`. -/
@[simp]
theorem pathVert_zero {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o y : V) :
    pathVert hG o y 0 = o := by
  rw [pathVert_def, SimpleGraph.Walk.getVert_zero]

/-- At step `i = G.dist o y`, the geodesic vertex `pathVert hG o y i` equals the endpoint `y`. -/
theorem pathVert_dist {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o y : V) :
    pathVert hG o y (G.dist o y) = y := by
  rw [pathVert_def, ← hG.uniquePath_length_eq_dist o y, SimpleGraph.Walk.getVert_length]

private lemma pathVert_isAncestor {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o y : V)
    (i : ℕ) : hG.IsAncestor o (pathVert hG o y i) y := by
  rw [pathVert_def, hG.isAncestor_def]
  exact (hG.uniquePath o y).getVert_mem_support i

private lemma dist_pathVert {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o y : V) {i : ℕ}
    (hi : i ≤ G.dist o y) : G.dist o (pathVert hG o y i) = i := by
  let p := hG.uniquePath o y
  have hlen : p.length = G.dist o y := hG.uniquePath_length_eq_dist o y
  have h1 : G.dist o (p.getVert i) ≤ i := by
    refine (G.dist_le (p.take i)).trans ?_
    rw [SimpleGraph.Walk.take_length]
    exact Nat.min_le_left i p.length
  have h2 : G.dist (p.getVert i) y ≤ p.length - i := by
    refine (G.dist_le (p.drop i)).trans ?_
    rw [SimpleGraph.Walk.drop_length]
  have hadd := hG.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support i)
  change G.dist o (p.getVert i) = i
  omega

private lemma pathVert_pair_mem_treeLayerEdges {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {o y : V} {N n : ℕ} (hy : y ∈ hG.levelFinset o N) (hn : n < N) :
    (pathVert hG o y n, pathVert hG o y (n + 1)) ∈ treeLayerEdges hG o n := by
  have hdy : G.dist o y = N := hG.mem_levelFinset_iff.mp hy
  rw [mem_treeLayerEdges_iff]
  refine ⟨dist_pathVert hG o y (by omega), dist_pathVert hG o y (by omega), ?_⟩
  rw [pathVert_def, pathVert_def]
  exact (hG.uniquePath o y).adj_getVert_succ ((hG.uniquePath_length_eq_dist o y).trans hdy ▸ hn)

private lemma pathVert_pair_eq_iff {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {o y : V} {N n : ℕ} (hy : y ∈ hG.levelFinset o N) (hn : n < N)
    {e : V × V} (he : e ∈ treeLayerEdges hG o n) :
    (pathVert hG o y n, pathVert hG o y (n + 1)) = e ↔ hG.IsAncestor o e.2 y := by
  have hdy : G.dist o y = N := hG.mem_levelFinset_iff.mp hy
  rw [mem_treeLayerEdges_iff] at he
  rcases he with ⟨he1, he2, headj⟩
  constructor
  · intro hpair
    have h2 : pathVert hG o y (n + 1) = e.2 := (Prod.ext_iff.mp hpair).2
    rw [← h2]
    exact pathVert_isAncestor hG o y (n + 1)
  · intro hanc
    have h2 : pathVert hG o y (n + 1) = e.2 :=
      hG.eq_of_isAncestor_of_dist_eq (pathVert_isAncestor hG o y (n + 1)) hanc
        (by rw [dist_pathVert hG o y (by omega), he2])
    have hchild_e : hG.IsChild o e.1 e.2 :=
      hG.isChild_iff_adj_and_dist_eq.mpr ⟨headj, by rw [he1, he2]⟩
    have hchild_p : hG.IsChild o (pathVert hG o y n) (pathVert hG o y (n + 1)) := by
      rw [hG.isChild_iff_adj_and_dist_eq, dist_pathVert hG o y (by omega),
        dist_pathVert hG o y (by omega)]
      refine ⟨?_, rfl⟩
      rw [pathVert_def, pathVert_def]
      exact (hG.uniquePath o y).adj_getVert_succ
        ((hG.uniquePath_length_eq_dist o y).trans hdy ▸ hn)
    rw [h2] at hchild_p
    exact Prod.ext (hchild_p.unique_parent hchild_e) h2

private lemma card_filter_isAncestor_levelFinset {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {q : ℕ} (hreg : G.IsRegularOfDegree q) {o z' : V} (hz' : z' ≠ o)
    [DecidablePred (hG.IsAncestor o z')] (k : ℕ) :
    ((hG.levelFinset o (G.dist o z' + k)).filter (hG.IsAncestor o z')).card = (q - 1) ^ k := by
  induction k with
  | zero =>
    have hfilt : (hG.levelFinset o (G.dist o z' + 0)).filter (hG.IsAncestor o z') = {z'} := by
      ext y
      simp only [Nat.add_zero, Finset.mem_filter, hG.mem_levelFinset_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hdist, hanc⟩
        exact (hG.eq_of_isAncestor_of_dist_eq hanc (hG.isAncestor_refl o y) (by omega)).symm
      · rintro rfl
        exact ⟨rfl, hG.isAncestor_refl o _⟩
    rw [hfilt, Finset.card_singleton, pow_zero]
  | succ k ih =>
    let S := (hG.levelFinset o (G.dist o z' + k)).filter (hG.IsAncestor o z')
    have hdisj : (S : Set V).PairwiseDisjoint (hG.childrenFinset o) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
        hne ((hG.mem_childrenFinset_iff.mp hv₁).unique_parent (hG.mem_childrenFinset_iff.mp hv₂))
    have hbi : (hG.levelFinset o (G.dist o z' + (k + 1))).filter (hG.IsAncestor o z') =
        S.disjiUnion (hG.childrenFinset o) hdisj := by
      ext y
      simp only [Finset.mem_filter, hG.mem_levelFinset_iff, Finset.mem_disjiUnion,
        hG.mem_childrenFinset_iff, S]
      constructor
      · rintro ⟨hdy, hanc⟩
        have hdz_pos : 0 < G.dist o z' := hG.connected.pos_dist_of_ne hz'.symm
        have hyo : y ≠ o := fun h ↦ by rw [h, G.dist_self] at hdy; omega
        have hyz : y ≠ z' := fun h ↦ by rw [h] at hdy; omega
        refine ⟨hG.treeParent o y, ⟨?_, ?_⟩, hG.isChild_treeParent hyo⟩
        · have hpar := hG.vertexLength_treeParent_add_one hyo
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hpar; omega
        · rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hyo).mp hanc with h1 | h2
          · exact absurd h1.symm hyz
          · exact h2
      · rintro ⟨w, ⟨hdw, haw⟩, hchild⟩
        have hcd := (hG.isChild_iff_adj_and_dist_eq.mp hchild).2
        exact ⟨by omega, hG.isAncestor_trans haw hchild.isAncestor⟩
    rw [hbi, Finset.card_disjiUnion]
    have hsum : ∑ w ∈ S, (hG.childrenFinset o w).card = ∑ _w ∈ S, (q - 1) :=
      Finset.sum_congr rfl fun w hw ↦ by
        have hdw := hG.mem_levelFinset_iff.mp (Finset.mem_filter.mp hw).1
        have hdz_pos : 0 < G.dist o z' := hG.connected.pos_dist_of_ne hz'.symm
        have hwo : w ≠ o := fun h ↦ by rw [h, G.dist_self] at hdw; omega
        exact card_childrenFinset_tree_ne hG hreg hwo
    rw [hsum, Finset.sum_const, smul_eq_mul, ih, pow_succ]

/-- Path-edge multiplicity identity on any locally finite `q`-regular tree (`q ≥ 3`): averaging
total absolute differences along root geodesics to level `N` (`N ≥ 1`) equals the sum over
layers `0 ≤ n < N` of layer-averaged edge differences. -/
theorem sum_levelFinset_path_abs_sub {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {q : ℕ} (hq : 3 ≤ q) (hreg : G.IsRegularOfDegree q) (o : V) {N : ℕ}
    (hN : 1 ≤ N) (φ : V → ℝ) :
    (1 / ((hG.levelFinset o N).card : ℝ)) *
        ∑ y ∈ hG.levelFinset o N, ∑ n ∈ Finset.range N,
          |φ (pathVert hG o y (n + 1)) - φ (pathVert hG o y n)| =
      ∑ n ∈ Finset.range N, ((treeLayerEdges hG o n).card : ℝ)⁻¹ *
        ∑ e ∈ treeLayerEdges hG o n, |φ e.2 - φ e.1| := by
  classical
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1 : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
    have : 1 ≤ q - 1 := by omega
    exact_mod_cast this
  have hN_card : ((hG.levelFinset o N).card : ℝ) = (q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ (N - 1) := by
    have hsucc : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hsucc, card_levelFinset_tree_succ hG hreg o (N - 1)]
    push_cast; rfl
  have hlayer : ∀ n ∈ Finset.range N,
      ((hG.levelFinset o N).card : ℝ)⁻¹ *
          ∑ y ∈ hG.levelFinset o N, |φ (pathVert hG o y (n + 1)) - φ (pathVert hG o y n)| =
        ((treeLayerEdges hG o n).card : ℝ)⁻¹ *
          ∑ e ∈ treeLayerEdges hG o n, |φ e.2 - φ e.1| := by
    intro n hn
    have hn_lt : n < N := Finset.mem_range.mp hn
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := hG.levelFinset o N) (t := treeLayerEdges hG o n)
      (g := fun y ↦ (pathVert hG o y n, pathVert hG o y (n + 1)))
      (fun y hy ↦ pathVert_pair_mem_treeLayerEdges hG hy hn_lt)
      (fun y ↦ |φ (pathVert hG o y (n + 1)) - φ (pathVert hG o y n)|)
    have hsum_eq : ∑ y ∈ hG.levelFinset o N,
          |φ (pathVert hG o y (n + 1)) - φ (pathVert hG o y n)| =
        ((q - 1 : ℕ) : ℝ) ^ (N - n - 1) * ∑ e ∈ treeLayerEdges hG o n, |φ e.2 - φ e.1| := by
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hhe := (mem_treeLayerEdges_iff hG).mp he
      have he2_ne : e.2 ≠ o := fun h ↦ by rw [h, G.dist_self] at hhe; omega
      have hfilt : (hG.levelFinset o N).filter
          (fun y ↦ (pathVert hG o y n, pathVert hG o y (n + 1)) = e) =
          (hG.levelFinset o (G.dist o e.2 + (N - (n + 1)))).filter (hG.IsAncestor o e.2) := by
        ext y
        simp only [Finset.mem_filter, hG.mem_levelFinset_iff, hhe.2.1,
          show n + 1 + (N - (n + 1)) = N by omega]
        constructor
        · rintro ⟨hy, hpair⟩
          have hy' : y ∈ hG.levelFinset o N := hG.mem_levelFinset_iff.mpr hy
          exact ⟨hy, (pathVert_pair_eq_iff hG hy' hn_lt he).mp hpair⟩
        · rintro ⟨hy, hanc⟩
          have hy' : y ∈ hG.levelFinset o N := hG.mem_levelFinset_iff.mpr hy
          exact ⟨hy, (pathVert_pair_eq_iff hG hy' hn_lt he).mpr hanc⟩
      have hcard_f : ((hG.levelFinset o N).filter
          (fun y ↦ (pathVert hG o y n, pathVert hG o y (n + 1)) = e)).card =
          (q - 1) ^ (N - n - 1) := by
        rw [hfilt, card_filter_isAncestor_levelFinset hG hreg he2_ne (N - (n + 1)),
          Nat.sub_add_eq]
      have hconst : ∑ y ∈ (hG.levelFinset o N).filter
            (fun y ↦ (pathVert hG o y n, pathVert hG o y (n + 1)) = e),
            |φ (pathVert hG o y (n + 1)) - φ (pathVert hG o y n)| =
          ∑ _y ∈ (hG.levelFinset o N).filter
            (fun y ↦ (pathVert hG o y n, pathVert hG o y (n + 1)) = e),
            |φ e.2 - φ e.1| := Finset.sum_congr rfl fun y hy ↦ by
        have hpair := (Finset.mem_filter.mp hy).2
        have hp1 : pathVert hG o y n = e.1 := congrArg Prod.fst hpair
        have hp2 : pathVert hG o y (n + 1) = e.2 := congrArg Prod.snd hpair
        rw [hp1, hp2]
      rw [hconst, Finset.sum_const, hcard_f, nsmul_eq_mul]
      push_cast; rfl
    have hE_card : ((treeLayerEdges hG o n).card : ℝ) = (q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ n := by
      rw [card_treeLayerEdges hG hreg o n]; push_cast; rfl
    rw [hsum_eq, ← mul_assoc, hN_card, hE_card]
    congr 1
    have hpow : ((q - 1 : ℕ) : ℝ) ^ (N - 1) =
        ((q - 1 : ℕ) : ℝ) ^ n * ((q - 1 : ℕ) : ℝ) ^ (N - n - 1) := by
      rw [← pow_add, show n + (N - n - 1) = N - 1 by omega]
    rw [hpow]
    field_simp [hq0.ne', hq1.ne']
  rw [one_div, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl hlayer

end TreeLayerCombinatorics

end Papers.arxiv_2607_08405
