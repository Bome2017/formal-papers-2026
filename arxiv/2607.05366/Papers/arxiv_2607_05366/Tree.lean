module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Kammerer, "Depth profile of
   depth-weighted trees with bounded weights", arXiv:2607.05366,
   https://arxiv.org/abs/2607.05366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Tactic.FinCases

/-!
# Rooted Recursive Trees, Depth Profiles, and Weight Sums

This module formalizes the combinatorial carrier of rooted recursive trees on `Fin (n + 1)`,
their leaf-attachment and parent-tuple decompositions, vertex depth, tree depth, level profile,
and the deterministic and random weight sums associated with depth-weighted recursive trees
following Emmanuel Kammerer (`arXiv:2607.05366v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.05366».RecursiveTree`: rooted recursive trees on `Fin (n + 1)` with root `0`,
  modeled as trees `SimpleGraph (Fin (n + 1))` in which every vertex `v > 0` has an adjacent
  earlier vertex `u < v`.
* `Papers.«arxiv-2607.05366».RecursiveTree.attach`, `Papers.«arxiv-2607.05366».RecursiveTree.init`,
  `Papers.«arxiv-2607.05366».RecursiveTree.attachedParent`,
  `Papers.«arxiv-2607.05366».RecursiveTree.attachEquiv`,
  `Papers.«arxiv-2607.05366».RecursiveTree.parentTupleEquiv`,
  `Papers.«arxiv-2607.05366».RecursiveTree.card_recursiveTree`: leaf-attachment decomposition and
  canonical bijection with parent tuples `(k : Fin n) → Fin (k.val + 1)` of cardinality `n!`.
* `Papers.«arxiv-2607.05366».RecursiveTree.depth`,
  `Papers.«arxiv-2607.05366».RecursiveTree.treeDepth`,
  `Papers.«arxiv-2607.05366».RecursiveTree.exists_depth_eq_of_le_treeDepth`,
  `Papers.«arxiv-2607.05366».RecursiveTree.levelCount`,
  `Papers.«arxiv-2607.05366».RecursiveTree.totalWeight`: vertex depth $d(v)$, maximal depth
  $d(\mathcal{T}_n)$, intermediate-depth attainment along tree paths, level profile
  $\mathbb{L}_n(k)$, and total tree weight $Z_n = \sum_{v \in \mathcal{T}_n} f(d(v))$.
* `Papers.«arxiv-2607.05366».logWeightSum`, `Papers.«arxiv-2607.05366».IsBoundedWeight`,
  `Papers.«arxiv-2607.05366».HasErgodicLogWeight`, `Papers.«arxiv-2607.05366».baseStep`,
  `Papers.«arxiv-2607.05366».eight_le_baseStep`, `Papers.«arxiv-2607.05366».invWeightSum`,
  `Papers.«arxiv-2607.05366».invWeightSum_add_sub_le`,
  `Papers.«arxiv-2607.05366».IsBoundedWeight.invWeightSum_bounds`: logarithmic weight walk $S_n$,
  bounded-weight and ergodic log-weight hypotheses, base step $n_0 = \lfloor e^2 / c \rfloor + 1$,
  and harmonic inverse-weight sum $\mathrm{h}_n = \sum_{k=n_0}^{n-1} 1 / Z_k$.

## Source correspondence

* Section 1 (`depth_weighted_trees.tex`, lines 196–224): recursive tree carrier, `logWeightSum`,
  `\label{condition ergodicite}` (`HasErgodicLogWeight`), `RecursiveTree.totalWeight`, `baseStep`,
  `\label{eq h n}` (`invWeightSum`), and `\label{eq encadrement h n}`
  (`IsBoundedWeight.invWeightSum_bounds`, `IsBoundedWeight.invWeightSum_log_bounds`).
* Section 3.3 (`depth_weighted_trees.tex`, line 672): dyadic window increment bound
  $0 \le \mathrm{h}_{n+k} - \mathrm{h}_n \le 1 / c$ (`invWeightSum_add_sub_le`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_05366

/-! ### Graph-theoretic helpers for finite recursive trees -/

private lemma lift_walk_map {V W : Type*} {G : SimpleGraph V} (f : V ↪ W)
    {x y : W} (p : (G.map f).Walk x y) : ∀ {a b : V} (ha : f a = x) (hb : f b = y),
      ∃ q : G.Walk a b, q.map (SimpleGraph.Embedding.map f G).toHom = p.copy ha.symm hb.symm := by
  induction p with
  | nil =>
    intro a b ha hb
    obtain rfl : a = b := f.injective (ha.trans hb.symm)
    subst ha; exact ⟨.nil, rfl⟩
  | @cons u v w hadj p ih =>
    intro a b ha hb
    obtain ⟨a', c, hadj', hfa', rfl⟩ := (SimpleGraph.map_adj f G _ _).mp hadj
    obtain rfl : a' = a := f.injective (hfa'.trans ha.symm)
    subst hfa'; subst hb; obtain ⟨q, hq⟩ := ih rfl rfl
    exact ⟨.cons hadj' q, by simp [hq]⟩

private lemma isAcyclic_map {V W : Type*} {G : SimpleGraph V} (f : V ↪ W) (hG : G.IsAcyclic) :
    (G.map f).IsAcyclic := fun _ c hc ↦ by
  obtain ⟨a, _, _, rfl, _⟩ := (SimpleGraph.map_adj f G _ _).mp (c.adj_snd hc.not_nil)
  obtain ⟨q, hq⟩ := lift_walk_map f c rfl rfl
  have hc' : (q.map (SimpleGraph.Embedding.map f G).toHom).IsCycle := by simpa [hq] using hc
  exact hG q hc'.of_map

private lemma connected_of_exists_adj_lt {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (h : ∀ v : Fin (n + 1), (0 : Fin (n + 1)) < v → ∃ u : Fin (n + 1), u < v ∧ G.Adj u v) :
    G.Connected := by
  refine G.connected_iff_exists_forall_reachable.mpr ⟨0, fun v ↦ ?_⟩
  induction v using WellFoundedLT.induction with | ind v ih =>
  rcases eq_or_lt_of_le (Fin.zero_le v) with rfl | hv
  · exact SimpleGraph.Reachable.refl 0
  · obtain ⟨u, huv, hadj⟩ := h v hv; exact (ih u huv).trans hadj.reachable

private lemma dist_eq_length_of_isPath {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : G.dist u v = p.length := by
  obtain ⟨q, hq, hlen⟩ := (hG.connected u v).exists_path_of_dist
  rw [← hlen, (hG.existsUnique_path u v).unique hq hp]

/-! ### Rooted recursive trees on `Fin (n + 1)` -/

/-- A rooted recursive tree on `Fin (n + 1)` with root `0`, modeled as a tree
`SimpleGraph (Fin (n + 1))` in which every vertex `v > 0` has an adjacent neighbor `u < v`. -/
@[ext]
structure RecursiveTree (n : ℕ) where
  /-- Underlying simple graph on `Fin (n + 1)`. -/
  graph : SimpleGraph (Fin (n + 1))
  /-- The underlying simple graph is connected and acyclic. -/
  isTree : graph.IsTree
  /-- Every non-root vertex `v > 0` is adjacent to at least one earlier vertex `u < v`. -/
  exists_adj_lt : ∀ v : Fin (n + 1), (0 : Fin (n + 1)) < v →
    ∃ u : Fin (n + 1), u < v ∧ graph.Adj u v

namespace RecursiveTree

section Combinatorics

private lemma exists_isPath_support_le {n : ℕ} (T : RecursiveTree n) (v : Fin (n + 1)) :
    ∃ p : T.graph.Walk 0 v, p.IsPath ∧ ∀ x ∈ p.support, x ≤ v := by
  induction v using WellFoundedLT.induction with | ind v ih =>
  rcases eq_or_lt_of_le (Fin.zero_le v) with rfl | hv
  · exact ⟨.nil, .nil, by simp⟩
  · obtain ⟨u, huv, hadj⟩ := T.exists_adj_lt v hv
    obtain ⟨p, hp, hle⟩ := ih u huv
    refine ⟨p.concat hadj, hp.concat (fun hmem ↦ (hle v hmem).not_gt huv) hadj, fun x hx ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    exact hx.elim (fun h ↦ (hle x h).trans huv.le) le_of_eq

/-- Every positive vertex `v > 0` in `T` has a unique earlier neighbor `u < v` (its parent). -/
theorem existsUnique_adj_lt {n : ℕ} (T : RecursiveTree n) {v : Fin (n + 1)}
    (hv : (0 : Fin (n + 1)) < v) : ∃! u : Fin (n + 1), u < v ∧ T.graph.Adj u v := by
  obtain ⟨u, huv, hadj⟩ := T.exists_adj_lt v hv
  refine ⟨u, ⟨huv, hadj⟩, fun w ⟨hwv, hadjw⟩ ↦ ?_⟩
  obtain ⟨pu, hpu, hleu⟩ := exists_isPath_support_le T u
  obtain ⟨pw, hpw, hlew⟩ := exists_isPath_support_le T w
  have heq := (T.isTree.existsUnique_path v 0).unique
    (hpw.concat (fun hm ↦ (hlew v hm).not_gt hwv) hadjw).reverse
    (hpu.concat (fun hm ↦ (hleu v hm).not_gt huv) hadj).reverse
  simpa [SimpleGraph.Walk.reverse_concat] using congrArg SimpleGraph.Walk.snd heq

/-- The unique rooted recursive tree on a single vertex `Fin 1`. -/
def root : RecursiveTree 0 where
  graph := ⊥
  isTree := by
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    exact .of_subsingleton
  exists_adj_lt v hv := by fin_cases v; exact absurd hv (lt_irrefl 0)

@[simp, grind =]
theorem root_graph : root.graph = ⊥ := by rfl

/-- There is a unique rooted recursive tree of size `0`. -/
instance instUniqueZero : Unique (RecursiveTree 0) where
  default := root
  uniq T := by
    ext u v; fin_cases u; fin_cases v
    exact iff_of_false (T.graph.loopless.irrefl _) (root.graph.loopless.irrefl _)

/-- Every recursive tree of size `0` equals `RecursiveTree.root`. -/
theorem eq_root (T : RecursiveTree 0) : T = root := Subsingleton.elim T root

private lemma attachGraph_exists_adj_lt {n : ℕ} (T : RecursiveTree n) (u : Fin (n + 1)) :
    ∀ v : Fin (n + 2), (0 : Fin (n + 2)) < v → ∃ w : Fin (n + 2), w < v ∧
      (T.graph.map Fin.castSuccEmb ⊔
        SimpleGraph.edge u.castSucc (Fin.last (n + 1))).Adj w v := by
  intro v hv; refine Fin.lastCases ?_ (fun w hw ↦ ?_) v hv
  · exact fun _ ↦ ⟨u.castSucc, Fin.castSucc_lt_last u,
      Or.inr (SimpleGraph.edge_adj _ _ _ _ |>.mpr ⟨Or.inl ⟨rfl, rfl⟩, Fin.castSucc_ne_last u⟩)⟩
  · obtain ⟨z, hzw, hadj⟩ := T.exists_adj_lt w (Fin.castSucc_lt_castSucc_iff.mp hw)
    exact ⟨z.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hzw,
      Or.inl ((SimpleGraph.map_adj Fin.castSuccEmb T.graph _ _).mpr ⟨z, w, hadj, rfl, rfl⟩)⟩

/-- Attach a new leaf `Fin.last (n + 1)` to vertex `u : Fin (n + 1)` of `T : RecursiveTree n`. -/
def attach {n : ℕ} (T : RecursiveTree n) (u : Fin (n + 1)) : RecursiveTree (n + 1) where
  graph := T.graph.map Fin.castSuccEmb ⊔ SimpleGraph.edge u.castSucc (Fin.last (n + 1))
  isTree := by
    have hnreach : ¬(T.graph.map Fin.castSuccEmb).Reachable u.castSucc (Fin.last (n + 1)) := by
      rintro ⟨p⟩
      have hadj := p.reverse.adj_snd (SimpleGraph.Walk.not_nil_of_ne (Fin.castSucc_ne_last u).symm)
      obtain ⟨a, _, _, hlast, _⟩ := (SimpleGraph.map_adj Fin.castSuccEmb T.graph _ _).mp hadj
      exact Fin.castSucc_ne_last a hlast
    exact ⟨connected_of_exists_adj_lt _ (attachGraph_exists_adj_lt T u),
      (isAcyclic_map Fin.castSuccEmb T.isTree.isAcyclic).sup_edge_of_not_reachable hnreach⟩
  exists_adj_lt := attachGraph_exists_adj_lt T u

theorem attach_graph {n : ℕ} (T : RecursiveTree n) (u : Fin (n + 1)) :
    (T.attach u).graph =
      T.graph.map Fin.castSuccEmb ⊔ SimpleGraph.edge u.castSucc (Fin.last (n + 1)) := by
  rfl

/-- Characterization of adjacency in `T.attach u`. -/
theorem attach_adj_iff {n : ℕ} (T : RecursiveTree n) (u : Fin (n + 1)) (x y : Fin (n + 2)) :
    (T.attach u).graph.Adj x y ↔
      (∃ a b : Fin (n + 1), T.graph.Adj a b ∧ a.castSucc = x ∧ b.castSucc = y) ∨
        ((x = u.castSucc ∧ y = Fin.last (n + 1) ∨ x = Fin.last (n + 1) ∧ y = u.castSucc) ∧
          x ≠ y) := by
  rw [attach, SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.edge_adj]; rfl

/-- Every `RecursiveTree n` is inhabited. -/
instance instInhabited : (n : ℕ) → Inhabited (RecursiveTree n)
  | 0 => ⟨root⟩
  | n + 1 => ⟨(instInhabited n).default.attach 0⟩

private lemma initGraph_exists_adj_lt {n : ℕ} (T' : RecursiveTree (n + 1)) :
    ∀ v : Fin (n + 1), (0 : Fin (n + 1)) < v →
      ∃ u : Fin (n + 1), u < v ∧ (T'.graph.comap Fin.castSucc).Adj u v := fun v hv ↦ by
  obtain ⟨u', hu'v, hadj⟩ := T'.exists_adj_lt v.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hv)
  let u : Fin (n + 1) := ⟨u'.val, Nat.lt_trans (Fin.lt_def.mp hu'v) v.isLt⟩
  exact ⟨u, Fin.lt_def.mpr (Fin.lt_def.mp hu'v),
    by simpa [SimpleGraph.comap_adj, show u.castSucc = u' from Fin.ext rfl] using hadj⟩

/-- Restrict `T' : RecursiveTree (n + 1)` to its first `n + 1` vertices via `Fin.castSucc`. -/
def init {n : ℕ} (T' : RecursiveTree (n + 1)) : RecursiveTree n where
  graph := T'.graph.comap Fin.castSucc
  isTree := ⟨connected_of_exists_adj_lt _ (initGraph_exists_adj_lt T'),
    T'.isTree.isAcyclic.of_comap Fin.castSuccEmb⟩
  exists_adj_lt := initGraph_exists_adj_lt T'

theorem init_graph {n : ℕ} (T' : RecursiveTree (n + 1)) :
    T'.init.graph = T'.graph.comap Fin.castSucc := by
  rfl

@[simp, grind =]
theorem init_adj_iff {n : ℕ} (T' : RecursiveTree (n + 1)) (u v : Fin (n + 1)) :
    T'.init.graph.Adj u v ↔ T'.graph.Adj u.castSucc v.castSucc :=
  Iff.rfl

/-- In `T' : RecursiveTree (n + 1)`, `Fin.last (n + 1)` has a unique neighbor `u.castSucc`. -/
theorem existsUnique_adj_last {n : ℕ} (T' : RecursiveTree (n + 1)) :
    ∃! u : Fin (n + 1), T'.graph.Adj u.castSucc (Fin.last (n + 1)) := by
  obtain ⟨w, ⟨hw_lt, hadj⟩, huniq⟩ :=
    T'.existsUnique_adj_lt (v := Fin.last (n + 1)) (Fin.pos_iff_ne_zero.mpr (by simp))
  let u₀ : Fin (n + 1) := ⟨w.val, Fin.lt_def.mp hw_lt⟩
  have hu₀ : u₀.castSucc = w := Fin.ext rfl
  exact ⟨u₀, show T'.graph.Adj u₀.castSucc (Fin.last (n + 1)) by rwa [hu₀], fun u hu ↦
    Fin.castSucc_injective (n + 1)
      ((huniq u.castSucc ⟨Fin.castSucc_lt_last u, hu⟩).trans hu₀.symm)⟩

/-- The unique parent vertex `u : Fin (n + 1)` of `Fin.last (n + 1)` in `T'`. -/
noncomputable def attachedParent {n : ℕ} (T' : RecursiveTree (n + 1)) : Fin (n + 1) :=
  (existsUnique_adj_last T').choose

/-- `T'.attachedParent.castSucc` is adjacent to `Fin.last (n + 1)` in `T'`. -/
theorem adj_attachedParent_last {n : ℕ} (T' : RecursiveTree (n + 1)) :
    T'.graph.Adj T'.attachedParent.castSucc (Fin.last (n + 1)) :=
  (existsUnique_adj_last T').choose_spec.1

/-- Characterization of `T'.attachedParent` by adjacency to `Fin.last (n + 1)`. -/
theorem attachedParent_eq_iff {n : ℕ} (T' : RecursiveTree (n + 1)) (u : Fin (n + 1)) :
    T'.attachedParent = u ↔ T'.graph.Adj u.castSucc (Fin.last (n + 1)) :=
  ⟨fun h ↦ h ▸ T'.adj_attachedParent_last,
    fun h ↦ ((existsUnique_adj_last T').choose_spec.2 u h).symm⟩

private lemma adj_last_iff {n : ℕ} (T' : RecursiveTree (n + 1)) (x : Fin (n + 2)) :
    T'.graph.Adj x (Fin.last (n + 1)) ↔ x = T'.attachedParent.castSucc := by
  refine Fin.lastCases
    (iff_of_false (T'.graph.loopless.irrefl _) (Fin.castSucc_ne_last _).symm) (fun a ↦ ?_) x
  rw [← T'.attachedParent_eq_iff a, (Fin.castSucc_injective (n + 1)).eq_iff, eq_comm]

@[simp, grind =]
theorem init_attach {n : ℕ} (T : RecursiveTree n) (u : Fin (n + 1)) :
    (T.attach u).init = T := by
  ext a b; rw [init, SimpleGraph.comap_adj, attach_adj_iff]
  refine ⟨?_, fun hadj ↦ Or.inl ⟨a, b, hadj, rfl, rfl⟩⟩
  rintro (⟨a', b', hadj, ha, hb⟩ | ⟨⟨_, hlast⟩ | ⟨hlast, _⟩, _⟩)
  · rwa [← Fin.castSucc_injective (n + 1) ha, ← Fin.castSucc_injective (n + 1) hb]
  · exact absurd hlast (Fin.castSucc_ne_last b)
  · exact absurd hlast (Fin.castSucc_ne_last a)

@[simp, grind =]
theorem attachedParent_attach {n : ℕ} (T : RecursiveTree n) (u : Fin (n + 1)) :
    (T.attach u).attachedParent = u :=
  (attachedParent_eq_iff _ _).mpr
    ((attach_adj_iff T u _ _).mpr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Fin.castSucc_ne_last u⟩))

@[simp, grind =]
theorem attach_init_attachedParent {n : ℕ} (T' : RecursiveTree (n + 1)) :
    T'.init.attach T'.attachedParent = T' := by
  ext x y; refine Fin.lastCases ?_ (fun a ↦ ?_) x <;> refine Fin.lastCases ?_ (fun b ↦ ?_) y
  · exact iff_of_false ((T'.init.attach T'.attachedParent).graph.loopless.irrefl _)
      (T'.graph.loopless.irrefl _)
  · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm T'.graph, T'.adj_last_iff,
      (T'.init.attach T'.attachedParent).adj_last_iff, attachedParent_attach]
  · rw [T'.adj_last_iff, (T'.init.attach T'.attachedParent).adj_last_iff, attachedParent_attach]
  · change ((T'.init.attach T'.attachedParent).init).graph.Adj a b ↔ T'.init.graph.Adj a b
    rw [init_attach]

/-- Canonical equivalence decomposing `RecursiveTree (n + 1)` into `(init, attachedParent)`. -/
noncomputable def attachEquiv {n : ℕ} : RecursiveTree n × Fin (n + 1) ≃ RecursiveTree (n + 1) :=
  ⟨fun p ↦ p.1.attach p.2, fun T' ↦ (T'.init, T'.attachedParent),
    fun ⟨_, _⟩ ↦ by simp, fun _ ↦ by simp⟩

@[simp, grind =]
theorem attachEquiv_apply {n : ℕ} (p : RecursiveTree n × Fin (n + 1)) :
    attachEquiv p = p.1.attach p.2 := by
  rfl

@[simp, grind =]
theorem attachEquiv_symm_apply {n : ℕ} (T' : RecursiveTree (n + 1)) :
    attachEquiv.symm T' = (T'.init, T'.attachedParent) := by
  rfl

/-- Canonical bijection between `RecursiveTree n` and parent tuples
`(k : Fin n) → Fin (k.val + 1)`. -/
noncomputable def parentTupleEquiv : {n : ℕ} → RecursiveTree n ≃ ((k : Fin n) → Fin (k.val + 1))
  | 0 => ⟨fun _ k ↦ Fin.elim0 k, fun _ ↦ root, fun T ↦ (eq_root T).symm,
      fun _ ↦ funext fun k ↦ Fin.elim0 k⟩
  | n + 1 => attachEquiv.symm.trans <| (Equiv.prodComm _ _).trans <|
      (Equiv.prodCongr (Equiv.refl _) parentTupleEquiv).trans <|
        Fin.snocEquiv (fun k : Fin (n + 1) ↦ Fin (k.val + 1))

@[simp, grind =]
theorem parentTupleEquiv_attach_last {n : ℕ} (T : RecursiveTree n) (u : Fin (n + 1)) :
    parentTupleEquiv (T.attach u) (Fin.last n) = u := by
  simp [parentTupleEquiv]

@[simp, grind =]
theorem parentTupleEquiv_attach_castSucc {n : ℕ} (T : RecursiveTree n) (u : Fin (n + 1))
    (k : Fin n) :
    parentTupleEquiv (T.attach u) k.castSucc = parentTupleEquiv T k := by
  simp [parentTupleEquiv]

/-- Finite type instance on `RecursiveTree n` transported along `parentTupleEquiv`. -/
noncomputable instance instFintype (n : ℕ) : Fintype (RecursiveTree n) :=
  Fintype.ofEquiv ((k : Fin n) → Fin (k.val + 1)) parentTupleEquiv.symm

/-- There are exactly `n!` rooted recursive trees on `Fin (n + 1)`. -/
@[simp]
theorem card_recursiveTree (n : ℕ) : Fintype.card (RecursiveTree n) = n.factorial := by
  induction n with
  | zero => simp [Fintype.card_unique]
  | succ n ih =>
    rw [← Fintype.card_congr attachEquiv, Fintype.card_prod, ih, Fintype.card_fin,
      Nat.factorial_succ, mul_comm]

/-- Discrete measurable space structure `⊤` on `RecursiveTree n`. -/
instance instMeasurableSpace (n : ℕ) : MeasurableSpace (RecursiveTree n) := ⊤

/-- Every subset of `RecursiveTree n` is measurable. -/
instance instDiscreteMeasurableSpace (n : ℕ) : DiscreteMeasurableSpace (RecursiveTree n) :=
  ⟨fun _ ↦ trivial⟩

end Combinatorics

/-! ### Vertex depth, tree depth, and level profile -/

section DepthAndProfile

variable {n : ℕ}

/-- Graph distance $d(v)$ from the root `0` to vertex `v` in `T : RecursiveTree n`. -/
noncomputable def depth (T : RecursiveTree n) (v : Fin (n + 1)) : ℕ := T.graph.dist 0 v

theorem depth_def (T : RecursiveTree n) (v : Fin (n + 1)) : T.depth v = T.graph.dist 0 v := by rfl

@[simp, grind =]
theorem depth_zero (T : RecursiveTree n) : T.depth 0 = 0 := SimpleGraph.dist_self

@[simp, grind =]
theorem root_depth (v : Fin 1) : root.depth v = 0 := by fin_cases v; simp

@[simp]
theorem depth_eq_zero_iff (T : RecursiveTree n) (v : Fin (n + 1)) :
    T.depth v = 0 ↔ v = 0 := by
  rw [depth, (T.isTree.connected 0 v).dist_eq_zero_iff, eq_comm]

@[simp, grind =]
theorem depth_attach_castSucc (T : RecursiveTree n) (u v : Fin (n + 1)) :
    (T.attach u).depth v.castSucc = T.depth v := by
  obtain ⟨p, hp, _⟩ := exists_isPath_support_le T v
  have hlen : T.depth v = p.length := dist_eq_length_of_isPath T.isTree hp
  let hom : T.graph →g (T.attach u).graph := (SimpleGraph.Hom.ofLE le_sup_left).comp
    (SimpleGraph.Embedding.map Fin.castSuccEmb T.graph).toHom
  have hdist := dist_eq_length_of_isPath (T.attach u).isTree
    (hp.map (f := hom) (Fin.castSucc_injective (n + 1)))
  rwa [SimpleGraph.Walk.length_map, ← hlen] at hdist

@[simp, grind =]
theorem depth_attach_last (T : RecursiveTree n) (u : Fin (n + 1)) :
    (T.attach u).depth (Fin.last (n + 1)) = T.depth u + 1 := by
  obtain ⟨p, hp, _⟩ := exists_isPath_support_le T u
  have hlen : T.depth u = p.length := dist_eq_length_of_isPath T.isTree hp
  let hom : T.graph →g (T.attach u).graph := (SimpleGraph.Hom.ofLE le_sup_left).comp
    (SimpleGraph.Embedding.map Fin.castSuccEmb T.graph).toHom
  have hnot : Fin.last (n + 1) ∉ (p.map hom).support := by
    rw [SimpleGraph.Walk.support_map]; rintro hmem
    obtain ⟨w, _, hw⟩ := List.mem_map.mp hmem; exact Fin.castSucc_ne_last w hw
  have hadj : (T.attach u).graph.Adj (hom u) (Fin.last (n + 1)) :=
    (attach_adj_iff T u _ _).mpr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Fin.castSucc_ne_last u⟩)
  have hdist := dist_eq_length_of_isPath (T.attach u).isTree
    ((hp.map (Fin.castSucc_injective (n + 1))).concat hnot hadj)
  rwa [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_map, ← hlen] at hdist

@[simp, grind =]
theorem depth_init (T' : RecursiveTree (n + 1)) (v : Fin (n + 1)) :
    T'.init.depth v = T'.depth v.castSucc := by
  conv_rhs => rw [← T'.attach_init_attachedParent]
  exact (depth_attach_castSucc T'.init T'.attachedParent v).symm

/-- The depth of any vertex `v` in `T : RecursiveTree n` is at most `v.val`. -/
theorem depth_le_val (T : RecursiveTree n) (v : Fin (n + 1)) : T.depth v ≤ v.val := by
  induction n with
  | zero => fin_cases v; simp
  | succ n ih =>
    rw [← T.attach_init_attachedParent]; refine Fin.lastCases ?_ (fun w ↦ ?_) v
    · simp only [depth_attach_last, Fin.val_last]
      exact Nat.succ_le_succ ((ih T.init T.attachedParent).trans
        (Nat.le_of_lt_succ T.attachedParent.isLt))
    · simp only [depth_attach_castSucc, Fin.val_castSucc]; exact ih T.init w

/-- The depth of any vertex in `T : RecursiveTree n` is at most `n`. -/
theorem depth_le (T : RecursiveTree n) (v : Fin (n + 1)) : T.depth v ≤ n :=
  (T.depth_le_val v).trans (Nat.le_of_lt_succ v.isLt)

/-- Maximal depth $d(\mathcal{T})$ of a vertex in `T : RecursiveTree n`. -/
noncomputable def treeDepth (T : RecursiveTree n) : ℕ := (Finset.univ.image T.depth).max' (by simp)

theorem treeDepth_def (T : RecursiveTree n) :
    T.treeDepth = (Finset.univ.image T.depth).max' (by simp) := by
  rfl

/-- Every vertex has depth at most `T.treeDepth`. -/
theorem depth_le_treeDepth (T : RecursiveTree n) (v : Fin (n + 1)) : T.depth v ≤ T.treeDepth :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))

/-- There exists a vertex attaining `T.treeDepth`. -/
theorem exists_depth_eq_treeDepth (T : RecursiveTree n) :
    ∃ v : Fin (n + 1), T.depth v = T.treeDepth := by
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image T.depth) (by simp))
  exact ⟨v, hv⟩

/-- The depth of `T : RecursiveTree n` is at most `n`. -/
theorem treeDepth_le (T : RecursiveTree n) : T.treeDepth ≤ n :=
  Finset.max'_le _ _ _ fun _ hk ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hk; exact T.depth_le v

@[simp, grind =]
theorem root_treeDepth : root.treeDepth = 0 :=
  Nat.eq_zero_of_le_zero root.treeDepth_le

@[simp, grind =]
theorem treeDepth_attach (T : RecursiveTree n) (u : Fin (n + 1)) :
    (T.attach u).treeDepth = max T.treeDepth (T.depth u + 1) := by
  refine le_antisymm (Finset.max'_le _ _ _ fun k hk ↦ ?_) (max_le ?_ ?_)
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hk
    exact Fin.lastCases (by simp) (fun w ↦ by
      simpa using (T.depth_le_treeDepth w).trans (le_max_left _ _)) v
  · obtain ⟨v, hv⟩ := T.exists_depth_eq_treeDepth
    rw [← hv, ← T.depth_attach_castSucc u v]; exact (T.attach u).depth_le_treeDepth v.castSucc
  · rw [← T.depth_attach_last u]; exact (T.attach u).depth_le_treeDepth (Fin.last (n + 1))

/-- Number of vertices $\mathbb{L}_n(k)$ of `T : RecursiveTree n` at depth `k`. -/
noncomputable def levelCount (T : RecursiveTree n) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin (n + 1) ↦ T.depth v = k).card

theorem levelCount_def (T : RecursiveTree n) (k : ℕ) :
    T.levelCount k = (Finset.univ.filter fun v : Fin (n + 1) ↦ T.depth v = k).card := by
  rfl

@[simp, grind =]
theorem root_levelCount (k : ℕ) :
    root.levelCount k = if k = 0 then 1 else 0 := by
  rw [levelCount]; rcases k with _ | k
  · rw [show (Finset.univ.filter fun v : Fin 1 ↦ root.depth v = 0) = {0} by
      ext v; fin_cases v; simp]; simp
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _; fin_cases v; simp

@[simp]
theorem levelCount_zero (T : RecursiveTree n) : T.levelCount 0 = 1 := by
  rw [levelCount, show (Finset.univ.filter fun v : Fin (n + 1) ↦ T.depth v = 0) = {0} by
    ext v; simp [depth_eq_zero_iff], Finset.card_singleton]

/-- There are no vertices at depth strictly exceeding `T.treeDepth`. -/
theorem levelCount_eq_zero_of_treeDepth_lt {T : RecursiveTree n} {k : ℕ} (hk : T.treeDepth < k) :
    T.levelCount k = 0 := by
  rw [levelCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun v _ hv ↦ (hv ▸ T.depth_le_treeDepth v).not_gt hk

/-- Every depth `0 ≤ k ≤ T.treeDepth` is occupied by at least one vertex, and no depth above
`T.treeDepth` is occupied. -/
theorem one_le_levelCount_iff_le_treeDepth (T : RecursiveTree n) (k : ℕ) :
    1 ≤ T.levelCount k ↔ k ≤ T.treeDepth := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨v, hv⟩ := Finset.one_le_card.mp h
    exact (Finset.mem_filter.mp hv).2 ▸ T.depth_le_treeDepth v
  · induction n with
    | zero => rw [eq_root T, root_treeDepth, Nat.le_zero]; rintro rfl; simp
    | succ n ih =>
      intro hk; rw [← T.attach_init_attachedParent, treeDepth_attach] at hk
      by_cases hle : k ≤ T.init.treeDepth
      · obtain ⟨v, hv⟩ := Finset.one_le_card.mp (ih T.init hle)
        refine Finset.one_le_card.mpr ⟨v.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [← depth_init]; exact (Finset.mem_filter.mp hv).2
      · have hdu := T.init.depth_le_treeDepth T.attachedParent
        have hk2 := (le_max_iff.mp hk).resolve_left hle
        refine Finset.one_le_card.mpr
          ⟨Fin.last (n + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        conv_lhs => rw [← T.attach_init_attachedParent]
        rw [depth_attach_last]; omega

/-- Every intermediate depth `0 ≤ k ≤ T.treeDepth` is attained by at least one vertex of `T`. -/
theorem exists_depth_eq_of_le_treeDepth (T : RecursiveTree n) {k : ℕ} (hk : k ≤ T.treeDepth) :
    ∃ v : Fin (n + 1), T.depth v = k := by
  obtain ⟨v, hv⟩ := Finset.one_le_card.mp ((T.one_le_levelCount_iff_le_treeDepth k).mpr hk)
  exact ⟨v, (Finset.mem_filter.mp hv).2⟩

/-- Evolution of the level profile when attaching a new leaf to vertex `u`. -/
theorem levelCount_attach (T : RecursiveTree n) (u : Fin (n + 1)) (k : ℕ) :
    (T.attach u).levelCount k = T.levelCount k + if T.depth u + 1 = k then 1 else 0 := by
  simp only [levelCount, Finset.card_filter, Fin.sum_univ_castSucc, depth_attach_castSucc,
    depth_attach_last]

/-- Decomposition of a vertex sum on `T.attach u` into the sum on `T` plus the new leaf term. -/
theorem sum_attach {α : Type*} [AddCommMonoid α] (T : RecursiveTree n) (u : Fin (n + 1))
    (g : ℕ → α) : ∑ v : Fin (n + 2), g ((T.attach u).depth v) =
      (∑ v : Fin (n + 1), g (T.depth v)) + g (T.depth u + 1) := by
  rw [Fin.sum_univ_castSucc]; simp

/-- Fiberwise summation identity relating `T.levelCount k • g k` and vertex depth sums. -/
theorem sum_levelCount_nsmul {α : Type*} [AddCommMonoid α] (T : RecursiveTree n) (g : ℕ → α) :
    ∑ k ∈ Finset.range (n + 1), T.levelCount k • g k = ∑ v : Fin (n + 1), g (T.depth v) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun v _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (T.depth_le v)))]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.sum_congr rfl (g := fun _ ↦ g k)
      (fun v hv ↦ congrArg g (Finset.mem_filter.mp hv).2),
      Finset.sum_const, levelCount]

/-- Fiberwise summation identity relating `(T.levelCount k : α) * g k` and vertex depth sums. -/
theorem sum_levelCount_mul {α : Type*} [Semiring α] (T : RecursiveTree n) (g : ℕ → α) :
    ∑ k ∈ Finset.range (n + 1), (T.levelCount k : α) * g k = ∑ v : Fin (n + 1), g (T.depth v) := by
  simpa only [nsmul_eq_mul] using T.sum_levelCount_nsmul g

/-- The level counts across depths `0, …, n` sum to `n + 1`. -/
theorem sum_levelCount (T : RecursiveTree n) :
    ∑ k ∈ Finset.range (n + 1), T.levelCount k = n + 1 := by
  simpa using T.sum_levelCount_mul (fun _ : ℕ ↦ (1 : ℕ))

end DepthAndProfile

end RecursiveTree

/-! ### Weight walk $S_n$, boundedness, ergodicity, $Z_n$, $n_0$, and $\mathrm{h}_n$ -/

/-- Logarithmic weight sum $S_n = \sum_{k=0}^{n-1} \log f(k)$, with $S_0 = 0$. -/
noncomputable def logWeightSum (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, Real.log (f k)

theorem logWeightSum_def (f : ℕ → ℝ) (n : ℕ) :
    logWeightSum f n = ∑ k ∈ Finset.range n, Real.log (f k) := by
  rfl

@[simp, grind =]
theorem logWeightSum_zero (f : ℕ → ℝ) : logWeightSum f 0 = 0 := by
  simp [logWeightSum]

@[simp, grind =]
theorem logWeightSum_succ (f : ℕ → ℝ) (n : ℕ) :
    logWeightSum f (n + 1) = logWeightSum f n + Real.log (f n) := by
  simp [logWeightSum, Finset.sum_range_succ]

/-- For positive weights below `d`, $\exp(-S_d) = (\prod_{k=0}^{d-1} f(k))^{-1}$. -/
theorem exp_neg_logWeightSum {f : ℕ → ℝ} {d : ℕ} (hf : ∀ k < d, 0 < f k) :
    Real.exp (-logWeightSum f d) = (∏ k ∈ Finset.range d, f k)⁻¹ := by
  rw [Real.exp_neg, logWeightSum, Real.exp_sum]
  exact congrArg Inv.inv (Finset.prod_congr rfl fun k hk ↦
    Real.exp_log (hf k (Finset.mem_range.mp hk)))

/-- One-step recurrence $\exp(-S_{d+1}) = \exp(-S_d) / f(d)$ whenever $f(d) > 0$. -/
theorem exp_neg_logWeightSum_succ {f : ℕ → ℝ} {d : ℕ} (hfd : 0 < f d) :
    Real.exp (-logWeightSum f (d + 1)) = Real.exp (-logWeightSum f d) / f d := by
  rw [logWeightSum_succ, neg_add_rev, add_comm, ← sub_eq_add_neg, Real.exp_sub, Real.exp_log hfd]

/-- Standing bounded-weight hypothesis: $0 < c$ and $c \le f(k) \le 1 / c$ for all $k$. -/
def IsBoundedWeight (f : ℕ → ℝ) (c : ℝ) : Prop := 0 < c ∧ ∀ k : ℕ, c ≤ f k ∧ f k ≤ 1 / c

@[simp, grind =]
theorem isBoundedWeight_iff {f : ℕ → ℝ} {c : ℝ} :
    IsBoundedWeight f c ↔ 0 < c ∧ ∀ k : ℕ, c ≤ f k ∧ f k ≤ 1 / c :=
  Iff.rfl

/-- Every weight `f k` is strictly positive under `IsBoundedWeight f c`. -/
theorem IsBoundedWeight.pos {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c) (k : ℕ) :
    0 < f k :=
  hf.1.trans_le (hf.2 k).1

/-- Any constant `c` witnessing `IsBoundedWeight f c` satisfies `c ≤ 1`. -/
theorem IsBoundedWeight.le_one {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c) : c ≤ 1 := by
  have hc2 : c * c ≤ 1 := by
    have := mul_le_mul_of_nonneg_left ((hf.2 0).1.trans (hf.2 0).2) hf.1.le
    rwa [mul_one_div_cancel hf.1.ne'] at this
  nlinarith [hf.1]

/-- Ergodic law-of-large-numbers condition $S_n / n \to \ell$ as $n \to \infty$. -/
def HasErgodicLogWeight (f : ℕ → ℝ) (ℓ : ℝ) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ logWeightSum f n / (n : ℝ)) Filter.atTop (nhds ℓ)

@[simp, grind =]
theorem hasErgodicLogWeight_iff {f : ℕ → ℝ} {ℓ : ℝ} :
    HasErgodicLogWeight f ℓ ↔
      Filter.Tendsto (fun n : ℕ ↦ logWeightSum f n / (n : ℝ)) Filter.atTop (nhds ℓ) :=
  Iff.rfl

/-- Centered ergodic log-weights ($\ell = 0$) imply subexponential two-sided bounds on
$\exp(-S_d)$. -/
theorem HasErgodicLogWeight.exp_neg_logWeightSum_bounds {f : ℕ → ℝ}
    (h : HasErgodicLogWeight f 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (1 : ℝ), ∀ d : ℕ,
      C⁻¹ * Real.exp (-ε * (d : ℝ)) ≤ Real.exp (-logWeightSum f d) ∧
        Real.exp (-logWeightSum f d) ≤ C * Real.exp (ε * (d : ℝ)) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h ε hε
  let M : ℝ :=
    (Finset.range (max N 1)).sup' ⟨0, by simp⟩ fun d ↦ |logWeightSum f d| + ε * (d : ℝ)
  have hM0 : 0 ≤ M := by
    simpa using Finset.le_sup' (fun d : ℕ ↦ |logWeightSum f d| + ε * (d : ℝ))
      (by simp : 0 ∈ Finset.range (max N 1))
  refine ⟨Real.exp M, Real.one_le_exp hM0, fun d ↦ ?_⟩
  have habs : |logWeightSum f d| ≤ M + ε * (d : ℝ) := by
    by_cases hd : d < max N 1
    · linarith [Finset.le_sup' (fun k : ℕ ↦ |logWeightSum f k| + ε * (k : ℝ))
        (Finset.mem_range.mpr hd), mul_nonneg hε.le (Nat.cast_nonneg d)]
    · push Not at hd
      have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
        ((le_max_right N 1).trans hd))
      have hdist := hN d ((le_max_left N 1).trans hd)
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hdpos, div_lt_iff₀ hdpos] at hdist
      linarith
  obtain ⟨hl, hu⟩ := abs_le.mp habs
  exact ⟨by rw [← Real.exp_neg, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith),
    by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)⟩

/-- Total weight $Z_n = \sum_{v \in \mathcal{T}_n} f(d(v))$ of `T : RecursiveTree n`. -/
noncomputable def RecursiveTree.totalWeight {n : ℕ} (T : RecursiveTree n) (f : ℕ → ℝ) : ℝ :=
  ∑ v : Fin (n + 1), f (T.depth v)

theorem RecursiveTree.totalWeight_def {n : ℕ} (T : RecursiveTree n) (f : ℕ → ℝ) :
    T.totalWeight f = ∑ v : Fin (n + 1), f (T.depth v) := by
  rfl

@[simp, grind =]
theorem RecursiveTree.totalWeight_root (f : ℕ → ℝ) :
    RecursiveTree.root.totalWeight f = f 0 := by
  simp [RecursiveTree.totalWeight]

@[simp, grind =]
theorem RecursiveTree.totalWeight_attach {n : ℕ} (T : RecursiveTree n)
    (u : Fin (n + 1)) (f : ℕ → ℝ) :
    (T.attach u).totalWeight f = T.totalWeight f + f (T.depth u + 1) :=
  T.sum_attach u f

/-- Express `T.totalWeight f` in terms of the level profile $\mathbb{L}_n(k)$. -/
theorem RecursiveTree.totalWeight_eq_sum_levelCount {n : ℕ} (T : RecursiveTree n) (f : ℕ → ℝ) :
    T.totalWeight f = ∑ k ∈ Finset.range (n + 1), (T.levelCount k : ℝ) * f k :=
  (T.sum_levelCount_mul f).symm

/-- For strictly positive weights `f`, `T.totalWeight f` is strictly positive. -/
theorem RecursiveTree.totalWeight_pos {n : ℕ} (T : RecursiveTree n) {f : ℕ → ℝ}
    (hf : ∀ k, 0 < f k) : 0 < T.totalWeight f :=
  Finset.sum_pos (fun v _ ↦ hf (T.depth v)) Finset.univ_nonempty

/-- Scaling `f` by a constant scales `T.totalWeight` by the same constant. -/
theorem RecursiveTree.totalWeight_const_mul {n : ℕ} (T : RecursiveTree n) (a : ℝ) (f : ℕ → ℝ) :
    T.totalWeight (fun k ↦ a * f k) = a * T.totalWeight f := by
  simp [RecursiveTree.totalWeight, Finset.mul_sum]

/-- Deterministic bounds $c(n + 1) \le Z_n \le (1 / c)(n + 1)$ on `T.totalWeight f`. -/
theorem IsBoundedWeight.totalWeight_bounds {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {n : ℕ} (T : RecursiveTree n) :
    c * ((n : ℝ) + 1) ≤ T.totalWeight f ∧ T.totalWeight f ≤ (1 / c) * ((n : ℝ) + 1) :=
  ⟨by simpa [RecursiveTree.totalWeight, mul_comm] using
      (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ (hf.2 (T.depth v)).1),
   by simpa [RecursiveTree.totalWeight, mul_comm] using
      (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ (hf.2 (T.depth v)).2)⟩

/-- Base time index $n_0 = \lfloor e^2 / c \rfloor + 1$ ensuring $Z_k > e^2$ for all $k \ge n_0$. -/
noncomputable def baseStep (c : ℝ) : ℕ := ⌊Real.exp 2 / c⌋₊ + 1

theorem baseStep_def (c : ℝ) : baseStep c = ⌊Real.exp 2 / c⌋₊ + 1 := by rfl

/-- The base time index `baseStep c` is always at least `1`. -/
theorem one_le_baseStep (c : ℝ) : 1 ≤ baseStep c := Nat.le_add_left 1 _

/-- For `0 < c ≤ 1`, the base time index `baseStep c` is at least `8` since
$e^2 / c \ge e^2 \ge 7$. -/
theorem eight_le_baseStep {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1) : 8 ≤ baseStep c := by
  have hexp : (7 : ℝ) ≤ Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    exact hsum
  have hdiv : (7 : ℝ) ≤ Real.exp 2 / c := (le_div_iff₀ hc₀).mpr (by linarith)
  have hfl : 7 ≤ ⌊Real.exp 2 / c⌋₊ := Nat.le_floor hdiv
  rw [baseStep]
  omega

/-- Under `IsBoundedWeight f c`, the base time index `baseStep c` is at least `8`. -/
theorem IsBoundedWeight.eight_le_baseStep {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c) :
    8 ≤ baseStep c :=
  Papers.arxiv_2607_05366.eight_le_baseStep hf.1 hf.le_one

/-- Under `IsBoundedWeight f c`, for every `k ≥ baseStep c`, $e^2 < Z_k$. -/
theorem IsBoundedWeight.exp_two_lt_totalWeight {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {k : ℕ} (hk : baseStep c ≤ k) (T : RecursiveTree k) : Real.exp 2 < T.totalWeight f := by
  have hfloor : Real.exp 2 / c < ((k : ℝ) + 1) :=
    (show Real.exp 2 / c < (baseStep c : ℝ) by
      rw [baseStep, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _).trans
      (by linarith [show (baseStep c : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hk])
  have hmul : Real.exp 2 < c * ((k : ℝ) + 1) := by
    have := mul_lt_mul_of_pos_left hfloor hf.1
    rwa [mul_div_cancel₀ _ hf.1.ne'] at this
  exact hmul.trans_le (hf.totalWeight_bounds T).1

/-- Random harmonic inverse-weight sum $\mathrm{h}_n = \sum_{k=n_0}^{n-1} 1 / Z_k$. -/
noncomputable def invWeightSum (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Ico (baseStep c) n, 1 / (T k ω).totalWeight f

theorem invWeightSum_def (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) :
    invWeightSum f c T n ω = ∑ k ∈ Finset.Ico (baseStep c) n, 1 / (T k ω).totalWeight f := by
  rfl

@[simp, grind =]
theorem invWeightSum_of_le (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) {n : ℕ} (hn : n ≤ baseStep c) (ω : Ω) :
    invWeightSum f c T n ω = 0 := by
  simp [invWeightSum, Finset.Ico_eq_empty_of_le hn]

/-- One-step increment $\mathrm{h}_{n+1} = \mathrm{h}_n + 1 / Z_n$ for $n \ge n_0$. -/
theorem invWeightSum_succ (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) {n : ℕ} (hn : baseStep c ≤ n) (ω : Ω) :
    invWeightSum f c T (n + 1) ω = invWeightSum f c T n ω + 1 / (T n ω).totalWeight f := by
  rw [invWeightSum, Finset.sum_Ico_succ_top hn, ← invWeightSum]

/-- Nonnegativity of $\mathrm{h}_n$ for strictly positive weight functions. -/
theorem invWeightSum_nonneg {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) : 0 ≤ invWeightSum f c T n ω :=
  Finset.sum_nonneg fun k _ ↦ one_div_nonneg.mpr ((T k ω).totalWeight_pos hf).le

/-- Strict positivity of $\mathrm{h}_n$ for $n > n_0$ under strictly positive weights. -/
theorem invWeightSum_pos {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) {n : ℕ} (hn : baseStep c < n) (ω : Ω) :
    0 < invWeightSum f c T n ω :=
  Finset.sum_pos (fun k _ ↦ one_div_pos.mpr ((T k ω).totalWeight_pos hf))
    (Finset.nonempty_Ico.mpr hn)

/-- Multi-step increment $\mathrm{h}_{n+k} - \mathrm{h}_n = \sum_{j=n}^{n+k-1} 1 / Z_j$ for
$n \ge n_0$. -/
theorem invWeightSum_add_sub (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (j : ℕ) → Ω → RecursiveTree j) {n : ℕ} (hn : baseStep c ≤ n) (k : ℕ) (ω : Ω) :
    invWeightSum f c T (n + k) ω - invWeightSum f c T n ω =
      ∑ j ∈ Finset.Ico n (n + k), 1 / (T j ω).totalWeight f := by
  rw [invWeightSum_def, invWeightSum_def,
    ← Finset.sum_Ico_consecutive _ hn (Nat.le_add_right n k), add_sub_cancel_left]

/-- Deterministic increment bound $0 \le \mathrm{h}_{n+k} - \mathrm{h}_n \le 1 / c$ for
$n \ge n_0$ and $k \le n$. -/
theorem invWeightSum_add_sub_le {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {Ω : Type*} (T : (j : ℕ) → Ω → RecursiveTree j) {n k : ℕ}
    (hn : baseStep c ≤ n) (hk : k ≤ n) (ω : Ω) :
    0 ≤ invWeightSum f c T (n + k) ω - invWeightSum f c T n ω ∧
      invWeightSum f c T (n + k) ω - invWeightSum f c T n ω ≤ 1 / c := by
  rw [invWeightSum_add_sub f c T hn k ω]
  have hc : 0 < c := hf.1
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨Finset.sum_nonneg fun j _ ↦
    one_div_nonneg.mpr ((T j ω).totalWeight_pos hf.pos).le, ?_⟩
  have hterm : ∀ j ∈ Finset.Ico n (n + k),
      1 / (T j ω).totalWeight f ≤ 1 / (c * ((n : ℝ) + 1)) := fun j hj ↦ by
    have hnj : (n : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1
    have hZ : c * ((n : ℝ) + 1) ≤ (T j ω).totalWeight f :=
      (mul_le_mul_of_nonneg_left (by linarith) hc.le).trans (hf.totalWeight_bounds (T j ω)).1
    exact one_div_le_one_div_of_le (mul_pos hc hn1_pos) hZ
  calc ∑ j ∈ Finset.Ico n (n + k), 1 / (T j ω).totalWeight f
      ≤ ∑ _j ∈ Finset.Ico n (n + k), 1 / (c * ((n : ℝ) + 1)) := Finset.sum_le_sum hterm
    _ = (k : ℝ) * (1 / (c * ((n : ℝ) + 1))) := by
        rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) * (1 / (c * ((n : ℝ) + 1))) := by
        have hkn : (k : ℝ) ≤ (n : ℝ) + 1 := by
          linarith [show (k : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hk]
        exact mul_le_mul_of_nonneg_right hkn (by positivity)
    _ = 1 / c := by field_simp [hc.ne', hn1_pos.ne']

/-- Deterministic harmonic sandwich for $\mathrm{h}_n$ in terms of $\sum_{k=n_0}^{n-1} 1 / (k + 1)$.
-/
theorem IsBoundedWeight.invWeightSum_bounds {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) :
    c * ∑ k ∈ Finset.Ico (baseStep c) n, 1 / ((k : ℝ) + 1) ≤ invWeightSum f c T n ω ∧
      invWeightSum f c T n ω ≤
        (1 / c) * ∑ k ∈ Finset.Ico (baseStep c) n, 1 / ((k : ℝ) + 1) := by
  have hc : 0 < c := hf.1
  constructor <;> rw [Finset.mul_sum, invWeightSum] <;> refine Finset.sum_le_sum fun k _ ↦ ?_
  · have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdiv := one_div_le_one_div_of_le ((T k ω).totalWeight_pos hf.pos)
      (hf.totalWeight_bounds (T k ω)).2
    rwa [show 1 / ((1 / c) * ((k : ℝ) + 1)) = c * (1 / ((k : ℝ) + 1)) by
      field_simp [hc.ne', hkpos.ne']] at hdiv
  · have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdiv := one_div_le_one_div_of_le (mul_pos hc hkpos) (hf.totalWeight_bounds (T k ω)).1
    rwa [show 1 / (c * ((k : ℝ) + 1)) = 1 / c * (1 / ((k : ℝ) + 1)) by
      field_simp [hc.ne', hkpos.ne']] at hdiv

/-- Uniform deterministic logarithmic bounds $c \log n - B \le \mathrm{h}_n \le (1 / c) \log n + B$
for $n \ge n_0$. -/
theorem IsBoundedWeight.invWeightSum_log_bounds {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c) :
    ∃ B ≥ (0 : ℝ), ∀ {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) {n : ℕ},
      baseStep c ≤ n → ∀ ω : Ω,
        c * Real.log (n : ℝ) - B ≤ invWeightSum f c T n ω ∧
          invWeightSum f c T n ω ≤ (1 / c) * Real.log (n : ℝ) + B := by
  let n₀ := baseStep c
  have hn₀_one : 1 ≤ n₀ := one_le_baseStep c
  have hlog_nonneg : 0 ≤ Real.log ((n₀ : ℝ) + 1) :=
    Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n₀)
  refine ⟨c * Real.log ((n₀ : ℝ) + 1), mul_nonneg hf.1.le hlog_nonneg,
    fun {Ω} T {n} hn ω ↦ ?_⟩
  have hbounds := hf.invWeightSum_bounds T n ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hn)
  have hH_upper : ∑ k ∈ Finset.Ico n₀ n, 1 / ((k : ℝ) + 1) ≤ Real.log (n : ℝ) := by
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans <|
      (Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) hn).trans_le <|
        sub_le_self _ (Real.log_nonneg (by exact_mod_cast hn₀_one))
    have hk_pos : (0 : ℝ) < (k : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hn₀_one.trans (Finset.mem_Ico.mp hk).1))
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
      field_simp [hk1_pos.ne']; ring
    push_cast; linarith
  have hH_lower : Real.log (n : ℝ) - Real.log ((n₀ : ℝ) + 1) ≤
      ∑ k ∈ Finset.Ico n₀ n, 1 / ((k : ℝ) + 1) := by
    refine (sub_le_sub_right (Real.log_le_log hn_pos (by linarith)) _).trans <|
      (Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) hn).symm.trans_le <|
        Finset.sum_le_sum fun k _ ↦ ?_
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
    rw [Real.log_div hk2_pos.ne' hk1_pos.ne'] at hlog
    have hsub : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
      field_simp [hk1_pos.ne']; ring
    rw [show (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 by push_cast; ring]; linarith
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hH_lower hf.1.le, hbounds.1],
    by linarith [mul_le_mul_of_nonneg_left hH_upper (one_div_nonneg.mpr hf.1.le),
      mul_nonneg hf.1.le hlog_nonneg, hbounds.2]⟩

end Papers.arxiv_2607_05366
