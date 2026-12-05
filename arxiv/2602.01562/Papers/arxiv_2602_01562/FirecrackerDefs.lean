module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Yang, Hong Bian, Xueliang Li, Zhixia
   Yang, Haizheng Yu, "The local antimagic (total) chromatic numbers of firecracker graphs and
   edge-corona product graphs", arXiv:2602.01562 (v1), https://arxiv.org/abs/2602.01562.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic

/-!
# Firecracker Graphs: Canonical Definition, Tree Structure, and Labeling API

This module formalizes the $(n, k)$-firecracker graph $F_{n, k}$ (`firecrackerGraph n k`) from
Section 2 of `arXiv:2602.01562v1`, together with its structural API on canonical `SimpleGraph`
carriers:

- **Vertex and edge structure**: `firecrackerGraph n k : SimpleGraph (Fin n × Option (Fin k))`,
  where `(i, none)` represents $u_{i+1}$ and `(i, some j)` represents $v_{i+1, j+1}$, with star
  edges `u_i v_{i,j}` and spine edges `v_{i,1} v_{i+1,1}` linking index `0 : Fin k` across
  consecutive stars.
- **Boundary isomorphisms**: `firecrackerGraphOneIsoStarGraph` ($F_{1, k} \cong S_k$) and
  `firecrackerGraphOneRightIsoCorona` ($F_{n, 1} \cong P_n \circ \overline{K}_1$).
- **Tree, chromatic, leaf, and edge-count API**: `isTree_firecrackerGraph` (for $1 \le n$ and
  $1 \le k$), `chromaticNumber_firecrackerGraph` ($\chi(F_{n, k}) = 2$),
  `ncard_leafSet_firecrackerGraph` ($n(k - 1)$ leaves for $2 \le n$ and $2 \le k$),
  `firecrackerEdgeEquiv` and `ncard_edgeSet_firecrackerGraph` ($nk + n - 1$ edges), and explicit
  induced-weight formulas `inducedWeight_firecracker_none`, `inducedWeight_firecracker_leaf`, and
  `inducedWeight_firecracker_spine`.

## Main declarations

- `Papers.arxiv_2602_01562.firecrackerGraph`: the $(n, k)$-firecracker graph $F_{n, k}$.
- `Papers.arxiv_2602_01562.firecrackerGraphOneIsoStarGraph`: $F_{1, k} \simeq_g S_k$.
- `Papers.arxiv_2602_01562.firecrackerGraphOneRightIsoCorona`:
  $F_{n, 1} \simeq_g P_n \circ \overline{K}_1$.
- `Papers.arxiv_2602_01562.isTree_firecrackerGraph`: $F_{n, k}$ is a tree for $1 \le n, 1 \le k$.
- `Papers.arxiv_2602_01562.chromaticNumber_firecrackerGraph`: $\chi(F_{n, k}) = 2$ for
  $1 \le n, 1 \le k$.
- `Papers.arxiv_2602_01562.ncard_leafSet_firecrackerGraph`: $F_{n, k}$ has $n(k - 1)$ leaves for
  $2 \le n, 2 \le k$.
- `Papers.arxiv_2602_01562.firecrackerEdgeEquiv`,
  `Papers.arxiv_2602_01562.ncard_edgeSet_firecrackerGraph`,
  `Papers.arxiv_2602_01562.firecrackerEdgeLabeling`,
  `Papers.arxiv_2602_01562.inducedWeight_firecracker_none`,
  `Papers.arxiv_2602_01562.inducedWeight_firecracker_leaf`,
  `Papers.arxiv_2602_01562.inducedWeight_firecracker_spine`.

## Source correspondence

Corresponds to `Antimagic.tex` (`arXiv:2602.01562v1`):
- Lines 91--92, 100, 137--140, 466: definition of $F_{n, k}$, order $n + nk$,
  size $n + nk - 1$, leaf count $n(k - 1)$, tree property, $\chi(F_{n, k}) = 2$, and special cases
  $F_{1, k} \cong S_k$ and $F_{n, 1} \cong P_n \circ \overline{K}_1$.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_01562

open SimpleGraph

/-! ### 1. Definition and Adjacency API of `firecrackerGraph` -/

/-- The **$(n, k)$-firecracker graph** $F_{n, k}$ (`firecrackerGraph n k`), constructed on
`Fin n × Option (Fin k)` by concatenating $n$ copies of the $k$-star $S_k$ by linking the first
leaf `(i, some ⟨0, _⟩)` of consecutive stars along a path of length $n$. Here `(i, none)`
represents the star center $u_{i+1}$ and `(i, some j)` represents $v_{i+1, j+1}$. -/
def firecrackerGraph (n k : ℕ) : SimpleGraph (Fin n × Option (Fin k)) where
  Adj
    | (i₁, none), (i₂, some _) => i₁ = i₂
    | (i₁, some _), (i₂, none) => i₁ = i₂
    | (i₁, some j₁), (i₂, some j₂) =>
        j₁.val = 0 ∧ j₂.val = 0 ∧ (pathGraph n).Adj i₁ i₂
    | (_, none), (_, none) => False
  symm.symm
    | (_, none), (_, none) => id
    | (_, none), (_, some _) => Eq.symm
    | (_, some _), (_, none) => Eq.symm
    | (_, some _), (_, some _) => fun ⟨h1, h2, hp⟩ ↦ ⟨h2, h1, (pathGraph n).adj_symm hp⟩
  loopless.irrefl
    | (_, none) => id
    | (i, some _) => fun ⟨_, _, hp⟩ ↦ (pathGraph n).loopless.irrefl i hp

lemma firecrackerGraph_def (n k : ℕ) :
    (firecrackerGraph n k).Adj = fun x y ↦ match x, y with
      | (i₁, none), (i₂, some _) => i₁ = i₂
      | (i₁, some _), (i₂, none) => i₁ = i₂
      | (i₁, some j₁), (i₂, some j₂) =>
          j₁.val = 0 ∧ j₂.val = 0 ∧ (pathGraph n).Adj i₁ i₂
      | (_, none), (_, none) => False := by
  ext ⟨_, o₁⟩ ⟨_, o₂⟩; cases o₁ <;> cases o₂ <;> simp [firecrackerGraph]

@[simp] lemma firecrackerGraph_adj_none_none {n k : ℕ} {i₁ i₂ : Fin n} :
    ¬ (firecrackerGraph n k).Adj (i₁, none) (i₂, none) := by
  rw [firecrackerGraph_def]; exact id

@[simp, grind =] lemma firecrackerGraph_adj_none_some {n k : ℕ} {i₁ i₂ : Fin n} {j : Fin k} :
    (firecrackerGraph n k).Adj (i₁, none) (i₂, some j) ↔ i₁ = i₂ := by
  rw [firecrackerGraph_def]

@[simp, grind =] lemma firecrackerGraph_adj_some_none {n k : ℕ} {i₁ i₂ : Fin n} {j : Fin k} :
    (firecrackerGraph n k).Adj (i₁, some j) (i₂, none) ↔ i₁ = i₂ := by
  rw [firecrackerGraph_def]

@[simp, grind =] lemma firecrackerGraph_adj_some_some {n k : ℕ} {i₁ i₂ : Fin n} {j₁ j₂ : Fin k} :
    (firecrackerGraph n k).Adj (i₁, some j₁) (i₂, some j₂) ↔
      j₁.val = 0 ∧ j₂.val = 0 ∧ (pathGraph n).Adj i₁ i₂ := by
  rw [firecrackerGraph_def]

/-- Adjacency in `firecrackerGraph n k` is decidable. -/
instance instDecidableRelFirecrackerGraphAdj (n k : ℕ) :
    DecidableRel (firecrackerGraph n k).Adj
  | (_, none), (_, none) => isFalse firecrackerGraph_adj_none_none
  | (i₁, none), (i₂, some j) =>
      decidable_of_iff (i₁ = i₂) (firecrackerGraph_adj_none_some (j := j)).symm
  | (i₁, some j), (i₂, none) =>
      decidable_of_iff (i₁ = i₂) (firecrackerGraph_adj_some_none (j := j)).symm
  | (i₁, some j₁), (i₂, some j₂) =>
      decidable_of_iff (j₁.val = 0 ∧ j₂.val = 0 ∧ (pathGraph n).Adj i₁ i₂)
        firecrackerGraph_adj_some_some.symm

/-- Vertex count of `firecrackerGraph n k`: $|V(F_{n, k})| = n(k + 1) = n + nk$. -/
theorem natCard_vertex_firecrackerGraph (n k : ℕ) :
    Nat.card (Fin n × Option (Fin k)) = n * (k + 1) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
    Fintype.card_fin]

/-! ### 2. Boundary Isomorphisms ($n = 1$ and $k = 1$) -/

/-- For $n = 1$, the firecracker graph $F_{1, k}$ is isomorphic to the $k$-star
`starGraph (none : Option (Fin k))`. -/
def firecrackerGraphOneIsoStarGraph (k : ℕ) :
    firecrackerGraph 1 k ≃g starGraph (none : Option (Fin k)) where
  toFun p := p.2
  invFun o := (0, o)
  left_inv p := Prod.ext (Subsingleton.elim 0 p.1) rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i₁, _ | j₁⟩ <;> rcases y with ⟨i₂, _ | j₂⟩ <;>
      simp [Subsingleton.elim i₁ i₂]

@[simp] lemma firecrackerGraphOneIsoStarGraph_apply (k : ℕ) (p : Fin 1 × Option (Fin k)) :
    firecrackerGraphOneIsoStarGraph k p = p.2 := by
  rw [firecrackerGraphOneIsoStarGraph]; rfl

@[simp] lemma firecrackerGraphOneIsoStarGraph_symm_apply (k : ℕ) (o : Option (Fin k)) :
    (firecrackerGraphOneIsoStarGraph k).symm o = (0, o) := by
  rw [firecrackerGraphOneIsoStarGraph]; rfl

/-- For $k = 1$, the firecracker graph $F_{n, 1}$ is isomorphic to the corona product
`(pathGraph n).corona (⊥ : SimpleGraph Unit)` ($P_n \circ \overline{K}_1$), identifying spine
vertices `(i, some 0)` with base vertices `Sum.inl i` and pendant centers `(i, none)` with
corona leaves `Sum.inr (i, ())`. -/
def firecrackerGraphOneRightIsoCorona (n : ℕ) :
    firecrackerGraph n 1 ≃g (pathGraph n).corona (⊥ : SimpleGraph Unit) where
  toFun
    | (i, some _) => Sum.inl i
    | (i, none) => Sum.inr (i, ())
  invFun
    | Sum.inl i => (i, some 0)
    | Sum.inr (i, _) => (i, none)
  left_inv
    | (_, none) => rfl
    | (_, some j) => by rw [Subsingleton.elim j 0]
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (_, ()) => rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i₁, _ | j₁⟩ <;> rcases y with ⟨i₂, _ | j₂⟩
    · simp
    · simp
    · simp
    · rw [Subsingleton.elim j₁ 0, Subsingleton.elim j₂ 0]; simp

@[simp] lemma firecrackerGraphOneRightIsoCorona_apply_some (n : ℕ) (i : Fin n) (j : Fin 1) :
    firecrackerGraphOneRightIsoCorona n (i, some j) = Sum.inl i := by
  rw [firecrackerGraphOneRightIsoCorona]; rfl

@[simp] lemma firecrackerGraphOneRightIsoCorona_apply_none (n : ℕ) (i : Fin n) :
    firecrackerGraphOneRightIsoCorona n (i, none) = Sum.inr (i, ()) := by
  rw [firecrackerGraphOneRightIsoCorona]; rfl

/-! ### 3. Tree Structure, Chromatic Number, Leaves, and Edge Bijection -/

/-- Every center `(i, none)` is a leaf in `firecrackerGraph n 1`. -/
lemma isLeaf_firecrackerGraph_none_of_one (n : ℕ) (i : Fin n) :
    (firecrackerGraph n 1).IsLeaf (i, none) :=
  ⟨(i, some 0), firecrackerGraph_adj_none_some.mpr rfl, fun ⟨_, o⟩ h ↦ by
    rcases o with _ | j
    · exact absurd h firecrackerGraph_adj_none_none
    · exact Prod.ext (firecrackerGraph_adj_none_some.mp h).symm
        (congrArg Option.some (Subsingleton.elim j 0))⟩

/-- Every non-spine star vertex `(i, some j)` with `j.val ≠ 0` is a leaf in
`firecrackerGraph n k`. -/
theorem isLeaf_firecrackerGraph_some_of_ne_zero {n k : ℕ} (i : Fin n) {j : Fin k}
    (hj : j.val ≠ 0) : (firecrackerGraph n k).IsLeaf (i, some j) :=
  ⟨(i, none), firecrackerGraph_adj_some_none.mpr rfl, fun ⟨_, o⟩ h ↦ by
    rcases o with _ | j'
    · exact Prod.ext (firecrackerGraph_adj_some_none.mp h).symm rfl
    · exact absurd (firecrackerGraph_adj_some_some.mp h).1 hj⟩

private lemma isBridge_of_adj_isLeaf_local {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hv : G.IsLeaf v) : G.IsBridge s(u, v) :=
  isBridge_iff.mpr <| not_reachable_of_neighborSet_right_eq_empty (G.ne_of_adj huv) <| by
    ext w
    simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and, not_not]
    intro hvw; have : w = u := hv.eq_of_adj hvw huv.symm; subst this; exact Sym2.eq_swap

private lemma isBridge_firecracker_none_some {n k : ℕ} (i : Fin n) (j : Fin k) :
    (firecrackerGraph n k).IsBridge s((i, none), (i, some j)) := by
  have hadj : (firecrackerGraph n k).Adj (i, none) (i, some j) :=
    firecrackerGraph_adj_none_some.mpr rfl
  by_cases hj : j.val = 0
  · rw [isBridge_iff]; rintro ⟨p⟩
    let side : Fin n × Option (Fin k) → Bool
      | (i', none) => decide (i' = i)
      | (i', some j') => decide (i' = i ∧ j'.val ≠ 0)
    have hwalk : ∀ {a b : Fin n × Option (Fin k)},
        ((firecrackerGraph n k).deleteEdges
          {s((i, none), (i, some j))}).Walk a b → side a = side b := fun q ↦ by
      induction q with
      | nil => rfl
      | @cons a b _ hstep _ ih =>
        obtain ⟨hadj', hne⟩ := deleteEdges_adj.mp hstep
        have hstep_eq : side a = side b := by
          rcases a with ⟨ia, _ | ja⟩ <;> rcases b with ⟨ib, _ | jb⟩
          · exact absurd hadj' firecrackerGraph_adj_none_none
          · obtain rfl : ia = ib := firecrackerGraph_adj_none_some.mp hadj'
            by_cases hjb : jb.val = 0
            · by_cases hia : ia = i
              · subst hia
                have hjb_eq : jb = j := Fin.ext (by omega)
                subst hjb_eq; exact absurd rfl hne
              · simp [side, hia]
            · simp [side, hjb]
          · obtain rfl : ia = ib := firecrackerGraph_adj_some_none.mp hadj'
            by_cases hja : ja.val = 0
            · by_cases hia : ia = i
              · subst hia
                have hja_eq : ja = j := Fin.ext (by omega)
                subst hja_eq; exact absurd Sym2.eq_swap hne
              · simp [side, hia]
            · simp [side, hja]
          · obtain ⟨hja, hjb, _⟩ := firecrackerGraph_adj_some_some.mp hadj'
            simp [side, hja, hjb]
        exact hstep_eq.trans ih
    have hfalse := hwalk p
    simp [side, hj] at hfalse
  · exact isBridge_of_adj_isLeaf_local hadj (isLeaf_firecrackerGraph_some_of_ne_zero i hj)

/-- For $1 \le n$ and $1 \le k$, the firecracker graph $F_{n, k}$ is a tree. -/
theorem isTree_firecrackerGraph {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (firecrackerGraph n k).IsTree := by
  let z0 : Fin k := ⟨0, hk⟩
  have hpath_conn : (pathGraph n).Connected := (isTree_pathGraph.mpr (by omega)).connected
  have hspine_reach : ∀ i₁ i₂ : Fin n,
      (firecrackerGraph n k).Reachable (i₁, some z0) (i₂, some z0) := fun i₁ i₂ ↦ by
    obtain ⟨p⟩ := hpath_conn.preconnected i₁ i₂
    induction p with
    | nil => exact .refl _
    | @cons a b _ hab _ ih =>
      exact (Adj.reachable (firecrackerGraph_adj_some_some.mpr ⟨rfl, rfl, hab⟩)).trans ih
  have hto_spine : ∀ x : Fin n × Option (Fin k),
      (firecrackerGraph n k).Reachable x (x.1, some z0)
    | (i, none) => Adj.reachable (firecrackerGraph_adj_none_some.mpr rfl)
    | (i, some _) =>
      (Adj.reachable (firecrackerGraph_adj_some_none.mpr rfl)).trans
        (Adj.reachable (firecrackerGraph_adj_none_some.mpr rfl))
  have hconn : (firecrackerGraph n k).Connected :=
    { preconnected := fun x y ↦
        (hto_spine x).trans ((hspine_reach x.1 y.1).trans (hto_spine y).symm)
      nonempty := ⟨(⟨0, hn⟩, none)⟩ }
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun x y hxy ↦ ?_⟩
  rcases x with ⟨i₁, _ | j₁⟩ <;> rcases y with ⟨i₂, _ | j₂⟩
  · exact absurd hxy firecrackerGraph_adj_none_none
  · obtain rfl : i₁ = i₂ := firecrackerGraph_adj_none_some.mp hxy
    exact isBridge_firecracker_none_some i₁ j₂
  · obtain rfl : i₁ = i₂ := firecrackerGraph_adj_some_none.mp hxy
    rw [Sym2.eq_swap]; exact isBridge_firecracker_none_some i₁ j₁
  · obtain ⟨hj₁, hj₂, hp⟩ := firecrackerGraph_adj_some_some.mp hxy
    have hp_br : (pathGraph n).IsBridge s(i₁, i₂) :=
      isAcyclic_iff_forall_adj_isBridge.mp (isTree_pathGraph.mpr (by omega)).isAcyclic hp
    rw [isBridge_iff]; rintro ⟨p⟩
    refine (isBridge_iff.mp hp_br) ?_
    have hproj : ∀ {a b : Fin n × Option (Fin k)},
        ((firecrackerGraph n k).deleteEdges
          {s((i₁, some j₁), (i₂, some j₂))}).Walk a b →
        ((pathGraph n).deleteEdges {s(i₁, i₂)}).Reachable a.1 b.1 := fun q ↦ by
      induction q with
      | nil => exact .refl _
      | @cons a b _ hstep _ ih =>
        obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hstep
        rcases a with ⟨ia, _ | ja⟩ <;> rcases b with ⟨ib, _ | jb⟩
        · exact absurd hadj firecrackerGraph_adj_none_none
        · obtain rfl : ia = ib := firecrackerGraph_adj_none_some.mp hadj; exact ih
        · obtain rfl : ia = ib := firecrackerGraph_adj_some_none.mp hadj; exact ih
        · obtain ⟨hja, hjb, hp'⟩ := firecrackerGraph_adj_some_some.mp hadj
          have hne' : s(ia, ib) ∉ ({s(i₁, i₂)} : Set (Sym2 (Fin n))) := fun heq ↦ hne <| by
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨Prod.ext rfl (congrArg Option.some (Fin.ext (by omega))),
                Prod.ext rfl (congrArg Option.some (Fin.ext (by omega)))⟩
            · exact Or.inr ⟨Prod.ext rfl (congrArg Option.some (Fin.ext (by omega))),
                Prod.ext rfl (congrArg Option.some (Fin.ext (by omega)))⟩
          exact (Adj.reachable (deleteEdges_adj.mpr ⟨hp', hne'⟩)).trans ih
    exact hproj p

/-- For $1 \le n$ and $1 \le k$, the firecracker graph $F_{n, k}$ has chromatic number $2$. -/
theorem chromaticNumber_firecrackerGraph {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (firecrackerGraph n k).chromaticNumber = 2 := by
  rw [chromaticNumber_eq_two_iff]
  refine ⟨(isTree_firecrackerGraph hn hk).isBipartite, fun hbot ↦ ?_⟩
  have hadj : (firecrackerGraph n k).Adj (⟨0, hn⟩, none) (⟨0, hn⟩, some ⟨0, hk⟩) :=
    firecrackerGraph_adj_none_some.mpr rfl
  rw [hbot] at hadj; exact hadj

/-- Exact characterization of leaves in `firecrackerGraph n k` when $2 \le n$ and $2 \le k$:
a vertex is a leaf iff it has the form `(i, some j)` with `j.val ≠ 0`. -/
theorem isLeaf_firecrackerGraph_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (x : Fin n × Option (Fin k)) :
    (firecrackerGraph n k).IsLeaf x ↔ ∃ (i : Fin n) (j : Fin k), j.val ≠ 0 ∧ x = (i, some j) := by
  rcases x with ⟨i, _ | j⟩
  · refine iff_of_false (fun hl ↦ ?_) (by simp)
    have h1 := hl.eq_of_adj (firecrackerGraph_adj_none_some.mpr rfl :
      (firecrackerGraph n k).Adj (i, none) (i, some ⟨0, by omega⟩))
      (firecrackerGraph_adj_none_some.mpr rfl :
        (firecrackerGraph n k).Adj (i, none) (i, some ⟨1, by omega⟩))
    exact absurd (Option.some.inj (Prod.mk.inj h1).2) (by simp [Fin.ext_iff])
  · by_cases hj : j.val = 0
    · refine iff_of_false (fun hl ↦ ?_) (by rintro ⟨_, j', hj', h⟩; cases h; exact hj' hj)
      have ⟨i', hip⟩ : ∃ i' : Fin n, (pathGraph n).Adj i i' :=
        if hi : i.val = 0 then ⟨⟨1, by omega⟩, pathGraph_adj.mpr (Or.inl (by simp [hi]))⟩
        else ⟨⟨i.val - 1, by omega⟩, pathGraph_adj.mpr (Or.inr (by simp; omega))⟩
      have h1 := hl.eq_of_adj (firecrackerGraph_adj_some_none.mpr rfl :
        (firecrackerGraph n k).Adj (i, some j) (i, none))
        (firecrackerGraph_adj_some_some.mpr ⟨hj, rfl, hip⟩ :
          (firecrackerGraph n k).Adj (i, some j) (i', some ⟨0, by omega⟩))
      exact Option.some_ne_none _ (Prod.mk.inj h1).2.symm
    · exact iff_of_true (isLeaf_firecrackerGraph_some_of_ne_zero i hj) ⟨i, j, hj, rfl⟩

/-- For $2 \le n$ and $2 \le k$, the firecracker graph $F_{n, k}$ has $n(k - 1)$ leaves. -/
theorem ncard_leafSet_firecrackerGraph {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (firecrackerGraph n k).leafSet.ncard = n * (k - 1) := by
  let emb : Fin n × Fin (k - 1) → Fin n × Option (Fin k) :=
    fun p ↦ (p.1, some ⟨p.2.val + 1, by omega⟩)
  have hemb_inj : Function.Injective emb := fun p₁ p₂ h ↦ by
    obtain ⟨hi, hs⟩ := Prod.mk.inj h
    have hjv : p₁.2.val + 1 = p₂.2.val + 1 := Fin.mk.inj (Option.some.inj hs)
    exact Prod.ext hi (Fin.ext (Nat.add_right_cancel hjv))
  have hset : (firecrackerGraph n k).leafSet = emb '' Set.univ := by
    ext x; rw [mem_leafSet_iff, isLeaf_firecrackerGraph_iff hn hk]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, j, hj, rfl⟩
      exact ⟨(i, ⟨j.val - 1, by omega⟩), Set.mem_univ _,
        Prod.ext rfl (congrArg Option.some (Fin.ext (by dsimp [emb]; omega)))⟩
    · rintro ⟨⟨i, j⟩, _, rfl⟩
      exact ⟨i, ⟨j.val + 1, by omega⟩, by simp, rfl⟩
  rw [hset, Set.ncard_image_of_injective _ hemb_inj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-! ### 4. Explicit Edge Indexing, Bijective Labelings, and Induced Weights -/

/-- Canonical edge constructor for star edge $u_i v_{i, j}$ (`(i, none)` to `(i, some j)`) in
`firecrackerGraph n k`. -/
def firecrackerStarEdge {n k : ℕ} (i : Fin n) (j : Fin k) : (firecrackerGraph n k).edgeSet :=
  ⟨s((i, none), (i, some j)),
    (firecrackerGraph n k).mem_edgeSet.mpr (firecrackerGraph_adj_none_some.mpr rfl)⟩

@[simp] lemma firecrackerStarEdge_val {n k : ℕ} (i : Fin n) (j : Fin k) :
    (firecrackerStarEdge i j).val = s((i, none), (i, some j)) := by
  rw [firecrackerStarEdge]

/-- Canonical edge constructor for spine edge $v_{i, 1} v_{i+1, 1}$ in `firecrackerGraph n k`
when $1 \le k$. -/
def firecrackerSpineEdge {n k : ℕ} (hk : 1 ≤ k) (s : Fin (n - 1)) :
    (firecrackerGraph n k).edgeSet :=
  ⟨s((⟨s.val, by omega⟩, some ⟨0, hk⟩), (⟨s.val + 1, by omega⟩, some ⟨0, hk⟩)),
    (firecrackerGraph n k).mem_edgeSet.mpr
      (firecrackerGraph_adj_some_some.mpr ⟨rfl, rfl, pathGraph_adj.mpr (Or.inl rfl)⟩)⟩

@[simp] lemma firecrackerSpineEdge_val {n k : ℕ} (hk : 1 ≤ k) (s : Fin (n - 1)) :
    (firecrackerSpineEdge hk s).val =
      s((⟨s.val, by omega⟩, some ⟨0, hk⟩), (⟨s.val + 1, by omega⟩, some ⟨0, hk⟩)) := by
  rw [firecrackerSpineEdge]

/-- Canonical bijection `(Fin n × Fin k) ⊕ Fin (n - 1) ≃ (firecrackerGraph n k).edgeSet` when
$1 \le k$, decomposing edges into the $nk$ star edges $u_i v_{i,j}$ and the $n - 1$ spine edges
$v_{i,1} v_{i+1,1}$. -/
noncomputable def firecrackerEdgeEquiv {n k : ℕ} (hk : 1 ≤ k) :
    (Fin n × Fin k) ⊕ Fin (n - 1) ≃ (firecrackerGraph n k).edgeSet :=
  Equiv.ofBijective
    (Sum.elim (fun p ↦ firecrackerStarEdge p.1 p.2) (firecrackerSpineEdge hk)) <| by
    refine ⟨fun a b hab ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hv : (Sum.elim (fun p : Fin n × Fin k ↦ firecrackerStarEdge p.1 p.2)
          (firecrackerSpineEdge hk) a).val =
          (Sum.elim (fun p : Fin n × Fin k ↦ firecrackerStarEdge p.1 p.2)
            (firecrackerSpineEdge hk) b).val := congrArg Subtype.val hab
      rcases a with ⟨i₁, j₁⟩ | s₁ <;> rcases b with ⟨i₂, j₂⟩ | s₂ <;>
        simp only [Sum.elim_inl, Sum.elim_inr, firecrackerStarEdge_val,
          firecrackerSpineEdge_val, Sym2.eq_iff] at hv
      · rcases hv with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact congrArg Sum.inl (Prod.ext (Prod.mk.inj h1).1
            (Option.some.inj (Prod.mk.inj h2).2))
        · exact absurd (Prod.mk.inj h1).2.symm (Option.some_ne_none _)
      · exfalso
        rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          exact Option.some_ne_none _ (Prod.mk.inj h1).2.symm
      · exfalso
        rcases hv with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Option.some_ne_none _ (Prod.mk.inj h1).2
        · exact Option.some_ne_none _ (Prod.mk.inj h2).2
      · rcases hv with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have hs : s₁.val = s₂.val := Fin.mk.inj (Prod.mk.inj h1).1
          exact congrArg Sum.inr (Fin.ext hs)
        · have hs1 : s₁.val = s₂.val + 1 := Fin.mk.inj (Prod.mk.inj h1).1
          have hs2 : s₁.val + 1 = s₂.val := Fin.mk.inj (Prod.mk.inj h2).1
          omega
    · induction e using Sym2.ind with | _ x y =>
        have hadj := (firecrackerGraph n k).mem_edgeSet.mp he
        rcases x with ⟨i₁, _ | j₁⟩ <;> rcases y with ⟨i₂, _ | j₂⟩
        · exact absurd hadj firecrackerGraph_adj_none_none
        · obtain rfl : i₁ = i₂ := firecrackerGraph_adj_none_some.mp hadj
          exact ⟨Sum.inl (i₁, j₂), Subtype.ext (firecrackerStarEdge_val i₁ j₂)⟩
        · obtain rfl : i₁ = i₂ := firecrackerGraph_adj_some_none.mp hadj
          exact ⟨Sum.inl (i₁, j₁),
            Subtype.ext ((firecrackerStarEdge_val i₁ j₁).trans Sym2.eq_swap)⟩
        · obtain ⟨hj₁, hj₂, hp⟩ := firecrackerGraph_adj_some_some.mp hadj
          have hj₁' : j₁ = ⟨0, hk⟩ := Fin.ext hj₁
          have hj₂' : j₂ = ⟨0, hk⟩ := Fin.ext hj₂
          subst hj₁' hj₂'
          rcases pathGraph_adj.mp hp with h12 | h21
          · refine ⟨Sum.inr ⟨i₁.val, by omega⟩, Subtype.ext ?_⟩
            rw [Sum.elim_inr, firecrackerSpineEdge_val]
            have h1 : (⟨i₁.val, by omega⟩ : Fin n) = i₁ := Fin.ext rfl
            have h2 : (⟨i₁.val + 1, by omega⟩ : Fin n) = i₂ := Fin.ext h12
            rw [h1, h2]
          · refine ⟨Sum.inr ⟨i₂.val, by omega⟩, Subtype.ext ?_⟩
            rw [Sum.elim_inr, firecrackerSpineEdge_val]
            have h1 : (⟨i₂.val, by omega⟩ : Fin n) = i₂ := Fin.ext rfl
            have h2 : (⟨i₂.val + 1, by omega⟩ : Fin n) = i₁ := Fin.ext h21
            rw [h1, h2, Sym2.eq_swap]

@[simp] lemma firecrackerEdgeEquiv_inl {n k : ℕ} (hk : 1 ≤ k) (i : Fin n) (j : Fin k) :
    firecrackerEdgeEquiv hk (Sum.inl (i, j)) = firecrackerStarEdge i j := by
  rw [firecrackerEdgeEquiv]; rfl

@[simp] lemma firecrackerEdgeEquiv_inr {n k : ℕ} (hk : 1 ≤ k) (s : Fin (n - 1)) :
    firecrackerEdgeEquiv hk (Sum.inr s) = firecrackerSpineEdge hk s := by
  rw [firecrackerEdgeEquiv]; rfl

/-- Edge count of `firecrackerGraph n k` for $1 \le n$ and $1 \le k$:
$|E(F_{n, k})| = n k + n - 1$. -/
theorem ncard_edgeSet_firecrackerGraph {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (firecrackerGraph n k).edgeSet.ncard = n * k + n - 1 := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (firecrackerEdgeEquiv hk), Nat.card_sum,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- Construct an edge labeling of `firecrackerGraph n k` ($1 \le k$) from explicit star-edge
labels `fStar i j` ($u_i v_{i,j}$) and spine-edge labels `fSpine s` ($v_{s,1} v_{s+1,1}$). -/
noncomputable def firecrackerEdgeLabeling {n k : ℕ} {M : Type*} (hk : 1 ≤ k)
    (fStar : Fin n → Fin k → M) (fSpine : Fin (n - 1) → M) :
    (firecrackerGraph n k).EdgeLabeling M :=
  Sum.elim (fun p ↦ fStar p.1 p.2) fSpine ∘ (firecrackerEdgeEquiv hk).symm

lemma firecrackerEdgeLabeling_def {n k : ℕ} {M : Type*} (hk : 1 ≤ k)
    (fStar : Fin n → Fin k → M) (fSpine : Fin (n - 1) → M) :
    (firecrackerEdgeLabeling hk fStar fSpine : (firecrackerGraph n k).edgeSet → M) =
      Sum.elim (fun p ↦ fStar p.1 p.2) fSpine ∘ (firecrackerEdgeEquiv hk).symm := by
  rw [firecrackerEdgeLabeling]

@[simp] lemma firecrackerEdgeLabeling_star {n k : ℕ} {M : Type*} (hk : 1 ≤ k)
    (fStar : Fin n → Fin k → M) (fSpine : Fin (n - 1) → M) (i : Fin n) (j : Fin k) :
    (firecrackerEdgeLabeling hk fStar fSpine : (firecrackerGraph n k).edgeSet → M)
      (firecrackerStarEdge i j) = fStar i j := by
  rw [firecrackerEdgeLabeling_def, Function.comp_apply, ← firecrackerEdgeEquiv_inl hk i j,
    Equiv.symm_apply_apply]; rfl

@[simp] lemma firecrackerEdgeLabeling_spine {n k : ℕ} {M : Type*} (hk : 1 ≤ k)
    (fStar : Fin n → Fin k → M) (fSpine : Fin (n - 1) → M) (s : Fin (n - 1)) :
    (firecrackerEdgeLabeling hk fStar fSpine : (firecrackerGraph n k).edgeSet → M)
      (firecrackerSpineEdge hk s) = fSpine s := by
  rw [firecrackerEdgeLabeling_def, Function.comp_apply, ← firecrackerEdgeEquiv_inr hk s,
    Equiv.symm_apply_apply]; rfl

/-- Bijectivity criterion for `firecrackerEdgeLabeling hk fStar fSpine`: it is a bijective edge
labeling of $F_{n, k}$ ($1 \le n, 1 \le k$) iff `Sum.elim (fun p ↦ fStar p.1 p.2) fSpine` bijects
`Set.univ` onto `Set.Icc 1 (n * k + n - 1)`. -/
theorem isBijectiveEdgeLabeling_firecrackerEdgeLabeling_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (fStar : Fin n → Fin k → ℕ) (fSpine : Fin (n - 1) → ℕ) :
    (firecrackerGraph n k).IsBijectiveEdgeLabeling (firecrackerEdgeLabeling hk fStar fSpine) ↔
      Set.BijOn (Sum.elim (fun p : Fin n × Fin k ↦ fStar p.1 p.2) fSpine)
        Set.univ (Set.Icc 1 (n * k + n - 1)) := by
  rw [isBijectiveEdgeLabeling_iff, ncard_edgeSet_firecrackerGraph hn hk,
    firecrackerEdgeLabeling_def]
  let g := Sum.elim (fun p : Fin n × Fin k ↦ fStar p.1 p.2) fSpine
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (firecrackerEdgeEquiv hk).symm.bijective.bijOn_univ⟩
  have h' := h.comp (firecrackerEdgeEquiv hk).bijective.bijOn_univ
  rwa [show (g ∘ (firecrackerEdgeEquiv hk).symm) ∘ firecrackerEdgeEquiv hk = g from
    funext fun x ↦ congrArg g ((firecrackerEdgeEquiv hk).symm_apply_apply x)] at h'

/-- Sufficient condition for `Set.BijOn φ Set.univ (Set.Icc 1 m)` on a finite domain of exact
cardinality `m`: every value lies in `[1, m]` and `φ` is injective. -/
theorem bijOn_Icc_of_mapsTo_of_inj {α : Type*} [Fintype α] {m : ℕ} (hcard : Fintype.card α = m)
    {φ : α → ℕ} (hmap : ∀ a, 1 ≤ φ a ∧ φ a ≤ m) (hinj : Function.Injective φ) :
    Set.BijOn φ Set.univ (Set.Icc 1 m) := by
  refine ⟨fun a _ ↦ hmap a, hinj.injOn, fun y hy ↦ ?_⟩
  let φ' : α → Finset.Icc 1 m := fun a ↦ ⟨φ a, Finset.mem_Icc.mpr (hmap a)⟩
  have hφ'_inj : Function.Injective φ' := fun a b h ↦ hinj (congrArg Subtype.val h)
  have hcard_eq : Fintype.card α = Fintype.card (Finset.Icc 1 m) := by
    rw [Fintype.card_coe, Nat.card_Icc]; omega
  obtain ⟨a, ha⟩ := (Fintype.bijective_iff_injective_and_card φ').mpr ⟨hφ'_inj, hcard_eq⟩ |>.2
    ⟨y, Finset.mem_Icc.mpr hy⟩
  exact ⟨a, Set.mem_univ a, congrArg Subtype.val ha⟩

/-- Induced vertex weight of a star center `(i, none)` under `firecrackerEdgeLabeling`:
$\omega(u_i) = \sum_{j} f(u_i v_{i,j})$. -/
theorem inducedWeight_firecracker_none {n k : ℕ} {M : Type*} [AddCommMonoid M] (hk : 1 ≤ k)
    (fStar : Fin n → Fin k → M) (fSpine : Fin (n - 1) → M) (i : Fin n) :
    (firecrackerGraph n k).inducedWeight (firecrackerEdgeLabeling hk fStar fSpine) (i, none) =
      ∑ j : Fin k, fStar i j := by
  classical
  let G := firecrackerGraph n k
  rw [inducedWeight_eq_sum_neighborFinset]
  refine (Finset.sum_bij
    (fun j _ ↦ (⟨(i, some j), (mem_neighborFinset G (i, none) (i, some j)).mpr
      (firecrackerGraph_adj_none_some.mpr rfl)⟩ : ↥(G.neighborFinset (i, none))))
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Option.some.inj (Prod.mk.inj (congrArg Subtype.val h)).2)
    (fun ⟨⟨i', o⟩, hw⟩ _ ↦ by
      have hadj := (mem_neighborFinset G (i, none) (i', o)).mp hw
      rcases o with _ | j
      · exact absurd hadj firecrackerGraph_adj_none_none
      · obtain rfl : i = i' := firecrackerGraph_adj_none_some.mp hadj
        exact ⟨j, Finset.mem_univ j, rfl⟩)
    (fun j _ ↦ by
      have heq : ∀ h, (⟨s((i, none), (i, some j)), h⟩ : G.edgeSet) = firecrackerStarEdge i j :=
        fun _ ↦ Subtype.ext (firecrackerStarEdge_val i j).symm
      dsimp only; rw [heq, firecrackerEdgeLabeling_star])).symm

/-- Induced vertex weight of a non-spine leaf `(i, some j)` (`j.val ≠ 0`) under
`firecrackerEdgeLabeling`: $\omega(v_{i,j}) = f(u_i v_{i,j})$. -/
theorem inducedWeight_firecracker_leaf {n k : ℕ} {M : Type*} [AddCommMonoid M] (hk : 1 ≤ k)
    (fStar : Fin n → Fin k → M) (fSpine : Fin (n - 1) → M) (i : Fin n) {j : Fin k}
    (hj : j.val ≠ 0) :
    (firecrackerGraph n k).inducedWeight (firecrackerEdgeLabeling hk fStar fSpine) (i, some j) =
      fStar i j := by
  have hadj : (firecrackerGraph n k).Adj (i, some j) (i, none) :=
    firecrackerGraph_adj_some_none.mpr rfl
  rw [inducedWeight_of_isLeaf _ (isLeaf_firecrackerGraph_some_of_ne_zero i hj) hadj]
  have heq : (⟨s((i, some j), (i, none)), (firecrackerGraph n k).mem_edgeSet.mpr hadj⟩ :
      (firecrackerGraph n k).edgeSet) = firecrackerStarEdge i j :=
    Subtype.ext (Sym2.eq_swap.trans (firecrackerStarEdge_val i j).symm)
  change (firecrackerEdgeLabeling hk fStar fSpine : (firecrackerGraph n k).edgeSet → M) _ = _
  rw [heq, firecrackerEdgeLabeling_star]

/-- Induced vertex weight of a spine vertex `(i, some ⟨0, hk⟩)` under `firecrackerEdgeLabeling`:
sum of $f(u_i v_{i,1})$ plus the incident left/right spine edge labels (when present). -/
theorem inducedWeight_firecracker_spine {n k : ℕ} {M : Type*} [AddCommMonoid M] (hk : 1 ≤ k)
    (fStar : Fin n → Fin k → M) (fSpine : Fin (n - 1) → M) (i : Fin n) :
    (firecrackerGraph n k).inducedWeight
        (firecrackerEdgeLabeling hk fStar fSpine) (i, some ⟨0, hk⟩) =
      fStar i ⟨0, hk⟩ +
        (if hi0 : 0 < i.val then fSpine ⟨i.val - 1, by omega⟩ else 0) +
        (if hi1 : i.val + 1 < n then fSpine ⟨i.val, by omega⟩ else 0) := by
  classical
  let G := firecrackerGraph n k
  let f₀ : G.edgeSet → M := firecrackerEdgeLabeling hk fStar fSpine
  let v₀ : Fin n × Option (Fin k) := (i, some ⟨0, hk⟩)
  rw [inducedWeight_eq_sum_neighborFinset]
  change ∑ w ∈ (G.neighborFinset v₀).attach,
    f₀ ⟨s(v₀, w.1), G.mem_edgeSet.mpr ((mem_neighborFinset G v₀ w.1).mp w.2)⟩ = _
  let wStar : Fin n × Option (Fin k) := (i, none)
  have hstar_val : ∀ h : s(v₀, wStar) ∈ G.edgeSet, f₀ ⟨s(v₀, wStar), h⟩ = fStar i ⟨0, hk⟩ :=
    fun h ↦ by
      have heq : (⟨s(v₀, wStar), h⟩ : G.edgeSet) = firecrackerStarEdge i ⟨0, hk⟩ :=
        Subtype.ext (Sym2.eq_swap.trans (firecrackerStarEdge_val i ⟨0, hk⟩).symm)
      rw [heq]; exact firecrackerEdgeLabeling_star hk fStar fSpine i ⟨0, hk⟩
  by_cases hi0 : 0 < i.val <;> by_cases hi1 : i.val + 1 < n
  · let wL : Fin n × Option (Fin k) := (⟨i.val - 1, by omega⟩, some ⟨0, hk⟩)
    let wR : Fin n × Option (Fin k) := (⟨i.val + 1, by omega⟩, some ⟨0, hk⟩)
    have hn_eq : G.neighborFinset v₀ = {wStar, wL, wR} := by
      ext ⟨i', o⟩; rw [mem_neighborFinset]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases o with _ | j'
      · simp [G, v₀, wStar, wL, wR, eq_comm]
      · simp only [G, v₀, firecrackerGraph_adj_some_some, true_and, pathGraph_adj, wStar, wL, wR,
          Prod.mk.injEq, reduceCtorEq, and_false, Option.some.injEq, false_or]
        refine ⟨fun ⟨hj', hp⟩ ↦ ?_, fun h ↦ ?_⟩
        · have hj'_eq : j' = ⟨0, hk⟩ := Fin.ext hj'
          subst hj'_eq
          rcases hp with hp1 | hp2
          · exact Or.inr ⟨Fin.ext hp1.symm, rfl⟩
          · exact Or.inl ⟨Fin.ext (by dsimp [wL]; omega), rfl⟩
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨rfl, Or.inr (by dsimp; omega)⟩
          · exact ⟨rfl, Or.inl rfl⟩
    have h12 : wStar ≠ wL := by simp [wStar, wL]
    have h13 : wStar ≠ wR := by simp [wStar, wR]
    have h23 : wL ≠ wR := fun h ↦ by have := Fin.mk.inj (Prod.mk.inj h).1; omega
    have hatt : (G.neighborFinset v₀).attach =
        {⟨wStar, by rw [hn_eq]; simp⟩, ⟨wL, by rw [hn_eq]; simp⟩, ⟨wR, by rw [hn_eq]; simp⟩} := by
      ext ⟨w, hw⟩; rw [hn_eq] at hw; simpa [Subtype.mk.injEq] using hw
    rw [hatt, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair (by simp [h23])]
    simp only [hi0, hi1, ↓reduceDIte]
    have hfL : ∀ h : s(v₀, wL) ∈ G.edgeSet, f₀ ⟨s(v₀, wL), h⟩ = fSpine ⟨i.val - 1, by omega⟩ :=
      fun h ↦ by
        have heq : (⟨s(v₀, wL), h⟩ : G.edgeSet) =
            firecrackerSpineEdge hk ⟨i.val - 1, by omega⟩ := by
          apply Subtype.ext; change s(v₀, wL) = (firecrackerSpineEdge hk ⟨i.val - 1, by omega⟩).val
          rw [firecrackerSpineEdge_val]
          have hv₀ : v₀ = (⟨(i.val - 1) + 1, by omega⟩, some ⟨0, hk⟩) :=
            Prod.ext (Fin.ext (by dsimp [v₀]; omega)) rfl
          rw [hv₀]; exact Sym2.eq_swap
        rw [heq]; exact firecrackerEdgeLabeling_spine hk fStar fSpine _
    have hfR : ∀ h : s(v₀, wR) ∈ G.edgeSet, f₀ ⟨s(v₀, wR), h⟩ = fSpine ⟨i.val, by omega⟩ :=
      fun h ↦ by
        have heq : (⟨s(v₀, wR), h⟩ : G.edgeSet) = firecrackerSpineEdge hk ⟨i.val, by omega⟩ := by
          apply Subtype.ext; change s(v₀, wR) = (firecrackerSpineEdge hk ⟨i.val, by omega⟩).val
          rw [firecrackerSpineEdge_val]
        rw [heq]; exact firecrackerEdgeLabeling_spine hk fStar fSpine _
    rw [hstar_val, hfL, hfR, add_assoc]
  · let wL : Fin n × Option (Fin k) := (⟨i.val - 1, by omega⟩, some ⟨0, hk⟩)
    have hn_eq : G.neighborFinset v₀ = {wStar, wL} := by
      ext ⟨i', o⟩; rw [mem_neighborFinset]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases o with _ | j'
      · simp [G, v₀, wStar, wL, eq_comm]
      · simp only [G, v₀, firecrackerGraph_adj_some_some, true_and, pathGraph_adj, wStar, wL,
          Prod.mk.injEq, reduceCtorEq, and_false, Option.some.injEq, false_or]
        refine ⟨fun ⟨hj', hp⟩ ↦ ?_, ?_⟩
        · have := i'.isLt
          rcases hp with hp1 | hp2
          · omega
          · exact ⟨Fin.ext (by dsimp [wL]; omega), Fin.ext hj'⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inr (by dsimp [wL]; omega)⟩
    have hatt : (G.neighborFinset v₀).attach =
        {⟨wStar, by rw [hn_eq]; simp⟩, ⟨wL, by rw [hn_eq]; simp⟩} := by
      ext ⟨w, hw⟩; rw [hn_eq] at hw; simpa [Subtype.mk.injEq] using hw
    rw [hatt, Finset.sum_pair (by simp [wStar, wL])]
    simp only [hi0, hi1, ↓reduceDIte, add_zero]
    have hfL : ∀ h : s(v₀, wL) ∈ G.edgeSet, f₀ ⟨s(v₀, wL), h⟩ = fSpine ⟨i.val - 1, by omega⟩ :=
      fun h ↦ by
        have heq : (⟨s(v₀, wL), h⟩ : G.edgeSet) =
            firecrackerSpineEdge hk ⟨i.val - 1, by omega⟩ := by
          apply Subtype.ext; change s(v₀, wL) = (firecrackerSpineEdge hk ⟨i.val - 1, by omega⟩).val
          rw [firecrackerSpineEdge_val]
          have hv₀ : v₀ = (⟨(i.val - 1) + 1, by omega⟩, some ⟨0, hk⟩) :=
            Prod.ext (Fin.ext (by dsimp [v₀]; omega)) rfl
          rw [hv₀]; exact Sym2.eq_swap
        rw [heq]; exact firecrackerEdgeLabeling_spine hk fStar fSpine _
    rw [hstar_val, hfL]
  · let wR : Fin n × Option (Fin k) := (⟨i.val + 1, by omega⟩, some ⟨0, hk⟩)
    have hn_eq : G.neighborFinset v₀ = {wStar, wR} := by
      ext ⟨i', o⟩; rw [mem_neighborFinset]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases o with _ | j'
      · simp [G, v₀, wStar, wR, eq_comm]
      · simp only [G, v₀, firecrackerGraph_adj_some_some, true_and, pathGraph_adj, wStar, wR,
          Prod.mk.injEq, reduceCtorEq, and_false, Option.some.injEq, false_or]
        refine ⟨fun ⟨hj', hp⟩ ↦ ?_, ?_⟩
        · rcases hp with hp1 | hp2
          · exact ⟨Fin.ext hp1.symm, Fin.ext hj'⟩
          · omega
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inl rfl⟩
    have hatt : (G.neighborFinset v₀).attach =
        {⟨wStar, by rw [hn_eq]; simp⟩, ⟨wR, by rw [hn_eq]; simp⟩} := by
      ext ⟨w, hw⟩; rw [hn_eq] at hw; simpa [Subtype.mk.injEq] using hw
    rw [hatt, Finset.sum_pair (by simp [wStar, wR])]
    simp only [hi0, hi1, ↓reduceDIte, add_zero]
    have hfR : ∀ h : s(v₀, wR) ∈ G.edgeSet, f₀ ⟨s(v₀, wR), h⟩ = fSpine ⟨i.val, by omega⟩ :=
      fun h ↦ by
        have heq : (⟨s(v₀, wR), h⟩ : G.edgeSet) = firecrackerSpineEdge hk ⟨i.val, by omega⟩ := by
          apply Subtype.ext; change s(v₀, wR) = (firecrackerSpineEdge hk ⟨i.val, by omega⟩).val
          rw [firecrackerSpineEdge_val]
        rw [heq]; exact firecrackerEdgeLabeling_spine hk fStar fSpine _
    rw [hstar_val, hfR]
  · have hn_eq : G.neighborFinset v₀ = {wStar} := by
      ext ⟨i', o⟩; rw [mem_neighborFinset]; simp only [Finset.mem_singleton]
      rcases o with _ | j'
      · simp [G, v₀, wStar, eq_comm]
      · simp only [G, v₀, firecrackerGraph_adj_some_some, pathGraph_adj, wStar,
          Prod.mk.injEq, reduceCtorEq, and_false, iff_false]
        rintro ⟨_, _, hp1 | hp2⟩ <;> [have := i'.isLt; skip] <;> omega
    have hatt : (G.neighborFinset v₀).attach = {⟨wStar, by rw [hn_eq]; simp⟩} := by
      ext ⟨w, hw⟩; rw [hn_eq] at hw; simpa [Subtype.mk.injEq] using hw
    rw [hatt, Finset.sum_singleton]
    simp only [hi0, hi1, ↓reduceDIte, add_zero]
    exact hstar_val _

end Papers.arxiv_2602_01562
