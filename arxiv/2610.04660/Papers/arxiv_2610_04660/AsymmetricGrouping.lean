module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaokun Feng, Hui Lei, Zijian
   Ren, "The asymptotic maximum oriented diameter of graphs", arXiv:2610.04660,
   https://arxiv.org/abs/2610.04660. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04660.Defs
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Asymmetric Grouping Lemma for Rooted Spanning Trees

Formalizes the Asymmetric Grouping Lemma (`lem:asymmetric`) from Ai, Feng, Lei, and Ren,
*The asymptotic maximum oriented diameter of graphs* (`arXiv:2610.04660`). Given a connected
bridgeless graph `H` on at least two vertices, a spanning tree `U` rooted at `z` whose
fundamental cycles all contain `z` and have length at most `L`, and a `3`-coloring `lam` of
the branches of `U - z` that separates non-tree chords not incident with `z`, the lemma produces
a strongly oriented spanning subgraph `K ≤ H` with `D_K.dist x z ≤ L - 1`,
`D_K.dist z x ≤ 2 * (L - 1)`, and `D_K.diam ≤ 3 * (L - 1)`.

## Main declarations

- `Papers.arxiv_2610_04660.IsGroupTwoChord`, `Papers.arxiv_2610_04660.IsGroupOneChord`:
  partition of co-tree chords into Group 2 (joining branches with labels `1` and `2`) and
  Group 1 (all remaining chords).
- `Papers.arxiv_2610_04660.groupOneDigraph`, `Papers.arxiv_2610_04660.groupTwoDigraph`:
  consistent orientations `D₁` and `D₂` of the fundamental-cycle unions `J₁` and `J₂`.
- `Papers.arxiv_2610_04660.groupOneSupport`: vertex set `S` spanned by `J₁` (together with `z`).
- `Papers.arxiv_2610_04660.asymmetricDigraph`: combined oriented digraph `D_K` keeping all arcs of
  `D₁` and adding arcs of `D₂` with at least one endpoint outside `S`.
- `Papers.arxiv_2610_04660.asymmetric_grouping`: main existence, orientation, strong
  connectivity, and asymmetric distance/diameter bounds (`lem:asymmetric`).

## Source correspondence

Corresponds to Lemma `lem:asymmetric` (`new4__2_.tex:373-440`) of `arXiv:2610.04660`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04660

open SimpleGraph

section TreeAndWalkHelpers

private lemma isAncestor_of_mem_uniquePath {V : Type*} {U : SimpleGraph V} (hU : U.IsTree)
    {z u v w : V} (huv : hU.IsAncestor z u v) (hw : w ∈ (hU.uniquePath u v).support) :
    hU.IsAncestor z u w ∧ hU.IsAncestor z w v := by
  have h1 := hU.isAncestor_iff_dist_add_dist_eq.mp huv
  have h2 := hU.dist_add_dist_eq_of_mem_uniquePath_support hw
  have ht1 : U.dist z w ≤ U.dist z u + U.dist u w := hU.connected.dist_triangle
  have ht2 : U.dist z v ≤ U.dist z w + U.dist w v := hU.connected.dist_triangle
  rw [hU.isAncestor_iff_dist_add_dist_eq, hU.isAncestor_iff_dist_add_dist_eq]; omega

private lemma lam_eq_of_isAncestor {V : Type*} {U : SimpleGraph V} (hU : U.IsTree) {z : V}
    (lam : ({z}ᶜ : Set V) → Fin 3)
    (hlam_comp : ∀ x y : ({z}ᶜ : Set V), (U.induce ({z}ᶜ : Set V)).Reachable x y → lam x = lam y)
    {u v : V} (huv : hU.IsAncestor z u v) (hu : u ≠ z) (hv : v ≠ z) :
    lam ⟨u, hu⟩ = lam ⟨v, hv⟩ := by
  have hw : ∀ x ∈ (hU.uniquePath u v).support, x ∈ ({z}ᶜ : Set V) := fun x hx hxz ↦
    hu (hU.isAncestor_root_iff.mp (isAncestor_of_mem_uniquePath hU huv (hxz ▸ hx)).1)
  exact hlam_comp ⟨u, hu⟩ ⟨v, hv⟩ ((hU.uniquePath u v).induce ({z}ᶜ : Set V) hw).reachable

private lemma dist_add_one_eq_of_mem_darts {V : Type*} {U : SimpleGraph V} (hU : U.IsTree) :
    ∀ {u v : V} (p : U.Walk u v), p.IsPath → ∀ d ∈ p.darts,
      U.dist u d.fst + 1 = U.dist u d.snd
  | _, _, .nil, _, _, hd => by simp at hd
  | u, _, .cons (v := w) hadj q, hp, d, hd => by
    classical
    have hq : q.IsPath := hp.of_cons
    have hnod := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnod
    have hdist : ∀ y ∈ q.support, U.dist u y = U.dist w y + 1 := fun y hy ↦ by
      have hunot : u ∉ (hU.uniquePath w y).support := fun hmem ↦ by
        rw [← hU.uniquePath_eq_of_isPath (hq.takeUntil hy)] at hmem
        exact hnod.1 (q.support_takeUntil_subset_support hy hmem)
      have hup := hU.uniquePath_eq_of_isPath ((hU.uniquePath_isPath w y).cons hunot (h := hadj))
      rw [← hU.uniquePath_length_eq_dist u y, ← hup, Walk.length_cons,
        hU.uniquePath_length_eq_dist]
    rw [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hdq
    · dsimp only; rw [U.dist_self, zero_add, U.dist_eq_one_iff_adj.mpr hadj]
    · have h1 := hdist d.fst (Walk.dart_fst_mem_support_of_mem_darts q hdq)
      have h2 := hdist d.snd (Walk.dart_snd_mem_support_of_mem_darts q hdq)
      have ih := dist_add_one_eq_of_mem_darts hU q hq d hdq
      omega

private lemma uniquePath_dart_downward {V : Type*} {U : SimpleGraph V} (hU : U.IsTree)
    {z u v : V} (huv : hU.IsAncestor z u v) {d : U.Dart}
    (hd : d ∈ (hU.uniquePath u v).darts) :
    hU.IsChild z d.fst d.snd ∧ hU.IsAncestor z u d.fst ∧ hU.IsAncestor z d.snd v := by
  have hf := isAncestor_of_mem_uniquePath hU huv (Walk.dart_fst_mem_support_of_mem_darts _ hd)
  have hs := isAncestor_of_mem_uniquePath hU huv (Walk.dart_snd_mem_support_of_mem_darts _ hd)
  have hdf := hU.isAncestor_iff_dist_add_dist_eq.mp hf.1
  have hds := hU.isAncestor_iff_dist_add_dist_eq.mp hs.1
  have hd1 := dist_add_one_eq_of_mem_darts hU _ (hU.uniquePath_isPath u v) d hd
  exact ⟨hU.isChild_iff_adj_and_dist_eq.mpr ⟨d.adj, by omega⟩, hf.1, hs.2⟩

private lemma uniquePath_dart_upward {V : Type*} {U : SimpleGraph V} (hU : U.IsTree)
    {z u v : V} (huv : hU.IsAncestor z u v) {d : U.Dart}
    (hd : d ∈ (hU.uniquePath v u).darts) :
    hU.IsChild z d.snd d.fst ∧ hU.IsAncestor z u d.snd ∧ hU.IsAncestor z d.fst v := by
  rw [← hU.uniquePath_reverse u v, Walk.mem_darts_reverse] at hd
  simpa using uniquePath_dart_downward hU huv hd

private lemma mem_uniquePath_support_of_mem_fundamentalCycle {V : Type*} {H U : SimpleGraph V}
    (hUH : U ≤ H) (hU : U.IsTree) {z a b : V} (hc : (H.coTree U).Adj a b)
    (hz : z ∈ (H.fundamentalCycle hUH hU hc).support) : z ∈ (hU.uniquePath a b).support := by
  rw [fundamentalCycle_def, Walk.support_cons, List.mem_cons, Walk.support_mapLe_eq_support] at hz
  exact hz.elim (fun h ↦ h ▸ (hU.uniquePath a b).end_mem_support) id

private lemma fundamentalCycle_length_eq {V : Type*} {H U : SimpleGraph V}
    (hUH : U ≤ H) (hU : U.IsTree) {z a b : V} (hc : (H.coTree U).Adj a b)
    (hz : z ∈ (hU.uniquePath a b).support) :
    (hU.uniquePath z a).length + (hU.uniquePath z b).length + 1 =
      (H.fundamentalCycle hUH hU hc).length := by
  rw [fundamentalCycle_def, Walk.length_cons, Walk.length_mapLe,
    ← hU.uniquePath_append_of_mem_support hz, Walk.length_append,
    ← hU.uniquePath_reverse z a, Walk.length_reverse]

private lemma uniquePath_split_left_len {V : Type*} {U : SimpleGraph V} (hU : U.IsTree)
    {z x a : V} (hxa : hU.IsAncestor z x a) :
    (hU.uniquePath z x).length + (hU.uniquePath x a).length = (hU.uniquePath z a).length := by
  rw [← Walk.length_append, hU.uniquePath_append_of_mem_support hxa]

private lemma uniquePath_split_right_len {V : Type*} {U : SimpleGraph V} (hU : U.IsTree)
    {z x b : V} (hxb : hU.IsAncestor z x b) :
    (hU.uniquePath b x).length + (hU.uniquePath x z).length = (hU.uniquePath z b).length := by
  have hxb' : x ∈ (hU.uniquePath b z).support := by
    rw [← hU.uniquePath_reverse z b, Walk.support_reverse, List.mem_reverse]; exact hxb
  rw [← Walk.length_append, hU.uniquePath_append_of_mem_support hxb',
    ← hU.uniquePath_reverse z b, Walk.length_reverse]

private lemma mem_uniquePath_support_iff_isAncestor {V : Type*} {U : SimpleGraph V}
    (hU : U.IsTree) {z a b x : V} (hz : z ∈ (hU.uniquePath a b).support) :
    x ∈ (hU.uniquePath a b).support ↔ hU.IsAncestor z x a ∨ hU.IsAncestor z x b := by
  rw [← hU.uniquePath_append_of_mem_support hz, Walk.mem_support_append_iff,
    ← hU.uniquePath_reverse z a, Walk.support_reverse, List.mem_reverse]; rfl

private lemma mem_uniquePath_edges_iff_isAncestor_of_isChild {V : Type*} {U : SimpleGraph V}
    (hU : U.IsTree) {z a b u v : V} (hz : z ∈ (hU.uniquePath a b).support)
    (hchild : hU.IsChild z u v) :
    s(u, v) ∈ (hU.uniquePath a b).edges ↔ hU.IsAncestor z v a ∨ hU.IsAncestor z v b := by
  rw [← hU.uniquePath_append_of_mem_support hz, Walk.edges_append, List.mem_append,
    ← hU.uniquePath_reverse z a, Walk.edges_reverse, List.mem_reverse]
  constructor
  · exact fun he ↦ he.elim (fun h ↦ Or.inl (Walk.snd_mem_support_of_mem_edges _ h))
      (fun h ↦ Or.inr (Walk.snd_mem_support_of_mem_edges _ h))
  · intro hanc
    have hcat := hU.isAcyclic.path_concat (hU.uniquePath_isPath z u) (hU.uniquePath_isPath z v)
      hchild.adj hchild.isAncestor
    have hev : s(u, v) ∈ (hU.uniquePath z v).edges := by simp [hcat, Walk.edges_concat]
    rcases hanc with ha | hb <;> [left; right]
    · rw [← hU.uniquePath_append_of_mem_support ha, Walk.edges_append, List.mem_append]
      exact Or.inl hev
    · rw [← hU.uniquePath_append_of_mem_support hb, Walk.edges_append, List.mem_append]
      exact Or.inl hev

private lemma uniquePath_dart_from_root_edge {V : Type*} {U : SimpleGraph V} (hU : U.IsTree)
    {z a b : V} (hz : z ∈ (hU.uniquePath a b).support) {d : U.Dart}
    (hd : d ∈ (hU.uniquePath z a).darts) :
    hU.IsChild z d.fst d.snd ∧ d.snd ≠ z ∧ hU.IsAncestor z d.snd a ∧
      s(d.fst, d.snd) ∈ (hU.uniquePath a b).edges := by
  have h := uniquePath_dart_downward hU (hU.isAncestor_root z a) hd
  exact ⟨h.1, h.1.ne_root, h.2.2,
    (mem_uniquePath_edges_iff_isAncestor_of_isChild hU hz h.1).mpr (Or.inl h.2.2)⟩

private lemma uniquePath_dart_to_root_edge {V : Type*} {U : SimpleGraph V} (hU : U.IsTree)
    {z a b : V} (hz : z ∈ (hU.uniquePath a b).support) {d : U.Dart}
    (hd : d ∈ (hU.uniquePath b z).darts) :
    hU.IsChild z d.snd d.fst ∧ d.fst ≠ z ∧ hU.IsAncestor z d.fst b ∧
      s(d.fst, d.snd) ∈ (hU.uniquePath a b).edges := by
  have h := uniquePath_dart_upward hU (hU.isAncestor_root z b) hd
  refine ⟨h.1, h.1.ne_root, h.2.2, ?_⟩
  rw [Sym2.eq_swap, mem_uniquePath_edges_iff_isAncestor_of_isChild hU hz h.1]
  exact Or.inr h.2.2

private def arrowWalkOfWalk {V : Type*} {G : SimpleGraph V} {D : Digraph V} :
    ∀ {u v : V} (w : G.Walk u v), (∀ d ∈ w.darts, D.Adj d.fst d.snd) →
      TauCeti.ArrowWalk D.AdjHom u v
  | _, _, .nil, _ => TauCeti.ArrowWalk.nil _
  | u, _, .cons h q, hd =>
    ((TauCeti.ArrowWalk.nil u).cons ⟨hd ⟨(u, _), h⟩ (by simp)⟩).comp
      (arrowWalkOfWalk q fun d hmem ↦ hd d (by simp [hmem]))

private theorem arrowWalk_length_comp {V : Type*} {D : Digraph V} {u v w : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) (q : TauCeti.ArrowWalk D.AdjHom v w) :
    (p.comp q).length = p.length + q.length :=
  @Quiver.Path.length_comp V ⟨D.AdjHom⟩ u v p w q

private theorem arrowWalkOfWalk_length {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    {u v : V} (w : G.Walk u v) (hd : ∀ d ∈ w.darts, D.Adj d.fst d.snd) :
    (arrowWalkOfWalk w hd).length = w.length := by
  induction w with
  | nil => rfl
  | cons h q ih =>
    rw [arrowWalkOfWalk, arrowWalk_length_comp]
    change 0 + 1 + _ = _
    rw [ih, SimpleGraph.Walk.length_cons]; omega

private theorem edist_le_of_walk_darts {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    {u v : V} {k : ℕ} (w : G.Walk u v) (hd : ∀ d ∈ w.darts, D.Adj d.fst d.snd)
    (hk : w.length ≤ k) : D.edist u v ≤ (k : ℕ∞) :=
  (Digraph.edist_le_length (arrowWalkOfWalk w hd)).trans
    (Nat.cast_le.mpr (by rw [arrowWalkOfWalk_length]; exact hk))

private theorem edist_le_of_walk_chord_walk {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    {u x y v : V} {k : ℕ} (w₁ : G.Walk u x) (hd₁ : ∀ d ∈ w₁.darts, D.Adj d.fst d.snd)
    (hadj : D.Adj x y) (w₂ : G.Walk y v) (hd₂ : ∀ d ∈ w₂.darts, D.Adj d.fst d.snd)
    (hk : w₁.length + 1 + w₂.length ≤ k) : D.edist u v ≤ (k : ℕ∞) := by
  have hlen : (((arrowWalkOfWalk w₁ hd₁).cons ⟨hadj⟩).comp
      (arrowWalkOfWalk w₂ hd₂)).length ≤ k := by
    rw [arrowWalk_length_comp]
    change (arrowWalkOfWalk w₁ hd₁).length + 1 + (arrowWalkOfWalk w₂ hd₂).length ≤ k
    rw [arrowWalkOfWalk_length, arrowWalkOfWalk_length]; exact hk
  exact (Digraph.edist_le_length _).trans (Nat.cast_le.mpr hlen)

private theorem exists_suffix_arrowWalk_of_mem_notMem {V : Type*} {D₂ D_K : Digraph V}
    {S : Set V} (hsub : ∀ {u v : V}, D₂.Adj u v → v ∉ S → D_K.Adj u v) :
    ∀ {s t : V} (p : TauCeti.ArrowWalk D₂.AdjHom s t), s ∈ S → t ∉ S →
      ∃ (w : V) (_ : w ∈ S) (q : TauCeti.ArrowWalk D_K.AdjHom w t), q.length ≤ p.length
  | _, _, @Quiver.Path.nil _ ⟨D₂.AdjHom⟩ _, hs, ht => absurd hs ht
  | _, t, @Quiver.Path.cons _ ⟨D₂.AdjHom⟩ _ u _ (p' : TauCeti.ArrowWalk D₂.AdjHom _ u) e,
      hs, ht => by
    by_cases hu : u ∈ S
    · refine ⟨u, hu, (TauCeti.ArrowWalk.nil u).cons ⟨hsub e.down ht⟩, ?_⟩
      change 1 ≤ p'.length + 1; omega
    · obtain ⟨w, hw, q', hlen⟩ := exists_suffix_arrowWalk_of_mem_notMem hsub p' hs hu
      refine ⟨w, hw, q'.cons ⟨hsub e.down ht⟩, ?_⟩
      change q'.length + 1 ≤ p'.length + 1; omega

end TreeAndWalkHelpers

section Construction

variable {V : Type*}

/-- A co-tree chord `s(a, b)` belongs to Group 2 when both endpoints are non-root vertices lying in
branches labeled `1` and `2` (corresponding to `{2, 3}` in `1`-indexed notation). -/
def IsGroupTwoChord (H U : SimpleGraph V) (z : V) (lam : ({z}ᶜ : Set V) → Fin 3)
    (a b : V) : Prop :=
  (H.coTree U).Adj a b ∧ ∃ (ha : a ≠ z) (hb : b ≠ z),
    (lam ⟨a, ha⟩ = 1 ∧ lam ⟨b, hb⟩ = 2) ∨ (lam ⟨a, ha⟩ = 2 ∧ lam ⟨b, hb⟩ = 1)

/-- Definitional unfolding of `IsGroupTwoChord`. -/
theorem isGroupTwoChord_def (H U : SimpleGraph V) (z : V) (lam : ({z}ᶜ : Set V) → Fin 3)
    (a b : V) :
    IsGroupTwoChord H U z lam a b =
      ((H.coTree U).Adj a b ∧ ∃ (ha : a ≠ z) (hb : b ≠ z),
        (lam ⟨a, ha⟩ = 1 ∧ lam ⟨b, hb⟩ = 2) ∨ (lam ⟨a, ha⟩ = 2 ∧ lam ⟨b, hb⟩ = 1)) := by
  rw [IsGroupTwoChord]

/-- Symmetry of `IsGroupTwoChord`. -/
theorem IsGroupTwoChord.symm {H U : SimpleGraph V} {z : V} {lam : ({z}ᶜ : Set V) → Fin 3}
    {a b : V} (h : IsGroupTwoChord H U z lam a b) : IsGroupTwoChord H U z lam b a := by
  rw [isGroupTwoChord_def] at h ⊢
  obtain ⟨hc, ha, hb, h12 | h21⟩ := h
  · exact ⟨hc.symm, hb, ha, Or.inr ⟨h12.2, h12.1⟩⟩
  · exact ⟨hc.symm, hb, ha, Or.inl ⟨h21.2, h21.1⟩⟩

/-- A co-tree chord `s(a, b)` belongs to Group 1 if it is not a Group-2 chord. -/
def IsGroupOneChord (H U : SimpleGraph V) (z : V) (lam : ({z}ᶜ : Set V) → Fin 3)
    (a b : V) : Prop :=
  (H.coTree U).Adj a b ∧ ¬ IsGroupTwoChord H U z lam a b

/-- Definitional unfolding of `IsGroupOneChord`. -/
theorem isGroupOneChord_def (H U : SimpleGraph V) (z : V) (lam : ({z}ᶜ : Set V) → Fin 3)
    (a b : V) :
    IsGroupOneChord H U z lam a b =
      ((H.coTree U).Adj a b ∧ ¬ IsGroupTwoChord H U z lam a b) := by
  rw [IsGroupOneChord]

/-- Symmetry of `IsGroupOneChord`. -/
theorem IsGroupOneChord.symm {H U : SimpleGraph V} {z : V} {lam : ({z}ᶜ : Set V) → Fin 3}
    {a b : V} (h : IsGroupOneChord H U z lam a b) : IsGroupOneChord H U z lam b a := by
  rw [isGroupOneChord_def] at h ⊢
  exact ⟨h.1.symm, fun h2 ↦ h.2 h2.symm⟩

/-- Orientation `D₁` (`\vec J₁`) of the union of Group-1 fundamental cycles. -/
def groupOneDigraph (H U : SimpleGraph V) (hU : U.IsTree) (z : V)
    (lam : ({z}ᶜ : Set V) → Fin 3) : Digraph V where
  Adj u v :=
    ((∃ a b : V, IsGroupOneChord H U z lam a b ∧ s(u, v) ∈ (hU.uniquePath a b).edges) ∧
      ((hU.IsChild z u v ∧ ∃ hv : v ≠ z, lam ⟨v, hv⟩ = 0) ∨
       (hU.IsChild z v u ∧ ∃ hu : u ≠ z, lam ⟨u, hu⟩ ≠ 0))) ∨
    (IsGroupOneChord H U z lam u v ∧
      ((∃ hu : u ≠ z, v = z ∧ lam ⟨u, hu⟩ = 0) ∨
       (u = z ∧ ∃ hv : v ≠ z, lam ⟨v, hv⟩ ≠ 0) ∨
       (∃ (hu : u ≠ z) (hv : v ≠ z), lam ⟨u, hu⟩ = 0 ∧ lam ⟨v, hv⟩ ≠ 0)))

/-- Adjacency characterization for `groupOneDigraph`. -/
theorem groupOneDigraph_adj (H U : SimpleGraph V) (hU : U.IsTree) (z : V)
    (lam : ({z}ᶜ : Set V) → Fin 3) (u v : V) :
    (groupOneDigraph H U hU z lam).Adj u v ↔
      ((∃ a b : V, IsGroupOneChord H U z lam a b ∧ s(u, v) ∈ (hU.uniquePath a b).edges) ∧
        ((hU.IsChild z u v ∧ ∃ hv : v ≠ z, lam ⟨v, hv⟩ = 0) ∨
         (hU.IsChild z v u ∧ ∃ hu : u ≠ z, lam ⟨u, hu⟩ ≠ 0))) ∨
      (IsGroupOneChord H U z lam u v ∧
        ((∃ hu : u ≠ z, v = z ∧ lam ⟨u, hu⟩ = 0) ∨
         (u = z ∧ ∃ hv : v ≠ z, lam ⟨v, hv⟩ ≠ 0) ∨
         (∃ (hu : u ≠ z) (hv : v ≠ z), lam ⟨u, hu⟩ = 0 ∧ lam ⟨v, hv⟩ ≠ 0))) := by
  rw [groupOneDigraph]

/-- Orientation `D₂` (`\vec J₂`) of the union of Group-2 fundamental cycles. -/
def groupTwoDigraph (H U : SimpleGraph V) (hU : U.IsTree) (z : V)
    (lam : ({z}ᶜ : Set V) → Fin 3) : Digraph V where
  Adj u v :=
    ((∃ a b : V, IsGroupTwoChord H U z lam a b ∧ s(u, v) ∈ (hU.uniquePath a b).edges) ∧
      ((hU.IsChild z u v ∧ ∃ hv : v ≠ z, lam ⟨v, hv⟩ = 1) ∨
       (hU.IsChild z v u ∧ ∃ hu : u ≠ z, lam ⟨u, hu⟩ = 2))) ∨
    (IsGroupTwoChord H U z lam u v ∧
      ∃ (hu : u ≠ z) (hv : v ≠ z), lam ⟨u, hu⟩ = 1 ∧ lam ⟨v, hv⟩ = 2)

/-- Adjacency characterization for `groupTwoDigraph`. -/
theorem groupTwoDigraph_adj (H U : SimpleGraph V) (hU : U.IsTree) (z : V)
    (lam : ({z}ᶜ : Set V) → Fin 3) (u v : V) :
    (groupTwoDigraph H U hU z lam).Adj u v ↔
      ((∃ a b : V, IsGroupTwoChord H U z lam a b ∧ s(u, v) ∈ (hU.uniquePath a b).edges) ∧
        ((hU.IsChild z u v ∧ ∃ hv : v ≠ z, lam ⟨v, hv⟩ = 1) ∨
         (hU.IsChild z v u ∧ ∃ hu : u ≠ z, lam ⟨u, hu⟩ = 2))) ∨
      (IsGroupTwoChord H U z lam u v ∧
        ∃ (hu : u ≠ z) (hv : v ≠ z), lam ⟨u, hu⟩ = 1 ∧ lam ⟨v, hv⟩ = 2) := by
  rw [groupTwoDigraph]

/-- Vertex set `S` spanned by `J₁`, together with the root `z`. -/
def groupOneSupport (H U : SimpleGraph V) (hU : U.IsTree) (z : V)
    (lam : ({z}ᶜ : Set V) → Fin 3) : Set V :=
  {x : V | x = z ∨ ∃ a b : V, IsGroupOneChord H U z lam a b ∧ x ∈ (hU.uniquePath a b).support}

/-- Membership characterization for `groupOneSupport`. -/
theorem mem_groupOneSupport_iff (H U : SimpleGraph V) (hU : U.IsTree) (z : V)
    (lam : ({z}ᶜ : Set V) → Fin 3) {x : V} :
    x ∈ groupOneSupport H U hU z lam ↔
      x = z ∨ ∃ a b : V, IsGroupOneChord H U z lam a b ∧ x ∈ (hU.uniquePath a b).support := by
  rw [groupOneSupport]; rfl

/-- Combined oriented digraph `D_K` keeping all arcs of `groupOneDigraph` (`D₁`) and adding all
arcs of `groupTwoDigraph` (`D₂`) having at least one endpoint outside `groupOneSupport` (`S`). -/
def asymmetricDigraph (H U : SimpleGraph V) (hU : U.IsTree) (z : V)
    (lam : ({z}ᶜ : Set V) → Fin 3) : Digraph V where
  Adj u v :=
    (groupOneDigraph H U hU z lam).Adj u v ∨
      ((groupTwoDigraph H U hU z lam).Adj u v ∧
        (u ∉ groupOneSupport H U hU z lam ∨ v ∉ groupOneSupport H U hU z lam))

/-- Adjacency characterization for `asymmetricDigraph`. -/
theorem asymmetricDigraph_adj (H U : SimpleGraph V) (hU : U.IsTree) (z : V)
    (lam : ({z}ᶜ : Set V) → Fin 3) (u v : V) :
    (asymmetricDigraph H U hU z lam).Adj u v ↔
      (groupOneDigraph H U hU z lam).Adj u v ∨
        ((groupTwoDigraph H U hU z lam).Adj u v ∧
          (u ∉ groupOneSupport H U hU z lam ∨ v ∉ groupOneSupport H U hU z lam)) := by
  rw [asymmetricDigraph]

end Construction

section StructuralLemmas

private lemma isChild_not_symm {V : Type*} {U : SimpleGraph V} {hU : U.IsTree} {z u v : V}
    (h1 : hU.IsChild z u v) (h2 : hU.IsChild z v u) : False := by
  have := h1.vertexLength_eq; have := h2.vertexLength_eq; omega

private lemma groupOneDigraph_isOriented {V : Type*} {H U : SimpleGraph V} (hU : U.IsTree)
    (z : V) (lam : ({z}ᶜ : Set V) → Fin 3) : (groupOneDigraph H U hU z lam).IsOriented := by
  intro u v huv hvu
  rw [groupOneDigraph_adj] at huv hvu
  rcases huv with ⟨-, htu⟩ | ⟨hcu, hdu⟩ <;> rcases hvu with ⟨-, htv⟩ | ⟨hcv, hdv⟩
  · rcases htu with ⟨hc1, hv, hlv⟩ | ⟨hc1, hu, hlu⟩ <;>
      rcases htv with ⟨hc2, hu', hlu'⟩ | ⟨hc2, hv', hlv'⟩ <;>
      first | exact isChild_not_symm hc1 hc2 | exact hlv' hlv | exact hlu hlu'
  · exact (coTree_adj H U v u).mp hcv.1 |>.2
      (htu.elim (fun h ↦ h.1.adj) (fun h ↦ h.1.adj.symm)).symm
  · exact (coTree_adj H U u v).mp hcu.1 |>.2
      (htv.elim (fun h ↦ h.1.adj) (fun h ↦ h.1.adj.symm)).symm
  · rcases hdu with ⟨hu, hvz, hlu⟩ | ⟨huz, hv, hlv⟩ | ⟨hu, hv, hlu, hlv⟩ <;>
      rcases hdv with ⟨hv', huz', hlv'⟩ | ⟨hvz', hu', hlu'⟩ | ⟨hv', hu', hlv', hlu'⟩ <;>
      first | exact hu huz' | exact hv hvz' | exact hv' hvz | exact hu' huz |
        exact hlu' hlu | exact hlv hlv'

private lemma groupTwoDigraph_isOriented {V : Type*} {H U : SimpleGraph V} (hU : U.IsTree)
    (z : V) (lam : ({z}ᶜ : Set V) → Fin 3) : (groupTwoDigraph H U hU z lam).IsOriented := by
  intro u v huv hvu
  rw [groupTwoDigraph_adj] at huv hvu
  rcases huv with ⟨-, htu⟩ | ⟨hcu, hu, hv, hlu, hlv⟩ <;>
    rcases hvu with ⟨-, htv⟩ | ⟨hcv, hv', hu', hlv', hlu'⟩
  · rcases htu with ⟨hc1, hv, hlv⟩ | ⟨hc1, hu, hlu⟩ <;>
      rcases htv with ⟨hc2, hu', hlu'⟩ | ⟨hc2, hv', hlv'⟩
    · exact isChild_not_symm hc1 hc2
    · have : (1 : Fin 3) = 2 := hlv.symm.trans hlv'; omega
    · have : (2 : Fin 3) = 1 := hlu.symm.trans hlu'; omega
    · exact isChild_not_symm hc1 hc2
  · exact (coTree_adj H U v u).mp hcv.1 |>.2
      (htu.elim (fun h ↦ h.1.adj) (fun h ↦ h.1.adj.symm)).symm
  · exact (coTree_adj H U u v).mp hcu.1 |>.2
      (htv.elim (fun h ↦ h.1.adj) (fun h ↦ h.1.adj.symm)).symm
  · have : (1 : Fin 3) = 2 := hlu.symm.trans hlu'; omega

private lemma mem_groupOneSupport_of_groupOneDigraph_adj {V : Type*} {H U : SimpleGraph V}
    {hU : U.IsTree} {z : V} {lam : ({z}ᶜ : Set V) → Fin 3} {u v : V}
    (h : (groupOneDigraph H U hU z lam).Adj u v) :
    u ∈ groupOneSupport H U hU z lam ∧ v ∈ groupOneSupport H U hU z lam := by
  rw [groupOneDigraph_adj] at h
  rcases h with ⟨⟨a, b, hc, he⟩, -⟩ | ⟨hc, -⟩
  · exact ⟨Or.inr ⟨a, b, hc, Walk.fst_mem_support_of_mem_edges _ he⟩,
      Or.inr ⟨a, b, hc, Walk.snd_mem_support_of_mem_edges _ he⟩⟩
  · exact ⟨Or.inr ⟨u, v, hc, (hU.uniquePath u v).start_mem_support⟩,
      Or.inr ⟨u, v, hc, (hU.uniquePath u v).end_mem_support⟩⟩

private lemma asymmetricDigraph_isOriented {V : Type*} {H U : SimpleGraph V} (hU : U.IsTree)
    (z : V) (lam : ({z}ᶜ : Set V) → Fin 3) : (asymmetricDigraph H U hU z lam).IsOriented := by
  intro u v huv hvu
  rw [asymmetricDigraph_adj] at huv hvu
  rcases huv with h1 | ⟨h2, hns⟩ <;> rcases hvu with h1' | ⟨h2', hns'⟩
  · exact groupOneDigraph_isOriented hU z lam h1 h1'
  · have hm := mem_groupOneSupport_of_groupOneDigraph_adj h1
    exact hns'.elim (fun hn ↦ hn hm.2) (fun hn ↦ hn hm.1)
  · have hm := mem_groupOneSupport_of_groupOneDigraph_adj h1'
    exact hns.elim (fun hn ↦ hn hm.2) (fun hn ↦ hn hm.1)
  · exact groupTwoDigraph_isOriented hU z lam h2 h2'

private lemma asymmetricDigraph_toSimpleGraphInclusive_le {V : Type*} {H U : SimpleGraph V}
    (hUH : U ≤ H) (hU : U.IsTree) (z : V) (lam : ({z}ᶜ : Set V) → Fin 3) :
    (asymmetricDigraph H U hU z lam).toSimpleGraphInclusive ≤ H := by
  intro u v huv
  have hadj : ∀ {x y : V}, (asymmetricDigraph H U hU z lam).Adj x y → H.Adj x y := by
    intro x y hxy
    rw [asymmetricDigraph_adj] at hxy
    rcases hxy with h1 | ⟨h2, -⟩
    · rw [groupOneDigraph_adj] at h1
      rcases h1 with ⟨-, ht⟩ | ⟨hc, -⟩
      · exact hUH (ht.elim (fun h ↦ h.1.adj) (fun h ↦ h.1.adj.symm))
      · exact (coTree_adj H U x y).mp hc.1 |>.1
    · rw [groupTwoDigraph_adj] at h2
      rcases h2 with ⟨-, ht⟩ | ⟨hc, -⟩
      · exact hUH (ht.elim (fun h ↦ h.1.adj) (fun h ↦ h.1.adj.symm))
      · exact (coTree_adj H U x y).mp hc.1 |>.1
  exact huv.2.elim hadj (fun h ↦ (hadj h).symm)

private lemma groupOneSupport_upward_closed {V : Type*} {H U : SimpleGraph V} (hUH : U ≤ H)
    (hU : U.IsTree) (z : V)
    (hz_cyc : ∀ {a b : V} (hc : (H.coTree U).Adj a b), z ∈ (H.fundamentalCycle hUH hU hc).support)
    (lam : ({z}ᶜ : Set V) → Fin 3) {x y : V}
    (hx : x ∈ groupOneSupport H U hU z lam) (hyx : hU.IsAncestor z y x) :
    y ∈ groupOneSupport H U hU z lam := by
  rw [mem_groupOneSupport_iff] at hx ⊢
  rcases hx with rfl | ⟨a, b, hc, hx⟩
  · exact Or.inl (hU.isAncestor_root_iff.mp hyx)
  · have hz := mem_uniquePath_support_of_mem_fundamentalCycle hUH hU hc.1 (hz_cyc hc.1)
    rw [mem_uniquePath_support_iff_isAncestor hU hz] at hx
    exact Or.inr ⟨a, b, hc, (mem_uniquePath_support_iff_isAncestor hU hz).mpr <|
      hx.elim (fun hxa ↦ Or.inl (hU.isAncestor_trans hyx hxa))
        (fun hxb ↦ Or.inr (hU.isAncestor_trans hyx hxb))⟩

private lemma fundamentalCycle_covers_treeParent {V : Type*} {H U : SimpleGraph V}
    (hH_br : H.IsEdgeConnected 2) (hUH : U ≤ H) (hU : U.IsTree) (z : V) {x : V} (hxz : x ≠ z) :
    ∃ a b : V, (H.coTree U).Adj a b ∧
      s(hU.treeParent z x, x) ∈ (hU.uniquePath a b).edges := by
  have hchild := hU.isChild_treeParent hxz
  have hnb := isEdgeConnected_two_iff_forall_not_isBridge.mp hH_br s(hU.treeParent z x, x)
  have hex : ∃ c ∈ (H.coTree U).edgeSet,
      s(hU.treeParent z x, x) ∈ (hU.uniquePath c.out.1 c.out.2).edges := by
    by_contra hno; push Not at hno
    exact hnb ((H.isBridge_iff_forall_not_mem_uniquePath_edges hUH hU
      (U.mem_edgeSet.mpr hchild.adj)).mpr hno)
  obtain ⟨c, hc_mem, hce⟩ := hex
  exact ⟨c.out.1, c.out.2, by rwa [← SimpleGraph.mem_edgeSet, c.mk_fst_out_snd_out], hce⟩

end StructuralLemmas

section GroupOneAndGroupTwoPaths

private lemma groupOneChord_orient {V : Type*} {H U : SimpleGraph V} {z : V}
    {lam : ({z}ᶜ : Set V) → Fin 3}
    (hlam_chord : ∀ {a b : V} (ha : a ≠ z) (hb : b ≠ z),
      (H.coTree U).Adj a b → lam ⟨a, ha⟩ ≠ lam ⟨b, hb⟩)
    {a b : V} (hc : IsGroupOneChord H U z lam a b) :
    ∃ a' b' : V, IsGroupOneChord H U z lam a' b' ∧
      ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ∧
      ((∃ ha' : a' ≠ z, b' = z ∧ lam ⟨a', ha'⟩ = 0) ∨
       (a' = z ∧ ∃ hb' : b' ≠ z, lam ⟨b', hb'⟩ ≠ 0) ∨
       (∃ (ha' : a' ≠ z) (hb' : b' ≠ z), lam ⟨a', ha'⟩ = 0 ∧ lam ⟨b', hb'⟩ ≠ 0)) := by
  by_cases ha : a = z
  · have hb : b ≠ z := fun h ↦ hc.1.ne (ha.trans h.symm)
    by_cases hlb : lam ⟨b, hb⟩ = 0
    · exact ⟨b, a, hc.symm, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨hb, ha, hlb⟩⟩
    · exact ⟨a, b, hc, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨ha, hb, hlb⟩)⟩
  · by_cases hb : b = z
    · by_cases hla : lam ⟨a, ha⟩ = 0
      · exact ⟨a, b, hc, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨ha, hb, hla⟩⟩
      · exact ⟨b, a, hc.symm, Or.inr ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨hb, ha, hla⟩)⟩
    · have hne := hlam_chord ha hb hc.1
      have hfin : ∀ k : Fin 3, k ≠ 0 → k = 1 ∨ k = 2 := by decide
      have h0 : lam ⟨a, ha⟩ = 0 ∨ lam ⟨b, hb⟩ = 0 := by
        by_contra hboth; push Not at hboth
        rcases hfin _ hboth.1 with ha1 | ha2 <;> rcases hfin _ hboth.2 with hb1 | hb2
        · exact hne (ha1.trans hb1.symm)
        · exact hc.2 ⟨hc.1, ha, hb, Or.inl ⟨ha1, hb2⟩⟩
        · exact hc.2 ⟨hc.1, ha, hb, Or.inr ⟨ha2, hb1⟩⟩
        · exact hne (ha2.trans hb2.symm)
      rcases h0 with hla0 | hlb0
      · exact ⟨a, b, hc, Or.inl ⟨rfl, rfl⟩,
          Or.inr (Or.inr ⟨ha, hb, hla0, fun h ↦ hne (hla0.trans h.symm)⟩)⟩
      · exact ⟨b, a, hc.symm, Or.inr ⟨rfl, rfl⟩,
          Or.inr (Or.inr ⟨hb, ha, hlb0, fun h ↦ hne (h.trans hlb0.symm)⟩)⟩

private lemma groupOne_edist_bounds {V : Type*} {H U : SimpleGraph V} (hUH : U ≤ H)
    (hU : U.IsTree) (z : V) {L : ℕ} (hL : 0 < L)
    (hz_cyc : ∀ {a b : V} (hc : (H.coTree U).Adj a b), z ∈ (H.fundamentalCycle hUH hU hc).support)
    (hlen_cyc : ∀ {a b : V} (hc : (H.coTree U).Adj a b), (H.fundamentalCycle hUH hU hc).length ≤ L)
    (lam : ({z}ᶜ : Set V) → Fin 3)
    (hlam_comp : ∀ x y : ({z}ᶜ : Set V), (U.induce ({z}ᶜ : Set V)).Reachable x y → lam x = lam y)
    (hlam_chord : ∀ {a b : V} (ha : a ≠ z) (hb : b ≠ z),
      (H.coTree U).Adj a b → lam ⟨a, ha⟩ ≠ lam ⟨b, hb⟩)
    {x : V} (hx : x ∈ groupOneSupport H U hU z lam) :
    (groupOneDigraph H U hU z lam).edist x z ≤ ((L - 1 : ℕ) : ℕ∞) ∧
      (groupOneDigraph H U hU z lam).edist z x ≤ ((L - 1 : ℕ) : ℕ∞) := by
  let D₁ := groupOneDigraph H U hU z lam
  by_cases hxz : x = z
  · subst hxz; simp
  · rw [mem_groupOneSupport_iff] at hx
    rcases hx with rfl | ⟨a, b, hc, hxab⟩
    · exact absurd rfl hxz
    · obtain ⟨a', b', hc', hpair, hcd⟩ := groupOneChord_orient hlam_chord hc
      have hxab' : x ∈ (hU.uniquePath a' b').support := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxab
        · rwa [← hU.uniquePath_reverse b' a', Walk.support_reverse, List.mem_reverse]
      have hz' := mem_uniquePath_support_of_mem_fundamentalCycle hUH hU hc'.1 (hz_cyc hc'.1)
      have hlen : (hU.uniquePath z a').length + (hU.uniquePath z b').length + 1 ≤ L := by
        rw [fundamentalCycle_length_eq hUH hU hc'.1 hz']; exact hlen_cyc hc'.1
      have ha0 : a' = z ∨ ∃ ha' : a' ≠ z, lam ⟨a', ha'⟩ = 0 := by
        rcases hcd with ⟨ha, _, hla⟩ | ⟨rfl, _⟩ | ⟨ha, _, hla, _⟩
        · exact Or.inr ⟨ha, hla⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨ha, hla⟩
      have hb0 : b' = z ∨ ∃ hb' : b' ≠ z, lam ⟨b', hb'⟩ ≠ 0 := by
        rcases hcd with ⟨_, rfl, _⟩ | ⟨_, hb, hlb⟩ | ⟨_, hb, _, hlb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hb, hlb⟩
        · exact Or.inr ⟨hb, hlb⟩
      have hd_za : ∀ d ∈ (hU.uniquePath z a').darts, D₁.Adj d.fst d.snd := fun d hd ↦ by
        rcases ha0 with rfl | ⟨ha, hla⟩
        · simp at hd
        · obtain ⟨hc1, hds, hanc, hedge⟩ := uniquePath_dart_from_root_edge hU hz' hd
          exact (groupOneDigraph_adj H U hU z lam _ _).mpr <| Or.inl ⟨⟨a', b', hc', hedge⟩,
            Or.inl ⟨hc1, hds, (lam_eq_of_isAncestor hU lam hlam_comp hanc hds ha).trans hla⟩⟩
      have hd_bz : ∀ d ∈ (hU.uniquePath b' z).darts, D₁.Adj d.fst d.snd := fun d hd ↦ by
        rcases hb0 with rfl | ⟨hb, hlb⟩
        · simp at hd
        · obtain ⟨hc1, hdf, hanc, hedge⟩ := uniquePath_dart_to_root_edge hU hz' hd
          exact (groupOneDigraph_adj H U hU z lam _ _).mpr <| Or.inl ⟨⟨a', b', hc', hedge⟩,
            Or.inr ⟨hc1, hdf, by rwa [lam_eq_of_isAncestor hU lam hlam_comp hanc hdf hb]⟩⟩
      have hadj_chord : D₁.Adj a' b' :=
        (groupOneDigraph_adj H U hU z lam a' b').mpr (Or.inr ⟨hc', hcd⟩)
      have hlen_bz : (hU.uniquePath b' z).length = (hU.uniquePath z b').length := by
        rw [← hU.uniquePath_reverse z b', Walk.length_reverse]
      rw [mem_uniquePath_support_iff_isAncestor hU hz'] at hxab'
      rcases hxab' with hxa | hxb
      · have hsplit := hU.uniquePath_append_of_mem_support hxa
        have hlen_a := uniquePath_split_left_len hU hxa
        have hpos : 1 ≤ (hU.uniquePath z x).length := by
          rw [hU.uniquePath_length_eq_dist]; exact hU.connected.pos_dist_of_ne (Ne.symm hxz)
        refine ⟨edist_le_of_walk_chord_walk (hU.uniquePath x a')
            (fun d hd ↦ hd_za d (hsplit ▸ (Walk.darts_append _ _ ▸ List.mem_append_right _ hd)))
            hadj_chord (hU.uniquePath b' z) hd_bz ((Nat.le_sub_one_iff_lt hL).mpr (by omega)),
          edist_le_of_walk_darts (hU.uniquePath z x)
            (fun d hd ↦ hd_za d (hsplit ▸ (Walk.darts_append _ _ ▸ List.mem_append_left _ hd)))
            ((Nat.le_sub_one_iff_lt hL).mpr (by omega))⟩
      · have hxb' : x ∈ (hU.uniquePath b' z).support := by
          rw [← hU.uniquePath_reverse z b', Walk.support_reverse, List.mem_reverse]; exact hxb
        have hsplit := hU.uniquePath_append_of_mem_support hxb'
        have hlen_b := uniquePath_split_right_len hU hxb
        have hpos : 1 ≤ (hU.uniquePath x z).length := by
          rw [hU.uniquePath_length_eq_dist]; exact hU.connected.pos_dist_of_ne hxz
        refine ⟨edist_le_of_walk_darts (hU.uniquePath x z)
            (fun d hd ↦ hd_bz d (hsplit ▸ (Walk.darts_append _ _ ▸ List.mem_append_right _ hd)))
            ((Nat.le_sub_one_iff_lt hL).mpr (by omega)),
          edist_le_of_walk_chord_walk (hU.uniquePath z a') hd_za hadj_chord (hU.uniquePath b' x)
            (fun d hd ↦ hd_bz d (hsplit ▸ (Walk.darts_append _ _ ▸ List.mem_append_left _ hd)))
            ((Nat.le_sub_one_iff_lt hL).mpr (by omega))⟩

private lemma exists_groupTwoChord_of_notMem {V : Type*} {H U : SimpleGraph V}
    (hH_br : H.IsEdgeConnected 2) (hUH : U ≤ H) (hU : U.IsTree) (z : V)
    (lam : ({z}ᶜ : Set V) → Fin 3) {x : V} (hxS : x ∉ groupOneSupport H U hU z lam) :
    ∃ a b : V, IsGroupTwoChord H U z lam a b ∧ ∃ (ha : a ≠ z) (hb : b ≠ z),
      lam ⟨a, ha⟩ = 1 ∧ lam ⟨b, hb⟩ = 2 ∧
      s(hU.treeParent z x, x) ∈ (hU.uniquePath a b).edges := by
  have hxz : x ≠ z := fun h ↦ hxS (Or.inl h)
  obtain ⟨c₁, c₂, hc, hce⟩ := fundamentalCycle_covers_treeParent hH_br hUH hU z hxz
  have hx_sup := Walk.snd_mem_support_of_mem_edges _ hce
  have hc2 : IsGroupTwoChord H U z lam c₁ c₂ := by
    by_contra hnot2; exact hxS (Or.inr ⟨c₁, c₂, ⟨hc, hnot2⟩, hx_sup⟩)
  rcases hc2 with ⟨_, h1, h2, h12 | h21⟩
  · exact ⟨c₁, c₂, ⟨hc, h1, h2, Or.inl h12⟩, h1, h2, h12.1, h12.2, hce⟩
  · refine ⟨c₂, c₁, ⟨hc.symm, h2, h1, Or.inl ⟨h21.2, h21.1⟩⟩, h2, h1, h21.2, h21.1, ?_⟩
    rwa [← hU.uniquePath_reverse c₁ c₂, Walk.edges_reverse, List.mem_reverse]

private lemma outside_groupOneSupport_edist_bounds {V : Type*} {H U : SimpleGraph V}
    (hH_br : H.IsEdgeConnected 2) (hUH : U ≤ H) (hU : U.IsTree) (z : V) {L : ℕ} (hL : 0 < L)
    (hz_cyc : ∀ {a b : V} (hc : (H.coTree U).Adj a b), z ∈ (H.fundamentalCycle hUH hU hc).support)
    (hlen_cyc : ∀ {a b : V} (hc : (H.coTree U).Adj a b), (H.fundamentalCycle hUH hU hc).length ≤ L)
    (lam : ({z}ᶜ : Set V) → Fin 3)
    (hlam_comp : ∀ x y : ({z}ᶜ : Set V), (U.induce ({z}ᶜ : Set V)).Reachable x y → lam x = lam y)
    (hlam_chord : ∀ {a b : V} (ha : a ≠ z) (hb : b ≠ z),
      (H.coTree U).Adj a b → lam ⟨a, ha⟩ ≠ lam ⟨b, hb⟩)
    {x : V} (hxS : x ∉ groupOneSupport H U hU z lam) :
    (asymmetricDigraph H U hU z lam).edist x z ≤ ((L - 1 : ℕ) : ℕ∞) ∧
      (asymmetricDigraph H U hU z lam).edist z x ≤ ((2 * (L - 1) : ℕ) : ℕ∞) := by
  let D₂ := groupTwoDigraph H U hU z lam
  let D_K := asymmetricDigraph H U hU z lam
  let S := groupOneSupport H U hU z lam
  have hxz : x ≠ z := fun h ↦ hxS (Or.inl h)
  obtain ⟨a, b, hc, ha, hb, hla, hlb, hce⟩ :=
    exists_groupTwoChord_of_notMem hH_br hUH hU z lam hxS
  have hz := mem_uniquePath_support_of_mem_fundamentalCycle hUH hU hc.1 (hz_cyc hc.1)
  have hlen : (hU.uniquePath z a).length + (hU.uniquePath z b).length + 1 ≤ L := by
    rw [fundamentalCycle_length_eq hUH hU hc.1 hz]; exact hlen_cyc hc.1
  have hlen_bz : (hU.uniquePath b z).length = (hU.uniquePath z b).length := by
    rw [← hU.uniquePath_reverse z b, Walk.length_reverse]
  have hd2_za : ∀ d ∈ (hU.uniquePath z a).darts, D₂.Adj d.fst d.snd := fun d hd ↦ by
    obtain ⟨hc1, hds, hanc, hedge⟩ := uniquePath_dart_from_root_edge hU hz hd
    exact (groupTwoDigraph_adj H U hU z lam _ _).mpr <| Or.inl ⟨⟨a, b, hc, hedge⟩,
      Or.inl ⟨hc1, hds, (lam_eq_of_isAncestor hU lam hlam_comp hanc hds ha).trans hla⟩⟩
  have hd2_bz : ∀ d ∈ (hU.uniquePath b z).darts, D₂.Adj d.fst d.snd := fun d hd ↦ by
    obtain ⟨hc1, hdf, hanc, hedge⟩ := uniquePath_dart_to_root_edge hU hz hd
    exact (groupTwoDigraph_adj H U hU z lam _ _).mpr <| Or.inl ⟨⟨a, b, hc, hedge⟩,
      Or.inr ⟨hc1, hdf, (lam_eq_of_isAncestor hU lam hlam_comp hanc hdf hb).trans hlb⟩⟩
  have hdK_bz : ∀ d ∈ (hU.uniquePath b z).darts, D_K.Adj d.fst d.snd := fun d hd ↦ by
    by_cases hS : d.fst ∈ S
    · obtain ⟨hc1, hdf, hanc, _⟩ := uniquePath_dart_to_root_edge hU hz hd
      have hlam := (lam_eq_of_isAncestor hU lam hlam_comp hanc hdf hb).trans hlb
      rw [mem_groupOneSupport_iff] at hS
      rcases hS with hdz | ⟨a₁, b₁, hc₁, hm⟩
      · exact absurd hdz hdf
      · have hz₁ := mem_uniquePath_support_of_mem_fundamentalCycle hUH hU hc₁.1 (hz_cyc hc₁.1)
        rw [mem_uniquePath_support_iff_isAncestor hU hz₁] at hm
        have hedge : s(d.fst, d.snd) ∈ (hU.uniquePath a₁ b₁).edges := by
          rw [Sym2.eq_swap, mem_uniquePath_edges_iff_isAncestor_of_isChild hU hz₁ hc1]; exact hm
        rw [asymmetricDigraph_adj, groupOneDigraph_adj]
        exact Or.inl (Or.inl ⟨⟨a₁, b₁, hc₁, hedge⟩, Or.inr ⟨hc1, hdf, by rw [hlam]; decide⟩⟩)
    · exact (asymmetricDigraph_adj H U hU z lam _ _).mpr (Or.inr ⟨hd2_bz d hd, Or.inl hS⟩)
  have hadj2 : D₂.Adj a b :=
    (groupTwoDigraph_adj H U hU z lam a b).mpr (Or.inr ⟨hc, ha, hb, hla, hlb⟩)
  have hanc : hU.IsAncestor z x a ∨ hU.IsAncestor z x b := by
    rwa [← mem_uniquePath_edges_iff_isAncestor_of_isChild hU hz (hU.isChild_treeParent hxz)]
  have hD1_le : groupOneDigraph H U hU z lam ≤ D_K := fun _ _ h ↦
    (asymmetricDigraph_adj H U hU z lam _ _).mpr (Or.inl h)
  have hpaths : D_K.edist x z ≤ ((L - 1 : ℕ) : ℕ∞) ∧
      ∃ p : TauCeti.ArrowWalk D₂.AdjHom z x, p.length ≤ L - 1 := by
    rcases hanc with hxa | hxb
    · have hsplit := hU.uniquePath_append_of_mem_support hxa
      have hlen_a := uniquePath_split_left_len hU hxa
      have hpos : 1 ≤ (hU.uniquePath z x).length := by
        rw [hU.uniquePath_length_eq_dist]; exact hU.connected.pos_dist_of_ne (Ne.symm hxz)
      have hnotS : ∀ y ∈ (hU.uniquePath x a).support, y ∉ S := fun y hy hyS ↦
        hxS (groupOneSupport_upward_closed hUH hU z hz_cyc lam hyS
          (isAncestor_of_mem_uniquePath hU hxa hy).1)
      have hadjK : D_K.Adj a b := (asymmetricDigraph_adj H U hU z lam a b).mpr
        (Or.inr ⟨hadj2, Or.inl (hnotS a (hU.uniquePath x a).end_mem_support)⟩)
      refine ⟨edist_le_of_walk_chord_walk (hU.uniquePath x a)
          (fun d hd ↦ (asymmetricDigraph_adj H U hU z lam _ _).mpr <| Or.inr
            ⟨hd2_za d (hsplit ▸ (Walk.darts_append _ _ ▸ List.mem_append_right _ hd)),
              Or.inl (hnotS d.fst (Walk.dart_fst_mem_support_of_mem_darts _ hd))⟩)
          hadjK (hU.uniquePath b z) hdK_bz ((Nat.le_sub_one_iff_lt hL).mpr (by omega)),
        arrowWalkOfWalk (hU.uniquePath z x) fun d hd ↦
          hd2_za d (hsplit ▸ (Walk.darts_append _ _ ▸ List.mem_append_left _ hd)), ?_⟩
      rw [arrowWalkOfWalk_length]; exact (Nat.le_sub_one_iff_lt hL).mpr (by omega)
    · have hxb' : x ∈ (hU.uniquePath b z).support := by
        rw [← hU.uniquePath_reverse z b, Walk.support_reverse, List.mem_reverse]; exact hxb
      have hsplit := hU.uniquePath_append_of_mem_support hxb'
      have hlen_b := uniquePath_split_right_len hU hxb
      have hpos : 1 ≤ (hU.uniquePath x z).length := by
        rw [hU.uniquePath_length_eq_dist]; exact hU.connected.pos_dist_of_ne hxz
      let w_za := arrowWalkOfWalk (hU.uniquePath z a) hd2_za
      let w_bx := arrowWalkOfWalk (hU.uniquePath b x) fun d hd ↦
        hd2_bz d (hsplit ▸ (Walk.darts_append _ _ ▸ List.mem_append_left _ hd))
      refine ⟨edist_le_of_walk_darts (hU.uniquePath x z)
          (fun d hd ↦ hdK_bz d (hsplit ▸ (Walk.darts_append _ _ ▸ List.mem_append_right _ hd)))
          ((Nat.le_sub_one_iff_lt hL).mpr (by omega)),
        (w_za.cons ⟨hadj2⟩).comp w_bx, ?_⟩
      rw [arrowWalk_length_comp]
      change w_za.length + 1 + w_bx.length ≤ L - 1
      rw [arrowWalkOfWalk_length, arrowWalkOfWalk_length]
      exact (Nat.le_sub_one_iff_lt hL).mpr (by omega)
  obtain ⟨hed_xz, p, hp_len⟩ := hpaths
  have hsub : ∀ {u v : V}, D₂.Adj u v → v ∉ S → D_K.Adj u v := fun huv hvS ↦
    (asymmetricDigraph_adj H U hU z lam _ _).mpr (Or.inr ⟨huv, Or.inr hvS⟩)
  obtain ⟨w, hwS, q, hq_len⟩ := exists_suffix_arrowWalk_of_mem_notMem hsub p (Or.inl rfl) hxS
  have hw_zx : D_K.edist z w ≤ ((L - 1 : ℕ) : ℕ∞) := (Digraph.edist_anti hD1_le z w).trans
    (groupOne_edist_bounds hUH hU z hL hz_cyc hlen_cyc lam hlam_comp hlam_chord hwS).2
  have hw_wx : D_K.edist w x ≤ ((L - 1 : ℕ) : ℕ∞) :=
    (Digraph.edist_le_length q).trans (Nat.cast_le.mpr (hq_len.trans hp_len))
  refine ⟨hed_xz, ?_⟩
  calc D_K.edist z x ≤ D_K.edist z w + D_K.edist w x := D_K.edist_triangle z w x
    _ ≤ ((L - 1 : ℕ) : ℕ∞) + ((L - 1 : ℕ) : ℕ∞) := add_le_add hw_zx hw_wx
    _ = ((2 * (L - 1) : ℕ) : ℕ∞) := by push_cast; ring

end GroupOneAndGroupTwoPaths

section MainTheorem

/-- **Asymmetric Grouping Lemma** (`lem:asymmetric`): if every fundamental cycle of a spanning
tree `U` rooted at `z` in a connected bridgeless finite nontrivial graph `H` contains `z` and has
length at most `L`, and a `3`-coloring `lam` of the components of `U - z` assigns distinct colors
to the endpoints of every non-tree chord not incident with `z`, then `H` admits a strongly oriented
spanning subgraph `K` (`D_K`) satisfying `D_K.dist x z ≤ L - 1`, `D_K.dist z x ≤ 2 * (L - 1)`,
and `D_K.diam ≤ 3 * (L - 1)`. -/
theorem asymmetric_grouping {V : Type*} [Finite V] [Nontrivial V] {H : SimpleGraph V}
    (hH_conn : H.Connected) (hH_br : H.IsEdgeConnected 2) {U : SimpleGraph V}
    (hUH : U ≤ H) (hU : U.IsTree) (z : V) (L : ℕ)
    (hz_cyc : ∀ {a b : V} (hc : (H.coTree U).Adj a b),
      z ∈ (H.fundamentalCycle hUH hU hc).support)
    (hlen_cyc : ∀ {a b : V} (hc : (H.coTree U).Adj a b),
      (H.fundamentalCycle hUH hU hc).length ≤ L)
    (lam : ({z}ᶜ : Set V) → Fin 3)
    (hlam_comp : ∀ x y : ({z}ᶜ : Set V),
      (U.induce ({z}ᶜ : Set V)).Reachable x y → lam x = lam y)
    (hlam_chord : ∀ {a b : V} (ha : a ≠ z) (hb : b ≠ z),
      (H.coTree U).Adj a b → lam ⟨a, ha⟩ ≠ lam ⟨b, hb⟩) :
    ∃ (K : SimpleGraph V) (D_K : Digraph V),
      K ≤ H ∧ D_K.IsOrientationOf K ∧ D_K.IsStronglyConnected ∧
        (∀ x : V, D_K.dist x z ≤ L - 1) ∧
        (∀ x : V, D_K.dist z x ≤ 2 * (L - 1)) ∧
        D_K.diam ≤ 3 * (L - 1) := by
  let D_K : Digraph V := asymmetricDigraph H U hU z lam
  let K : SimpleGraph V := D_K.toSimpleGraphInclusive
  have hL : 0 < L := by
    obtain ⟨w, hw⟩ := exists_ne z
    obtain ⟨a, b, hc, -⟩ := fundamentalCycle_covers_treeParent hH_br hUH hU z hw
    have h3 := (H.fundamentalCycle_isCycle hUH hU hc).three_le_length
    have hle := hlen_cyc hc
    omega
  have hD1_le : groupOneDigraph H U hU z lam ≤ D_K := fun _ _ h ↦
    (asymmetricDigraph_adj H U hU z lam _ _).mpr (Or.inl h)
  have hed_all : ∀ x : V,
      D_K.edist x z ≤ ((L - 1 : ℕ) : ℕ∞) ∧ D_K.edist z x ≤ ((2 * (L - 1) : ℕ) : ℕ∞) := by
    intro x
    by_cases hxS : x ∈ groupOneSupport H U hU z lam
    · have h1 := groupOne_edist_bounds hUH hU z hL hz_cyc hlen_cyc lam hlam_comp hlam_chord hxS
      exact ⟨(Digraph.edist_anti hD1_le x z).trans h1.1,
        ((Digraph.edist_anti hD1_le z x).trans h1.2).trans (Nat.cast_le.mpr (by omega))⟩
    · exact outside_groupOneSupport_edist_bounds hH_br hUH hU z hL hz_cyc hlen_cyc lam
        hlam_comp hlam_chord hxS
  have hed_diam : D_K.ediam ≤ ((3 * (L - 1) : ℕ) : ℕ∞) := by
    rw [Digraph.ediam_le_iff]
    intro x y
    calc D_K.edist x y ≤ D_K.edist x z + D_K.edist z y := D_K.edist_triangle x z y
      _ ≤ ((L - 1 : ℕ) : ℕ∞) + ((2 * (L - 1) : ℕ) : ℕ∞) :=
          add_le_add (hed_all x).1 (hed_all y).2
      _ = ((3 * (L - 1) : ℕ) : ℕ∞) := by push_cast; ring
  have hsc : D_K.IsStronglyConnected := Digraph.isStronglyConnected_iff_ediam_ne_top.mpr
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed_diam)
  have hdist_xz : ∀ x : V, D_K.dist x z ≤ L - 1 := fun x ↦ by
    rw [← Nat.cast_le (α := ℕ∞), hsc.natCast_dist_eq_edist]; exact (hed_all x).1
  have hdist_zx : ∀ x : V, D_K.dist z x ≤ 2 * (L - 1) := fun x ↦ by
    rw [← Nat.cast_le (α := ℕ∞), hsc.natCast_dist_eq_edist]; exact (hed_all x).2
  have hdiam : D_K.diam ≤ 3 * (L - 1) := by
    have : Nonempty V := hH_conn.nonempty
    obtain ⟨u₀, v₀, huv₀⟩ := hsc.exists_dist_eq_diam
    have htri := hsc.dist_triangle u₀ z v₀
    have h1 := hdist_xz u₀; have h2 := hdist_zx v₀
    rw [← huv₀]; omega
  exact ⟨K, D_K, asymmetricDigraph_toSimpleGraphInclusive_le hUH hU z lam,
    ⟨asymmetricDigraph_isOriented hU z lam, rfl⟩, hsc, hdist_xz, hdist_zx, hdiam⟩

end MainTheorem

end Papers.arxiv_2610_04660

end
