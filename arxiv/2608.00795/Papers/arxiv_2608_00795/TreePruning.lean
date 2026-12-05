module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eungyu Woo, Donghoon Shin, "Exact
   Algorithms for Minimum Steiner Point Trees", arXiv:2608.00795,
   https://arxiv.org/abs/2608.00795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00795.Defs
public import Papers.arxiv_2608_00795.FullSteinerCount

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leaf Pruning, Coordinate Deduplication, Path Straightening, and Degree-2 Suppression

This module formalizes the first part of Section 3.1 of Woo and Shin (*Exact Algorithms for Minimum
Steiner Point Trees with Bounded Edge Length*, `arXiv:2608.00795`):

* **Lemma 5 (`lemnoleaf`)**: An optimal STP-MSPBEL tree has no Steiner leaf
  (`no_steiner_leaf_of_optimal`), together with iterative leaf pruning (`exists_pruned_tree`) and
  coordinate deduplication (`exists_distinct_coords_of_tree`, `hasDistinctCoords_of_optimal`).
* **Lemma 6 (`lemstraight`)**: Replacing a path with `q` degree-2 Steiner vertices by `q` equally
  spaced points on the segment between its endpoints preserves the edge bound
  (`straighten_path_segment`, `straighten_degree_two_path`).
* **Reduced trees and degree-2 suppression**: The reduced-tree auxiliary vertex count identity
  (`reduced_aux_vertex_count`, `main.tex:207–215`) and weighted-tree degree-2 Steiner suppression
  (`WeightedSteinerTree`, `suppress_all_deg_two`).

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_00795

/-! ## General Tree and Degree Helpers -/

/-- Reindex a `GeometricSteinerTree` along an equality of Steiner counts `k₁ = k₂`. -/
def castSteinerTree {n k₁ k₂ : ℕ} {P : TerminalInstance n} (h : k₁ = k₂)
    (T : GeometricSteinerTree P k₁) : GeometricSteinerTree P k₂ :=
  h ▸ T

/-- Reindexing preserves the bottleneck length of a `GeometricSteinerTree`. -/
theorem bottleneck_castSteinerTree {n k₁ k₂ : ℕ} {P : TerminalInstance n} (h : k₁ = k₂)
    (T : GeometricSteinerTree P k₁) :
    (castSteinerTree h T).bottleneck = T.bottleneck := by
  subst h; rfl

private theorem support_getElem_eq_getVert {V : Type*} {G : SimpleGraph V} {u w : V}
    (p : G.Walk u w) (i : ℕ) (hi : i < p.support.length) :
    p.support[i] = p.getVert i := by
  induction p generalizing i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp
  | @cons a b c hab rest ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ,
        SimpleGraph.Walk.getVert_cons_succ]
      exact ih j (by simpa using hi)

private theorem walk_support_nodup_internal_ne_of_deg_one {V : Type*} {G : SimpleGraph V}
    {v₀ : V} (hdeg : (G.neighborSet v₀).ncard = 1) {u w : V} (p : G.Walk u w)
    (hp : p.IsPath) (hu : u ≠ v₀) (hw : w ≠ v₀) : v₀ ∉ p.support := by
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hdeg
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact fun h ↦ hu h.symm
  | @cons a b c hab rest ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    rintro (rfl | hmem)
    · exact hu rfl
    · by_cases hb : b = v₀
      · subst hb
        cases rest with
        | nil => exact hw rfl
        | @cons _ d _ hbd rest2 =>
          have ha_eq : a = y := by
            have : a ∈ G.neighborSet b := hab.symm
            rw [hy] at this
            exact this
          have hd_eq : d = y := by
            have : d ∈ G.neighborSet b := hbd
            rw [hy] at this
            exact this
          have hnd := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
          exact hnd.1 (Or.inr (by rw [ha_eq, ← hd_eq]; exact rest2.start_mem_support))
      · exact ih hp.of_cons hb hw hmem

private theorem lift_walk_comap {V W : Type*} {G : SimpleGraph V} (ι : W ↪ V)
    {u w : W} (p : G.Walk (ι u) (ι w))
    (hmem : ∀ x ∈ p.support, x ∈ Set.range ι) : (G.comap ι).Reachable u w := by
  generalize ha : ι u = a at p hmem
  generalize hb : ι w = b at p hmem
  induction p generalizing u w with
  | nil =>
    rw [ι.injective (ha.trans hb.symm)]
  | @cons x y z hxy rest ih =>
    subst ha
    obtain ⟨u', hu'⟩ := hmem y (by simp [SimpleGraph.Walk.start_mem_support])
    have hadj : (G.comap ι).Adj u u' := by
      change G.Adj (ι u) (ι u')
      rwa [hu']
    have hrest : ∀ t ∈ rest.support, t ∈ Set.range ι :=
      fun t ht ↦ hmem t (by simp [ht])
    exact hadj.reachable.trans (ih hu' hb hrest)

/-- Every vertex in a nontrivial finite tree has degree at least `1`. -/
theorem deg_pos_of_isTree_nontrivial {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hT : G.IsTree) (v : V) : 1 ≤ (G.neighborSet v).ncard := by
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hT.connected v w
  cases p with
  | nil => exact False.elim (hvw rfl)
  | @cons _ u _ hvu _ =>
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hvu⟩

/-- Handshaking lemma stated in terms of `Set.ncard`. -/
theorem sum_ncard_neighborSet_eq_twice_edgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∑ v : V, (G.neighborSet v).ncard = 2 * G.edgeSet.ncard := by
  classical
  have h1 : ∀ v : V, (G.neighborSet v).ncard = G.degree v := fun v ↦ by
    rw [SimpleGraph.degree, ← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  have h2 : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    exact G.coe_edgeFinset.symm
  simp_rw [h1, h2]
  exact G.sum_degrees_eq_twice_card_edges

/-- Endpoint extraction for an edge in `G.edgeSet`. -/
theorem exists_endpoints_of_mem_edgeSet {V : Type*} {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) : ∃ u v : V, e = s(u, v) ∧ G.Adj u v := by
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, v, rfl, he⟩

/-! ## Lemma 5 (`lemnoleaf`): Leaf Pruning and Deduplication -/

/-- Predicate asserting that a geometric Steiner tree is *reduced*: every Steiner vertex has degree
at least `3` (neither a Steiner leaf nor a degree-2 subdivision point). -/
def GeometricSteinerTree.IsReduced {n k : ℕ} {P : TerminalInstance n}
    (T : GeometricSteinerTree P k) : Prop :=
  ∀ s : Fin k, 3 ≤ (T.graph.neighborSet (Fin.natAdd n s)).ncard

/-- Characterization of `IsReduced`. -/
theorem GeometricSteinerTree.isReduced_iff {n k : ℕ} {P : TerminalInstance n}
    (T : GeometricSteinerTree P k) :
    T.IsReduced ↔ ∀ s : Fin k, 3 ≤ (T.graph.neighborSet (Fin.natAdd n s)).ncard := Iff.rfl

/-- Deleting a Steiner leaf from a `GeometricSteinerTree P (k + 1)` yields a
`GeometricSteinerTree P k` whose bottleneck is at most that of the original tree. -/
theorem exists_deleteLeaf {n k : ℕ} {P : TerminalInstance n}
    (T : GeometricSteinerTree P (k + 1)) (s : Fin (k + 1))
    (hleaf : (T.graph.neighborSet (Fin.natAdd n s)).ncard = 1) :
    ∃ T' : GeometricSteinerTree P k, T'.bottleneck ≤ T.bottleneck := by
  classical
  let v₀ : Fin (n + (k + 1)) := Fin.natAdd n s
  let ι : Fin (n + k) ↪ Fin (n + (k + 1)) := Fin.succAboveEmb v₀
  have hι_val : ∀ v : Fin (n + k),
      (ι v).val = if v.val < v₀.val then v.val else v.val + 1 := by
    intro v
    change (Fin.succAbove v₀ v).val = _
    simp only [Fin.succAbove]
    by_cases h : v.val < v₀.val
    · have hlt : v.castSucc < v₀ := by simpa [Fin.lt_def] using h
      simp [hlt, h]
    · have hlt : ¬(v.castSucc < v₀) := by simpa [Fin.lt_def] using h
      simp [hlt, h]
  have hι_term : ∀ i : Fin n, ι (Fin.castAdd k i) = Fin.castAdd (k + 1) i := by
    intro i
    apply Fin.ext
    rw [hι_val]
    have hlt : (Fin.castAdd k i).val < v₀.val := by
      change i.val < n + s.val
      omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    rfl
  have hι_ne : ∀ v : Fin (n + k), ι v ≠ v₀ := by
    intro v h
    have hv := congrArg Fin.val h
    rw [hι_val] at hv
    split_ifs at hv <;> omega
  have hι_surj : ∀ w : Fin (n + (k + 1)), w ≠ v₀ → w ∈ Set.range ι := by
    intro w hw
    have hw_ne : w.val ≠ v₀.val := fun h ↦ hw (Fin.ext h)
    by_cases hlt : w.val < v₀.val
    · refine ⟨⟨w.val, by omega⟩, Fin.ext ?_⟩
      rw [hι_val]
      simp [hlt]
    · refine ⟨⟨w.val - 1, by omega⟩, Fin.ext ?_⟩
      rw [hι_val]
      have hnot : ¬(w.val - 1 < v₀.val) := by omega
      simp [hnot]
      omega
  let G' : SimpleGraph (Fin (n + k)) := T.graph.comap ι
  have hconn' : G'.Connected := by
    have hne : Nonempty (Fin (n + k)) := by
      by_cases hn0 : 0 < n + k
      · exact ⟨⟨0, hn0⟩⟩
      · exfalso
        obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hleaf
        have hadj : T.graph.Adj v₀ y := by
          change y ∈ T.graph.neighborSet v₀
          rw [hy]; exact Set.mem_singleton y
        have : v₀ = y := Fin.ext (by omega)
        exact T.graph.loopless.irrefl v₀ (this ▸ hadj)
    refine ⟨fun u w ↦ ?_⟩
    obtain ⟨p⟩ := T.isTree.connected (ι u) (ι w)
    have hnot : v₀ ∉ p.bypass.support :=
      walk_support_nodup_internal_ne_of_deg_one hleaf p.bypass
        (SimpleGraph.Walk.bypass_isPath p) (hι_ne u) (hι_ne w)
    exact lift_walk_comap ι p.bypass fun x hx ↦
      hι_surj x (fun hxv ↦ hnot (hxv ▸ hx))
  have hisTree' : G'.IsTree := ⟨hconn', T.isTree.isAcyclic.of_comap ι⟩
  let T' : GeometricSteinerTree P k :=
    { graph := G'
      isTree := hisTree'
      coord := fun v ↦ T.coord (ι v)
      coord_terminal := fun i ↦ by rw [hι_term, T.coord_terminal] }
  refine ⟨T', ?_⟩
  rw [T'.bottleneck_le_iff T.bottleneck_nonneg]
  intro u v hadj
  exact T.lpNorm_le_bottleneck hadj

/-- **Lemma 5 (`lemnoleaf`)**: An optimal STP-MSPBEL tree has no Steiner leaf
(`main.tex:179–186`). -/
theorem no_steiner_leaf_of_optimal {n k : ℕ} {P : TerminalInstance n}
    (T : GeometricSteinerTree P k) (hfeas : T.IsFeasible) (hopt : k = optSteinerCount P)
    (s : Fin k) : (T.graph.neighborSet (Fin.natAdd n s)).ncard ≠ 1 := by
  intro hleaf
  cases k with
  | zero => exact Fin.elim0 s
  | succ k' =>
    obtain ⟨T', hbot⟩ := exists_deleteLeaf T s hleaf
    have hfeas' : T'.IsFeasible :=
      (T'.isFeasible_iff_bottleneck_le).mpr (hbot.trans ((T.isFeasible_iff_bottleneck_le).mp hfeas))
    have hle : optSteinerCount P ≤ k' := optSteinerCount_le T' hfeas'
    omega

/-- Iterative leaf pruning: every geometric Steiner tree with `n ≥ 1` terminals can be pruned
to a tree with `k' ≤ k` Steiner points, bottleneck `≤ T.bottleneck`, and every Steiner vertex
of degree at least `2`. -/
theorem exists_pruned_tree {n k : ℕ} {P : TerminalInstance n} (hn : 1 ≤ n)
    (T : GeometricSteinerTree P k) :
    ∃ (k' : ℕ) (T' : GeometricSteinerTree P k'),
      k' ≤ k ∧ T'.bottleneck ≤ T.bottleneck ∧
      ∀ s : Fin k', 2 ≤ (T'.graph.neighborSet (Fin.natAdd n s)).ncard := by
  induction k with
  | zero =>
    exact ⟨0, T, le_rfl, le_rfl, fun s ↦ Fin.elim0 s⟩
  | succ k ih =>
    by_cases hex : ∃ s : Fin (k + 1), (T.graph.neighborSet (Fin.natAdd n s)).ncard = 1
    · obtain ⟨s, hs⟩ := hex
      obtain ⟨T₁, hbot₁⟩ := exists_deleteLeaf T s hs
      obtain ⟨k', T', hk', hbot', hdeg'⟩ := ih T₁
      exact ⟨k', T', by omega, hbot'.trans hbot₁, hdeg'⟩
    · push Not at hex
      refine ⟨k + 1, T, le_rfl, le_rfl, fun s ↦ ?_⟩
      have : Nontrivial (Fin (n + (k + 1))) := Fin.nontrivial_iff_two_le.mpr (by omega)
      have hpos : 1 ≤ (T.graph.neighborSet (Fin.natAdd n s)).ncard :=
        deg_pos_of_isTree_nontrivial T.isTree _
      have hne1 := hex s
      omega

/-- Coordinate deduplication: identifying coincident vertices of any `GeometricSteinerTree P k`
and extracting a spanning tree yields a tree with distinct coordinates (`HasDistinctCoords`),
`k' ≤ k` Steiner points, `T'.bottleneck ≤ T.bottleneck`, and strict decrease `k' < k` whenever
the original tree had coincident vertices (`main.tex` lines 311, 316, 592). -/
theorem exists_distinct_coords_of_tree {n k : ℕ} {P : TerminalInstance n} (hn : 1 ≤ n)
    (T : GeometricSteinerTree P k) :
    ∃ (k' : ℕ) (T' : GeometricSteinerTree P k'),
      k' ≤ k ∧ T'.HasDistinctCoords ∧ T'.bottleneck ≤ T.bottleneck ∧
      (¬ T.HasDistinctCoords → k' < k) := by
  classical
  let imgAll : Finset (Fin 2 → ℝ) := Finset.univ.image T.coord
  let imgTerm : Finset (Fin 2 → ℝ) := Finset.univ.image P.pos
  have hsub : imgTerm ⊆ imgAll := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_image.mpr ⟨Fin.castAdd k i, Finset.mem_univ _, T.coord_terminal i⟩
  have hcard_term : imgTerm.card = n := by
    rw [Finset.card_image_of_injective _ P.pos_injective, Finset.card_univ, Fintype.card_fin]
  let imgSt : Finset (Fin 2 → ℝ) := imgAll \ imgTerm
  let k' : ℕ := imgSt.card
  have hcard_union : n + k' = imgAll.card := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    change k' + imgTerm.card = imgAll.card at h
    omega
  have hcard_all_le : imgAll.card ≤ n + k := by
    calc imgAll.card ≤ (Finset.univ : Finset (Fin (n + k))).card := Finset.card_image_le
      _ = n + k := by simp
  have hk'_le : k' ≤ k := by omega
  let eSt : Fin k' ≃ imgSt := (Fintype.equivFinOfCardEq (by simp [k'])).symm
  let coord' : Fin (n + k') → (Fin 2 → ℝ) := fun v ↦
    if h : v.val < n then P.pos ⟨v.val, h⟩
    else (eSt ⟨v.val - n, by omega⟩).val
  have hcoord'_term : ∀ i : Fin n, coord' (Fin.castAdd k' i) = P.pos i := fun i ↦ by
    simp [coord', i.isLt]
  have hcoord'_inj : Function.Injective coord' := by
    intro u v huv
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [coord', hu, hv, ↓reduceDIte] at huv
      have hfin := P.pos_injective huv
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    · exfalso
      simp only [coord', hu, hv, ↓reduceDIte] at huv
      have hmem : (eSt ⟨v.val - n, by omega⟩).val ∈ imgSt := (eSt _).property
      have hnot : (eSt ⟨v.val - n, by omega⟩).val ∉ imgTerm := (Finset.mem_sdiff.mp hmem).2
      rw [← huv] at hnot
      exact hnot (Finset.mem_image.mpr ⟨⟨u.val, hu⟩, Finset.mem_univ _, rfl⟩)
    · exfalso
      simp only [coord', hu, hv, ↓reduceDIte] at huv
      have hmem : (eSt ⟨u.val - n, by omega⟩).val ∈ imgSt := (eSt _).property
      have hnot : (eSt ⟨u.val - n, by omega⟩).val ∉ imgTerm := (Finset.mem_sdiff.mp hmem).2
      rw [huv] at hnot
      exact hnot (Finset.mem_image.mpr ⟨⟨v.val, hv⟩, Finset.mem_univ _, rfl⟩)
    · simp only [coord', hu, hv, ↓reduceDIte] at huv
      have heq : eSt ⟨u.val - n, by omega⟩ = eSt ⟨v.val - n, by omega⟩ := Subtype.ext huv
      have hidx : u.val - n = v.val - n := by simpa using congrArg Fin.val (eSt.injective heq)
      exact Fin.ext (by omega)
  have hcoord'_mem : ∀ w : Fin (n + k'), coord' w ∈ imgAll := by
    intro w
    by_cases hw : w.val < n
    · simp only [coord', hw, ↓reduceDIte]
      exact hsub (Finset.mem_image.mpr ⟨⟨w.val, hw⟩, Finset.mem_univ _, rfl⟩)
    · simp only [coord', hw, ↓reduceDIte]
      exact (Finset.mem_sdiff.mp (eSt ⟨w.val - n, by omega⟩).property).1
  have hcoord'_surj : ∀ x ∈ imgAll, ∃ w : Fin (n + k'), coord' w = x := by
    intro x hx
    by_cases hxt : x ∈ imgTerm
    · rcases Finset.mem_image.mp hxt with ⟨i, _, rfl⟩
      exact ⟨Fin.castAdd k' i, hcoord'_term i⟩
    · have hxs : x ∈ imgSt := Finset.mem_sdiff.mpr ⟨hx, hxt⟩
      let s := eSt.symm ⟨x, hxs⟩
      refine ⟨Fin.natAdd n s, ?_⟩
      have hnot : ¬((Fin.natAdd n s).val < n) := by simp
      simp only [coord', hnot, ↓reduceDIte]
      have hsub_eq : (Fin.natAdd n s).val - n = s.val := by simp
      have hfin : (⟨(Fin.natAdd n s).val - n, by omega⟩ : Fin k') = s := Fin.ext hsub_eq
      rw [hfin]
      exact congrArg Subtype.val (eSt.apply_symm_apply ⟨x, hxs⟩)
  let Q : SimpleGraph (Fin (n + k')) :=
    { Adj a b := a ≠ b ∧ ∃ u v : Fin (n + k),
        T.graph.Adj u v ∧ T.coord u = coord' a ∧ T.coord v = coord' b
      symm := ⟨fun _ _ ⟨hne, u, v, huv, hu, hv⟩ ↦ ⟨hne.symm, v, u, huv.symm, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hQ_conn : Q.Connected := by
    have : Nonempty (Fin (n + k')) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (hcoord'_mem a)
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (hcoord'_mem b)
    obtain ⟨p⟩ := T.isTree.connected u v
    have hreach : ∀ {x y : Fin (n + k)} (r : T.graph.Walk x y)
        (a' b' : Fin (n + k')), T.coord x = coord' a' → T.coord y = coord' b' →
        Q.Reachable a' b' := by
      intro x y r
      induction r with
      | nil =>
        intro a' b' ha' hb'
        rw [hcoord'_inj (ha'.symm.trans hb')]
      | @cons x₁ x₂ x₃ hx₁₂ rest ih =>
        intro a' b' ha' hb'
        obtain ⟨c', hc'⟩ := hcoord'_surj (T.coord x₂)
          (Finset.mem_image.mpr ⟨x₂, Finset.mem_univ _, rfl⟩)
        have hstep : Q.Reachable a' c' := by
          by_cases hac : a' = c'
          · subst hac; exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable ⟨hac, x₁, x₂, hx₁₂, ha', hc'.symm⟩
        exact hstep.trans (ih c' b' hc'.symm hb')
    exact hreach p a b hu hv
  obtain ⟨G', hG'_le, hG'_tree⟩ := hQ_conn.exists_isTree_le
  let T' : GeometricSteinerTree P k' :=
    { graph := G'
      isTree := hG'_tree
      coord := coord'
      coord_terminal := hcoord'_term }
  refine ⟨k', T', hk'_le, (T'.hasDistinctCoords_iff).mpr hcoord'_inj, ?_, ?_⟩
  · rw [T'.bottleneck_le_iff T.bottleneck_nonneg]
    intro a b hab
    obtain ⟨_, u, v, huv, hu, hv⟩ := hG'_le hab
    change lpNorm P.metric (coord' a - coord' b) ≤ T.bottleneck
    rw [← hu, ← hv]
    exact T.lpNorm_le_bottleneck huv
  · intro hnotinj
    have hlt : imgAll.card < (Finset.univ : Finset (Fin (n + k))).card := by
      by_contra hge
      have heq : imgAll.card = (Finset.univ : Finset (Fin (n + k))).card :=
        le_antisymm Finset.card_image_le (not_lt.mp hge)
      have hinj_on := Finset.injOn_of_card_image_eq heq
      exact hnotinj ((T.hasDistinctCoords_iff).mpr
        fun u v huv ↦ hinj_on (Finset.mem_univ u) (Finset.mem_univ v) huv)
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    omega

/-- Every optimal STP-MSPBEL tree has distinct vertex coordinates (`HasDistinctCoords`). -/
theorem hasDistinctCoords_of_optimal {n k : ℕ} {P : TerminalInstance n} (hn : 1 ≤ n)
    (T : GeometricSteinerTree P k) (hfeas : T.IsFeasible) (hopt : k = optSteinerCount P) :
    T.HasDistinctCoords := by
  by_contra hnot
  obtain ⟨k', T', _, _, hbot, hlt⟩ := exists_distinct_coords_of_tree hn T
  have hfeas' : T'.IsFeasible :=
    (T'.isFeasible_iff_bottleneck_le).mpr (hbot.trans ((T.isFeasible_iff_bottleneck_le).mp hfeas))
  have hle : optSteinerCount P ≤ k' := optSteinerCount_le T' hfeas'
  have := hlt hnot
  omega

/-! ## Lemma 6 (`lemstraight`): Straightening Degree-2 Steiner Paths -/

/-- Equally spaced subdivision point `j / (q + 1)` along the straight segment from `u` to `w`. -/
noncomputable def equalSubdivPoint (u w : Fin 2 → ℝ) (q : ℕ) (j : ℕ) : Fin 2 → ℝ :=
  (1 - (j : ℝ) / ((q + 1 : ℕ) : ℝ)) • u + ((j : ℝ) / ((q + 1 : ℕ) : ℝ)) • w

/-- Consecutive equally spaced points along `[u, w]` differ by `(1 / (q + 1)) • (w - u)`. -/
theorem equalSubdivPoint_succ_sub (u w : Fin 2 → ℝ) (q j : ℕ) :
    equalSubdivPoint u w q (j + 1) - equalSubdivPoint u w q j =
      (1 / ((q + 1 : ℕ) : ℝ)) • (w - u) := by
  have hpos : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  ext c
  simp only [equalSubdivPoint, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp [hpos]
  ring

/-- **Lemma 6 (`lemstraight`, segment form)**: A chain of `q + 1` edges of `L_p` length at most `B`
between `u` and `w` satisfies `‖u - w‖_p ≤ (q + 1) * B`, and replacing the `q` intermediate points
by `q` equally spaced points on the segment `[u, w]` preserves the edge bound `B`
(`main.tex:188–195`). -/
theorem straighten_path_segment (p : LpMetricParam) (u w : Fin 2 → ℝ) (q : ℕ) (B : ℝ)
    (v : Fin (q + 2) → (Fin 2 → ℝ)) (hv0 : v 0 = u) (hvlast : v (Fin.last (q + 1)) = w)
    (hstep : ∀ j : Fin (q + 1), lpNorm p (v j.castSucc - v j.succ) ≤ B) :
    lpNorm p (u - w) ≤ ((q + 1 : ℕ) : ℝ) * B ∧
      equalSubdivPoint u w q 0 = u ∧
      equalSubdivPoint u w q (q + 1) = w ∧
      ∀ j : Fin (q + 1),
        lpNorm p (equalSubdivPoint u w q j.val - equalSubdivPoint u w q (j.val + 1)) ≤ B := by
  have htri : ∀ m (hm : m ≤ q + 1),
      lpNorm p (v 0 - v ⟨m, by omega⟩) ≤ (m : ℝ) * B := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [lpNorm_zero]
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hstep ⟨m, by omega⟩
      have hsplit : v 0 - v ⟨m + 1, by omega⟩ =
          (v 0 - v ⟨m, by omega⟩) + (v ⟨m, by omega⟩ - v ⟨m + 1, by omega⟩) := by
        ext c; simp
      rw [hsplit]
      calc lpNorm p ((v 0 - v ⟨m, by omega⟩) + (v ⟨m, by omega⟩ - v ⟨m + 1, by omega⟩))
          ≤ lpNorm p (v 0 - v ⟨m, by omega⟩) + lpNorm p (v ⟨m, by omega⟩ - v ⟨m + 1, by omega⟩) :=
            lpNorm_add_le p _ _
        _ ≤ (m : ℝ) * B + B := add_le_add h1 h2
        _ = ((m + 1 : ℕ) : ℝ) * B := by push_cast; ring
  have hdist : lpNorm p (u - w) ≤ ((q + 1 : ℕ) : ℝ) * B := by
    have h := htri (q + 1) le_rfl
    rwa [hv0, show (⟨q + 1, by omega⟩ : Fin (q + 2)) = Fin.last (q + 1) from rfl, hvlast] at h
  have hpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  refine ⟨hdist, ?_, ?_, ?_⟩
  · ext c; simp [equalSubdivPoint]
  · ext c
    simp only [equalSubdivPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_self hpos.ne']
    ring
  · intro j
    rw [lpNorm_sub_comm, equalSubdivPoint_succ_sub, lpNorm_smul,
      abs_of_nonneg (by positivity), lpNorm_sub_comm]
    calc 1 / ((q + 1 : ℕ) : ℝ) * lpNorm p (u - w)
        ≤ 1 / ((q + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) * B) := by gcongr
      _ = B := by field_simp [hpos.ne']

/-- **Lemma 6 (`lemstraight`, tree form)**: Given a `GeometricSteinerTree P k` and a simple path
`p` of length `q + 1` between vertices `u` and `w` whose `q` internal vertices are degree-2
Steiner vertices, replacing those `q` internal vertices' coordinates by the `q` equally spaced
points on the segment from `T.coord u` to `T.coord w` yields a `GeometricSteinerTree P k` with
the same topology and `T'.bottleneck ≤ T.bottleneck` (`main.tex:188–195`). -/
theorem straighten_degree_two_path {n k q : ℕ} {P : TerminalInstance n}
    (T : GeometricSteinerTree P k) {u w : Fin (n + k)} (p : T.graph.Walk u w)
    (hp : p.IsPath) (hlen : p.length = q + 1)
    (hinternal_steiner : ∀ j : Fin (q + 2), 0 < j.val → j.val < q + 1 →
      n ≤ (p.getVert j.val).val)
    (hinternal_deg : ∀ j : Fin (q + 2), 0 < j.val → j.val < q + 1 →
      (T.graph.neighborSet (p.getVert j.val)).ncard = 2) :
    ∃ T' : GeometricSteinerTree P k,
      T'.graph = T.graph ∧
      T'.bottleneck ≤ T.bottleneck ∧
      (∀ v : Fin (n + k), v ∉ p.support.tail.dropLast → T'.coord v = T.coord v) ∧
      (∀ j : Fin (q + 2),
        T'.coord (p.getVert j.val) = equalSubdivPoint (T.coord u) (T.coord w) q j.val) := by
  classical
  have hget_inj : ∀ j₁ j₂ : Fin (q + 2), p.getVert j₁.val = p.getVert j₂.val → j₁ = j₂ := by
    intro j₁ j₂ heq
    have hnd := hp.support_nodup
    have hlen_s : p.support.length = q + 2 := by rw [SimpleGraph.Walk.length_support, hlen]
    have h1 : p.support[j₁.val]'(by omega) = p.getVert j₁.val :=
      support_getElem_eq_getVert p j₁.val (by omega)
    have h2 : p.support[j₂.val]'(by omega) = p.getVert j₂.val :=
      support_getElem_eq_getVert p j₂.val (by omega)
    have heq' : p.support[j₁.val]'(by omega) = p.support[j₂.val]'(by omega) := by rw [h1, h2, heq]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq')
  have hseg := straighten_path_segment P.metric (T.coord u) (T.coord w) q T.bottleneck
    (fun j ↦ T.coord (p.getVert j.val))
    (by simp)
    (by simp [Fin.last, ← hlen])
    (fun j ↦ T.lpNorm_le_bottleneck (p.adj_getVert_succ (i := j.val) (by omega)))
  let coord' : Fin (n + k) → (Fin 2 → ℝ) := fun v ↦
    if h : ∃ j : Fin (q + 2), 0 < j.val ∧ j.val < q + 1 ∧ p.getVert j.val = v then
      equalSubdivPoint (T.coord u) (T.coord w) q (Classical.choose h).val
    else T.coord v
  have hcoord'_get : ∀ j : Fin (q + 2),
      coord' (p.getVert j.val) = equalSubdivPoint (T.coord u) (T.coord w) q j.val := by
    intro j
    by_cases hmid : 0 < j.val ∧ j.val < q + 1
    · have hex : ∃ j' : Fin (q + 2), 0 < j'.val ∧ j'.val < q + 1 ∧
          p.getVert j'.val = p.getVert j.val := ⟨j, hmid.1, hmid.2, rfl⟩
      simp only [coord', hex, ↓reduceDIte]
      have hch := hget_inj (Classical.choose hex) j (Classical.choose_spec hex).2.2
      rw [hch]
    · have hno : ¬∃ j' : Fin (q + 2), 0 < j'.val ∧ j'.val < q + 1 ∧
          p.getVert j'.val = p.getVert j.val := by
        rintro ⟨j', h1, h2, h3⟩
        have := hget_inj j' j h3
        subst this
        exact hmid ⟨h1, h2⟩
      simp only [coord', hno, ↓reduceDIte]
      have hcases : j.val = 0 ∨ j.val = q + 1 := by omega
      rcases hcases with h0 | hq
      · rw [h0, SimpleGraph.Walk.getVert_zero, hseg.2.1]
      · rw [hq, hseg.2.2.1, ← hlen, SimpleGraph.Walk.getVert_length]
  have hcoord'_term : ∀ i : Fin n, coord' (Fin.castAdd k i) = P.pos i := by
    intro i
    have hno : ¬∃ j : Fin (q + 2), 0 < j.val ∧ j.val < q + 1 ∧
        p.getVert j.val = Fin.castAdd k i := by
      rintro ⟨j, h1, h2, h3⟩
      have := hinternal_steiner j h1 h2
      rw [h3] at this
      simp at this
      omega
    simp only [coord', hno, ↓reduceDIte, T.coord_terminal]
  let T' : GeometricSteinerTree P k :=
    { graph := T.graph
      isTree := T.isTree
      coord := coord'
      coord_terminal := hcoord'_term }
  have hneigh_mid : ∀ (j : Fin (q + 2)), 0 < j.val → j.val < q + 1 →
      T.graph.neighborSet (p.getVert j.val) =
        {p.getVert (j.val - 1), p.getVert (j.val + 1)} := by
    intro j h1 h2
    have hadj_prev : T.graph.Adj (p.getVert j.val) (p.getVert (j.val - 1)) := by
      have := p.adj_getVert_succ (i := j.val - 1) (by omega)
      rw [show j.val - 1 + 1 = j.val by omega] at this
      exact this.symm
    have hadj_next : T.graph.Adj (p.getVert j.val) (p.getVert (j.val + 1)) :=
      p.adj_getVert_succ (by omega)
    have hne : p.getVert (j.val - 1) ≠ p.getVert (j.val + 1) := fun heq ↦ by
      have hv : j.val - 1 = j.val + 1 := by
        simpa using congrArg Fin.val (hget_inj ⟨j.val - 1, by omega⟩ ⟨j.val + 1, by omega⟩ heq)
      omega
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · intro x hx
      rcases hx with rfl | rfl
      · exact hadj_prev
      · exact hadj_next
    · rw [hinternal_deg j h1 h2, Set.ncard_pair hne]
  refine ⟨T', rfl, ?_, ?_, hcoord'_get⟩
  · rw [T'.bottleneck_le_iff T.bottleneck_nonneg]
    intro a b hab
    by_cases ha : ∃ j : Fin (q + 2), 0 < j.val ∧ j.val < q + 1 ∧ p.getVert j.val = a
    · obtain ⟨j, h1, h2, rfl⟩ := ha
      have hb_mem : b ∈ T.graph.neighborSet (p.getVert j.val) := hab
      rw [hneigh_mid j h1 h2] at hb_mem
      rcases hb_mem with rfl | rfl
      · change lpNorm P.metric (coord' (p.getVert j.val) - coord' (p.getVert (j.val - 1))) ≤ _
        rw [hcoord'_get j, hcoord'_get ⟨j.val - 1, by omega⟩, lpNorm_sub_comm]
        have hstep := hseg.2.2.2 ⟨j.val - 1, by omega⟩
        simpa [show j.val - 1 + 1 = j.val by omega] using hstep
      · change lpNorm P.metric (coord' (p.getVert j.val) - coord' (p.getVert (j.val + 1))) ≤ _
        rw [hcoord'_get j, hcoord'_get ⟨j.val + 1, by omega⟩]
        exact hseg.2.2.2 ⟨j.val, by omega⟩
    · by_cases hb : ∃ j : Fin (q + 2), 0 < j.val ∧ j.val < q + 1 ∧ p.getVert j.val = b
      · obtain ⟨j, h1, h2, rfl⟩ := hb
        have ha_mem : a ∈ T.graph.neighborSet (p.getVert j.val) := hab.symm
        rw [hneigh_mid j h1 h2] at ha_mem
        rcases ha_mem with rfl | rfl
        · change lpNorm P.metric (coord' (p.getVert (j.val - 1)) - coord' (p.getVert j.val)) ≤ _
          rw [hcoord'_get ⟨j.val - 1, by omega⟩, hcoord'_get j]
          have hstep := hseg.2.2.2 ⟨j.val - 1, by omega⟩
          simpa [show j.val - 1 + 1 = j.val by omega] using hstep
        · change lpNorm P.metric (coord' (p.getVert (j.val + 1)) - coord' (p.getVert j.val)) ≤ _
          rw [hcoord'_get ⟨j.val + 1, by omega⟩, hcoord'_get j, lpNorm_sub_comm]
          exact hseg.2.2.2 ⟨j.val, by omega⟩
      · change lpNorm P.metric (coord' a - coord' b) ≤ _
        simp only [coord', ha, hb, ↓reduceDIte]
        exact T.lpNorm_le_bottleneck hab
  · intro v hv
    have hno : ¬∃ j : Fin (q + 2), 0 < j.val ∧ j.val < q + 1 ∧ p.getVert j.val = v := by
      rintro ⟨j, h1, h2, rfl⟩
      apply hv
      have hlen_s : p.support.length = q + 2 := by rw [SimpleGraph.Walk.length_support, hlen]
      have hmem_idx : p.support[j.val]'(by omega) = p.getVert j.val :=
        support_getElem_eq_getVert p j.val (by omega)
      rw [← hmem_idx]
      have htail_len : p.support.tail.length = q + 1 := by simp [hlen_s]
      have hdrop_len : p.support.tail.dropLast.length = q := by simp [htail_len]
      have hget : p.support.tail.dropLast[j.val - 1]'(by omega) = p.support[j.val]'(by omega) := by
        rw [List.getElem_dropLast, List.getElem_tail]
        congr 1
        omega
      rw [← hget]
      exact List.getElem_mem (by omega)
    change coord' v = T.coord v
    simp only [coord', hno, ↓reduceDIte]

/-! ## Reduced Tree Auxiliary Count and Weighted Degree-2 Suppression -/

/-- Auxiliary vertex count identity for a reduced tree on `n ≥ 3` terminals (`main.tex:207–215`):
`∑_{p ∈ P} (deg(p) - 1) + ∑_{v ∈ B} (deg(v) - 2) = n - 2`, and `k ≤ n - 2`. -/
theorem reduced_aux_vertex_count {n k : ℕ} {P : TerminalInstance n} (hn : 3 ≤ n)
    (T : GeometricSteinerTree P k) (hred : T.IsReduced) :
    (∑ i : Fin n, ((T.graph.neighborSet (Fin.castAdd k i)).ncard - 1)) +
      (∑ s : Fin k, ((T.graph.neighborSet (Fin.natAdd n s)).ncard - 2)) = n - 2 ∧
      k ≤ n - 2 := by
  have : Nontrivial (Fin (n + k)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hsum_all : ∑ v : Fin (n + k), (T.graph.neighborSet v).ncard = 2 * (n + k - 1) := by
    rw [sum_ncard_neighborSet_eq_twice_edgeSet]
    have hcard := T.isTree.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    omega
  have hsplit : ∑ v : Fin (n + k), (T.graph.neighborSet v).ncard =
      (∑ i : Fin n, (T.graph.neighborSet (Fin.castAdd k i)).ncard) +
      (∑ s : Fin k, (T.graph.neighborSet (Fin.natAdd n s)).ncard) :=
    Fin.sum_univ_add (fun v ↦ (T.graph.neighborSet v).ncard)
  have hdeg_t : ∀ i : Fin n, 1 ≤ (T.graph.neighborSet (Fin.castAdd k i)).ncard :=
    fun i ↦ deg_pos_of_isTree_nontrivial T.isTree _
  have hsub_t : (∑ i : Fin n, ((T.graph.neighborSet (Fin.castAdd k i)).ncard - 1)) + n =
      ∑ i : Fin n, (T.graph.neighborSet (Fin.castAdd k i)).ncard := by
    have h : ∑ i : Fin n, (((T.graph.neighborSet (Fin.castAdd k i)).ncard - 1) + 1) =
        ∑ i : Fin n, (T.graph.neighborSet (Fin.castAdd k i)).ncard :=
      Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hdeg_t i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h
    exact h
  have hsub_s : (∑ s : Fin k, ((T.graph.neighborSet (Fin.natAdd n s)).ncard - 2)) + 2 * k =
      ∑ s : Fin k, (T.graph.neighborSet (Fin.natAdd n s)).ncard := by
    have h : ∑ s : Fin k, (((T.graph.neighborSet (Fin.natAdd n s)).ncard - 2) + 2) =
        ∑ s : Fin k, (T.graph.neighborSet (Fin.natAdd n s)).ncard :=
      Finset.sum_congr rfl fun s _ ↦ Nat.sub_add_cancel (by have := hred s; omega)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h
    omega
  have h3k : 3 * k ≤ ∑ s : Fin k, (T.graph.neighborSet (Fin.natAdd n s)).ncard := by
    calc 3 * k = ∑ _ : Fin k, 3 := by simp [mul_comm]
      _ ≤ ∑ s : Fin k, (T.graph.neighborSet (Fin.natAdd n s)).ncard :=
        Finset.sum_le_sum fun s _ ↦ hred s
  have hn_le : n ≤ ∑ i : Fin n, (T.graph.neighborSet (Fin.castAdd k i)).ncard := by
    calc n = ∑ _ : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, (T.graph.neighborSet (Fin.castAdd k i)).ncard :=
        Finset.sum_le_sum fun i _ ↦ hdeg_t i
  omega

/-- A geometric Steiner tree equipped with integer segment counts `weight e` bounding each edge
length by `(weight e) * B`, used across degree-2 suppression, splitting, and beading. -/
@[ext]
structure WeightedSteinerTree {n : ℕ} (P : TerminalInstance n) (k : ℕ) (B : ℝ) where
  /-- Underlying geometric Steiner tree. -/
  tree : GeometricSteinerTree P k
  /-- Nonnegative integer segment count assigned to each unordered edge. -/
  weight : Sym2 (Fin (n + k)) → ℕ
  /-- Every edge `uv` has `L_p` length at most `weight s(u, v) * B`. -/
  weight_bound : ∀ u v : Fin (n + k), tree.graph.Adj u v →
    lpNorm P.metric (tree.coord u - tree.coord v) ≤ (weight s(u, v) : ℝ) * B

namespace WeightedSteinerTree

/-- Finite set of edges of a `WeightedSteinerTree`. -/
noncomputable def edgeFinset {n k : ℕ} {P : TerminalInstance n} {B : ℝ}
    (W : WeightedSteinerTree P k B) : Finset (Sym2 (Fin (n + k))) :=
  (Set.toFinite W.tree.graph.edgeSet).toFinset

/-- Membership in `W.edgeFinset` matches `W.tree.graph.edgeSet`. -/
@[simp]
theorem mem_edgeFinset {n k : ℕ} {P : TerminalInstance n} {B : ℝ}
    (W : WeightedSteinerTree P k B) (e : Sym2 (Fin (n + k))) :
    e ∈ W.edgeFinset ↔ e ∈ W.tree.graph.edgeSet :=
  Set.Finite.mem_toFinset _

/-- Cardinality of `W.edgeFinset` equals `W.tree.graph.edgeSet.ncard`. -/
theorem card_edgeFinset {n k : ℕ} {P : TerminalInstance n} {B : ℝ}
    (W : WeightedSteinerTree P k B) :
    W.edgeFinset.card = W.tree.graph.edgeSet.ncard := by
  rw [edgeFinset, ← Set.ncard_eq_toFinset_card W.tree.graph.edgeSet (Set.toFinite _)]

/-- Total edge weight `∑_{e ∈ E(W)} weight e`. -/
noncomputable def totalWeight {n k : ℕ} {P : TerminalInstance n} {B : ℝ}
    (W : WeightedSteinerTree P k B) : ℕ :=
  ∑ e ∈ W.edgeFinset, W.weight e

/-- Formula for `totalWeight`. -/
theorem totalWeight_eq {n k : ℕ} {P : TerminalInstance n} {B : ℝ}
    (W : WeightedSteinerTree P k B) :
    W.totalWeight = ∑ e ∈ W.edgeFinset, W.weight e := by rfl

end WeightedSteinerTree

/-- 1-step suppression of a degree-2 Steiner vertex in a weighted tree. -/
private theorem suppress_deg_two_step {n k : ℕ} {P : TerminalInstance n} {B : ℝ}
    (W : WeightedSteinerTree P (k + 1) B) (s : Fin (k + 1))
    (hdeg2 : (W.tree.graph.neighborSet (Fin.natAdd n s)).ncard = 2) :
    ∃ W' : WeightedSteinerTree P k B,
      W'.totalWeight = W.totalWeight ∧
      (∀ s' : Fin k, ∃ s₀ : Fin (k + 1),
        (W'.tree.graph.neighborSet (Fin.natAdd n s')).ncard =
          (W.tree.graph.neighborSet (Fin.natAdd n s₀)).ncard) := by
  classical
  let v₀ : Fin (n + (k + 1)) := Fin.natAdd n s
  let ι : Fin (n + k) ↪ Fin (n + (k + 1)) := Fin.succAboveEmb v₀
  have hι_val : ∀ v : Fin (n + k),
      (ι v).val = if v.val < v₀.val then v.val else v.val + 1 := by
    intro v
    change (Fin.succAbove v₀ v).val = _
    simp only [Fin.succAbove]
    by_cases h : v.val < v₀.val
    · have hlt : v.castSucc < v₀ := by simpa [Fin.lt_def] using h
      simp [hlt, h]
    · have hlt : ¬(v.castSucc < v₀) := by simpa [Fin.lt_def] using h
      simp [hlt, h]
  have hι_term : ∀ i : Fin n, ι (Fin.castAdd k i) = Fin.castAdd (k + 1) i := fun i ↦ by
    apply Fin.ext; rw [hι_val]
    have hlt : (Fin.castAdd k i).val < v₀.val := by
      change i.val < n + s.val
      omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    rfl
  have hι_st : ∀ s' : Fin k, ∃ s₀ : Fin (k + 1), ι (Fin.natAdd n s') = Fin.natAdd n s₀ := by
    intro s'
    by_cases h : n + s'.val < n + s.val
    · refine ⟨⟨s'.val, by omega⟩, Fin.ext ?_⟩
      rw [hι_val]; simp [v₀, h]
    · refine ⟨⟨s'.val + 1, by omega⟩, Fin.ext ?_⟩
      rw [hι_val]; simp [v₀, h]; omega
  have hι_ne : ∀ v : Fin (n + k), ι v ≠ v₀ := by
    intro v h; have hv := congrArg Fin.val h; rw [hι_val] at hv
    split_ifs at hv <;> omega
  have hι_surj : ∀ w : Fin (n + (k + 1)), w ≠ v₀ → ∃ v : Fin (n + k), ι v = w := by
    intro w hw
    have hw_ne : w.val ≠ v₀.val := fun h ↦ hw (Fin.ext h)
    by_cases hlt : w.val < v₀.val
    · refine ⟨⟨w.val, by omega⟩, Fin.ext ?_⟩; rw [hι_val]; simp [hlt]
    · refine ⟨⟨w.val - 1, by omega⟩, Fin.ext ?_⟩; rw [hι_val]
      have hnot : ¬(w.val - 1 < v₀.val) := by omega
      simp [hnot]; omega
  obtain ⟨w₁, w₂, hw_ne, hpair⟩ := Set.ncard_eq_two.mp hdeg2
  have hw₁_adj : W.tree.graph.Adj v₀ w₁ := by
    change w₁ ∈ W.tree.graph.neighborSet v₀; rw [hpair]; simp
  have hw₂_adj : W.tree.graph.Adj v₀ w₂ := by
    change w₂ ∈ W.tree.graph.neighborSet v₀; rw [hpair]; simp
  obtain ⟨x₁, hx₁⟩ := hι_surj w₁ hw₁_adj.ne'
  obtain ⟨x₂, hx₂⟩ := hι_surj w₂ hw₂_adj.ne'
  have hx_ne : x₁ ≠ x₂ := fun h ↦ hw_ne (by rw [← hx₁, ← hx₂, h])
  have hnot_adj_12 : ¬ W.tree.graph.Adj w₁ w₂ := by
    intro hadj
    exact W.tree.isTree.isAcyclic.cliqueFree_three {v₀, w₁, w₂} ⟨by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact False.elim (hab rfl)
      · exact hw₁_adj
      · exact hw₂_adj
      · exact hw₁_adj.symm
      · exact False.elim (hab rfl)
      · exact hadj
      · exact hw₂_adj.symm
      · exact hadj.symm
      · exact False.elim (hab rfl), by
      rw [Finset.card_insert_of_notMem (by simp [hw₁_adj.ne, hw₂_adj.ne]),
        Finset.card_insert_of_notMem (by simp [hw_ne]), Finset.card_singleton]⟩
  let G' : SimpleGraph (Fin (n + k)) :=
    { Adj a b := W.tree.graph.Adj (ι a) (ι b) ∨ (a = x₁ ∧ b = x₂) ∨ (a = x₂ ∧ b = x₁)
      symm := ⟨fun a b h ↦ by
        rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun a h ↦ by
        rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact W.tree.graph.loopless.irrefl _ h
        · exact hx_ne h
        · exact hx_ne h.symm⟩ }
  have hconn' : G'.Connected := by
    have : Nonempty (Fin (n + k)) := ⟨x₁⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p⟩ := W.tree.isTree.connected (ι a) (ι b)
    suffices ∀ m : ℕ, ∀ {u v : Fin (n + k)} (r : W.tree.graph.Walk (ι u) (ι v)),
        r.length ≤ m → r.IsPath → G'.Reachable u v from
      this p.bypass.length p.bypass le_rfl (SimpleGraph.Walk.bypass_isPath p)
    intro m
    induction m with
    | zero =>
      intro u v r hlen _
      have heq : ι u = ι v := SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      rw [ι.injective heq]
    | succ m ih =>
      intro u v r hlen hr
      generalize ha : ι u = a at r hlen hr
      generalize hb : ι v = b at r hlen hr
      cases r with
      | nil => rw [ι.injective (ha.trans hb.symm)]
      | @cons _ mid _ h1 rest =>
        subst ha
        by_cases hmid : mid = v₀
        · subst hmid
          cases rest with
          | nil => exact False.elim (hι_ne v hb)
          | @cons _ mid2 _ h2 rest2 =>
            obtain ⟨u2, hu2⟩ := hι_surj mid2 h2.ne'
            have hu_mem : ι u ∈ W.tree.graph.neighborSet v₀ := h1.symm
            have hu2_mem : ι u2 ∈ W.tree.graph.neighborSet v₀ := by rw [hu2]; exact h2
            rw [hpair] at hu_mem hu2_mem
            have hu_ne_u2 : u ≠ u2 := by
              intro heq
              have hnd := hr.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
              exact hnd.1 (Or.inr (by rw [heq, hu2]; exact rest2.start_mem_support))
            have hadj_G' : G'.Adj u u2 := by
              rcases hu_mem with h1' | h1' <;> rcases hu2_mem with h2' | h2'
              · exact False.elim (hu_ne_u2 (ι.injective (h1'.trans h2'.symm)))
              · exact Or.inr (Or.inl ⟨ι.injective (h1'.trans hx₁.symm),
                  ι.injective (h2'.trans hx₂.symm)⟩)
              · exact Or.inr (Or.inr ⟨ι.injective (h1'.trans hx₂.symm),
                  ι.injective (h2'.trans hx₁.symm)⟩)
              · exact False.elim (hu_ne_u2 (ι.injective (h1'.trans h2'.symm)))
            have hrest2_path : (rest2.copy hu2.symm hb.symm).IsPath := by
              rw [SimpleGraph.Walk.isPath_copy]; exact hr.of_cons.of_cons
            have hlen2 : (rest2.copy hu2.symm hb.symm).length ≤ m := by
              simp only [SimpleGraph.Walk.length_copy]
              simp only [SimpleGraph.Walk.length_cons] at hlen; omega
            exact hadj_G'.reachable.trans (ih (rest2.copy hu2.symm hb.symm) hlen2 hrest2_path)
        · obtain ⟨u1, hu1⟩ := hι_surj mid hmid
          have hadj_G' : G'.Adj u u1 := Or.inl (by rw [hu1]; exact h1)
          have hrest_path : (rest.copy hu1.symm hb.symm).IsPath := by
            rw [SimpleGraph.Walk.isPath_copy]; exact hr.of_cons
          have hlen1 : (rest.copy hu1.symm hb.symm).length ≤ m := by
            simp only [SimpleGraph.Walk.length_copy]
            simp only [SimpleGraph.Walk.length_cons] at hlen; omega
          exact hadj_G'.reachable.trans (ih (rest.copy hu1.symm hb.symm) hlen1 hrest_path)
  let mapE := Sym2.map ι
  let E_keep := G'.edgeSet \ {s(x₁, x₂)}
  have hE_eq : mapE '' E_keep = W.tree.graph.edgeSet \ {s(v₀, w₁), s(v₀, w₂)} := by
    ext e
    constructor
    · rintro ⟨e', ⟨he'G, he'ne⟩, rfl⟩
      induction e' using Sym2.ind with
      | _ a b =>
        have hadjW : W.tree.graph.Adj (ι a) (ι b) := by
          rcases he'G with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h
          · exact False.elim (he'ne rfl)
          · exact False.elim (he'ne Sym2.eq_swap)
        refine ⟨hadjW, ?_⟩
        have hv0_not : v₀ ∉ s(ι a, ι b) := by
          rw [Sym2.mem_iff]; push Not
          exact ⟨(hι_ne a).symm, (hι_ne b).symm⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun heq ↦ hv0_not (by change v₀ ∈ mapE s(a, b); rw [heq]; simp),
          fun heq ↦ hv0_not (by change v₀ ∈ mapE s(a, b); rw [heq]; simp)⟩
    · rintro ⟨heW, hene⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hav : a ≠ v₀ := fun h ↦ by
          subst h
          have hb_mem : b ∈ W.tree.graph.neighborSet v₀ := heW
          rw [hpair] at hb_mem
          rcases hb_mem with rfl | rfl
          · exact hene (Set.mem_insert _ _)
          · exact hene (Set.mem_insert_of_mem _ rfl)
        have hbv : b ≠ v₀ := fun h ↦ by
          subst h
          have ha_mem : a ∈ W.tree.graph.neighborSet v₀ := heW.symm
          rw [hpair] at ha_mem
          rcases ha_mem with rfl | rfl
          · exact hene (by simp)
          · exact hene (by simp)
        obtain ⟨u, rfl⟩ := hι_surj a hav
        obtain ⟨v, rfl⟩ := hι_surj b hbv
        refine ⟨s(u, v), ⟨Or.inl heW, ?_⟩, rfl⟩
        intro hse
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hse
        rcases hse with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hx₁, hx₂] at heW; exact hnot_adj_12 heW
        · rw [h1, h2, hx₁, hx₂] at heW; exact hnot_adj_12 heW.symm
  have h2_sub : ({s(v₀, w₁), s(v₀, w₂)} : Set (Sym2 (Fin (n + (k + 1))))) ⊆
      W.tree.graph.edgeSet := by
    rintro e (rfl | rfl)
    · exact hw₁_adj
    · exact hw₂_adj
  have h2_ne : s(v₀, w₁) ≠ s(v₀, w₂) := fun h ↦ by
    have hm : w₁ ∈ s(v₀, w₂) := by rw [← h]; simp
    rw [Sym2.mem_iff] at hm
    rcases hm with h' | h'
    · exact hw₁_adj.ne' h'
    · exact hw_ne h'
  have hkeep_card : E_keep.ncard = W.tree.graph.edgeSet.ncard - 2 := by
    calc E_keep.ncard
        = (mapE '' E_keep).ncard :=
          (Set.ncard_image_of_injective _ (Sym2.map.injective ι.injective)).symm
      _ = (W.tree.graph.edgeSet \ {s(v₀, w₁), s(v₀, w₂)}).ncard := by rw [hE_eq]
      _ = W.tree.graph.edgeSet.ncard - 2 := by
        rw [Set.ncard_sdiff h2_sub (Set.toFinite _), Set.ncard_pair h2_ne]
  have hx_edge : s(x₁, x₂) ∈ G'.edgeSet := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hG'_card : E_keep.ncard + 1 = G'.edgeSet.ncard :=
    Set.ncard_sdiff_singleton_add_one hx_edge (Set.toFinite _)
  have hW_card := W.tree.isTree.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hW_card
  have hedge_le : G'.edgeSet.ncard + 1 ≤ Nat.card (Fin (n + k)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  have hisTree' : G'.IsTree := isTree_of_connected_ncard_edgeSet_le hconn' hedge_le
  let w' : Sym2 (Fin (n + k)) → ℕ := fun e ↦
    if e = s(x₁, x₂) then W.weight s(v₀, w₁) + W.weight s(v₀, w₂)
    else W.weight (mapE e)
  let T' : GeometricSteinerTree P k :=
    { graph := G'
      isTree := hisTree'
      coord := fun v ↦ W.tree.coord (ι v)
      coord_terminal := fun i ↦ by rw [hι_term, W.tree.coord_terminal] }
  let W' : WeightedSteinerTree P k B :=
    { tree := T'
      weight := w'
      weight_bound := by
        intro a b hab
        by_cases he : s(a, b) = s(x₁, x₂)
        · have h12 : (a = x₁ ∧ b = x₂) ∨ (a = x₂ ∧ b = x₁) := Sym2.eq_iff.mp he
          have htri : lpNorm P.metric (W.tree.coord w₁ - W.tree.coord w₂) ≤
              ((W.weight s(v₀, w₁) + W.weight s(v₀, w₂) : ℕ) : ℝ) * B := by
            have hsplit : W.tree.coord w₁ - W.tree.coord w₂ =
                (W.tree.coord w₁ - W.tree.coord v₀) + (W.tree.coord v₀ - W.tree.coord w₂) := by
              ext c; simp
            rw [hsplit]
            have hb1 := W.weight_bound v₀ w₁ hw₁_adj
            have hb2 := W.weight_bound v₀ w₂ hw₂_adj
            rw [lpNorm_sub_comm] at hb1
            calc lpNorm P.metric ((W.tree.coord w₁ - W.tree.coord v₀) +
                    (W.tree.coord v₀ - W.tree.coord w₂))
                ≤ lpNorm P.metric (W.tree.coord w₁ - W.tree.coord v₀) +
                  lpNorm P.metric (W.tree.coord v₀ - W.tree.coord w₂) := lpNorm_add_le _ _ _
              _ ≤ (W.weight s(v₀, w₁) : ℝ) * B + (W.weight s(v₀, w₂) : ℝ) * B :=
                add_le_add hb1 hb2
              _ = ((W.weight s(v₀, w₁) + W.weight s(v₀, w₂) : ℕ) : ℝ) * B := by push_cast; ring
          simp only [w', he, ↓reduceIte]
          rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · change lpNorm P.metric (W.tree.coord (ι a) - W.tree.coord (ι b)) ≤ _
            rw [h1, h2, hx₁, hx₂]; exact htri
          · change lpNorm P.metric (W.tree.coord (ι a) - W.tree.coord (ι b)) ≤ _
            rw [h1, h2, hx₁, hx₂, lpNorm_sub_comm]; exact htri
        · have hadjW : W.tree.graph.Adj (ι a) (ι b) := by
            rcases hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h
            · exact False.elim (he rfl)
            · exact False.elim (he Sym2.eq_swap)
          simp only [w', he, ↓reduceIte]
          exact W.weight_bound (ι a) (ι b) hadjW }
  have hdeg_eq : ∀ x : Fin (n + k),
      (G'.neighborSet x).ncard = (W.tree.graph.neighborSet (ι x)).ncard := by
    intro x
    by_cases hx1 : x = x₁
    · rw [hx1]
      have hmap : ι '' (G'.neighborSet x₁ \ {x₂}) = W.tree.graph.neighborSet w₁ \ {v₀} := by
        ext z
        constructor
        · rintro ⟨y, ⟨hyG, hyne⟩, rfl⟩
          have hadjW : W.tree.graph.Adj w₁ (ι y) := by
            rcases hyG with h | ⟨_, rfl⟩ | ⟨h, _⟩
            · rwa [hx₁] at h
            · exact False.elim (hyne rfl)
            · exact False.elim (hx_ne h)
          exact ⟨hadjW, hι_ne y⟩
        · rintro ⟨hzW, hzne⟩
          obtain ⟨y, hy⟩ := hι_surj z hzne
          refine ⟨y, ⟨Or.inl (by rw [hx₁, hy]; exact hzW), ?_⟩, hy⟩
          rintro rfl; rw [hx₂] at hy; subst hy; exact hnot_adj_12 hzW
      have hx12 : x₂ ∈ G'.neighborSet x₁ := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have hv0_w1 : v₀ ∈ W.tree.graph.neighborSet w₁ := hw₁_adj.symm
      have h1 := Set.ncard_sdiff_singleton_add_one hx12 (Set.toFinite _)
      have h2 := Set.ncard_sdiff_singleton_add_one hv0_w1 (Set.toFinite _)
      have h3 : (G'.neighborSet x₁ \ {x₂}).ncard = (W.tree.graph.neighborSet w₁ \ {v₀}).ncard := by
        rw [← Set.ncard_image_of_injective _ ι.injective, hmap]
      rw [hx₁]; omega
    · by_cases hx2 : x = x₂
      · rw [hx2]
        have hmap : ι '' (G'.neighborSet x₂ \ {x₁}) = W.tree.graph.neighborSet w₂ \ {v₀} := by
          ext z
          constructor
          · rintro ⟨y, ⟨hyG, hyne⟩, rfl⟩
            have hadjW : W.tree.graph.Adj w₂ (ι y) := by
              rcases hyG with h | ⟨h, _⟩ | ⟨_, rfl⟩
              · rwa [hx₂] at h
              · exact False.elim (hx_ne h.symm)
              · exact False.elim (hyne rfl)
            exact ⟨hadjW, hι_ne y⟩
          · rintro ⟨hzW, hzne⟩
            obtain ⟨y, hy⟩ := hι_surj z hzne
            refine ⟨y, ⟨Or.inl (by rw [hx₂, hy]; exact hzW), ?_⟩, hy⟩
            rintro rfl; rw [hx₁] at hy; subst hy; exact hnot_adj_12 hzW.symm
        have hx21 : x₁ ∈ G'.neighborSet x₂ := Or.inr (Or.inr ⟨rfl, rfl⟩)
        have hv0_w2 : v₀ ∈ W.tree.graph.neighborSet w₂ := hw₂_adj.symm
        have h1 := Set.ncard_sdiff_singleton_add_one hx21 (Set.toFinite _)
        have h2 := Set.ncard_sdiff_singleton_add_one hv0_w2 (Set.toFinite _)
        have h3 : (G'.neighborSet x₂ \ {x₁}).ncard =
            (W.tree.graph.neighborSet w₂ \ {v₀}).ncard := by
          rw [← Set.ncard_image_of_injective _ ι.injective, hmap]
        rw [hx₂]; omega
      · have hmap : ι '' (G'.neighborSet x) = W.tree.graph.neighborSet (ι x) := by
          ext z
          constructor
          · rintro ⟨y, hyG, rfl⟩
            rcases hyG with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exact False.elim (hx1 h)
            · exact False.elim (hx2 h)
          · intro hzW
            have hzv : z ≠ v₀ := fun h ↦ by
              subst h
              have hm : ι x ∈ W.tree.graph.neighborSet v₀ := hzW.symm
              rw [hpair] at hm
              rcases hm with h1' | h2'
              · exact hx1 (ι.injective (h1'.trans hx₁.symm))
              · exact hx2 (ι.injective (h2'.trans hx₂.symm))
            obtain ⟨y, hy⟩ := hι_surj z hzv
            exact ⟨y, Or.inl (by rw [hy]; exact hzW), hy⟩
        rw [← Set.ncard_image_of_injective _ ι.injective, hmap]
  refine ⟨W', ?_, ?_⟩
  · rw [W'.totalWeight_eq, W.totalWeight_eq]
    have hx_mem : s(x₁, x₂) ∈ W'.edgeFinset := (W'.mem_edgeFinset _).mpr hx_edge
    have hsplit1 : ∑ e ∈ W'.edgeFinset, W'.weight e =
        W'.weight s(x₁, x₂) + ∑ e ∈ W'.edgeFinset.erase s(x₁, x₂), W'.weight e :=
      (Finset.add_sum_erase _ _ hx_mem).symm
    have hsum_keep : ∑ e ∈ W'.edgeFinset.erase s(x₁, x₂), W'.weight e =
        ∑ e ∈ (W.edgeFinset.erase s(v₀, w₁)).erase s(v₀, w₂), W.weight e := by
      refine Finset.sum_bij (fun e _ ↦ mapE e) ?_ ?_ ?_ ?_
      · intro e he
        have he' : e ∈ E_keep := by
          simp only [Finset.mem_erase, WeightedSteinerTree.mem_edgeFinset] at he
          exact ⟨he.2, he.1⟩
        have hm : mapE e ∈ W.tree.graph.edgeSet \ {s(v₀, w₁), s(v₀, w₂)} := by
          rw [← hE_eq]; exact ⟨e, he', rfl⟩
        simp only [Finset.mem_erase, WeightedSteinerTree.mem_edgeFinset]
        exact ⟨fun h ↦ hm.2 (Set.mem_insert_of_mem _ h),
          fun h ↦ hm.2 (Set.mem_insert_iff.mpr (Or.inl h)), hm.1⟩
      · intro e₁ _ e₂ _ h
        exact Sym2.map.injective ι.injective h
      · intro e he
        simp only [Finset.mem_erase, WeightedSteinerTree.mem_edgeFinset] at he
        have hm : e ∈ W.tree.graph.edgeSet \ {s(v₀, w₁), s(v₀, w₂)} :=
          ⟨he.2.2, by simp [he.1, he.2.1]⟩
        rw [← hE_eq] at hm
        obtain ⟨e', he', rfl⟩ := hm
        refine ⟨e', ?_, rfl⟩
        simp only [Finset.mem_erase, WeightedSteinerTree.mem_edgeFinset]
        exact ⟨he'.2, he'.1⟩
      · intro e he
        have hne : e ≠ s(x₁, x₂) := (Finset.mem_erase.mp he).1
        simp [W', w', hne]
    have h1_mem : s(v₀, w₁) ∈ W.edgeFinset := (W.mem_edgeFinset _).mpr hw₁_adj
    have h2_mem : s(v₀, w₂) ∈ W.edgeFinset.erase s(v₀, w₁) := by
      simp [h2_ne.symm, hw₂_adj]
    have hsplit2 : ∑ e ∈ W.edgeFinset, W.weight e =
        W.weight s(v₀, w₁) + (W.weight s(v₀, w₂) +
          ∑ e ∈ (W.edgeFinset.erase s(v₀, w₁)).erase s(v₀, w₂), W.weight e) := by
      rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ h2_mem]
    rw [hsplit1, hsum_keep, hsplit2]
    simp only [W', w', ↓reduceIte]
    omega
  · intro s'
    obtain ⟨s₀, hs₀⟩ := hι_st s'
    exact ⟨s₀, by rw [← hs₀]; exact hdeg_eq (Fin.natAdd n s')⟩

/-- Iterative suppression of all degree-2 Steiner vertices in a weighted tree with no Steiner
leaves: produces a reduced weighted tree (`IsReduced`) with identical `totalWeight`. -/
theorem suppress_all_deg_two {n k : ℕ} {P : TerminalInstance n} {B : ℝ}
    (W : WeightedSteinerTree P k B)
    (hno_leaf : ∀ s : Fin k, 2 ≤ (W.tree.graph.neighborSet (Fin.natAdd n s)).ncard) :
    ∃ (k' : ℕ) (W' : WeightedSteinerTree P k' B),
      k' ≤ k ∧ W'.tree.IsReduced ∧ W'.totalWeight = W.totalWeight := by
  induction k with
  | zero =>
    exact ⟨0, W, le_rfl, (GeometricSteinerTree.isReduced_iff _).mpr fun s ↦ Fin.elim0 s, rfl⟩
  | succ k ih =>
    by_cases hex : ∃ s : Fin (k + 1), (W.tree.graph.neighborSet (Fin.natAdd n s)).ncard = 2
    · obtain ⟨s, hs⟩ := hex
      obtain ⟨W₁, hwt₁, hdeg₁⟩ := suppress_deg_two_step W s hs
      have hno_leaf₁ : ∀ s' : Fin k, 2 ≤ (W₁.tree.graph.neighborSet (Fin.natAdd n s')).ncard := by
        intro s'
        obtain ⟨s₀, hs₀⟩ := hdeg₁ s'
        rw [hs₀]
        exact hno_leaf s₀
      obtain ⟨k', W', hk', hred', hwt'⟩ := ih W₁ hno_leaf₁
      exact ⟨k', W', by omega, hred', hwt'.trans hwt₁⟩
    · push Not at hex
      refine ⟨k + 1, W, le_rfl, (GeometricSteinerTree.isReduced_iff _).mpr fun s ↦ ?_, rfl⟩
      have h2 := hno_leaf s
      have hne := hex s
      omega

end Papers.arxiv_2608_00795
