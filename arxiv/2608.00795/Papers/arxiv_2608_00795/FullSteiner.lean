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
public import Papers.arxiv_2608_00795.TreePruning

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full Steiner Representation, Vertex Splitting, and Bead Count Identity

This module formalizes the splitting, beading, and bead-count results of Sections 3.1–3.2 of Woo
and Shin (*Exact Algorithms for Minimum Steiner Point Trees with Bounded Edge Length*,
`arXiv:2608.00795`):

* **Lemma 7 (`lemsplitting`) & Remark `remdegreetwoterminal`**: Every reduced topology on `n ≥ 3`
  terminals admits a full Steiner representation with `n - 2` auxiliary vertices obtained by
  splitting vertices and adding zero-length edges (`reduced_tree_has_full_steiner_rep`,
  `split_degree_two_terminal`).
* **Tree-to-full-topology reduction & Expansion**: `exists_full_rep_of_tree` and
  `expand_full_rep` (zero-edge forest contraction + equal-segment beading).
* **Lemma 9 (`lembeadcount`)**: The exact optimum identity `k* = min_{H ∈ ℱ_n} (μ_H - n + 1)`
  (`optSteinerCount_eq_min_mu`) and the `n = 1, 2` base cases (`optSteinerCount_one`,
  `optSteinerCount_two`).

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_00795

/-! ## Vertex Splitting (Lemma 7 and Remark `remdegreetwoterminal`) -/

/-- 1-step vertex split: detach a subset `S` of neighbors of `v₀` and reattach them to a new
Steiner vertex `v_new = Fin.last (n + k)` placed at `W.tree.coord v₀`, connected to `v₀` by a
zero-weight, zero-length edge. -/
private theorem split_vertex_step {n k : ℕ} {P : TerminalInstance n} {B : ℝ}
    (W : WeightedSteinerTree P k B) (v₀ : Fin (n + k)) (S : Finset (Fin (n + k)))
    (hS : ∀ u ∈ S, W.tree.graph.Adj v₀ u) :
    ∃ W' : WeightedSteinerTree P (k + 1) B,
      W'.totalWeight = W.totalWeight ∧
      W'.tree.bottleneck = W.tree.bottleneck ∧
      (∀ u : Fin (n + k), W'.tree.coord u.castSucc = W.tree.coord u) ∧
      W'.tree.coord (Fin.last (n + k)) = W.tree.coord v₀ ∧
      W'.tree.graph.Adj v₀.castSucc (Fin.last (n + k)) ∧
      (W'.tree.graph.neighborSet v₀.castSucc).ncard =
        (W.tree.graph.neighborSet v₀).ncard - S.card + 1 ∧
      (W'.tree.graph.neighborSet (Fin.last (n + k))).ncard = S.card + 1 ∧
      (∀ u : Fin (n + k), u ≠ v₀ →
        (W'.tree.graph.neighborSet u.castSucc).ncard = (W.tree.graph.neighborSet u).ncard) := by
  classical
  let c : Fin (n + k) ↪ Fin (n + (k + 1)) := Fin.castSuccEmb
  let v_new : Fin (n + (k + 1)) := Fin.last (n + k)
  have hv0_notS : v₀ ∉ S := fun h ↦ W.tree.graph.loopless.irrefl v₀ (hS v₀ h)
  have hc_ne_new : ∀ u : Fin (n + k), c u ≠ v_new := Fin.castSucc_ne_last
  let proj : Fin (n + (k + 1)) → Fin (n + k) := fun x ↦
    if h : x.val < n + k then ⟨x.val, h⟩ else v₀
  have hproj_c : ∀ u : Fin (n + k), proj (c u) = u := fun u ↦ by
    simp [proj, c, u.isLt]
  have hproj_new : proj v_new = v₀ := by
    simp [proj, v_new]
  let G' : SimpleGraph (Fin (n + (k + 1))) :=
    { Adj a b :=
        (∃ u v : Fin (n + k), a = c u ∧ b = c v ∧ W.tree.graph.Adj u v ∧
          ¬(u = v₀ ∧ v ∈ S) ∧ ¬(v = v₀ ∧ u ∈ S)) ∨
        (a = c v₀ ∧ b = v_new) ∨
        (a = v_new ∧ b = c v₀) ∨
        (a = v_new ∧ ∃ u ∈ S, b = c u) ∨
        (b = v_new ∧ ∃ u ∈ S, a = c u)
      symm := ⟨fun a b h ↦ by
        rcases h with ⟨u, v, rfl, rfl, huv, h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, u, hu, rfl⟩ | ⟨rfl, u, hu, rfl⟩
        · exact Or.inl ⟨v, u, rfl, rfl, huv.symm, h2, h1⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, u, hu, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, u, hu, rfl⟩)))⟩
      loopless := ⟨fun a h ↦ by
        rcases h with ⟨u, v, rfl, heq, huv, _, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
          ⟨rfl, u, _, h⟩ | ⟨rfl, u, _, h⟩
        · exact W.tree.graph.loopless.irrefl u (c.injective heq ▸ huv)
        · exact hc_ne_new v₀ h
        · exact hc_ne_new v₀ h.symm
        · exact hc_ne_new u h.symm
        · exact hc_ne_new u h.symm⟩ }
  have hconn' : G'.Connected := by
    have : Nonempty (Fin (n + (k + 1))) := ⟨v_new⟩
    have hreach_c : ∀ u v : Fin (n + k), G'.Reachable (c u) (c v) := by
      intro u v
      obtain ⟨p⟩ := W.tree.isTree.connected u v
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b d hab _ ih =>
        have hstep : G'.Reachable (c a) (c b) := by
          by_cases h1 : a = v₀ ∧ b ∈ S
          · rcases h1 with ⟨ha0, hbS⟩
            rw [ha0]
            have h1' : G'.Adj (c v₀) v_new := Or.inr (Or.inl ⟨rfl, rfl⟩)
            have h2' : G'.Adj v_new (c b) :=
              Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, b, hbS, rfl⟩)))
            exact h1'.reachable.trans h2'.reachable
          · by_cases h2 : b = v₀ ∧ a ∈ S
            · rcases h2 with ⟨hb0, haS⟩
              rw [hb0]
              have h1' : G'.Adj (c a) v_new :=
                Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, a, haS, rfl⟩)))
              have h2' : G'.Adj v_new (c v₀) := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
              exact h1'.reachable.trans h2'.reachable
            · exact SimpleGraph.Adj.reachable (Or.inl ⟨a, b, rfl, rfl, hab, h1, h2⟩)
        exact hstep.trans ih
    have hreach_new : ∀ w : Fin (n + (k + 1)), G'.Reachable w v_new := by
      intro w
      by_cases hw : w = v_new
      · subst hw; exact SimpleGraph.Reachable.refl _
      · have hlt : w.val < n + k := by
          have := w.isLt
          have hne : w.val ≠ n + k := fun h ↦ hw (Fin.ext h)
          omega
        have hw_eq : w = c ⟨w.val, hlt⟩ := Fin.ext rfl
        rw [hw_eq]
        have hlast : G'.Adj (c v₀) v_new := Or.inr (Or.inl ⟨rfl, rfl⟩)
        exact (hreach_c ⟨w.val, hlt⟩ v₀).trans hlast.reachable
    exact ⟨fun a b ↦ (hreach_new a).trans (hreach_new b).symm⟩
  let mapEdge : Sym2 (Fin (n + k)) → Sym2 (Fin (n + (k + 1))) := fun e ↦
    if h : ∃ u ∈ S, e = s(v₀, u) then s(v_new, c (Classical.choose h))
    else Sym2.map c e
  have hproj_mapEdge : ∀ e : Sym2 (Fin (n + k)), Sym2.map proj (mapEdge e) = e := by
    intro e
    by_cases h : ∃ u ∈ S, e = s(v₀, u)
    · simp only [mapEdge, h, ↓reduceDIte]
      have hspec := Classical.choose_spec h
      trans s(v₀, Classical.choose h)
      · change s(proj v_new, proj (c (Classical.choose h))) = s(v₀, Classical.choose h)
        rw [hproj_new, hproj_c]
      · exact hspec.2.symm
    · simp only [mapEdge, h, ↓reduceDIte, Sym2.map_map]
      have hid : proj ∘ c = id := funext hproj_c
      rw [hid]; simp
  have hmapEdge_inj : Function.Injective mapEdge :=
    Function.LeftInverse.injective hproj_mapEdge
  have hmapEdge_ne_split : ∀ e : Sym2 (Fin (n + k)), mapEdge e ≠ s(c v₀, v_new) := by
    intro e heq
    by_cases h : ∃ u ∈ S, e = s(v₀, u)
    · simp only [mapEdge, h, ↓reduceDIte] at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hc_ne_new v₀ h1.symm
      · exact hv0_notS (c.injective h2 ▸ (Classical.choose_spec h).1)
    · simp only [mapEdge, h, ↓reduceDIte] at heq
      have hmem : v_new ∈ Sym2.map c e := by rw [heq]; simp
      rcases Sym2.mem_map.mp hmem with ⟨u, _, hu⟩
      exact hc_ne_new u hu
  have hmapEdge_S : ∀ u ∈ S, mapEdge s(v₀, u) = s(v_new, c u) := by
    intro u hu
    have hex : ∃ x ∈ S, s(v₀, u) = s(v₀, x) := ⟨u, hu, rfl⟩
    simp only [mapEdge, hex, ↓reduceDIte]
    have hch := (Classical.choose_spec hex).2
    rw [Sym2.eq_iff] at hch
    have hu_eq : Classical.choose hex = u := by
      rcases hch with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2.symm
      · exact False.elim (hv0_notS (h1 ▸ (Classical.choose_spec hex).1))
    rw [hu_eq]
  have hG'_edges : G'.edgeSet = insert s(c v₀, v_new) (mapEdge '' W.tree.graph.edgeSet) := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
        rcases he with ⟨u, v, rfl, rfl, huv, h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, u, hu, rfl⟩ | ⟨rfl, u, hu, rfl⟩
        · refine Set.mem_insert_of_mem _ ⟨s(u, v), huv, ?_⟩
          have hno : ¬∃ x ∈ S, s(u, v) = s(v₀, x) := by
            rintro ⟨x, hxS, hse⟩
            rw [Sym2.eq_iff] at hse
            rcases hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h1 ⟨rfl, hxS⟩
            · exact h2 ⟨rfl, hxS⟩
          simp only [mapEdge, hno, ↓reduceDIte]
          rfl
        · exact Set.mem_insert _ _
        · rw [Sym2.eq_swap]; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨s(v₀, u), hS u hu, hmapEdge_S u hu⟩
        · exact Set.mem_insert_of_mem _ ⟨s(v₀, u), hS u hu, by rw [hmapEdge_S u hu, Sym2.eq_swap]⟩
    · intro he
      rcases Set.mem_insert_iff.mp he with rfl | ⟨e', he', rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · by_cases h : ∃ u ∈ S, e' = s(v₀, u)
        · simp only [mapEdge, h, ↓reduceDIte]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Classical.choose h,
            (Classical.choose_spec h).1, rfl⟩)))
        · simp only [mapEdge, h, ↓reduceDIte]
          induction e' using Sym2.ind with
          | _ u v =>
            have h1 : ¬(u = v₀ ∧ v ∈ S) := fun ⟨hu, hv⟩ ↦ h ⟨v, hv, by rw [hu]⟩
            have h2 : ¬(v = v₀ ∧ u ∈ S) := fun ⟨hv, hu⟩ ↦ h ⟨u, hu, by rw [hv, Sym2.eq_swap]⟩
            exact Or.inl ⟨u, v, rfl, rfl, he', h1, h2⟩
  have hedge_le : G'.edgeSet.ncard + 1 ≤ Nat.card (Fin (n + (k + 1))) := by
    have hcard_W := W.tree.isTree.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard_W
    rw [hG'_edges, Set.ncard_insert_of_notMem (by
      rintro ⟨e, _, heq⟩; exact hmapEdge_ne_split e heq),
      Set.ncard_image_of_injective _ hmapEdge_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hisTree' : G'.IsTree := isTree_of_connected_ncard_edgeSet_le hconn' hedge_le
  let T' : GeometricSteinerTree P (k + 1) :=
    { graph := G'
      isTree := hisTree'
      coord := fun x ↦ W.tree.coord (proj x)
      coord_terminal := fun i ↦ by
        have hcast : Fin.castAdd (k + 1) i = c (Fin.castAdd k i) := Fin.ext rfl
        rw [hcast, hproj_c, W.tree.coord_terminal] }
  let w' : Sym2 (Fin (n + (k + 1))) → ℕ := fun e ↦
    if e = s(c v₀, v_new) then 0 else W.weight (Sym2.map proj e)
  let W' : WeightedSteinerTree P (k + 1) B :=
    { tree := T'
      weight := w'
      weight_bound := by
        intro a b hab
        by_cases hsp : s(a, b) = s(c v₀, v_new)
        · simp only [w', hsp, ↓reduceIte, Nat.cast_zero, zero_mul]
          rw [Sym2.eq_iff] at hsp
          rcases hsp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · change lpNorm P.metric (W.tree.coord (proj (c v₀)) - W.tree.coord (proj v_new)) ≤ 0
            rw [hproj_c, hproj_new, sub_self, lpNorm_zero]
          · change lpNorm P.metric (W.tree.coord (proj v_new) - W.tree.coord (proj (c v₀))) ≤ 0
            rw [hproj_c, hproj_new, sub_self, lpNorm_zero]
        · simp only [w', hsp, ↓reduceIte]
          have hadj_proj : W.tree.graph.Adj (proj a) (proj b) := by
            rcases hab with ⟨u, v, rfl, rfl, huv, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, u, hu, rfl⟩ | ⟨rfl, u, hu, rfl⟩
            · rwa [hproj_c, hproj_c]
            · exact False.elim (hsp rfl)
            · exact False.elim (hsp Sym2.eq_swap)
            · rw [hproj_new, hproj_c]; exact hS u hu
            · rw [hproj_c, hproj_new]; exact (hS u hu).symm
          exact W.weight_bound (proj a) (proj b) hadj_proj }
  refine ⟨W', ?_, ?_, ?_, ?_, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_, ?_, ?_⟩
  · rw [W'.totalWeight_eq, W.totalWeight_eq]
    have hsp_mem : s(c v₀, v_new) ∈ W'.edgeFinset :=
      (W'.mem_edgeFinset _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hsplit : ∑ e ∈ W'.edgeFinset, W'.weight e =
        W'.weight s(c v₀, v_new) + ∑ e ∈ W'.edgeFinset.erase s(c v₀, v_new), W'.weight e :=
      (Finset.add_sum_erase _ _ hsp_mem).symm
    have hbij : ∑ e ∈ W'.edgeFinset.erase s(c v₀, v_new), W'.weight e =
        ∑ e ∈ W.edgeFinset, W.weight e := by
      refine (Finset.sum_bij (fun e _ ↦ mapEdge e) ?_ ?_ ?_ ?_).symm
      · intro e he
        rw [W.mem_edgeFinset] at he
        simp only [Finset.mem_erase, WeightedSteinerTree.mem_edgeFinset]
        exact ⟨hmapEdge_ne_split e, hG'_edges ▸ Set.mem_insert_of_mem _ ⟨e, he, rfl⟩⟩
      · intro e₁ _ e₂ _ h; exact hmapEdge_inj h
      · intro e he
        simp only [Finset.mem_erase, WeightedSteinerTree.mem_edgeFinset] at he
        have hm := he.2
        rw [hG'_edges] at hm
        rcases Set.mem_insert_iff.mp hm with h1 | ⟨e', he', rfl⟩
        · exact False.elim (he.1 h1)
        · exact ⟨e', (W.mem_edgeFinset e').mpr he', rfl⟩
      · intro e _
        simp [W', w', hmapEdge_ne_split e, hproj_mapEdge e]
    rw [hsplit, hbij]
    simp [W', w']
  · refine le_antisymm ?_ ?_
    · rw [T'.bottleneck_le_iff W.tree.bottleneck_nonneg]
      intro a b hab
      rcases hab with ⟨u, v, rfl, rfl, huv, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, u, hu, rfl⟩ | ⟨rfl, u, hu, rfl⟩
      · change lpNorm P.metric (W.tree.coord (proj (c u)) - W.tree.coord (proj (c v))) ≤ _
        rw [hproj_c, hproj_c]; exact W.tree.lpNorm_le_bottleneck huv
      · change lpNorm P.metric (W.tree.coord (proj (c v₀)) - W.tree.coord (proj v_new)) ≤ _
        rw [hproj_c, hproj_new, sub_self, lpNorm_zero]; exact W.tree.bottleneck_nonneg
      · change lpNorm P.metric (W.tree.coord (proj v_new) - W.tree.coord (proj (c v₀))) ≤ _
        rw [hproj_c, hproj_new, sub_self, lpNorm_zero]; exact W.tree.bottleneck_nonneg
      · change lpNorm P.metric (W.tree.coord (proj v_new) - W.tree.coord (proj (c u))) ≤ _
        rw [hproj_new, hproj_c]; exact W.tree.lpNorm_le_bottleneck (hS u hu)
      · change lpNorm P.metric (W.tree.coord (proj (c u)) - W.tree.coord (proj v_new)) ≤ _
        rw [hproj_new, hproj_c]; exact W.tree.lpNorm_le_bottleneck (hS u hu).symm
    · rw [W.tree.bottleneck_le_iff T'.bottleneck_nonneg]
      intro u v huv
      by_cases h1 : u = v₀ ∧ v ∈ S
      · rcases h1 with ⟨rfl, hvS⟩
        have hadj' : G'.Adj v_new (c v) := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, v, hvS, rfl⟩)))
        have hb := T'.lpNorm_le_bottleneck hadj'
        simpa [T', hproj_new, hproj_c] using hb
      · by_cases h2 : v = v₀ ∧ u ∈ S
        · rcases h2 with ⟨rfl, huS⟩
          have hadj' : G'.Adj (c u) v_new := Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, u, huS, rfl⟩)))
          have hb := T'.lpNorm_le_bottleneck hadj'
          simpa [T', hproj_new, hproj_c] using hb
        · have hadj' : G'.Adj (c u) (c v) := Or.inl ⟨u, v, rfl, rfl, huv, h1, h2⟩
          have hb := T'.lpNorm_le_bottleneck hadj'
          simpa [T', hproj_c] using hb
  · intro u; change W.tree.coord (proj (c u)) = W.tree.coord u; rw [hproj_c]
  · change W.tree.coord (proj v_new) = W.tree.coord v₀; rw [hproj_new]
  · have hneigh : G'.neighborSet (c v₀) =
        insert v_new (c '' (W.tree.graph.neighborSet v₀ \ (S : Set _))) := by
      ext z
      constructor
      · intro hz
        rcases hz with ⟨u, v, hu, rfl, huv, h1, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, u, huS, h⟩
        · have huv0 : u = v₀ := c.injective hu.symm
          subst huv0
          refine Set.mem_insert_of_mem _ ⟨v, ⟨huv, fun hvS ↦ h1 ⟨rfl, hvS⟩⟩, rfl⟩
        · exact Set.mem_insert _ _
        · exact False.elim (hc_ne_new v₀ h)
        · exact False.elim (hc_ne_new v₀ h)
        · exact False.elim (hv0_notS (c.injective h ▸ huS))
      · rintro (rfl | ⟨v, ⟨huv, hvS⟩, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl ⟨v₀, v, rfl, rfl, huv, fun ⟨_, h⟩ ↦ hvS h, fun ⟨h, _⟩ ↦ huv.ne h.symm⟩
    have hnot : v_new ∉ c '' (W.tree.graph.neighborSet v₀ \ (S : Set _)) := by
      rintro ⟨v, _, hv⟩; exact hc_ne_new v hv
    have hsubS : (S : Set (Fin (n + k))) ⊆ W.tree.graph.neighborSet v₀ := fun u hu ↦ hS u hu
    change (G'.neighborSet (c v₀)).ncard = _
    rw [hneigh, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      Set.ncard_image_of_injective _ c.injective,
      Set.ncard_sdiff hsubS (Set.toFinite _), Set.ncard_coe_finset]
  · have hneigh : G'.neighborSet v_new = insert (c v₀) (c '' (S : Set _)) := by
      ext z
      constructor
      · intro hz
        rcases hz with ⟨u, _, h, _, _, _, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, u, hu, rfl⟩ | ⟨_, u, _, h⟩
        · exact False.elim (hc_ne_new u h.symm)
        · exact False.elim (hc_ne_new v₀ h.symm)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨u, hu, rfl⟩
        · exact False.elim (hc_ne_new u h.symm)
      · rintro (rfl | ⟨u, hu, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, u, hu, rfl⟩)))
    have hnot : c v₀ ∉ c '' (S : Set _) := by
      rintro ⟨u, hu, heq⟩; exact hv0_notS (c.injective heq ▸ hu)
    change (G'.neighborSet v_new).ncard = _
    rw [hneigh, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      Set.ncard_image_of_injective _ c.injective, Set.ncard_coe_finset]
  · intro u hu_ne
    by_cases huS : u ∈ S
    · have hmap : c '' (W.tree.graph.neighborSet u \ {v₀}) =
          G'.neighborSet (c u) \ {v_new} := by
        ext z
        constructor
        · rintro ⟨v, ⟨huv, hv0⟩, rfl⟩
          refine ⟨Or.inl ⟨u, v, rfl, rfl, huv, fun ⟨h, _⟩ ↦ hu_ne h, fun ⟨h, _⟩ ↦ hv0 h⟩,
            hc_ne_new v⟩
        · rintro ⟨hzG, hznew⟩
          rcases hzG with ⟨a, b, ha, rfl, hab, _, h2⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩
          · have hau := c.injective ha.symm; subst hau
            refine ⟨b, ⟨hab, ?_⟩, rfl⟩
            rintro rfl
            exact h2 ⟨rfl, huS⟩
          · exact False.elim (hznew h)
          · exact False.elim (hc_ne_new u h)
          · exact False.elim (hc_ne_new u h)
          · exact False.elim (hznew rfl)
      have hv0_u : v₀ ∈ W.tree.graph.neighborSet u := (hS u huS).symm
      have hnew_u : v_new ∈ G'.neighborSet (c u) :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, u, huS, rfl⟩)))
      have h1 := Set.ncard_sdiff_singleton_add_one hv0_u (Set.toFinite _)
      have h2 := Set.ncard_sdiff_singleton_add_one hnew_u (Set.toFinite _)
      have h3 : (W.tree.graph.neighborSet u \ {v₀}).ncard =
          (G'.neighborSet (c u) \ {v_new}).ncard := by
        rw [← Set.ncard_image_of_injective _ c.injective, hmap]
      change (G'.neighborSet (c u)).ncard = _
      omega
    · have hmap : c '' (W.tree.graph.neighborSet u) = G'.neighborSet (c u) := by
        ext z
        constructor
        · rintro ⟨v, huv, rfl⟩
          exact Or.inl ⟨u, v, rfl, rfl, huv, fun ⟨h, _⟩ ↦ hu_ne h, fun ⟨_, h⟩ ↦ huS h⟩
        · intro hzG
          rcases hzG with ⟨a, b, ha, rfl, hab, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, a, haS, ha⟩
          · exact ⟨b, c.injective ha.symm ▸ hab, rfl⟩
          · exact False.elim (hu_ne (c.injective h))
          · exact False.elim (hc_ne_new u h)
          · exact False.elim (hc_ne_new u h)
          · exact False.elim (huS (c.injective ha ▸ haS))
      change (G'.neighborSet (c u)).ncard = _
      rw [← hmap, Set.ncard_image_of_injective _ c.injective]

/-- **Remark `remdegreetwoterminal` (`main.tex:218–221`)**: Splitting a degree-2 terminal `i`
introduces an auxiliary vertex `s_new` placed at `P.pos i` connected to `i` by a zero-length edge,
giving `i` degree `1`, `s_new` degree `3`, and preserving all other degrees and the bottleneck. -/
theorem split_degree_two_terminal {n k : ℕ} {P : TerminalInstance n}
    (T : GeometricSteinerTree P k) (i : Fin n)
    (hdeg2 : (T.graph.neighborSet (Fin.castAdd k i)).ncard = 2) :
    ∃ T' : GeometricSteinerTree P (k + 1),
      T'.bottleneck = T.bottleneck ∧
      T'.coord (Fin.natAdd n (Fin.last k)) = P.pos i ∧
      T'.graph.Adj (Fin.castAdd (k + 1) i) (Fin.natAdd n (Fin.last k)) ∧
      (T'.graph.neighborSet (Fin.castAdd (k + 1) i)).ncard = 1 ∧
      (T'.graph.neighborSet (Fin.natAdd n (Fin.last k))).ncard = 3 := by
  classical
  let W : WeightedSteinerTree P k T.bottleneck :=
    ⟨T, fun _ ↦ 1, fun u v h ↦ by simpa using T.lpNorm_le_bottleneck h⟩
  let S : Finset (Fin (n + k)) := T.graph.neighborFinset (Fin.castAdd k i)
  have hS_card : S.card = 2 := by
    rw [← Set.ncard_coe_finset]
    convert hdeg2
    ext w; simp [S]
  obtain ⟨W', _, hbot, _, hcoord_new, hadj_new, hdeg_i, hdeg_new, _⟩ :=
    split_vertex_step W (Fin.castAdd k i) S (fun u hu ↦ (SimpleGraph.mem_neighborFinset ..).mp hu)
  have hlast_eq : Fin.last (n + k) = Fin.natAdd n (Fin.last k) := Fin.ext (by simp)
  have hcast_eq : (Fin.castAdd k i).castSucc = Fin.castAdd (k + 1) i := Fin.ext rfl
  refine ⟨W'.tree, hbot, ?_, ?_, ?_, ?_⟩
  · rw [← hlast_eq, hcoord_new, T.coord_terminal]
  · rw [← hlast_eq, ← hcast_eq]; exact hadj_new
  · rw [← hcast_eq, hdeg_i, hdeg2, hS_card]
  · rw [← hlast_eq, hdeg_new, hS_card]

/-- Splitting defect `∑_{i} (deg(i) - 1) + ∑_{s} (deg(s) - 3)` for a weighted tree. -/
private noncomputable def splitDefect {n k : ℕ} {P : TerminalInstance n} {B : ℝ}
    (W : WeightedSteinerTree P k B) : ℕ :=
  (∑ i : Fin n, ((W.tree.graph.neighborSet (Fin.castAdd k i)).ncard - 1)) +
  (∑ s : Fin k, ((W.tree.graph.neighborSet (Fin.natAdd n s)).ncard - 3))

private theorem splitDefect_eq_sub {n k : ℕ} {P : TerminalInstance n} {B : ℝ} (hn : 3 ≤ n)
    (W : WeightedSteinerTree P k B) (hred : W.tree.IsReduced) :
    splitDefect W + k = n - 2 := by
  obtain ⟨hcnt, hk⟩ := reduced_aux_vertex_count hn W.tree hred
  have hred' := (GeometricSteinerTree.isReduced_iff _).mp hred
  have hsub : (∑ s : Fin k, ((W.tree.graph.neighborSet (Fin.natAdd n s)).ncard - 3)) + k =
      ∑ s : Fin k, ((W.tree.graph.neighborSet (Fin.natAdd n s)).ncard - 2) := by
    have h : ∑ s : Fin k, (((W.tree.graph.neighborSet (Fin.natAdd n s)).ncard - 3) + 1) =
        ∑ s : Fin k, ((W.tree.graph.neighborSet (Fin.natAdd n s)).ncard - 2) :=
      Finset.sum_congr rfl fun s _ ↦ by have := hred' s; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h
    exact h
  unfold splitDefect
  omega

/-- Inductive vertex splitting on a reduced weighted tree (`n ≥ 3`). -/
private theorem split_reduced_weightedTree {n : ℕ} (hn : 3 ≤ n) {P : TerminalInstance n} {B : ℝ} :
    ∀ (d : ℕ) {k : ℕ} (W : WeightedSteinerTree P k B),
      W.tree.IsReduced → splitDefect W = d →
      ∃ (H : FullSteinerTopology n) (x : Fin (n - 2) → (Fin 2 → ℝ))
        (q : Sym2 (Fin n ⊕ Fin (n - 2)) → ℕ),
        (∀ e ∈ H.edgeFinset, FullSteinerTopology.edgeLength P x e ≤ (q e : ℝ) * B) ∧
        (∑ e ∈ H.edgeFinset, q e) = W.totalWeight := by
  intro d
  induction d with
  | zero =>
    intro k W hred hdef
    have hk_eq : k = n - 2 := by
      have := splitDefect_eq_sub hn W hred; omega
    subst hk_eq
    have hred' := (GeometricSteinerTree.isReduced_iff _).mp hred
    have : Nontrivial (Fin (n + (n - 2))) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have hsum0 := hdef
    unfold splitDefect at hsum0
    have ht_zero : ∀ i : Fin n, (W.tree.graph.neighborSet (Fin.castAdd (n - 2) i)).ncard = 1 := by
      intro i
      have hpos := deg_pos_of_isTree_nontrivial W.tree.isTree (Fin.castAdd (n - 2) i)
      have hle : (W.tree.graph.neighborSet (Fin.castAdd (n - 2) i)).ncard - 1 ≤
          ∑ j : Fin n, ((W.tree.graph.neighborSet (Fin.castAdd (n - 2) j)).ncard - 1) :=
        Finset.single_le_sum (f := fun j : Fin n ↦
          (W.tree.graph.neighborSet (Fin.castAdd (n - 2) j)).ncard - 1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hs_zero : ∀ s : Fin (n - 2),
        (W.tree.graph.neighborSet (Fin.natAdd n s)).ncard = 3 := by
      intro s
      have h3 := hred' s
      have hle : (W.tree.graph.neighborSet (Fin.natAdd n s)).ncard - 3 ≤
          ∑ r : Fin (n - 2), ((W.tree.graph.neighborSet (Fin.natAdd n r)).ncard - 3) :=
        Finset.single_le_sum (f := fun r : Fin (n - 2) ↦
          (W.tree.graph.neighborSet (Fin.natAdd n r)).ncard - 3)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
      omega
    let eV : (Fin n ⊕ Fin (n - 2)) ≃ Fin (n + (n - 2)) := finSumFinEquiv
    let G : SimpleGraph (Fin n ⊕ Fin (n - 2)) := W.tree.graph.comap eV
    have hisTree : G.IsTree := by
      let iso : G ≃g W.tree.graph :=
        { toEquiv := eV
          map_rel_iff' := Iff.rfl }
      exact iso.isTree_iff.mpr W.tree.isTree
    have hdeg_eV : ∀ v : Fin n ⊕ Fin (n - 2),
        (G.neighborSet v).ncard = (W.tree.graph.neighborSet (eV v)).ncard := fun v ↦ by
      have hmap : eV '' G.neighborSet v = W.tree.graph.neighborSet (eV v) := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hz; exact ⟨eV.symm z, by simpa [G] using hz, eV.apply_symm_apply z⟩
      rw [← Set.ncard_image_of_injective _ eV.injective, hmap]
    let H : FullSteinerTopology n :=
      { graph := G
        isTree := hisTree
        terminal_deg := fun i ↦ by rw [hdeg_eV]; exact ht_zero i
        internal_deg := fun s ↦ by rw [hdeg_eV]; exact hs_zero s }
    let x : Fin (n - 2) → (Fin 2 → ℝ) := fun s ↦ W.tree.coord (Fin.natAdd n s)
    let q : Sym2 (Fin n ⊕ Fin (n - 2)) → ℕ := fun e ↦ W.weight (Sym2.map eV e)
    have hvpos : ∀ v : Fin n ⊕ Fin (n - 2),
        FullSteinerTopology.vertexPos P x v = W.tree.coord (eV v) := by
      intro v
      cases v with
      | inl i => simp [eV, W.tree.coord_terminal]
      | inr s => simp [eV, x]
    refine ⟨H, x, q, ?_, ?_⟩
    · intro e he
      rw [FullSteinerTopology.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [FullSteinerTopology.edgeLength_mk, hvpos, q]
        exact W.weight_bound (eV u) (eV v) he
    · rw [W.totalWeight_eq]
      refine Finset.sum_bij (fun e _ ↦ Sym2.map eV e) ?_ ?_ ?_ ?_
      · intro e he
        rw [FullSteinerTopology.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v => exact (W.mem_edgeFinset _).mpr he
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective eV.injective h
      · intro e he
        rw [W.mem_edgeFinset] at he
        refine ⟨Sym2.map eV.symm e, ?_, by simp [Sym2.map_map]⟩
        rw [FullSteinerTopology.mem_edgeFinset]
        induction e using Sym2.ind with
        | _ u v =>
          change W.tree.graph.Adj (eV (eV.symm u)) (eV (eV.symm v))
          simpa using he
      · intro e _; rfl
  | succ d ih =>
    intro k W hred hdef
    classical
    have hred' := (GeometricSteinerTree.isReduced_iff _).mp hred
    have : Nontrivial (Fin (n + k)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    by_cases hterm : ∃ i : Fin n, 2 ≤ (W.tree.graph.neighborSet (Fin.castAdd k i)).ncard
    · obtain ⟨i, hi⟩ := hterm
      let S : Finset (Fin (n + k)) := W.tree.graph.neighborFinset (Fin.castAdd k i)
      have hS_card : S.card = (W.tree.graph.neighborSet (Fin.castAdd k i)).ncard := by
        rw [← Set.ncard_coe_finset]
        congr 1; ext w; simp [S]
      obtain ⟨W', hwt', _, _, _, _, hdeg_i, hdeg_new, hdeg_other⟩ :=
        split_vertex_step W (Fin.castAdd k i) S
          (fun u hu ↦ (SimpleGraph.mem_neighborFinset ..).mp hu)
      have hred_new : W'.tree.IsReduced := (GeometricSteinerTree.isReduced_iff _).mpr fun s ↦ by
        by_cases hs : s = Fin.last k
        · subst hs
          have heq : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := Fin.ext (by simp)
          rw [heq, hdeg_new, hS_card]; omega
        · let s' : Fin k := s.castPred hs
          have heq : Fin.natAdd n s = (Fin.natAdd n s').castSucc := Fin.ext (by simp [s'])
          have hne : Fin.natAdd n s' ≠ Fin.castAdd k i := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          rw [heq, hdeg_other _ hne]
          exact hred' s'
      have hdef' : splitDefect W' = d := by
        have h1 := splitDefect_eq_sub hn W hred
        have h2 := splitDefect_eq_sub hn W' hred_new
        omega
      obtain ⟨H, x, q, hbd, hsum⟩ := ih W' hred_new hdef'
      exact ⟨H, x, q, hbd, hsum.trans hwt'⟩
    · push Not at hterm
      have hst : ∃ s : Fin k, 4 ≤ (W.tree.graph.neighborSet (Fin.natAdd n s)).ncard := by
        by_contra hno
        push Not at hno
        have hsum_t : ∑ i : Fin n, ((W.tree.graph.neighborSet (Fin.castAdd k i)).ncard - 1) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by have := hterm i; omega
        have hsum_s : ∑ s : Fin k, ((W.tree.graph.neighborSet (Fin.natAdd n s)).ncard - 3) = 0 :=
          Finset.sum_eq_zero fun s _ ↦ by have := hno s; omega
        unfold splitDefect at hdef
        omega
      obtain ⟨s, hs⟩ := hst
      let N_s : Finset (Fin (n + k)) := W.tree.graph.neighborFinset (Fin.natAdd n s)
      have hN_card : 2 ≤ N_s.card := by
        have hcard : N_s.card = (W.tree.graph.neighborSet (Fin.natAdd n s)).ncard := by
          rw [← Set.ncard_coe_finset]
          congr 1; ext w; simp [N_s]
        omega
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hN_card
      obtain ⟨W', hwt', _, _, _, _, hdeg_s, hdeg_new, hdeg_other⟩ :=
        split_vertex_step W (Fin.natAdd n s) S
          (fun u hu ↦ (SimpleGraph.mem_neighborFinset ..).mp (hS_sub hu))
      have hred_new : W'.tree.IsReduced := (GeometricSteinerTree.isReduced_iff _).mpr fun s' ↦ by
        by_cases hlast : s' = Fin.last k
        · subst hlast
          have heq : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := Fin.ext (by simp)
          rw [heq, hdeg_new, hS_card]
        · let r : Fin k := s'.castPred hlast
          have heq : Fin.natAdd n s' = (Fin.natAdd n r).castSucc := Fin.ext (by simp [r])
          by_cases hrs : r = s
          · subst hrs; rw [heq, hdeg_s, hS_card]; omega
          · have hne : Fin.natAdd n r ≠ Fin.natAdd n s := fun h ↦
              hrs (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            rw [heq, hdeg_other _ hne]
            exact hred' r
      have hdef' : splitDefect W' = d := by
        have h1 := splitDefect_eq_sub hn W hred
        have h2 := splitDefect_eq_sub hn W' hred_new
        omega
      obtain ⟨H, x, q, hbd, hsum⟩ := ih W' hred_new hdef'
      exact ⟨H, x, q, hbd, hsum.trans hwt'⟩

/-- **Lemma 7 (`lemsplitting`)**: Every reduced geometric Steiner tree on `n ≥ 3` terminals has a
full Steiner representation `(H, x, q)` with `n - 2` internal vertices, zero-length split edges,
and edge-count sum equal to `n + k - 1` (`main.tex:199–216`). -/
theorem reduced_tree_has_full_steiner_rep {n k : ℕ} {P : TerminalInstance n} (hn : 3 ≤ n)
    (T : GeometricSteinerTree P k) (hred : T.IsReduced) :
    ∃ (H : FullSteinerTopology n) (x : Fin (n - 2) → (Fin 2 → ℝ))
      (q : Sym2 (Fin n ⊕ Fin (n - 2)) → ℕ),
      (∀ e ∈ H.edgeFinset, FullSteinerTopology.edgeLength P x e ≤ (q e : ℝ) * T.bottleneck) ∧
      (∀ e ∈ H.edgeFinset, q e = 0 → FullSteinerTopology.edgeLength P x e = 0) ∧
      (∑ e ∈ H.edgeFinset, q e) = n + k - 1 := by
  let W : WeightedSteinerTree P k T.bottleneck :=
    ⟨T, fun _ ↦ 1, fun u v h ↦ by simpa using T.lpNorm_le_bottleneck h⟩
  obtain ⟨H, x, q, hbd, hsum⟩ := split_reduced_weightedTree hn (splitDefect W) W hred rfl
  refine ⟨H, x, q, hbd, ?_, ?_⟩
  · intro e he hq0
    have hle := hbd e he
    rw [hq0, Nat.cast_zero, zero_mul] at hle
    exact le_antisymm hle (FullSteinerTopology.edgeLength_nonneg P x e)
  · rw [hsum, W.totalWeight_eq]
    simp only [W, Finset.sum_const, smul_eq_mul, mul_one]
    rw [W.card_edgeFinset]
    change T.graph.edgeSet.ncard = n + k - 1
    have h2 := T.isTree.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h2
    omega

/-- Tree-to-full-topology reduction: for any `n ≥ 3`, `B ≥ 0`, and `GeometricSteinerTree P k`
with `T.bottleneck ≤ B`, pruning Steiner leaves, suppressing degree-2 Steiner vertices, splitting
into a full Steiner topology, and clamping internal coordinates to `B(P)` yields `(H, x, q)`
satisfying `∀ s, x s ∈ P.boundingBox`, `edgeLength P x e ≤ q e * B`, and `∑ q e ≤ n + k - 1`. -/
theorem exists_full_rep_of_tree {n k : ℕ} {P : TerminalInstance n} (hn : 3 ≤ n)
    {B : ℝ} (hB : 0 ≤ B) (T : GeometricSteinerTree P k) (hbot : T.bottleneck ≤ B) :
    ∃ (H : FullSteinerTopology n) (x : Fin (n - 2) → (Fin 2 → ℝ))
      (q : Sym2 (Fin n ⊕ Fin (n - 2)) → ℕ),
      (∀ s : Fin (n - 2), x s ∈ P.boundingBox) ∧
      (∀ e ∈ H.edgeFinset, FullSteinerTopology.edgeLength P x e ≤ (q e : ℝ) * B) ∧
      (∑ e ∈ H.edgeFinset, q e) ≤ n + k - 1 := by
  have _ := hB
  obtain ⟨k₁, T₁, hk₁, hbot₁, hno_leaf₁⟩ := exists_pruned_tree (by omega) T
  let W₁ : WeightedSteinerTree P k₁ B :=
    ⟨T₁, fun _ ↦ 1, fun u v h ↦ by
      simpa using (T₁.lpNorm_le_bottleneck h).trans (hbot₁.trans hbot)⟩
  have hwt₁ : W₁.totalWeight = n + k₁ - 1 := by
    rw [W₁.totalWeight_eq]
    simp only [W₁, Finset.sum_const, smul_eq_mul, mul_one]
    rw [W₁.card_edgeFinset]
    change T₁.graph.edgeSet.ncard = n + k₁ - 1
    have h2 := T₁.isTree.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h2
    omega
  obtain ⟨k₂, W₂, _, hred₂, hwt₂⟩ := suppress_all_deg_two W₁ hno_leaf₁
  obtain ⟨H, x, q, hbd, hsum⟩ := split_reduced_weightedTree hn (splitDefect W₂) W₂ hred₂ rfl
  let x' : Fin (n - 2) → (Fin 2 → ℝ) := fun s ↦ P.clampToBox (x s)
  refine ⟨H, x', q, fun s ↦ P.clampToBox_mem_boundingBox (x s), ?_, by omega⟩
  intro e he
  have hclamp : FullSteinerTopology.edgeLength P x' e ≤ FullSteinerTopology.edgeLength P x e := by
    induction e using Sym2.ind with
    | _ u v =>
      simp only [FullSteinerTopology.edgeLength_mk]
      have hpos : ∀ w, FullSteinerTopology.vertexPos P x' w =
          P.clampToBox (FullSteinerTopology.vertexPos P x w) := by
        intro w
        cases w with
        | inl i => simp [P.clampToBox_pos i]
        | inr s => simp [x']
      rw [hpos u, hpos v]
      exact P.lpNorm_clampToBox_sub_le _ _
  exact hclamp.trans (hbd e he)

/-! ## Implicit-to-Explicit Expansion: Zero-Edge Contraction and Equal Beading -/

/-- 1-step equal-segment edge subdivision on a weighted tree: subdividing an edge of weight
`m ≥ 2` into weights `1` and `m - 1` increases `k` by `1` and decreases `∑ (w e - 1)` by `1`. -/
private theorem bead_step {n k : ℕ} {P : TerminalInstance n} {B : ℝ}
    (W : WeightedSteinerTree P k B) (hpos : ∀ e ∈ W.edgeFinset, 1 ≤ W.weight e)
    (u₀ v₀ : Fin (n + k)) (huv : W.tree.graph.Adj u₀ v₀) (hm : 2 ≤ W.weight s(u₀, v₀)) :
    ∃ W' : WeightedSteinerTree P (k + 1) B,
      (∀ e ∈ W'.edgeFinset, 1 ≤ W'.weight e) ∧
      (∑ e ∈ W'.edgeFinset, (W'.weight e - 1)) + 1 = ∑ e ∈ W.edgeFinset, (W.weight e - 1) := by
  classical
  let m : ℕ := W.weight s(u₀, v₀)
  let c : Fin (n + k) ↪ Fin (n + (k + 1)) := Fin.castSuccEmb
  let v_new : Fin (n + (k + 1)) := Fin.last (n + k)
  have hc_ne : ∀ u : Fin (n + k), c u ≠ v_new := Fin.castSucc_ne_last
  let G' : SimpleGraph (Fin (n + (k + 1))) :=
    { Adj a b :=
        (∃ u v : Fin (n + k), a = c u ∧ b = c v ∧ W.tree.graph.Adj u v ∧
          s(u, v) ≠ s(u₀, v₀)) ∨
        (a = v_new ∧ (b = c u₀ ∨ b = c v₀)) ∨
        (b = v_new ∧ (a = c u₀ ∨ a = c v₀))
      symm := ⟨fun a b h ↦ by
        rcases h with ⟨u, v, rfl, rfl, h1, h2⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
        · exact Or.inl ⟨v, u, rfl, rfl, h1.symm, by rwa [Sym2.eq_swap]⟩
        · exact Or.inr (Or.inr ⟨rfl, h1⟩)
        · exact Or.inr (Or.inl ⟨rfl, h1⟩)⟩
      loopless := ⟨fun a h ↦ by
        rcases h with ⟨u, v, rfl, heq, h1, _⟩ | ⟨rfl, h1 | h1⟩ | ⟨rfl, h1 | h1⟩
        · exact W.tree.graph.loopless.irrefl u (c.injective heq ▸ h1)
        · exact hc_ne u₀ h1.symm
        · exact hc_ne v₀ h1.symm
        · exact hc_ne u₀ h1.symm
        · exact hc_ne v₀ h1.symm⟩ }
  have hconn' : G'.Connected := by
    have : Nonempty (Fin (n + (k + 1))) := ⟨v_new⟩
    have hreach_c : ∀ u v : Fin (n + k), G'.Reachable (c u) (c v) := by
      intro u v
      obtain ⟨p⟩ := W.tree.isTree.connected u v
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b d hab _ ih =>
        have hstep : G'.Reachable (c a) (c b) := by
          by_cases hse : s(a, b) = s(u₀, v₀)
          · rw [Sym2.eq_iff] at hse
            rcases hse with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
              have h1' : G'.Adj (c u₀) v_new := Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
              have h2' : G'.Adj v_new (c v₀) := Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
              exact h1'.reachable.trans h2'.reachable
            · rw [h1, h2]
              have h1' : G'.Adj (c v₀) v_new := Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
              have h2' : G'.Adj v_new (c u₀) := Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
              exact h1'.reachable.trans h2'.reachable
          · exact SimpleGraph.Adj.reachable (Or.inl ⟨a, b, rfl, rfl, hab, hse⟩)
        exact hstep.trans ih
    have hreach_new : ∀ w : Fin (n + (k + 1)), G'.Reachable w v_new := by
      intro w
      by_cases hw : w = v_new
      · subst hw; exact SimpleGraph.Reachable.refl _
      · have hlt : w.val < n + k := by
          have := w.isLt; have hne : w.val ≠ n + k := fun h ↦ hw (Fin.ext h); omega
        have hw_eq : w = c ⟨w.val, hlt⟩ := Fin.ext rfl
        rw [hw_eq]
        have h1 : G'.Adj (c u₀) v_new := Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
        exact (hreach_c ⟨w.val, hlt⟩ u₀).trans h1.reachable
    exact ⟨fun a b ↦ (hreach_new a).trans (hreach_new b).symm⟩
  let mapE := Sym2.map c
  have hG'_edges : G'.edgeSet =
      insert s(v_new, c u₀) (insert s(v_new, c v₀)
        (mapE '' (W.tree.graph.edgeSet \ {s(u₀, v₀)}))) := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
        rcases he with ⟨u, v, rfl, rfl, h1, h2⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨s(u, v), ⟨h1, h2⟩, rfl⟩)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · simp
        · simp
    · rintro (rfl | rfl | ⟨e', ⟨he', hne⟩, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · induction e' using Sym2.ind with
        | _ u v => exact Or.inl ⟨u, v, rfl, rfl, he', hne⟩
  have hne_new : s(v_new, c u₀) ≠ s(v_new, c v₀) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact huv.ne (c.injective h2)
    · exact hc_ne v₀ h1.symm
  have hnot_img : ∀ u : Fin (n + k),
      s(v_new, c u) ∉ mapE '' (W.tree.graph.edgeSet \ {s(u₀, v₀)}) := by
    rintro u ⟨e', _, heq⟩
    have hm : v_new ∈ mapE e' := by rw [heq]; simp
    rcases Sym2.mem_map.mp hm with ⟨x, _, hx⟩
    exact hc_ne x hx
  have hedge_le : G'.edgeSet.ncard + 1 ≤ Nat.card (Fin (n + (k + 1))) := by
    have hW_card := W.tree.isTree.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hW_card
    have he0 : s(u₀, v₀) ∈ W.tree.graph.edgeSet := huv
    have hW_pos : 1 ≤ W.tree.graph.edgeSet.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(u₀, v₀), he0⟩
    rw [hG'_edges,
      Set.ncard_insert_of_notMem (by simp [hne_new, hnot_img u₀]) (Set.toFinite _),
      Set.ncard_insert_of_notMem (hnot_img v₀) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Sym2.map.injective c.injective),
      Set.ncard_sdiff_singleton_of_mem he0, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hisTree' : G'.IsTree := isTree_of_connected_ncard_edgeSet_le hconn' hedge_le
  let ptNew : Fin 2 → ℝ :=
    (1 - 1 / (m : ℝ)) • W.tree.coord u₀ + (1 / (m : ℝ)) • W.tree.coord v₀
  let coord' : Fin (n + (k + 1)) → (Fin 2 → ℝ) := fun x ↦
    if h : x.val < n + k then W.tree.coord ⟨x.val, h⟩ else ptNew
  have hcoord'_c : ∀ u : Fin (n + k), coord' (c u) = W.tree.coord u := fun u ↦ by
    simp [coord', c, u.isLt]
  have hcoord'_new : coord' v_new = ptNew := by simp [coord', v_new]
  let T' : GeometricSteinerTree P (k + 1) :=
    { graph := G'
      isTree := hisTree'
      coord := coord'
      coord_terminal := fun i ↦ by
        have hcast : Fin.castAdd (k + 1) i = c (Fin.castAdd k i) := Fin.ext rfl
        rw [hcast, hcoord'_c, W.tree.coord_terminal] }
  let w' : Sym2 (Fin (n + (k + 1))) → ℕ := fun e ↦
    if e = s(v_new, c u₀) then 1
    else if e = s(v_new, c v₀) then m - 1
    else if h : ∃ e', mapE e' = e then W.weight (Classical.choose h)
    else 1
  have hw'_1 : w' s(v_new, c u₀) = 1 := by simp [w']
  have hw'_2 : w' s(v_new, c v₀) = m - 1 := by simp [w', hne_new.symm]
  have hw'_img : ∀ e', w' (mapE e') = W.weight e' := by
    intro e'
    have h1 : mapE e' ≠ s(v_new, c u₀) := fun h ↦ by
      have hm : v_new ∈ mapE e' := by rw [h]; simp
      rcases Sym2.mem_map.mp hm with ⟨x, _, hx⟩; exact hc_ne x hx
    have h2 : mapE e' ≠ s(v_new, c v₀) := fun h ↦ by
      have hm : v_new ∈ mapE e' := by rw [h]; simp
      rcases Sym2.mem_map.mp hm with ⟨x, _, hx⟩; exact hc_ne x hx
    have hex : ∃ x, mapE x = mapE e' := ⟨e', rfl⟩
    simp only [w', h1, h2, hex, ↓reduceIte, ↓reduceDIte]
    have hch := Sym2.map.injective c.injective (Classical.choose_spec hex)
    rw [hch]
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hW_uv := W.weight_bound u₀ v₀ huv
  have hdist_u₀ : lpNorm P.metric (ptNew - W.tree.coord u₀) ≤ B := by
    have hdiff : ptNew - W.tree.coord u₀ = (1 / (m : ℝ)) • (W.tree.coord v₀ - W.tree.coord u₀) := by
      ext j; simp only [ptNew, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff, lpNorm_smul, abs_of_nonneg (by positivity), lpNorm_sub_comm]
    calc 1 / (m : ℝ) * lpNorm P.metric (W.tree.coord u₀ - W.tree.coord v₀)
        ≤ 1 / (m : ℝ) * ((m : ℝ) * B) := by gcongr
      _ = B := by field_simp [hm_posR.ne']
  have hdist_v₀ : lpNorm P.metric (ptNew - W.tree.coord v₀) ≤ ((m - 1 : ℕ) : ℝ) * B := by
    have hm1R : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have : (m - 1) + 1 = m := by omega
      have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
      linarith
    have hdiff : ptNew - W.tree.coord v₀ =
        (((m - 1 : ℕ) : ℝ) / (m : ℝ)) • (W.tree.coord u₀ - W.tree.coord v₀) := by
      ext j
      simp only [ptNew, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm1R]
      field_simp [hm_posR.ne']
      ring
    rw [hdiff, lpNorm_smul, abs_of_nonneg (by positivity)]
    calc ((m - 1 : ℕ) : ℝ) / (m : ℝ) * lpNorm P.metric (W.tree.coord u₀ - W.tree.coord v₀)
        ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) * ((m : ℝ) * B) := by gcongr
      _ = ((m - 1 : ℕ) : ℝ) * B := by field_simp [hm_posR.ne']
  let W' : WeightedSteinerTree P (k + 1) B :=
    { tree := T'
      weight := w'
      weight_bound := by
        intro a b hab
        rcases hab with ⟨u, v, rfl, rfl, h1, _⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
        · change lpNorm P.metric (coord' (c u) - coord' (c v)) ≤ (w' (mapE s(u, v)) : ℝ) * B
          rw [hcoord'_c, hcoord'_c, hw'_img]
          exact W.weight_bound u v h1
        · change lpNorm P.metric (coord' v_new - coord' (c u₀)) ≤ _
          rw [hcoord'_new, hcoord'_c, hw'_1, Nat.cast_one, one_mul]
          exact hdist_u₀
        · change lpNorm P.metric (coord' v_new - coord' (c v₀)) ≤ _
          rw [hcoord'_new, hcoord'_c, hw'_2]
          exact hdist_v₀
        · change lpNorm P.metric (coord' (c u₀) - coord' v_new) ≤ _
          rw [hcoord'_new, hcoord'_c, Sym2.eq_swap, hw'_1, Nat.cast_one, one_mul, lpNorm_sub_comm]
          exact hdist_u₀
        · change lpNorm P.metric (coord' (c v₀) - coord' v_new) ≤ _
          rw [hcoord'_new, hcoord'_c, Sym2.eq_swap, hw'_2, lpNorm_sub_comm]
          exact hdist_v₀ }
  refine ⟨W', ?_, ?_⟩
  · intro e he
    have he_set : e ∈ G'.edgeSet := (W'.mem_edgeFinset e).mp he
    rw [hG'_edges] at he_set
    rcases he_set with rfl | rfl | ⟨e', ⟨he', _⟩, rfl⟩
    · simp [W', hw'_1]
    · simp only [W', hw'_2]; omega
    · simp only [W', hw'_img]
      exact hpos e' ((W.mem_edgeFinset e').mpr he')
  · have h1_mem : s(v_new, c u₀) ∈ W'.edgeFinset :=
      (W'.mem_edgeFinset _).mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    have h2_mem : s(v_new, c v₀) ∈ W'.edgeFinset.erase s(v_new, c u₀) := by
      simp [hne_new.symm, W', T', G']
    have hsplit1 : ∑ e ∈ W'.edgeFinset, (W'.weight e - 1) =
        (W'.weight s(v_new, c u₀) - 1) + ((W'.weight s(v_new, c v₀) - 1) +
          ∑ e ∈ (W'.edgeFinset.erase s(v_new, c u₀)).erase s(v_new, c v₀), (W'.weight e - 1)) := by
      rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ h2_mem]
    have h0_mem : s(u₀, v₀) ∈ W.edgeFinset := (W.mem_edgeFinset _).mpr huv
    have hsplit2 : ∑ e ∈ W.edgeFinset, (W.weight e - 1) =
        (m - 1) + ∑ e ∈ W.edgeFinset.erase s(u₀, v₀), (W.weight e - 1) :=
      (Finset.add_sum_erase _ _ h0_mem).symm
    have hbij : ∑ e ∈ (W'.edgeFinset.erase s(v_new, c u₀)).erase s(v_new, c v₀),
          (W'.weight e - 1) =
        ∑ e ∈ W.edgeFinset.erase s(u₀, v₀), (W.weight e - 1) := by
      refine (Finset.sum_bij (fun e _ ↦ mapE e) ?_ ?_ ?_ ?_).symm
      · intro e he
        simp only [Finset.mem_erase, WeightedSteinerTree.mem_edgeFinset] at he ⊢
        have hm' : mapE e ∈ mapE '' (W.tree.graph.edgeSet \ {s(u₀, v₀)}) := ⟨e, ⟨he.2, he.1⟩, rfl⟩
        exact ⟨fun h ↦ hnot_img v₀ (h ▸ hm'), fun h ↦ hnot_img u₀ (h ▸ hm'),
          hG'_edges ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hm')⟩
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective c.injective h
      · intro e he
        simp only [Finset.mem_erase, WeightedSteinerTree.mem_edgeFinset] at he
        have hm' := he.2.2
        rw [hG'_edges] at hm'
        rcases hm' with h1 | h2 | ⟨e', ⟨he', hne⟩, rfl⟩
        · exact False.elim (he.2.1 h1)
        · exact False.elim (he.1 h2)
        · exact ⟨e', Finset.mem_erase.mpr ⟨hne, (W.mem_edgeFinset e').mpr he'⟩, rfl⟩
      · intro e _; simp only [W', hw'_img]
    rw [hsplit1, hbij, hsplit2]
    simp only [W', hw'_1, hw'_2]
    omega

/-- Iterative beading of a positive-weight tree. -/
private theorem bead_weighted_tree {n : ℕ} {P : TerminalInstance n} {B : ℝ} (hB : 0 ≤ B) :
    ∀ (D : ℕ) {k : ℕ} (W : WeightedSteinerTree P k B),
      (∀ e ∈ W.edgeFinset, 1 ≤ W.weight e) →
      (∑ e ∈ W.edgeFinset, (W.weight e - 1)) = D →
      ∃ T : GeometricSteinerTree P (k + D), T.bottleneck ≤ B := by
  intro D
  induction D with
  | zero =>
    intro k W hpos hD
    refine ⟨W.tree, ?_⟩
    rw [W.tree.bottleneck_le_iff hB]
    intro u v huv
    have he_mem : s(u, v) ∈ W.edgeFinset := (W.mem_edgeFinset _).mpr huv
    have h1 := hpos s(u, v) he_mem
    have hle : W.weight s(u, v) - 1 ≤ ∑ e ∈ W.edgeFinset, (W.weight e - 1) :=
      Finset.single_le_sum (f := fun e ↦ W.weight e - 1) (fun _ _ ↦ Nat.zero_le _) he_mem
    have heq1 : W.weight s(u, v) = 1 := by omega
    have hb := W.weight_bound u v huv
    simpa [heq1] using hb
  | succ D ih =>
    intro k W hpos hD
    have hex : ∃ e ∈ W.edgeFinset, 2 ≤ W.weight e := by
      by_contra hno
      push Not at hno
      have h0 : ∑ e ∈ W.edgeFinset, (W.weight e - 1) = 0 :=
        Finset.sum_eq_zero fun e he ↦ by have := hno e he; omega
      omega
    obtain ⟨e, he_mem, he_ge2⟩ := hex
    have he_set : e ∈ W.tree.graph.edgeSet := (W.mem_edgeFinset e).mp he_mem
    obtain ⟨u₀, v₀, rfl, huv⟩ := exists_endpoints_of_mem_edgeSet he_set
    obtain ⟨W', hpos', hsum'⟩ := bead_step W hpos u₀ v₀ huv he_ge2
    obtain ⟨T, hbot⟩ := ih W' hpos' (by omega)
    have hEq : k + 1 + D = k + (D + 1) := by omega
    exact ⟨castSteinerTree hEq T, by rw [bottleneck_castSteinerTree]; exact hbot⟩

/-- **Implicit-to-explicit expansion (`main.tex` lines 306–310, 588–592, 902–905)**: Given any full
Steiner topology `H` (`n ≥ 2`), branch coordinates `x`, and segment counts `q` satisfying
`‖X_u(x) - X_v(x)‖_p ≤ q_e * B` (`B ≥ 0`), contracting the zero-count edges and beading each
positive-count edge into `q_e` equal segments yields `n - 1 ≤ ∑ q_e` and a
`GeometricSteinerTree P ((∑ q_e) + 1 - n)` with bottleneck at most `B`. -/
theorem expand_full_rep {n : ℕ} (hn : 2 ≤ n) {P : TerminalInstance n} {B : ℝ} (hB : 0 ≤ B)
    (H : FullSteinerTopology n) (x : Fin (n - 2) → (Fin 2 → ℝ))
    (q : Sym2 (Fin n ⊕ Fin (n - 2)) → ℕ)
    (hbound : ∀ e ∈ H.edgeFinset, FullSteinerTopology.edgeLength P x e ≤ (q e : ℝ) * B) :
    n - 1 ≤ (∑ e ∈ H.edgeFinset, q e) ∧
      ∃ T : GeometricSteinerTree P ((∑ e ∈ H.edgeFinset, q e) + 1 - n), T.bottleneck ≤ B := by
  classical
  let Z : SimpleGraph (Fin n ⊕ Fin (n - 2)) :=
    { Adj u v := H.graph.Adj u v ∧ q s(u, v) = 0
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun u ⟨h1, _⟩ ↦ H.graph.loopless.irrefl u h1⟩ }
  have hZ_le : Z ≤ H.graph := fun _ _ h ↦ h.1
  have hZ_acyc : Z.IsAcyclic := H.isTree.isAcyclic.anti hZ_le
  have hZ_pos_eq : ∀ {u v : Fin n ⊕ Fin (n - 2)}, Z.Reachable u v →
      FullSteinerTopology.vertexPos P x u = FullSteinerTopology.vertexPos P x v := by
    rintro u v ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      have he_mem : s(a, b) ∈ H.edgeFinset := (FullSteinerTopology.mem_edgeFinset H _).mpr hab.1
      have hle := hbound s(a, b) he_mem
      rw [FullSteinerTopology.edgeLength_mk, hab.2, Nat.cast_zero, zero_mul] at hle
      have h0 : lpNorm P.metric (FullSteinerTopology.vertexPos P x a -
          FullSteinerTopology.vertexPos P x b) = 0 :=
        le_antisymm hle (lpNorm_nonneg _ _)
      have hab_eq : FullSteinerTopology.vertexPos P x a = FullSteinerTopology.vertexPos P x b :=
        sub_eq_zero.mp ((lpNorm_eq_zero_iff _ _).mp h0)
      exact hab_eq.trans ih
  let coordC : Z.ConnectedComponent → (Fin 2 → ℝ) :=
    Quot.lift (FullSteinerTopology.vertexPos P x) (fun _ _ h ↦ hZ_pos_eq h)
  have hcoordC_mk : ∀ u, coordC (Z.connectedComponentMk u) =
      FullSteinerTopology.vertexPos P x u := fun _ ↦ rfl
  have hterm_inj : Function.Injective (fun i : Fin n ↦ Z.connectedComponentMk (Sum.inl i)) := by
    intro i j hij
    have h := congrArg coordC hij
    simp only [hcoordC_mk, FullSteinerTopology.vertexPos_inl] at h
    exact P.pos_injective h
  let _ : Fintype Z.ConnectedComponent := Fintype.ofFinite Z.ConnectedComponent
  have hforest := hZ_acyc.ncard_edgeSet_add_card_connectedComponent
  rw [Nat.card_eq_fintype_card (α := Fin n ⊕ Fin (n - 2)),
    FullSteinerTopology.card_vertices hn] at hforest
  let termComps : Finset Z.ConnectedComponent :=
    Finset.univ.image (fun i : Fin n ↦ Z.connectedComponentMk (Sum.inl i))
  have hcard_term : termComps.card = n := by
    rw [Finset.card_image_of_injective _ hterm_inj, Finset.card_univ, Fintype.card_fin]
  have hn_le_C : n ≤ Nat.card Z.ConnectedComponent := by
    calc n = termComps.card := hcard_term.symm
      _ ≤ Fintype.card Z.ConnectedComponent := Finset.card_le_univ _
      _ = Nat.card Z.ConnectedComponent := (Nat.card_eq_fintype_card).symm
  let stComps : Finset Z.ConnectedComponent := Finset.univ \ termComps
  let k_c : ℕ := stComps.card
  have hkc_eq : n + k_c = Nat.card Z.ConnectedComponent := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ termComps)
    change k_c + termComps.card = (Finset.univ : Finset Z.ConnectedComponent).card at h
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_term] at h
    omega
  let eSt : Fin k_c ≃ stComps := (Fintype.equivFinOfCardEq (by simp [k_c])).symm
  let toComp : Fin (n + k_c) → Z.ConnectedComponent := fun v ↦
    if h : v.val < n then Z.connectedComponentMk (Sum.inl ⟨v.val, h⟩)
    else (eSt ⟨v.val - n, by omega⟩).val
  have htoComp_inj : Function.Injective toComp := by
    intro u v huv
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [toComp, hu, hv, ↓reduceDIte] at huv
      exact Fin.ext (by simpa using congrArg Fin.val (hterm_inj huv))
    · exfalso
      simp only [toComp, hu, hv, ↓reduceDIte] at huv
      have hnot : (eSt ⟨v.val - n, by omega⟩).val ∉ termComps :=
        (Finset.mem_sdiff.mp (eSt _).property).2
      rw [← huv] at hnot
      exact hnot (Finset.mem_image.mpr ⟨⟨u.val, hu⟩, Finset.mem_univ _, rfl⟩)
    · exfalso
      simp only [toComp, hu, hv, ↓reduceDIte] at huv
      have hnot : (eSt ⟨u.val - n, by omega⟩).val ∉ termComps :=
        (Finset.mem_sdiff.mp (eSt _).property).2
      rw [huv] at hnot
      exact hnot (Finset.mem_image.mpr ⟨⟨v.val, hv⟩, Finset.mem_univ _, rfl⟩)
    · simp only [toComp, hu, hv, ↓reduceDIte] at huv
      have heq := eSt.injective (Subtype.ext huv)
      have hidx : u.val - n = v.val - n := by simpa using congrArg Fin.val heq
      exact Fin.ext (by omega)
  let eC : Fin (n + k_c) ≃ Z.ConnectedComponent :=
    Equiv.ofBijective toComp ((Fintype.bijective_iff_injective_and_card toComp).mpr
      ⟨htoComp_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hkc_eq]⟩)
  have heC_term : ∀ i : Fin n, eC (Fin.castAdd k_c i) = Z.connectedComponentMk (Sum.inl i) := by
    intro i; change toComp (Fin.castAdd k_c i) = _; simp [toComp, i.isLt]
  let π : Fin n ⊕ Fin (n - 2) → Fin (n + k_c) := fun u ↦ eC.symm (Z.connectedComponentMk u)
  let G_c : SimpleGraph (Fin (n + k_c)) :=
    { Adj a b := a ≠ b ∧ ∃ u v, H.graph.Adj u v ∧ π u = a ∧ π v = b
      symm := ⟨fun _ _ ⟨hne, u, v, huv, hu, hv⟩ ↦ ⟨hne.symm, v, u, huv.symm, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hGc_conn : G_c.Connected := by
    have : Nonempty (Fin (n + k_c)) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨u, hu⟩ := Quot.exists_rep (eC a)
    obtain ⟨v, hv⟩ := Quot.exists_rep (eC b)
    have hπu : π u = a := by
      change eC.symm (Z.connectedComponentMk u) = a
      rw [show Z.connectedComponentMk u = eC a from hu, eC.symm_apply_apply]
    have hπv : π v = b := by
      change eC.symm (Z.connectedComponentMk v) = b
      rw [show Z.connectedComponentMk v = eC b from hv, eC.symm_apply_apply]
    obtain ⟨p⟩ := H.isTree.connected u v
    have hproj : ∀ {x y} (r : H.graph.Walk x y), G_c.Reachable (π x) (π y) := by
      intro x y r
      induction r with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ x₃ hx₁₂ _ ih =>
        have hstep : G_c.Reachable (π x₁) (π x₂) := by
          by_cases heq : π x₁ = π x₂
          · rw [heq]
          · exact SimpleGraph.Adj.reachable ⟨heq, x₁, x₂, hx₁₂, rfl, rfl⟩
        exact hstep.trans ih
    rw [← hπu, ← hπv]
    exact hproj p
  let mapE := Sym2.map π
  let E_pos : Set (Sym2 (Fin n ⊕ Fin (n - 2))) := H.graph.edgeSet \ Z.edgeSet
  have hZ_sub : Z.edgeSet ⊆ H.graph.edgeSet := SimpleGraph.edgeSet_mono hZ_le
  have hGc_sub : G_c.edgeSet ⊆ mapE '' E_pos := by
    intro ed hed
    induction ed using Sym2.ind with
    | _ a b =>
      rcases hed with ⟨hne, u, v, huv, rfl, rfl⟩
      refine ⟨s(u, v), ⟨huv, ?_⟩, rfl⟩
      intro hZuv
      have hreach : Z.Reachable u v := hZuv.reachable
      have hmk : Z.connectedComponentMk u = Z.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.sound hreach
      exact hne (congrArg eC.symm hmk)
  have hEpos_card : E_pos.ncard = n + k_c - 1 := by
    have hH_card := H.card_edgeSet hn
    rw [Set.ncard_sdiff hZ_sub (Set.toFinite _), hH_card]
    omega
  have hedge_le : G_c.edgeSet.ncard + 1 ≤ Nat.card (Fin (n + k_c)) := by
    have h1 : G_c.edgeSet.ncard ≤ E_pos.ncard :=
      (Set.ncard_le_ncard hGc_sub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hGc_tree : G_c.IsTree := isTree_of_connected_ncard_edgeSet_le hGc_conn hedge_le
  have hGc_card : G_c.edgeSet.ncard = E_pos.ncard := by
    have h := hGc_tree.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    omega
  have hGc_eq_img : G_c.edgeSet = mapE '' E_pos := by
    refine Set.eq_of_subset_of_ncard_le hGc_sub ?_ (Set.toFinite _)
    rw [hGc_card]
    exact Set.ncard_image_le (Set.toFinite _)
  have hmapE_injOn : Set.InjOn mapE E_pos := by
    have hcard_img : (mapE '' E_pos).ncard = E_pos.ncard := by
      rw [← hGc_eq_img, hGc_card]
    exact Set.injOn_of_ncard_image_eq hcard_img (Set.toFinite _)
  have hq_pos : ∀ e ∈ E_pos, 1 ≤ q e := by
    intro e ⟨heH, heZ⟩
    induction e using Sym2.ind with
    | _ u v =>
      by_contra h0
      have hq0 : q s(u, v) = 0 := by omega
      exact heZ ⟨heH, hq0⟩
  have hsum_eq : ∑ e ∈ H.edgeFinset, q e = ∑ e ∈ (Set.toFinite E_pos).toFinset, q e := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro e he
      rw [Set.Finite.mem_toFinset] at he
      exact (FullSteinerTopology.mem_edgeFinset H e).mpr he.1
    · intro e heH he_not
      rw [Set.Finite.mem_toFinset] at he_not
      rw [FullSteinerTopology.mem_edgeFinset] at heH
      induction e using Sym2.ind with
      | _ u v =>
        by_contra hne0
        exact he_not ⟨heH, fun hZ ↦ hne0 hZ.2⟩
  have hsum_ge : n - 1 ≤ ∑ e ∈ H.edgeFinset, q e := by
    rw [hsum_eq]
    calc n - 1 ≤ (Set.toFinite E_pos).toFinset.card := by
          rw [← Set.ncard_eq_toFinset_card E_pos (Set.toFinite _)]; omega
      _ = ∑ _ ∈ (Set.toFinite E_pos).toFinset, 1 := by simp
      _ ≤ ∑ e ∈ (Set.toFinite E_pos).toFinset, q e :=
        Finset.sum_le_sum fun e he ↦ hq_pos e ((Set.Finite.mem_toFinset _).mp he)
  let T_c : GeometricSteinerTree P k_c :=
    { graph := G_c
      isTree := hGc_tree
      coord := fun a ↦ coordC (eC a)
      coord_terminal := fun i ↦ by rw [heC_term, hcoordC_mk, FullSteinerTopology.vertexPos_inl] }
  let w_c : Sym2 (Fin (n + k_c)) → ℕ := fun ed ↦
    if h : ∃ e ∈ E_pos, mapE e = ed then q (Classical.choose h) else 1
  have hwc_map : ∀ e ∈ E_pos, w_c (mapE e) = q e := by
    intro e he
    have hex : ∃ e' ∈ E_pos, mapE e' = mapE e := ⟨e, he, rfl⟩
    simp only [w_c, hex, ↓reduceDIte]
    have hch := hmapE_injOn (Classical.choose_spec hex).1 he (Classical.choose_spec hex).2
    rw [hch]
  let W_c : WeightedSteinerTree P k_c B :=
    { tree := T_c
      weight := w_c
      weight_bound := by
        intro a b hab
        rcases hab with ⟨hne, u, v, huv, rfl, rfl⟩
        have he_pos : s(u, v) ∈ E_pos := ⟨huv, fun hZ ↦
          hne (congrArg eC.symm (SimpleGraph.ConnectedComponent.sound hZ.reachable))⟩
        have heq : s(π u, π v) = mapE s(u, v) := rfl
        rw [heq, hwc_map s(u, v) he_pos]
        change lpNorm P.metric (coordC (eC (π u)) - coordC (eC (π v))) ≤ _
        have hπ_eC : ∀ z, eC (π z) = Z.connectedComponentMk z := fun z ↦ eC.apply_symm_apply _
        rw [hπ_eC, hπ_eC, hcoordC_mk, hcoordC_mk]
        have he_fin : s(u, v) ∈ H.edgeFinset := (FullSteinerTopology.mem_edgeFinset H _).mpr huv
        simpa [FullSteinerTopology.edgeLength_mk] using hbound s(u, v) he_fin }
  have hwc_pos : ∀ ed ∈ W_c.edgeFinset, 1 ≤ W_c.weight ed := by
    intro ed hed
    have hed_set : ed ∈ G_c.edgeSet := (W_c.mem_edgeFinset ed).mp hed
    rw [hGc_eq_img] at hed_set
    rcases hed_set with ⟨e, he, rfl⟩
    simp only [W_c, hwc_map e he]
    exact hq_pos e he
  have hwc_sum : ∑ ed ∈ W_c.edgeFinset, W_c.weight ed = ∑ e ∈ H.edgeFinset, q e := by
    rw [hsum_eq]
    refine (Finset.sum_bij (fun e _ ↦ mapE e) ?_ ?_ ?_ ?_).symm
    · intro e he
      rw [Set.Finite.mem_toFinset] at he
      exact (W_c.mem_edgeFinset _).mpr (by rw [hGc_eq_img]; exact ⟨e, he, rfl⟩)
    · intro e₁ he₁ e₂ he₂ h
      exact hmapE_injOn ((Set.Finite.mem_toFinset _).mp he₁) ((Set.Finite.mem_toFinset _).mp he₂) h
    · intro ed hed
      have hed_set : ed ∈ G_c.edgeSet := (W_c.mem_edgeFinset ed).mp hed
      rw [hGc_eq_img] at hed_set
      rcases hed_set with ⟨e, he, rfl⟩
      exact ⟨e, (Set.Finite.mem_toFinset _).mpr he, rfl⟩
    · intro e he
      exact (hwc_map e ((Set.Finite.mem_toFinset _).mp he)).symm
  have hD_add : (∑ ed ∈ W_c.edgeFinset, (W_c.weight ed - 1)) + W_c.edgeFinset.card =
      ∑ ed ∈ W_c.edgeFinset, W_c.weight ed := by
    have h : ∑ ed ∈ W_c.edgeFinset, ((W_c.weight ed - 1) + 1) =
        ∑ ed ∈ W_c.edgeFinset, W_c.weight ed :=
      Finset.sum_congr rfl fun ed hed ↦ Nat.sub_add_cancel (hwc_pos ed hed)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h
    exact h
  have hWc_card : W_c.edgeFinset.card = n + k_c - 1 := by
    rw [W_c.card_edgeFinset, hGc_card, hEpos_card]
  obtain ⟨T_exp, hbot_exp⟩ := bead_weighted_tree hB
    (∑ ed ∈ W_c.edgeFinset, (W_c.weight ed - 1)) W_c hwc_pos rfl
  have hk_final : k_c + ∑ ed ∈ W_c.edgeFinset, (W_c.weight ed - 1) =
      (∑ e ∈ H.edgeFinset, q e) + 1 - n := by omega
  exact ⟨hsum_ge, castSteinerTree hk_final T_exp,
    by rw [bottleneck_castSteinerTree]; exact hbot_exp⟩

/-! ## Lemma 9 (`lembeadcount`) and Small-`n` Exact Formulas -/

/-- Every full Steiner topology `H` on `n ≥ 2` terminals satisfies `n - 1 ≤ μ_H`. -/
theorem sub_one_le_mu {n : ℕ} (hn : 2 ≤ n) (P : TerminalInstance n) (H : FullSteinerTopology n) :
    n - 1 ≤ FullSteinerTopology.mu P H := by
  obtain ⟨x, _, hmu⟩ := FullSteinerTopology.exists_mu_minimizer P H
  have hbd : ∀ e ∈ H.edgeFinset,
      FullSteinerTopology.edgeLength P x e ≤
        (FullSteinerTopology.edgeSegCount P x e : ℝ) * P.R := by
    intro e _
    rw [FullSteinerTopology.edgeSegCount_eq]
    exact (div_le_iff₀ P.R_pos).mp (Nat.le_ceil _)
  have h := (expand_full_rep hn P.R_pos.le H x (FullSteinerTopology.edgeSegCount P x) hbd).1
  rw [← FullSteinerTopology.topoObj_eq, hmu] at h
  exact h

/-- **Lemma 9 (`lembeadcount`)**: For `n ≥ 3`, the optimum number of Steiner points `k*` equals
`min_{H ∈ ℱ_n} (μ_H - n + 1)` (`main.tex:300–324`). -/
theorem optSteinerCount_eq_min_mu {n : ℕ} (hn : 3 ≤ n) (P : TerminalInstance n) :
    (∀ H : FullSteinerTopology n, optSteinerCount P + (n - 1) ≤ FullSteinerTopology.mu P H) ∧
      (∃ H : FullSteinerTopology n, optSteinerCount P + (n - 1) = FullSteinerTopology.mu P H) ∧
      optSteinerCount P =
        sInf {m : ℕ | ∃ H : FullTopologyClass n, m = muClass P H - (n - 1)} := by
  have hle_all : ∀ H : FullSteinerTopology n,
      optSteinerCount P + (n - 1) ≤ FullSteinerTopology.mu P H := by
    intro H
    obtain ⟨x, _, hmu⟩ := FullSteinerTopology.exists_mu_minimizer P H
    have hbd : ∀ e ∈ H.edgeFinset,
        FullSteinerTopology.edgeLength P x e ≤
          (FullSteinerTopology.edgeSegCount P x e : ℝ) * P.R := fun e _ ↦ by
      rw [FullSteinerTopology.edgeSegCount_eq]
      exact (div_le_iff₀ P.R_pos).mp (Nat.le_ceil _)
    obtain ⟨hge, T, hbot⟩ := expand_full_rep (by omega) P.R_pos.le H x
      (FullSteinerTopology.edgeSegCount P x) hbd
    have hfeas : T.IsFeasible := (T.isFeasible_iff_bottleneck_le).mpr hbot
    have hopt := optSteinerCount_le T hfeas
    have hsum : ∑ e ∈ H.edgeFinset, FullSteinerTopology.edgeSegCount P x e =
        FullSteinerTopology.mu P H := by
      rw [← FullSteinerTopology.topoObj_eq, hmu]
    omega
  have hex : ∃ H : FullSteinerTopology n,
      optSteinerCount P + (n - 1) = FullSteinerTopology.mu P H := by
    obtain ⟨T, hfeas⟩ := exists_optimal_geometricSteinerTree P (by omega)
    have hbot : T.bottleneck ≤ P.R := (T.isFeasible_iff_bottleneck_le).mp hfeas
    obtain ⟨H, x, q, _, hbd, hsum_le⟩ := exists_full_rep_of_tree hn P.R_pos.le T hbot
    have hmu_le : FullSteinerTopology.mu P H ≤ ∑ e ∈ H.edgeFinset, q e := by
      have h1 := FullSteinerTopology.mu_le_topoObj P H x
      rw [FullSteinerTopology.topoObj_eq] at h1
      refine h1.trans (Finset.sum_le_sum fun e he ↦ ?_)
      rw [FullSteinerTopology.edgeSegCount_eq]
      exact Nat.ceil_le.mpr ((div_le_iff₀ P.R_pos).mpr (hbd e he))
    have hge := hle_all H
    exact ⟨H, by omega⟩
  refine ⟨hle_all, hex, ?_⟩
  apply le_antisymm
  · obtain ⟨H₀, _⟩ := hex
    have hne : ({m : ℕ | ∃ H : FullTopologyClass n, m = muClass P H - (n - 1)}).Nonempty :=
      ⟨FullSteinerTopology.mu P H₀ - (n - 1), Quotient.mk _ H₀, by simp⟩
    refine le_csInf hne ?_
    rintro m ⟨c, rfl⟩
    refine Quotient.inductionOn c fun H ↦ ?_
    rw [muClass_mk]
    have := hle_all H
    omega
  · obtain ⟨H₀, hH₀⟩ := hex
    have hmem : optSteinerCount P ∈
        {m : ℕ | ∃ H : FullTopologyClass n, m = muClass P H - (n - 1)} :=
      ⟨Quotient.mk _ H₀, by rw [muClass_mk]; omega⟩
    exact Nat.sInf_le hmem

/-- Base case `n = 1`: `optSteinerCount P = 0` (`main.tex` line 548). -/
theorem optSteinerCount_one (P : TerminalInstance 1) : optSteinerCount P = 0 := by
  have : Subsingleton (Fin (1 + 0)) := by change Subsingleton (Fin 1); infer_instance
  let T : GeometricSteinerTree P 0 :=
    { graph := ⊥
      isTree := SimpleGraph.IsTree.of_subsingleton
      coord := fun i ↦ P.pos i
      coord_terminal := fun _ ↦ rfl }
  have hfeas : T.IsFeasible := (T.isFeasible_iff).mpr fun _ _ h ↦ False.elim h
  exact Nat.eq_zero_of_le_zero (optSteinerCount_le T hfeas)

/-- Base case `n = 2`: `optSteinerCount P = ⌈‖p_0 - p_1‖_p / R⌉₊ - 1` (`main.tex` line 566). -/
theorem optSteinerCount_two (P : TerminalInstance 2) :
    optSteinerCount P = ⌈lpNorm P.metric (P.pos 0 - P.pos 1) / P.R⌉₊ - 1 := by
  let q : ℕ := ⌈lpNorm P.metric (P.pos 0 - P.pos 1) / P.R⌉₊
  have hq_pos : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    have hle : lpNorm P.metric (P.pos 0 - P.pos 1) / P.R ≤ 0 := Nat.ceil_eq_zero.mp hq0
    have h0' : lpNorm P.metric (P.pos 0 - P.pos 1) = 0 := by
      have hnn : 0 ≤ lpNorm P.metric (P.pos 0 - P.pos 1) := lpNorm_nonneg _ _
      have := (div_le_iff₀ P.R_pos).mp hle
      linarith
    have hpeq : P.pos 0 = P.pos 1 := sub_eq_zero.mp ((lpNorm_eq_zero_iff _ _).mp h0')
    exact absurd (P.pos_injective hpeq) (by decide)
  apply le_antisymm
  · let H := fullSteinerTopologyTwo
    let x : Fin (2 - 2) → (Fin 2 → ℝ) := Fin.elim0
    let qf : Sym2 (Fin 2 ⊕ Fin 0) → ℕ := fun _ ↦ q
    have hbd : ∀ e ∈ H.edgeFinset, FullSteinerTopology.edgeLength P x e ≤ (qf e : ℝ) * P.R := by
      intro e he
      rw [FullSteinerTopology.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rcases u with i | s <;> rcases v with j | s'
        · fin_cases i <;> fin_cases j
          · exact False.elim (H.graph.loopless.irrefl _ he)
          · simp only [FullSteinerTopology.edgeLength_mk, FullSteinerTopology.vertexPos_inl, qf]
            exact (div_le_iff₀ P.R_pos).mp (Nat.le_ceil _)
          · simp only [FullSteinerTopology.edgeLength_mk, FullSteinerTopology.vertexPos_inl, qf]
            rw [lpNorm_sub_comm]
            exact (div_le_iff₀ P.R_pos).mp (Nat.le_ceil _)
          · exact False.elim (H.graph.loopless.irrefl _ he)
        · exact Fin.elim0 s'
        · exact Fin.elim0 s
        · exact Fin.elim0 s
    obtain ⟨_, T, hbot⟩ := expand_full_rep le_rfl P.R_pos.le H x qf hbd
    have hfeas : T.IsFeasible := (T.isFeasible_iff_bottleneck_le).mpr hbot
    have hle := optSteinerCount_le T hfeas
    have hcard : H.edgeFinset.card = 1 := H.card_edgeFinset le_rfl
    have hsum : ∑ e ∈ H.edgeFinset, qf e = q := by
      simp [qf, hcard]
    rw [hsum] at hle
    exact hle
  · obtain ⟨T, hfeas⟩ := exists_optimal_geometricSteinerTree P (by omega)
    let k := optSteinerCount P
    obtain ⟨p⟩ := T.isTree.connected (Fin.castAdd k 0) (Fin.castAdd k 1)
    let r := p.bypass
    have hr_path : r.IsPath := SimpleGraph.Walk.bypass_isPath p
    have hr_len : r.length ≤ k + 1 := by
      have h1 : r.support.length ≤ Fintype.card (Fin (2 + k)) :=
        hr_path.support_nodup.length_le_card
      rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at h1
      omega
    have hr_pos : 1 ≤ r.length := by
      by_contra h0
      have hlen0 : r.length = 0 := by omega
      have heq := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
      have : (Fin.castAdd k 0 : Fin (2 + k)).val = (Fin.castAdd k 1 : Fin (2 + k)).val :=
        congrArg Fin.val heq
      simp at this
    have hseg := (straighten_path_segment P.metric (P.pos 0) (P.pos 1) (r.length - 1) P.R
      (fun j ↦ T.coord (r.getVert j.val))
      (by simp only [Fin.val_zero, SimpleGraph.Walk.getVert_zero]; exact T.coord_terminal 0)
      (by
        have heq : (Fin.last (r.length - 1 + 1)).val = r.length := by simp; omega
        rw [heq, SimpleGraph.Walk.getVert_length, T.coord_terminal])
      (fun j ↦ (T.isFeasible_iff).mp hfeas _ _
        (r.adj_getVert_succ (i := j.val) (by omega)))).1
    have hdist : lpNorm P.metric (P.pos 0 - P.pos 1) ≤ ((k + 1 : ℕ) : ℝ) * P.R := by
      have hlenR : ((r.length - 1 + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : r.length - 1 + 1 ≤ k + 1)
      exact hseg.trans (mul_le_mul_of_nonneg_right hlenR P.R_pos.le)
    have hq_le : q ≤ k + 1 := Nat.ceil_le.mpr ((div_le_iff₀ P.R_pos).mpr hdist)
    omega

end Papers.arxiv_2608_00795
