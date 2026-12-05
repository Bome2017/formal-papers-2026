module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Michel Habib, Fabien de
   Montgolfier, Renaud Torfs, "On the power of standard DFS and BFS", arXiv:2605.02387v1,
   https://arxiv.org/abs/2605.02387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02387.UnitIntervalBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Section 4.1 (Part 2): Theorems `\ref{basic}` and `\ref{caracordres}`, and Anchor Propositions

This module completes Section 4.1 (`main.tex:674-838`) of Bui-Xuan–Habib–de Montgolfier–Torfs:

- **Clique-path / junction-tree proof** (`exists_isLeftRightOrdering_of_chordal_forbidden_free`).
- **Theorem `\ref{basic}`** (`main.tex:674-687`): `tfae_isUnitIntervalGraph`.
- **Remark (`main.tex:735`)**: `isUnitIntervalGraph_compl_of_isBipartiteChain`.
- **Theorem `\ref{caracordres}`** (`main.tex:759-791`): `tfae_uig_orderings` and the 3-vertex
  separation witness (`witness_bisimplicial_not_leftRight`).
- **Proposition `\ref{propAnchor}`** (`main.tex:756-758`): `isAnchor_of_min_degree_last_layer` and
  `isAnchor_last_of_maxBFS`.
-/

public section

namespace Papers.arxiv_2605_02387

open SimpleGraph

section JunctionTreeAndTheoremBasic

universe u
variable {V : Type u}

private lemma exists_pathGraph_iso_of_isTree_degree_le_two {m : ℕ} {T : SimpleGraph (Fin m)}
    [DecidableRel T.Adj] (hT : T.IsTree) (hdeg : ∀ t : Fin m, T.degree t ≤ 2) :
    Nonempty (pathGraph m ≃g T) := by
  classical
  by_cases hm : m ≤ 1
  · have hsub : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.mpr hm
    exact ⟨{
      toEquiv := Equiv.refl _
      map_rel_iff' := fun {a b} ↦ by rw [Subsingleton.elim a b]; simp }⟩
  · have hm2 : 2 ≤ m := by omega
    have hleaves := hT.two_le_card_leaves (by simpa using hm2)
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < T.leaves.card)
    have hdeg_s : T.degree s = 1 := (SimpleGraph.mem_leaves_iff.mp hs)
    -- Walk uniquely away from leaf `s` by `T.dist s`: since every vertex has degree `≤ 2`,
    -- `T.dist s` is injective on `Fin m` and maps onto `0..m-1`!
    -- More directly: for each `k < m`, build a path `w_k` of length `k` from `s` by induction,
    -- noting that every vertex `x` at the end of a non-extendable path of length `< m - 1`
    -- would leave unvisited vertices disconnected from `s`!
    have hex_path : ∀ k (hk : k < m), ∃ (f : Fin (k + 1) → Fin m),
        Function.Injective f ∧ f ⟨0, Nat.zero_lt_succ k⟩ = s ∧
        ∀ (i : ℕ) (hi : i + 1 < k + 1), T.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨fun _ ↦ s, fun a b _ ↦ Fin.ext (by omega), rfl, fun i hi ↦ by omega⟩
      | succ k ih =>
        intro hk
        obtain ⟨f, hfinj, hf0, hfadj⟩ := ih (by omega)
        let S : Finset (Fin m) := Finset.univ.image f
        have hScard : S.card = k + 1 := by
          rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
        obtain ⟨w, -, hwS⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := S) (t := Finset.univ) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
        -- Take a shortest `T`-walk from `s` to `w`; look at the last vertex in `S` on that walk.
        obtain ⟨p⟩ := hT.connected s w
        have hex_edge : ∃ a ∈ S, ∃ b ∉ S, T.Adj a b := by
          have hstep : ∀ {u v : Fin m} (q : T.Walk u v), u ∈ S → v ∉ S →
              ∃ a ∈ S, ∃ b ∉ S, T.Adj a b := by
            intro u v q
            induction q with
            | nil => intro h1 h2; exact (h2 h1).elim
            | @cons x y z hxy r ihr =>
              intro hx hz
              by_cases hy : y ∈ S
              · exact ihr hy hz
              · exact ⟨x, hx, y, hy, hxy⟩
          exact hstep p (Finset.mem_image.mpr ⟨⟨0, Nat.zero_lt_succ k⟩, Finset.mem_univ _, hf0⟩) hwS
        obtain ⟨a, haS, b, hbS, hab⟩ := hex_edge
        obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp haS
        -- Show `idx` MUST be `⟨k, _⟩` (all earlier vertices already have their full degree in `S`)!
        have hidx_eq : idx.val = k := by
          by_contra hne
          have hlt : idx.val < k := by omega
          by_cases h0 : idx.val = 0
          · have heq0 : idx = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext h0
            rw [heq0, hf0] at hab
            have h1 : T.Adj s (f ⟨1, by omega⟩) := hf0 ▸ hfadj 0 (by omega)
            have hne_b : b ≠ f ⟨1, by omega⟩ := fun h ↦
              hbS (h ▸ Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩)
            have h2 : 2 ≤ T.degree s := by
              rw [← T.card_neighborFinset_eq_degree]
              refine (Finset.card_pair hne_b).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hz | hz
              · rw [hz]; exact (T.mem_neighborFinset s b).mpr hab
              · rw [hz]; exact (T.mem_neighborFinset s _).mpr h1
            omega
          · have h1 : T.Adj (f idx) (f ⟨idx.val - 1, by omega⟩) := by
              have htmp := (hfadj (idx.val - 1) (by omega)).symm
              have hidx_eq' : (⟨idx.val - 1 + 1, by omega⟩ : Fin (k + 1)) = idx :=
                Fin.ext (by dsimp; omega)
              rwa [hidx_eq'] at htmp
            have h2 : T.Adj (f idx) (f ⟨idx.val + 1, by omega⟩) :=
              hfadj idx.val (by omega)
            have hne12 : f ⟨idx.val - 1, by omega⟩ ≠ f ⟨idx.val + 1, by omega⟩ :=
              hfinj.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            have hneb1 : b ≠ f ⟨idx.val - 1, by omega⟩ := fun h ↦
              hbS (h ▸ Finset.mem_image.mpr ⟨⟨idx.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩)
            have hneb2 : b ≠ f ⟨idx.val + 1, by omega⟩ := fun h ↦
              hbS (h ▸ Finset.mem_image.mpr ⟨⟨idx.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩)
            have h3 : 3 ≤ T.degree (f idx) := by
              rw [← T.card_neighborFinset_eq_degree]
              have hcard3 : ({b, f ⟨idx.val - 1, by omega⟩, f ⟨idx.val + 1, by omega⟩} :
                  Finset (Fin m)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [hneb1, hneb2]),
                  Finset.card_pair hne12]
              rw [← hcard3]
              refine Finset.card_le_card fun z hz ↦ ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hz | hz | hz
              · rw [hz]; exact (T.mem_neighborFinset _ _).mpr hab
              · rw [hz]; exact (T.mem_neighborFinset _ _).mpr h1
              · rw [hz]; exact (T.mem_neighborFinset _ _).mpr h2
            have := hdeg (f idx)
            omega
        let f' : Fin (k + 2) → Fin m := fun i ↦ if hi : i.val < k + 1 then f ⟨i.val, hi⟩ else b
        refine ⟨f', fun i j hij ↦ ?_,
          by simp only [f', Nat.zero_lt_succ, ↓reduceDIte]; exact hf0, fun i hi ↦ ?_⟩
        · by_cases hi : i.val < k + 1 <;> by_cases hj : j.val < k + 1
          · simp only [f', hi, hj, ↓reduceDIte] at hij
            exact Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) (hfinj hij))
          · simp only [f', hi, hj, ↓reduceDIte] at hij
            exact (hbS (hij ▸ Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩)).elim
          · simp only [f', hi, hj, ↓reduceDIte] at hij
            exact (hbS (hij.symm ▸ Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩)).elim
          · exact Fin.ext (by omega)
        · by_cases h1 : i + 1 < k + 1
          · have h0 : i < k + 1 := by omega
            simp only [f', h0, h1, ↓reduceDIte]
            exact hfadj i h1
          · have hi_eq : i = k := by omega
            have h0 : i < k + 1 := by omega
            simp only [f', h0, h1, ↓reduceDIte]
            have hidx' : (⟨i, h0⟩ : Fin (k + 1)) = idx := Fin.ext (by dsimp; omega)
            rw [hidx']; exact hab
    obtain ⟨f, hfinj, _, hfadj⟩ := hex_path (m - 1) (by omega)
    let e0 : Fin m ≃ Fin (m - 1 + 1) := finCongr (by omega)
    let g : Fin m → Fin m := f ∘ e0
    have hginj : Function.Injective g := hfinj.comp e0.injective
    let e : Fin m ≃ Fin m := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    -- Every `pathGraph m` edge maps to a `T` edge; since both are trees with `m - 1` edges,
    -- they are identical!
    have hmap : ∀ {u v : Fin m}, (pathGraph m).Adj u v → T.Adj (e u) (e v) := by
      intro u v huv
      rw [pathGraph_adj] at huv
      rcases huv with h1 | h1
      · have htmp := hfadj u.val (by omega)
        have heu : e0 u = ⟨u.val, by omega⟩ := Fin.ext (by simp [e0])
        have hev : e0 v = ⟨u.val + 1, by omega⟩ := Fin.ext (by simp [e0]; omega)
        simpa [e, g, heu, hev] using htmp
      · have htmp := (hfadj v.val (by omega)).symm
        have heu : e0 u = ⟨v.val + 1, by omega⟩ := Fin.ext (by simp [e0]; omega)
        have hev : e0 v = ⟨v.val, by omega⟩ := Fin.ext (by simp [e0])
        simpa [e, g, heu, hev] using htmp
    have hle : pathGraph m ≤ T.comap e := fun _ _ h ↦ hmap h
    have htree_comap : (T.comap e).IsTree :=
      (Iso.isTree_iff { toEquiv := e, map_rel_iff' := Iff.rfl }).mpr hT
    have heq_edges : (pathGraph m).edgeFinset = (T.comap e).edgeFinset := by
      refine Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hle) ?_
      have h1 := (isTree_pathGraph.mpr (by omega : m ≠ 0)).card_edgeFinset
      have h2 := htree_comap.card_edgeFinset
      omega
    refine ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }⟩
    have hmem_iff : s(u, v) ∈ (pathGraph m).edgeFinset ↔ s(u, v) ∈ (T.comap e).edgeFinset := by
      rw [heq_edges]
    simpa [SimpleGraph.mem_edgeFinset] using hmem_iff.symm

/-- Key structural theorem: every connected finite chordal `(K_{1,3}, 3-sun, net)`-free graph
admits a Left-Right ordering (`Theorem \ref{basic}`, `(iv) → LeftRightOrdering`). -/
private lemma exists_isLeftRightOrdering_of_connected_chordal_forbidden_free [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hchord : G.IsChordal)
    (hClaw : IsEmpty (clawGraph3 ↪g G)) (hSun : IsEmpty (threeSunGraph ↪g G))
    (hNet : IsEmpty (netGraph ↪g G)) :
    ∃ σ : Fin (Fintype.card V) ≃ V, IsLeftRightOrdering G σ := by
  classical
  obtain ⟨m, T, bag, hJT⟩ := hchord.exists_isJunctionTree
  have hTD := hJT.isTreeDecomposition
  have hT := hJT.isTree
  -- Step 1: Every bag node `t0` in `T` has `T.degree t0 ≤ 2`!
  have hdeg_le : ∀ t0 : Fin m, T.degree t0 ≤ 2 := by
    intro t0
    by_contra hgt
    push Not at hgt
    have h3 : 3 ≤ (T.neighborFinset t0).card := by rwa [T.card_neighborFinset_eq_degree]
    obtain ⟨t1, ht1, t2, ht2, t3, ht3, h12, h13, h23⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < (T.neighborFinset t0).card)
    have hadj1 : T.Adj t0 t1 := (T.mem_neighborFinset t0 t1).mp ht1
    have hadj2 : T.Adj t0 t2 := (T.mem_neighborFinset t0 t2).mp ht2
    have hadj3 : T.Adj t0 t3 := (T.mem_neighborFinset t0 t3).mp ht3
    -- Helper: for any neighbor `ti` of `t0`, `bag ti \ bag t0` is nonempty, `S i = bag t0 ∩ bag ti`
    -- is nonempty (by connectedness) and proper in `bag t0` (by maximality), and any `v ∈ bag ti \
    -- bag t0`
    -- satisfies `∀ x ∈ bag t0, G.Adj v x ↔ x ∈ S i`!
    have hpriv : ∀ ti : Fin m, T.Adj t0 ti → ∃ v : V, v ∈ bag ti ∧ v ∉ bag t0 := by
      intro ti hti
      by_contra hall
      push Not at hall
      have hsub : bag ti ⊆ bag t0 := hall
      have heq : bag ti = bag t0 :=
        (hJT.bag_maximal_isClique ti).eq_of_le (hJT.bag_isClique t0) hsub
      exact hti.ne (hJT.bag_injective heq).symm
    obtain ⟨v1, hv1_in, hv1_out⟩ := hpriv t1 hadj1
    obtain ⟨v2, hv2_in, hv2_out⟩ := hpriv t2 hadj2
    obtain ⟨v3, hv3_in, hv3_out⟩ := hpriv t3 hadj3
    -- Helper: fiber of any `v ∈ bag ti \ bag t0` lies inside `hT.sector t0 ti`!
    have hfiber_sector : ∀ {ti : Fin m} (hti : T.Adj t0 ti) {v : V},
        v ∈ bag ti → v ∉ bag t0 → ∀ t : Fin m, v ∈ bag t → t ∈ hT.sector t0 ti := by
      intro ti hti v hvin hvout t hvt
      obtain ⟨p⟩ := hTD.preconnected_fiber v ⟨ti, hvin⟩ ⟨t, hvt⟩
      -- Walk along `p` stays inside `hT.sector t0 ti` since `t0 ∉ fiber v`!
      have hwalk_sec : ∀ {a b : {x : Fin m // v ∈ bag x}} (q : (T.induce {x | v ∈ bag x}).Walk a b),
          a.1 ∈ hT.sector t0 ti → b.1 ∈ hT.sector t0 ti := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons x y z hxy r ihr =>
          intro hx
          have hy_sec : y.1 ∈ hT.sector t0 ti := by
            have hne_y : y.1 ≠ t0 := fun heq ↦ hvout (heq ▸ y.2)
            have hxy' : T.Adj x.1 y.1 := hxy
            rcases (hT.adj_iff_isChild_or_isChild (o := t0)).mp hxy' with hch | hpar
            · exact hT.isAncestor_trans hx hch.isAncestor
            · have hchild_ti : hT.IsChild t0 t0 ti := ⟨hti, hT.isAncestor_root t0 ti⟩
              have hne_x : x.1 ≠ t0 := fun heq ↦ hvout (heq ▸ x.2)
              rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hne_x).mp hx with rfl | hanc
              · exact (hne_y (hpar.unique_parent hchild_ti)).elim
              · rwa [hT.isAncestor_treeParent_of_isChild hpar] at hanc
          exact ihr hy_sec
      exact hwalk_sec p (hT.isAncestor_refl t0 ti)
    -- Sectors of distinct neighbors of `t0` are disjoint!
    have hsec_disj : ∀ {ti tj : Fin m}, T.Adj t0 ti → T.Adj t0 tj → ti ≠ tj →
        ∀ t : Fin m, t ∈ hT.sector t0 ti → t ∉ hT.sector t0 tj := by
      intro ti tj hti htj hne t h1 h2
      exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
        ⟨hti, hT.isAncestor_root t0 ti⟩ ⟨htj, hT.isAncestor_root t0 tj⟩ hne) h1 h2
    -- Therefore `v1, v2, v3` are pairwise distinct and pairwise non-adjacent!
    have hv_ne_nadj : ∀ {ti tj : Fin m} (hti : T.Adj t0 ti) (htj : T.Adj t0 tj) (hne : ti ≠ tj)
        {vi vj : V}, vi ∈ bag ti → vi ∉ bag t0 → vj ∈ bag tj → vj ∉ bag t0 →
        vi ≠ vj ∧ ¬ G.Adj vi vj := by
      intro ti tj hti htj hne vi vj hvi1 hvi2 hvj1 hvj2
      refine ⟨fun heq ↦ hsec_disj hti htj hne ti (hT.isAncestor_refl t0 ti)
        (hfiber_sector htj hvj1 hvj2 ti (heq ▸ hvi1)), fun hadj ↦ ?_⟩
      obtain ⟨t, ht1, ht2⟩ := hTD.exists_bag_of_adj hadj
      exact hsec_disj hti htj hne t (hfiber_sector hti hvi1 hvi2 t ht1)
        (hfiber_sector htj hvj1 hvj2 t ht2)
    obtain ⟨hne12, hn12⟩ := hv_ne_nadj hadj1 hadj2 h12 hv1_in hv1_out hv2_in hv2_out
    obtain ⟨hne13, hn13⟩ := hv_ne_nadj hadj1 hadj3 h13 hv1_in hv1_out hv3_in hv3_out
    obtain ⟨hne23, hn23⟩ := hv_ne_nadj hadj2 hadj3 h23 hv2_in hv2_out hv3_in hv3_out
    -- Key adjacency equivalence: for `x ∈ bag t0`, `G.Adj vi x ↔ x ∈ bag t0 ∩ bag ti`!
    have hadj_bag0 : ∀ {ti : Fin m} (hti : T.Adj t0 ti) {vi : V},
        vi ∈ bag ti → vi ∉ bag t0 → ∀ x ∈ bag t0, G.Adj vi x ↔ x ∈ bag t0 ∩ bag ti := by
      intro ti hti vi hvin hvout x hx0
      constructor
      · intro hax
        obtain ⟨t, hvt, hxt⟩ := hTD.exists_bag_of_adj hax
        have ht_sec : t ∈ hT.sector t0 ti := hfiber_sector hti hvin hvout t hvt
        -- Since `ti` lies on the unique path from `t0` to `t`, `x ∈ bag t0 ∩ bag t ⊆ bag ti`!
        have hti_mem : ti ∈ (hT.uniquePath t0 t).support := ht_sec
        exact ⟨hx0, hTD.inter_subset_of_mem_path (hT.uniquePath_isPath t0 t) hti_mem ⟨hx0, hxt⟩⟩
      · rintro ⟨_, hxti⟩
        exact hJT.bag_isClique ti hvin hxti (fun heq ↦ hvout (heq ▸ hx0))
    -- Each `S i = bag t0 ∩ bag ti` is nonempty (by connectedness of `G`)!
    have hS_ne : ∀ {ti : Fin m} (hti : T.Adj t0 ti) {vi : V},
        vi ∈ bag ti → vi ∉ bag t0 → (bag t0 ∩ bag ti).Nonempty := by
      intro ti hti vi hvin hvout
      have hbag0_ne : (bag t0).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : bag t0 ⊆ bag ti := hemp ▸ Set.empty_subset _
        have heq := (hJT.bag_maximal_isClique t0).eq_of_le (hJT.bag_isClique ti) hsub
        exact hti.ne (hJT.bag_injective heq)
      obtain ⟨w0, hw0⟩ := hbag0_ne
      obtain ⟨p⟩ := hconn vi w0
      -- Find first edge along `p` exiting `A = ⋃ t ∈ sector t0 ti, bag t \ bag t0`!
      let A : Set V := {u : V | u ∉ bag t0 ∧ ∃ t ∈ hT.sector t0 ti, u ∈ bag t}
      have hvi_A : vi ∈ A := ⟨hvout, ti, hT.isAncestor_refl t0 ti, hvin⟩
      have hw0_nA : w0 ∉ A := fun h ↦ h.1 hw0
      have hex_exit : ∃ a ∈ A, ∃ b ∉ A, G.Adj a b := by
        have hstep : ∀ {x y : V} (q : G.Walk x y), x ∈ A → y ∉ A →
            ∃ a ∈ A, ∃ b ∉ A, G.Adj a b := by
          intro x y q
          induction q with
          | nil => intro h1 h2; exact (h2 h1).elim
          | @cons u v w huv r ihr =>
            intro hu hw
            by_cases hv : v ∈ A
            · exact ihr hv hw
            · exact ⟨u, hu, v, hv, huv⟩
        exact hstep p hvi_A hw0_nA
      obtain ⟨a, ⟨ha_out, ta, hta_sec, ha_bag⟩, b, hb_nA, hab⟩ := hex_exit
      obtain ⟨t, hat, hbt⟩ := hTD.exists_bag_of_adj hab
      -- `t ∈ sector t0 ti` because `a ∉ bag t0`!
      have ht_sec : t ∈ hT.sector t0 ti := by
        obtain ⟨q⟩ := hTD.preconnected_fiber a ⟨ta, ha_bag⟩ ⟨t, hat⟩
        have hwalk_sec : ∀ {x y : {z : Fin m // a ∈ bag z}}
            (r : (T.induce {z | a ∈ bag z}).Walk x y),
            x.1 ∈ hT.sector t0 ti → y.1 ∈ hT.sector t0 ti := by
          intro x y r
          induction r with
          | nil => exact id
          | @cons u v w huv r' ihr' =>
            intro hu
            have hv_sec : v.1 ∈ hT.sector t0 ti := by
              have hne_v : v.1 ≠ t0 := fun heq ↦ ha_out (heq ▸ v.2)
              have huv' : T.Adj u.1 v.1 := huv
              rcases (hT.adj_iff_isChild_or_isChild (o := t0)).mp huv' with hch | hpar
              · exact hT.isAncestor_trans hu hch.isAncestor
              · have hchild_ti : hT.IsChild t0 t0 ti := ⟨hti, hT.isAncestor_root t0 ti⟩
                have hne_u : u.1 ≠ t0 := fun heq ↦ ha_out (heq ▸ u.2)
                rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hne_u).mp hu with rfl | hanc
                · exact (hne_v (hpar.unique_parent hchild_ti)).elim
                · rwa [hT.isAncestor_treeParent_of_isChild hpar] at hanc
            exact ihr' hv_sec
        exact hwalk_sec q hta_sec
      have hb_bag0 : b ∈ bag t0 := by
        by_contra hb_out
        exact hb_nA ⟨hb_out, t, ht_sec, hbt⟩
      exact ⟨b, hb_bag0, hTD.inter_subset_of_mem_path (hT.uniquePath_isPath t0 t) ht_sec ⟨hb_bag0,
        hbt⟩⟩
    let S1 := bag t0 ∩ bag t1
    let S2 := bag t0 ∩ bag t2
    let S3 := bag t0 ∩ bag t3
    have hS1_ne : S1.Nonempty := hS_ne hadj1 hv1_in hv1_out
    have hS2_ne : S2.Nonempty := hS_ne hadj2 hv2_in hv2_out
    have hS3_ne : S3.Nonempty := hS_ne hadj3 hv3_in hv3_out
    -- Step 1a: `S1 ∩ S2 ∩ S3` must be empty (else Claw)!
    have htriple_empty : S1 ∩ S2 ∩ S3 = ∅ := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hw1, hw2⟩ hw3
      exact hClaw.false (clawEmbeddingOf
        ((hadj_bag0 hadj1 hv1_in hv1_out w hw1.1).mpr hw1).symm
        ((hadj_bag0 hadj2 hv2_in hv2_out w hw2.1).mpr hw2).symm
        ((hadj_bag0 hadj3 hv3_in hv3_out w hw3.1).mpr hw3).symm
        hn12 hn13 hn23 hne12 hne13 hne23)
    -- Step 1b: Key claw-free covering claim: if `S i ∩ S j` is nonempty, then `bag t0 ⊆ S i ∪ S j`!
    have hcover : ∀ {ti tj : Fin m} (hti : T.Adj t0 ti) (htj : T.Adj t0 tj)
        {vi vj : V}, vi ∈ bag ti → vi ∉ bag t0 → vj ∈ bag tj → vj ∉ bag t0 →
        vi ≠ vj → ¬ G.Adj vi vj →
        ((bag t0 ∩ bag ti) ∩ (bag t0 ∩ bag tj)).Nonempty →
        bag t0 ⊆ (bag t0 ∩ bag ti) ∪ (bag t0 ∩ bag tj) := by
      intro ti tj hti htj vi vj hvi1 hvi2 hvj1 hvj2 hneij hnaij ⟨x, hxi, hxj⟩ w hw0
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hwx : w ≠ x := fun h ↦ hnot.1 (h ▸ hxi)
      have hxw : G.Adj x w := hJT.bag_isClique t0 hxi.1 hw0 hwx.symm
      have hxvi : G.Adj x vi := ((hadj_bag0 hti hvi1 hvi2 x hxi.1).mpr hxi).symm
      have hxvj : G.Adj x vj := ((hadj_bag0 htj hvj1 hvj2 x hxj.1).mpr hxj).symm
      have hnwvi : ¬ G.Adj w vi := fun h ↦ hnot.1 ((hadj_bag0 hti hvi1 hvi2 w hw0).mp h.symm)
      have hnwvj : ¬ G.Adj w vj := fun h ↦ hnot.2 ((hadj_bag0 htj hvj1 hvj2 w hw0).mp h.symm)
      exact hClaw.false (clawEmbeddingOf hxw hxvi hxvj hnwvi hnwvj hnaij
        (fun h ↦ hvi2 (h ▸ hw0)) (fun h ↦ hvj2 (h ▸ hw0)) hneij)
    -- Helper: `¬ bag t0 ⊆ S i` (by maximality of `bag t0`).
    have hnot_sub : ∀ {ti : Fin m}, T.Adj t0 ti → ¬ bag t0 ⊆ bag t0 ∩ bag ti := by
      intro ti hti hsub
      have heq := (hJT.bag_maximal_isClique t0).eq_of_le (hJT.bag_isClique ti)
        (fun x hx ↦ (hsub hx).2)
      exact hti.ne (hJT.bag_injective heq)
    -- Case split on nonemptiness of `S1 ∩ S2`, `S2 ∩ S3`, `S1 ∩ S3`:
    by_cases h12_ne : (S1 ∩ S2).Nonempty <;>
      by_cases h23_ne : (S2 ∩ S3).Nonempty <;>
      by_cases h13_ne : (S1 ∩ S3).Nonempty
    · -- All 3 nonempty → 3-Sun!
      obtain ⟨b, hb1, hb2⟩ := h12_ne
      obtain ⟨e, he2, he3⟩ := h23_ne
      obtain ⟨d, hd1, hd3⟩ := h13_ne
      have hb3 : b ∉ S3 := fun hb3 ↦ by
        have : b ∈ (∅ : Set V) := htriple_empty ▸ ⟨⟨hb1, hb2⟩, hb3⟩; exact this
      have he1 : e ∉ S1 := fun he1 ↦ by
        have : e ∈ (∅ : Set V) := htriple_empty ▸ ⟨⟨he1, he2⟩, he3⟩; exact this
      have hd2 : d ∉ S2 := fun hd2 ↦ by
        have : d ∈ (∅ : Set V) := htriple_empty ▸ ⟨⟨hd1, hd2⟩, hd3⟩; exact this
      have hbd : G.Adj b d := hJT.bag_isClique t0 hb1.1 hd1.1 (fun h ↦ hb3 (h ▸ hd3))
      have hbe : G.Adj b e := hJT.bag_isClique t0 hb1.1 he2.1 (fun h ↦ hb3 (h ▸ he3))
      have hde : G.Adj d e := hJT.bag_isClique t0 hd1.1 he2.1 (fun h ↦ hd2 (h ▸ he2))
      exact hSun.false (threeSunEmbeddingOf hbd hbe hde
        ((hadj_bag0 hadj1 hv1_in hv1_out b hb1.1).mpr hb1)
        ((hadj_bag0 hadj1 hv1_in hv1_out d hd1.1).mpr hd1)
        ((hadj_bag0 hadj2 hv2_in hv2_out b hb2.1).mpr hb2)
        ((hadj_bag0 hadj2 hv2_in hv2_out e he2.1).mpr he2)
        ((hadj_bag0 hadj3 hv3_in hv3_out d hd3.1).mpr hd3)
        ((hadj_bag0 hadj3 hv3_in hv3_out e he3.1).mpr he3)
        hn12
        (fun h ↦ he1 ((hadj_bag0 hadj1 hv1_in hv1_out e he2.1).mp h))
        hn13
        (fun h ↦ hb3 ((hadj_bag0 hadj3 hv3_in hv3_out b hb1.1).mp h.symm))
        (fun h ↦ hd2 ((hadj_bag0 hadj2 hv2_in hv2_out d hd1.1).mp h))
        hn23)
    · -- `S1∩S2`, `S2∩S3` nonempty, `S1∩S3` empty → `bag t0 ⊆ S2`, contradiction!
      have hc12 := hcover hadj1 hadj2 hv1_in hv1_out hv2_in hv2_out hne12 hn12 h12_ne
      have hc23 := hcover hadj2 hadj3 hv2_in hv2_out hv3_in hv3_out hne23 hn23 h23_ne
      refine hnot_sub hadj2 fun x hx ↦ ?_
      rcases hc23 hx with h2 | h3
      · exact h2
      · rcases hc12 hx with h1 | h2
        · exact (h13_ne ⟨x, h1, h3⟩).elim
        · exact h2
    · -- `S1∩S2`, `S1∩S3` nonempty, `S2∩S3` empty → `bag t0 ⊆ S1`, contradiction!
      have hc12 := hcover hadj1 hadj2 hv1_in hv1_out hv2_in hv2_out hne12 hn12 h12_ne
      have hc13 := hcover hadj1 hadj3 hv1_in hv1_out hv3_in hv3_out hne13 hn13 h13_ne
      refine hnot_sub hadj1 fun x hx ↦ ?_
      rcases hc13 hx with h1 | h3
      · exact h1
      · rcases hc12 hx with h1 | h2
        · exact h1
        · exact (h23_ne ⟨x, h2, h3⟩).elim
    · -- Only `S1∩S2` nonempty → `S3` hits `S1 ∪ S2`, contradiction!
      have hc12 := hcover hadj1 hadj2 hv1_in hv1_out hv2_in hv2_out hne12 hn12 h12_ne
      obtain ⟨z, hz⟩ := hS3_ne
      rcases hc12 hz.1 with h1 | h2
      · exact h13_ne ⟨z, h1, hz⟩
      · exact h23_ne ⟨z, h2, hz⟩
    · -- `S2∩S3`, `S1∩S3` nonempty, `S1∩S2` empty → `bag t0 ⊆ S3`, contradiction!
      have hc23 := hcover hadj2 hadj3 hv2_in hv2_out hv3_in hv3_out hne23 hn23 h23_ne
      have hc13 := hcover hadj1 hadj3 hv1_in hv1_out hv3_in hv3_out hne13 hn13 h13_ne
      refine hnot_sub hadj3 fun x hx ↦ ?_
      rcases hc13 hx with h1 | h3
      · rcases hc23 hx with h2 | h3
        · exact (h12_ne ⟨x, h1, h2⟩).elim
        · exact h3
      · exact h3
    · -- Only `S2∩S3` nonempty → `S1` hits `S2 ∪ S3`, contradiction!
      have hc23 := hcover hadj2 hadj3 hv2_in hv2_out hv3_in hv3_out hne23 hn23 h23_ne
      obtain ⟨z, hz⟩ := hS1_ne
      rcases hc23 hz.1 with h2 | h3
      · exact h12_ne ⟨z, hz, h2⟩
      · exact h13_ne ⟨z, hz, h3⟩
    · -- Only `S1∩S3` nonempty → `S2` hits `S1 ∪ S3`, contradiction!
      have hc13 := hcover hadj1 hadj3 hv1_in hv1_out hv3_in hv3_out hne13 hn13 h13_ne
      obtain ⟨z, hz⟩ := hS2_ne
      rcases hc13 hz.1 with h1 | h3
      · exact h12_ne ⟨z, h1, hz⟩
      · exact h23_ne ⟨z, hz, h3⟩
    · -- Pairwise disjoint → Net!
      obtain ⟨x1, hx1⟩ := hS1_ne
      obtain ⟨x2, hx2⟩ := hS2_ne
      obtain ⟨x3, hx3⟩ := hS3_ne
      have hx12 : x1 ≠ x2 := fun h ↦ h12_ne ⟨x1, hx1, h ▸ hx2⟩
      have hx13 : x1 ≠ x3 := fun h ↦ h13_ne ⟨x1, hx1, h ▸ hx3⟩
      have hx23 : x2 ≠ x3 := fun h ↦ h23_ne ⟨x2, hx2, h ▸ hx3⟩
      exact hNet.false (netEmbeddingOf
        (hJT.bag_isClique t0 hx1.1 hx2.1 hx12)
        (hJT.bag_isClique t0 hx1.1 hx3.1 hx13)
        (hJT.bag_isClique t0 hx2.1 hx3.1 hx23)
        ((hadj_bag0 hadj1 hv1_in hv1_out x1 hx1.1).mpr hx1)
        ((hadj_bag0 hadj2 hv2_in hv2_out x2 hx2.1).mpr hx2)
        ((hadj_bag0 hadj3 hv3_in hv3_out x3 hx3.1).mpr hx3)
        (fun h ↦ h12_ne ⟨x2, (hadj_bag0 hadj1 hv1_in hv1_out x2 hx2.1).mp h, hx2⟩)
        (fun h ↦ h13_ne ⟨x3, (hadj_bag0 hadj1 hv1_in hv1_out x3 hx3.1).mp h, hx3⟩)
        hn12 hn13
        (fun h ↦ h12_ne ⟨x1, hx1, (hadj_bag0 hadj2 hv2_in hv2_out x1 hx1.1).mp h.symm⟩)
        (fun h ↦ h13_ne ⟨x1, hx1, (hadj_bag0 hadj3 hv3_in hv3_out x1 hx1.1).mp h.symm⟩)
        (fun h ↦ h23_ne ⟨x2, hx2, (hadj_bag0 hadj3 hv3_in hv3_out x2 hx2.1).mp h.symm⟩)
        (fun h ↦ h23_ne ⟨x3, (hadj_bag0 hadj2 hv2_in hv2_out x3 hx3.1).mp h.symm, hx3⟩)
        hn23)
  -- Step 2: Reindex `T` as `pathGraph m`!
  obtain ⟨ePath⟩ := exists_pathGraph_iso_of_isTree_degree_le_two hT hdeg_le
  have hJTp : G.IsJunctionTree (pathGraph m) (bag ∘ ePath) := hJT.comap_treeIso ePath
  let B : Fin m → Set V := bag ∘ ePath
  -- Every vertex `v` has a nonempty clique-index finset `F v` which is an interval `[L v, R v]`!
  let F : V → Finset (Fin m) := fun v ↦ Finset.univ.filter (fun i ↦ v ∈ B i)
  have hF_ne : ∀ v : V, (F v).Nonempty := fun v ↦ by
    obtain ⟨i, hi⟩ := hJTp.isTreeDecomposition.exists_mem_of_vertex v
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let Lv : V → Fin m := fun v ↦ (F v).min' (hF_ne v)
  let Rv : V → Fin m := fun v ↦ (F v).max' (hF_ne v)
  have hLv_mem : ∀ v : V, v ∈ B (Lv v) := fun v ↦
    (Finset.mem_filter.mp (Finset.min'_mem (F v) (hF_ne v))).2
  have hRv_mem : ∀ v : V, v ∈ B (Rv v) := fun v ↦
    (Finset.mem_filter.mp (Finset.max'_mem (F v) (hF_ne v))).2
  have hLv_le_Rv : ∀ v : V, Lv v ≤ Rv v := fun v ↦
    Finset.min'_le (F v) (Rv v) (Finset.max'_mem (F v) (hF_ne v))
  have hmem_B_iff : ∀ v : V, ∀ i : Fin m, v ∈ B i ↔ Lv v ≤ i ∧ i ≤ Rv v := by
    intro v i
    constructor
    · intro hi
      have hmf : i ∈ F v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      exact ⟨Finset.min'_le _ _ hmf, Finset.le_max' _ _ hmf⟩
    · rintro ⟨h1, h2⟩
      have hL : v ∈ B (Lv v) := hLv_mem v
      have hR : v ∈ B (Rv v) := hRv_mem v
      have hpath_seg' : ∀ (a b : Fin m), a ≤ b →
          ∃ p : (pathGraph m).Walk a b, p.IsPath ∧
            (∀ z ∈ p.support, z ≤ b) ∧
            ∀ k : Fin m, a ≤ k → k ≤ b → k ∈ p.support := by
        intro a b hab
        obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d := ⟨b.val - a.val, by omega⟩
        induction d generalizing b with
        | zero =>
          have heq : a = b := Fin.ext (by omega)
          subst heq
          exact ⟨Walk.nil, Walk.IsPath.nil,
            fun z hz ↦ by
              simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact le_rfl,
            fun k h1 h2 ↦ by have : k = a := le_antisymm h2 h1; subst this; simp⟩
        | succ d ihd =>
          let b' : Fin m := ⟨a.val + d, by omega⟩
          obtain ⟨q, hq_path, hq_le, hq_mem⟩ := ihd b' (by change a.val ≤ a.val + d; omega) rfl
          have hadj_bb : (pathGraph m).Adj b' b := by
            rw [pathGraph_adj]; left; change a.val + d + 1 = b.val; omega
          have hb_not : b ∉ q.support := fun hm ↦ by
            have := hq_le b hm; change b.val ≤ a.val + d at this; omega
          refine ⟨q.concat hadj_bb, hq_path.concat hb_not hadj_bb, fun z hz ↦ ?_,
            fun k hk1 hk2 ↦ ?_⟩
          · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
            rcases hz with hz' | rfl
            · exact le_trans (hq_le z hz') (by change a.val + d ≤ b.val; omega)
            · exact le_rfl
          · rw [Walk.support_concat, List.mem_append, List.mem_singleton]
            by_cases hkb : k = b
            · exact Or.inr hkb
            · exact Or.inl (hq_mem k hk1 (by
                change k.val ≤ a.val + d
                have : k.val ≠ b.val := fun h ↦ hkb (Fin.ext h)
                change k.val ≤ b.val at hk2; omega))
      obtain ⟨p, hp, -, hpmem⟩ := hpath_seg' (Lv v) (Rv v) (le_trans h1 h2)
      exact hJTp.isTreeDecomposition.inter_subset_of_mem_path hp (hpmem i h1 h2) ⟨hL, hR⟩
  -- Step 3: No strict interval containment (`Lv v < Lv u ∧ Rv u < Rv v` gives a Claw)!
  have hno_nest : ∀ u v : V, ¬ (Lv v < Lv u ∧ Rv u < Rv v) := by
    intro u v ⟨hL, hR⟩
    let iL : Fin m := ⟨(Lv u).val - 1, by omega⟩
    let iR : Fin m := ⟨(Rv u).val + 1, by
      have : (Rv u).val < (Rv v).val := hR; omega⟩
    have hv_iL : v ∈ B iL := (hmem_B_iff v iL).mpr
      ⟨by change (Lv v).val ≤ (Lv u).val - 1; change (Lv v).val < (Lv u).val at hL; omega,
       by change (Lv u).val - 1 ≤ (Rv v).val
          have : (Lv u).val ≤ (Rv u).val := hLv_le_Rv u
          change (Rv u).val < (Rv v).val at hR; omega⟩
    have hv_iR : v ∈ B iR := (hmem_B_iff v iR).mpr
      ⟨by change (Lv v).val ≤ (Rv u).val + 1
          have : (Lv u).val ≤ (Rv u).val := hLv_le_Rv u
          change (Lv v).val < (Lv u).val at hL; omega,
       by change (Rv u).val + 1 ≤ (Rv v).val; change (Rv u).val < (Rv v).val at hR; omega⟩
    have hv_Lu : v ∈ B (Lv u) := (hmem_B_iff v (Lv u)).mpr
      ⟨le_of_lt hL, le_trans (hLv_le_Rv u) (le_of_lt hR)⟩
    have hu_Lu : u ∈ B (Lv u) := hLv_mem u
    have huv_ne : u ≠ v := fun h ↦ by subst h; exact lt_irrefl _ hL
    have hva_ex : ∃ a ∈ B iL, a ∉ B (Lv u) := by
      by_contra hall; push Not at hall
      have heq := (hJTp.bag_maximal_isClique iL).eq_of_le (hJTp.bag_isClique (Lv u)) hall
      have : iL = Lv u := hJTp.bag_injective heq
      have := congrArg Fin.val this; dsimp [iL] at this; change (Lv v).val < (Lv u).val at hL; omega
    have hvb_ex : ∃ b ∈ B iR, b ∉ B (Rv u) := by
      by_contra hall; push Not at hall
      have heq := (hJTp.bag_maximal_isClique iR).eq_of_le (hJTp.bag_isClique (Rv u)) hall
      have : iR = Rv u := hJTp.bag_injective heq
      have := congrArg Fin.val this; dsimp [iR] at this; omega
    obtain ⟨a, ha_in, ha_out⟩ := hva_ex
    obtain ⟨b, hb_in, hb_out⟩ := hvb_ex
    have hRa_lt : Rv a < Lv u := by
      by_contra hge; push Not at hge
      have hLa : Lv a ≤ iL := ((hmem_B_iff a iL).mp ha_in).1
      have hiL_le : iL ≤ Lv u := Fin.le_def.mpr (by dsimp [iL]; omega)
      exact ha_out ((hmem_B_iff a (Lv u)).mpr ⟨le_trans hLa hiL_le, hge⟩)
    have hLb_gt : Rv u < Lv b := by
      by_contra hle; push Not at hle
      have hRb : iR ≤ Rv b := ((hmem_B_iff b iR).mp hb_in).2
      have hRu_le : Rv u ≤ iR := Fin.le_def.mpr (by dsimp [iR]; omega)
      exact hb_out ((hmem_B_iff b (Rv u)).mpr ⟨hle, le_trans hRu_le hRb⟩)
    have hnau : ¬ G.Adj a u := fun h ↦ by
      obtain ⟨t, hat, hut⟩ := hJTp.isTreeDecomposition.exists_bag_of_adj h
      have h1 := ((hmem_B_iff a t).mp hat).2
      have h2 := ((hmem_B_iff u t).mp hut).1
      exact not_lt_of_ge (le_trans h2 h1) hRa_lt
    have hnbu : ¬ G.Adj b u := fun h ↦ by
      obtain ⟨t, hbt, hut⟩ := hJTp.isTreeDecomposition.exists_bag_of_adj h
      have h1 := ((hmem_B_iff b t).mp hbt).1
      have h2 := ((hmem_B_iff u t).mp hut).2
      exact not_lt_of_ge (le_trans h1 h2) hLb_gt
    have hnab : ¬ G.Adj a b := fun h ↦ by
      obtain ⟨t, hat, hbt⟩ := hJTp.isTreeDecomposition.exists_bag_of_adj h
      have h1 := ((hmem_B_iff a t).mp hat).2
      have h2 := ((hmem_B_iff b t).mp hbt).1
      exact not_lt_of_ge (le_trans h2 h1)
        (lt_of_lt_of_le hRa_lt (le_trans (hLv_le_Rv u) (le_of_lt hLb_gt)))
    have hva : G.Adj v a := hJTp.bag_isClique iL hv_iL ha_in (fun h ↦ ha_out (h ▸ hv_Lu))
    have hvu : G.Adj v u := hJTp.bag_isClique (Lv u) hv_Lu hu_Lu huv_ne.symm
    have hvb : G.Adj v b := hJTp.bag_isClique iR hv_iR hb_in (fun h ↦ by
      have hv_Ru : v ∈ B (Rv u) := (hmem_B_iff v (Rv u)).mpr
        ⟨le_trans (le_of_lt hL) (hLv_le_Rv u), le_of_lt hR⟩
      exact hb_out (h ▸ hv_Ru))
    have hau_ne : a ≠ u := fun h ↦ ha_out (h ▸ hu_Lu)
    have hab_ne : a ≠ b := fun h ↦ by
      subst h
      exact not_lt_of_ge (le_trans (hLv_le_Rv a) (le_of_lt hRa_lt))
        (lt_of_le_of_lt (hLv_le_Rv u) hLb_gt)
    have hub_ne : u ≠ b := fun h ↦ hb_out (h ▸ hRv_mem u)
    exact hClaw.false (clawEmbeddingOf hva hvu hvb hnau hnab (fun h ↦ hnbu h.symm)
      hau_ne hab_ne hub_ne)
  -- Step 4: Sort `V` lexicographically by `(Lv v, Rv v)` to get a Left-Right ordering!
  let leKey : V → V → Bool := fun u v ↦
    decide (Lv u < Lv v ∨ (Lv u = Lv v ∧ Rv u ≤ Rv v))
  let e0 := (Fintype.equivFin V).symm
  let ord := (priorityList e0).mergeSort leKey
  have hperm : ord.Perm (priorityList e0) := List.mergeSort_perm _ _
  have hnd : ord.Nodup := hperm.nodup_iff.mpr (nodup_priorityList e0)
  have hmem : ∀ v : V, v ∈ ord := fun v ↦ hperm.mem_iff.mpr (mem_priorityList e0 v)
  have hlen : ord.length = Fintype.card V := by
    rw [hperm.length_eq, length_priorityList]
  have hpair : ord.Pairwise (fun u v ↦ Lv u ≤ Lv v ∧ Rv u ≤ Rv v) := by
    have hpw := List.pairwise_mergeSort (l := priorityList e0) (le := leKey)
      (trans := fun a b c hab hbc ↦ by
        simp only [leKey, decide_eq_true_eq] at hab hbc ⊢
        rcases hab with h1 | ⟨heq1, h1⟩ <;> rcases hbc with h2 | ⟨heq2, h2⟩
        · exact Or.inl (lt_trans h1 h2)
        · exact Or.inl (heq2 ▸ h1)
        · exact Or.inl (heq1.symm ▸ h2)
        · exact Or.inr ⟨heq1.trans heq2, le_trans h1 h2⟩)
      (total := fun a b ↦ by
        simp only [Bool.or_eq_true_iff, leKey, decide_eq_true_eq]
        rcases lt_trichotomy (Lv a) (Lv b) with h | h | h
        · exact Or.inl (Or.inl h)
        · rcases le_total (Rv a) (Rv b) with hr | hr
          · exact Or.inl (Or.inr ⟨h, hr⟩)
          · exact Or.inr (Or.inr ⟨h.symm, hr⟩)
        · exact Or.inr (Or.inl h))
    exact hpw.imp fun hab ↦ by
      simp only [leKey, decide_eq_true_eq] at hab
      rcases hab with hlt | ⟨heq, hle⟩
      · refine ⟨le_of_lt hlt, ?_⟩
        by_contra hgt; push Not at hgt
        exact hno_nest _ _ ⟨hlt, hgt⟩
      · exact ⟨le_of_eq heq, hle⟩
  let σ := listToEquiv ord hlen hnd hmem
  refine ⟨σ, isLeftRightOrdering_iff.mpr fun i j k hij hjk hik ↦ ?_⟩
  have hli : i.val < ord.length := by rw [hlen]; exact i.isLt
  have hlj : j.val < ord.length := by rw [hlen]; exact j.isLt
  have hlk : k.val < ord.length := by rw [hlen]; exact k.isLt
  have h1 := (List.pairwise_iff_getElem.mp hpair) i.val j.val hli hlj hij
  have h2 := (List.pairwise_iff_getElem.mp hpair) j.val k.val hlj hlk hjk
  change Lv (σ i) ≤ Lv (σ j) ∧ Rv (σ i) ≤ Rv (σ j) at h1
  change Lv (σ j) ≤ Lv (σ k) ∧ Rv (σ j) ≤ Rv (σ k) at h2
  obtain ⟨t, hit, hkt⟩ := hJTp.isTreeDecomposition.exists_bag_of_adj hik
  have hLk_le_Ri : Lv (σ k) ≤ Rv (σ i) :=
    le_trans ((hmem_B_iff (σ k) t).mp hkt).1 ((hmem_B_iff (σ i) t).mp hit).2
  have hLj_le_Rj : Lv (σ j) ≤ Rv (σ j) := hLv_le_Rv (σ j)
  have hLk_le_Rk : Lv (σ k) ≤ Rv (σ k) := hLv_le_Rv (σ k)
  refine ⟨hJTp.bag_isClique (Lv (σ j))
    ((hmem_B_iff (σ i) (Lv (σ j))).mpr ⟨h1.1, le_trans h2.1 hLk_le_Ri⟩)
    ((hmem_B_iff (σ j) (Lv (σ j))).mpr ⟨le_rfl, hLj_le_Rj⟩)
    (σ.injective.ne (ne_of_lt hij)),
    hJTp.bag_isClique (Lv (σ k))
    ((hmem_B_iff (σ j) (Lv (σ k))).mpr ⟨h2.1, le_trans hLk_le_Ri h1.2⟩)
    ((hmem_B_iff (σ k) (Lv (σ k))).mpr ⟨le_rfl, hLk_le_Rk⟩)
    (σ.injective.ne (ne_of_lt hjk))⟩

/-- Disconnected extension: every finite chordal `(K_{1,3}, 3-sun, net)`-free graph admits a
Left-Right ordering (by concatenating Left-Right orderings of its connected components). -/
theorem exists_isLeftRightOrdering_of_chordal_forbidden_free [Fintype V] {G : SimpleGraph V}
    (hchord : G.IsChordal) (hClaw : IsEmpty (clawGraph3 ↪g G))
    (hSun : IsEmpty (threeSunGraph ↪g G)) (hNet : IsEmpty (netGraph ↪g G)) :
    ∃ σ : Fin (Fintype.card V) ≃ V, IsLeftRightOrdering G σ := by
  classical
  -- Induct on `Fintype.card V` by splitting off one connected component!
  have hstrong : ∀ (n : ℕ) {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → H.IsChordal → IsEmpty (clawGraph3 ↪g H) →
      IsEmpty (threeSunGraph ↪g H) → IsEmpty (netGraph ↪g H) →
      ∃ σ : Fin (Fintype.card W) ≃ W, IsLeftRightOrdering H σ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W _ H hcard hch hC hS hN
      by_cases hemp : IsEmpty W
      · refine ⟨(Fintype.equivFin W).symm, isLeftRightOrdering_iff.mpr fun i _ _ _ ↦ ?_⟩
        exact (hemp.false ((Fintype.equivFin W).symm i)).elim
      · rw [not_isEmpty_iff] at hemp
        obtain ⟨v0⟩ := hemp
        have : Nonempty W := ⟨v0⟩
        let C : Set W := {w : W | H.Reachable v0 w}
        by_cases hall : C = Set.univ
        · have hconn : H.Connected := ⟨fun a b ↦ by
            have ha : H.Reachable v0 a := by change a ∈ C; rw [hall]; trivial
            have hb : H.Reachable v0 b := by change b ∈ C; rw [hall]; trivial
            exact ha.symm.trans hb⟩
          exact exists_isLeftRightOrdering_of_connected_chordal_forbidden_free hconn hch hC hS hN
        · have hv0C : v0 ∈ C := Reachable.rfl
          have hC_conn : (H.induce C).Connected := by
            refine (SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨v0, hv0C⟩⟩⟩
            have hlift : ∀ {x : W} (p : H.Walk v0 x),
                (H.induce C).Reachable ⟨v0, hv0C⟩ ⟨x, ⟨p⟩⟩ := by
              intro x p
              have hrec : ∀ {y z : W} (q : H.Walk y z) (hy : H.Reachable v0 y),
                  (H.induce C).Reachable ⟨y, hy⟩ ⟨z, hy.trans ⟨q⟩⟩ := by
                intro y z q
                induction q with
                | nil => intro _; exact Reachable.rfl
                | @cons a b c hab r ihr =>
                  intro ha
                  have hb : H.Reachable v0 b := ha.trans hab.reachable
                  have hstep : (H.induce C).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
                  exact hstep.reachable.trans (ihr hb)
              exact hrec p Reachable.rfl
            obtain ⟨pa⟩ := a.2
            obtain ⟨pb⟩ := b.2
            exact (hlift pa).symm.trans (hlift pb)
          have hC_emb : H.induce C ↪g H := SimpleGraph.Embedding.induce C
          have hCc_emb : H.induce Cᶜ ↪g H := SimpleGraph.Embedding.induce Cᶜ
          have hcardC_pos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨⟨v0, hv0C⟩⟩
          have hCc_ne : Nonempty (Cᶜ : Set W) := by
            by_contra h
            rw [not_nonempty_iff] at h
            apply hall; ext w; simp only [Set.mem_univ, iff_true]
            by_contra hwc; exact h.false ⟨w, hwc⟩
          have hcardCc_pos : 0 < Fintype.card (Cᶜ : Set W) := Fintype.card_pos_iff.mpr hCc_ne
          have hsum : Fintype.card C + Fintype.card (Cᶜ : Set W) = Fintype.card W := by
            simpa [Fintype.card_coe] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
              (p := fun w : W ↦ w ∈ C)
          obtain ⟨σ1, hσ1⟩ := exists_isLeftRightOrdering_of_connected_chordal_forbidden_free hC_conn
            (hch.induce C) ⟨fun f ↦ hC.false (hC_emb.comp f)⟩
            ⟨fun f ↦ hS.false (hC_emb.comp f)⟩ ⟨fun f ↦ hN.false (hC_emb.comp f)⟩
          obtain ⟨σ2, hσ2⟩ := ih (Fintype.card (Cᶜ : Set W)) (by omega) (H.induce Cᶜ) rfl
            (hch.induce Cᶜ) ⟨fun f ↦ hC.false (hCc_emb.comp f)⟩
            ⟨fun f ↦ hS.false (hCc_emb.comp f)⟩ ⟨fun f ↦ hN.false (hCc_emb.comp f)⟩
          -- Concatenate `σ1` on `C` and `σ2` on `Cᶜ`!
          let eSplit : W ≃ C ⊕ (Cᶜ : Set W) := (Equiv.Set.sumCompl C).symm
          let eFin : Fin (Fintype.card W) ≃ Fin (Fintype.card C) ⊕ Fin (Fintype.card (Cᶜ : Set W))
            :=
            (finCongr hsum.symm).trans finSumFinEquiv.symm
          let σ : Fin (Fintype.card W) ≃ W :=
            eFin.trans ((Equiv.sumCongr σ1 σ2).trans eSplit.symm)
          have hno_cross : ∀ (a : C) (b : (Cᶜ : Set W)), ¬ H.Adj a.1 b.1 := fun a b hab ↦
            b.2 (a.2.trans hab.reachable)
          refine ⟨σ, isLeftRightOrdering_iff.mpr fun i j k hij hjk hik ↦ ?_⟩
          have hval : ∀ x : Fin (Fintype.card W),
              (∃ a : Fin (Fintype.card C), x.val = a.val ∧ σ x = (σ1 a).1) ∨
              (∃ b : Fin (Fintype.card (Cᶜ : Set W)), x.val = Fintype.card C + b.val ∧
                σ x = (σ2 b).1) := fun x ↦ by
            have hxlt : x.val < Fintype.card W := x.isLt
            by_cases hx : x.val < Fintype.card C
            · left; refine ⟨⟨x.val, hx⟩, rfl, ?_⟩
              have h1 : eFin x = Sum.inl ⟨x.val, hx⟩ := by
                apply finSumFinEquiv.injective
                apply Fin.ext
                simp only [eFin, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply,
                  Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd]
              simp only [σ, Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inl,
                eSplit, Equiv.symm_symm, Equiv.Set.sumCompl_apply_inl]
            · right
              have hb_lt : x.val - Fintype.card C < Fintype.card (Cᶜ : Set W) := by omega
              refine ⟨⟨x.val - Fintype.card C, hb_lt⟩, by dsimp; omega, ?_⟩
              have h1 : eFin x = Sum.inr ⟨x.val - Fintype.card C, hb_lt⟩ := by
                apply finSumFinEquiv.injective
                apply Fin.ext
                simp only [eFin, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply,
                  Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd]
                omega
              simp only [σ, Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inr,
                eSplit, Equiv.symm_symm, Equiv.Set.sumCompl_apply_inr]
          rcases hval i with ⟨ai, hai, hσi⟩ | ⟨bi, hbi, hσi⟩ <;>
            rcases hval k with ⟨ak, hak, hσk⟩ | ⟨bk, hbk, hσk⟩
          · rcases hval j with ⟨aj, haj, hσj⟩ | ⟨bj, hbj, _⟩
            · rw [hσi, hσk] at hik
              rw [hσi, hσj, hσk]
              exact isLeftRightOrdering_iff.mp hσ1
                (show ai < aj by change ai.val < aj.val; omega)
                (show aj < ak by change aj.val < ak.val; omega) hik
            · omega
          · rw [hσi, hσk] at hik
            exact (hno_cross (σ1 ai) (σ2 bk) hik).elim
          · omega
          · rcases hval j with ⟨aj, haj, _⟩ | ⟨bj, hbj, hσj⟩
            · omega
            · rw [hσi, hσk] at hik
              rw [hσi, hσj, hσk]
              exact isLeftRightOrdering_iff.mp hσ2
                (show bi < bj by change bi.val < bj.val; omega)
                (show bj < bk by change bj.val < bk.val; omega) hik
  exact hstrong (Fintype.card V) G rfl hchord hClaw hSun hNet

/-- **Theorem `\ref{basic}`** (`main.tex:674-687`, Roberts 1969, Wegner 1967, Fishburn 1985):
for any finite simple graph `G`, the five characterizations of proper/unit interval graphs are
equivalent:
1. `IsProperIntervalGraph G`
2. `IsUnitIntervalGraph G`
3. `IsIndifferenceGraph G`
4. `IsIntervalGraph G ∧ IsEmpty (clawGraph3 ↪g G)`
5. `G.IsChordal ∧ IsEmpty (clawGraph3 ↪g G) ∧ IsEmpty (threeSunGraph ↪g G) ∧`
   `IsEmpty (netGraph ↪g G)`
-/
theorem tfae_isUnitIntervalGraph [Finite V] (G : SimpleGraph V) :
    [IsProperIntervalGraph G,
     IsUnitIntervalGraph G,
     IsIndifferenceGraph G,
     IsIntervalGraph G ∧ IsEmpty (clawGraph3 ↪g G),
     G.IsChordal ∧ IsEmpty (clawGraph3 ↪g G) ∧ IsEmpty (threeSunGraph ↪g G) ∧
       IsEmpty (netGraph ↪g G)].TFAE := by
  let _ : Fintype V := Fintype.ofFinite V
  tfae_have 1 → 4 := IsProperIntervalGraph.isInterval_and_clawFree
  tfae_have 4 → 5 := fun ⟨h1, h2⟩ ↦ h1.chordal_and_forbidden_free h2
  tfae_have 5 → 2 := fun ⟨h1, h2, h3, h4⟩ ↦ by
    obtain ⟨σ, hσ⟩ := exists_isLeftRightOrdering_of_chordal_forbidden_free h1 h2 h3 h4
    exact isUnitIntervalGraph_iff_isIndifferenceGraph.mpr
      (let ⟨p, hp, _⟩ := isIntervalOrdering_iff.mp hσ.isIntervalOrdering
       isIndifferenceGraph_iff.mpr ⟨p, hp⟩)
  tfae_have 2 → 3 := isUnitIntervalGraph_iff_isIndifferenceGraph.mp
  tfae_have 3 → 2 := isUnitIntervalGraph_iff_isIndifferenceGraph.mpr
  tfae_have 2 → 1 := IsUnitIntervalGraph.isProperIntervalGraph
  tfae_finish

/-- Remark (`main.tex:735`): the complement of every finite bipartite chain graph is a unit
(equivalently proper) interval graph. -/
theorem isUnitIntervalGraph_compl_of_isBipartiteChain [Finite V] {G : SimpleGraph V}
    (h : IsBipartiteChain G) :
    IsUnitIntervalGraph Gᶜ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨A, B, hnest⟩ := (isBipartiteChain_iff_exists_isNestedBipartition G).mp h
  obtain ⟨_, hcov, hIA, hIB, _⟩ := isNestedBipartition_iff.mp hnest
  have hno_indep3 : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
      ¬ (¬ Gᶜ.Adj x y ∧ ¬ Gᶜ.Adj x z ∧ ¬ Gᶜ.Adj y z) := by
    intro x y z hxy hxz hyz ⟨hnxy, hnxz, hnyz⟩
    rcases Set.eq_univ_iff_forall.mp hcov x with hx | hx <;>
      rcases Set.eq_univ_iff_forall.mp hcov y with hy | hy <;>
      rcases Set.eq_univ_iff_forall.mp hcov z with hz | hz
    · exact hnxy ⟨hxy, hIA hx hy hxy⟩
    · exact hnxy ⟨hxy, hIA hx hy hxy⟩
    · exact hnxz ⟨hxz, hIA hx hz hxz⟩
    · exact hnyz ⟨hyz, hIB hy hz hyz⟩
    · exact hnyz ⟨hyz, hIA hy hz hyz⟩
    · exact hnxz ⟨hxz, hIB hx hz hxz⟩
    · exact hnxy ⟨hxy, hIB hx hy hxy⟩
    · exact hnxy ⟨hxy, hIB hx hy hxy⟩
  have hClaw : IsEmpty (clawGraph3 ↪g Gᶜ) := ⟨fun f ↦
    hno_indep3 (f (some 0)) (f (some 1)) (f (some 2))
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      ⟨fun e ↦ (by decide : ¬ clawGraph3.Adj (some 0) (some 1)) (f.map_adj_iff.mp e),
       fun e ↦ (by decide : ¬ clawGraph3.Adj (some 0) (some 2)) (f.map_adj_iff.mp e),
       fun e ↦ (by decide : ¬ clawGraph3.Adj (some 1) (some 2)) (f.map_adj_iff.mp e)⟩⟩
  have hSun : IsEmpty (threeSunGraph ↪g Gᶜ) := ⟨fun f ↦
    hno_indep3 (f 0) (f 2) (f 5)
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      ⟨fun e ↦ (by decide : ¬ threeSunGraph.Adj 0 2) (f.map_adj_iff.mp e),
       fun e ↦ (by decide : ¬ threeSunGraph.Adj 0 5) (f.map_adj_iff.mp e),
       fun e ↦ (by decide : ¬ threeSunGraph.Adj 2 5) (f.map_adj_iff.mp e)⟩⟩
  have hNet : IsEmpty (netGraph ↪g Gᶜ) := ⟨fun f ↦
    hno_indep3 (f 0) (f 4) (f 5)
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      ⟨fun e ↦ (by decide : ¬ netGraph.Adj 0 4) (f.map_adj_iff.mp e),
       fun e ↦ (by decide : ¬ netGraph.Adj 0 5) (f.map_adj_iff.mp e),
       fun e ↦ (by decide : ¬ netGraph.Adj 4 5) (f.map_adj_iff.mp e)⟩⟩
  obtain ⟨π, hπ⟩ := exists_isNonDecreasingDegree Gᶜ
  have hpeo : Gᶜ.IsPerfectElimination (bfsEquiv Gᶜ π) :=
    isPerfectElimination_compl_of_minBFS_compl G h (isMinBFSOrdering_iff.mpr ⟨π, hπ, rfl⟩)
  have hch : Gᶜ.IsChordal := SimpleGraph.isChordal_iff_exists_isPerfectElimination.mpr ⟨_, hpeo⟩
  have h52 := (tfae_isUnitIntervalGraph Gᶜ).out 5 2
  exact h52.mp ⟨hch, hClaw, hSun, hNet⟩

end JunctionTreeAndTheoremBasic

section TheoremCaracOrdresAndAnchors

variable {V : Type*}

/-- None of `K_{1,3}`, `3-Sun`, or `Net` admits a bisimplicial elimination ordering
(`main.tex:789`). -/
theorem not_exists_bisimplicial_clawGraph3 :
    ¬ ∃ σ : Fin (Fintype.card (Option (Fin 3))) ≃ Option (Fin 3),
      IsBisimplicialEliminationOrdering clawGraph3 σ := by
  rintro ⟨σ, hbi⟩
  have hind := isIndifferenceOrdering_iff.mp
    (isIndifferenceOrdering_iff_isBisimplicialEliminationOrdering.mpr hbi)
  have h01 := hind (a := some 0) (b := none) (c := some 1)
    (by decide) (by decide) (by decide) (by decide)
  have h02 := hind (a := some 0) (b := none) (c := some 2)
    (by decide) (by decide) (by decide) (by decide)
  have h12 := hind (a := some 1) (b := none) (c := some 2)
    (by decide) (by decide) (by decide) (by decide)
  rcases h01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h02 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases h12 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    first | exact lt_irrefl _ (lt_trans h1 h4) | exact lt_irrefl _ (lt_trans h3 h2) |
      exact lt_irrefl _ (lt_trans h5 h2) | exact lt_irrefl _ (lt_trans h6 h1) |
      exact lt_irrefl _ (lt_trans h5 h4) | exact lt_irrefl _ (lt_trans h6 h3)

theorem not_exists_bisimplicial_threeSunGraph :
    ¬ ∃ σ : Fin (Fintype.card (Fin 6)) ≃ Fin 6,
      IsBisimplicialEliminationOrdering threeSunGraph σ := by
  rintro ⟨σ, hbi⟩
  have hind := isIndifferenceOrdering_iff.mp
    (isIndifferenceOrdering_iff_isBisimplicialEliminationOrdering.mpr hbi)
  have h104 := hind (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide) (by decide)
  have h304 := hind (a := 0) (b := 3) (c := 4) (by decide) (by decide) (by decide) (by decide)
  have h123 := hind (a := 2) (b := 1) (c := 3) (by decide) (by decide) (by decide) (by decide)
  have h423 := hind (a := 2) (b := 4) (c := 3) (by decide) (by decide) (by decide) (by decide)
  have h351 := hind (a := 5) (b := 3) (c := 1) (by decide) (by decide) (by decide) (by decide)
  have h451 := hind (a := 5) (b := 4) (c := 1) (by decide) (by decide) (by decide) (by decide)
  have h13 : σ.symm 1 ≠ σ.symm 3 := σ.symm.injective.ne (by decide)
  have h14 : σ.symm 1 ≠ σ.symm 4 := σ.symm.injective.ne (by decide)
  have h34 : σ.symm 3 ≠ σ.symm 4 := σ.symm.injective.ne (by decide)
  rcases lt_or_gt_of_ne h13 with a1 | a1 <;>
    rcases lt_or_gt_of_ne h14 with a2 | a2 <;>
    rcases lt_or_gt_of_ne h34 with a3 | a3 <;>
    rcases h104 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rcases h304 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
    rcases h123 with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> rcases h423 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    rcases h351 with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> rcases h451 with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
    omega

theorem not_exists_bisimplicial_netGraph :
    ¬ ∃ σ : Fin (Fintype.card (Fin 6)) ≃ Fin 6,
      IsBisimplicialEliminationOrdering netGraph σ := by
  rintro ⟨σ, hbi⟩
  have hind := isIndifferenceOrdering_iff.mp
    (isIndifferenceOrdering_iff_isBisimplicialEliminationOrdering.mpr hbi)
  have h012 := hind (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) (by decide)
  have h013 := hind (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide) (by decide)
  have h421 := hind (a := 4) (b := 2) (c := 1) (by decide) (by decide) (by decide) (by decide)
  have h423 := hind (a := 4) (b := 2) (c := 3) (by decide) (by decide) (by decide) (by decide)
  have h531 := hind (a := 5) (b := 3) (c := 1) (by decide) (by decide) (by decide) (by decide)
  have h532 := hind (a := 5) (b := 3) (c := 2) (by decide) (by decide) (by decide) (by decide)
  rcases h012 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h013 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rcases h421 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases h423 with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
    rcases h531 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h532 with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
    omega

/-- Restriction of a bisimplicial elimination ordering along an induced embedding `f : H ↪g G`. -/
theorem IsBisimplicialEliminationOrdering.of_embedding {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : H ↪g G)
    {σ : Fin (Fintype.card V) ≃ V} (h : IsBisimplicialEliminationOrdering G σ) :
    ∃ τ : Fin (Fintype.card W) ≃ W, IsBisimplicialEliminationOrdering H τ := by
  classical
  have hind := isIndifferenceOrdering_iff.mp
    (isIndifferenceOrdering_iff_isBisimplicialEliminationOrdering.mpr h)
  let e0 := (Fintype.equivFin W).symm
  let L := (priorityList e0).mergeSort (fun u v ↦ decide (σ.symm (f u) ≤ σ.symm (f v)))
  have hperm : L.Perm (priorityList e0) := List.mergeSort_perm _ _
  have hnd : L.Nodup := hperm.nodup_iff.mpr (nodup_priorityList e0)
  have hmem : ∀ w : W, w ∈ L := fun w ↦ hperm.mem_iff.mpr (mem_priorityList e0 w)
  have hlen : L.length = Fintype.card W := by
    rw [hperm.length_eq, length_priorityList]
  have hpair : L.Pairwise (fun u v ↦ σ.symm (f u) < σ.symm (f v)) := by
    have hpw := List.pairwise_mergeSort (l := priorityList e0)
      (le := fun u v ↦ decide (σ.symm (f u) ≤ σ.symm (f v)))
      (trans := fun a b c hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (total := fun a b ↦ by
        simp only [Bool.or_eq_true_iff, decide_eq_true_eq]; exact le_total _ _)
    exact (List.pairwise_and_iff.mpr ⟨hpw, List.nodup_iff_pairwise_ne.mp hnd⟩).imp fun ⟨hle, hne⟩ ↦
      lt_of_le_of_ne (by simpa using hle) (σ.symm.injective.ne (f.injective.ne hne))
  let τ := listToEquiv L hlen hnd hmem
  have hlt_iff : ∀ u v : W, τ.symm u < τ.symm v ↔ σ.symm (f u) < σ.symm (f v) := fun u v ↦ by
    have hlu : (τ.symm u).val < L.length := by rw [hlen]; exact (τ.symm u).isLt
    have hlv : (τ.symm v).val < L.length := by rw [hlen]; exact (τ.symm v).isLt
    have hu : L[(τ.symm u).val]'hlu = u := by
      change τ (τ.symm u) = u; exact τ.apply_symm_apply u
    have hv : L[(τ.symm v).val]'hlv = v := by
      change τ (τ.symm v) = v; exact τ.apply_symm_apply v
    constructor
    · intro hlt
      have h1 := (List.pairwise_iff_getElem.mp hpair) (τ.symm u).val (τ.symm v).val hlu hlv hlt
      rwa [hu, hv] at h1
    · intro hlt
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have : u = v := τ.symm.injective heq.symm
        subst this; exact lt_irrefl _ hlt
      · have h1 := (List.pairwise_iff_getElem.mp hpair) (τ.symm v).val (τ.symm u).val hlv hlu hgt
        rw [hu, hv] at h1
        exact lt_asymm hlt h1
  refine ⟨τ, isIndifferenceOrdering_iff_isBisimplicialEliminationOrdering.mp
    (isIndifferenceOrdering_iff.mpr fun a b c hab hbc hnac hac ↦ ?_)⟩
  rcases hind (f.map_adj_iff.mpr hab) (f.map_adj_iff.mpr hbc)
    (fun h ↦ hnac (f.map_adj_iff.mp h)) (f.injective.ne hac) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨(hlt_iff a b).mpr h1, (hlt_iff b c).mpr h2⟩
  · exact Or.inr ⟨(hlt_iff c b).mpr h1, (hlt_iff b a).mpr h2⟩

/-- **Theorem `\ref{caracordres}`** (`main.tex:759-791`, Looges–Olariu 1993, Habib–Limouzy 2009):
for any finite simple graph `G`, the following five conditions are equivalent:
0. `IsUnitIntervalGraph G`
1. `∃ σ, IsConsecutiveNeighborhoodOrdering G σ`
2. `∃ σ, IsLeftRightOrdering G σ`
3. `∃ σ, IsIndifferenceOrdering G σ`
4. `∃ σ, IsBisimplicialEliminationOrdering G σ` -/
theorem tfae_uig_orderings [Fintype V] (G : SimpleGraph V) :
    [IsUnitIntervalGraph G,
     ∃ σ : Fin (Fintype.card V) ≃ V, IsConsecutiveNeighborhoodOrdering G σ,
     ∃ σ : Fin (Fintype.card V) ≃ V, IsLeftRightOrdering G σ,
     ∃ σ : Fin (Fintype.card V) ≃ V, IsIndifferenceOrdering G σ,
     ∃ σ : Fin (Fintype.card V) ≃ V, IsBisimplicialEliminationOrdering G σ].TFAE := by
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨σ, hσ⟩ := h.exists_isIntervalOrdering
    exact ⟨σ, isConsecutiveNeighborhoodOrdering_iff_isLeftRightOrdering.mpr hσ.isLeftRightOrdering⟩
  tfae_have 2 → 3 := fun ⟨σ, hσ⟩ ↦
    ⟨σ, isConsecutiveNeighborhoodOrdering_iff_isLeftRightOrdering.mp hσ⟩
  tfae_have 3 → 4 := fun ⟨σ, hσ⟩ ↦ by
    have ⟨h1, h2, _⟩ := isLeftRightOrdering_iff_patterns.mp hσ
    exact ⟨σ, isIndifferenceOrdering_iff_isBisimplicialEliminationOrdering.mpr
      (isBisimplicialEliminationOrdering_iff_patterns.mpr ⟨h1, h2⟩)⟩
  tfae_have 4 → 5 := fun ⟨σ, hσ⟩ ↦
    ⟨σ, isIndifferenceOrdering_iff_isBisimplicialEliminationOrdering.mp hσ⟩
  tfae_have 5 → 1 := fun ⟨σ, hσ⟩ ↦ by
    have hpeo : G.IsPerfectElimination σ :=
      isSimplicialEliminationOrdering_mirror_iff_isPerfectElimination.mp
        (isBisimplicialEliminationOrdering_iff.mp hσ).2
    have hch : G.IsChordal := SimpleGraph.isChordal_iff_exists_isPerfectElimination.mpr ⟨σ, hpeo⟩
    have hC : IsEmpty (clawGraph3 ↪g G) :=
      ⟨fun f ↦ not_exists_bisimplicial_clawGraph3 (hσ.of_embedding f)⟩
    have hS : IsEmpty (threeSunGraph ↪g G) :=
      ⟨fun f ↦ not_exists_bisimplicial_threeSunGraph (hσ.of_embedding f)⟩
    have hN : IsEmpty (netGraph ↪g G) :=
      ⟨fun f ↦ not_exists_bisimplicial_netGraph (hσ.of_embedding f)⟩
    have h52 := (tfae_isUnitIntervalGraph G).out 5 2
    exact h52.mp ⟨hch, hC, hS, hN⟩
  tfae_finish

/-- Non-example (`main.tex:829-831`): on the 3-vertex graph `{g, h, i}` with single edge `gi` and
isolated vertex `h`, the identity ordering `(g, h, i)` is a Bisimplicial Elimination Ordering
(equivalently Indifference Ordering) but NOT a Left-Right ordering. -/
theorem witness_bisimplicial_not_leftRight :
    ∃ (G : SimpleGraph (Fin 3)) (σ : Fin 3 ≃ Fin 3),
      IsBisimplicialEliminationOrdering G σ ∧ ¬ IsLeftRightOrdering G σ := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩ }
  refine ⟨G, Equiv.refl _, ?_, ?_⟩
  · rw [isBisimplicialEliminationOrdering_iff_patterns, avoidsChordalPattern_iff,
      avoidsCoChordalPattern_iff]
    constructor <;> intro i j k hij hjk hik h2 <;>
      (fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [G])
  · intro hLR
    have := (isLeftRightOrdering_iff.mp hLR (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      (Or.inl ⟨rfl, rfl⟩)).1
    simp [G] at this

/-- Key closed-neighborhood inclusion for any vertex `r` in the last BFS layer from `s` on a
connected UIG: for some rightmost anchor `w` in the same last layer, `N[w] ⊆ N[r]`. -/
private lemma exists_last_layer_anchor_closedNbr_subset [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (hUIG : IsUnitIntervalGraph G) (s r : V)
    (hlast : ∀ v : V, G.dist s v ≤ G.dist s r) :
    ∃ w : V, IsAnchor G w ∧ G.dist s w = G.dist s r ∧
      (∀ z : V, (z = w ∨ G.Adj w z) → (z = r ∨ G.Adj r z)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨p0, hp0⟩ :=
    isIndifferenceGraph_iff.mp (isUnitIntervalGraph_iff_isIndifferenceGraph.mp hUIG)
  -- Mirror `p0` if `p0 r < p0 s` so that `p s ≤ p r`!
  let p : V → ℝ := if p0 s ≤ p0 r then p0 else fun v ↦ -p0 v
  have hp : ∀ u v : V, u ≠ v → (G.Adj u v ↔ |p u - p v| ≤ 1) := by
    intro u v huv
    dsimp only [p]
    split_ifs
    · exact hp0 u v huv
    · rw [hp0 u v huv, show -p0 u - -p0 v = -(p0 u - p0 v) by linarith, abs_neg]
  have hsr : p s ≤ p r := by
    dsimp only [p]
    split_ifs with h
    · exact h
    · linarith
  have hV_ne : (Finset.univ : Finset V).Nonempty := ⟨s, Finset.mem_univ s⟩
  obtain ⟨w, -, hw_max⟩ := Finset.exists_max_image (Finset.univ : Finset V) p hV_ne
  have hw_anc : IsAnchor G w := isAnchor_iff.mpr
    ⟨fun v ↦ -p v, fun u v huv ↦ by
      rw [hp u v huv, show -p u - -p v = -(p u - p v) by linarith, abs_neg],
      fun v ↦ by linarith [hw_max v (Finset.mem_univ v)]⟩
  have hrw : p r ≤ p w := hw_max r (Finset.mem_univ r)
  -- Case 1: `p r = p w` (then `r` itself maximizes `p`, so `w := r`!).
  by_cases hprw : p r = p w
  · refine ⟨r, isAnchor_iff.mpr ⟨fun v ↦ -p v, fun u v huv ↦ ?_,
      fun v ↦ by linarith [hw_max v (Finset.mem_univ v)]⟩, rfl, fun _ h ↦ h⟩
    rw [hp u v huv, show -p u - -p v = -(p u - p v) by linarith, abs_neg]
  -- Case 2: `p r < p w`!
  have hprw_lt : p r < p w := lt_of_le_of_ne hrw hprw
  -- Subcase 2a: `p s = p r`. Then either `s = r` (so `G` has 1 vertex, impossible since `p r < p
  -- w`)
  -- or `s ~ r` (`dist s r = 1`, so `s` is universal, hence `r` is universal too!).
  by_cases hpsr : p s = p r
  · have hsr_ne : s ≠ r := by
      intro heq; subst heq
      have h0 : G.dist s w = 0 := Nat.le_zero.mp (by simpa using hlast w)
      have hsw : s = w := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
        (not_not.mpr (hconn s w))
      exact hprw (hsw ▸ rfl)
    have hsr_adj : G.Adj s r := (hp s r hsr_ne).mpr (by rw [hpsr, sub_self, abs_zero]; norm_num)
    have hdist_r : G.dist s r = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hsr_adj
    have hsw_ne : s ≠ w := fun h ↦ hprw (h ▸ hpsr.symm)
    have hdist_w : G.dist s w = 1 :=
      le_antisymm (hdist_r ▸ hlast w) (SimpleGraph.Reachable.pos_dist_of_ne (hconn s w) hsw_ne)
    refine ⟨w, hw_anc, hdist_w.trans hdist_r.symm, fun z _ ↦ ?_⟩
    by_cases hzr : z = r
    · exact Or.inl hzr
    · right
      by_cases hzs : z = s
      · exact hzs ▸ hsr_adj.symm
      · have hdist_z : G.dist s z = 1 :=
          le_antisymm (hdist_r ▸ hlast z)
            (SimpleGraph.Reachable.pos_dist_of_ne (hconn s z) (Ne.symm hzs))
        have hsz : G.Adj s z := SimpleGraph.dist_eq_one_iff_adj.mp hdist_z
        have h1 : |p s - p z| ≤ 1 := (hp s z (Ne.symm hzs)).mp hsz
        rw [hpsr] at h1
        exact (hp r z (Ne.symm hzr)).mpr h1
  -- Subcase 2b: `p s < p r < p w`! Take a shortest walk from `s` to `w`.
  have hpsr_lt : p s < p r := lt_of_le_of_ne hsr hpsr
  obtain ⟨q, hq_len⟩ := (hconn s w).exists_walk_length_eq_dist
  -- Find the first index `t` along `q` with `p r ≤ p (q.getVert t)`!
  let S : Finset ℕ := (Finset.range (q.length + 1)).filter (fun t ↦ p r ≤ p (q.getVert t))
  have hS_ne : S.Nonempty := ⟨q.length, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by rw [Walk.getVert_length]; exact hrw⟩⟩
  let t := S.min' hS_ne
  have ht_mem := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
  have ht_le : t ≤ q.length := by have := Finset.mem_range.mp ht_mem.1; omega
  have ht_ge : p r ≤ p (q.getVert t) := ht_mem.2
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, Walk.getVert_zero] at ht_ge
    linarith
  have ht_prev_lt : p (q.getVert (t - 1)) < p r := by
    by_contra hge; push Not at hge
    have hmem : t - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
    have := Finset.min'_le S (t - 1) hmem
    omega
  have hadj_t : G.Adj (q.getVert (t - 1)) (q.getVert t) := by
    have h := q.adj_getVert_succ (i := t - 1) (by omega)
    rwa [show t - 1 + 1 = t by omega] at h
  have hdiff_t : |p (q.getVert (t - 1)) - p (q.getVert t)| ≤ 1 :=
    (hp _ _ hadj_t.ne).mp hadj_t
  rw [abs_le] at hdiff_t
  have hprev_adj_r : G.Adj (q.getVert (t - 1)) r := by
    refine (hp _ _ (fun h ↦ by rw [h] at ht_prev_lt; linarith)).mpr ?_
    rw [abs_le]; constructor <;> linarith
  have hdist_prev : G.dist s (q.getVert (t - 1)) ≤ t - 1 := by
    have hget_dist : ∀ k, G.dist s (q.getVert k) ≤ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        by_cases hk : k < q.length
        · exact (hconn.dist_triangle (v := q.getVert k)).trans
            (by have := SimpleGraph.dist_eq_one_iff_adj.mpr (q.adj_getVert_succ hk); omega)
        · rw [Walk.getVert_of_length_le q (by omega : q.length ≤ k + 1)]
          exact (hq_len ▸ SimpleGraph.dist_le q).trans (by omega)
    exact hget_dist (t - 1)
  have hdist_r_le : G.dist s r ≤ t := by
    have htri := hconn.dist_triangle (u := s) (v := q.getVert (t - 1)) (w := r)
    have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hprev_adj_r
    omega
  have hdist_w_le : G.dist s w ≤ G.dist s r := hlast w
  have ht_eq : t = q.length := by omega
  have hdist_eq : G.dist s w = G.dist s r := by omega
  -- Since `t = q.length`, `q.getVert t = w`, so `p w - p r < p w - p (q.getVert (t - 1)) ≤ 1`!
  have hqt_w : q.getVert t = w := by rw [ht_eq, Walk.getVert_length]
  rw [hqt_w] at hdiff_t
  refine ⟨w, hw_anc, hdist_eq, fun z hz ↦ ?_⟩
  by_cases hzr : z = r
  · exact Or.inl hzr
  · right
    rcases hz with rfl | hwz
    · exact (hp r z (Ne.symm hzr)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
    · have h1 : |p w - p z| ≤ 1 := (hp w z hwz.ne).mp hwz
      have h2 : p z ≤ p w := hw_max z (Finset.mem_univ z)
      rw [abs_le] at h1
      exact (hp r z (Ne.symm hzr)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- If `w` is an anchor of `G`, `N[w] ⊆ N[r]`, and `deg(r) ≤ deg(w)`, then `r` and `w` are equal
or true twins, so `r` is also an anchor of `G`. -/
private lemma isAnchor_of_closedNbr_subset_of_degree_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w r : V} (hw_anc : IsAnchor G w)
    (hsub : ∀ z : V, (z = w ∨ G.Adj w z) → (z = r ∨ G.Adj r z))
    (hdeg_le : G.degree r ≤ G.degree w) :
    IsAnchor G r := by
  classical
  by_cases hrw : r = w
  · exact hrw ▸ hw_anc
  · have hwr_adj : G.Adj w r := (hsub w (Or.inl rfl)).resolve_left (Ne.symm hrw) |>.symm
    have hsub_fin : insert w (G.neighborFinset w) ⊆ insert r (G.neighborFinset r) := by
      intro z hz
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hz ⊢
      exact hsub z hz
    have hcard_eq : (insert w (G.neighborFinset w)).card =
      (insert r (G.neighborFinset r)).card := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]
      have hcard_le := Finset.card_le_card hsub_fin
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hcard_le
      omega
    have heq_closed : insert w (G.neighborFinset w) = insert r (G.neighborFinset r) :=
      Finset.eq_of_subset_of_card_le hsub_fin (le_of_eq hcard_eq.symm)
    obtain ⟨p, hp, hmin_p⟩ := isAnchor_iff.mp hw_anc
    let p' : V → ℝ := fun v ↦ p (Equiv.swap w r v)
    refine isAnchor_iff.mpr ⟨p', fun u v huv ↦ ?_, fun v ↦ ?_⟩
    · have hsw_adj : ∀ a b : V, G.Adj a b ↔ G.Adj (Equiv.swap w r a) (Equiv.swap w r b) := by
        intro a b
        have htwin : ∀ z : V, z ≠ w → z ≠ r → (G.Adj w z ↔ G.Adj r z) := fun z hzw hzr ↦ by
          have hmem : z ∈ insert w (G.neighborFinset w) ↔ z ∈ insert r (G.neighborFinset r) := by
            rw [heq_closed]
          simpa [hzw, hzr] using hmem
        by_cases haw : a = w
        · rw [haw, Equiv.swap_apply_left]
          by_cases hbw : b = w
          · rw [hbw, Equiv.swap_apply_left]; simp
          · by_cases hbr : b = r
            · rw [hbr, Equiv.swap_apply_right]
              exact ⟨fun _ ↦ hwr_adj.symm, fun _ ↦ hwr_adj⟩
            · rw [Equiv.swap_apply_of_ne_of_ne hbw hbr]; exact htwin b hbw hbr
        · by_cases har : a = r
          · rw [har, Equiv.swap_apply_right]
            by_cases hbw : b = w
            · rw [hbw, Equiv.swap_apply_left]
              exact ⟨fun _ ↦ hwr_adj, fun _ ↦ hwr_adj.symm⟩
            · by_cases hbr : b = r
              · rw [hbr, Equiv.swap_apply_right]; simp
              · rw [Equiv.swap_apply_of_ne_of_ne hbw hbr]; exact (htwin b hbw hbr).symm
          · rw [Equiv.swap_apply_of_ne_of_ne haw har]
            by_cases hbw : b = w
            · rw [hbw, Equiv.swap_apply_left, G.adj_comm a w, G.adj_comm a r]
              exact htwin a haw har
            · by_cases hbr : b = r
              · rw [hbr, Equiv.swap_apply_right, G.adj_comm a r, G.adj_comm a w]
                exact (htwin a haw har).symm
              · rw [Equiv.swap_apply_of_ne_of_ne hbw hbr]
      rw [hsw_adj u v]
      exact hp _ _ ((Equiv.swap w r).injective.ne huv)
    · dsimp only [p']
      rw [Equiv.swap_apply_right]
      exact hmin_p _

/-- **Proposition `\ref{propAnchor}`** (`main.tex:756-758`, Corneil–Kim–Natarajan–Olariu–Sprague
1995): a minimum-degree vertex of the last layer of any BFS on a connected UIG is an anchor. -/
theorem isAnchor_of_min_degree_last_layer [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hUIG : IsUnitIntervalGraph G) (s r : V)
    (hlast : ∀ v : V, G.dist s v ≤ G.dist s r)
    (hmin : ∀ v : V, G.dist s v = G.dist s r → G.degree r ≤ G.degree v) :
    IsAnchor G r := by
  obtain ⟨w, hw_anc, hw_dist, hsub⟩ :=
    exists_last_layer_anchor_closedNbr_subset G hconn hUIG s r hlast
  exact isAnchor_of_closedNbr_subset_of_degree_le G hw_anc hsub (hmin w hw_dist)

/-- Key consequence for Pass 1 of Algorithm 4 (`main.tex:854, 886-887`): on any connected finite
UIG `G`, the last vertex visited by `maxBFS` is always an anchor of `G`. -/
theorem isAnchor_last_of_maxBFS [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hUIG : IsUnitIntervalGraph G)
    {σ : Fin (Fintype.card V) ≃ V} (hσ : IsMaxBFSOrdering G σ) :
    IsAnchor G (σ ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hconn.nonempty)
      Nat.one_pos⟩) := by
  classical
  have hne : Nonempty V := hconn.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨π, hπ, rfl⟩ := isMaxBFSOrdering_iff.mp hσ
  let r : V := bfsEquiv G π ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩
  let s : V := bfsEquiv G π ⟨0, hpos⟩
  -- Distances from `s` are monotone along `bfsEquiv G π` on connected `G` (by induction on `d`)!
  have hdist_mono : Monotone (fun i : Fin (Fintype.card V) ↦ G.dist s (bfsEquiv G π i)) := by
    have hstrong : ∀ (d : ℕ) (i j : Fin (Fintype.card V)),
        G.dist s (bfsEquiv G π j) = d → i ≤ j → G.dist s (bfsEquiv G π i) ≤ d := by
      intro d
      induction d with
      | zero =>
        intro i j hdj hij
        have hjs : s = bfsEquiv G π j :=
          (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hdj).resolve_right
            (not_not.mpr (hconn s _))
        have hj0 : j = ⟨0, hpos⟩ := (bfsEquiv G π).injective hjs.symm
        have hi0 : i = ⟨0, hpos⟩ := le_antisymm (hj0 ▸ hij) (Fin.zero_le _)
        rw [hi0]; change G.dist s s ≤ 0; simp
      | succ d ih =>
        intro i j hdj hij
        rcases eq_or_lt_of_le hij with rfl | hij_lt
        · omega
        · by_cases hi0 : i.val = 0
          · have hi_eq : i = ⟨0, hpos⟩ := Fin.ext hi0
            rw [hi_eq]; change G.dist s s ≤ d + 1; simp
          · have hj_ne : bfsEquiv G π j ≠ s :=
              (bfsEquiv G π).injective.ne (fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega)
            obtain ⟨q, hq_len⟩ := (hconn s (bfsEquiv G π j)).exists_walk_length_eq_dist
            have hq_nnil : ¬ q.Nil := Walk.not_nil_of_ne hj_ne.symm
            let u := q.penultimate
            have huj : G.Adj u (bfsEquiv G π j) := q.adj_penultimate hq_nnil
            have hdu : G.dist s u = d := by
              have hle1 : G.dist s (bfsEquiv G π j) ≤ G.dist s u + 1 :=
                (hconn.dist_triangle (v := u)).trans
                  (by have := SimpleGraph.dist_eq_one_iff_adj.mpr huj; omega)
              have hle2 : G.dist s u ≤ q.length - 1 := by
                have := SimpleGraph.dist_le q.dropLast
                rwa [Walk.length_dropLast] at this
              have hq_pos : 0 < q.length := Walk.not_nil_iff_lt_length.mp hq_nnil
              omega
            have hex_pi : ∃ c < i, G.Adj (bfsEquiv G π c) (bfsEquiv G π i) := by
              obtain ⟨w⟩ := hconn s (bfsEquiv G π i)
              have hstep : ∀ {a b : V} (p : G.Walk a b),
                  (bfsEquiv G π).symm a < i → i ≤ (bfsEquiv G π).symm b →
                  ∃ c < i, G.Adj (bfsEquiv G π c) (bfsEquiv G π i) := by
                intro a b p
                induction p with
                | nil => intro h1 h2; exact (not_lt_of_ge h2 h1).elim
                | @cons x y z hxy q' ihq' =>
                  intro hx hz
                  by_cases hy : (bfsEquiv G π).symm y < i
                  · exact ihq' hy hz
                  · push Not at hy
                    rcases eq_or_lt_of_le hy with heq | hgt
                    · have : y = bfsEquiv G π i := by
                        simpa using congrArg (bfsEquiv G π) heq.symm
                      exact ⟨(bfsEquiv G π).symm x, hx, by simpa [this] using hxy⟩
                    · by_cases hxi : G.Adj x (bfsEquiv G π i)
                      · exact ⟨(bfsEquiv G π).symm x, hx, by simpa using hxi⟩
                      · obtain ⟨c, hc, hci⟩ := bfsEquiv_fourPoint G π hx hgt
                          (by simpa using hxy) (by simpa using hxi)
                        exact ⟨c, lt_trans hc hx, hci⟩
              exact hstep w (by
                simp only [s, Equiv.symm_apply_apply]
                exact Fin.lt_def.mpr (by dsimp; omega))
                (by simp)
            let Pi := Finset.univ.filter (fun c ↦ c < i ∧ G.Adj (bfsEquiv G π c) (bfsEquiv G π i))
            have hPi_ne : Pi.Nonempty := let ⟨c, hc1, hc2⟩ := hex_pi
              ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1, hc2⟩⟩
            let d0 := Pi.min' hPi_ne
            have hd0_mem := Finset.mem_filter.mp (Finset.min'_mem Pi hPi_ne)
            have hd0_lt : d0 < i := hd0_mem.2.1
            have hd0_adj : G.Adj (bfsEquiv G π d0) (bfsEquiv G π i) := hd0_mem.2.2
            have hd0_first : ∀ c < d0, ¬ G.Adj (bfsEquiv G π c) (bfsEquiv G π i) := fun c hc hci ↦
              not_le_of_gt hc (Finset.min'_le Pi c (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, lt_trans hc hd0_lt, hci⟩))
            have hd0_le_u : d0 ≤ (bfsEquiv G π).symm u := by
              by_contra hgt; push Not at hgt
              have hu_lt_i : (bfsEquiv G π).symm u < i := lt_trans hgt hd0_lt
              have hnu_i : ¬ G.Adj (bfsEquiv G π ((bfsEquiv G π).symm u)) (bfsEquiv G π i) :=
                hd0_first _ hgt
              obtain ⟨c, hc_lt, hci⟩ := bfsEquiv_fourPoint G π hu_lt_i hij_lt
                (by simpa using huj) hnu_i
              exact hd0_first c (lt_trans hc_lt hgt) hci
            have hd0_dist : G.dist s (bfsEquiv G π d0) ≤ d :=
              ih d0 ((bfsEquiv G π).symm u) (by simpa using hdu) hd0_le_u
            have htri := hconn.dist_triangle (u := s) (v := bfsEquiv G π d0) (w := bfsEquiv G π i)
            have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hd0_adj
            omega
    exact fun i j hij ↦ hstrong (G.dist s (bfsEquiv G π j)) i j rfl hij
  have hlast : ∀ v : V, G.dist s v ≤ G.dist s r := fun v ↦ by
    have hle : (bfsEquiv G π).symm v ≤ ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
      Fin.le_def.mpr (by dsimp; have := ((bfsEquiv G π).symm v).isLt; omega)
    simpa [r] using hdist_mono hle
  obtain ⟨w, hw_anc, hw_dist, hsub⟩ :=
    exists_last_layer_anchor_closedNbr_subset G hconn hUIG s r hlast
  have hdeg_le : G.degree r ≤ G.degree w := by
    by_cases hrw : r = w
    · rw [hrw]
    · have hlt_wr : (bfsEquiv G π).symm w < ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
        apply lt_of_le_of_ne
          (Fin.le_def.mpr (by dsimp; have := ((bfsEquiv G π).symm w).isLt; omega))
        intro heq
        exact hrw (by simpa [r] using congrArg (bfsEquiv G π) heq.symm)
      have hw_nes : w ≠ s := by
        intro hws
        have h0 : G.dist s r = 0 := by rw [← hw_dist, hws, SimpleGraph.dist_self]
        have hrs : s = r := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
          (not_not.mpr (hconn s r))
        exact hrw (hrs.symm.trans hws.symm)
      have hex_pw : ∃ d < (bfsEquiv G π).symm w, G.Adj (bfsEquiv G π d) w := by
        obtain ⟨q, hq_len⟩ := (hconn s w).exists_walk_length_eq_dist
        have hnnil : ¬ q.Nil := Walk.not_nil_of_ne hw_nes.symm
        let u := q.penultimate
        have huw : G.Adj u w := q.adj_penultimate hnnil
        have hdu : G.dist s u < G.dist s w := by
          have h1 : G.dist s u ≤ q.length - 1 := by
            have := SimpleGraph.dist_le q.dropLast
            rwa [Walk.length_dropLast] at this
          have hpos_q : 0 < q.length := Walk.not_nil_iff_lt_length.mp hnnil
          omega
        have hu_lt : (bfsEquiv G π).symm u < (bfsEquiv G π).symm w := by
          by_contra hge; push Not at hge
          have := hdist_mono hge
          simp only [Equiv.apply_symm_apply] at this
          omega
        exact ⟨(bfsEquiv G π).symm u, hu_lt, by simpa using huw⟩
      let Pw := Finset.univ.filter (fun d ↦ d < (bfsEquiv G π).symm w ∧ G.Adj (bfsEquiv G π d) w)
      have hPw_ne : Pw.Nonempty := let ⟨d, hd1, hd2⟩ := hex_pw
        ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1, hd2⟩⟩
      let p0 := Pw.min' hPw_ne
      have hp0_mem := Finset.mem_filter.mp (Finset.min'_mem Pw hPw_ne)
      have hp0_lt : p0 < (bfsEquiv G π).symm w := hp0_mem.2.1
      have hp0_adj : G.Adj (bfsEquiv G π p0) w := hp0_mem.2.2
      have hp0_first : ∀ d < p0, ¬ G.Adj (bfsEquiv G π d) w := fun d hd hdw ↦
        not_le_of_gt hd (Finset.min'_le Pw d (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, lt_trans hd hp0_lt, hdw⟩))
      have hp0_r : G.Adj (bfsEquiv G π p0) r := by
        have h1 := hsub (bfsEquiv G π p0) (Or.inr hp0_adj.symm)
        rcases h1 with heq | hadj
        · exfalso
          have h2 := congrArg (bfsEquiv G π).symm heq
          simp only [r, Equiv.symm_apply_apply] at h2
          exact lt_irrefl _ (h2 ▸ lt_trans hp0_lt hlt_wr)
        · exact hadj.symm
      have hp0_first_r : ∀ d < p0, ¬ G.Adj (bfsEquiv G π d) r := by
        intro d hd hdr
        have hnw : ¬ G.Adj (bfsEquiv G π d) (bfsEquiv G π ((bfsEquiv G π).symm w)) := by
          simpa using hp0_first d hd
        obtain ⟨c, hc, hcw⟩ := bfsEquiv_fourPoint G π (lt_trans hd hp0_lt) hlt_wr
          (by simpa [r] using hdr) hnw
        exact hp0_first c (lt_trans hc hd) (by simpa using hcw)
      have hpri := bfsEquiv_tiebreak G π hp0_lt hlt_wr (by simpa using hp0_adj)
        (by simpa [r] using hp0_r) (fun d hd hdw ↦ hp0_first d hd (by simpa using hdw))
        (fun d hd hdr ↦ hp0_first_r d hd (by simpa [r] using hdr))
      have hdeg := hπ.antitone (le_of_lt hpri)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hdeg
      exact hdeg
  exact isAnchor_of_closedNbr_subset_of_degree_le G hw_anc hsub hdeg_le

end TheoremCaracOrdresAndAnchors

end Papers.arxiv_2605_02387
