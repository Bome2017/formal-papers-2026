module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.SplitCactusSpec
import Papers.arxiv_2605_13074.LinearSuperbubbles.TsinStep
import Mathlib.Tactic.Linarith

/-!
# Local Shortcut Digraphs for 3-ECCs in the Contracted Cactus

Defines `LocalDigraphSpec` (`L(K_i)` for each 3-edge-connected component `K_i` of the split graph
`H(C)` with one shortcut arc per incident cactus cycle) and proves its two core properties:

* `Papers.«arxiv-2605.13074».LocalDigraphSpec.stronglyConnected`: `L(K_i)` is strongly connected.
* `Papers.«arxiv-2605.13074».localDigraph_at_most_one_shortcut_feedback`: at most one shortcut arc
  of `L(K_i)` can be a size-1 feedback arc.
-/

public section

namespace Papers.arxiv_2605_13074

/-! ### Helper lemmas for walks, `toMultiGraph`, and cactus-cycle incidence -/

/-- Endpoint characterization of `Joins` on `MultiDigraph.toMultiGraph`. -/
theorem toMultiGraph_joins_iff {D : MultiDigraph} {hnl : ∀ e, D.src e ≠ D.dst e}
    {e : Fin D.m} {u v : Fin D.n} :
    (D.toMultiGraph hnl).Joins e u v ↔
      (D.src e = u ∧ D.dst e = v) ∨ (D.src e = v ∧ D.dst e = u) :=
  Iff.rfl

/-- Endpoint characterization of `Crosses` on `MultiDigraph.toMultiGraph`. -/
theorem toMultiGraph_crosses_iff {D : MultiDigraph} {hnl : ∀ e, D.src e ≠ D.dst e}
    {A : Finset (Fin D.n)} {e : Fin D.m} :
    (D.toMultiGraph hnl).Crosses A e ↔
      (D.src e ∈ A ∧ D.dst e ∉ A) ∨ (D.src e ∉ A ∧ D.dst e ∈ A) :=
  Iff.rfl

/-- Any `ReflTransGen R a b` witness unfolds to an explicit vertex walk list `p`. -/
theorem walk_list_of_reflTransGen {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) :
    ∃ p : List α, p.head? = some a ∧ p.getLast? = some b ∧
      ∀ k (hk : k + 1 < p.length), R (p[k]'(by omega)) (p[k + 1]'hk) := by
  induction h with
  | refl => exact ⟨[a], rfl, rfl, fun k hk => by simp at hk⟩
  | @tail x y _ hxy ih =>
    obtain ⟨p, hhd, hlast, hch⟩ := ih
    have hne : p ≠ [] := fun h => by simp [h] at hhd
    refine ⟨p ++ [y], by rw [List.head?_append_of_ne_nil _ hne]; exact hhd,
      by simp, fun k hk => ?_⟩
    rw [List.length_append, List.length_singleton] at hk
    by_cases hlt : k + 1 < p.length
    · simpa [List.getElem_append_left (by omega : k < p.length),
        List.getElem_append_left hlt] using hch k hlt
    · have hk_eq : k = p.length - 1 := by omega
      have hlast_eq : p[k]'(by omega) = x := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
        simpa [hk_eq] using Option.some.inj hlast
      have h1 : (p ++ [y])[k]'(by rw [List.length_append, List.length_singleton]; omega) = x := by
        rw [List.getElem_append_left (by omega)]; exact hlast_eq
      have h2 :
          (p ++ [y])[k + 1]'(by rw [List.length_append, List.length_singleton]; omega) = y := by
        rw [List.getElem_append_right (by omega)]
        simp [show k + 1 - p.length = 0 by omega]
      rw [h1, h2]; exact hxy

/-- For any edge `q` of a 2-edge-connected cactus `Q_dir`, `cactusCycId q` is a non-tree edge. -/
theorem cactusCycId_not_treeEdge {Q_dir : MultiDigraph} {hnl : ∀ e, Q_dir.src e ≠ Q_dir.dst e}
    (h2Q : (Q_dir.toMultiGraph hnl).IsTwoEdgeConnected)
    (htriv : ∀ x y, (Q_dir.toMultiGraph hnl).ThreeEdgeConn x y → x = y)
    (T : DFSTree (Q_dir.toMultiGraph hnl)) (q : Fin Q_dir.m) :
    ¬T.IsTreeEdge (cactusCycId h2Q htriv T q) := by
  by_cases ht : T.IsTreeEdge q
  · obtain ⟨v, hv, rfl⟩ := ht
    rw [cactusCycId_parentEdge h2Q htriv T hv]
    exact ((T.mem_outBackEdges v _).mp (cactusUpBack_mem h2Q htriv T hv)).1
  · rw [cactusCycId_backEdge h2Q htriv T ht]; exact ht

/-- Any endpoint `i` of an edge `q` of `Q_dir` lies in `cactusCycVerts (cactusCycId q)`. -/
theorem mem_cactusCycVerts_of_inc {Q_dir : MultiDigraph} {hnl : ∀ e, Q_dir.src e ≠ Q_dir.dst e}
    (h2Q : (Q_dir.toMultiGraph hnl).IsTwoEdgeConnected)
    (htriv : ∀ x y, (Q_dir.toMultiGraph hnl).ThreeEdgeConn x y → x = y)
    (T : DFSTree (Q_dir.toMultiGraph hnl)) (q : Fin Q_dir.m) (i : Fin Q_dir.n)
    (hinc : Q_dir.src q = i ∨ Q_dir.dst q = i) :
    i ∈ cactusCycVerts h2Q htriv T (cactusCycId h2Q htriv T q) := by
  rw [mem_cactusCycVerts_iff]
  by_cases ht : T.IsTreeEdge q
  · obtain ⟨v, hv, rfl⟩ := ht
    rw [cactusCycId_parentEdge h2Q htriv T hv]
    have hinc_v : v = i ∨ T.parent v = i := by
      have hp := (toMultiGraph_joins_iff).mp (T.parent_props v hv).2.2
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hinc with h | h
      · exact Or.inr (h1.symm.trans h)
      · exact Or.inl (h2.symm.trans h)
      · exact Or.inl (h1.symm.trans h)
      · exact Or.inr (h2.symm.trans h)
    rcases hinc_v with rfl | hpar
    · exact Or.inr ⟨hv, rfl⟩
    · by_cases hpi : i = T.hiEp (cactusUpBack h2Q htriv T v hv)
      · exact Or.inl hpi
      · right
        have hmem := (T.mem_outBackEdges_iff v _).mp (cactusUpBack_mem h2Q htriv T hv)
        have hhi_lt := hmem.2.2
        have hlo_v := hmem.2.1
        have hpv := T.parent_props v hv
        rw [hpar] at hpv
        have hv_i : v ∈ T.subtree i := (T.mem_subtree_iff i v).mpr
          ⟨Nat.le_of_lt hpv.1, lt_of_lt_of_le (T.tin_lt_tout v).1 hpv.2.1⟩
        have hhi_le : T.tin (T.hiEp (cactusUpBack h2Q htriv T v hv)) ≤ T.tin i := by
          rcases T.subtree_disjoint_or_nested (T.hiEp _) i with hd' | hsub' | hsub'
          · exact absurd (T.subtree_subset_of_mem hv_i hlo_v)
              (Finset.disjoint_left.mp hd' (T.hiEp_loEp_props _).2.1)
          · exfalso
            have h3' := (T.mem_subtree_iff (T.hiEp _) v).mp (by
              rcases T.subtree_disjoint_or_nested (T.hiEp _) v with hd'' | hs'' | hs''
              · exact absurd hlo_v (Finset.disjoint_left.mp hd'' (T.hiEp_loEp_props _).2.1)
              · exfalso
                have := (T.mem_subtree_iff v _).mp (hs'' (T.self_mem_subtree _))
                rw [DFSTree.inSubtree_iff] at this; omega
              · exact hs'' (T.self_mem_subtree v))
            have hpstep := T.parent_step_in (T.hiEp _) v hv h3'.1 h3'.2
              (fun h => by rw [h] at hhi_lt; exact Nat.lt_irrefl _ hhi_lt)
            rw [hpar] at hpstep
            have h1' := (T.mem_subtree_iff i _).mp (hsub' (T.self_mem_subtree _))
            rw [DFSTree.inSubtree_iff] at h1'
            have hne_i : T.hiEp (cactusUpBack h2Q htriv T v hv) ≠ i := fun h => hpi h.symm
            have : T.tin (T.hiEp _) ≠ T.tin i := fun h => hne_i (T.tin_inj h)
            omega
          · exact ((T.mem_subtree_iff _ i).mp (hsub' (T.self_mem_subtree i))).1
        have hhi_lt_i : T.tin (T.hiEp (cactusUpBack h2Q htriv T v hv)) < T.tin i := by
          have : T.tin (T.hiEp _) ≠ T.tin i := fun h => hpi (T.tin_inj h).symm; omega
        have hi_nr : i ≠ T.root := fun hr => by rw [hr, T.tin_root] at hhi_lt_i; omega
        exact ⟨hi_nr, (cactusUpBack_eq_iff h2Q htriv T hi_nr _).mpr
          ((T.mem_outBackEdges_iff i _).mpr
            ⟨hmem.1, T.subtree_subset_of_mem hv_i hlo_v, hhi_lt_i⟩)⟩
  · rw [cactusCycId_backEdge h2Q htriv T ht]
    have hhl := T.hiEp_loEp_props q
    have hj := (toMultiGraph_joins_iff).mp hhl.2.2
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hinc with h | h
    · exact Or.inl (h.symm.trans h1)
    · right
      have hi_eq : i = T.loEp q := h.symm.trans h2
      have hi_nr : i ≠ T.root := fun hr => by
        have := hhl.1; rw [← hi_eq, hr, T.tin_root] at this; omega
      exact ⟨hi_nr, (cactusUpBack_eq_iff h2Q htriv T hi_nr q).mpr
        ((T.mem_outBackEdges_iff i q).mpr ⟨ht, hi_eq ▸ T.self_mem_subtree i, hi_eq ▸ hhl.1⟩)⟩
    · right
      have hi_eq : i = T.loEp q := h.symm.trans h1
      have hi_nr : i ≠ T.root := fun hr => by
        have := hhl.1; rw [← hi_eq, hr, T.tin_root] at this; omega
      exact ⟨hi_nr, (cactusUpBack_eq_iff h2Q htriv T hi_nr q).mpr
        ((T.mem_outBackEdges_iff i q).mpr ⟨ht, hi_eq ▸ T.self_mem_subtree i, hi_eq ▸ hhl.1⟩)⟩
    · exact Or.inl (h.symm.trans h2)

/-! ### Local shortcut digraph `L(K_i)` and shortcut feedback-arc uniqueness -/

/-- Specification of the local directed multigraph `L(K_i)` for a 3-ECC `i : Fin Q_dir.n` of
`H_dir`: its vertices are `{x | comp x = i}`, its internal arcs are all arcs of `H_dir` with both
endpoints in `K_i`, and for each incident cactus cycle `b` (`i ∈ cactusCycVerts b`) it has a unique
shortcut arc `u_{i,b} → v_{i,b}` where `u_{i,b} = H_dir.src (edgeMap q_out)` and
`v_{i,b} = H_dir.dst (edgeMap q_in)`. -/
structure LocalDigraphSpec {H_dir : MultiDigraph} {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e}
    {Q_dir : MultiDigraph} {comp : Fin H_dir.n → Fin Q_dir.n}
    {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap) (hsc : H_dir.IsStronglyConnected)
    (T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)) (i : Fin Q_dir.n)
    (L : MultiDigraph) where
  /-- Injection from local vertices `Fin L.n` into `Fin H_dir.n`. -/
  vMap : Fin L.n → Fin H_dir.n
  /-- `vMap` is injective. -/
  vMap_inj : Function.Injective vMap
  /-- `vMap` hits exactly the vertices of 3-ECC `i`. -/
  vMap_range : ∀ x : Fin H_dir.n, comp x = i ↔ ∃ a : Fin L.n, vMap a = x
  /-- Classification of each arc of `L` as either an internal arc of `H_dir` (in `K_i`) or a
  shortcut arc for an incident cactus cycle `b` (`¬T.IsTreeEdge b`, `i ∈ cactusCycVerts b`). -/
  arcKind : Fin L.m → Fin H_dir.m ⊕ Fin Q_dir.m
  /-- Internal arcs match internal edges of `H_dir` inside `K_i`. -/
  internal_spec : ∀ (a : Fin L.m) (e : Fin H_dir.m), arcKind a = Sum.inl e →
    vMap (L.src a) = H_dir.src e ∧ vMap (L.dst a) = H_dir.dst e
  /-- Every internal edge of `H_dir` inside `K_i` appears as a local arc. -/
  internal_surj : ∀ e : Fin H_dir.m, comp (H_dir.src e) = i → comp (H_dir.dst e) = i →
    ∃ a : Fin L.m, arcKind a = Sum.inl e
  /-- Shortcut arcs match incident cactus cycles `b` with endpoints `(src q_out, dst q_in)`. -/
  shortcut_spec : ∀ (a : Fin L.m) (b : Fin Q_dir.m), arcKind a = Sum.inr b →
    ¬T.IsTreeEdge b ∧
    ∃ q_out q_in : Fin Q_dir.m, q_out ≠ q_in ∧
      cactusCycId (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hsc))
        (hQ.threeEdgeConn_trivial hsc) T q_out = b ∧
      cactusCycId (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hsc))
        (hQ.threeEdgeConn_trivial hsc) T q_in = b ∧
      vMap (L.src a) = H_dir.src (edgeMap q_out) ∧
      vMap (L.dst a) = H_dir.dst (edgeMap q_in)
  /-- Distinct shortcut arcs correspond to distinct cactus cycles. -/
  shortcut_inj : ∀ a₁ a₂ b, arcKind a₁ = Sum.inr b → arcKind a₂ = Sum.inr b → a₁ = a₂
  /-- Every incident cactus cycle `b` of `i` has a shortcut arc in `L`. -/
  shortcut_surj : ∀ b : Fin Q_dir.m, ¬T.IsTreeEdge b →
    i ∈ cactusCycVerts (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hsc))
      (hQ.threeEdgeConn_trivial hsc) T b →
    ∃ a : Fin L.m, arcKind a = Sum.inr b

/-- `L(K_i)` is strongly connected whenever `H_dir` is strongly connected. -/
theorem LocalDigraphSpec.stronglyConnected {H_dir : MultiDigraph}
    {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e} {Q_dir : MultiDigraph}
    {comp : Fin H_dir.n → Fin Q_dir.n} {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    {hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap} {hsc : H_dir.IsStronglyConnected}
    {T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)} {i : Fin Q_dir.n} {L : MultiDigraph}
    (hL : LocalDigraphSpec hQ hsc T i L) : L.IsStronglyConnected := by
  classical
  have hscQ : Q_dir.IsStronglyConnected := hQ.stronglyConnected hsc
  have h2Q : (Q_dir.toMultiGraph hQ.no_loop).IsTwoEdgeConnected :=
    isTwoEdgeConnected_toMultiGraph hQ.no_loop hscQ
  have htriv : ∀ a b, (Q_dir.toMultiGraph hQ.no_loop).ThreeEdgeConn a b → a = b :=
    hQ.threeEdgeConn_trivial hsc
  have hstep_excursion : ∀ (n : ℕ) (x y : Fin H_dir.n) (p : List (Fin H_dir.n)),
      p.length = n → p.head? = some x → p.getLast? = some y →
      (∀ k (hk : k + 1 < p.length), H_dir.EdgeAll (p[k]'(by omega)) (p[k + 1]'hk)) →
      ∀ (hcx : comp x = i) (hcy : comp y = i),
      Relation.ReflTransGen L.EdgeAll ((hL.vMap_range x).mp hcx).choose
        ((hL.vMap_range y).mp hcy).choose := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y p hlen hhd hlast hchain hcx hcy
      by_cases h1 : p.length ≤ 1
      · cases p with
        | nil => simp at hhd
        | cons z rest =>
          cases rest with
          | nil =>
            simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhd hlast
            subst hhd; subst hlast; exact .refl
          | cons _ _ => simp at h1
      · have hge2 : 2 ≤ p.length := by omega
        by_cases hmid : ∃ m, 0 < m ∧ ∃ hm : m + 1 < p.length, comp (p[m]'(by omega)) = i
        · obtain ⟨m, hm0, hm1, hcm⟩ := hmid
          let z := p[m]'(by omega)
          let p1 := p.take (m + 1)
          let p2 := p.drop m
          have hp1_len : p1.length = m + 1 := List.length_take_of_le (by omega)
          have hp2_len : p2.length = p.length - m := List.length_drop
          have hp1_ne : p1 ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hp2_ne : p2 ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hp1_hd : p1.head? = some x := by
            cases p with
            | nil => simp at hhd
            | cons a r => simpa [p1] using hhd
          have hp1_last : p1.getLast? = some z := by
            rw [List.getLast?_eq_some_getLast hp1_ne]
            congr 1; simp [p1, z, List.getLast_eq_getElem, hp1_len]
          have hp2_hd : p2.head? = some z := by
            rw [List.head?_eq_some_head hp2_ne]
            congr 1; simp [p2, z, List.head_eq_getElem_zero]
          have hp2_last : p2.getLast? = some y := by
            dsimp only [p2]; rw [List.getLast?_drop]
            split_ifs
            · omega
            · exact hlast
          have h1' := ih p1.length (by omega) x z p1 rfl hp1_hd hp1_last (fun k hk => by
            have hk' : k + 1 < p.length := by omega
            simpa [p1, List.getElem_take] using hchain k hk') hcx hcm
          have h2' := ih p2.length (by omega) z y p2 rfl hp2_hd hp2_last (fun k hk => by
            have hk' : m + k + 1 < p.length := by omega
            simpa [p2, List.getElem_drop, Nat.add_assoc] using hchain (m + k) hk') hcm hcy
          exact h1'.trans h2'
        · push Not at hmid
          have hp0 : p[0]'(by omega) = x := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhd
            exact Option.some.inj hhd
          have hplast : p[p.length - 1]'(by omega) = y := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
            exact Option.some.inj hlast
          by_cases h2len : p.length = 2
          · obtain ⟨e, hs, hd⟩ := hchain 0 (by omega)
            rw [hp0] at hs
            have h1' : p[1]'(by omega) = y := by
              have hidx : p.length - 1 = 1 := by omega
              simpa [hidx] using hplast
            rw [h1'] at hd
            obtain ⟨a, ha⟩ := hL.internal_surj e (hs ▸ hcx) (hd ▸ hcy)
            obtain ⟨has, had⟩ := hL.internal_spec a e ha
            have ha_src : L.src a = ((hL.vMap_range x).mp hcx).choose :=
              hL.vMap_inj (has.trans (hs.trans ((hL.vMap_range x).mp hcx).choose_spec.symm))
            have ha_dst : L.dst a = ((hL.vMap_range y).mp hcy).choose :=
              hL.vMap_inj (had.trans (hd.trans ((hL.vMap_range y).mp hcy).choose_spec.symm))
            exact .single ⟨a, ha_src, ha_dst⟩
          · have hge3 : 3 ≤ p.length := by omega
            obtain ⟨e_first, hsf, hdf⟩ := hchain 0 (by omega)
            rw [hp0] at hsf
            have hc1 : comp (p[1]'(by omega)) ≠ i := hmid 1 (by omega) (by omega)
            obtain ⟨q_out, hq_out⟩ :=
              (hQ.edgeMap_range e_first).mp (by rw [hsf, hdf, hcx]; exact hc1.symm)
            obtain ⟨e_last, hsl, hdl⟩ := hchain (p.length - 2) (by omega)
            have hlast_idx : p.length - 2 + 1 = p.length - 1 := by omega
            have hdl' : H_dir.dst e_last = y := by simpa [hlast_idx, hplast] using hdl
            have hc_prev : comp (p[p.length - 2]'(by omega)) ≠ i :=
              hmid (p.length - 2) (by omega) (by omega)
            obtain ⟨q_in, hq_in⟩ :=
              (hQ.edgeMap_range e_last).mp (by rw [hsl, hdl', hcy]; exact hc_prev)
            obtain ⟨b, hb_def⟩ : ∃ b, cactusCycId h2Q htriv T q_out = b := ⟨_, rfl⟩
            have hnt_b : ¬T.IsTreeEdge b := hb_def ▸ cactusCycId_not_treeEdge h2Q htriv T q_out
            have hsrc_q : Q_dir.src q_out = i := by rw [hQ.src_eq, hq_out, hsf, hcx]
            have hi_cyc : i ∈ cactusCycVerts h2Q htriv T b :=
              hb_def ▸ mem_cactusCycVerts_of_inc h2Q htriv T q_out i (Or.inl hsrc_q)
            obtain ⟨q_out', q_in', hne_oi, hco, hci, hso, hdi, huniq_oi⟩ :=
              cactusCycVerts_unique_in_out hscQ htriv T hnt_b hi_cyc
            have hq_out_eq : q_out = q_out' := by
              rcases huniq_oi q_out hb_def (Or.inl hsrc_q) with h | h
              · exact h
              · exfalso; rw [h] at hsrc_q; exact hQ.no_loop q_in' (hsrc_q.trans hdi.symm)
            obtain ⟨A, hcut⟩ :=
              (isTwoEdgeCut_cactus_iff_cycId_eq h2Q htriv T q_out' q_in' hne_oi).mpr
                (hco.trans hci.symm)
            have hq_in_eq : q_in = q_in' := by
              have hreach_int : (Q_dir.toMultiGraph hQ.no_loop).ReachWithout {q_out', q_in'}
                  (Q_dir.dst q_out') (Q_dir.src q_in) := by
                have hdst_o : Q_dir.dst q_out' = comp (p[1]'(by omega)) := by
                  rw [← hq_out_eq, hQ.dst_eq, hq_out, hdf]
                have hsrc_i : Q_dir.src q_in = comp (p[p.length - 2]'(by omega)) := by
                  rw [hQ.src_eq, hq_in, hsl]
                rw [hdst_o, hsrc_i]
                suffices ∀ t (ht : 1 ≤ t) (ht2 : t ≤ p.length - 2),
                    (Q_dir.toMultiGraph hQ.no_loop).ReachWithout {q_out', q_in'}
                      (comp (p[1]'(by omega))) (comp (p[t]'(by omega))) from
                  this (p.length - 2) (by omega) le_rfl
                intro t
                induction t with
                | zero => intro ht; omega
                | succ t iht =>
                  intro ht ht2
                  by_cases ht0 : t = 0
                  · subst ht0; exact .refl
                  · have hprev := iht (by omega) (by omega)
                    obtain ⟨e_t, hst, hdt⟩ := hchain t (by omega)
                    by_cases hsame : comp (p[t]'(by omega)) = comp (p[t + 1]'(by omega))
                    · exact hsame ▸ hprev
                    · obtain ⟨qt, hqt⟩ := (hQ.edgeMap_range e_t).mp (by rw [hst, hdt]; exact hsame)
                      have hne1 : qt ≠ q_out' := fun h => by
                        subst h; have := hQ.src_eq qt; rw [hqt, hst, hso] at this
                        exact hmid t (by omega) (by omega) this.symm
                      have hne2 : qt ≠ q_in' := fun h => by
                        subst h; have := hQ.dst_eq qt; rw [hqt, hdt, hdi] at this
                        exact hmid (t + 1) (by omega) (by omega) this.symm
                      have hnot_s : qt ∉ ({q_out', q_in'} : Finset (Fin Q_dir.m)) := by
                        simp [hne1, hne2]
                      have hj_qt : (Q_dir.toMultiGraph hQ.no_loop).Joins qt
                          (comp (p[t]'(by omega))) (comp (p[t + 1]'(by omega))) :=
                        toMultiGraph_joins_iff.mpr (Or.inl ⟨by rw [hQ.src_eq, hqt, hst],
                          by rw [hQ.dst_eq, hqt, hdt]⟩)
                      exact hprev.tail ⟨qt, hnot_s, hj_qt⟩
              have hsame_side : Q_dir.dst q_out' ∈ A ↔ Q_dir.src q_in ∈ A := by
                constructor
                · intro h1; by_contra h2'
                  obtain ⟨e, hnot, hcr⟩ :=
                    (Q_dir.toMultiGraph hQ.no_loop).exists_crossing_of_reachWithout
                      hreach_int h1 h2'
                  rcases (hcut.2.2.2 e).mp hcr with rfl | rfl <;> simp at hnot
                · intro h1; by_contra h2'
                  obtain ⟨e, hnot, hcr⟩ :=
                    (Q_dir.toMultiGraph hQ.no_loop).exists_crossing_of_reachWithout
                      ((Q_dir.toMultiGraph hQ.no_loop).reachWithout_symm hreach_int) h1 h2'
                  rcases (hcut.2.2.2 e).mp hcr with rfl | rfl <;> simp at hnot
              have hcr_o := toMultiGraph_crosses_iff.mp ((hcut.2.2.2 q_out').mpr (Or.inl rfl))
              have hdst_i : Q_dir.dst q_in = i := by rw [hQ.dst_eq, hq_in, hdl', hcy]
              have hcr_qi : (Q_dir.toMultiGraph hQ.no_loop).Crosses A q_in := by
                rw [toMultiGraph_crosses_iff]
                rcases hcr_o with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                · rw [hso] at h1'
                  exact Or.inr ⟨fun hm => h2' (hsame_side.mpr hm), by rw [hdst_i]; exact h1'⟩
                · rw [hso] at h1'
                  exact Or.inl ⟨hsame_side.mp h2', fun hm => h1' (by
                    rw [hdst_i] at hm; exact hm)⟩
              rcases (hcut.2.2.2 q_in).mp hcr_qi with h | h
              · exfalso
                have : Q_dir.src q_out' = Q_dir.dst q_out' := by rw [hso, ← h, hdst_i]
                exact hQ.no_loop q_out' this
              · exact h
            obtain ⟨a, ha⟩ := hL.shortcut_surj b hnt_b hi_cyc
            obtain ⟨_, q_o, q_i, _, hco_a, hci_a, hsrc_a, hdst_a⟩ := hL.shortcut_spec a b ha
            have hqo_eq : q_o = q_out := by
              have hso_a : Q_dir.src q_o = i := by
                rw [hQ.src_eq, ← hsrc_a]; exact (hL.vMap_range _).mpr ⟨L.src a, rfl⟩
              rcases huniq_oi q_o hco_a (Or.inl hso_a) with h | h
              · exact h.trans hq_out_eq.symm
              · exfalso; rw [h] at hso_a; exact hQ.no_loop q_in' (hso_a.trans hdi.symm)
            have hqi_eq : q_i = q_in := by
              have hdi_a : Q_dir.dst q_i = i := by
                rw [hQ.dst_eq, ← hdst_a]; exact (hL.vMap_range _).mpr ⟨L.dst a, rfl⟩
              rcases huniq_oi q_i hci_a (Or.inr hdi_a) with h | h
              · exfalso; rw [h] at hdi_a; exact hQ.no_loop q_out' (hso.trans hdi_a.symm)
              · exact h.trans hq_in_eq.symm
            have ha_src : L.src a = ((hL.vMap_range x).mp hcx).choose :=
              hL.vMap_inj (hsrc_a.trans (by
                rw [hqo_eq, hq_out, hsf]
                exact ((hL.vMap_range x).mp hcx).choose_spec.symm))
            have ha_dst : L.dst a = ((hL.vMap_range y).mp hcy).choose :=
              hL.vMap_inj (hdst_a.trans (by
                rw [hqi_eq, hq_in, hdl']
                exact ((hL.vMap_range y).mp hcy).choose_spec.symm))
            exact .single ⟨a, ha_src, ha_dst⟩
  intro u v
  obtain ⟨p, hhd, hlast, hch⟩ := walk_list_of_reflTransGen (hsc (hL.vMap u) (hL.vMap v))
  have hcu : comp (hL.vMap u) = i := (hL.vMap_range _).mpr ⟨u, rfl⟩
  have hcv : comp (hL.vMap v) = i := (hL.vMap_range _).mpr ⟨v, rfl⟩
  have hres := hstep_excursion p.length (hL.vMap u) (hL.vMap v) p rfl hhd hlast hch hcu hcv
  have hu_eq : ((hL.vMap_range (hL.vMap u)).mp hcu).choose = u :=
    hL.vMap_inj ((hL.vMap_range (hL.vMap u)).mp hcu).choose_spec
  have hv_eq : ((hL.vMap_range (hL.vMap v)).mp hcv).choose = v :=
    hL.vMap_inj ((hL.vMap_range (hL.vMap v)).mp hcv).choose_spec
  rw [hu_eq, hv_eq] at hres
  exact hres

/-- Any interior subwalk `p[1..p.length-2]` avoiding 3-ECC `i` projects to a `ReachWithout {q_o,
q_i}` path in the quotient graph `Q`. -/
private theorem reachWithout_of_undirected_interior {H_dir : MultiDigraph}
    {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e} {Q_dir : MultiDigraph}
    {comp : Fin H_dir.n → Fin Q_dir.n} {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap)
    {i : Fin Q_dir.n} {q_o q_i : Fin Q_dir.m} (hso : Q_dir.src q_o = i) (hdi : Q_dir.dst q_i = i)
    {forb : Finset (Fin H_dir.m)} {p : List (Fin H_dir.n)} (hge3 : 3 ≤ p.length)
    (hmid : ∀ m, 0 < m → ∀ hm : m + 1 < p.length, comp (p[m]'(by omega)) ≠ i)
    (hchain : ∀ k (hk : k + 1 < p.length),
      (H_dir.toMultiGraph hnl).AdjWithout forb (p[k]'(by omega)) (p[k + 1]'hk)) :
    (Q_dir.toMultiGraph hQ.no_loop).ReachWithout {q_o, q_i}
      (comp (p[1]'(by omega))) (comp (p[p.length - 2]'(by omega))) := by
  suffices ∀ t (ht : 1 ≤ t) (ht2 : t ≤ p.length - 2),
      (Q_dir.toMultiGraph hQ.no_loop).ReachWithout {q_o, q_i}
        (comp (p[1]'(by omega))) (comp (p[t]'(by omega))) from
    this (p.length - 2) (by omega) le_rfl
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t iht =>
    intro ht ht2
    by_cases ht0 : t = 0
    · subst ht0; exact .refl
    · have hprev := iht (by omega) (by omega)
      obtain ⟨et, _, hjt⟩ := hchain t (by omega)
      rw [toMultiGraph_joins_iff] at hjt
      by_cases hsame : comp (p[t]'(by omega)) = comp (p[t + 1]'(by omega))
      · exact hsame ▸ hprev
      · have hdiff_t : comp (H_dir.src et) ≠ comp (H_dir.dst et) := by
          rcases hjt with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · rw [h1', h2']; exact hsame
          · rw [h1', h2']; exact Ne.symm hsame
        obtain ⟨qt, hqt⟩ := (hQ.edgeMap_range et).mp hdiff_t
        have hne1' : qt ≠ q_o := fun h => by
          have h1 : comp (H_dir.src et) = i := by rw [← hqt, ← hQ.src_eq qt, h, hso]
          rcases hjt with ⟨h1', _⟩ | ⟨h1', _⟩
          · rw [h1'] at h1; exact hmid t (by omega) (by omega) h1
          · rw [h1'] at h1; exact hmid (t + 1) (by omega) (by omega) h1
        have hne2' : qt ≠ q_i := fun h => by
          have h1 : comp (H_dir.dst et) = i := by rw [← hqt, ← hQ.dst_eq qt, h, hdi]
          rcases hjt with ⟨_, h2'⟩ | ⟨_, h2'⟩
          · rw [h2'] at h1; exact hmid (t + 1) (by omega) (by omega) h1
          · rw [h2'] at h1; exact hmid t (by omega) (by omega) h1
        have hnot_s : qt ∉ ({q_o, q_i} : Finset (Fin Q_dir.m)) := by simp [hne1', hne2']
        have hj_qt : (Q_dir.toMultiGraph hQ.no_loop).Joins qt
            (comp (p[t]'(by omega))) (comp (p[t + 1]'(by omega))) := by
          rw [toMultiGraph_joins_iff]
          rcases hjt with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inl ⟨by rw [hQ.src_eq, hqt]; exact congrArg comp h1',
              by rw [hQ.dst_eq, hqt]; exact congrArg comp h2'⟩
          · exact Or.inr ⟨by rw [hQ.src_eq, hqt]; exact congrArg comp h1',
              by rw [hQ.dst_eq, hqt]; exact congrArg comp h2'⟩
        exact hprev.tail ⟨qt, hnot_s, hj_qt⟩

/-- An undirected excursion in `H \ {edgeMap qi1, edgeMap qo2}` starting at `hL.vMap x` and ending
at `hL.vMap y` with all strictly interior vertices outside `K_i` preserves membership in any
`D'`-closed set `S` (where `D' = L \ {a₁, a₂}`). -/
private theorem undirected_excursion_preserves_S {H_dir : MultiDigraph}
    {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e} {Q_dir : MultiDigraph}
    {comp : Fin H_dir.n → Fin Q_dir.n} {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    {hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap} {hsc : H_dir.IsStronglyConnected}
    {T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)} {i : Fin Q_dir.n} {L : MultiDigraph}
    (hL : LocalDigraphSpec hQ hsc T i L)
    {a₁ a₂ : Fin L.m} {b₁ b₂ : Fin Q_dir.m} {qi1 qo2 : Fin Q_dir.m}
    (hk1 : hL.arcKind a₁ = Sum.inr b₁) (hk2 : hL.arcKind a₂ = Sum.inr b₂)
    (hci1 : cactusCycId (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hsc))
      (hQ.threeEdgeConn_trivial hsc) T qi1 = b₁)
    (hdi1 : hL.vMap (L.dst a₁) = H_dir.dst (edgeMap qi1))
    (hco2 : cactusCycId (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hsc))
      (hQ.threeEdgeConn_trivial hsc) T qo2 = b₂)
    (hso2 : hL.vMap (L.src a₂) = H_dir.src (edgeMap qo2))
    {S : Finset (Fin L.n)}
    (hno_cross_D' : ∀ a : Fin L.m, a ≠ a₁ → a ≠ a₂ → (L.src a ∈ S ↔ L.dst a ∈ S))
    {x y : Fin L.n} {p : List (Fin H_dir.n)} (hge3 : 3 ≤ p.length)
    (hp0 : p[0]'(by omega) = hL.vMap x) (hplast : p[p.length - 1]'(by omega) = hL.vMap y)
    (hmid : ∀ m, 0 < m → ∀ hm : m + 1 < p.length, comp (p[m]'(by omega)) ≠ i)
    (hchain : ∀ k (hk : k + 1 < p.length),
      (H_dir.toMultiGraph hnl).AdjWithout {edgeMap qi1, edgeMap qo2}
        (p[k]'(by omega)) (p[k + 1]'hk))
    (hxS : x ∈ S) : y ∈ S := by
  classical
  have hscQ : Q_dir.IsStronglyConnected := hQ.stronglyConnected hsc
  have h2Q : (Q_dir.toMultiGraph hQ.no_loop).IsTwoEdgeConnected :=
    isTwoEdgeConnected_toMultiGraph hQ.no_loop hscQ
  have htriv : ∀ u v, (Q_dir.toMultiGraph hQ.no_loop).ThreeEdgeConn u v → u = v :=
    hQ.threeEdgeConn_trivial hsc
  have hcx : comp (hL.vMap x) = i := (hL.vMap_range _).mpr ⟨x, rfl⟩
  have hcy : comp (hL.vMap y) = i := (hL.vMap_range _).mpr ⟨y, rfl⟩
  obtain ⟨e_f, hef_not, hjf⟩ := hchain 0 (by omega)
  rw [hp0, toMultiGraph_joins_iff] at hjf
  have hc1 : comp (p[1]'(by omega)) ≠ i := hmid 1 (by omega) (by omega)
  have hdiff_f : comp (H_dir.src e_f) ≠ comp (H_dir.dst e_f) := by
    rcases hjf with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [h1', h2', hcx]; exact hc1.symm
    · rw [h1', h2', hcx]; exact hc1
  obtain ⟨qf, hqf⟩ := (hQ.edgeMap_range e_f).mp hdiff_f
  obtain ⟨e_l, hel_not, hjl⟩ := hchain (p.length - 2) (by omega)
  have hlast_idx : p.length - 2 + 1 = p.length - 1 := by omega
  have hjl' : (H_dir.src e_l = p[p.length - 2]'(by omega) ∧ H_dir.dst e_l = hL.vMap y) ∨
      (H_dir.src e_l = hL.vMap y ∧ H_dir.dst e_l = p[p.length - 2]'(by omega)) := by
    rw [toMultiGraph_joins_iff] at hjl
    simpa [hlast_idx, hplast] using hjl
  have hc_prev : comp (p[p.length - 2]'(by omega)) ≠ i :=
    hmid (p.length - 2) (by omega) (by omega)
  have hdiff_l : comp (H_dir.src e_l) ≠ comp (H_dir.dst e_l) := by
    rcases hjl' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [h1', h2', hcy]; exact hc_prev
    · rw [h1', h2', hcy]; exact hc_prev.symm
  obtain ⟨ql, hql⟩ := (hQ.edgeMap_range e_l).mp hdiff_l
  obtain ⟨b, hb_def⟩ : ∃ b, cactusCycId h2Q htriv T qf = b := ⟨_, rfl⟩
  have hnt_b : ¬T.IsTreeEdge b := hb_def ▸ cactusCycId_not_treeEdge h2Q htriv T qf
  have hinc_qf : Q_dir.src qf = i ∨ Q_dir.dst qf = i := by
    rcases hjf with ⟨h1', _⟩ | ⟨_, h2'⟩
    · exact Or.inl (by rw [hQ.src_eq, hqf, h1', hcx])
    · exact Or.inr (by rw [hQ.dst_eq, hqf, h2', hcx])
  have hi_cyc : i ∈ cactusCycVerts h2Q htriv T b :=
    hb_def ▸ mem_cactusCycVerts_of_inc h2Q htriv T qf i hinc_qf
  obtain ⟨q_o, q_i, hne_oi, hco, hci, hso, hdi, huniq_oi⟩ :=
    cactusCycVerts_unique_in_out hscQ htriv T hnt_b hi_cyc
  have hqf_mem : qf = q_o ∨ qf = q_i := huniq_oi qf hb_def hinc_qf
  obtain ⟨A, hcut⟩ :=
    (isTwoEdgeCut_cactus_iff_cycId_eq h2Q htriv T q_o q_i hne_oi).mpr (hco.trans hci.symm)
  have hreach_int : (Q_dir.toMultiGraph hQ.no_loop).ReachWithout {q_o, q_i}
      (comp (p[1]'(by omega))) (comp (p[p.length - 2]'(by omega))) :=
    reachWithout_of_undirected_interior hQ hso hdi hge3 hmid hchain
  have hsame_side : comp (p[1]'(by omega)) ∈ A ↔ comp (p[p.length - 2]'(by omega)) ∈ A := by
    constructor
    · intro h1'; by_contra h2'
      obtain ⟨e, hnot, hcr⟩ :=
        (Q_dir.toMultiGraph hQ.no_loop).exists_crossing_of_reachWithout hreach_int h1' h2'
      rcases (hcut.2.2.2 e).mp hcr with rfl | rfl <;> simp at hnot
    · intro h1'; by_contra h2'
      obtain ⟨e, hnot, hcr⟩ :=
        (Q_dir.toMultiGraph hQ.no_loop).exists_crossing_of_reachWithout
          ((Q_dir.toMultiGraph hQ.no_loop).reachWithout_symm hreach_int) h1' h2'
      rcases (hcut.2.2.2 e).mp hcr with rfl | rfl <;> simp at hnot
  have hcr_qf := toMultiGraph_crosses_iff.mp ((hcut.2.2.2 qf).mpr hqf_mem)
  have hcr_ql : (Q_dir.toMultiGraph hQ.no_loop).Crosses A ql := by
    have hside_qf :
        (i ∈ A ∧ comp (p[1]'(by omega)) ∉ A) ∨ (i ∉ A ∧ comp (p[1]'(by omega)) ∈ A) := by
      rcases hjf with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · have hs' : Q_dir.src qf = i := by rw [hQ.src_eq, hqf, h1', hcx]
        have hd' : Q_dir.dst qf = comp (p[1]'(by omega)) := by rw [hQ.dst_eq, hqf, h2']
        rw [hs', hd'] at hcr_qf; exact hcr_qf
      · have hd' : Q_dir.dst qf = i := by rw [hQ.dst_eq, hqf, h2', hcx]
        have hs' : Q_dir.src qf = comp (p[1]'(by omega)) := by rw [hQ.src_eq, hqf, h1']
        rw [hs', hd'] at hcr_qf
        exact hcr_qf.elim (fun ⟨ha, hb⟩ => Or.inr ⟨hb, ha⟩) (fun ⟨ha, hb⟩ => Or.inl ⟨hb, ha⟩)
    rw [toMultiGraph_crosses_iff]
    rcases hjl' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · have hs' : Q_dir.src ql = comp (p[p.length - 2]'(by omega)) := by rw [hQ.src_eq, hql, h1']
      have hd' : Q_dir.dst ql = i := by rw [hQ.dst_eq, hql, h2', hcy]
      rw [hs', hd']
      rcases hside_qf with ⟨hiA, hp1⟩ | ⟨hiA, hp1⟩
      · exact Or.inr ⟨fun hm => hp1 (hsame_side.mpr hm), hiA⟩
      · exact Or.inl ⟨hsame_side.mp hp1, hiA⟩
    · have hs' : Q_dir.src ql = i := by rw [hQ.src_eq, hql, h1', hcy]
      have hd' : Q_dir.dst ql = comp (p[p.length - 2]'(by omega)) := by rw [hQ.dst_eq, hql, h2']
      rw [hs', hd']
      rcases hside_qf with ⟨hiA, hp1⟩ | ⟨hiA, hp1⟩
      · exact Or.inl ⟨hiA, fun hm => hp1 (hsame_side.mpr hm)⟩
      · exact Or.inr ⟨hiA, hsame_side.mp hp1⟩
  have hql_mem : ql = q_o ∨ ql = q_i := (hcut.2.2.2 ql).mp hcr_ql
  by_cases hsame_q : qf = ql
  · have heq_e : e_f = e_l := hqf.symm.trans (congrArg edgeMap hsame_q |>.trans hql)
    have hxy : hL.vMap x = hL.vMap y := by
      subst heq_e
      rcases hjf with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> rcases hjl' with ⟨h3', h4'⟩ | ⟨h3', h4'⟩
      · exact absurd (by rw [← h3', h1', hcx]) hc_prev
      · exact h1'.symm.trans h3'
      · exact h2'.symm.trans h4'
      · exact absurd (by rw [← h4', h2', hcx]) hc_prev
    exact hL.vMap_inj hxy ▸ hxS
  · have hne_b1 : b ≠ b₁ := by
      intro hbb1; subst hbb1
      have hqi1_in : qi1 = q_o ∨ qi1 = q_i := huniq_oi qi1 hci1
        (Or.inr (by rw [hQ.dst_eq, ← hdi1]; exact (hL.vMap_range _).mpr ⟨L.dst a₁, rfl⟩))
      have hqi1_fl : qi1 = qf ∨ qi1 = ql := by
        rcases hqf_mem with rfl | rfl <;> rcases hql_mem with rfl | rfl
        · exact absurd rfl hsame_q
        · exact hqi1_in
        · exact hqi1_in.symm
        · exact absurd rfl hsame_q
      rcases hqi1_fl with h | h
      · exact hef_not (by simp [← hqf, h])
      · exact hel_not (by simp [← hql, h])
    have hne_b2 : b ≠ b₂ := by
      intro hbb2; subst hbb2
      have hqo2_in : qo2 = q_o ∨ qo2 = q_i := huniq_oi qo2 hco2
        (Or.inl (by rw [hQ.src_eq, ← hso2]; exact (hL.vMap_range _).mpr ⟨L.src a₂, rfl⟩))
      have hqo2_fl : qo2 = qf ∨ qo2 = ql := by
        rcases hqf_mem with rfl | rfl <;> rcases hql_mem with rfl | rfl
        · exact absurd rfl hsame_q
        · exact hqo2_in
        · exact hqo2_in.symm
        · exact absurd rfl hsame_q
      rcases hqo2_fl with h | h
      · exact hef_not (by simp [← hqf, h])
      · exact hel_not (by simp [← hql, h])
    obtain ⟨ab, hab⟩ := hL.shortcut_surj b hnt_b hi_cyc
    have hab1 : ab ≠ a₁ := fun h => hne_b1 (by rw [h, hk1] at hab; cases hab; rfl)
    have hab2 : ab ≠ a₂ := fun h => hne_b2 (by rw [h, hk2] at hab; cases hab; rfl)
    obtain ⟨_, qo_b, qi_b, _, hco_b, hci_b, hso_b, hdi_b⟩ := hL.shortcut_spec ab b hab
    have hqob : qo_b = q_o := by
      have hso_b' : Q_dir.src qo_b = i := by
        rw [hQ.src_eq, ← hso_b]; exact (hL.vMap_range _).mpr ⟨L.src ab, rfl⟩
      rcases huniq_oi qo_b hco_b (Or.inl hso_b') with h | h
      · exact h
      · exfalso; rw [h] at hso_b'; exact hQ.no_loop q_i (hso_b'.trans hdi.symm)
    have hqib : qi_b = q_i := by
      have hdi_b' : Q_dir.dst qi_b = i := by
        rw [hQ.dst_eq, ← hdi_b]; exact (hL.vMap_range _).mpr ⟨L.dst ab, rfl⟩
      rcases huniq_oi qi_b hci_b (Or.inr hdi_b') with h | h
      · exfalso; rw [h] at hdi_b'; exact hQ.no_loop q_o (hso.trans hdi_b'.symm)
      · exact h
    have hep_f : (qf = q_o → hL.vMap x = H_dir.src (edgeMap q_o)) ∧
        (qf = q_i → hL.vMap x = H_dir.dst (edgeMap q_i)) := by
      constructor
      · intro h; subst h
        rcases hjf with ⟨h1', _⟩ | ⟨_, h2'⟩
        · rw [hqf, h1']
        · exfalso; have := hQ.dst_eq qf; rw [hqf, h2', hcx] at this
          exact hQ.no_loop qf (hso.trans this.symm)
      · intro h; subst h
        rcases hjf with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exfalso; have := hQ.src_eq qf; rw [hqf, h1', hcx] at this
          exact hQ.no_loop qf (this.trans hdi.symm)
        · rw [hqf, h2']
    have hep_l : (ql = q_o → hL.vMap y = H_dir.src (edgeMap q_o)) ∧
        (ql = q_i → hL.vMap y = H_dir.dst (edgeMap q_i)) := by
      constructor
      · intro h; subst h
        rcases hjl' with ⟨_, h2'⟩ | ⟨h1', _⟩
        · exfalso; have := hQ.dst_eq ql; rw [hql, h2', hcy] at this
          exact hQ.no_loop ql (hso.trans this.symm)
        · rw [hql, h1']
      · intro h; subst h
        rcases hjl' with ⟨_, h2'⟩ | ⟨h1', _⟩
        · rw [hql, h2']
        · exfalso; have := hQ.src_eq ql; rw [hql, h1', hcy] at this
          exact hQ.no_loop ql (this.trans hdi.symm)
    rcases hqf_mem with rfl | rfl <;> rcases hql_mem with hql_eq | hql_eq
    · exact absurd hql_eq.symm hsame_q
    · have hx_src : L.src ab = x := hL.vMap_inj (by rw [hso_b, hqob, hep_f.1 rfl])
      have hy_dst : L.dst ab = y := hL.vMap_inj (by rw [hdi_b, hqib, hep_l.2 hql_eq])
      exact hy_dst ▸ (hno_cross_D' ab hab1 hab2).mp (hx_src ▸ hxS)
    · have hx_dst : L.dst ab = x := hL.vMap_inj (by rw [hdi_b, hqib, hep_f.2 rfl])
      have hy_src : L.src ab = y := hL.vMap_inj (by rw [hso_b, hqob, hep_l.1 hql_eq])
      exact hy_src ▸ (hno_cross_D' ab hab1 hab2).mpr (hx_dst ▸ hxS)
    · exact absurd hql_eq.symm hsame_q

/-- **Uniqueness of shortcut size-1 feedback arcs per 3-ECC**: at most one shortcut arc in `L(K_i)`
can be a size-1 feedback arc of `L(K_i)`. -/
theorem localDigraph_at_most_one_shortcut_feedback {H_dir : MultiDigraph}
    {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e} {Q_dir : MultiDigraph}
    {comp : Fin H_dir.n → Fin Q_dir.n} {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    {hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap} {hsc : H_dir.IsStronglyConnected}
    {T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)} {i : Fin Q_dir.n} {L : MultiDigraph}
    (hL : LocalDigraphSpec hQ hsc T i L)
    {a₁ a₂ : Fin L.m} {b₁ b₂ : Fin Q_dir.m}
    (hk1 : hL.arcKind a₁ = Sum.inr b₁) (hk2 : hL.arcKind a₂ = Sum.inr b₂)
    (hf1 : IsFeedbackArc L a₁) (hf2 : IsFeedbackArc L a₂) :
    a₁ = a₂ := by
  classical
  by_contra hne
  have hscL : L.IsStronglyConnected := hL.stronglyConnected
  let D' := L.EdgeOff {a₁, a₂}
  have hD'_sub1 : ∀ x y, D' x y → L.EdgeWithout a₁ x y := fun x y ⟨a, ha, hs, hd⟩ =>
    ⟨a, fun h => ha (by simp [h]), hs, hd⟩
  have hD'_sub2 : ∀ x y, D' x y → L.EdgeWithout a₂ x y := fun x y ⟨a, ha, hs, hd⟩ =>
    ⟨a, fun h => ha (by simp [h]), hs, hd⟩
  have hrt1 : ∀ {x y}, Relation.ReflTransGen D' x y →
      Relation.ReflTransGen (L.EdgeWithout a₁) x y := fun h =>
    Relation.ReflTransGen.mono hD'_sub1 _ _ h
  have hrt2 : ∀ {x y}, Relation.ReflTransGen D' x y →
      Relation.ReflTransGen (L.EdgeWithout a₂) x y := fun h =>
    Relation.ReflTransGen.mono hD'_sub2 _ _ h
  let u₁ := L.src a₁; let v₁ := L.dst a₁
  let u₂ := L.src a₂; let v₂ := L.dst a₂
  let S : Finset (Fin L.n) := Finset.univ.filter fun x => Relation.ReflTransGen D' v₁ x
  have hv1S : v₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  have hu1_not : u₁ ∉ S := fun hm => by
    have hr := hrt2 (Finset.mem_filter.mp hm).2
    have htr : Relation.TransGen (L.EdgeWithout a₂) v₁ v₁ :=
      Relation.TransGen.tail' hr ⟨a₁, hne, rfl, rfl⟩
    exact hf2.irrefl v₁ htr
  have hfirst_out : ∀ {x y}, Relation.ReflTransGen L.EdgeAll x y →
      ¬Relation.ReflTransGen D' x y →
      Relation.ReflTransGen D' x u₁ ∨ Relation.ReflTransGen D' x u₂ := by
    intro x y h hnot
    induction h with
    | refl => exact absurd .refl hnot
    | @tail b c _ hbc ih =>
      by_cases hxb : Relation.ReflTransGen D' x b
      · obtain ⟨a, hs, hd⟩ := hbc
        by_cases ha : a ∈ ({a₁, a₂} : Finset (Fin L.m))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact Or.inl (by dsimp only [u₁]; rw [hs]; exact hxb)
          · exact Or.inr (by dsimp only [u₂]; rw [hs]; exact hxb)
        · exact absurd (hxb.tail ⟨a, ha, hs, hd⟩) hnot
      · exact ih hxb
  have hlast_in : ∀ {x y}, Relation.ReflTransGen L.EdgeAll x y →
      ¬Relation.ReflTransGen D' x y →
      Relation.ReflTransGen D' v₁ y ∨ Relation.ReflTransGen D' v₂ y := by
    intro x y h hnot
    induction h with
    | refl => exact absurd .refl hnot
    | @tail b c _ hbc ih =>
      obtain ⟨a, hs, hd⟩ := hbc
      by_cases ha : a ∈ ({a₁, a₂} : Finset (Fin L.m))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact Or.inl (by dsimp only [v₁]; rw [hd])
        · exact Or.inr (by dsimp only [v₂]; rw [hd])
      · have hnot_b : ¬Relation.ReflTransGen D' x b := fun hxb =>
          hnot (hxb.tail ⟨a, ha, hs, hd⟩)
        rcases ih hnot_b with h1 | h2
        · exact Or.inl (h1.tail ⟨a, ha, hs, hd⟩)
        · exact Or.inr (h2.tail ⟨a, ha, hs, hd⟩)
  have hno_cross_D' : ∀ a : Fin L.m, a ≠ a₁ → a ≠ a₂ → (L.src a ∈ S ↔ L.dst a ∈ S) := by
    intro a ha1 ha2
    have hnot : a ∉ ({a₁, a₂} : Finset (Fin L.m)) := by simp [ha1, ha2]
    constructor
    · intro hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hs).2.tail ⟨a, hnot, rfl, rfl⟩⟩
    · intro hd
      by_contra hs
      have hnot_yx : ¬Relation.ReflTransGen D' (L.dst a) (L.src a) := fun h =>
        hf1.irrefl (L.src a) (Relation.TransGen.head' ⟨a, ha1, rfl, rfl⟩ (hrt1 h))
      rcases hfirst_out (hscL (L.dst a) (L.src a)) hnot_yx with hyu1 | hyu2
      · exact hu1_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hd).2.trans hyu1⟩)
      · have hnot_v1x : ¬Relation.ReflTransGen D' v₁ (L.src a) := fun h =>
          hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rcases hlast_in (hscL v₁ (L.src a)) hnot_v1x with hv1x | hv2x
        · exact hnot_v1x hv1x
        · have hcyc : Relation.TransGen (L.EdgeWithout a₁) v₂ v₂ :=
            Relation.TransGen.tail' ((hrt1 hv2x).tail ⟨a, ha1, rfl, rfl⟩ |>.trans (hrt1 hyu2))
              ⟨a₂, Ne.symm hne, rfl, rfl⟩
          exact hf1.irrefl v₂ hcyc
  obtain ⟨_, _, qi1, _, _, hci1, _, hdi1⟩ := hL.shortcut_spec a₁ b₁ hk1
  obtain ⟨_, qo2, _, _, hco2, _, hso2, _⟩ := hL.shortcut_spec a₂ b₂ hk2
  have h3_v1u1 : (H_dir.toMultiGraph hnl).ThreeEdgeConn (hL.vMap v₁) (hL.vMap u₁) :=
    (hQ.comp_eq_iff _ _).mp (((hL.vMap_range _).mpr ⟨v₁, rfl⟩).trans
      ((hL.vMap_range _).mpr ⟨u₁, rfl⟩).symm)
  obtain ⟨p, hhd, hlast, hch⟩ := walk_list_of_reflTransGen (h3_v1u1 (edgeMap qi1) (edgeMap qo2))
  have hinv_S : ∀ (n : ℕ) (x y : Fin L.n) (p : List (Fin H_dir.n)),
      p.length = n → p.head? = some (hL.vMap x) → p.getLast? = some (hL.vMap y) →
      (∀ k (hk : k + 1 < p.length),
        (H_dir.toMultiGraph hnl).AdjWithout {edgeMap qi1, edgeMap qo2}
          (p[k]'(by omega)) (p[k + 1]'hk)) →
      x ∈ S → y ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y p hlen hhd hlast hchain hxS
      by_cases h1 : p.length ≤ 1
      · cases p with
        | nil => simp at hhd
        | cons z rest =>
          cases rest with
          | nil =>
            simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhd hlast
            exact hL.vMap_inj (hhd.symm.trans hlast) ▸ hxS
          | cons _ _ => simp at h1
      · have hge2 : 2 ≤ p.length := by omega
        by_cases hmid : ∃ m, 0 < m ∧ ∃ hm : m + 1 < p.length, comp (p[m]'(by omega)) = i
        · obtain ⟨m, hm0, hm1, hcm⟩ := hmid
          obtain ⟨z, hz⟩ := (hL.vMap_range _).mp hcm
          let p1 := p.take (m + 1)
          let p2 := p.drop m
          have hp1_len : p1.length = m + 1 := List.length_take_of_le (by omega)
          have hp2_len : p2.length = p.length - m := List.length_drop
          have hp1_ne : p1 ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hp2_ne : p2 ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hp1_hd : p1.head? = some (hL.vMap x) := by
            cases p with
            | nil => simp at hhd
            | cons a r => simpa [p1] using hhd
          have hp1_last : p1.getLast? = some (hL.vMap z) := by
            rw [List.getLast?_eq_some_getLast hp1_ne]
            congr 1; simp [p1, List.getLast_eq_getElem, hp1_len, hz]
          have hp2_hd : p2.head? = some (hL.vMap z) := by
            rw [List.head?_eq_some_head hp2_ne]
            congr 1; simp [p2, List.head_eq_getElem_zero, hz]
          have hp2_last : p2.getLast? = some (hL.vMap y) := by
            dsimp only [p2]; rw [List.getLast?_drop]
            split_ifs
            · omega
            · exact hlast
          have hzS := ih p1.length (by omega) x z p1 rfl hp1_hd hp1_last (fun k hk => by
            have hk' : k + 1 < p.length := by omega
            simpa [p1, List.getElem_take] using hchain k hk') hxS
          exact ih p2.length (by omega) z y p2 rfl hp2_hd hp2_last (fun k hk => by
            have hk' : m + k + 1 < p.length := by omega
            simpa [p2, List.getElem_drop, Nat.add_assoc] using hchain (m + k) hk') hzS
        · push Not at hmid
          have hp0 : p[0]'(by omega) = hL.vMap x := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhd
            exact Option.some.inj hhd
          have hplast : p[p.length - 1]'(by omega) = hL.vMap y := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
            exact Option.some.inj hlast
          have hcx : comp (hL.vMap x) = i := (hL.vMap_range _).mpr ⟨x, rfl⟩
          have hcy : comp (hL.vMap y) = i := (hL.vMap_range _).mpr ⟨y, rfl⟩
          by_cases h2len : p.length = 2
          · obtain ⟨e, _, hj⟩ := hchain 0 (by omega)
            rw [hp0] at hj
            have h1' : p[1]'(by omega) = hL.vMap y := by
              have hidx : p.length - 1 = 1 := by omega
              simpa [hidx] using hplast
            rw [h1', toMultiGraph_joins_iff] at hj
            rcases hj with ⟨hs, hd⟩ | ⟨hs, hd⟩
            · obtain ⟨a, ha⟩ := hL.internal_surj e (hs ▸ hcx) (hd ▸ hcy)
              have ha1 : a ≠ a₁ := fun h => by rw [h, hk1] at ha; cases ha
              have ha2 : a ≠ a₂ := fun h => by rw [h, hk2] at ha; cases ha
              obtain ⟨has, had⟩ := hL.internal_spec a e ha
              have hx_eq : L.src a = x := hL.vMap_inj (has.trans hs)
              have hy_eq : L.dst a = y := hL.vMap_inj (had.trans hd)
              exact hy_eq ▸ (hno_cross_D' a ha1 ha2).mp (hx_eq ▸ hxS)
            · obtain ⟨a, ha⟩ := hL.internal_surj e (hs ▸ hcy) (hd ▸ hcx)
              have ha1 : a ≠ a₁ := fun h => by rw [h, hk1] at ha; cases ha
              have ha2 : a ≠ a₂ := fun h => by rw [h, hk2] at ha; cases ha
              obtain ⟨has, had⟩ := hL.internal_spec a e ha
              have hy_eq : L.src a = y := hL.vMap_inj (has.trans hs)
              have hx_eq : L.dst a = x := hL.vMap_inj (had.trans hd)
              exact hy_eq ▸ (hno_cross_D' a ha1 ha2).mpr (hx_eq ▸ hxS)
          · exact undirected_excursion_preserves_S hL hk1 hk2 hci1 hdi1 hco2 hso2
              hno_cross_D' (by omega) hp0 hplast hmid hchain hxS
  exact hu1_not (hinv_S p.length v₁ u₁ p rfl hhd hlast hch hv1S)

end Papers.arxiv_2605_13074
