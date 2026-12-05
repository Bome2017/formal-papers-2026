module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, "Trees with maximum
   $\sigma$-irregularity under a prescribed maximum degree 6", arXiv:2602.01262,
   https://arxiv.org/abs/2602.01262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01262.Suppression

import Mathlib.Data.Fintype.EquivFin

/-!
# Reverse Characterization of $TT^1_{\mathrm{opt}}(k)$

Path-spine isomorphism machinery and the sharp reverse characterization of $TT^1_{\mathrm{opt}}(k)$
(Lemma 4.7, lines 2236–2316 of `arXiv:2602.01262v1`) for Subsection 4.2 of Milan Bašić,
*Trees with maximum $\sigma$-irregularity under a prescribed maximum degree 6* (`arXiv:2602.01262`),
proved under standard Lean axioms.

## Main declarations

* `isMaxDegSixTree_penalty_zero_and_four_leaves_iff_iso_tt1Opt`: sharp reverse characterization of
  $TT^1_{\mathrm{opt}}(k)$ for all $k \ge 1$.
* `isMaxDegSixTree_penalty_zero_iff_iso_tt1Opt_of_le_three`: unconditional characterization for
  $1 \le k \le 3$ ($n \in \{7, 13, 19\}$).

## Source correspondence

* Lemma 4.7 (lines 2236–2316 of `arXiv:2602.01262v1`).
* Formalization note: for $k \ge 4$ ($n \ge 25$), $P(T) = 0$ alone admits trees whose degree-$6$
  spine is not a path (having a degree-$6$ vertex with at most three leaf neighbors); adding
  `HasAtLeastFourLeafNeighbors T` gives a sharp characterization for all $k \ge 1$ (see
  `Papers/arxiv_2602_01262/README.md`, Formalization Notes §4a).
-/

public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2602_01262

/-! ### Reverse Characterization of $TT^1_{\mathrm{opt}}(k)$ (Lemma 4.7) -/

section ReverseTT1Opt
variable {V : Type*}

private lemma penalty_zero_params [Fintype V] {k : ℕ} {T : SimpleGraph V} [DecidableRel T.Adj]
    (hcard : Fintype.card V = 6 * k + 1) (hT : IsMaxDegSixTree T) (hP : penalty T = 0) :
    (T.degreeCount 3 = 0 ∧ T.degreeCount 4 = 0 ∧ T.degreeCount 5 = 0 ∧
      T.degreeCount 6 = k ∧ T.degreeCount 2 = k - 1 ∧ T.degreeCount 1 = 4 * k + 2) ∧
      (∀ x y : V, T.Adj x y →
        (T.degree x = 1 ∧ T.degree y = 6) ∨ (T.degree x = 6 ∧ T.degree y = 1) ∨
        (T.degree x = 2 ∧ T.degree y = 6) ∨ (T.degree x = 6 ∧ T.degree y = 2)) := by
  have hm := penalty_eq_zero_iff.mp hP
  have hz : ∀ i j, (i, j) ∈ penaltyPairs → T.edgeDegreeCount i j = 0 := fun i j h ↦ hm (i, j) h
  have h3 := hT.handshake_deg_three; have h4 := hT.handshake_deg_four
  have h5 := hT.handshake_deg_five; have h1 := hT.handshake_deg_one
  have h2 := hT.handshake_deg_two; have h6 := hT.handshake_deg_six
  have hs := hT.sum_degreeCount_eq; have hd := hT.sum_mul_degreeCount_eq
  simp only [hz 1 2 (by simp), hz 1 3 (by simp), hz 1 4 (by simp), hz 1 5 (by simp),
    hz 2 2 (by simp), hz 2 3 (by simp), hz 2 4 (by simp), hz 2 5 (by simp),
    hz 3 3 (by simp), hz 3 4 (by simp), hz 3 5 (by simp), hz 3 6 (by simp),
    hz 4 4 (by simp), hz 4 5 (by simp), hz 4 6 (by simp), hz 5 5 (by simp),
    hz 5 6 (by simp), hz 6 6 (by simp), mul_zero, add_zero, zero_add] at h3 h4 h5 h1 h2 h6
  have hn345 : T.degreeCount 3 = 0 ∧ T.degreeCount 4 = 0 ∧ T.degreeCount 5 = 0 := by omega
  rw [hn345.1, hn345.2.1, hn345.2.2] at hs hd
  refine ⟨⟨hn345.1, hn345.2.1, hn345.2.2, by omega, by omega, by omega⟩, fun x y hxy ↦ ?_⟩
  let i := min (T.degree x) (T.degree y); let j := max (T.degree x) (T.degree y)
  have hix := hT.degree_mem_Icc x; have hiy := hT.degree_mem_Icc y
  have hij : 1 ≤ i ∧ i ≤ j ∧ j ≤ 6 := ⟨le_min hix.1 hiy.1, min_le_max, max_le hix.2 hiy.2⟩
  have hpos : 0 < T.edgeDegreeCount i j := by
    classical
    rw [SimpleGraph.edgeDegreeCount_def, Finset.card_pos]
    refine ⟨s(x, y), Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hxy, ?_⟩⟩
    change s(T.degree x, T.degree y) = s(i, j)
    rcases le_total (T.degree x) (T.degree y) with hle | hle <;> simp [i, j, hle, Sym2.eq_swap]
  have hpairs : (i, j) = (1, 6) ∨ (i, j) = (2, 6) := by
    by_contra hne; push Not at hne
    have := hz i j (mem_penaltyPairs.mpr ⟨hij.1, hij.2.1, hij.2.2, hne.1, hne.2⟩); omega
  rcases hpairs with hp | hp <;> obtain ⟨hi, hj⟩ := Prod.mk.inj hp <;>
    rcases le_total (T.degree x) (T.degree y) with hle | hle <;>
    simp only [i, j, min_eq_left, min_eq_right, max_eq_left, max_eq_right, hle] at hi hj <;>
    tauto

private def coreSixGraph [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] :
    SimpleGraph {v : V // T.degree v = 6} where
  Adj a b := a ≠ b ∧ ∃ z : V, T.degree z = 2 ∧ T.Adj a.1 z ∧ T.Adj z b.1
  symm := ⟨fun _ _ ⟨hne, z, hz, h1, h2⟩ ↦ ⟨hne.symm, z, hz, h2.symm, h1.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma deg_pathGraph_eq_ite {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (pathGraph k).degree i = (if i.1 = 0 then 0 else 1) + (if i.1 + 1 = k then 0 else 1) := by
  classical
  let L : Finset (Fin k) := if h : i.1 = 0 then ∅ else {⟨i.1 - 1, by omega⟩}
  let R : Finset (Fin k) := if h : i.1 + 1 = k then ∅ else {⟨i.1 + 1, by omega⟩}
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]; intro x hxL hxR
    dsimp only [L, R] at hxL hxR; split_ifs at hxL hxR <;> simp_all [Fin.ext_iff]
  have hset : (pathGraph k).neighborFinset i = L ∪ R := by
    ext ⟨m, hm⟩; dsimp only [L, R]
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_union]
    split_ifs <;> simp [Fin.ext_iff] <;> omega
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_union_of_disjoint hdisj]
  dsimp only [L, R]; split_ifs <;> simp

private lemma card_leafNeighbors_tt1Opt_even {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    ((tt1Opt k).leafNeighbors (Sum.inl ⟨2 * i.1 + 1, by omega⟩)).ncard =
      6 - ((if i.1 = 0 then 0 else 1) + (if i.1 + 1 = k then 0 else 1)) := by
  classical
  let v₀ : Fin (2 * k + 1) := ⟨2 * i.1 + 1, by omega⟩
  let nonLeaf := ((tt1Opt k).neighborFinset (Sum.inl v₀)).filter fun w ↦ (tt1Opt k).degree w ≠ 1
  have hpart : ((tt1Opt k).leafNeighbors (Sum.inl v₀)).ncard + #nonLeaf = 6 := by
    rw [ncard_leafNeighbors_eq_card_filter, Finset.card_filter_add_card_filter_not,
      card_neighborFinset_eq_degree, degree_tt1Opt_inl hk v₀,
      ite_eq_left_iff.mpr fun h ↦ absurd (by simp [v₀] : v₀.1 % 2 = 1) h]
  let L : Finset (Tt1Vert k) := if h : i.1 = 0 then ∅ else {Sum.inl ⟨2 * i.1, by omega⟩}
  let R : Finset (Tt1Vert k) := if h : i.1 + 1 = k then ∅ else {Sum.inl ⟨2 * i.1 + 2, by omega⟩}
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]; intro x hxL hxR
    dsimp only [L, R] at hxL hxR; split_ifs at hxL hxR <;> simp_all [Fin.ext_iff]
  have hset : nonLeaf = L ∪ R := by
    ext (u | p)
    · have hadj : (tt1Opt k).Adj (Sum.inl v₀) (Sum.inl u) ↔ (pathGraph (2 * k + 1)).Adj v₀ u := by
        rw [tt1Opt_def, attachPendants_adj_inl_inl]
      have hne1 : (if u.1 % 2 = 1 then 6 else if u.1 = 0 ∨ u.1 = 2 * k then 1 else 2) ≠ 1 ↔
          u.1 % 2 = 1 ∨ (u.1 ≠ 0 ∧ u.1 ≠ 2 * k) := by
        by_cases h1 : u.1 % 2 = 1 <;> by_cases h2 : u.1 = 0 <;>
          by_cases h3 : u.1 = 2 * k <;> simp_all
      dsimp only [nonLeaf, L, R]
      simp only [Finset.mem_filter, mem_neighborFinset, hadj, pathGraph_adj,
        degree_tt1Opt_inl hk u, hne1, Finset.mem_union]
      dsimp only [v₀]
      split_ifs with h0 h1 <;>
        simp only [Finset.notMem_empty, Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff,
          false_or, or_false] <;>
        first
        | exact ⟨fun h ↦ by omega, False.elim⟩
        | exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    · dsimp only [nonLeaf, L, R]
      simp only [Finset.mem_filter, mem_neighborFinset, degree_tt1Opt_inr, ne_eq,
        not_true_eq_false, and_false, Finset.mem_union]
      split_ifs <;> simp
  rw [hset, Finset.card_union_of_disjoint hdisj] at hpart
  dsimp only [L, R, v₀] at hpart
  split_ifs at hpart ⊢ <;>
    simp only [Finset.card_empty, Finset.card_singleton, Nat.zero_add] at hpart <;> omega

private lemma degTwo_mid_unique [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hTree : T.IsTree) {a b : {v : V // T.degree v = 6}} {z₁ z₂ : V} (hab : a ≠ b)
    (hz₁ : T.degree z₁ = 2) (ha1 : T.Adj a.1 z₁) (hb1 : T.Adj z₁ b.1)
    (hz₂ : T.degree z₂ = 2) (ha2 : T.Adj a.1 z₂) (hb2 : T.Adj z₂ b.1) : z₁ = z₂ := by
  have hne1 : a.1 ≠ z₁ := fun h ↦ by have := a.2; rw [h, hz₁] at this; omega
  have hne2 : a.1 ≠ z₂ := fun h ↦ by have := a.2; rw [h, hz₂] at this; omega
  have hne3 : z₁ ≠ b.1 := fun h ↦ by have := b.2; rw [← h, hz₁] at this; omega
  have hne4 : z₂ ≠ b.1 := fun h ↦ by have := b.2; rw [← h, hz₂] at this; omega
  have hab1 : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
  have hp₁ : (Walk.cons ha1 (Walk.cons hb1 Walk.nil)).IsPath := by simp [hne1, hne3, hab1]
  have hp₂ : (Walk.cons ha2 (Walk.cons hb2 Walk.nil)).IsPath := by simp [hne2, hne4, hab1]
  exact congrArg Walk.snd ((hTree.existsUnique_path a.1 b.1).unique hp₁ hp₂)

private lemma degTwo_endpoints [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (htwo_hub : ∀ x y : V, T.Adj x y → T.degree x = 2 → T.degree y = 6)
    (z : {z : V // T.degree z = 2}) :
    ∃ a b : {v : V // T.degree v = 6},
      (coreSixGraph T).Adj a b ∧ T.neighborFinset z.1 = {a.1, b.1} := by
  have hc2 : #(T.neighborFinset z.1) = 2 := by rw [card_neighborFinset_eq_degree, z.2]
  obtain ⟨a₀, b₀, hab₀, hset⟩ := Finset.card_eq_two.mp hc2
  have ha₀ : T.Adj z.1 a₀ := (T.mem_neighborFinset z.1 a₀).mp (hset ▸ Finset.mem_insert_self a₀ _)
  have hb₀ : T.Adj z.1 b₀ := (T.mem_neighborFinset z.1 b₀).mp
    (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨⟨a₀, htwo_hub z.1 a₀ ha₀ z.2⟩, ⟨b₀, htwo_hub z.1 b₀ hb₀ z.2⟩,
    ⟨fun h ↦ hab₀ (congrArg Subtype.val h), z.1, z.2, ha₀.symm, hb₀⟩, hset⟩

private lemma coreSixGraph_isTree [Fintype V] {k : ℕ} (hk : 1 ≤ k) {T : SimpleGraph V}
    [DecidableRel T.Adj] (hTree : T.IsTree) (hn6 : T.degreeCount 6 = k)
    (hn2 : T.degreeCount 2 = k - 1)
    (hadj_deg : ∀ x y : V, T.Adj x y →
      (T.degree x = 1 ∧ T.degree y = 6) ∨ (T.degree x = 6 ∧ T.degree y = 1) ∨
      (T.degree x = 2 ∧ T.degree y = 6) ∨ (T.degree x = 6 ∧ T.degree y = 2)) :
    (coreSixGraph T).IsTree := by
  classical
  let H := coreSixGraph T
  have htwo_hub : ∀ x y : V, T.Adj x y → T.degree x = 2 → T.degree y = 6 := fun x y hxy hx ↦ by
    rcases hadj_deg x y hxy with h | h | h | h <;> first | exact h.2 | omega
  have hcard6 : Fintype.card {v : V // T.degree v = 6} = k := by
    rw [Fintype.card_subtype, ← SimpleGraph.degreeCount_def, hn6]
  have hcard2 : Fintype.card {z : V // T.degree z = 2} = k - 1 := by
    rw [Fintype.card_subtype, ← SimpleGraph.degreeCount_def, hn2]
  have htwo_edge : ∀ z : {z : V // T.degree z = 2}, ∃ e ∈ H.edgeFinset,
      ∀ w : {v : V // T.degree v = 6}, w ∈ (e : Sym2 _) ↔ T.Adj z.1 w.1 := fun z ↦ by
    obtain ⟨a, b, hab, hset⟩ := degTwo_endpoints htwo_hub z
    refine ⟨s(a, b), mem_edgeFinset.mpr hab, fun w ↦ ?_⟩
    rw [Sym2.mem_iff, ← T.mem_neighborFinset, hset, Finset.mem_insert, Finset.mem_singleton,
      Subtype.ext_iff, Subtype.ext_iff]
  choose f hf_mem hf_iff using htwo_edge
  have hedgeH : #H.edgeFinset = k - 1 := by
    rw [← hcard2, ← Finset.card_univ]
    refine Eq.symm (Finset.card_bij (fun z _ ↦ f z) (fun z _ ↦ hf_mem z) ?_ ?_)
    · intro z₁ _ z₂ _ heq
      obtain ⟨u, v, huv_eq⟩ : ∃ u v, s(u, v) = f z₁ := by
        induction f z₁ using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
      have hf1 := hf_mem z₁; rw [← huv_eq, mem_edgeFinset] at hf1
      exact Subtype.ext (degTwo_mid_unique hTree hf1.1 z₁.2
        ((hf_iff z₁ u).mp (huv_eq ▸ Sym2.mem_mk_left u v)).symm
        ((hf_iff z₁ v).mp (huv_eq ▸ Sym2.mem_mk_right u v)) z₂.2
        ((hf_iff z₂ u).mp (heq ▸ huv_eq ▸ Sym2.mem_mk_left u v)).symm
        ((hf_iff z₂ v).mp (heq ▸ huv_eq ▸ Sym2.mem_mk_right u v)))
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      have huv : H.Adj u v := mem_edgeFinset.mp he; obtain ⟨z, hz2, huz, hzv⟩ := huv.2
      refine ⟨⟨z, hz2⟩, Finset.mem_univ _, ?_⟩
      have hu : u ∈ (f ⟨z, hz2⟩ : Sym2 _) := (hf_iff _ u).mpr huz.symm
      have hv : v ∈ (f ⟨z, hz2⟩ : Sym2 _) := (hf_iff _ v).mpr hzv
      obtain ⟨a, b, hab⟩ : ∃ a b, s(a, b) = f ⟨z, hz2⟩ := by
        induction f ⟨z, hz2⟩ using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
      rw [← hab] at hu hv ⊢
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl <;>
        first | exact (huv.1 rfl).elim | exact rfl | exact Sym2.eq_swap
  have hconnH : H.Connected := by
    have : Nonempty {v : V // T.degree v = 6} := Fintype.card_pos_iff.mp (by omega)
    refine Connected.mk fun a b ↦ ?_
    obtain ⟨p, hp⟩ := hTree.connected.exists_isPath a.1 b.1
    suffices ∀ (n : ℕ) (u₀ : V) (hu₀ : T.degree u₀ = 6) (w : T.Walk u₀ b.1),
        w.length ≤ n → w.IsPath → H.Reachable ⟨u₀, hu₀⟩ b from this p.length a.1 a.2 p le_rfl hp
    intro n; induction n with
    | zero =>
      intro u₀ hu₀ w hw _
      obtain rfl := (Walk.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)).eq; rfl
    | succ n ih =>
      intro u₀ hu₀ w hw hwp
      cases w with
      | nil => rfl
      | @cons _ z _ h1 w1 =>
        cases w1 with
        | nil => rcases hadj_deg u₀ b.1 h1 with h | h | h | h <;> have := b.2 <;> omega
        | @cons _ x _ h2 w2 =>
          have hux_ne : u₀ ≠ x := fun h ↦ (List.nodup_cons.mp hwp.support_nodup).1
            (List.mem_cons.mpr (Or.inr (h ▸ w2.start_mem_support)))
          have hz2 : T.degree z = 2 := by
            rcases hadj_deg u₀ z h1 with h | h | h | h
            · omega
            · obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp h.2
              exact absurd ((huniq u₀ h1.symm).trans (huniq x h2).symm) hux_ne
            · omega
            · exact h.2
          have hx6 : T.degree x = 6 := htwo_hub z x h2 hz2
          exact (Adj.reachable (G := H) ⟨fun h ↦ hux_ne (congrArg Subtype.val h),
            z, hz2, h1, h2⟩).trans (ih x hx6 w2 (by simp at hw; omega) hwp.of_cons.of_cons)
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card, hcard6, hedgeH]
  exact ⟨hconnH, by omega⟩

private lemma coreSixGraph_degree_eq_card_nonLeaf [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel (coreSixGraph T).Adj]
    (htwo_hub : ∀ x y : V, T.Adj x y → T.degree x = 2 → T.degree y = 6)
    (hmid_uniq : ∀ {a b : {v : V // T.degree v = 6}} {z₁ z₂ : V},
      a ≠ b → T.degree z₁ = 2 → T.Adj a.1 z₁ → T.Adj z₁ b.1 →
      T.degree z₂ = 2 → T.Adj a.1 z₂ → T.Adj z₂ b.1 → z₁ = z₂)
    (hadj_deg : ∀ x y : V, T.Adj x y →
      (T.degree x = 1 ∧ T.degree y = 6) ∨ (T.degree x = 6 ∧ T.degree y = 1) ∨
      (T.degree x = 2 ∧ T.degree y = 6) ∨ (T.degree x = 6 ∧ T.degree y = 2))
    (v : {v : V // T.degree v = 6}) :
    (coreSixGraph T).degree v = #((T.neighborFinset v.1).filter fun w ↦ T.degree w ≠ 1) := by
  classical
  let H := coreSixGraph T
  have hex_z : ∀ b ∈ H.neighborFinset v,
      ∃ z : V, T.degree z = 2 ∧ T.Adj v.1 z ∧ T.Adj z b.1 := fun b hb ↦
    ((H.mem_neighborFinset v b).mp hb).2
  choose zf hzf using hex_z
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun b hb ↦ zf b hb) ?_ ?_ ?_
  · intro b hb; rw [Finset.mem_filter, mem_neighborFinset]
    exact ⟨(hzf b hb).2.1, by rw [(hzf b hb).1]; omega⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    have hne1 : b₁.1 ≠ v.1 := fun h ↦
      (H.ne_of_adj ((H.mem_neighborFinset v b₁).mp hb₁)).symm (Subtype.ext h)
    have hne2 : b₂.1 ≠ v.1 := fun h ↦
      (H.ne_of_adj ((H.mem_neighborFinset v b₂).mp hb₂)).symm (Subtype.ext h)
    have hset : T.neighborFinset (zf b₁ hb₁) = {v.1, b₁.1} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [T.mem_neighborFinset]
        rcases hw with rfl | rfl <;> [exact (hzf b₁ hb₁).2.1.symm; exact (hzf b₁ hb₁).2.2]
      · rw [card_neighborFinset_eq_degree, (hzf b₁ hb₁).1, Finset.card_pair hne1.symm]
    have hzb2 : b₂.1 ∈ T.neighborFinset (zf b₁ hb₁) := by
      rw [T.mem_neighborFinset, heq]; exact (hzf b₂ hb₂).2.2
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hzb2
    exact Subtype.ext (hzb2.resolve_left hne2).symm
  · intro z hz; rw [Finset.mem_filter, mem_neighborFinset] at hz
    have hz2 : T.degree z = 2 := by
      rcases hadj_deg v.1 z hz.1 with h | h | h | h
      · have := v.2; omega
      · exact absurd h.2 hz.2
      · have := v.2; omega
      · exact h.2
    obtain ⟨a, b, hab, hset⟩ := degTwo_endpoints htwo_hub ⟨z, hz2⟩
    have hzv : v.1 ∈ T.neighborFinset z := (T.mem_neighborFinset z v.1).mpr hz.1.symm
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hzv
    rcases hzv with hva | hvb
    · have hv_eq : v = a := Subtype.ext hva
      have hbv : b ∈ H.neighborFinset v := (H.mem_neighborFinset v b).mpr (hv_eq ▸ hab)
      exact ⟨b, hbv, hmid_uniq (hv_eq ▸ hab).1 (hzf b hbv).1 (hzf b hbv).2.1 (hzf b hbv).2.2
        hz2 hz.1 ((T.mem_neighborFinset z b.1).mp
          (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
    · have hv_eq : v = b := Subtype.ext hvb
      have hav : a ∈ H.neighborFinset v := (H.mem_neighborFinset v a).mpr (hv_eq ▸ hab.symm)
      exact ⟨a, hav, hmid_uniq (hv_eq ▸ hab.symm).1 (hzf a hav).1 (hzf a hav).2.1 (hzf a hav).2.2
        hz2 hz.1 ((T.mem_neighborFinset z a.1).mp (hset ▸ Finset.mem_insert_self _ _))⟩

private def spineLeafModel (k : ℕ) (L : Fin k → Type*) :
    SimpleGraph (Fin k ⊕ Fin (k - 1) ⊕ Σ i : Fin k, L i) where
  Adj a b := match a, b with
    | Sum.inl i, Sum.inr (Sum.inl j) | Sum.inr (Sum.inl j), Sum.inl i =>
        i.1 = j.1 ∨ i.1 = j.1 + 1
    | Sum.inl i, Sum.inr (Sum.inr ⟨i', _⟩) | Sum.inr (Sum.inr ⟨i', _⟩), Sum.inl i => i = i'
    | _, _ => False
  symm := ⟨by rintro (i | j | ⟨i, _⟩) (i' | j' | ⟨i', _⟩) h <;> simp only at h ⊢ <;> exact h⟩
  loopless := ⟨by rintro (i | j | ⟨i, _⟩) h <;> exact h⟩

private def spineLeafModelCongr {k : ℕ} {L₁ L₂ : Fin k → Type*} (φ : ∀ i, L₁ i ≃ L₂ i) :
    spineLeafModel k L₁ ≃g spineLeafModel k L₂ where
  toEquiv :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight φ))
  map_rel_iff' := by rintro (i | j | ⟨i, _⟩) (i' | j' | ⟨i', _⟩) <;> rfl

private lemma tt1Opt_iso_spineLeafModel {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (tt1Opt k ≃g spineLeafModel k
      fun i : Fin k ↦ (tt1Opt k).leafNeighbors (Sum.inl ⟨2 * i.1 + 1, by omega⟩)) := by
  classical
  let L : Fin k → Set (Tt1Vert k) :=
    fun i ↦ (tt1Opt k).leafNeighbors (Sum.inl ⟨2 * i.1 + 1, by omega⟩)
  let eqv : Tt1Vert k ≃ (Fin k ⊕ Fin (k - 1) ⊕ Σ i : Fin k, L i) :=
    { toFun := fun
        | Sum.inl m =>
          if hm1 : m.1 % 2 = 1 then Sum.inl ⟨m.1 / 2, by omega⟩
          else if hm0 : m.1 = 0 then
            Sum.inr (Sum.inr ⟨⟨0, hk⟩, ⟨Sum.inl m, SimpleGraph.mem_leafNeighbors_iff.mpr
              ⟨by rw [tt1Opt_def, attachPendants_adj_inl_inl, pathGraph_adj]; right; dsimp; omega,
               SimpleGraph.isLeaf_iff_degree_eq_one.mpr
                 (by rw [degree_tt1Opt_inl hk m]; simp [hm0])⟩⟩⟩)
          else if hmk : m.1 = 2 * k then
            Sum.inr (Sum.inr ⟨⟨k - 1, by omega⟩, ⟨Sum.inl m, SimpleGraph.mem_leafNeighbors_iff.mpr
              ⟨by rw [tt1Opt_def, attachPendants_adj_inl_inl, pathGraph_adj]; left; dsimp; omega,
               SimpleGraph.isLeaf_iff_degree_eq_one.mpr
                 (by rw [degree_tt1Opt_inl hk m]; simp [hmk])⟩⟩⟩)
          else Sum.inr (Sum.inl ⟨m.1 / 2 - 1, by omega⟩)
        | Sum.inr ⟨v, r⟩ =>
          have hv1 : v.1 % 2 = 1 := by
            have hpos := (Fin.pos r).ne'; rw [tt1PendantCount_apply] at hpos
            split_ifs at hpos with h <;> [exact h; exact (hpos rfl).elim]
          Sum.inr (Sum.inr ⟨⟨v.1 / 2, by omega⟩, ⟨Sum.inr ⟨v, r⟩,
            SimpleGraph.mem_leafNeighbors_iff.mpr
              ⟨by rw [tt1Opt_def, attachPendants_adj_inl_inr]; ext; dsimp only; omega,
               SimpleGraph.isLeaf_iff_degree_eq_one.mpr (degree_tt1Opt_inr k ⟨v, r⟩)⟩⟩⟩)
      invFun := fun
        | Sum.inl i => Sum.inl ⟨2 * i.1 + 1, by omega⟩
        | Sum.inr (Sum.inl j) => Sum.inl ⟨2 * j.1 + 2, by omega⟩
        | Sum.inr (Sum.inr ⟨_, ⟨w, _⟩⟩) => w
      left_inv := by
        rintro (m | ⟨v, r⟩)
        · dsimp only
          split_ifs with hm1 hm0 hmk
          · exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
          · rfl
          · rfl
          · exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
        · rfl
      right_inv := by
        rintro (i | j | ⟨i, ⟨w, hw⟩⟩)
        · simp only [show (2 * i.1 + 1) % 2 = 1 by omega, ↓reduceDIte]
          exact congrArg Sum.inl (Fin.ext (by simp; omega))
        · simp only [show (2 * j.1 + 2) % 2 ≠ 1 by omega, ↓reduceDIte,
            show 2 * j.1 + 2 ≠ 0 by omega, show 2 * j.1 + 2 ≠ 2 * k by omega]
          exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by simp))
        · have hwm := SimpleGraph.mem_leafNeighbors_iff.mp hw
          rw [SimpleGraph.isLeaf_iff_degree_eq_one] at hwm
          rcases w with m | ⟨v, r⟩
          · have hadj := hwm.1; rw [tt1Opt_def, attachPendants_adj_inl_inl, pathGraph_adj] at hadj
            have hdeg := hwm.2; rw [degree_tt1Opt_inl hk m] at hdeg
            have hm0k : m.1 = 0 ∨ m.1 = 2 * k := by
              by_cases h1 : m.1 % 2 = 1 <;> by_cases h2 : m.1 = 0 <;>
                by_cases h3 : m.1 = 2 * k <;> simp_all
            dsimp only at hadj
            rcases hm0k with hm0 | hmk
            · obtain rfl : i = ⟨0, hk⟩ := Fin.ext (by dsimp only; omega)
              simp only [hm0, ↓reduceDIte]; rfl
            · obtain rfl : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              simp only [hmk, show (2 * k) % 2 ≠ 1 by omega, show 2 * k ≠ 0 by omega, ↓reduceDIte]
          · have hadj := hwm.1; rw [tt1Opt_def, attachPendants_adj_inl_inr] at hadj
            have hv1 : v.1 % 2 = 1 := by
              have hpos := (Fin.pos r).ne'; rw [tt1PendantCount_apply] at hpos
              split_ifs at hpos with h <;> [exact h; exact (hpos rfl).elim]
            have hvk : v.1 / 2 < k := by have := v.2; omega
            have hv : v.1 = 2 * i.1 + 1 := (congrArg Fin.val hadj).symm
            obtain rfl : i = ⟨v.1 / 2, hvk⟩ := Fin.ext (by dsimp only; omega)
            rfl }
  have hW6 : ∀ i : Fin k, (tt1Opt k).degree (eqv.symm (Sum.inl i)) = 6 := fun i ↦ by
    dsimp [eqv]; rw [degree_tt1Opt_inl hk]; simp [show (2 * i.1 + 1) % 2 = 1 by omega]
  have hW2 : ∀ j : Fin (k - 1), (tt1Opt k).degree (eqv.symm (Sum.inr (Sum.inl j))) = 2 :=
    fun j ↦ by
      have := j.2; dsimp [eqv]; rw [degree_tt1Opt_inl hk]
      have h3 : 2 * j.1 + 2 ≠ 2 * k := by omega
      simp [h3]
  have hW1 : ∀ (i : Fin k) (w : L i),
      (tt1Opt k).degree (eqv.symm (Sum.inr (Sum.inr ⟨i, w⟩))) = 1 := fun _ w ↦
    SimpleGraph.isLeaf_iff_degree_eq_one.mp (SimpleGraph.mem_leafNeighbors_iff.mp w.2).2
  have hbad_opt : ∀ x y : Tt1Vert k,
      ((tt1Opt k).degree x = 6 ↔ (tt1Opt k).degree y = 6) → ¬(tt1Opt k).Adj x y :=
    fun x y hiff hadj ↦ by
      have hp := adj_degree_pair_tt1Opt hk hadj
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hp
      rcases hp with (⟨hx, hy⟩ | ⟨hx, hy⟩) | (⟨hx, hy⟩ | ⟨hx, hy⟩) <;>
        [rw [hx, hy] at hiff; rw [hx, hy] at hiff; rw [hx, hy] at hiff; rw [hx, hy] at hiff] <;>
        simp at hiff
  have h_hub_mid : ∀ (i : Fin k) (j : Fin (k - 1)),
      (tt1Opt k).Adj (eqv.symm (Sum.inl i)) (eqv.symm (Sum.inr (Sum.inl j))) ↔
        i.1 = j.1 ∨ i.1 = j.1 + 1 := fun i j ↦ by
    dsimp [eqv]; rw [tt1Opt_def, attachPendants_adj_inl_inl, pathGraph_adj]; dsimp only
    constructor
    · rintro (h | h) <;> omega
    · rintro (h | h) <;> [left; right] <;> omega
  have h_hub_leaf : ∀ (i i' : Fin k) (w' : L i'),
      (tt1Opt k).Adj (eqv.symm (Sum.inl i)) (eqv.symm (Sum.inr (Sum.inr ⟨i', w'⟩))) ↔ i = i' := by
    rintro i i' ⟨w', hw'⟩
    have hwm := SimpleGraph.mem_leafNeighbors_iff.mp hw'
    rw [SimpleGraph.isLeaf_iff_degree_eq_one] at hwm
    dsimp [eqv]
    refine ⟨fun h ↦ ?_, fun hi ↦ hi ▸ hwm.1⟩
    rcases w' with m | ⟨v, r⟩
    · have hdeg := hwm.2; rw [degree_tt1Opt_inl hk m] at hdeg
      have hm0k : m.1 = 0 ∨ m.1 = 2 * k := by
        by_cases h1 : m.1 % 2 = 1 <;> by_cases h2 : m.1 = 0 <;>
          by_cases h3 : m.1 = 2 * k <;> simp_all
      rw [tt1Opt_def, attachPendants_adj_inl_inl, pathGraph_adj] at h
      have h1 := hwm.1; rw [tt1Opt_def, attachPendants_adj_inl_inl, pathGraph_adj] at h1
      dsimp only at h h1; ext; omega
    · rw [tt1Opt_def, attachPendants_adj_inl_inr] at h
      have h1 := hwm.1; rw [tt1Opt_def, attachPendants_adj_inl_inr] at h1
      ext; have := congrArg Fin.val h; have := congrArg Fin.val h1; dsimp only at *; omega
  let eInv : spineLeafModel k (fun i : Fin k ↦ L i) ≃g tt1Opt k :=
    { toEquiv := eqv.symm
      map_rel_iff' := by
        rintro (i | j | ⟨i, w⟩) (i' | j' | ⟨i', w'⟩)
        · exact iff_of_false (hbad_opt _ _ (by simp [hW6])) id
        · exact h_hub_mid i j'
        · exact h_hub_leaf i i' w'
        · rw [(tt1Opt k).adj_comm]; exact h_hub_mid i' j
        · exact iff_of_false (hbad_opt _ _ (by simp [hW2])) id
        · exact iff_of_false (hbad_opt _ _ (by simp [hW2, hW1])) id
        · rw [(tt1Opt k).adj_comm]; exact h_hub_leaf i' i w
        · exact iff_of_false (hbad_opt _ _ (by simp [hW1, hW2])) id
        · exact iff_of_false (hbad_opt _ _ (by simp [hW1])) id }
  exact ⟨eInv.symm⟩

private lemma nonempty_iso_tt1Opt_of_params [Fintype V]
    {k : ℕ} (hk : 1 ≤ k) {T : SimpleGraph V} [DecidableRel T.Adj]
    (hcard : Fintype.card V = 6 * k + 1) (hT : IsMaxDegSixTree T) (hP : penalty T = 0)
    (hL : HasAtLeastFourLeafNeighbors T) :
    Nonempty (T ≃g tt1Opt k) := by
  classical
  obtain ⟨⟨_, _, _, hn6, hn2, _⟩, hadj_deg⟩ := penalty_zero_params hcard hT hP
  have hdeg_mem : ∀ v : V, T.degree v = 1 ∨ T.degree v = 2 ∨ T.degree v = 6 := fun v ↦ by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (show 0 < #(T.neighborFinset v) by
        rw [card_neighborFinset_eq_degree]; exact (hT.degree_mem_Icc v).1)
    rcases hadj_deg v w ((T.mem_neighborFinset v w).mp hw) with h | h | h | h <;> simp [h.1]
  have hleaf_hub : ∀ x y : V, T.Adj x y → T.degree x = 1 → T.degree y = 6 := fun x y hxy hx ↦ by
    rcases hadj_deg x y hxy with h | h | h | h <;> first | exact h.2 | omega
  have htwo_hub : ∀ x y : V, T.Adj x y → T.degree x = 2 → T.degree y = 6 := fun x y hxy hx ↦ by
    rcases hadj_deg x y hxy with h | h | h | h <;> first | exact h.2 | omega
  let H := coreSixGraph T
  have hcard6 : Fintype.card {v : V // T.degree v = 6} = k := by
    rw [Fintype.card_subtype, ← SimpleGraph.degreeCount_def, hn6]
  have hmid_uniq : ∀ {a b : {v : V // T.degree v = 6}} {z₁ z₂ : V},
      a ≠ b → T.degree z₁ = 2 → T.Adj a.1 z₁ → T.Adj z₁ b.1 →
      T.degree z₂ = 2 → T.Adj a.1 z₂ → T.Adj z₂ b.1 → z₁ = z₂ := fun hab hz1 ha1 hb1 hz2 ha2 hb2 ↦
    degTwo_mid_unique hT.isTree hab hz1 ha1 hb1 hz2 ha2 hb2
  have htreeH : H.IsTree := coreSixGraph_isTree hk hT.isTree hn6 hn2 hadj_deg
  have hdegH : ∀ a : {v : V // T.degree v = 6}, H.degree a ≤ 2 := fun a ↦ by
    have hpart : (T.leafNeighbors a.1).ncard +
        #((T.neighborFinset a.1).filter fun w ↦ T.degree w ≠ 1) = 6 := by
      rw [ncard_leafNeighbors_eq_card_filter, Finset.card_filter_add_card_filter_not,
        card_neighborFinset_eq_degree, a.2]
    have h4 := hasAtLeastFourLeafNeighbors_iff.mp hL a.1 a.2
    rw [coreSixGraph_degree_eq_card_nonLeaf htwo_hub hmid_uniq hadj_deg a]; omega
  obtain ⟨e⟩ := htreeH.nonempty_iso_pathGraph_of_degree_le_two hdegH
  rw [hcard6] at e
  have hadj_mid : ∀ j : Fin (k - 1),
      H.Adj (e.symm ⟨j.1, by omega⟩) (e.symm ⟨j.1 + 1, by omega⟩) := fun j ↦ by
    rw [← e.symm.map_adj_iff.symm, pathGraph_adj]; left; rfl
  let midVert : Fin (k - 1) → {z : V // T.degree z = 2} := fun j ↦
    ⟨(hadj_mid j).2.choose, (hadj_mid j).2.choose_spec.1⟩
  have hmid_adj : ∀ j : Fin (k - 1),
      T.Adj (e.symm ⟨j.1, by omega⟩).1 (midVert j).1 ∧
        T.Adj (midVert j).1 (e.symm ⟨j.1 + 1, by omega⟩).1 := fun j ↦
    (hadj_mid j).2.choose_spec.2
  have hmid_nbr : ∀ (j : Fin (k - 1)) (y : {v : V // T.degree v = 6}),
      T.Adj (midVert j).1 y.1 ↔ (e y).1 = j.1 ∨ (e y).1 = j.1 + 1 := fun j y ↦ by
    let a := e.symm ⟨j.1, by omega⟩; let b := e.symm ⟨j.1 + 1, by omega⟩
    have hset : T.neighborFinset (midVert j).1 = {a.1, b.1} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [T.mem_neighborFinset]; rcases hw with rfl | rfl <;>
          [exact (hmid_adj j).1.symm; exact (hmid_adj j).2]
      · rw [card_neighborFinset_eq_degree, (midVert j).2,
          Finset.card_pair (fun h ↦ (hadj_mid j).1 (Subtype.ext h))]
    rw [← T.mem_neighborFinset, hset, Finset.mem_insert, Finset.mem_singleton, ← Subtype.ext_iff,
      ← Subtype.ext_iff, e.eq_symm_apply, e.eq_symm_apply, Fin.ext_iff, Fin.ext_iff]
  have hmid_idx : ∀ z : {z : V // T.degree z = 2}, ∃ j : Fin (k - 1), midVert j = z := fun z ↦ by
    obtain ⟨a, b, hab, hset⟩ := degTwo_endpoints htwo_hub z
    have hpath := (SimpleGraph.Iso.adj_iff_of_pathGraph e a b).mp hab
    have hmin_lt : min (e a).1 (e b).1 < k - 1 := by omega
    let j : Fin (k - 1) := ⟨min (e a).1 (e b).1, hmin_lt⟩
    refine ⟨j, Subtype.ext ?_⟩
    have ha_adj : T.Adj z.1 a.1 :=
      (T.mem_neighborFinset z.1 a.1).mp (hset ▸ Finset.mem_insert_self _ _)
    have hb_adj : T.Adj z.1 b.1 :=
      (T.mem_neighborFinset z.1 b.1).mp
        (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases hpath with h1 | h1
    · have ha_eq : a = e.symm ⟨j.1, by omega⟩ :=
        (e.symm_apply_eq.mpr (Fin.ext (by dsimp [j]; omega))).symm
      have hb_eq : b = e.symm ⟨j.1 + 1, by omega⟩ :=
        (e.symm_apply_eq.mpr (Fin.ext (by dsimp [j]; omega))).symm
      exact hmid_uniq hab.1 (midVert j).2 (ha_eq ▸ (hmid_adj j).1) (hb_eq ▸ (hmid_adj j).2)
        z.2 ha_adj.symm hb_adj
    · have hb_eq : b = e.symm ⟨j.1, by omega⟩ :=
        (e.symm_apply_eq.mpr (Fin.ext (by dsimp [j]; omega))).symm
      have ha_eq : a = e.symm ⟨j.1 + 1, by omega⟩ :=
        (e.symm_apply_eq.mpr (Fin.ext (by dsimp [j]; omega))).symm
      exact hmid_uniq hab.1.symm (midVert j).2 (hb_eq ▸ (hmid_adj j).1) (ha_eq ▸ (hmid_adj j).2)
        z.2 hb_adj.symm ha_adj
  have hmid_inj : Function.Injective midVert := fun j₁ j₂ heq ↦ by
    have h1 := (hmid_nbr j₁ (e.symm ⟨j₁.1, by omega⟩)).mpr (Or.inl (by simp))
    have h2 := (hmid_nbr j₁ (e.symm ⟨j₁.1 + 1, by omega⟩)).mpr (Or.inr (by simp))
    rw [heq, hmid_nbr j₂, e.apply_symm_apply] at h1 h2
    ext; simp only at h1 h2; omega
  let eMid : {z : V // T.degree z = 2} ≃ Fin (k - 1) :=
    (Equiv.ofBijective midVert ⟨hmid_inj, fun z ↦ hmid_idx z⟩).symm
  let leafHub : {ℓ : V // T.degree ℓ = 1} → {v : V // T.degree v = 6} := fun ℓ ↦
    ⟨(degree_eq_one_iff_existsUnique_adj.mp ℓ.2).choose,
      hleaf_hub ℓ.1 _ (degree_eq_one_iff_existsUnique_adj.mp ℓ.2).choose_spec.1 ℓ.2⟩
  have hleafHub_adj : ∀ (ℓ : {ℓ : V // T.degree ℓ = 1}) (y : V),
      T.Adj ℓ.1 y ↔ y = (leafHub ℓ).1 := fun ℓ y ↦
    let h := (degree_eq_one_iff_existsUnique_adj.mp ℓ.2).choose_spec
    ⟨fun hy ↦ h.2 y hy, fun hy ↦ hy ▸ h.1⟩
  have hcard_leaf : ∀ i : Fin k,
      (T.leafNeighbors (e.symm i).1).ncard =
        ((tt1Opt k).leafNeighbors (Sum.inl ⟨2 * i.1 + 1, by omega⟩)).ncard := fun i ↦ by
    have hpart : (T.leafNeighbors (e.symm i).1).ncard +
        #((T.neighborFinset (e.symm i).1).filter fun w ↦ T.degree w ≠ 1) = 6 := by
      rw [ncard_leafNeighbors_eq_card_filter, Finset.card_filter_add_card_filter_not,
        card_neighborFinset_eq_degree, (e.symm i).2]
    have hdeg_v : H.degree (e.symm i) = (pathGraph k).degree i := by simp
    rw [card_leafNeighbors_tt1Opt_even hk i, ← deg_pathGraph_eq_ite hk i, ← hdeg_v,
      coreSixGraph_degree_eq_card_nonLeaf htwo_hub hmid_uniq hadj_deg (e.symm i)]; omega
  let φ : ∀ i : Fin k, T.leafNeighbors (e.symm i).1 ≃
      (tt1Opt k).leafNeighbors (Sum.inl ⟨2 * i.1 + 1, by omega⟩) := fun i ↦
    Fintype.equivOfCardEq (by
      simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using hcard_leaf i)
  let VPart := Fin k ⊕ Fin (k - 1) ⊕ Σ i : Fin k, T.leafNeighbors (e.symm i).1
  let equivT : V ≃ VPart :=
    { toFun := fun x ↦
        if h6 : T.degree x = 6 then Sum.inl (e ⟨x, h6⟩)
        else if h2 : T.degree x = 2 then Sum.inr (Sum.inl (eMid ⟨x, h2⟩))
        else
          have h1 : T.degree x = 1 := (hdeg_mem x).resolve_right (not_or.mpr ⟨h2, h6⟩)
          let i := e (leafHub ⟨x, h1⟩)
          Sum.inr (Sum.inr ⟨i, ⟨x, SimpleGraph.mem_leafNeighbors_iff.mpr
            ⟨by rw [e.symm_apply_apply]; exact ((hleafHub_adj ⟨x, h1⟩ _).mpr rfl).symm,
             SimpleGraph.isLeaf_iff_degree_eq_one.mpr h1⟩⟩⟩)
      invFun := fun
        | Sum.inl i => (e.symm i).1
        | Sum.inr (Sum.inl j) => (midVert j).1
        | Sum.inr (Sum.inr ⟨_, ⟨ℓ, _⟩⟩) => ℓ
      left_inv := fun x ↦ by
        dsimp only; split_ifs with h6 h2
        · exact congrArg Subtype.val (e.symm_apply_apply ⟨x, h6⟩)
        · exact congrArg Subtype.val (eMid.symm_apply_apply ⟨x, h2⟩)
        · rfl
      right_inv := by
        rintro (i | j | ⟨i, ⟨ℓ, hℓ⟩⟩)
        · have h6 : T.degree (e.symm i).1 = 6 := (e.symm i).2
          dsimp only; split_ifs; exact congrArg Sum.inl (e.apply_symm_apply i)
        · have h2 : T.degree (midVert j).1 = 2 := (midVert j).2
          dsimp only; split_ifs with h6
          · exfalso; omega
          · exact congrArg (Sum.inr ∘ Sum.inl) (eMid.apply_symm_apply j)
        · have hℓm := SimpleGraph.mem_leafNeighbors_iff.mp hℓ
          rw [SimpleGraph.isLeaf_iff_degree_eq_one] at hℓm
          have h1 := hℓm.2
          have hi : e (leafHub ⟨ℓ, h1⟩) = i := by
            rw [Subtype.ext ((hleafHub_adj ⟨ℓ, h1⟩ (e.symm i).1).mp hℓm.1.symm).symm,
              e.apply_symm_apply]
          have mk_sigma : ∀ {i₁ i₂ : Fin k} {h₁ : ℓ ∈ T.leafNeighbors (e.symm i₁).1}
              {h₂ : ℓ ∈ T.leafNeighbors (e.symm i₂).1}, i₁ = i₂ →
              (⟨i₁, ⟨ℓ, h₁⟩⟩ : Σ j, T.leafNeighbors (e.symm j).1) = ⟨i₂, ⟨ℓ, h₂⟩⟩ := by
            rintro i₁ _ h₁ h₂ rfl; rfl
          dsimp only; split_ifs with h6 h2
          · exfalso; omega
          · exfalso; omega
          · exact congrArg (fun a ↦ Sum.inr (Sum.inr a)) (mk_sigma hi) }
  have hbad : ∀ x y : V, T.degree x ≠ 6 → T.degree y ≠ 6 → ¬T.Adj x y := fun x y hx hy h ↦ by
    rcases hadj_deg x y h with h' | h' | h' | h' <;> omega
  have hbad6 : ∀ x y : V, T.degree x = 6 → T.degree y = 6 → ¬T.Adj x y := fun x y hx hy h ↦ by
    rcases hadj_deg x y h with h' | h' | h' | h' <;> omega
  have h_hub_leaf_T : ∀ (i i' : Fin k) (ℓ' : T.leafNeighbors (e.symm i').1),
      T.Adj (e.symm i).1 ℓ'.1 ↔ i = i' := by
    rintro i i' ⟨ℓ, hℓ⟩
    have hℓm := SimpleGraph.mem_leafNeighbors_iff.mp hℓ
    rw [SimpleGraph.isLeaf_iff_degree_eq_one] at hℓm
    have h1 := hℓm.2
    refine ⟨fun h ↦ e.symm.injective ?_, fun hi ↦ hi ▸ hℓm.1⟩
    exact (Subtype.ext ((hleafHub_adj ⟨ℓ, h1⟩ _).mp h.symm)).trans
      (Subtype.ext ((hleafHub_adj ⟨ℓ, h1⟩ _).mp hℓm.1.symm)).symm
  let eTV : T ≃g spineLeafModel k (fun i : Fin k ↦ T.leafNeighbors (e.symm i).1) :=
    RelIso.symm
      { toEquiv := equivT.symm
        map_rel_iff' := by
          rintro (i | j | ⟨i, ℓ⟩) (i' | j' | ⟨i', ℓ'⟩) <;> dsimp [equivT]
          · exact iff_of_false (hbad6 _ _ (e.symm i).2 (e.symm i').2) id
          · rw [T.adj_comm, hmid_nbr j' (e.symm i), e.apply_symm_apply]; rfl
          · exact h_hub_leaf_T i i' ℓ'
          · rw [hmid_nbr j (e.symm i'), e.apply_symm_apply]; rfl
          · exact iff_of_false (hbad _ _ (by rw [(midVert j).2]; omega)
              (by rw [(midVert j').2]; omega)) id
          · exact iff_of_false (hbad _ _ (by rw [(midVert j).2]; omega)
              (by rw [SimpleGraph.isLeaf_iff_degree_eq_one.mp
                (SimpleGraph.mem_leafNeighbors_iff.mp ℓ'.2).2]; omega)) id
          · rw [T.adj_comm]; exact h_hub_leaf_T i' i ℓ
          · exact iff_of_false (hbad _ _ (by rw [SimpleGraph.isLeaf_iff_degree_eq_one.mp
              (SimpleGraph.mem_leafNeighbors_iff.mp ℓ.2).2]; omega)
              (by rw [(midVert j').2]; omega)) id
          · exact iff_of_false (hbad _ _ (by rw [SimpleGraph.isLeaf_iff_degree_eq_one.mp
              (SimpleGraph.mem_leafNeighbors_iff.mp ℓ.2).2]; omega)
              (by rw [SimpleGraph.isLeaf_iff_degree_eq_one.mp
                (SimpleGraph.mem_leafNeighbors_iff.mp ℓ'.2).2]; omega)) id }
  obtain ⟨eOpt⟩ := tt1Opt_iso_spineLeafModel hk
  exact ⟨(eTV.trans (spineLeafModelCongr φ)).trans eOpt.symm⟩

/-- Sharp reverse characterization of $TT^1_{\mathrm{opt}}(k)$ (Lemma 4.7) for
all $k \ge 1$: $T \in \mathcal{T}_{6k+1}^{(6)}$ has penalty $0$ and at least $4$ leaf neighbors at
every degree-$6$ vertex if and only if $T \cong TT^1_{\mathrm{opt}}(k)$. -/
theorem isMaxDegSixTree_penalty_zero_and_four_leaves_iff_iso_tt1Opt {k : ℕ} (hk : 1 ≤ k)
    {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj] :
    (Fintype.card V = 6 * k + 1 ∧ IsMaxDegSixTree T ∧ penalty T = 0 ∧
      HasAtLeastFourLeafNeighbors T) ↔ Nonempty (T ≃g tt1Opt k) := by
  refine ⟨fun ⟨hcard, hT, hP, hL⟩ ↦ nonempty_iso_tt1Opt_of_params hk hcard hT hP hL, fun ⟨e⟩ ↦ ?_⟩
  exact ⟨(Fintype.card_congr e.toEquiv).trans (card_tt1Vert k),
    (Iso.isMaxDegSixTree_iff e).mpr (isMaxDegSixTree_tt1Opt hk),
    (Iso.penalty_eq e).trans (penalty_tt1Opt hk),
    (Iso.hasAtLeastFourLeafNeighbors_iff e).mpr (hasAtLeastFourLeafNeighbors_tt1Opt hk)⟩

/-- Unconditional reverse characterization of $TT^1_{\mathrm{opt}}(k)$ for $1 \le k \le 3$
($n \in \{7, 13, 19\}$). -/
theorem isMaxDegSixTree_penalty_zero_iff_iso_tt1Opt_of_le_three {k : ℕ} (hk1 : 1 ≤ k)
    (hk3 : k ≤ 3) {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj] :
    (Fintype.card V = 6 * k + 1 ∧ IsMaxDegSixTree T ∧ penalty T = 0) ↔
      Nonempty (T ≃g tt1Opt k) := by
  constructor
  · rintro ⟨hcard, hT, hP⟩
    obtain ⟨⟨_, _, _, hn6, _, _⟩, hadj⟩ := penalty_zero_params hcard hT hP
    have hL := hasAtLeastFourLeafNeighbors_of_degSix_le_three hT (by omega) fun x y hxy hx ↦ by
      rcases hadj x y hxy with h | h | h | h <;> first | exact h.2 | omega
    exact (isMaxDegSixTree_penalty_zero_and_four_leaves_iff_iso_tt1Opt hk1).mp
      ⟨hcard, hT, hP, hL⟩
  · intro h
    have h4 := (isMaxDegSixTree_penalty_zero_and_four_leaves_iff_iso_tt1Opt hk1).mpr h
    exact ⟨h4.1, h4.2.1, h4.2.2.1⟩

end ReverseTT1Opt

end Papers.arxiv_2602_01262
