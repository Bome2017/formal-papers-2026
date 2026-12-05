module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, António Girão,
   Bertille Granet, Gal Kronenberg, "On $2$-factors of Hamiltonian graphs", arXiv:2605.11288,
   https://arxiv.org/abs/2605.11288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11288.SwitchConfigs

/-!
# Concrete $C_4$-Switch Reconfigurations

The four concrete $C_4$-switch reconfigurations used in the proof of Lemma 11 (`lm:switch`,
Section 5.3) of Alberto Espuny Díaz, António Girão, Bertille Granet, and Gal Kronenberg,
*"On $2$-factors of Hamiltonian graphs"* (`arXiv:2605.11288`), formalized inside
`namespace Papers.arxiv_2605_11288` under standard Lean axioms:

1. **Case 1 (`case1_blue_same_cycle`)**: a single blue chord on one cycle splits it into two cycles
   with symmetric-difference bound `≤ 4`.
2. **Case 2 (`case2_red_crossing_same_cycle`, `exists_good_crossing_pair_of_three`)**: a crossing
   pair of red chords on one cycle splits it into two cycles with symmetric-difference bound `≤ 8`,
   plus the pigeonhole selection lemma guaranteeing a valid crossing pair from three pairwise
   crossing chords on a cycle of length `≥ 7`.
3. **Case 3 (`case3_red_monotone_two_cycles`)**: three monotone red chords between two distinct
   cycles reconfigure them into three cycles with symmetric-difference bound `≤ 12`.
4. **Case 4 (`case4_blue_antimonotone_two_cycles`)**: three anti-monotone blue chords between two
   distinct cycles reconfigure them into three cycles with symmetric-difference bound `≤ 12`.

## Main declarations

- `Papers.arxiv_2605_11288.case1_blue_same_cycle`
- `Papers.arxiv_2605_11288.case2_red_crossing_same_cycle`
- `Papers.arxiv_2605_11288.exists_good_crossing_pair_of_three`
- `Papers.arxiv_2605_11288.case3_red_monotone_two_cycles`
- `Papers.arxiv_2605_11288.case4_blue_antimonotone_two_cycles`

## Source correspondence

- `main.tex` (`arXiv:2605.11288`):
  - Section 5.3, Lemma 11 (`lm:switch`, `main.tex:1058-1075, 1347-1356`) and Figures `fig:red`,
    `fig:blue`.
-/

public section

namespace Papers.arxiv_2605_11288

open Set SimpleGraph

/-! ### Wrap-Around Arc Helpers and General Utilities -/

section Helpers

private def wrapFwd (L a b : ℕ) (ha : a < L) (hb : b < L) : List (Fin L) :=
  fwdIdx L (b + 1) (L - 1) (by omega) ++ fwdIdx L 0 a ha

private def wrapBwd (L a b : ℕ) (ha : a < L) (hb : b < L) : List (Fin L) :=
  bwdIdx L 0 a ha ++ bwdIdx L (b + 1) (L - 1) (by omega)

private lemma wrapFwd_length {L a b : ℕ} (ha : a < L) (hb : b < L) :
    (wrapFwd L a b ha hb).length = L - b + a := by
  simp only [wrapFwd, List.length_append, fwdIdx_length]
  omega

private lemma wrapBwd_length {L a b : ℕ} (ha : a < L) (hb : b < L) :
    (wrapBwd L a b ha hb).length = L - b + a := by
  simp only [wrapBwd, List.length_append, bwdIdx_length]
  omega

private lemma mem_wrapFwd {L a b : ℕ} (ha : a < L) (hb : b < L) {i : Fin L} :
    i ∈ wrapFwd L a b ha hb ↔ i.1 ≤ a ∨ b < i.1 := by
  simp only [wrapFwd, List.mem_append, mem_fwdIdx]
  omega

private lemma mem_wrapBwd {L a b : ℕ} (ha : a < L) (hb : b < L) {i : Fin L} :
    i ∈ wrapBwd L a b ha hb ↔ i.1 ≤ a ∨ b < i.1 := by
  simp only [wrapBwd, List.mem_append, mem_bwdIdx]
  omega

private lemma nodup_wrapFwd {L a b : ℕ} (hab : a < b) (ha : a < L) (hb : b < L) :
    (wrapFwd L a b ha hb).Nodup :=
  two_fin_nodup_of_append (nodup_fwdIdx _) (nodup_fwdIdx _) fun t ⟨h1, h2⟩ ↦ by
    rw [mem_fwdIdx] at h1 h2; omega

private lemma nodup_wrapBwd {L a b : ℕ} (hab : a < b) (ha : a < L) (hb : b < L) :
    (wrapBwd L a b ha hb).Nodup :=
  two_fin_nodup_of_append (nodup_bwdIdx _) (nodup_bwdIdx _) fun t ⟨h1, h2⟩ ↦ by
    rw [mem_bwdIdx] at h1 h2; omega

private lemma wrapFwd_ne_nil {L a b : ℕ} (ha : a < L) (hb : b < L) :
    wrapFwd L a b ha hb ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, wrapFwd_length]; omega

private lemma wrapBwd_ne_nil {L a b : ℕ} (ha : a < L) (hb : b < L) :
    wrapBwd L a b ha hb ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, wrapBwd_length]; omega

private lemma wrapFwd_head {L a b : ℕ} (ha : a < L) (hb : b < L) :
    (wrapFwd L a b ha hb).head (wrapFwd_ne_nil ha hb) =
      ⟨(b + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
  ext
  rcases Nat.lt_or_ge (b + 1) L with hlt | hge
  · have hne : fwdIdx L (b + 1) (L - 1) (by omega) ≠ [] := fwdIdx_ne_nil (by omega) _
    simp only [wrapFwd, List.head_append_of_ne_nil hne, Nat.mod_eq_of_lt hlt]
    exact fwdIdx_head (by omega) _
  · have hnil : fwdIdx L (b + 1) (L - 1) (by omega) = [] := by
      rw [← List.length_eq_zero_iff, fwdIdx_length]; omega
    simp only [wrapFwd, hnil, List.nil_append]
    rw [fwdIdx_head (by omega) ha]
    change 0 = (b + 1) % L
    rw [show b + 1 = L by omega, Nat.mod_self]

private lemma wrapFwd_getLast {L a b : ℕ} (ha : a < L) (hb : b < L) :
    (wrapFwd L a b ha hb).getLast (wrapFwd_ne_nil ha hb) = ⟨a, ha⟩ := by
  ext
  have hne : fwdIdx L 0 a ha ≠ [] := fwdIdx_ne_nil (by omega) ha
  simp only [wrapFwd, List.getLast_append_of_ne_nil _ hne]
  exact fwdIdx_getLast (by omega) ha

private lemma wrapBwd_head {L a b : ℕ} (ha : a < L) (hb : b < L) :
    (wrapBwd L a b ha hb).head (wrapBwd_ne_nil ha hb) = ⟨a, ha⟩ := by
  ext
  have hne : bwdIdx L 0 a ha ≠ [] := bwdIdx_ne_nil (by omega) ha
  simp only [wrapBwd, List.head_append_of_ne_nil hne]
  exact bwdIdx_head (by omega) ha

private lemma wrapBwd_getLast {L a b : ℕ} (ha : a < L) (hb : b < L) :
    (wrapBwd L a b ha hb).getLast (wrapBwd_ne_nil ha hb) =
      ⟨(b + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
  ext
  rcases Nat.lt_or_ge (b + 1) L with hlt | hge
  · have hne : bwdIdx L (b + 1) (L - 1) (by omega) ≠ [] := bwdIdx_ne_nil (by omega) _
    simp only [wrapBwd, List.getLast_append_of_ne_nil _ hne, Nat.mod_eq_of_lt hlt]
    exact bwdIdx_getLast (by omega) _
  · have hnil : bwdIdx L (b + 1) (L - 1) (by omega) = [] := by
      rw [← List.length_eq_zero_iff, bwdIdx_length]; omega
    simp only [wrapBwd, hnil, List.append_nil]
    rw [bwdIdx_getLast (by omega) ha]
    change 0 = (b + 1) % L
    rw [show b + 1 = L by omega, Nat.mod_self]

private lemma consecRel_wrapFwd {V : Type*} {G C₁ : SimpleGraph V} {L a b : ℕ}
    (ha : a < L) (hb : b < L) (x : Fin L → V) (hC₁ : C₁ ≤ G)
    (hx_adj : ∀ t : Fin L, C₁.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    ConsecRel (fun i j : Fin L ↦ G.Adj (x i) (x j)) (wrapFwd L a b ha hb) := by
  refine consecRel_append (consecRel_fwdIdx _ x hC₁ hx_adj) (consecRel_fwdIdx _ x hC₁ hx_adj) ?_
  intro hA hB
  have hlenA : 0 < (fwdIdx L (b + 1) (L - 1) (by omega)).length :=
    List.length_pos_iff_ne_nil.mpr hA
  rw [fwdIdx_length] at hlenA
  have hlast : (fwdIdx L (b + 1) (L - 1) (by omega)).getLast hA = ⟨L - 1, by omega⟩ :=
    Fin.ext (fwdIdx_getLast (by omega) _)
  have hhead : (fwdIdx L 0 a ha).head hB = ⟨0, by omega⟩ :=
    Fin.ext (fwdIdx_head (by omega) ha)
  rw [hlast, hhead, ← fin_mk_last_mod_eq (by omega)]
  exact hC₁ (hx_adj ⟨L - 1, by omega⟩)

private lemma consecRel_wrapBwd {V : Type*} {G C₁ : SimpleGraph V} {L a b : ℕ}
    (ha : a < L) (hb : b < L) (x : Fin L → V) (hC₁ : C₁ ≤ G)
    (hx_adj : ∀ t : Fin L, C₁.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    ConsecRel (fun i j : Fin L ↦ G.Adj (x i) (x j)) (wrapBwd L a b ha hb) := by
  refine consecRel_append (consecRel_bwdIdx _ x hC₁ hx_adj) (consecRel_bwdIdx _ x hC₁ hx_adj) ?_
  intro hA hB
  have hlenB : 0 < (bwdIdx L (b + 1) (L - 1) (by omega)).length :=
    List.length_pos_iff_ne_nil.mpr hB
  rw [bwdIdx_length] at hlenB
  have hlast : (bwdIdx L 0 a ha).getLast hA = ⟨0, by omega⟩ :=
    Fin.ext (bwdIdx_getLast (by omega) ha)
  have hhead : (bwdIdx L (b + 1) (L - 1) (by omega)).head hB = ⟨L - 1, by omega⟩ :=
    Fin.ext (bwdIdx_head (by omega) _)
  rw [hlast, hhead, ← fin_mk_last_mod_eq (by omega)]
  exact (hC₁ (hx_adj ⟨L - 1, by omega⟩)).symm

private lemma consec_wrapFwd {L a b : ℕ} (ha : a < L) (hb : b < L) {t : Fin L}
    (ht : t.1 < a ∨ b < t.1) :
    Consec (wrapFwd L a b ha hb) t ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
  rcases ht with hlt | hgt
  · have hsucc : (⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨t.1 + 1, by omega⟩ :=
      fin_mk_succ_mod_eq (by omega)
    rw [hsucc]
    exact consec_of_infix ⟨fwdIdx L (b + 1) (L - 1) (by omega), [], by simp [wrapFwd]⟩
      (consec_fwdIdx (a := 0) ha (by omega) hlt)
  · rcases Nat.lt_or_ge (t.1 + 1) L with hltL | hgeL
    · have hsucc : (⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨t.1 + 1, hltL⟩ :=
        fin_mk_succ_mod_eq hltL
      rw [hsucc]
      exact consec_of_infix ⟨[], fwdIdx L 0 a ha, by simp [wrapFwd]⟩
        (consec_fwdIdx (a := b + 1) (b := L - 1) (by omega) (by omega) (by omega))
    · have hA : fwdIdx L (b + 1) (L - 1) (by omega) ≠ [] := fwdIdx_ne_nil (by omega) _
      have hB : fwdIdx L 0 a ha ≠ [] := fwdIdx_ne_nil (by omega) ha
      have h1 : (fwdIdx L (b + 1) (L - 1) (by omega)).getLast hA = t :=
        Fin.ext ((fwdIdx_getLast (by omega) _).trans (by omega))
      have h2 : (fwdIdx L 0 a ha).head hB = ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        rw [fwdIdx_head (by omega) ha]
        change 0 = (t.1 + 1) % L
        rw [show t.1 + 1 = L by omega, Nat.mod_self]
      have hbr := consec_append_bridge hA hB
      rwa [h1, h2] at hbr

private lemma consec_wrapBwd {L a b : ℕ} (ha : a < L) (hb : b < L) {t : Fin L}
    (ht : t.1 < a ∨ b < t.1) :
    Consec (wrapBwd L a b ha hb) ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ t := by
  rcases ht with hlt | hgt
  · have hsucc : (⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨t.1 + 1, by omega⟩ :=
      fin_mk_succ_mod_eq (by omega)
    rw [hsucc]
    exact consec_of_infix ⟨[], bwdIdx L (b + 1) (L - 1) (by omega), by simp [wrapBwd]⟩
      (consec_bwdIdx (a := 0) ha (by omega) hlt)
  · rcases Nat.lt_or_ge (t.1 + 1) L with hltL | hgeL
    · have hsucc : (⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨t.1 + 1, hltL⟩ :=
        fin_mk_succ_mod_eq hltL
      rw [hsucc]
      exact consec_of_infix ⟨bwdIdx L 0 a ha, [], by simp [wrapBwd]⟩
        (consec_bwdIdx (a := b + 1) (b := L - 1) (by omega) (by omega) (by omega))
    · have hA : bwdIdx L 0 a ha ≠ [] := bwdIdx_ne_nil (by omega) ha
      have hB : bwdIdx L (b + 1) (L - 1) (by omega) ≠ [] := bwdIdx_ne_nil (by omega) _
      have h1 : (bwdIdx L 0 a ha).getLast hA = ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        rw [bwdIdx_getLast (by omega) ha]
        change 0 = (t.1 + 1) % L
        rw [show t.1 + 1 = L by omega, Nat.mod_self]
      have h2 : (bwdIdx L (b + 1) (L - 1) (by omega)).head hB = t :=
        Fin.ext ((bwdIdx_head (by omega) _).trans (by omega))
      have hbr := consec_append_bridge hA hB
      rwa [h1, h2] at hbr

private lemma adj_sup_fromEdgeSet_of_mem {V : Type*} {C₁ G : SimpleGraph V}
    {A_edges : Finset (Sym2 V)} {u v : V} (hG : G.Adj u v) (hmem : s(u, v) ∈ A_edges) :
    (C₁ ⊔ SimpleGraph.fromEdgeSet (A_edges : Set (Sym2 V))).Adj u v := by
  right
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨hmem, hG.ne⟩

private lemma cycleListGraph_le_append_map {α V : Type*} {H : SimpleGraph V} {f : α → V}
    {A B : List α} (hA : A ≠ []) (hB : B ≠ []) (hlen : 3 ≤ (A ++ B).length)
    (hCA : ConsecRel (fun u v ↦ H.Adj (f u) (f v)) A)
    (hCB : ConsecRel (fun u v ↦ H.Adj (f u) (f v)) B)
    (hbridge : H.Adj (f (A.getLast hA)) (f (B.head hB)))
    (hwrap : H.Adj (f (B.getLast hB)) (f (A.head hA))) :
    cycleListGraph ((A ++ B).map f) ≤ H := by
  refine cycleListGraph_le_of_consecRel (by simpa using hlen)
    (consecRel_map (consecRel_append hCA hCB fun _ _ ↦ hbridge)) ?_
  intro hm
  have hAB : A ++ B ≠ [] := by simp [hA]
  rw [List.getLast_map hm, List.head_map hm,
    List.getLast_append_of_ne_nil hAB hB, List.head_append_of_ne_nil hA]
  exact hwrap

private lemma edge_of_consec_map_left {α V : Type*} {A B : List α} {f : α → V}
    (hlen : 3 ≤ (A ++ B).length) (hnd : ((A ++ B).map f).Nodup)
    {u v : α} (hc : Consec A u v) :
    s(f u, f v) ∈ (cycleListGraph ((A ++ B).map f)).edgeSet :=
  edge_of_consec (by simpa using hlen) hnd (consec_map (consec_of_infix ⟨[], B, by simp⟩ hc))

private lemma edge_of_consec_map_right {α V : Type*} {A B : List α} {f : α → V}
    (hlen : 3 ≤ (A ++ B).length) (hnd : ((A ++ B).map f).Nodup)
    {u v : α} (hc : Consec B u v) :
    s(f u, f v) ∈ (cycleListGraph ((A ++ B).map f)).edgeSet :=
  edge_of_consec (by simpa using hlen) hnd (consec_map (consec_of_infix ⟨A, [], by simp⟩ hc))

private lemma edge_of_consec_symm_map_left {α V : Type*} {A B : List α} {f : α → V}
    (hlen : 3 ≤ (A ++ B).length) (hnd : ((A ++ B).map f).Nodup)
    {u v : α} (hc : Consec A v u) :
    s(f u, f v) ∈ (cycleListGraph ((A ++ B).map f)).edgeSet :=
  edge_of_consec_symm (by simpa using hlen) hnd
    (consec_map (consec_of_infix ⟨[], B, by simp⟩ hc))

private lemma edge_of_consec_symm_map_right {α V : Type*} {A B : List α} {f : α → V}
    (hlen : 3 ≤ (A ++ B).length) (hnd : ((A ++ B).map f).Nodup)
    {u v : α} (hc : Consec B v u) :
    s(f u, f v) ∈ (cycleListGraph ((A ++ B).map f)).edgeSet :=
  edge_of_consec_symm (by simpa using hlen) hnd
    (consec_map (consec_of_infix ⟨A, [], by simp⟩ hc))

private lemma card_pair_le {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).card ≤ 2 :=
  (Finset.card_insert_le _ _).trans (by simp)

private lemma card_four_le {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 :=
  (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans <| Nat.add_le_add_right (card_pair_le c d) 1) 1

private lemma card_six_le {α : Type*} [DecidableEq α] (a b c d e f : α) :
    ({a, b, c, d, e, f} : Finset α).card ≤ 6 :=
  (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans <| Nat.add_le_add_right (card_four_le c d e f) 1) 1

private lemma nodup_sum_append {α β : Type*} {A : List α} {B : List β}
    (hA : A.Nodup) (hB : B.Nodup) :
    (A.map Sum.inl ++ B.map Sum.inr).Nodup :=
  two_fin_nodup_of_append (hA.map Sum.inl_injective) (hB.map Sum.inr_injective) fun z ⟨h1, h2⟩ ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
    cases heq

private lemma nodup_sum_append_swap {α β : Type*} {A : List β} {B : List α}
    (hA : A.Nodup) (hB : B.Nodup) :
    (A.map Sum.inr ++ B.map Sum.inl).Nodup :=
  two_fin_nodup_of_append (hA.map Sum.inr_injective) (hB.map Sum.inl_injective) fun z ⟨h1, h2⟩ ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
    cases heq

private lemma sum_elim_inj {V : Type*} {C₁ : SimpleGraph V} {K K' : C₁.ConnectedComponent}
    (hKK' : K ≠ K') {L L' : ℕ} {x : Fin L → V} {y : Fin L' → V}
    (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hx_range : Set.range x = K.supp) (hy_range : Set.range y = K'.supp) :
    Function.Injective (Sum.elim x y) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (hx_inj h)
  · exfalso
    have ha : x a ∈ K.supp := hx_range ▸ ⟨a, rfl⟩
    have hb : y b ∈ K'.supp := hy_range ▸ ⟨b, rfl⟩
    have hab : x a = y b := h
    exact hKK' (ha.symm.trans (hab ▸ hb))
  · exfalso
    have ha : y a ∈ K'.supp := hy_range ▸ ⟨a, rfl⟩
    have hb : x b ∈ K.supp := hx_range ▸ ⟨b, rfl⟩
    have hab : y a = x b := h
    exact hKK' (hb.symm.trans (hab.symm ▸ ha))
  · exact congrArg Sum.inr (hy_inj h)

end Helpers

/-! ### Case 1: Single Blue Chord on One Cycle -/

/-- A single blue chord on a cycle of a $2$-factor splits that cycle into two cycles of length at
least `3`, increasing `cycleCount` by `1` while changing at most `4` edges. -/
theorem case1_blue_same_cycle {V : Type*} [Finite V] {G C₁ : SimpleGraph V}
    (hC₁ : IsTwoFactor G C₁) {K : C₁.ConnectedComponent} {L : ℕ} (hL : 3 ≤ L) {x : Fin L → V}
    (hx_inj : Function.Injective x) (hx_range : Set.range x = K.supp)
    (hx_adj : ∀ t : Fin L, C₁.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    {i j : Fin L} (hij : i.1 < j.1) (hgap1 : 3 ≤ j.1 - i.1) (hgap2 : 3 ≤ L - j.1 + i.1)
    (hblue1 : G.Adj (x i) (x ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hblue2 : G.Adj (x ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) (x j)) :
    ∃ C₂ : SimpleGraph V,
      IsTwoFactor G C₂ ∧
      cycleCount C₂ = cycleCount C₁ + 1 ∧
      (symmDiff C₂.edgeSet C₁.edgeSet).ncard ≤ 4 := by
  classical
  let ni : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  let nj : Fin L := ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  let A_edges : Finset (Sym2 V) := {s(x i, x nj), s(x ni, x j)}
  let R_edges : Finset (Sym2 V) := {s(x i, x ni), s(x j, x nj)}
  let H : SimpleGraph V := C₁ ⊔ SimpleGraph.fromEdgeSet (A_edges : Set (Sym2 V))
  let I₀ : List (Fin L) := wrapFwd L i.1 j.1 i.2 j.2
  let I₁ : List (Fin L) := fwdIdx L (i.1 + 1) j.1 j.2
  let I_fn : Fin 2 → List (Fin L) := ![I₀, I₁]
  have hGA : ∀ e ∈ A_edges, e ∈ G.edgeSet := by
    intro e he
    simp only [A_edges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hblue1
    · exact hblue2
  have hlen0 : 3 ≤ I₀.length := by rw [wrapFwd_length]; omega
  have hlen1 : 3 ≤ I₁.length := by rw [fwdIdx_length]; omega
  have hlen : ∀ r : Fin 2, 3 ≤ (I_fn r).length := by
    intro r; fin_cases r <;> assumption
  have hnd0 : I₀.Nodup := nodup_wrapFwd hij i.2 j.2
  have hnd1 : I₁.Nodup := nodup_fwdIdx j.2
  have hnodup : ∀ r : Fin 2, (I_fn r).Nodup := by
    intro r; fin_cases r <;> assumption
  have hdisj : Pairwise (fun r s : Fin 2 ↦ ∀ t, ¬ (t ∈ I_fn r ∧ t ∈ I_fn s)) := by
    intro r s hrs t ⟨hr, hs⟩
    fin_cases r <;> fin_cases s
    · exact hrs rfl
    · dsimp [I_fn, I₀, I₁] at hr hs
      rw [mem_wrapFwd] at hr; rw [mem_fwdIdx] at hs; omega
    · dsimp [I_fn, I₀, I₁] at hr hs
      rw [mem_fwdIdx] at hr; rw [mem_wrapFwd] at hs; omega
    · exact hrs rfl
  have hcover : ∀ t : Fin L, ∃ r : Fin 2, t ∈ I_fn r := by
    intro t
    by_cases h : t.1 ≤ i.1 ∨ j.1 < t.1
    · exact ⟨0, (mem_wrapFwd i.2 j.2).mpr h⟩
    · exact ⟨1, (mem_fwdIdx j.2).mpr (by omega)⟩
  have hle : ∀ r : Fin 2, cycleListGraph ((I_fn r).map x) ≤ H := by
    intro r
    fin_cases r
    · change cycleListGraph (I₀.map x) ≤ H
      refine cycleListGraph_le_of_consecRel (by simpa using hlen0)
        (consecRel_map (consecRel_wrapFwd i.2 j.2 x le_sup_left hx_adj)) ?_
      intro hm
      rw [List.getLast_map hm, List.head_map hm,
        wrapFwd_getLast i.2 j.2, wrapFwd_head i.2 j.2]
      exact adj_sup_fromEdgeSet_of_mem hblue1 (by simp [A_edges, nj])
    · change cycleListGraph (I₁.map x) ≤ H
      refine cycleListGraph_le_of_consecRel (by simpa using hlen1)
        (consecRel_map (consecRel_fwdIdx j.2 x le_sup_left hx_adj)) ?_
      intro hm
      have hne1 : I₁ ≠ [] := fwdIdx_ne_nil (by omega) j.2
      rw [List.getLast_map hm, List.head_map hm]
      have hlast : I₁.getLast hne1 = j := Fin.ext (fwdIdx_getLast (by omega) j.2)
      have hhead : I₁.head hne1 = ni :=
        Fin.ext ((fwdIdx_head (by omega) j.2).trans (Nat.mod_eq_of_lt (by omega)).symm)
      rw [hlast, hhead]
      exact (adj_sup_fromEdgeSet_of_mem hblue2 (by simp [A_edges, ni])).symm
  have hrem : ∀ t : Fin L,
      s(x t, x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) ∈ R_edges ∨
      ∃ r : Fin 2,
        s(x t, x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) ∈
          (cycleListGraph ((I_fn r).map x)).edgeSet := by
    intro t
    by_cases hti : t = i
    · left; subst hti; simp [R_edges, ni]
    · by_cases htj : t = j
      · left; subst htj; simp [R_edges, nj]
      · right
        have hti' : t.1 ≠ i.1 := fun h ↦ hti (Fin.ext h)
        have htj' : t.1 ≠ j.1 := fun h ↦ htj (Fin.ext h)
        by_cases h : t.1 < i.1 ∨ j.1 < t.1
        · exact ⟨0, edge_of_consec (by simpa using hlen0) (hnd0.map hx_inj)
            (consec_map (consec_wrapFwd i.2 j.2 h))⟩
        · have hsucc : (⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨t.1 + 1, by omega⟩ :=
            fin_mk_succ_mod_eq (by omega)
          rw [hsucc]
          exact ⟨1, edge_of_consec (by simpa using hlen1) (hnd1.map hx_inj)
            (consec_map (consec_fwdIdx j.2 (by omega) (by omega)))⟩
  obtain ⟨C₂, h2f, hcnt, hdiff⟩ :=
    switch_one_cycle_bridge hC₁ hL hx_inj hx_range hx_adj I_fn A_edges R_edges hGA hlen hnodup
      hdisj hcover hle hrem
  refine ⟨C₂, h2f, hcnt, hdiff.trans ?_⟩
  have hAcard : A_edges.card ≤ 2 := card_pair_le _ _
  have hRcard : R_edges.card ≤ 2 := card_pair_le _ _
  omega

/-! ### Case 2: Crossing Red Chords on One Cycle -/

/-- A crossing pair of red chords on a single cycle of a $2$-factor, with both resulting arc sums
at least `3`, splits that cycle into two cycles while changing at most `8` edges. -/
theorem case2_red_crossing_same_cycle {V : Type*} [Finite V] {G C₁ : SimpleGraph V}
    (hC₁ : IsTwoFactor G C₁) {K : C₁.ConnectedComponent} {L : ℕ} (hL : 3 ≤ L) {x : Fin L → V}
    (hx_inj : Function.Injective x) (hx_range : Set.range x = K.supp)
    (hx_adj : ∀ t : Fin L, C₁.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    {h i j m : Fin L} (hhi : h.1 < i.1) (hij : i.1 < j.1) (hjm : j.1 < m.1)
    (hgap1 : 3 ≤ (j.1 - i.1) + (L - m.1 + h.1))
    (hgap2 : 3 ≤ (i.1 - h.1) + (m.1 - j.1))
    (hred1 : G.Adj (x h) (x j))
    (hred2 : G.Adj (x ⟨(h.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)
      (x ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hred3 : G.Adj (x i) (x m))
    (hred4 : G.Adj (x ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)
      (x ⟨(m.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    ∃ C₂ : SimpleGraph V,
      IsTwoFactor G C₂ ∧
      cycleCount C₂ = cycleCount C₁ + 1 ∧
      (symmDiff C₂.edgeSet C₁.edgeSet).ncard ≤ 8 := by
  classical
  let nh : Fin L := ⟨(h.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  let ni : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  let nj : Fin L := ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  let nm : Fin L := ⟨(m.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  let A_edges : Finset (Sym2 V) := {s(x h, x j), s(x nh, x nj), s(x i, x m), s(x ni, x nm)}
  let R_edges : Finset (Sym2 V) := {s(x h, x nh), s(x i, x ni), s(x j, x nj), s(x m, x nm)}
  let H : SimpleGraph V := C₁ ⊔ SimpleGraph.fromEdgeSet (A_edges : Set (Sym2 V))
  let A₀ : List (Fin L) := bwdIdx L (i.1 + 1) j.1 j.2
  let B₀ : List (Fin L) := wrapFwd L h.1 m.1 h.2 m.2
  let A₁ : List (Fin L) := fwdIdx L (j.1 + 1) m.1 m.2
  let B₁ : List (Fin L) := bwdIdx L (h.1 + 1) i.1 i.2
  let I₀ : List (Fin L) := A₀ ++ B₀
  let I₁ : List (Fin L) := A₁ ++ B₁
  let I_fn : Fin 2 → List (Fin L) := ![I₀, I₁]
  have hGA : ∀ e ∈ A_edges, e ∈ G.edgeSet := by
    intro e he
    simp only [A_edges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hred1
    · exact hred2
    · exact hred3
    · exact hred4
  have hlen0 : 3 ≤ I₀.length := by
    simp only [I₀, A₀, B₀, List.length_append, bwdIdx_length, wrapFwd_length]; omega
  have hlen1 : 3 ≤ I₁.length := by
    simp only [I₁, A₁, B₁, List.length_append, fwdIdx_length, bwdIdx_length]; omega
  have hlen : ∀ r : Fin 2, 3 ≤ (I_fn r).length := by
    intro r; fin_cases r <;> assumption
  have hnd0 : I₀.Nodup :=
    two_fin_nodup_of_append (nodup_bwdIdx j.2) (nodup_wrapFwd (by omega) h.2 m.2)
      fun t ⟨h1, h2⟩ ↦ by rw [mem_bwdIdx] at h1; rw [mem_wrapFwd] at h2; omega
  have hnd1 : I₁.Nodup :=
    two_fin_nodup_of_append (nodup_fwdIdx m.2) (nodup_bwdIdx i.2)
      fun t ⟨h1, h2⟩ ↦ by rw [mem_fwdIdx] at h1; rw [mem_bwdIdx] at h2; omega
  have hnodup : ∀ r : Fin 2, (I_fn r).Nodup := by
    intro r; fin_cases r <;> assumption
  have hdisj : Pairwise (fun r s : Fin 2 ↦ ∀ t, ¬ (t ∈ I_fn r ∧ t ∈ I_fn s)) := by
    intro r s hrs t ⟨hr, hs⟩
    fin_cases r <;> fin_cases s
    · exact hrs rfl
    · dsimp [I_fn, I₀, I₁, A₀, B₀, A₁, B₁] at hr hs
      simp only [List.mem_append, mem_bwdIdx, mem_wrapFwd, mem_fwdIdx] at hr hs; omega
    · dsimp [I_fn, I₀, I₁, A₀, B₀, A₁, B₁] at hr hs
      simp only [List.mem_append, mem_bwdIdx, mem_wrapFwd, mem_fwdIdx] at hr hs; omega
    · exact hrs rfl
  have hcover : ∀ t : Fin L, ∃ r : Fin 2, t ∈ I_fn r := by
    intro t
    by_cases ht : (i.1 + 1 ≤ t.1 ∧ t.1 ≤ j.1) ∨ t.1 ≤ h.1 ∨ m.1 < t.1
    · refine ⟨0, List.mem_append.mpr ?_⟩
      rcases ht with ht1 | ht2
      · exact .inl ((mem_bwdIdx j.2).mpr ht1)
      · exact .inr ((mem_wrapFwd h.2 m.2).mpr ht2)
    · refine ⟨1, List.mem_append.mpr ?_⟩
      by_cases ht1 : j.1 + 1 ≤ t.1 ∧ t.1 ≤ m.1
      · exact .inl ((mem_fwdIdx m.2).mpr ht1)
      · exact .inr ((mem_bwdIdx i.2).mpr (by omega))
  have hle : ∀ r : Fin 2, cycleListGraph ((I_fn r).map x) ≤ H := by
    intro r
    fin_cases r
    · have hA0 : A₀ ≠ [] := bwdIdx_ne_nil (by omega) j.2
      have hB0 : B₀ ≠ [] := wrapFwd_ne_nil h.2 m.2
      refine cycleListGraph_le_append_map hA0 hB0 hlen0
        (consecRel_bwdIdx j.2 x le_sup_left hx_adj)
        (consecRel_wrapFwd h.2 m.2 x le_sup_left hx_adj) ?_ ?_
      · have h1 : A₀.getLast hA0 = ni :=
          Fin.ext ((bwdIdx_getLast (by omega) j.2).trans (Nat.mod_eq_of_lt (by omega)).symm)
        have h2 : B₀.head hB0 = nm := wrapFwd_head h.2 m.2
        rw [h1, h2]
        exact adj_sup_fromEdgeSet_of_mem hred4 (by simp [A_edges, ni, nm])
      · have h1 : B₀.getLast hB0 = h := wrapFwd_getLast h.2 m.2
        have h2 : A₀.head hA0 = j := Fin.ext (bwdIdx_head (by omega) j.2)
        rw [h1, h2]
        exact adj_sup_fromEdgeSet_of_mem hred1 (by simp [A_edges])
    · have hA1 : A₁ ≠ [] := fwdIdx_ne_nil (by omega) m.2
      have hB1 : B₁ ≠ [] := bwdIdx_ne_nil (by omega) i.2
      refine cycleListGraph_le_append_map hA1 hB1 hlen1
        (consecRel_fwdIdx m.2 x le_sup_left hx_adj)
        (consecRel_bwdIdx i.2 x le_sup_left hx_adj) ?_ ?_
      · have h1 : A₁.getLast hA1 = m := Fin.ext (fwdIdx_getLast (by omega) m.2)
        have h2 : B₁.head hB1 = i := Fin.ext (bwdIdx_head (by omega) i.2)
        rw [h1, h2]
        exact (adj_sup_fromEdgeSet_of_mem hred3 (by simp [A_edges])).symm
      · have h1 : B₁.getLast hB1 = nh :=
          Fin.ext ((bwdIdx_getLast (by omega) i.2).trans (Nat.mod_eq_of_lt (by omega)).symm)
        have h2 : A₁.head hA1 = nj :=
          Fin.ext ((fwdIdx_head (by omega) m.2).trans (Nat.mod_eq_of_lt (by omega)).symm)
        rw [h1, h2]
        exact adj_sup_fromEdgeSet_of_mem hred2 (by simp [A_edges, nh, nj])
  have hrem : ∀ t : Fin L,
      s(x t, x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) ∈ R_edges ∨
      ∃ r : Fin 2,
        s(x t, x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) ∈
          (cycleListGraph ((I_fn r).map x)).edgeSet := by
    intro t
    by_cases hth : t = h
    · left; subst hth; simp [R_edges, nh]
    · by_cases hti : t = i
      · left; subst hti; simp [R_edges, ni]
      · by_cases htj : t = j
        · left; subst htj; simp [R_edges, nj]
        · by_cases htm : t = m
          · left; subst htm; simp [R_edges, nm]
          · right
            have hth' : t.1 ≠ h.1 := fun e ↦ hth (Fin.ext e)
            have hti' : t.1 ≠ i.1 := fun e ↦ hti (Fin.ext e)
            have htj' : t.1 ≠ j.1 := fun e ↦ htj (Fin.ext e)
            have htm' : t.1 ≠ m.1 := fun e ↦ htm (Fin.ext e)
            by_cases hwrap : t.1 < h.1 ∨ m.1 < t.1
            · exact ⟨0, edge_of_consec_map_right hlen0 (hnd0.map hx_inj)
                (consec_wrapFwd h.2 m.2 hwrap)⟩
            · have hsucc : (⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                  ⟨t.1 + 1, by omega⟩ := fin_mk_succ_mod_eq (by omega)
              rw [hsucc]
              by_cases hseg1 : h.1 + 1 ≤ t.1 ∧ t.1 < i.1
              · exact ⟨1, edge_of_consec_symm_map_right hlen1 (hnd1.map hx_inj)
                  (consec_bwdIdx i.2 hseg1.1 hseg1.2)⟩
              · by_cases hseg2 : i.1 + 1 ≤ t.1 ∧ t.1 < j.1
                · exact ⟨0, edge_of_consec_symm_map_left hlen0 (hnd0.map hx_inj)
                    (consec_bwdIdx j.2 hseg2.1 hseg2.2)⟩
                · exact ⟨1, edge_of_consec_map_left hlen1 (hnd1.map hx_inj)
                    (consec_fwdIdx m.2 (by omega) (by omega))⟩
  obtain ⟨C₂, h2f, hcnt, hdiff⟩ :=
    switch_one_cycle_bridge hC₁ hL hx_inj hx_range hx_adj I_fn A_edges R_edges hGA hlen hnodup
      hdisj hcover hle hrem
  refine ⟨C₂, h2f, hcnt, hdiff.trans ?_⟩
  have hAcard : A_edges.card ≤ 4 := card_four_le _ _ _ _
  have hRcard : R_edges.card ≤ 4 := card_four_le _ _ _ _
  omega

/-- Among three pairwise crossing chords `(a, d)`, `(b, e)`, `(c, f)` on a cycle of length at
least `7` with `a < b < c < d < e < f`, at least one pair satisfies both arc-sum lower bounds of
at least `3` required for a crossing red-chord switch. -/
theorem exists_good_crossing_pair_of_three {L : ℕ} (hL : 7 ≤ L) {a b c d e f : Fin L}
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1) (hde : d.1 < e.1) (hef : e.1 < f.1) :
    (3 ≤ (d.1 - b.1) + (L - e.1 + a.1) ∧ 3 ≤ (b.1 - a.1) + (e.1 - d.1)) ∨
    (3 ≤ (d.1 - c.1) + (L - f.1 + a.1) ∧ 3 ≤ (c.1 - a.1) + (f.1 - d.1)) ∨
    (3 ≤ (e.1 - c.1) + (L - f.1 + b.1) ∧ 3 ≤ (c.1 - b.1) + (f.1 - e.1)) := by
  omega

/-! ### Case 3: Three Monotone Red Chords Between Two Distinct Cycles -/

/-- Three monotone red chords between two distinct cycles of a $2$-factor, whose endpoints on the
first cycle have cyclic gaps at least `2`, reconfigure the two cycles into three cycles while
changing at most `12` edges. -/
theorem case3_red_monotone_two_cycles {V : Type*} [Finite V] {G C₁ : SimpleGraph V}
    (hC₁ : IsTwoFactor G C₁) {K K' : C₁.ConnectedComponent} (hKK' : K ≠ K')
    {L L' : ℕ} (hL : 3 ≤ L) (hL' : 3 ≤ L') {x : Fin L → V} {y : Fin L' → V}
    (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hx_range : Set.range x = K.supp) (hy_range : Set.range y = K'.supp)
    (hx_adj : ∀ t : Fin L, C₁.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hy_adj : ∀ t : Fin L', C₁.Adj (y t) (y ⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩))
    {i₁ i₂ i₃ : Fin L} (hi12 : i₁.1 + 2 ≤ i₂.1) (hi23 : i₂.1 + 2 ≤ i₃.1)
    (hi31 : i₃.1 + 2 ≤ L + i₁.1)
    {j₁ j₂ j₃ : Fin L'} (hj12 : j₁.1 < j₂.1) (hj23 : j₂.1 < j₃.1)
    (hred1a : G.Adj (x i₁) (y j₁))
    (hred1b : G.Adj (x ⟨(i₁.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)
      (y ⟨(j₁.1 + 1) % L', Nat.mod_lt _ (by omega)⟩))
    (hred2a : G.Adj (x i₂) (y j₂))
    (hred2b : G.Adj (x ⟨(i₂.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)
      (y ⟨(j₂.1 + 1) % L', Nat.mod_lt _ (by omega)⟩))
    (hred3a : G.Adj (x i₃) (y j₃))
    (hred3b : G.Adj (x ⟨(i₃.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)
      (y ⟨(j₃.1 + 1) % L', Nat.mod_lt _ (by omega)⟩)) :
    ∃ C₂ : SimpleGraph V,
      IsTwoFactor G C₂ ∧
      cycleCount C₂ = cycleCount C₁ + 1 ∧
      (symmDiff C₂.edgeSet C₁.edgeSet).ncard ≤ 12 := by
  classical
  let ni₁ : Fin L := ⟨(i₁.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  let ni₂ : Fin L := ⟨(i₂.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  let ni₃ : Fin L := ⟨(i₃.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  let nj₁ : Fin L' := ⟨(j₁.1 + 1) % L', Nat.mod_lt _ (by omega)⟩
  let nj₂ : Fin L' := ⟨(j₂.1 + 1) % L', Nat.mod_lt _ (by omega)⟩
  let nj₃ : Fin L' := ⟨(j₃.1 + 1) % L', Nat.mod_lt _ (by omega)⟩
  let A_edges : Finset (Sym2 V) :=
    {s(x i₁, y j₁), s(x ni₁, y nj₁), s(x i₂, y j₂),
      s(x ni₂, y nj₂), s(x i₃, y j₃), s(x ni₃, y nj₃)}
  let R_edges : Finset (Sym2 V) :=
    {s(x i₁, x ni₁), s(x i₂, x ni₂), s(x i₃, x ni₃),
      s(y j₁, y nj₁), s(y j₂, y nj₂), s(y j₃, y nj₃)}
  let H : SimpleGraph V := C₁ ⊔ SimpleGraph.fromEdgeSet (A_edges : Set (Sym2 V))
  let fXY : Fin L ⊕ Fin L' → V := Sum.elim x y
  have hfXY_inj : Function.Injective fXY := sum_elim_inj hKK' hx_inj hy_inj hx_range hy_range
  let A₀ : List (Fin L ⊕ Fin L') := (wrapFwd L i₁.1 i₃.1 i₁.2 i₃.2).map Sum.inl
  let B₀ : List (Fin L ⊕ Fin L') := (wrapBwd L' j₁.1 j₃.1 j₁.2 j₃.2).map Sum.inr
  let A₁ : List (Fin L ⊕ Fin L') := (fwdIdx L' (j₁.1 + 1) j₂.1 j₂.2).map Sum.inr
  let B₁ : List (Fin L ⊕ Fin L') := (bwdIdx L (i₁.1 + 1) i₂.1 i₂.2).map Sum.inl
  let A₂ : List (Fin L ⊕ Fin L') := (fwdIdx L' (j₂.1 + 1) j₃.1 j₃.2).map Sum.inr
  let B₂ : List (Fin L ⊕ Fin L') := (bwdIdx L (i₂.1 + 1) i₃.1 i₃.2).map Sum.inl
  let I₀ : List (Fin L ⊕ Fin L') := A₀ ++ B₀
  let I₁ : List (Fin L ⊕ Fin L') := A₁ ++ B₁
  let I₂ : List (Fin L ⊕ Fin L') := A₂ ++ B₂
  let I_fn : Fin 3 → List (Fin L ⊕ Fin L') := ![I₀, I₁, I₂]
  have hGA : ∀ e ∈ A_edges, e ∈ G.edgeSet := by
    intro e he
    simp only [A_edges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hred1a
    · exact hred1b
    · exact hred2a
    · exact hred2b
    · exact hred3a
    · exact hred3b
  have hlen0 : 3 ≤ I₀.length := by
    simp only [I₀, A₀, B₀, List.length_append, List.length_map, wrapFwd_length, wrapBwd_length]
    omega
  have hlen1 : 3 ≤ I₁.length := by
    simp only [I₁, A₁, B₁, List.length_append, List.length_map, fwdIdx_length, bwdIdx_length]
    omega
  have hlen2 : 3 ≤ I₂.length := by
    simp only [I₂, A₂, B₂, List.length_append, List.length_map, fwdIdx_length, bwdIdx_length]
    omega
  have hlen : ∀ r : Fin 3, 3 ≤ (I_fn r).length := by
    intro r; fin_cases r <;> assumption
  have hnd0 : I₀.Nodup :=
    nodup_sum_append (nodup_wrapFwd (by omega) i₁.2 i₃.2) (nodup_wrapBwd (by omega) j₁.2 j₃.2)
  have hnd1 : I₁.Nodup := nodup_sum_append_swap (nodup_fwdIdx j₂.2) (nodup_bwdIdx i₂.2)
  have hnd2 : I₂.Nodup := nodup_sum_append_swap (nodup_fwdIdx j₃.2) (nodup_bwdIdx i₃.2)
  have hnodup : ∀ r : Fin 3, (I_fn r).Nodup := by
    intro r; fin_cases r <;> assumption
  have hdisj : Pairwise (fun r s : Fin 3 ↦ ∀ z, ¬ (z ∈ I_fn r ∧ z ∈ I_fn s)) := by
    intro r s hrs z ⟨hr, hs⟩
    rcases z with t | t
    · fin_cases r <;> fin_cases s <;>
        first
        | exact hrs rfl
        | (dsimp [I_fn, I₀, I₁, I₂, A₀, B₀, A₁, B₁, A₂, B₂] at hr hs
           simp only [List.mem_append, List.mem_map, Sum.inl.injEq, reduceCtorEq, and_false,
             exists_false, or_false, false_or, exists_eq_right, mem_wrapFwd, mem_bwdIdx] at hr hs
           omega)
    · fin_cases r <;> fin_cases s <;>
        first
        | exact hrs rfl
        | (dsimp [I_fn, I₀, I₁, I₂, A₀, B₀, A₁, B₁, A₂, B₂] at hr hs
           simp only [List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq, and_false,
             exists_false, or_false, false_or, exists_eq_right, mem_wrapBwd, mem_fwdIdx] at hr hs
           omega)
  have hcover : ∀ z : Fin L ⊕ Fin L', ∃ r : Fin 3, z ∈ I_fn r := by
    rintro (t | t)
    · by_cases h0 : t.1 ≤ i₁.1 ∨ i₃.1 < t.1
      · exact ⟨0, List.mem_append_left _ (List.mem_map_of_mem ((mem_wrapFwd i₁.2 i₃.2).mpr h0))⟩
      · by_cases h1 : t.1 ≤ i₂.1
        · exact ⟨1, List.mem_append_right _
            (List.mem_map_of_mem ((mem_bwdIdx i₂.2).mpr (by omega)))⟩
        · exact ⟨2, List.mem_append_right _
            (List.mem_map_of_mem ((mem_bwdIdx i₃.2).mpr (by omega)))⟩
    · by_cases h0 : t.1 ≤ j₁.1 ∨ j₃.1 < t.1
      · exact ⟨0, List.mem_append_right _ (List.mem_map_of_mem ((mem_wrapBwd j₁.2 j₃.2).mpr h0))⟩
      · by_cases h1 : t.1 ≤ j₂.1
        · exact ⟨1, List.mem_append_left _
            (List.mem_map_of_mem ((mem_fwdIdx j₂.2).mpr (by omega)))⟩
        · exact ⟨2, List.mem_append_left _
            (List.mem_map_of_mem ((mem_fwdIdx j₃.2).mpr (by omega)))⟩
  have hle : ∀ r : Fin 3, cycleListGraph ((I_fn r).map fXY) ≤ H := by
    intro r
    fin_cases r
    · have hA0' : wrapFwd L i₁.1 i₃.1 i₁.2 i₃.2 ≠ [] := wrapFwd_ne_nil i₁.2 i₃.2
      have hB0' : wrapBwd L' j₁.1 j₃.1 j₁.2 j₃.2 ≠ [] := wrapBwd_ne_nil j₁.2 j₃.2
      have hA0 : A₀ ≠ [] := by simpa [A₀] using hA0'
      have hB0 : B₀ ≠ [] := by simpa [B₀] using hB0'
      refine cycleListGraph_le_append_map hA0 hB0 hlen0
        (consecRel_map (consecRel_wrapFwd i₁.2 i₃.2 x le_sup_left hx_adj))
        (consecRel_map (consecRel_wrapBwd j₁.2 j₃.2 y le_sup_left hy_adj)) ?_ ?_
      · rw [List.getLast_map hA0, List.head_map hB0, wrapFwd_getLast, wrapBwd_head]
        exact adj_sup_fromEdgeSet_of_mem hred1a (by simp [A_edges, fXY])
      · rw [List.getLast_map hB0, List.head_map hA0, wrapBwd_getLast, wrapFwd_head]
        exact (adj_sup_fromEdgeSet_of_mem hred3b (by simp [A_edges, ni₃, nj₃])).symm
    · have hA1' : fwdIdx L' (j₁.1 + 1) j₂.1 j₂.2 ≠ [] := fwdIdx_ne_nil (by omega) j₂.2
      have hB1' : bwdIdx L (i₁.1 + 1) i₂.1 i₂.2 ≠ [] := bwdIdx_ne_nil (by omega) i₂.2
      have hA1 : A₁ ≠ [] := by simpa [A₁] using hA1'
      have hB1 : B₁ ≠ [] := by simpa [B₁] using hB1'
      refine cycleListGraph_le_append_map hA1 hB1 hlen1
        (consecRel_map (consecRel_fwdIdx j₂.2 y le_sup_left hy_adj))
        (consecRel_map (consecRel_bwdIdx i₂.2 x le_sup_left hx_adj)) ?_ ?_
      · rw [List.getLast_map hA1, List.head_map hB1]
        have h1 : (fwdIdx L' (j₁.1 + 1) j₂.1 j₂.2).getLast hA1' = j₂ :=
          Fin.ext (fwdIdx_getLast (by omega) j₂.2)
        have h2 : (bwdIdx L (i₁.1 + 1) i₂.1 i₂.2).head hB1' = i₂ :=
          Fin.ext (bwdIdx_head (by omega) i₂.2)
        rw [h1, h2]
        exact (adj_sup_fromEdgeSet_of_mem hred2a (by simp [A_edges])).symm
      · rw [List.getLast_map hB1, List.head_map hA1]
        have h1 : (bwdIdx L (i₁.1 + 1) i₂.1 i₂.2).getLast hB1' = ni₁ :=
          Fin.ext ((bwdIdx_getLast (by omega) i₂.2).trans (Nat.mod_eq_of_lt (by omega)).symm)
        have h2 : (fwdIdx L' (j₁.1 + 1) j₂.1 j₂.2).head hA1' = nj₁ :=
          Fin.ext ((fwdIdx_head (by omega) j₂.2).trans (Nat.mod_eq_of_lt (by omega)).symm)
        rw [h1, h2]
        exact adj_sup_fromEdgeSet_of_mem hred1b (by simp [A_edges, fXY, ni₁, nj₁])
    · have hA2' : fwdIdx L' (j₂.1 + 1) j₃.1 j₃.2 ≠ [] := fwdIdx_ne_nil (by omega) j₃.2
      have hB2' : bwdIdx L (i₂.1 + 1) i₃.1 i₃.2 ≠ [] := bwdIdx_ne_nil (by omega) i₃.2
      have hA2 : A₂ ≠ [] := by simpa [A₂] using hA2'
      have hB2 : B₂ ≠ [] := by simpa [B₂] using hB2'
      refine cycleListGraph_le_append_map hA2 hB2 hlen2
        (consecRel_map (consecRel_fwdIdx j₃.2 y le_sup_left hy_adj))
        (consecRel_map (consecRel_bwdIdx i₃.2 x le_sup_left hx_adj)) ?_ ?_
      · rw [List.getLast_map hA2, List.head_map hB2]
        have h1 : (fwdIdx L' (j₂.1 + 1) j₃.1 j₃.2).getLast hA2' = j₃ :=
          Fin.ext (fwdIdx_getLast (by omega) j₃.2)
        have h2 : (bwdIdx L (i₂.1 + 1) i₃.1 i₃.2).head hB2' = i₃ :=
          Fin.ext (bwdIdx_head (by omega) i₃.2)
        rw [h1, h2]
        exact (adj_sup_fromEdgeSet_of_mem hred3a (by simp [A_edges])).symm
      · rw [List.getLast_map hB2, List.head_map hA2]
        have h1 : (bwdIdx L (i₂.1 + 1) i₃.1 i₃.2).getLast hB2' = ni₂ :=
          Fin.ext ((bwdIdx_getLast (by omega) i₃.2).trans (Nat.mod_eq_of_lt (by omega)).symm)
        have h2 : (fwdIdx L' (j₂.1 + 1) j₃.1 j₃.2).head hA2' = nj₂ :=
          Fin.ext ((fwdIdx_head (by omega) j₃.2).trans (Nat.mod_eq_of_lt (by omega)).symm)
        rw [h1, h2]
        exact adj_sup_fromEdgeSet_of_mem hred2b (by simp [A_edges, fXY, ni₂, nj₂])
  have hremX : ∀ t : Fin L,
      s(x t, x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) ∈ R_edges ∨
      ∃ r : Fin 3,
        s(x t, x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) ∈
          (cycleListGraph ((I_fn r).map fXY)).edgeSet := by
    intro t
    by_cases ht1 : t = i₁
    · left; subst ht1; simp [R_edges, ni₁]
    · by_cases ht2 : t = i₂
      · left; subst ht2; simp [R_edges, ni₂]
      · by_cases ht3 : t = i₃
        · left; subst ht3; simp [R_edges, ni₃]
        · right
          have ht1' : t.1 ≠ i₁.1 := fun e ↦ ht1 (Fin.ext e)
          have ht2' : t.1 ≠ i₂.1 := fun e ↦ ht2 (Fin.ext e)
          have ht3' : t.1 ≠ i₃.1 := fun e ↦ ht3 (Fin.ext e)
          by_cases hwrap : t.1 < i₁.1 ∨ i₃.1 < t.1
          · exact ⟨0, edge_of_consec_map_left (f := fXY) hlen0 (hnd0.map hfXY_inj)
              (consec_map (consec_wrapFwd i₁.2 i₃.2 hwrap))⟩
          · have hsucc : (⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨t.1 + 1, by omega⟩ := fin_mk_succ_mod_eq (by omega)
            rw [hsucc]
            by_cases hseg : t.1 < i₂.1
            · exact ⟨1, edge_of_consec_symm_map_right (f := fXY) hlen1 (hnd1.map hfXY_inj)
                (consec_map (consec_bwdIdx i₂.2 (by omega) hseg))⟩
            · exact ⟨2, edge_of_consec_symm_map_right (f := fXY) hlen2 (hnd2.map hfXY_inj)
                (consec_map (consec_bwdIdx i₃.2 (by omega) (by omega)))⟩
  have hremY : ∀ t : Fin L',
      s(y t, y ⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩) ∈ R_edges ∨
      ∃ r : Fin 3,
        s(y t, y ⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩) ∈
          (cycleListGraph ((I_fn r).map fXY)).edgeSet := by
    intro t
    by_cases ht1 : t = j₁
    · left; subst ht1; simp [R_edges, nj₁]
    · by_cases ht2 : t = j₂
      · left; subst ht2; simp [R_edges, nj₂]
      · by_cases ht3 : t = j₃
        · left; subst ht3; simp [R_edges, nj₃]
        · right
          have ht1' : t.1 ≠ j₁.1 := fun e ↦ ht1 (Fin.ext e)
          have ht2' : t.1 ≠ j₂.1 := fun e ↦ ht2 (Fin.ext e)
          have ht3' : t.1 ≠ j₃.1 := fun e ↦ ht3 (Fin.ext e)
          by_cases hwrap : t.1 < j₁.1 ∨ j₃.1 < t.1
          · exact ⟨0, edge_of_consec_symm_map_right (f := fXY) hlen0 (hnd0.map hfXY_inj)
              (consec_map (consec_wrapBwd j₁.2 j₃.2 hwrap))⟩
          · have hsucc : (⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩ : Fin L') =
                ⟨t.1 + 1, by omega⟩ := fin_mk_succ_mod_eq (by omega)
            rw [hsucc]
            by_cases hseg : t.1 < j₂.1
            · exact ⟨1, edge_of_consec_map_left (f := fXY) hlen1 (hnd1.map hfXY_inj)
                (consec_map (consec_fwdIdx j₂.2 (by omega) hseg))⟩
            · exact ⟨2, edge_of_consec_map_left (f := fXY) hlen2 (hnd2.map hfXY_inj)
                (consec_map (consec_fwdIdx j₃.2 (by omega) (by omega)))⟩
  obtain ⟨C₂, h2f, hcnt, hdiff⟩ :=
    switch_two_cycles_bridge hC₁ hKK' hL hL' hx_inj hy_inj hx_range hy_range hx_adj hy_adj
      I_fn A_edges R_edges hGA hlen hnodup hdisj hcover hle hremX hremY
  refine ⟨C₂, h2f, hcnt, hdiff.trans ?_⟩
  have hAcard : A_edges.card ≤ 6 := card_six_le _ _ _ _ _ _
  have hRcard : R_edges.card ≤ 6 := card_six_le _ _ _ _ _ _
  omega

/-! ### Case 4: Three Anti-Monotone Blue Chords Between Two Distinct Cycles -/

/-- Three anti-monotone blue chords between two distinct cycles of a $2$-factor, whose endpoints on
the first cycle have cyclic gaps at least `2`, reconfigure the two cycles into three cycles while
changing at most `12` edges. -/
theorem case4_blue_antimonotone_two_cycles {V : Type*} [Finite V] {G C₁ : SimpleGraph V}
    (hC₁ : IsTwoFactor G C₁) {K K' : C₁.ConnectedComponent} (hKK' : K ≠ K')
    {L L' : ℕ} (hL : 3 ≤ L) (hL' : 3 ≤ L') {x : Fin L → V} {y : Fin L' → V}
    (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hx_range : Set.range x = K.supp) (hy_range : Set.range y = K'.supp)
    (hx_adj : ∀ t : Fin L, C₁.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hy_adj : ∀ t : Fin L', C₁.Adj (y t) (y ⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩))
    {i₁ i₂ i₃ : Fin L} (hi12 : i₁.1 + 2 ≤ i₂.1) (hi23 : i₂.1 + 2 ≤ i₃.1)
    (hi31 : i₃.1 + 2 ≤ L + i₁.1)
    {j₁ j₂ j₃ : Fin L'} (hj12 : j₁.1 < j₂.1) (hj23 : j₂.1 < j₃.1)
    (hblue1a : G.Adj (x i₁) (y ⟨(j₃.1 + 1) % L', Nat.mod_lt _ (by omega)⟩))
    (hblue1b : G.Adj (x ⟨(i₁.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) (y j₃))
    (hblue2a : G.Adj (x i₂) (y ⟨(j₂.1 + 1) % L', Nat.mod_lt _ (by omega)⟩))
    (hblue2b : G.Adj (x ⟨(i₂.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) (y j₂))
    (hblue3a : G.Adj (x i₃) (y ⟨(j₁.1 + 1) % L', Nat.mod_lt _ (by omega)⟩))
    (hblue3b : G.Adj (x ⟨(i₃.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) (y j₁)) :
    ∃ C₂ : SimpleGraph V,
      IsTwoFactor G C₂ ∧
      cycleCount C₂ = cycleCount C₁ + 1 ∧
      (symmDiff C₂.edgeSet C₁.edgeSet).ncard ≤ 12 := by
  classical
  let ni₁ : Fin L := ⟨(i₁.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  let ni₂ : Fin L := ⟨(i₂.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  let ni₃ : Fin L := ⟨(i₃.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  let nj₁ : Fin L' := ⟨(j₁.1 + 1) % L', Nat.mod_lt _ (by omega)⟩
  let nj₂ : Fin L' := ⟨(j₂.1 + 1) % L', Nat.mod_lt _ (by omega)⟩
  let nj₃ : Fin L' := ⟨(j₃.1 + 1) % L', Nat.mod_lt _ (by omega)⟩
  let A_edges : Finset (Sym2 V) :=
    {s(x i₁, y nj₃), s(x ni₁, y j₃), s(x i₂, y nj₂),
      s(x ni₂, y j₂), s(x i₃, y nj₁), s(x ni₃, y j₁)}
  let R_edges : Finset (Sym2 V) :=
    {s(x i₁, x ni₁), s(x i₂, x ni₂), s(x i₃, x ni₃),
      s(y j₁, y nj₁), s(y j₂, y nj₂), s(y j₃, y nj₃)}
  let H : SimpleGraph V := C₁ ⊔ SimpleGraph.fromEdgeSet (A_edges : Set (Sym2 V))
  let fXY : Fin L ⊕ Fin L' → V := Sum.elim x y
  have hfXY_inj : Function.Injective fXY := sum_elim_inj hKK' hx_inj hy_inj hx_range hy_range
  let A₀ : List (Fin L ⊕ Fin L') := (wrapFwd L' j₁.1 j₃.1 j₁.2 j₃.2).map Sum.inr
  let B₀ : List (Fin L ⊕ Fin L') := (wrapFwd L i₁.1 i₃.1 i₁.2 i₃.2).map Sum.inl
  let A₁ : List (Fin L ⊕ Fin L') := (bwdIdx L' (j₂.1 + 1) j₃.1 j₃.2).map Sum.inr
  let B₁ : List (Fin L ⊕ Fin L') := (bwdIdx L (i₁.1 + 1) i₂.1 i₂.2).map Sum.inl
  let A₂ : List (Fin L ⊕ Fin L') := (bwdIdx L' (j₁.1 + 1) j₂.1 j₂.2).map Sum.inr
  let B₂ : List (Fin L ⊕ Fin L') := (bwdIdx L (i₂.1 + 1) i₃.1 i₃.2).map Sum.inl
  let I₀ : List (Fin L ⊕ Fin L') := A₀ ++ B₀
  let I₁ : List (Fin L ⊕ Fin L') := A₁ ++ B₁
  let I₂ : List (Fin L ⊕ Fin L') := A₂ ++ B₂
  let I_fn : Fin 3 → List (Fin L ⊕ Fin L') := ![I₀, I₁, I₂]
  have hGA : ∀ e ∈ A_edges, e ∈ G.edgeSet := by
    intro e he
    simp only [A_edges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hblue1a
    · exact hblue1b
    · exact hblue2a
    · exact hblue2b
    · exact hblue3a
    · exact hblue3b
  have hlen0 : 3 ≤ I₀.length := by
    simp only [I₀, A₀, B₀, List.length_append, List.length_map, wrapFwd_length]
    omega
  have hlen1 : 3 ≤ I₁.length := by
    simp only [I₁, A₁, B₁, List.length_append, List.length_map, bwdIdx_length]
    omega
  have hlen2 : 3 ≤ I₂.length := by
    simp only [I₂, A₂, B₂, List.length_append, List.length_map, bwdIdx_length]
    omega
  have hlen : ∀ r : Fin 3, 3 ≤ (I_fn r).length := by
    intro r; fin_cases r <;> assumption
  have hnd0 : I₀.Nodup :=
    nodup_sum_append_swap (nodup_wrapFwd (by omega) j₁.2 j₃.2) (nodup_wrapFwd (by omega) i₁.2 i₃.2)
  have hnd1 : I₁.Nodup := nodup_sum_append_swap (nodup_bwdIdx j₃.2) (nodup_bwdIdx i₂.2)
  have hnd2 : I₂.Nodup := nodup_sum_append_swap (nodup_bwdIdx j₂.2) (nodup_bwdIdx i₃.2)
  have hnodup : ∀ r : Fin 3, (I_fn r).Nodup := by
    intro r; fin_cases r <;> assumption
  have hdisj : Pairwise (fun r s : Fin 3 ↦ ∀ z, ¬ (z ∈ I_fn r ∧ z ∈ I_fn s)) := by
    intro r s hrs z ⟨hr, hs⟩
    rcases z with t | t
    · fin_cases r <;> fin_cases s <;>
        first
        | exact hrs rfl
        | (dsimp [I_fn, I₀, I₁, I₂, A₀, B₀, A₁, B₁, A₂, B₂] at hr hs
           simp only [List.mem_append, List.mem_map, Sum.inl.injEq, reduceCtorEq, and_false,
             exists_false, false_or, exists_eq_right, mem_wrapFwd, mem_bwdIdx] at hr hs
           omega)
    · fin_cases r <;> fin_cases s <;>
        first
        | exact hrs rfl
        | (dsimp [I_fn, I₀, I₁, I₂, A₀, B₀, A₁, B₁, A₂, B₂] at hr hs
           simp only [List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq, and_false,
             exists_false, or_false, exists_eq_right, mem_wrapFwd, mem_bwdIdx] at hr hs
           omega)
  have hcover : ∀ z : Fin L ⊕ Fin L', ∃ r : Fin 3, z ∈ I_fn r := by
    rintro (t | t)
    · by_cases h0 : t.1 ≤ i₁.1 ∨ i₃.1 < t.1
      · exact ⟨0, List.mem_append_right _ (List.mem_map_of_mem ((mem_wrapFwd i₁.2 i₃.2).mpr h0))⟩
      · by_cases h1 : t.1 ≤ i₂.1
        · exact ⟨1, List.mem_append_right _
            (List.mem_map_of_mem ((mem_bwdIdx i₂.2).mpr (by omega)))⟩
        · exact ⟨2, List.mem_append_right _
            (List.mem_map_of_mem ((mem_bwdIdx i₃.2).mpr (by omega)))⟩
    · by_cases h0 : t.1 ≤ j₁.1 ∨ j₃.1 < t.1
      · exact ⟨0, List.mem_append_left _ (List.mem_map_of_mem ((mem_wrapFwd j₁.2 j₃.2).mpr h0))⟩
      · by_cases h1 : j₂.1 + 1 ≤ t.1
        · exact ⟨1, List.mem_append_left _
            (List.mem_map_of_mem ((mem_bwdIdx j₃.2).mpr (by omega)))⟩
        · exact ⟨2, List.mem_append_left _
            (List.mem_map_of_mem ((mem_bwdIdx j₂.2).mpr (by omega)))⟩
  have hle : ∀ r : Fin 3, cycleListGraph ((I_fn r).map fXY) ≤ H := by
    intro r
    fin_cases r
    · have hA0' : wrapFwd L' j₁.1 j₃.1 j₁.2 j₃.2 ≠ [] := wrapFwd_ne_nil j₁.2 j₃.2
      have hB0' : wrapFwd L i₁.1 i₃.1 i₁.2 i₃.2 ≠ [] := wrapFwd_ne_nil i₁.2 i₃.2
      have hA0 : A₀ ≠ [] := by simpa [A₀] using hA0'
      have hB0 : B₀ ≠ [] := by simpa [B₀] using hB0'
      refine cycleListGraph_le_append_map hA0 hB0 hlen0
        (consecRel_map (consecRel_wrapFwd j₁.2 j₃.2 y le_sup_left hy_adj))
        (consecRel_map (consecRel_wrapFwd i₁.2 i₃.2 x le_sup_left hx_adj)) ?_ ?_
      · rw [List.getLast_map hA0, List.head_map hB0, wrapFwd_getLast, wrapFwd_head]
        exact (adj_sup_fromEdgeSet_of_mem hblue3b (by simp [A_edges, ni₃])).symm
      · rw [List.getLast_map hB0, List.head_map hA0, wrapFwd_getLast, wrapFwd_head]
        exact adj_sup_fromEdgeSet_of_mem hblue1a (by simp [A_edges, fXY, nj₃])
    · have hA1' : bwdIdx L' (j₂.1 + 1) j₃.1 j₃.2 ≠ [] := bwdIdx_ne_nil (by omega) j₃.2
      have hB1' : bwdIdx L (i₁.1 + 1) i₂.1 i₂.2 ≠ [] := bwdIdx_ne_nil (by omega) i₂.2
      have hA1 : A₁ ≠ [] := by simpa [A₁] using hA1'
      have hB1 : B₁ ≠ [] := by simpa [B₁] using hB1'
      refine cycleListGraph_le_append_map hA1 hB1 hlen1
        (consecRel_map (consecRel_bwdIdx j₃.2 y le_sup_left hy_adj))
        (consecRel_map (consecRel_bwdIdx i₂.2 x le_sup_left hx_adj)) ?_ ?_
      · rw [List.getLast_map hA1, List.head_map hB1]
        have h1 : (bwdIdx L' (j₂.1 + 1) j₃.1 j₃.2).getLast hA1' = nj₂ :=
          Fin.ext ((bwdIdx_getLast (by omega) j₃.2).trans (Nat.mod_eq_of_lt (by omega)).symm)
        have h2 : (bwdIdx L (i₁.1 + 1) i₂.1 i₂.2).head hB1' = i₂ :=
          Fin.ext (bwdIdx_head (by omega) i₂.2)
        rw [h1, h2]
        exact (adj_sup_fromEdgeSet_of_mem hblue2a (by simp [A_edges, nj₂])).symm
      · rw [List.getLast_map hB1, List.head_map hA1]
        have h1 : (bwdIdx L (i₁.1 + 1) i₂.1 i₂.2).getLast hB1' = ni₁ :=
          Fin.ext ((bwdIdx_getLast (by omega) i₂.2).trans (Nat.mod_eq_of_lt (by omega)).symm)
        have h2 : (bwdIdx L' (j₂.1 + 1) j₃.1 j₃.2).head hA1' = j₃ :=
          Fin.ext (bwdIdx_head (by omega) j₃.2)
        rw [h1, h2]
        exact adj_sup_fromEdgeSet_of_mem hblue1b (by simp [A_edges, fXY, ni₁])
    · have hA2' : bwdIdx L' (j₁.1 + 1) j₂.1 j₂.2 ≠ [] := bwdIdx_ne_nil (by omega) j₂.2
      have hB2' : bwdIdx L (i₂.1 + 1) i₃.1 i₃.2 ≠ [] := bwdIdx_ne_nil (by omega) i₃.2
      have hA2 : A₂ ≠ [] := by simpa [A₂] using hA2'
      have hB2 : B₂ ≠ [] := by simpa [B₂] using hB2'
      refine cycleListGraph_le_append_map hA2 hB2 hlen2
        (consecRel_map (consecRel_bwdIdx j₂.2 y le_sup_left hy_adj))
        (consecRel_map (consecRel_bwdIdx i₃.2 x le_sup_left hx_adj)) ?_ ?_
      · rw [List.getLast_map hA2, List.head_map hB2]
        have h1 : (bwdIdx L' (j₁.1 + 1) j₂.1 j₂.2).getLast hA2' = nj₁ :=
          Fin.ext ((bwdIdx_getLast (by omega) j₂.2).trans (Nat.mod_eq_of_lt (by omega)).symm)
        have h2 : (bwdIdx L (i₂.1 + 1) i₃.1 i₃.2).head hB2' = i₃ :=
          Fin.ext (bwdIdx_head (by omega) i₃.2)
        rw [h1, h2]
        exact (adj_sup_fromEdgeSet_of_mem hblue3a (by simp [A_edges, nj₁])).symm
      · rw [List.getLast_map hB2, List.head_map hA2]
        have h1 : (bwdIdx L (i₂.1 + 1) i₃.1 i₃.2).getLast hB2' = ni₂ :=
          Fin.ext ((bwdIdx_getLast (by omega) i₃.2).trans (Nat.mod_eq_of_lt (by omega)).symm)
        have h2 : (bwdIdx L' (j₁.1 + 1) j₂.1 j₂.2).head hA2' = j₂ :=
          Fin.ext (bwdIdx_head (by omega) j₂.2)
        rw [h1, h2]
        exact adj_sup_fromEdgeSet_of_mem hblue2b (by simp [A_edges, fXY, ni₂])
  have hremX : ∀ t : Fin L,
      s(x t, x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) ∈ R_edges ∨
      ∃ r : Fin 3,
        s(x t, x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) ∈
          (cycleListGraph ((I_fn r).map fXY)).edgeSet := by
    intro t
    by_cases ht1 : t = i₁
    · left; subst ht1; simp [R_edges, ni₁]
    · by_cases ht2 : t = i₂
      · left; subst ht2; simp [R_edges, ni₂]
      · by_cases ht3 : t = i₃
        · left; subst ht3; simp [R_edges, ni₃]
        · right
          have ht1' : t.1 ≠ i₁.1 := fun e ↦ ht1 (Fin.ext e)
          have ht2' : t.1 ≠ i₂.1 := fun e ↦ ht2 (Fin.ext e)
          have ht3' : t.1 ≠ i₃.1 := fun e ↦ ht3 (Fin.ext e)
          by_cases hwrap : t.1 < i₁.1 ∨ i₃.1 < t.1
          · exact ⟨0, edge_of_consec_map_right (f := fXY) hlen0 (hnd0.map hfXY_inj)
              (consec_map (consec_wrapFwd i₁.2 i₃.2 hwrap))⟩
          · have hsucc : (⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨t.1 + 1, by omega⟩ := fin_mk_succ_mod_eq (by omega)
            rw [hsucc]
            by_cases hseg : t.1 < i₂.1
            · exact ⟨1, edge_of_consec_symm_map_right (f := fXY) hlen1 (hnd1.map hfXY_inj)
                (consec_map (consec_bwdIdx i₂.2 (by omega) hseg))⟩
            · exact ⟨2, edge_of_consec_symm_map_right (f := fXY) hlen2 (hnd2.map hfXY_inj)
                (consec_map (consec_bwdIdx i₃.2 (by omega) (by omega)))⟩
  have hremY : ∀ t : Fin L',
      s(y t, y ⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩) ∈ R_edges ∨
      ∃ r : Fin 3,
        s(y t, y ⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩) ∈
          (cycleListGraph ((I_fn r).map fXY)).edgeSet := by
    intro t
    by_cases ht1 : t = j₁
    · left; subst ht1; simp [R_edges, nj₁]
    · by_cases ht2 : t = j₂
      · left; subst ht2; simp [R_edges, nj₂]
      · by_cases ht3 : t = j₃
        · left; subst ht3; simp [R_edges, nj₃]
        · right
          have ht1' : t.1 ≠ j₁.1 := fun e ↦ ht1 (Fin.ext e)
          have ht2' : t.1 ≠ j₂.1 := fun e ↦ ht2 (Fin.ext e)
          have ht3' : t.1 ≠ j₃.1 := fun e ↦ ht3 (Fin.ext e)
          by_cases hwrap : t.1 < j₁.1 ∨ j₃.1 < t.1
          · exact ⟨0, edge_of_consec_map_left (f := fXY) hlen0 (hnd0.map hfXY_inj)
              (consec_map (consec_wrapFwd j₁.2 j₃.2 hwrap))⟩
          · have hsucc : (⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩ : Fin L') =
                ⟨t.1 + 1, by omega⟩ := fin_mk_succ_mod_eq (by omega)
            rw [hsucc]
            by_cases hseg : j₂.1 + 1 ≤ t.1
            · exact ⟨1, edge_of_consec_symm_map_left (f := fXY) hlen1 (hnd1.map hfXY_inj)
                (consec_map (consec_bwdIdx j₃.2 hseg (by omega)))⟩
            · exact ⟨2, edge_of_consec_symm_map_left (f := fXY) hlen2 (hnd2.map hfXY_inj)
                (consec_map (consec_bwdIdx j₂.2 (by omega) (by omega)))⟩
  obtain ⟨C₂, h2f, hcnt, hdiff⟩ :=
    switch_two_cycles_bridge hC₁ hKK' hL hL' hx_inj hy_inj hx_range hy_range hx_adj hy_adj
      I_fn A_edges R_edges hGA hlen hnodup hdisj hcover hle hremX hremY
  refine ⟨C₂, h2f, hcnt, hdiff.trans ?_⟩
  have hAcard : A_edges.card ≤ 6 := card_six_le _ _ _ _ _ _
  have hRcard : R_edges.card ≤ 6 := card_six_le _ _ _ _ _ _
  omega

end Papers.arxiv_2605_11288
