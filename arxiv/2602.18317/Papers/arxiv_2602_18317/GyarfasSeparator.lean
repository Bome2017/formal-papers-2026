module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Édouard Bonnet, Jadwiga Czyżewska, Tomáš
   Masařík, Marcin Pilipczuk, Paweł Rzążewski, "QPTAS for MWIS and finding large sparse induced
   subgraphs in graphs with few independent long holes", arXiv:2602.18317,
   https://arxiv.org/abs/2602.18317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18317.BFS

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gyárfás-Path Balanced Separator for $C_{\ge t}$-Free Graphs (`arXiv:2602.18317`)

Provides a completely self-contained, polynomial-time balanced separator theorem for graphs with
no hole of length at least `t` (`t ≥ 4`): deleting the closed neighborhood of at most `t - 2`
vertices (the tail of a Gyárfás induced path) leaves every connected component of size at most
`|V(G)| / 2`. This eliminates external citations for the $C_{\ge t}$-free branch of Claim 1
(`clm:set_X`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2602_18317.findGyarfasSeparator`: step-counted Gyárfás-path algorithm returning
  a vertex set `Q` of size at most `t - 2` in polynomial time.

## Main results

* `Papers.arxiv_2602_18317.gyarfas_balanced_separator_spec`: if `t ≥ 4` and `¬ HasLongHole G t`,
  then `findGyarfasSeparator rep t` returns `Q` with `Q.card ≤ t - 2` in polynomial time such that
  every connected component of `G - N_G[Q]` has cardinality at most `|V(G)| / 2`.
-/

public section

namespace Papers.arxiv_2602_18317

open SimpleGraph Cslib.Algorithms.Lean

section GyarfasSeparator

variable {V : Type*}

/-- Find the first component `C` in `comps` with `2 * C.card > n`, step-counted. -/
private def findHeavyComp (n : ℕ) : List (Finset V) → TimeM ℕ (Option (Finset V))
  | [] => ⟨none, 1⟩
  | C :: cs =>
    charge 1 <|
      if n < 2 * C.card then ⟨some C, 1⟩
      else findHeavyComp n cs

private lemma findHeavyComp_time_le (n : ℕ) (comps : List (Finset V)) :
    (findHeavyComp n comps).time ≤ comps.length + 2 := by
  induction comps with
  | nil => simp [findHeavyComp]
  | cons C cs ih =>
    simp only [findHeavyComp, charge_time, List.length_cons]
    split_ifs
    · dsimp only; omega
    · omega

private lemma findHeavyComp_spec (n : ℕ) (comps : List (Finset V)) :
    match (findHeavyComp n comps).ret with
    | none => ∀ C ∈ comps, 2 * C.card ≤ n
    | some C => C ∈ comps ∧ n < 2 * C.card := by
  induction comps with
  | nil => simp [findHeavyComp]
  | cons C cs ih =>
    simp only [findHeavyComp, charge_ret]
    split_ifs with h
    · exact ⟨List.mem_cons_self, h⟩
    · cases hres : (findHeavyComp n cs).ret with
      | none =>
        rw [hres] at ih
        intro D hD
        rcases List.mem_cons.mp hD with rfl | hD'
        · omega
        · exact ih D hD'
      | some D =>
        rw [hres] at ih
        exact ⟨List.mem_cons_of_mem C ih.1, ih.2⟩

/-- Scan `vs` for a vertex `u ∈ Cprev` adjacent to `vk` that also has a neighbor in `C`. -/
private def findExtensionVert [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Cprev C : Finset V) (vk : V) : List V → TimeM ℕ (Option V)
  | [] => ⟨none, 1⟩
  | u :: us =>
    charge 1 <|
      if decide (u ∈ Cprev ∧ G.Adj vk u ∧ ∃ w ∈ C, G.Adj u w) then ⟨some u, C.card + 1⟩
      else charge (C.card + 1) (findExtensionVert G Cprev C vk us)

private lemma findExtensionVert_time_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Cprev C : Finset V) (vk : V) (vs : List V) :
    (findExtensionVert G Cprev C vk vs).time ≤ vs.length * (C.card + 2) + 2 := by
  induction vs with
  | nil => simp [findExtensionVert]
  | cons u us ih =>
    simp only [findExtensionVert, charge_time, List.length_cons]
    split_ifs
    · dsimp only; nlinarith
    · simp only [charge_time]; nlinarith

private lemma findExtensionVert_spec [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Cprev C : Finset V) (vk : V) (vs : List V) :
    match (findExtensionVert G Cprev C vk vs).ret with
    | none => ∀ u ∈ vs, ¬ (u ∈ Cprev ∧ G.Adj vk u ∧ ∃ w ∈ C, G.Adj u w)
    | some u => u ∈ vs ∧ u ∈ Cprev ∧ G.Adj vk u ∧ ∃ w ∈ C, G.Adj u w := by
  induction vs with
  | nil => simp [findExtensionVert]
  | cons u us ih =>
    simp only [findExtensionVert, charge_ret]
    split_ifs with h
    · simp only [decide_eq_true_eq] at h
      exact ⟨List.mem_cons_self, h⟩
    · simp only [decide_eq_true_eq] at h
      simp only [charge_ret]
      cases hres : (findExtensionVert G Cprev C vk us).ret with
      | none =>
        rw [hres] at ih
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact h
        · exact ih z hz'
      | some z =>
        rw [hres] at ih
        exact ⟨List.mem_cons_of_mem u ih.1, ih.2⟩

/-- Main Gyárfás-path loop maintaining the reversed induced path `P_rev = [v_k, ..., v_1]` and
the heavy component `Cprev = C_{k-1}` of `G - N_G[{v_1, ..., v_{k-1}}]`. -/
private def gyarfasLoop [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (rep : AdjListRep G) (t : ℕ) :
    ℕ → List V → Finset V → TimeM ℕ (Finset V)
  | 0, P_rev, _ => ⟨(P_rev.take (t - 2)).toFinset, 1⟩
  | fuel + 1, P_rev, Cprev =>
    charge 1 <|
      let allow : V → Bool := fun v ↦ decide (∀ u ∈ P_rev, v ≠ u ∧ ¬ G.Adj u v)
      seqM (timedComponents rep allow) fun comps ↦
        seqM (findHeavyComp (Fintype.card V) comps) fun optC ↦
          match optC with
          | none => ⟨(P_rev.take (t - 2)).toFinset, 1⟩
          | some C =>
            match P_rev with
            | [] => ⟨∅, 1⟩
            | vk :: rest =>
              seqM (findExtensionVert G Cprev C vk rep.verts) fun optU ↦
                match optU with
                | none => ⟨((vk :: rest).take (t - 2)).toFinset, 1⟩
                | some u => gyarfasLoop rep t fuel (u :: vk :: rest) C

/-- Step-counted Gyárfás-path balanced separator algorithm returning a vertex set `Q` with
`Q.card ≤ t - 2`. -/
def findGyarfasSeparator [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (rep : AdjListRep G) (t : ℕ) : TimeM ℕ (Finset V) :=
  charge 1 <|
    seqM (timedComponents rep (fun _ ↦ true)) fun comps ↦
      seqM (findHeavyComp (Fintype.card V) comps) fun optC0 ↦
        match optC0 with
        | none => ⟨∅, 1⟩
        | some C0 =>
          match rep.verts.find? (fun v ↦ decide (v ∈ C0)) with
          | none => ⟨∅, 1⟩
          | some v1 => gyarfasLoop rep t (Fintype.card V) [v1] C0

/-- Reverse-stored Gyárfás invariant: `P := P_rev.reverse = [v_1, ..., v_k]` (`k ≥ 1`) is an
induced path in `G`, `Cprev` is a connected component of `G - N_G[{v_1, ..., v_{k-1}}]` with
`2 * Cprev.card > |V|`, and `v_k` has a vertex in `Cprev` within its closed neighborhood. -/
private structure GyarfasInv [Fintype V] (G : SimpleGraph V) (P_rev : List V)
    (Cprev : Finset V) : Prop where
  nonempty : P_rev ≠ []
  nodup : P_rev.Nodup
  ind_path : ∀ i j : Fin P_rev.length,
    G.Adj P_rev[i] P_rev[j] ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  heavy : Fintype.card V < 2 * Cprev.card
  comp_conn : (G.induce (Cprev : Set V)).Connected
  comp_disj : ∀ z ∈ Cprev, ∀ u ∈ P_rev.tail, z ≠ u ∧ ¬ G.Adj u z
  comp_closed : ∀ z ∈ Cprev, ∀ w : V,
    (∀ u ∈ P_rev.tail, w ≠ u ∧ ¬ G.Adj u w) → G.Adj z w → w ∈ Cprev
  attach : ∀ h0 : 0 < P_rev.length, ∃ x ∈ Cprev, x = P_rev[0]'h0 ∨ G.Adj (P_rev[0]'h0) x

/-- Walk-boundary extraction: inside a connected induced subgraph `G[Cprev]`, if `x ∈ Cprev \ C`
and `y ∈ C ⊆ Cprev`, then there is an edge `u - w` with `u ∈ Cprev \ C` and `w ∈ C`. -/
private lemma exists_boundary_edge {G : SimpleGraph V} {Cprev C : Finset V}
    (hconn : (G.induce (Cprev : Set V)).Connected)
    (hsub : C ⊆ Cprev) {x y : V} (hx_prev : x ∈ Cprev) (hx_notC : x ∉ C) (hy : y ∈ C) :
    ∃ u ∈ Cprev, u ∉ C ∧ ∃ w ∈ C, G.Adj u w := by
  have hreach : (G.induce (Cprev : Set V)).Reachable ⟨x, hx_prev⟩ ⟨y, hsub hy⟩ := hconn _ _
  obtain ⟨p⟩ := hreach
  have hwalk : ∀ {a b : ↥(Cprev : Set V)} (q : (G.induce (Cprev : Set V)).Walk a b),
      a.1 ∉ C → b.1 ∈ C → ∃ u ∈ Cprev, u ∉ C ∧ ∃ w ∈ C, G.Adj u w := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact (ha hb).elim
    | @cons a₁ a₂ b₁ h12 r ih =>
      intro ha₁ hb₁
      by_cases ha₂ : a₂.1 ∈ C
      · exact ⟨a₁.1, a₁.2, ha₁, a₂.1, ha₂, h12⟩
      · exact ih ha₂ hb₁
  exact hwalk p hx_notC hy

/-- Existence of the Gyárfás extension vertex `u ∈ Cprev ∩ N_G(vk) ∩ N_G(C)`. -/
private lemma exists_gyarfas_extension [Fintype V] {G : SimpleGraph V}
    {vk : V} {rest : List V} {Cprev C : Finset V}
    (hinv : GyarfasInv G (vk :: rest) Cprev)
    (hC_heavy : Fintype.card V < 2 * C.card)
    (hC_conn : (G.induce (C : Set V)).Connected)
    (hC_disj : ∀ z ∈ C, ∀ u ∈ vk :: rest, z ≠ u ∧ ¬ G.Adj u z)
    (hC_closed : ∀ z ∈ C, ∀ w : V,
      (∀ u ∈ vk :: rest, w ≠ u ∧ ¬ G.Adj u w) → G.Adj z w → w ∈ C) :
    C ⊂ Cprev ∧ ∃ u ∈ Cprev, G.Adj vk u ∧ ∃ w ∈ C, G.Adj u w := by
  classical
  have hinter : (C ∩ Cprev).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint C Cprev := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hcard : (C ∪ Cprev).card = C.card + Cprev.card := Finset.card_union_of_disjoint hdisj
    have hle : (C ∪ Cprev).card ≤ Fintype.card V := Finset.card_le_univ _
    have := hinv.heavy
    omega
  obtain ⟨y₀, hy₀⟩ := hinter
  have hy₀C : y₀ ∈ C := (Finset.mem_inter.mp hy₀).1
  have hy₀P : y₀ ∈ Cprev := (Finset.mem_inter.mp hy₀).2
  have hC_sub : C ⊆ Cprev := by
    intro z hz
    have hreach : (G.induce (C : Set V)).Reachable ⟨y₀, hy₀C⟩ ⟨z, hz⟩ := hC_conn _ _
    obtain ⟨p⟩ := hreach
    have hlift : ∀ {a b : ↥(C : Set V)} (q : (G.induce (C : Set V)).Walk a b),
        a.1 ∈ Cprev → b.1 ∈ Cprev := by
      intro a b q
      induction q with
      | nil => intro ha; exact ha
      | @cons a₁ a₂ _ h12 r ih =>
        intro ha₁
        have ha₂_disj : ∀ u ∈ rest, a₂.1 ≠ u ∧ ¬ G.Adj u a₂.1 := fun u hu ↦
          hC_disj a₂.1 a₂.2 u (List.mem_cons_of_mem vk hu)
        exact ih (hinv.comp_closed a₁.1 ha₁ a₂.1 ha₂_disj h12)
    exact hlift p hy₀P
  obtain ⟨x, hxP, hx_att⟩ := hinv.attach (by simp)
  have hx_notC : x ∉ C := by
    intro hxC
    have hd := hC_disj x hxC vk List.mem_cons_self
    rcases hx_att with rfl | hadj
    · exact hd.1 rfl
    · exact hd.2 hadj
  have hssub : C ⊂ Cprev :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hC_sub, fun heq ↦ hx_notC (heq ▸ hxP)⟩
  obtain ⟨u, huP, hu_notC, w, hwC, huw⟩ :=
    exists_boundary_edge hinv.comp_conn hC_sub hxP hx_notC hy₀C
  have hu_rest : ∀ z ∈ rest, u ≠ z ∧ ¬ G.Adj z u := fun z hz ↦ hinv.comp_disj u huP z hz
  have hu_in_Nvk : u = vk ∨ G.Adj vk u := by
    by_contra hnot
    push Not at hnot
    have hall : ∀ z ∈ vk :: rest, u ≠ z ∧ ¬ G.Adj z u := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hnot
      · exact hu_rest z hz'
    exact hu_notC (hC_closed w hwC u hall huw.symm)
  have hu_ne_vk : u ≠ vk := by
    rintro rfl
    exact (hC_disj w hwC u List.mem_cons_self).2 huw
  have hvk_u : G.Adj vk u := hu_in_Nvk.elim (fun h ↦ (hu_ne_vk h).elim) id
  exact ⟨hssub, u, huP, hvk_u, w, hwC, huw⟩

/-- Core Gyárfás hole-extraction argument: if `P_rev = [v_k, ..., v_1]` satisfies `GyarfasInv`,
every component of `G - N_G[P_rev]` has size `≤ n/2`, and `G - N_G[P_rev.take (t - 2)]` has a
component `D` of size `> n/2`, then `G` contains a hole of length at least `t`. -/
private lemma hasLongHole_of_large_comp_outside_tail [Fintype V] {G : SimpleGraph V}
    {t : ℕ} (ht : 4 ≤ t) {P_rev : List V} {Cprev D : Finset V}
    (hinv : GyarfasInv G P_rev Cprev)
    (hstop : ∀ C : Finset V, (G.induce (C : Set V)).Connected →
      (∀ z ∈ C, ∀ u ∈ P_rev, z ≠ u ∧ ¬ G.Adj u z) → 2 * C.card ≤ Fintype.card V)
    (hD_heavy : Fintype.card V < 2 * D.card)
    (hD_conn : (G.induce (D : Set V)).Connected)
    (hD_disj : ∀ z ∈ D, ∀ u ∈ P_rev.take (t - 2), z ≠ u ∧ ¬ G.Adj u z) :
    HasLongHole G t := by
  classical
  -- First, `P_rev.length` must be at least `t - 1`; otherwise `P_rev.take (t - 2) = P_rev`.
  have hlen_ge : t - 1 ≤ P_rev.length := by
    by_contra hlt
    have htake : P_rev.take (t - 2) = P_rev := List.take_of_length_le (by omega)
    rw [htake] at hD_disj
    have := hstop D hD_conn hD_disj
    omega
  -- Let `P := P_rev.reverse = [v_0, ..., v_{k-1}]` where `k = P_rev.length ≥ t - 1 ≥ 3`.
  set P := P_rev.reverse
  set k := P_rev.length
  have hP_len : P.length = k := List.length_reverse
  have hP_nd : P.Nodup := List.nodup_reverse.mpr hinv.nodup
  have hP_get : ∀ (i : ℕ) (hi : i < k), P[i]'(by omega) = P_rev[k - 1 - i]'(by omega) := by
    intro i hi
    simp only [P, List.getElem_reverse]
    congr 1
  have hP_ind : ∀ (i j : Fin k),
      G.Adj (P[i.val]'(by omega)) (P[j.val]'(by omega)) ↔
        (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
    intro i j
    rw [hP_get i.val i.isLt, hP_get j.val j.isLt]
    have h := hinv.ind_path ⟨k - 1 - i.val, by omega⟩ ⟨k - 1 - j.val, by omega⟩
    simp only [Fin.getElem_fin] at h
    rw [h]; omega
  -- Prefix indices `0 .. m - 1` where `m = k - (t - 2) ≥ 1`, tail indices `m .. k - 1` (`t - 2`
  -- verts).
  set m := k - (t - 2)
  have hm_pos : 1 ≤ m := by omega
  have htake_mem : ∀ (j : ℕ) (hj1 : m ≤ j) (hj2 : j < k), P[j]'(by omega) ∈ P_rev.take (t - 2) := by
    intro j hj1 hj2
    rw [hP_get j hj2]
    have hlt : k - 1 - j < (P_rev.take (t - 2)).length := by
      rw [List.length_take]; omega
    have hget : (P_rev.take (t - 2))[k - 1 - j]'hlt = P_rev[k - 1 - j]'(by omega) :=
      List.getElem_take
    rw [← hget]
    exact List.getElem_mem hlt
  have htail_mem : ∀ (j : ℕ) (hj : j < k - 1), P[j]'(by omega) ∈ P_rev.tail := by
    intro j hj
    have htd : P_rev.tail = P_rev.drop 1 := by cases P_rev <;> rfl
    rw [hP_get j (by omega), htd]
    have hidx : k - 2 - j < (P_rev.drop 1).length := by simp; omega
    have hget : (P_rev.drop 1)[k - 2 - j]'hidx = P_rev[k - 1 - j]'(by omega) := by
      simp only [List.getElem_drop]
      congr 1; omega
    rw [← hget]
    exact List.getElem_mem hidx
  -- `U := D ∪ Cprev` is connected because `|D| > n/2` and `|Cprev| > n/2`.
  set U : Finset V := D ∪ Cprev
  have hDC_inter : (D ∩ Cprev).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcard := Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hemp)
    have hle : (D ∪ Cprev).card ≤ Fintype.card V := Finset.card_le_univ _
    have := hinv.heavy
    omega
  have hU_conn : (G.induce (U : Set V)).Connected := by
    obtain ⟨z₀, hz₀⟩ := hDC_inter
    have hz₀D : z₀ ∈ D := (Finset.mem_inter.mp hz₀).1
    have hz₀C : z₀ ∈ Cprev := (Finset.mem_inter.mp hz₀).2
    let homDU : G.induce (D : Set V) →g G.induce (U : Set V) :=
      ⟨fun x ↦ ⟨x.1, Finset.mem_union_left _ x.2⟩, fun h ↦ h⟩
    let homCU : G.induce (Cprev : Set V) →g G.induce (U : Set V) :=
      ⟨fun x ↦ ⟨x.1, Finset.mem_union_right _ x.2⟩, fun h ↦ h⟩
    have hliftD : ∀ (a : V) (ha : a ∈ D),
        (G.induce (U : Set V)).Reachable ⟨z₀, Finset.mem_union_left _ hz₀D⟩
          ⟨a, Finset.mem_union_left _ ha⟩ := by
      intro a ha
      obtain ⟨p⟩ := hD_conn ⟨z₀, hz₀D⟩ ⟨a, ha⟩
      exact ⟨p.map homDU⟩
    have hliftC : ∀ (a : V) (ha : a ∈ Cprev),
        (G.induce (U : Set V)).Reachable ⟨z₀, Finset.mem_union_left _ hz₀D⟩
          ⟨a, Finset.mem_union_right _ ha⟩ := by
      intro a ha
      obtain ⟨p⟩ := hinv.comp_conn ⟨z₀, hz₀C⟩ ⟨a, ha⟩
      exact ⟨p.map homCU⟩
    rw [connected_iff]
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨z₀, Finset.mem_union_left _ hz₀D⟩⟩⟩
    have hra : (G.induce (U : Set V)).Reachable ⟨z₀, Finset.mem_union_left _ hz₀D⟩ ⟨a, ha⟩ := by
      rcases Finset.mem_union.mp ha with haD | haC
      · exact hliftD a haD
      · exact hliftC a haC
    have hrb : (G.induce (U : Set V)).Reachable ⟨z₀, Finset.mem_union_left _ hz₀D⟩ ⟨b, hb⟩ := by
      rcases Finset.mem_union.mp hb with hbD | hbC
      · exact hliftD b hbD
      · exact hliftC b hbC
    exact hra.symm.trans hrb
  -- `vk := P[k - 1] = P_rev[0]` is NOT in `U`, and has a neighbor `xk ∈ Cprev ⊆ U`.
  have hvk_eq : P[k - 1]'(by omega) = P_rev[0]'(by omega) := by
    simpa using hP_get (k - 1) (by omega)
  have hvk_notU : P[k - 1]'(by omega) ∉ U := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hD | hC
    · exact (hD_disj _ hD _ (htake_mem (k - 1) (by omega) (by omega))).1 rfl
    · have hkm2 : P[k - 2]'(by omega) ∈ P_rev.tail := htail_mem (k - 2) (by omega)
      have hadj : G.Adj (P[k - 2]'(by omega)) (P[k - 1]'(by omega)) :=
        (hP_ind ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩).mpr (Or.inl (by dsimp only; omega))
      exact (hinv.comp_disj _ hC _ hkm2).2 hadj
  -- `U` is disjoint from `N_G[{P[m], ..., P[k - 2]}]`.
  have hU_disj_mid : ∀ z ∈ U, ∀ (j : ℕ) (hj1 : m ≤ j) (hj2 : j < k - 1),
      z ≠ P[j]'(by omega) ∧ ¬ G.Adj (P[j]'(by omega)) z := by
    intro z hz j hj1 hj2
    rcases Finset.mem_union.mp hz with hzD | hzC
    · exact hD_disj z hzD _ (htake_mem j hj1 (by omega))
    · exact hinv.comp_disj z hzC _ (htail_mem j hj2)
  -- `A := {u ∈ U | ∃ j < m, u = P[j] ∨ G.Adj P[j] u}` is nonempty (in `D`).
  let A : Finset V := U.filter fun u ↦
    ∃ j : Fin m, u = P[j.val]'(by omega) ∨ G.Adj (P[j.val]'(by omega)) u
  let B : Finset V := U.filter fun u ↦ G.Adj (P[k - 1]'(by omega)) u
  have hA_ne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hD_all : ∀ z ∈ D, ∀ u ∈ P_rev, z ≠ u ∧ ¬ G.Adj u z := by
      intro z hz u hu
      have huP : u ∈ P := List.mem_reverse.mpr hu
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem huP
      by_cases hjm : j < m
      · by_contra hbad
        have hmemA : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hz,
          ⟨j, hjm⟩, by tauto⟩
        rw [hemp] at hmemA
        exact Finset.notMem_empty z hmemA
      · exact hD_disj z hz _ (htake_mem j (by omega) (by omega))
    have := hstop D hD_conn hD_all
    omega
  have hB_ne : B.Nonempty := by
    obtain ⟨x, hxC, hx_att⟩ := hinv.attach (by omega)
    rw [← hvk_eq] at hx_att
    have hx_ne : x ≠ P[k - 1]'(by omega) := fun heq ↦ hvk_notU (heq ▸ Finset.mem_union_right _ hxC)
    have hxk : G.Adj (P[k - 1]'(by omega)) x := hx_att.elim (fun h ↦ (hx_ne h).elim) id
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hxC, hxk⟩⟩
  -- `A` and `B` are disjoint!
  have hAB_disj : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun u huA huB ↦ ?_
    have huU : u ∈ U := (Finset.mem_filter.mp huB).1
    have huk : G.Adj (P[k - 1]'(by omega)) u := (Finset.mem_filter.mp huB).2
    have hu_notD : u ∉ D := fun huD ↦
      (hD_disj u huD _ (htake_mem (k - 1) (by omega) (by omega))).2 huk
    have huC : u ∈ Cprev := (Finset.mem_union.mp huU).elim (fun h ↦ (hu_notD h).elim) id
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp huA).2
    have hj_tail : P[j.val]'(by omega) ∈ P_rev.tail := htail_mem j.val (by omega)
    have hd := hinv.comp_disj u huC _ hj_tail
    rcases hj with heq | hadj
    · exact hd.1 heq
    · exact hd.2 hadj
  -- Choose a shortest path `W` in `G[U]` from `A` to `B`.
  have hpair_ne : (A ×ˢ B).Nonempty := Finset.Nonempty.product hA_ne hB_ne
  let distAB : V × V → ℕ := fun p ↦
    if h : p.1 ∈ U ∧ p.2 ∈ U then
      ((G.induce (U : Set V)).dist ⟨p.1, h.1⟩ ⟨p.2, h.2⟩)
    else 0
  obtain ⟨⟨u₀, ur⟩, hpair_mem, hpair_min⟩ := Finset.exists_min_image (A ×ˢ B) distAB hpair_ne
  have hu₀A : u₀ ∈ A := (Finset.mem_product.mp hpair_mem).1
  have hurB : ur ∈ B := (Finset.mem_product.mp hpair_mem).2
  have hu₀U : u₀ ∈ U := (Finset.mem_filter.mp hu₀A).1
  have hurU : ur ∈ U := (Finset.mem_filter.mp hurB).1
  set r := (G.induce (U : Set V)).dist ⟨u₀, hu₀U⟩ ⟨ur, hurU⟩
  have hr_edist : (G.induce (U : Set V)).edist ⟨u₀, hu₀U⟩ ⟨ur, hurU⟩ = r := by
    have hreach : (G.induce (U : Set V)).Reachable ⟨u₀, hu₀U⟩ ⟨ur, hurU⟩ := hU_conn _ _
    exact (SimpleGraph.Reachable.coe_dist_eq_edist hreach).symm
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at hr_edist
    have heq : u₀ = ur := congrArg Subtype.val hr_edist
    exact Finset.disjoint_left.mp hAB_disj hu₀A (heq ▸ hurB)
  obtain ⟨pW, hpW_len⟩ := (G.induce (U : Set V)).exists_walk_of_edist_eq_coe hr_edist
  set W : List V := pW.support.map Subtype.val
  have hW_len : W.length = r + 1 := by
    simp only [W, List.length_map, Walk.length_support, hpW_len]
  have hW_memU : ∀ (i : ℕ) (hi : i < r + 1), W[i]'(by omega) ∈ U := by
    intro i hi
    simp only [W, List.getElem_map]
    exact (pW.support[i]'(by rw [Walk.length_support, hpW_len]; omega)).2
  have hW_get_edist : ∀ (i : ℕ) (hi : i < r + 1),
      (G.induce (U : Set V)).edist ⟨u₀, hu₀U⟩ ⟨W[i]'(by omega), hW_memU i hi⟩ = i ∧
      (G.induce (U : Set V)).edist ⟨W[i]'(by omega), hW_memU i hi⟩ ⟨ur, hurU⟩ =
        ((r - i : ℕ) : ℕ∞) := by
    -- Actually prove along walk `pW` using `getVert`!
    have haux : ∀ {a b : ↥(U : Set V)} {len : ℕ} (q : (G.induce (U : Set V)).Walk a b),
        (G.induce (U : Set V)).edist a b = len → q.length = len →
        ∀ (i : ℕ) (hi : i < q.support.length),
          (G.induce (U : Set V)).edist a (q.support[i]'hi) = i ∧
          (G.induce (U : Set V)).edist (q.support[i]'hi) b = ((len - i : ℕ) : ℕ∞) := by
      intro a b len q
      induction q generalizing len with
      | @nil x =>
        intro hed hlen i hi
        simp only [Walk.length_nil] at hlen
        simp only [Walk.support_nil, List.length_singleton] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact ⟨by simp, by simp [← hlen]⟩
      | @cons x y z hxy q' ih =>
        intro hed hlen i hi
        simp only [Walk.length_cons] at hlen
        cases i with
        | zero =>
          simp only [Walk.support_cons, List.getElem_cons_zero, Nat.sub_zero]
          exact ⟨by simp, hed⟩
        | succ i' =>
          have hyz_le : (G.induce (U : Set V)).edist y z ≤ q'.length := SimpleGraph.edist_le q'
          have hyz_ge : (q'.length : ℕ∞) ≤ (G.induce (U : Set V)).edist y z := by
            have htri := SimpleGraph.edist_triangle (G := G.induce (U : Set V)) (u := x) (v :=
              y) (w := z)
            rw [hed, SimpleGraph.edist_eq_one_iff_adj.mpr hxy] at htri
            cases hyz : (G.induce (U : Set V)).edist y z with
            | top => exact le_top
            | coe s =>
              rw [hyz] at htri
              have h1 : (len : ℕ∞) ≤ ((1 + s : ℕ) : ℕ∞) := by simpa [Nat.cast_add] using htri
              have := ENat.natCast_le_natCast.mp h1
              exact ENat.natCast_le_natCast.mpr (by omega)
          have hyz_eq : (G.induce (U : Set V)).edist y z = q'.length := le_antisymm hyz_le hyz_ge
          have hi' : i' < q'.support.length := by
            simp only [Walk.support_cons, List.length_cons] at hi; omega
          obtain ⟨h1, h2⟩ := ih (len := q'.length) hyz_eq rfl i' hi'
          have hsub_eq : q'.length - i' = len - (i' + 1) := by omega
          rw [hsub_eq] at h2
          simp only [Walk.support_cons, List.getElem_cons_succ]
          refine ⟨le_antisymm ?_ ?_, h2⟩
          · calc
              (G.induce (U : Set V)).edist x (q'.support[i']'hi')
                ≤ (G.induce (U : Set V)).edist x y +
                    (G.induce (U : Set V)).edist y (q'.support[i']'hi') :=
                      SimpleGraph.edist_triangle
              _ = 1 + (i' : ℕ∞) := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxy, h1]
              _ = ((i' + 1 : ℕ) : ℕ∞) := by push_cast; ring
          · have htri := SimpleGraph.edist_triangle (G := G.induce (U : Set V))
              (u := x) (v := q'.support[i']'hi') (w := z)
            rw [hed, h2] at htri
            cases hxi : (G.induce (U : Set V)).edist x (q'.support[i']'hi') with
            | top => exact le_top
            | coe s =>
              rw [hxi] at htri
              have hs : (len : ℕ∞) ≤ ((s + (len - (i' + 1)) : ℕ) : ℕ∞) := by
                simpa [Nat.cast_add] using htri
              have hlen_sup := q'.length_support
              have := ENat.natCast_le_natCast.mp hs
              exact ENat.natCast_le_natCast.mpr (by omega)
    intro i hi
    have hi' : i < pW.support.length := by rw [Walk.length_support, hpW_len]; exact hi
    have h := haux pW hr_edist hpW_len i hi'
    have hsub : (⟨W[i]'(by omega), hW_memU i hi⟩ : ↥(U : Set V)) = pW.support[i]'hi' := by
      apply Subtype.ext; simp [W]
    rwa [hsub]
  -- Endpoints of `W`: `W[0] = u₀` and `W[r] = ur`.
  have hW_0 : W[0]'(by omega) = u₀ := by
    have h := (hW_get_edist 0 (by omega)).1
    rw [Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at h
    exact (congrArg Subtype.val h).symm
  have hW_r : W[r]'(by omega) = ur := by
    have h := (hW_get_edist r (by omega)).2
    rw [Nat.sub_self, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at h
    exact congrArg Subtype.val h
  -- Consecutive adjacencies in `W`, and inducedness of `W`.
  have hW_chain : ∀ (i : ℕ) (hi : i + 1 < r + 1),
      G.Adj (W[i]'(by omega)) (W[i + 1]'(by omega)) := by
    intro i hi
    have h1 := Walk.adj_getVert_succ pW (i := i) (by omega)
    have hgv : ∀ (j : ℕ) (hj : j < r + 1), (pW.getVert j).1 = W[j]'(by omega) := by
      intro j hj
      have hj' : j ≤ pW.length := by omega
      simp only [W, List.getElem_map]
      exact congrArg Subtype.val (Walk.getVert_eq_support_getElem pW hj')
    rw [← hgv i (by omega), ← hgv (i + 1) hi]
    exact h1
  have hW_nd : W.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < r + 1 := by omega
    have hj : j.val < r + 1 := by omega
    have h1 := (hW_get_edist i.val hi).1
    have h2 := (hW_get_edist j.val hj).1
    have hsub : (⟨W[i.val]'(by omega), hW_memU i.val hi⟩ : ↥(U : Set V)) =
        ⟨W[j.val]'(by omega), hW_memU j.val hj⟩ := Subtype.ext hij
    rw [hsub] at h1
    exact Fin.ext (ENat.natCast_inj.mp (h1.symm.trans h2))
  have hW_ind : ∀ (i j : Fin (r + 1)),
      G.Adj (W[i.val]'(by omega)) (W[j.val]'(by omega)) ↔
        (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
    intro i j
    constructor
    · intro hadj
      have hadjU : (G.induce (U : Set V)).Adj
          ⟨W[i.val]'(by omega), hW_memU i.val i.isLt⟩
          ⟨W[j.val]'(by omega), hW_memU j.val j.isLt⟩ := hadj
      have h1 : (j.val : ℕ∞) ≤ (i.val : ℕ∞) + 1 := by
        rw [← (hW_get_edist i.val i.isLt).1, ← (hW_get_edist j.val j.isLt).1]
        calc
          _ ≤ _ + (G.induce (U : Set V)).edist ⟨W[i.val]'(by omega), hW_memU i.val i.isLt⟩
                ⟨W[j.val]'(by omega), hW_memU j.val j.isLt⟩ := SimpleGraph.edist_triangle
          _ = _ := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadjU]
      have h2 : (i.val : ℕ∞) ≤ (j.val : ℕ∞) + 1 := by
        rw [← (hW_get_edist i.val i.isLt).1, ← (hW_get_edist j.val j.isLt).1]
        calc
          _ ≤ _ + (G.induce (U : Set V)).edist ⟨W[j.val]'(by omega), hW_memU j.val j.isLt⟩
                ⟨W[i.val]'(by omega), hW_memU i.val i.isLt⟩ := SimpleGraph.edist_triangle
          _ = _ := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadjU.symm]
      have h1' : j.val ≤ i.val + 1 := ENat.natCast_le_natCast.mp (by simpa using h1)
      have h2' : i.val ≤ j.val + 1 := ENat.natCast_le_natCast.mp (by simpa using h2)
      have hne : i.val ≠ j.val := fun heq ↦ G.loopless.irrefl _ (by
        have : i = j := Fin.ext heq; subst this; exact hadj)
      omega
    · rintro (h | h)
      · have hEq : W[j.val]'(by omega) = W[i.val + 1]'(by omega) := by congr 1; exact h.symm
        rw [hEq]; exact hW_chain i.val (by omega)
      · have hEq : W[i.val]'(by omega) = W[j.val + 1]'(by omega) := by congr 1; exact h.symm
        rw [hEq]; exact (hW_chain j.val (by omega)).symm
  -- Minimality of `r`: for `i ≥ 1`, `W[i] ∉ A`; for `i < r`, `W[i] ∉ B`.
  have hW_notA : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < r + 1), W[i]'(by omega) ∉ A := by
    intro i hi1 hi2 hmemA
    have hmin := hpair_min ⟨W[i]'(by omega), ur⟩ (Finset.mem_product.mpr ⟨hmemA, hurB⟩)
    simp only [distAB, hu₀U, hurU, hW_memU i hi2, and_self, ↓reduceDIte] at hmin
    have hdist_eq : (G.induce (U : Set V)).dist ⟨W[i]'(by omega), hW_memU i hi2⟩ ⟨ur, hurU⟩ =
      r - i := by
      have hed := (hW_get_edist i hi2).2
      have hreach := hU_conn ⟨W[i]'(by omega), hW_memU i hi2⟩ ⟨ur, hurU⟩
      have hcoe := SimpleGraph.Reachable.coe_dist_eq_edist hreach
      exact ENat.natCast_inj.mp (hcoe.trans hed)
    rw [hdist_eq] at hmin
    omega
  have hW_notB : ∀ (i : ℕ) (hi : i < r), W[i]'(by omega) ∉ B := by
    intro i hi hmemB
    have hmin := hpair_min ⟨u₀, W[i]'(by omega)⟩ (Finset.mem_product.mpr ⟨hu₀A, hmemB⟩)
    simp only [distAB, hu₀U, hurU, hW_memU i (by omega), and_self, ↓reduceDIte] at hmin
    have hdist_eq : (G.induce (U : Set V)).dist ⟨u₀, hu₀U⟩ ⟨W[i]'(by omega), hW_memU i (by omega)⟩ =
      i := by
      have hed := (hW_get_edist i (by omega)).1
      have hreach := hU_conn ⟨u₀, hu₀U⟩ ⟨W[i]'(by omega), hW_memU i (by omega)⟩
      have hcoe := SimpleGraph.Reachable.coe_dist_eq_edist hreach
      exact ENat.natCast_inj.mp (hcoe.trans hed)
    rw [hdist_eq] at hmin
    omega
  -- `u₀` cannot equal any `P[j]` (`j < m`), else `W[1] ∈ A`!
  have hu₀_notP : ∀ (j : Fin m), u₀ ≠ P[j.val]'(by omega) := by
    intro j heq
    have h01 : G.Adj u₀ (W[1]'(by omega)) := by
      have hc := hW_chain 0 (by omega)
      rw [hW_0] at hc
      exact hc
    have hadj01 : G.Adj (P[j.val]'(by omega)) (W[1]'(by omega)) := heq ▸ h01
    have hmemA1 : W[1]'(by omega) ∈ A :=
      Finset.mem_filter.mpr ⟨hW_memU 1 (by omega), j, Or.inr hadj01⟩
    exact hW_notA 1 le_rfl (by omega) hmemA1
  -- Pick maximal `a : Fin m` such that `G.Adj P[a] u₀`.
  let adjSet : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦
    G.Adj (P[j.val]'(by omega)) u₀
  have hadjSet_ne : adjSet.Nonempty := by
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hu₀A).2
    rcases hj with heq | hadj
    · exact (hu₀_notP j heq).elim
    · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩⟩
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image adjSet (fun j : Fin m ↦ j.val) hadjSet_ne
  have ha_adj : G.Adj (P[a.val]'(by omega)) u₀ := (Finset.mem_filter.mp ha_mem).2
  have ha_max_spec : ∀ (j : ℕ) (hj1 : a.val < j) (hj2 : j < m),
      ¬ G.Adj (P[j]'(by omega)) u₀ := by
    intro j hj1 hj2 hadj
    have hle := ha_max ⟨j, hj2⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
    dsimp only at hle; omega
  -- Construct the induced hole `H := (P.drop a.val) ++ W.reverse` of length `(k - a) + (r + 1) ≥ t
  -- + 1`.
  set Psub := P.drop a.val
  set H := Psub ++ W.reverse
  have hPsub_len : Psub.length = k - a.val := by simp [Psub, hP_len]
  have hWrev_len : W.reverse.length = r + 1 := by simp [hW_len]
  have hH_len : H.length = (k - a.val) + (r + 1) := by
    simp [H, List.length_append, hPsub_len, hWrev_len]
  have hPsub_get : ∀ (i : ℕ) (hi : i < k - a.val),
      Psub[i]'(by omega) = P[a.val + i]'(by omega) := by
    intro i hi; simp [Psub]
  have hWrev_get : ∀ (i : ℕ) (hi : i < r + 1),
      W.reverse[i]'(by omega) = W[r - i]'(by omega) := by
    intro i hi
    simp only [List.getElem_reverse]
    congr 1; omega
  -- No vertex of `W` equals any vertex of `Psub`.
  have hPW_disj : ∀ (i : ℕ) (hi : i < k - a.val) (j : ℕ) (hj : j < r + 1),
      P[a.val + i]'(by omega) ≠ W[j]'(by omega) := by
    intro i hi j hj heq
    by_cases h1 : a.val + i < m
    · by_cases hj0 : j = 0
      · subst hj0; rw [hW_0] at heq; exact hu₀_notP ⟨a.val + i, h1⟩ heq.symm
      · have hmemA : W[j]'(by omega) ∈ A :=
          Finset.mem_filter.mpr ⟨hW_memU j hj, ⟨a.val + i, h1⟩, Or.inl heq.symm⟩
        exact hW_notA j (by omega) hj hmemA
    · by_cases h2 : a.val + i < k - 1
      · exact (hU_disj_mid _ (hW_memU j hj) (a.val + i) (by omega) h2).1 heq.symm
      · have heqk : a.val + i = k - 1 := by omega
        have hmemU : P[k - 1]'(by omega) ∈ U := by
          have : P[k - 1]'(by omega) = W[j]'(by omega) := by simpa [heqk] using heq
          rw [this]; exact hW_memU j hj
        exact hvk_notU hmemU
  -- Exact cross-adjacencies between `P[a + i]` and `W[j]`: only `(i = 0, j = 0)` and `(a + i = k -
  -- 1, j = r)`.
  have hPW_adj : ∀ (i : ℕ) (hi : i < k - a.val) (j : ℕ) (hj : j < r + 1),
      G.Adj (P[a.val + i]'(by omega)) (W[j]'(by omega)) ↔
        ((i = 0 ∧ j = 0) ∨ (a.val + i = k - 1 ∧ j = r)) := by
    intro i hi j hj
    constructor
    · intro hadj
      by_cases h1 : a.val + i < m
      · by_cases hj0 : j = 0
        · subst hj0
          rw [hW_0] at hadj
          by_cases hi0 : i = 0
          · exact Or.inl ⟨hi0, rfl⟩
          · exact (ha_max_spec (a.val + i) (by omega) h1 hadj).elim
        · exfalso
          have hmemA : W[j]'(by omega) ∈ A :=
            Finset.mem_filter.mpr ⟨hW_memU j hj, ⟨a.val + i, h1⟩, Or.inr hadj⟩
          exact hW_notA j (by omega) hj hmemA
      · by_cases h2 : a.val + i < k - 1
        · exact ((hU_disj_mid _ (hW_memU j hj) (a.val + i) (by omega) h2).2 hadj).elim
        · have heqk : a.val + i = k - 1 := by omega
          have hadjk : G.Adj (P[k - 1]'(by omega)) (W[j]'(by omega)) := by
            simpa [heqk] using hadj
          by_cases hjr : j = r
          · exact Or.inr ⟨heqk, hjr⟩
          · exfalso
            have hmemB : W[j]'(by omega) ∈ B :=
              Finset.mem_filter.mpr ⟨hW_memU j hj, hadjk⟩
            exact hW_notB j (by omega) hmemB
    · rintro (⟨rfl, rfl⟩ | ⟨heqk, rfl⟩)
      · rw [hW_0]; simpa using ha_adj
      · rw [hW_r]
        have hBk : G.Adj (P[k - 1]'(by omega)) ur := (Finset.mem_filter.mp hurB).2
        simpa [heqk] using hBk
  -- Verify `IsHoleList G t H`.
  rw [hasLongHole_iff]
  refine ⟨H, ?_⟩
  rw [isHoleList_iff, isInducedCycleList_iff]
  refine ⟨⟨?_, by omega, ?_⟩, by omega⟩
  · refine List.nodup_append.mpr ⟨List.Pairwise.drop hP_nd, List.nodup_reverse.mpr hW_nd, ?_⟩
    intro x hx y hy heq
    subst heq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, heqj⟩ := List.getElem_of_mem hy
    rw [hPsub_get i (by omega)] at heqj
    rw [hWrev_get j (by omega)] at heqj
    exact hPW_disj i (by omega) (r - j) (by omega) heqj.symm
  · have hlt_case : ∀ {p q : Fin H.length}, p.val < q.val →
        (G.Adj H[p] H[q] ↔ (cycleGraph H.length).Adj p q) := by
      intro p q hpq
      rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub]
      have hsub1 : (H.length - q.val + p.val) % H.length = H.length - (q.val - p.val) := by
        have : H.length - q.val + p.val = H.length - (q.val - p.val) := by omega
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      have hsub2 : (H.length - p.val + q.val) % H.length = q.val - p.val := by
        have : H.length - p.val + q.val = H.length + (q.val - p.val) := by omega
        rw [this, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsub1, hsub2]
      by_cases hq : q.val < k - a.val
      · have hp : p.val < k - a.val := by omega
        have hHp : H[p] = P[a.val + p.val]'(by omega) := by
          have := List.getElem_append_left (as := Psub) (bs := W.reverse) (i := p.val)
            (h := by omega) (h' := p.isLt)
          simpa [H, hPsub_get p.val hp] using this
        have hHq : H[q] = P[a.val + q.val]'(by omega) := by
          have := List.getElem_append_left (as := Psub) (bs := W.reverse) (i := q.val)
            (h := by omega) (h' := q.isLt)
          simpa [H, hPsub_get q.val hq] using this
        rw [hHp, hHq, hP_ind ⟨a.val + p.val, by omega⟩ ⟨a.val + q.val, by omega⟩]
        dsimp only; omega
      · have hHq : H[q] = W[r - (q.val - (k - a.val))]'(by omega) := by
          have h1 : H[q] = W.reverse[q.val - (k - a.val)]'(by omega) := by
            have := List.getElem_append_right (as := Psub) (bs := W.reverse) (i := q.val)
              (h₁ := by omega) (h₂ := q.isLt)
            simpa [H, hPsub_len] using this
          rw [h1, hWrev_get _ (by omega)]
        by_cases hp : p.val < k - a.val
        · have hHp : H[p] = P[a.val + p.val]'(by omega) := by
            have := List.getElem_append_left (as := Psub) (bs := W.reverse) (i := p.val)
              (h := by omega) (h' := p.isLt)
            simpa [H, hPsub_get p.val hp] using this
          rw [hHp, hHq, hPW_adj p.val hp (r - (q.val - (k - a.val))) (by omega)]
          omega
        · have hHp : H[p] = W[r - (p.val - (k - a.val))]'(by omega) := by
            have h1 : H[p] = W.reverse[p.val - (k - a.val)]'(by omega) := by
              have := List.getElem_append_right (as := Psub) (bs := W.reverse) (i := p.val)
                (h₁ := by omega) (h₂ := p.isLt)
              simpa [H, hPsub_len] using this
            rw [h1, hWrev_get _ (by omega)]
          rw [hHp, hHq, hW_ind ⟨r - (p.val - (k - a.val)), by omega⟩
            ⟨r - (q.val - (k - a.val)), by omega⟩]
          dsimp only; omega
    intro i j
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact hlt_case hlt
    · have hij : i = j := Fin.ext heq; subst hij; simp
    · rw [G.adj_comm, (cycleGraph H.length).adj_comm]
      exact hlt_case hgt

/-- **Gyárfás-Path Balanced Separator Theorem**: For any finite graph `G` (via `rep`) and
`t ≥ 4`, `findGyarfasSeparator rep t` runs in polynomial time `O(|V|^2 · (|V| + |E|))` and
returns `Q : Finset V` with `Q.card ≤ t - 2`. Moreover, if `¬ HasLongHole G t`, then every
connected component `D` of `G - N_G[Q]` satisfies `2 * D.card ≤ |V(G)|`. -/
theorem gyarfas_balanced_separator_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) {t : ℕ} (ht : 4 ≤ t) :
    let res := findGyarfasSeparator rep t
    res.time ≤
      (Fintype.card V + 2) *
        (Fintype.card V * (5 * Fintype.card V + 2 * G.edgeFinset.card + 8) + 8) ∧
    res.ret.card ≤ t - 2 ∧
    (¬ HasLongHole G t →
      ∀ D : Finset V, (G.induce (D : Set V)).Connected →
        (∀ z ∈ D, ∀ u ∈ res.ret, z ≠ u ∧ ¬ G.Adj u z) →
        2 * D.card ≤ Fintype.card V) := by
  have hloop : ∀ (fuel : ℕ) (P_rev : List V) (Cprev : Finset V),
      GyarfasInv G P_rev Cprev →
      Cprev.card ≤ fuel →
      let res := gyarfasLoop rep t fuel P_rev Cprev
      res.time ≤
        (fuel + 1) * (Fintype.card V * (5 * Fintype.card V + 2 * G.edgeFinset.card + 8) + 6) ∧
      res.ret.card ≤ t - 2 ∧
      (¬ HasLongHole G t →
        ∀ D : Finset V, (G.induce (D : Set V)).Connected →
          (∀ z ∈ D, ∀ u ∈ res.ret, z ≠ u ∧ ¬ G.Adj u z) →
          2 * D.card ≤ Fintype.card V) := by
    intro fuel
    induction fuel with
    | zero =>
      intro P_rev Cprev hinv hle
      have hpos : 0 < Cprev.card := by have := hinv.heavy; omega
      omega
    | succ fuel ih =>
      intro P_rev Cprev hinv hle
      simp only [gyarfasLoop, charge_ret, charge_time, seqM_ret, seqM_time]
      set allow : V → Bool := fun v ↦ decide (∀ u ∈ P_rev, v ≠ u ∧ ¬ G.Adj u v)
      have hcomps := timedComponents_spec rep allow
      obtain ⟨hc_t, hc_len, _, hc_prop, hc_cov⟩ := hcomps
      have hfhc_t := findHeavyComp_time_le (Fintype.card V) (timedComponents rep allow).ret
      have hfhc_s := findHeavyComp_spec (Fintype.card V) (timedComponents rep allow).ret
      cases hopt : (findHeavyComp (Fintype.card V) (timedComponents rep allow).ret).ret with
      | none =>
        rw [hopt] at hfhc_s
        have hstep_le :
            1 * (Fintype.card V * (5 * Fintype.card V + 2 * G.edgeFinset.card + 8) + 6) ≤
            (fuel + 1 + 1) *
              (Fintype.card V * (5 * Fintype.card V + 2 * G.edgeFinset.card + 8) + 6) :=
          Nat.mul_le_mul_right _ (by omega)
        refine ⟨by dsimp only; nlinarith,
          (List.toFinset_card_le _).trans (List.length_take_le _ _), fun hno D hD_conn hD_disj ↦ ?_⟩
        by_contra hgt
        push Not at hgt
        have hstop : ∀ C : Finset V, (G.induce (C : Set V)).Connected →
            (∀ z ∈ C, ∀ u ∈ P_rev, z ≠ u ∧ ¬ G.Adj u z) → 2 * C.card ≤ Fintype.card V := by
          intro C hC_conn hC_disj
          by_cases hCe : C.Nonempty
          · obtain ⟨c₀, hc₀⟩ := hCe
            have hall_c₀ : allow c₀ = true := by
              simp only [allow, decide_eq_true_eq]; exact hC_disj c₀ hc₀
            obtain ⟨C', hC'mem, hc₀C'⟩ := hc_cov c₀ hall_c₀
            obtain ⟨_, _, _, hC'closed⟩ := hc_prop C' hC'mem
            have hC_sub : C ⊆ C' := by
              intro z hz
              obtain ⟨p⟩ := hC_conn ⟨c₀, hc₀⟩ ⟨z, hz⟩
              have hlift : ∀ {a b : ↥(C : Set V)} (q : (G.induce (C : Set V)).Walk a b),
                  a.1 ∈ C' → b.1 ∈ C' := by
                intro a b q
                induction q with
                | nil => intro ha; exact ha
                | @cons a₁ a₂ _ h12 r ihq =>
                  intro ha₁
                  have ha₂_al : allow a₂.1 = true := by
                    simp only [allow, decide_eq_true_eq]; exact hC_disj a₂.1 a₂.2
                  exact ihq (hC'closed a₁.1 ha₁ a₂.1 ha₂_al h12)
              exact hlift p hc₀C'
            have hleC := Finset.card_le_card hC_sub
            have hC'le := hfhc_s C' hC'mem
            omega
          · rw [Finset.not_nonempty_iff_eq_empty] at hCe
            simp [hCe]
        have hD_disj' : ∀ z ∈ D, ∀ u ∈ P_rev.take (t - 2), z ≠ u ∧ ¬ G.Adj u z := fun z hz u hu ↦
          hD_disj z hz u (List.mem_toFinset.mpr hu)
        exact hno (hasLongHole_of_large_comp_outside_tail ht hinv hstop hgt hD_conn hD_disj')
      | some C =>
        rw [hopt] at hfhc_s
        obtain ⟨hC_mem, hC_heavy⟩ := hfhc_s
        obtain ⟨_, hC_al, hC_conn, hC_closed⟩ := hc_prop C hC_mem
        cases hPr : P_rev with
        | nil => exact (hinv.nonempty hPr).elim
        | cons vk rest =>
          have hinv' : GyarfasInv G (vk :: rest) Cprev := hPr ▸ hinv
          have hC_disj : ∀ z ∈ C, ∀ u ∈ vk :: rest, z ≠ u ∧ ¬ G.Adj u z := by
            intro z hz u hu
            have hal := hC_al z hz
            simp only [allow, hPr, decide_eq_true_eq] at hal
            exact hal u hu
          have hC_closed' : ∀ z ∈ C, ∀ w : V,
              (∀ u ∈ vk :: rest, w ≠ u ∧ ¬ G.Adj u w) → G.Adj z w → w ∈ C := by
            intro z hz w hw hadj
            have hal : allow w = true := by simp only [allow, hPr, decide_eq_true_eq]; exact hw
            exact hC_closed z hz w hal hadj
          obtain ⟨hssub, u₀, hu₀P, hu₀adj, w₀, hw₀C, hu₀w₀⟩ :=
            exists_gyarfas_extension hinv' hC_heavy hC_conn hC_disj hC_closed'
          have hfe_t := findExtensionVert_time_le G Cprev C vk rep.verts
          have hfe_s := findExtensionVert_spec G Cprev C vk rep.verts
          rw [rep.verts_length] at hfe_t
          cases hoptU : (findExtensionVert G Cprev C vk rep.verts).ret with
          | none =>
            rw [hoptU] at hfe_s
            exact (hfe_s u₀ (rep.mem_verts u₀) ⟨hu₀P, hu₀adj, w₀, hw₀C, hu₀w₀⟩).elim
          | some u =>
            rw [hoptU] at hfe_s
            obtain ⟨_, huP, hvk_u, w, hwC, huw⟩ := hfe_s
            have hu_rest : ∀ z ∈ rest, u ≠ z ∧ ¬ G.Adj z u := fun z hz ↦ hinv'.comp_disj u huP z hz
            have hu_ne_vk : u ≠ vk := fun heq ↦ G.loopless.irrefl vk (heq ▸ hvk_u)
            have hinv_next : GyarfasInv G (u :: vk :: rest) C := by
              refine ⟨List.cons_ne_nil _ _, ?_, ?_, hC_heavy, hC_conn, hC_disj, hC_closed', ?_⟩
              · refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, hinv'.nodup⟩
                rcases List.mem_cons.mp hm with rfl | hm'
                · exact hu_ne_vk rfl
                · exact (hu_rest u hm').1 rfl
              · intro i j
                cases i using Fin.cases with
                | zero =>
                  cases j using Fin.cases with
                  | zero => simp
                  | succ j' =>
                    cases j' using Fin.cases with
                    | zero =>
                      simp only [Fin.val_zero, Fin.val_succ, zero_add, true_or, iff_true]
                      exact hvk_u.symm
                    | succ j'' =>
                      simp only [Fin.val_zero, Fin.val_succ]
                      have hmem : rest[j''] ∈ rest := List.getElem_mem _
                      have hn := (hu_rest _ hmem).2
                      constructor
                      · intro h; exact (hn h.symm).elim
                      · intro h; omega
                | succ i' =>
                  cases j using Fin.cases with
                  | zero =>
                    cases i' using Fin.cases with
                    | zero =>
                      simp only [Fin.val_zero, Fin.val_succ, zero_add, or_true, iff_true]
                      exact hvk_u
                    | succ i'' =>
                      simp only [Fin.val_zero, Fin.val_succ]
                      have hmem : rest[i''] ∈ rest := List.getElem_mem _
                      have hn := (hu_rest _ hmem).2
                      constructor
                      · intro h; exact (hn h).elim
                      · intro h; omega
                  | succ j' =>
                    simp only [Fin.val_succ]
                    change G.Adj (vk :: rest)[i'] (vk :: rest)[j'] ↔ _
                    have h := hinv'.ind_path i' j'
                    rw [h]; omega
              · intro _
                exact ⟨w, hwC, Or.inr huw⟩
            have hC_card_le : C.card ≤ fuel := by
              have hlt := Finset.card_lt_card hssub
              omega
            have hrec := ih (u :: vk :: rest) C hinv_next hC_card_le
            obtain ⟨rt, rcard, rsep⟩ := hrec
            have hC_le_n : C.card ≤ Fintype.card V := Finset.card_le_univ C
            simp only [seqM_ret, seqM_time, hoptU]
            refine ⟨?_, rcard, rsep⟩
            nlinarith
  -- Top-level call `findGyarfasSeparator`.
  simp only [findGyarfasSeparator, charge_ret, charge_time, seqM_ret, seqM_time]
  have hcomps := timedComponents_spec rep (fun _ ↦ true)
  obtain ⟨hc_t, hc_len, _, hc_prop, hc_cov⟩ := hcomps
  have hfhc_t := findHeavyComp_time_le (Fintype.card V) (timedComponents rep (fun _ ↦ true)).ret
  have hfhc_s := findHeavyComp_spec (Fintype.card V) (timedComponents rep (fun _ ↦ true)).ret
  cases hopt : (findHeavyComp (Fintype.card V) (timedComponents rep (fun _ ↦ true)).ret).ret with
  | none =>
    rw [hopt] at hfhc_s
    have hstep_le :
        1 * (Fintype.card V * (5 * Fintype.card V + 2 * G.edgeFinset.card + 8) + 8) ≤
        (Fintype.card V + 2) *
          (Fintype.card V * (5 * Fintype.card V + 2 * G.edgeFinset.card + 8) + 8) :=
      Nat.mul_le_mul_right _ (by omega)
    refine ⟨by dsimp only; nlinarith, by simp, fun _ D hD_conn _ ↦ ?_⟩
    by_cases hDe : D.Nonempty
    · obtain ⟨d₀, hd₀⟩ := hDe
      obtain ⟨C', hC'mem, hd₀C'⟩ := hc_cov d₀ rfl
      obtain ⟨_, _, _, hC'closed⟩ := hc_prop C' hC'mem
      have hD_sub : D ⊆ C' := by
        intro z hz
        obtain ⟨p⟩ := hD_conn ⟨d₀, hd₀⟩ ⟨z, hz⟩
        have hlift : ∀ {a b : ↥(D : Set V)} (q : (G.induce (D : Set V)).Walk a b),
            a.1 ∈ C' → b.1 ∈ C' := by
          intro a b q
          induction q with
          | nil => intro ha; exact ha
          | @cons a₁ a₂ _ h12 r ihq => exact fun ha₁ ↦ ihq (hC'closed a₁.1 ha₁ a₂.1 rfl h12)
        exact hlift p hd₀C'
      exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hD_sub)).trans (hfhc_s C' hC'mem)
    · rw [Finset.not_nonempty_iff_eq_empty] at hDe
      simp [hDe]
  | some C0 =>
    rw [hopt] at hfhc_s
    obtain ⟨hC0_mem, hC0_heavy⟩ := hfhc_s
    obtain ⟨hC0_ne, _, hC0_conn, hC0_closed⟩ := hc_prop C0 hC0_mem
    cases hfind : rep.verts.find? (fun v ↦ decide (v ∈ C0)) with
    | none =>
      exfalso
      obtain ⟨x, hxC0⟩ := hC0_ne
      have h := List.find?_eq_none.mp hfind x (rep.mem_verts x)
      simp [hxC0] at h
    | some v1 =>
      have hv1_C0 : v1 ∈ C0 := by
        have := List.find?_some hfind
        simpa using this
      have hinv0 : GyarfasInv G [v1] C0 := by
        refine ⟨List.cons_ne_nil _ _, List.nodup_singleton v1, ?_, hC0_heavy, hC0_conn,
          fun _ _ _ h ↦ absurd h List.not_mem_nil,
          fun z hz w _ hadj ↦ hC0_closed z hz w rfl hadj,
          fun _ ↦ ⟨v1, hv1_C0, Or.inl rfl⟩⟩
        intro i j
        have hi : i.val = 0 := by have := i.isLt; simp only [List.length_singleton] at this; omega
        have hj : j.val = 0 := by have := j.isLt; simp only [List.length_singleton] at this; omega
        have hij : i = j := Fin.ext (hi.trans hj.symm)
        subst hij
        simp
      have hmain := hloop (Fintype.card V) [v1] C0 hinv0 (Finset.card_le_univ C0)
      obtain ⟨rt, rcard, rsep⟩ := hmain
      simp only [hfind]
      refine ⟨?_, rcard, rsep⟩
      change 1 + ((timedComponents rep (fun _ ↦ true)).time +
        ((findHeavyComp (Fintype.card V) (timedComponents rep (fun _ ↦ true)).ret).time +
          (gyarfasLoop rep t (Fintype.card V) [v1] C0).time)) ≤ _
      nlinarith

end GyarfasSeparator

end Papers.arxiv_2602_18317

end
