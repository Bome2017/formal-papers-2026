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
# Lemma 1 (`lem:find-hole`): Finding a Shortest Long Hole (`arXiv:2602.18317`, Section 2)

Formalizes Lemma 1 (`lem:find-hole`, `main.tex:397-411`): a step-counted algorithm
`findShortestLongHole` that, given a finite simple graph `G` (via its adjacency-list
representation `rep`) and an integer `t ≥ 4`, finds a shortest hole of length at least `t` in
time `O_t(|V(G)|^t · (|V(G)| + |E(G)|))`, or certifies that no such hole exists.

## Main definitions

* `Papers.arxiv_2602_18317.timedTuples`: step-counted enumeration of `k`-tuples.
* `Papers.arxiv_2602_18317.IsInducedPathList`: predicate for a vertex list inducing a path.
* `Papers.arxiv_2602_18317.findShortestLongHole`: shortest long-hole finder (`lem:find-hole`).

## Main results

* `Papers.arxiv_2602_18317.lemma_find_hole`: correctness and `O_t(|V|^t · (|V| + |E|))` time
  bound for `findShortestLongHole`.
-/

public section

namespace Papers.arxiv_2602_18317

open SimpleGraph Cslib.Algorithms.Lean

section FindHole

variable {V : Type*}

/-- Generate all `k`-tuples (lists of length `k`) of elements from `verts`, step-counted. -/
def timedTuples {α : Type*} (verts : List α) : ℕ → TimeM ℕ (List (List α))
  | 0 => ⟨[[]], 1⟩
  | k + 1 =>
    charge 1 <|
      seqM (timedTuples verts k) fun prev ↦
        timedFlatMap (fun v ↦ timedMap (fun t ↦ ⟨v :: t, 1⟩) prev) verts

/-- Length of `timedTuples verts k` is `verts.length ^ k`. -/
theorem timedTuples_length {α : Type*} (verts : List α) (k : ℕ) :
    (timedTuples verts k).ret.length = verts.length ^ k := by
  induction k with
  | zero => simp [timedTuples]
  | succ k ih =>
    simp only [timedTuples, charge_ret, seqM_ret, timedFlatMap_ret, timedMap_ret,
      List.length_flatMap, List.length_map, ih, List.map_const', List.sum_replicate, smul_eq_mul,
      pow_succ']

/-- Membership characterization of `timedTuples`. -/
theorem mem_timedTuples_iff {α : Type*} {verts : List α} {k : ℕ} {L : List α} :
    L ∈ (timedTuples verts k).ret ↔ L.length = k ∧ ∀ x ∈ L, x ∈ verts := by
  induction k generalizing L with
  | zero =>
    simp only [timedTuples, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, fun x hx ↦ by simp [h] at hx⟩, fun h ↦ h.1⟩
  | succ k ih =>
    simp only [timedTuples, charge_ret, seqM_ret, timedFlatMap_ret, timedMap_ret,
      List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨v, hv, t, ht, rfl⟩
      obtain ⟨htlen, htm⟩ := (ih (L := t)).mp ht
      refine ⟨by simp [htlen], fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hv
      · exact htm x hx'
    · rintro ⟨hlen, hm⟩
      cases L with
      | nil => simp at hlen
      | cons v t =>
        exact ⟨v, hm v List.mem_cons_self, t,
          (ih (L := t)).mpr ⟨by simp at hlen; omega, fun x hx ↦ hm x (List.mem_cons_of_mem v hx)⟩,
          rfl⟩

/-- Time bound for `timedTuples`: `≤ 6 * (k + 1) * (verts.length + 1) ^ k`. -/
theorem timedTuples_time_le {α : Type*} (verts : List α) (k : ℕ) :
    (timedTuples verts k).time ≤ 6 * (k + 1) * (verts.length + 1) ^ k := by
  induction k with
  | zero => simp [timedTuples]
  | succ k ih =>
    simp only [timedTuples, charge_time, seqM_time]
    have hfm := timedFlatMap_time_le
      (fun v ↦ timedMap (fun t ↦ ⟨v :: t, 1⟩) (timedTuples verts k).ret) verts
      (B := (timedTuples verts k).ret.length * 2 + 1)
      (L := (timedTuples verts k).ret.length)
      (fun v _ ↦ timedMap_time_le _ _ (fun _ _ ↦ le_rfl))
      (fun v _ ↦ by simp [timedMap_ret])
    rw [timedTuples_length] at hfm
    have hpow : verts.length ^ k ≤ (verts.length + 1) ^ k :=
      Nat.pow_le_pow_left (Nat.le_succ _) k
    have hpow1 : (verts.length + 1) ^ (k + 1) = (verts.length + 1) * (verts.length + 1) ^ k :=
      pow_succ' _ _
    have h1 : verts.length * (verts.length ^ k * 2 + 1 + verts.length ^ k + 1) ≤
        verts.length * (3 * (verts.length + 1) ^ k + 2) := by
      refine Nat.mul_le_mul_left _ ?_; omega
    have h2 : 1 ≤ (verts.length + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos _)
    have h3 : 2 ≤ 2 * (verts.length + 1) ^ k := by omega
    have h4 : verts.length * (3 * (verts.length + 1) ^ k + 2) ≤
        5 * verts.length * (verts.length + 1) ^ k := by
      calc
        verts.length * (3 * (verts.length + 1) ^ k + 2)
          ≤ verts.length * (5 * (verts.length + 1) ^ k) := Nat.mul_le_mul_left _ (by omega)
        _ = 5 * verts.length * (verts.length + 1) ^ k := by ring
    nlinarith

/-- Check in `O(t^2)` ticks whether a list `L` induces `cycleGraph L.length`. -/
def timedCheckInducedCycle [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : List V) : TimeM ℕ Bool :=
  charge (L.length * L.length + 1) <|
    ⟨decide (L.Nodup ∧ 3 ≤ L.length ∧
      ∀ i j : Fin L.length, G.Adj L[i] L[j] ↔ (cycleGraph L.length).Adj i j), 0⟩

/-- Specification of `timedCheckInducedCycle`. -/
theorem timedCheckInducedCycle_ret [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (L : List V) :
    (timedCheckInducedCycle G L).ret = true ↔ IsInducedCycleList G L := by
  rw [isInducedCycleList_iff]
  simp [timedCheckInducedCycle]

/-- A list `L` induces a path in `G` iff `L.Nodup`, `2 ≤ L.length`, and adjacencies are exactly
consecutive indices. -/
def IsInducedPathList (G : SimpleGraph V) (L : List V) : Prop :=
  L.Nodup ∧ 2 ≤ L.length ∧
    ∀ i j : Fin L.length, G.Adj L[i] L[j] ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val)

/-- Characterization of `IsInducedPathList`. -/
theorem isInducedPathList_iff {G : SimpleGraph V} {L : List V} :
    IsInducedPathList G L ↔
      L.Nodup ∧ 2 ≤ L.length ∧
        ∀ i j : Fin L.length, G.Adj L[i] L[j] ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val) :=
  Iff.rfl

/-- Check in `O(t^2)` ticks whether a list `L` induces a path `P_k`. -/
def timedCheckInducedPath [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : List V) : TimeM ℕ Bool :=
  charge (L.length * L.length + 1) <|
    ⟨decide (L.Nodup ∧ 2 ≤ L.length ∧
      ∀ i j : Fin L.length, G.Adj L[i] L[j] ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val)), 0⟩

/-- Specification of `timedCheckInducedPath`. -/
theorem timedCheckInducedPath_ret [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (L : List V) :
    (timedCheckInducedPath G L).ret = true ↔ IsInducedPathList G L := by
  simp [timedCheckInducedPath, IsInducedPathList]

/-- Keep the shorter of two optional cycle lists. -/
private def pickShorter (a b : Option (List V)) : Option (List V) :=
  match a, b with
  | none, y => y
  | some x, none => some x
  | some x, some y => if x.length ≤ y.length then some x else some y

/-- Step-counted candidate hole from a `t`-tuple `τ` (`lem:find-hole`, `main.tex:406-410`):
if `τ` induces `C_t`, return `τ`; if `τ` induces `P_t`, delete the closed neighborhoods of its
internal vertices (keeping endpoints `x, y`) and find a shortest `x`-`y` path `Q` via BFS to glue
into an induced cycle of length `≥ t + 1`. -/
private def candidateFromTuple [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) (t : ℕ) (τ : List V) :
    TimeM ℕ (Option (List V)) :=
  charge 1 <|
    seqM (timedCheckInducedCycle G τ) fun isCyc ↦
      if isCyc then ⟨some τ, 1⟩
      else
        seqM (timedCheckInducedPath G τ) fun isPath ↦
          if isPath then
            match τ with
            | [] => ⟨none, 1⟩
            | x :: rest =>
              if hlen : 4 ≤ (x :: rest).length then
                let y := (x :: rest)[(x :: rest).length - 1]'(by omega)
                let mid := ((x :: rest).drop 1).dropLast
                let allow : V → Bool := fun v ↦
                  decide (v = x ∨ v = y ∨ ∀ m ∈ mid, v ≠ m ∧ ¬ G.Adj m v)
                seqM (timedShortestPath rep allow x y) fun optQ ↦
                  match optQ with
                  | none => ⟨none, 1⟩
                  | some Q =>
                    let inner := (Q.drop 1).dropLast.reverse
                    ⟨some ((x :: rest) ++ inner), inner.length + t + 1⟩
              else ⟨none, 1⟩
          else ⟨none, 1⟩

private lemma glued_isHoleList {G : SimpleGraph V}
    {t : ℕ} (ht : 4 ≤ t) {x y : V} {τ Q : List V}
    (hτ_len : τ.length = t) (hτ_path : IsInducedPathList G τ)
    (hx : τ[0]'(by omega) = x) (hy : τ[t - 1]'(by omega) = y)
    (allow : V → Bool)
    (hallow : ∀ v, allow v = true ↔
      v = x ∨ v = y ∨ ∀ m ∈ (τ.drop 1).dropLast, v ≠ m ∧ ¬ G.Adj m v)
    (hQ_allow : ∀ z ∈ Q, allow z = true)
    (hQ_edist : ∀ i : Fin Q.length, ∃ hz : allow Q[i] = true,
      (G.induce {z | allow z = true}).edist ⟨x, (hallow x).mpr (Or.inl rfl)⟩ ⟨Q[i], hz⟩ = i.val)
    (hQ_chain : ∀ i (hi : i + 1 < Q.length), G.Adj (Q[i]'(by omega)) (Q[i + 1]'hi))
    (hQ_start : ∀ (h0 : 0 < Q.length), Q[0]'h0 = x)
    (hQ_end : ∀ (hl : Q.length - 1 < Q.length), Q[Q.length - 1]'hl = y)
    (hQ_pos : 0 < Q.length) :
    IsHoleList G t (τ ++ (Q.drop 1).dropLast.reverse) ∧
      (τ ++ (Q.drop 1).dropLast.reverse).length = t + Q.length - 2 := by
  have hx_ne_y : x ≠ y := by
    intro heq
    have := (List.Nodup.getElem_inj_iff hτ_path.1).mp (hx.trans (heq.trans hy.symm))
    omega
  have hx_nadj_y : ¬ G.Adj x y := by
    rw [← hx, ← hy]
    have h := hτ_path.2.2 ⟨0, by omega⟩ ⟨t - 1, by omega⟩
    simp only [Fin.getElem_fin] at h
    rw [h]; omega
  have hQ_len_ge3 : 3 ≤ Q.length := by
    by_contra hlt
    rcases (show Q.length = 1 ∨ Q.length = 2 by omega) with h1 | h2
    · exact hx_ne_y ((hQ_start hQ_pos).symm.trans (by
        have := hQ_end (by omega); simpa [h1] using this))
    · have hadj := hQ_chain 0 (by omega)
      rw [hQ_start hQ_pos] at hadj
      have hend : Q[1]'(by omega) = y := by
        have := hQ_end (by omega); simpa [h2] using this
      rw [hend] at hadj
      exact hx_nadj_y hadj
  have hQ_ind : IsInducedPathList G Q := by
    refine ⟨?_, by omega, fun i j ↦ ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro i j hij
      obtain ⟨hi, hdi⟩ := hQ_edist i
      obtain ⟨hj, hdj⟩ := hQ_edist j
      have hsub : (⟨Q[i], hi⟩ : {z | allow z = true}) = ⟨Q[j], hj⟩ := Subtype.ext hij
      have heq : (i.val : ℕ∞) = (j.val : ℕ∞) := hdi.symm.trans (hsub ▸ hdj)
      exact Fin.ext (ENat.natCast_inj.mp heq)
    · constructor
      · intro hadj
        obtain ⟨hi, hdi⟩ := hQ_edist i
        obtain ⟨hj, hdj⟩ := hQ_edist j
        have hadj_ind : (G.induce {z | allow z = true}).Adj ⟨Q[i], hi⟩ ⟨Q[j], hj⟩ := hadj
        have h1 : (j.val : ℕ∞) ≤ (i.val : ℕ∞) + 1 := by
          rw [← hdi, ← hdj]
          calc
            (G.induce {z | allow z = true}).edist ⟨x, _⟩ ⟨Q[j], hj⟩
              ≤ (G.induce {z | allow z = true}).edist ⟨x, _⟩ ⟨Q[i], hi⟩ +
                  (G.induce {z | allow z = true}).edist ⟨Q[i], hi⟩ ⟨Q[j], hj⟩ :=
                SimpleGraph.edist_triangle
            _ = _ := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj_ind]
        have h2 : (i.val : ℕ∞) ≤ (j.val : ℕ∞) + 1 := by
          rw [← hdi, ← hdj]
          calc
            (G.induce {z | allow z = true}).edist ⟨x, _⟩ ⟨Q[i], hi⟩
              ≤ (G.induce {z | allow z = true}).edist ⟨x, _⟩ ⟨Q[j], hj⟩ +
                  (G.induce {z | allow z = true}).edist ⟨Q[j], hj⟩ ⟨Q[i], hi⟩ :=
                SimpleGraph.edist_triangle
            _ = _ := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj_ind.symm]
        have h1' : j.val ≤ i.val + 1 := ENat.natCast_le_natCast.mp (by simpa using h1)
        have h2' : i.val ≤ j.val + 1 := ENat.natCast_le_natCast.mp (by simpa using h2)
        have hne : i.val ≠ j.val := fun heq ↦ G.loopless.irrefl Q[i] (by
          have : i = j := Fin.ext heq; subst this; exact hadj)
        omega
      · rintro (h | h)
        · change G.Adj Q[i.val] Q[j.val]
          simp only [← h]
          exact hQ_chain i.val (by omega)
        · change G.Adj Q[i.val] Q[j.val]
          simp only [← h]
          exact (hQ_chain j.val (by omega)).symm
  set inner := (Q.drop 1).dropLast.reverse
  have hinner_len : inner.length = Q.length - 2 := by
    simp [inner, List.length_dropLast]; omega
  set L := τ ++ inner
  have hL_len : L.length = t + Q.length - 2 := by
    simp only [L, List.length_append, hτ_len, hinner_len]; omega
  have hinner_get : ∀ (k : ℕ) (hk : k < inner.length),
      inner[k]'hk = Q[Q.length - 2 - k]'(by omega) := by
    intro k hk
    simp only [inner, List.getElem_reverse, List.getElem_dropLast, List.getElem_drop]
    congr 1
    simp only [List.length_dropLast, List.length_drop]
    omega
  have hmid_mem : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < t),
      τ[i]'(by omega) ∈ (τ.drop 1).dropLast := by
    intro i hi1 hi2
    have hlen_m : (τ.drop 1).dropLast.length = t - 2 := by
      simp [List.length_dropLast, hτ_len]; omega
    have hidx : i - 1 < (τ.drop 1).dropLast.length := by omega
    have hget : ((τ.drop 1).dropLast)[i - 1]'hidx = τ[i]'(by omega) := by
      simp only [List.getElem_dropLast, List.getElem_drop]
      congr 1; omega
    rw [← hget]
    exact List.getElem_mem hidx
  have hinner_ne_xy : ∀ (k : ℕ) (hk : k < inner.length),
      inner[k]'hk ≠ x ∧ inner[k]'hk ≠ y := by
    intro k hk
    rw [hinner_get k hk]
    constructor
    · intro h
      have := (List.Nodup.getElem_inj_iff hQ_ind.1).mp (h.trans (hQ_start hQ_pos).symm)
      omega
    · intro h
      have := (List.Nodup.getElem_inj_iff hQ_ind.1).mp (h.trans (hQ_end (by omega)).symm)
      omega
  have hinner_nadj_mid : ∀ (k : ℕ) (hk : k < inner.length) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < t),
      inner[k]'hk ≠ τ[i]'(by omega) ∧ ¬ G.Adj (τ[i]'(by omega)) (inner[k]'hk) := by
    intro k hk i hi1 hi2
    have hmemQ : inner[k]'hk ∈ Q := by rw [hinner_get k hk]; exact List.getElem_mem _
    have hall := (hallow (inner[k]'hk)).mp (hQ_allow _ hmemQ)
    obtain ⟨hne_x, hne_y⟩ := hinner_ne_xy k hk
    rcases hall with h1 | h2 | h3
    · exact (hne_x h1).elim
    · exact (hne_y h2).elim
    · exact h3 (τ[i]'(by omega)) (hmid_mem i hi1 hi2)
  have hL_nodup : L.Nodup := by
    refine List.nodup_append.mpr ⟨hτ_path.1, ?_, fun a ha b hb heq ↦ ?_⟩
    · simp only [inner, List.nodup_reverse]
      exact (hQ_ind.1.sublist (List.drop_sublist 1 Q)).sublist (List.dropLast_sublist _)
    · subst heq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨k, hk, heqk⟩ := List.getElem_of_mem hb
      by_cases hi0 : i = 0
      · subst hi0; exact (hinner_ne_xy k hk).1 (heqk.trans hx)
      · by_cases hil : i = t - 1
        · subst hil; exact (hinner_ne_xy k hk).2 (heqk.trans hy)
        · exact (hinner_nadj_mid k hk i (by omega) (by omega)).1 heqk
  have hL_adj : ∀ (i j : Fin L.length), G.Adj L[i] L[j] ↔ (cycleGraph L.length).Adj i j := by
    have hlt_case : ∀ {a b : Fin L.length}, a.val < b.val →
        (G.Adj L[a] L[b] ↔ (cycleGraph L.length).Adj a b) := by
      intro a b hab
      rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub]
      have hsub1 : (L.length - b.val + a.val) % L.length = L.length - (b.val - a.val) := by
        have : L.length - b.val + a.val = L.length - (b.val - a.val) := by omega
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      have hsub2 : (L.length - a.val + b.val) % L.length = b.val - a.val := by
        have : L.length - a.val + b.val = L.length + (b.val - a.val) := by omega
        rw [this, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsub1, hsub2]
      by_cases hb : b.val < t
      · have ha : a.val < t := by omega
        have hLa : L[a] = τ[a.val]'(by omega) := List.getElem_append_left (by omega)
        have hLb : L[b] = τ[b.val]'(by omega) := List.getElem_append_left (by omega)
        have hpadj := hτ_path.2.2 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
        simp only [Fin.getElem_fin] at hpadj
        rw [hLa, hLb, hpadj]
        omega
      · have hLb : L[b] = Q[Q.length - 2 - (b.val - t)]'(by omega) := by
          have h1 : L[b] = inner[b.val - t]'(by omega) := by
            have := List.getElem_append_right (as := τ) (bs := inner) (i := b.val)
              (h₁ := by omega) (h₂ := b.isLt)
            simpa [L, hτ_len] using this
          rw [h1, hinner_get]
        by_cases ha : a.val < t
        · have hLa : L[a] = τ[a.val]'(by omega) := List.getElem_append_left (by omega)
          rw [hLa, hLb]
          by_cases ha0 : a.val = 0
          · have hLa0 : τ[a.val]'(by omega) = Q[0]'hQ_pos := by
              rw [hQ_start hQ_pos]; simpa [ha0] using hx
            have hqadj := hQ_ind.2.2 ⟨0, hQ_pos⟩ ⟨Q.length - 2 - (b.val - t), by omega⟩
            simp only [Fin.getElem_fin] at hqadj
            rw [hLa0, hqadj]; omega
          · by_cases hal : a.val = t - 1
            · have hLal : τ[a.val]'(by omega) = Q[Q.length - 1]'(by omega) := by
                rw [hQ_end (by omega)]; simpa [hal] using hy
              have hqadj := hQ_ind.2.2 ⟨Q.length - 1, by omega⟩
                ⟨Q.length - 2 - (b.val - t), by omega⟩
              simp only [Fin.getElem_fin] at hqadj
              rw [hLal, hqadj]; omega
            · have hnadj := (hinner_nadj_mid (b.val - t) (by omega) a.val (by omega) (by omega)).2
              rw [hinner_get] at hnadj
              constructor
              · intro h; exact (hnadj h).elim
              · intro h; omega
        · have hLa : L[a] = Q[Q.length - 2 - (a.val - t)]'(by omega) := by
            have h1 : L[a] = inner[a.val - t]'(by omega) := by
              have := List.getElem_append_right (as := τ) (bs := inner) (i := a.val)
                (h₁ := by omega) (h₂ := a.isLt)
              simpa [L, hτ_len] using this
            rw [h1, hinner_get]
          have hqadj := hQ_ind.2.2 ⟨Q.length - 2 - (a.val - t), by omega⟩
            ⟨Q.length - 2 - (b.val - t), by omega⟩
          simp only [Fin.getElem_fin] at hqadj
          rw [hLa, hLb, hqadj]; omega
    intro i j
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact hlt_case hlt
    · have hij : i = j := Fin.ext heq; subst hij; simp
    · rw [G.adj_comm, (cycleGraph L.length).adj_comm]
      exact hlt_case hgt
  rw [isHoleList_iff, isInducedCycleList_iff]
  exact ⟨⟨⟨hL_nodup, by omega, hL_adj⟩, by omega⟩, hL_len⟩

/-- Step-counted shortest long-hole finder implementing Lemma 1 (`lem:find-hole`,
`main.tex:397-411`). -/
def findShortestLongHole [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) (t : ℕ) : TimeM ℕ (Option (List V)) :=
  charge 1 <|
    seqM (timedTuples rep.verts t) fun tuples ↦
      timedFoldl
        (fun acc τ ↦ seqM (candidateFromTuple rep t τ) fun cand ↦ ⟨pickShorter acc cand, 1⟩)
        none tuples

/-- **Lemma 1 (`lem:find-hole`, `main.tex:397-402`)**: Given a finite graph `G` (via its
adjacency-list representation `rep`) and an integer `t ≥ 4`, `findShortestLongHole rep t` finds a
shortest hole of length at least `t` (or concludes none exists) in time
`O_t(|V(G)|^t · (|V(G)| + |E(G)|))`. -/
theorem lemma_find_hole [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) {t : ℕ} (ht : 4 ≤ t) :
    (findShortestLongHole rep t).time ≤
      (4 * t ^ 2 + 16 * t + 36) * (Fintype.card V + 1) ^ t *
        (Fintype.card V + G.edgeFinset.card + 1) ∧
    match (findShortestLongHole rep t).ret with
    | none => ¬ HasLongHole G t
    | some L => IsShortestLongHole G t L := by
  have hcand_spec : ∀ τ ∈ (timedTuples rep.verts t).ret,
      (candidateFromTuple rep t τ).time ≤
        2 * t ^ 2 + 6 * Fintype.card V + 2 * G.edgeFinset.card + 13 + t ∧
      ∀ L, (candidateFromTuple rep t τ).ret = some L → IsHoleList G t L := by
    intro τ hτ
    obtain ⟨hτ_len, _⟩ := (mem_timedTuples_iff (verts := rep.verts)).mp hτ
    simp only [candidateFromTuple, charge_ret, charge_time, seqM_ret, seqM_time]
    split_ifs with hcyc
    · have hc := (timedCheckInducedCycle_ret τ).mp hcyc
      refine ⟨by simp [timedCheckInducedCycle, hτ_len]; nlinarith, fun L hL ↦ ?_⟩
      cases hL
      rw [isHoleList_iff]
      exact ⟨hc, by omega⟩
    · simp only [seqM_ret, seqM_time]
      split_ifs with hpath
      · have hp := (timedCheckInducedPath_ret τ).mp hpath
        cases hτ_eq : τ with
        | nil => simp [hτ_eq] at hτ_len; omega
        | cons x rest =>
          have hlen_xr : (x :: rest).length = t := hτ_eq ▸ hτ_len
          have hlen4 : 4 ≤ (x :: rest).length := by omega
          simp only [hlen4, ↓reduceDIte, seqM_ret, seqM_time]
          set y := (x :: rest)[(x :: rest).length - 1]'(by omega)
          set mid := ((x :: rest).drop 1).dropLast
          set allow : V → Bool := fun v ↦
            decide (v = x ∨ v = y ∨ ∀ m ∈ mid, v ≠ m ∧ ¬ G.Adj m v)
          have hbfs := timedShortestPath_spec rep allow x y
          obtain ⟨hbfs_t, hbfs_r⟩ := hbfs
          cases hQ : (timedShortestPath rep allow x y).ret with
          | none =>
            refine ⟨by simp only [timedCheckInducedCycle, timedCheckInducedPath, charge_time,
              hlen_xr, add_zero]; nlinarith, fun _ h ↦ by cases h⟩
          | some Q =>
            rw [hQ] at hbfs_r
            obtain ⟨hx, hy, _, hQa, hQd, hQch, hQst, hQen, hQlen_ed⟩ := hbfs_r
            have hQpos : 0 < Q.length := by
              by_contra h0
              have hz : Q.length = 0 := by omega
              have : (0 : ℕ∞) = (G.induce {z | allow z = true}).edist ⟨x, hx⟩ ⟨y, hy⟩ := by
                simpa [hz] using hQlen_ed
              have hxy_eq : x = y :=
                congrArg Subtype.val (SimpleGraph.edist_eq_zero_iff.mp this.symm)
              have hτ_nd : (x :: rest).Nodup := hτ_eq ▸ hp.1
              have h0_eq : (x :: rest)[0]'(by omega) = x := rfl
              have := (List.Nodup.getElem_inj_iff hτ_nd).mp (h0_eq.trans hxy_eq)
              omega
            have hgl := glued_isHoleList (G := G) (x := x) (y := y) (τ := x :: rest) ht
              hlen_xr (hτ_eq ▸ hp) rfl (by simp [y, hlen_xr])
              allow (fun v ↦ by simp [allow, mid]) hQa hQd hQch hQst hQen hQpos
            have hQ_card : Q.length ≤ Fintype.card V := by
              have hnd : (x :: rest ++ (Q.drop 1).dropLast.reverse).Nodup :=
                ((isHoleList_iff.mp hgl.1).1 |> isInducedCycleList_iff.mp).1
              have hcard := (List.toFinset_card_of_nodup hnd).symm.trans_le (Finset.card_le_univ _)
              have hlen_g := hgl.2
              omega
            refine ⟨?_, fun L hL ↦ by cases hL; exact hgl.1⟩
            simp only [timedCheckInducedCycle, timedCheckInducedPath, charge_time, hlen_xr,
              add_zero, List.length_reverse, List.length_dropLast, List.length_drop]
            have hqsub : Q.length - 1 - 1 ≤ Q.length := by omega
            nlinarith
      · refine ⟨by simp only [timedCheckInducedCycle, timedCheckInducedPath, charge_time, hτ_len,
          add_zero]; nlinarith, fun _ h ↦ by cases h⟩
  have hcomplete : ∀ H : List V, IsHoleList G t H →
      ∃ τ ∈ (timedTuples rep.verts t).ret, ∃ L,
        (candidateFromTuple rep t τ).ret = some L ∧ L.length ≤ H.length := by
    intro H hH
    obtain ⟨hHcyc, hHge⟩ := isHoleList_iff.mp hH
    obtain ⟨hHnd, hH3, hHadj⟩ := isInducedCycleList_iff.mp hHcyc
    have hH_len : t ≤ H.length := le_trans (le_max_left t 4) hHge
    by_cases hEq : H.length = t
    · refine ⟨H, (mem_timedTuples_iff (verts := rep.verts)).mpr
        ⟨hEq, fun v _ ↦ rep.mem_verts v⟩, H, ?_, le_rfl⟩
      simp only [candidateFromTuple, charge_ret, seqM_ret]
      have hcyc_t : (timedCheckInducedCycle G H).ret = true :=
        (timedCheckInducedCycle_ret H).mpr hHcyc
      simp [hcyc_t]
    · have hgt : t < H.length := by omega
      let τ := H.take t
      have hτ_len : τ.length = t := List.length_take_of_le (by omega)
      have hτ_mem : τ ∈ (timedTuples rep.verts t).ret :=
        (mem_timedTuples_iff (verts := rep.verts)).mpr ⟨hτ_len, fun v _ ↦ rep.mem_verts v⟩
      have hτ_path : IsInducedPathList G τ := by
        refine ⟨hHnd.take, by omega, fun i j ↦ ?_⟩
        have hi : i.val < H.length := by omega
        have hj : j.val < H.length := by omega
        have hgi : τ[i] = H[i.val]'hi := List.getElem_take
        have hgj : τ[j] = H[j.val]'hj := List.getElem_take
        have hhadj := hHadj ⟨i.val, hi⟩ ⟨j.val, hj⟩
        simp only [Fin.getElem_fin] at hhadj
        rw [hgi, hgj, hhadj, cycleGraph_adj', Fin.val_sub, Fin.val_sub]
        dsimp only
        by_cases heq : i.val = j.val
        · have hij : i = j := Fin.ext heq; subst hij
          have hsub : H.length - i.val + i.val = H.length := by omega
          simp [hsub]
        have h1 : (H.length - j.val + i.val) % H.length =
            if i.val < j.val then H.length - (j.val - i.val) else i.val - j.val := by
          split_ifs with hij
          · have : H.length - j.val + i.val = H.length - (j.val - i.val) := by omega
            rw [this]; exact Nat.mod_eq_of_lt (by omega)
          · have : H.length - j.val + i.val = H.length + (i.val - j.val) := by omega
            rw [this, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (H.length - i.val + j.val) % H.length =
            if j.val < i.val then H.length - (i.val - j.val) else j.val - i.val := by
          split_ifs with hji
          · have : H.length - i.val + j.val = H.length - (i.val - j.val) := by omega
            rw [this]; exact Nat.mod_eq_of_lt (by omega)
          · have : H.length - i.val + j.val = H.length + (j.val - i.val) := by omega
            rw [this, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2]
        split_ifs <;> omega
      refine ⟨τ, hτ_mem, ?_⟩
      simp only [candidateFromTuple, charge_ret, seqM_ret]
      split_ifs with hcyc
      · exact ⟨τ, rfl, by omega⟩
      · simp only [seqM_ret, (timedCheckInducedPath_ret τ).mpr hτ_path, ↓reduceIte]
        cases hτ_eq : τ with
        | nil => simp [hτ_eq] at hτ_len; omega
        | cons x rest =>
          have hlen_xr : (x :: rest).length = t := hτ_eq ▸ hτ_len
          have hlen4 : 4 ≤ (x :: rest).length := by omega
          simp only [hlen4, ↓reduceDIte, seqM_ret]
          set y := (x :: rest)[(x :: rest).length - 1]'(by omega)
          set mid := ((x :: rest).drop 1).dropLast
          set allow : V → Bool := fun v ↦
            decide (v = x ∨ v = y ∨ ∀ m ∈ mid, v ≠ m ∧ ¬ G.Adj m v)
          have hx_eq : x = H[0]'(by omega) := by
            have : τ[0]'(by omega) = x := by simp [hτ_eq]
            rw [← this]; exact List.getElem_take
          have hy_eq : y = H[t - 1]'(by omega) := by
            have h1 : y = τ[t - 1]'(by omega) := by
              simp only [y, hτ_eq, hlen_xr]
            rw [h1]; exact List.getElem_take
          have hallow_arc : ∀ (k : ℕ) (hk : k ≤ H.length - t + 1),
              allow (H[(H.length - k) % H.length]'(Nat.mod_lt _ (by omega))) = true := by
            intro k hk
            simp only [allow, decide_eq_true_eq]
            by_cases hk0 : k = 0
            · left; subst hk0; simp [hx_eq]
            · by_cases hkl : k = H.length - t + 1
              · right; left; subst hkl
                have : (H.length - (H.length - t + 1)) % H.length = t - 1 := by
                  have hsub : H.length - (H.length - t + 1) = t - 1 := by omega
                  rw [hsub]; exact Nat.mod_eq_of_lt (by omega)
                simpa [this] using hy_eq.symm
              · right; right
                intro m hm
                obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hm
                have hmid_len : mid.length = t - 2 := by
                  simp [mid, List.length_dropLast, ← hτ_eq, hτ_len]; omega
                have hget_m : mid[idx]'hidx = H[idx + 1]'(by omega) := by
                  have h1 : mid[idx]'hidx = τ[idx + 1]'(by omega) := by
                    simp [mid, ← hτ_eq, List.getElem_dropLast]
                  rw [h1]; exact List.getElem_take
                rw [hget_m]
                have hmod : (H.length - k) % H.length = H.length - k :=
                  Nat.mod_eq_of_lt (by omega)
                have hne : H[(H.length - k) % H.length]'(Nat.mod_lt _ (by omega)) ≠
                    H[idx + 1]'(by omega) := by
                  intro heq
                  have := (List.Nodup.getElem_inj_iff hHnd).mp heq
                  rw [hmod] at this
                  omega
                refine ⟨hne, fun hadj ↦ ?_⟩
                have hca := (hHadj ⟨idx + 1, by omega⟩
                  ⟨(H.length - k) % H.length, Nat.mod_lt _ (by omega)⟩).mp hadj
                rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub] at hca
                dsimp only at hca
                rw [hmod] at hca
                have h1 : (H.length - (H.length - k) + (idx + 1)) % H.length = k + idx + 1 := by
                  have : H.length - (H.length - k) + (idx + 1) = k + idx + 1 := by omega
                  rw [this]; exact Nat.mod_eq_of_lt (by omega)
                have h2 : (H.length - (idx + 1) + (H.length - k)) % H.length =
                    H.length - k - idx - 1 := by
                  have : H.length - (idx + 1) + (H.length - k) =
                      H.length + (H.length - k - idx - 1) := by omega
                  rw [this, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
                rw [h1, h2] at hca
                omega
          have hx_a : allow x = true := by simp [allow]
          have hy_a : allow y = true := by simp [allow]
          have hwalk_len : ∀ (k : ℕ) (hk : k ≤ H.length - t + 1),
              (G.induce {z | allow z = true}).edist ⟨x, hx_a⟩
                ⟨H[(H.length - k) % H.length]'(Nat.mod_lt _ (by omega)), hallow_arc k hk⟩ ≤ k := by
            intro k
            induction k with
            | zero =>
              intro hk
              have : (⟨x, hx_a⟩ : {z | allow z = true}) =
                  ⟨H[(H.length - 0) % H.length]'(Nat.mod_lt _ (by omega)), hallow_arc 0 hk⟩ := by
                apply Subtype.ext; simp [hx_eq]
              rw [← this]; simp
            | succ k ih =>
              intro hk
              have hk' : k ≤ H.length - t + 1 := by omega
              have hadj_step : (G.induce {z | allow z = true}).Adj
                  ⟨H[(H.length - k) % H.length]'(Nat.mod_lt _ (by omega)), hallow_arc k hk'⟩
                  ⟨H[(H.length - (k + 1)) % H.length]'(Nat.mod_lt _ (by omega)),
                    hallow_arc (k + 1) hk⟩ := by
                change G.Adj (H[(H.length - k) % H.length]'(Nat.mod_lt _ (by omega)))
                  (H[(H.length - (k + 1)) % H.length]'(Nat.mod_lt _ (by omega)))
                have hhadj := hHadj ⟨(H.length - k) % H.length, Nat.mod_lt _ (by omega)⟩
                  ⟨(H.length - (k + 1)) % H.length, Nat.mod_lt _ (by omega)⟩
                simp only [Fin.getElem_fin] at hhadj
                rw [hhadj, cycleGraph_adj', Fin.val_sub]
                left; dsimp only
                have hm2 : (H.length - (k + 1)) % H.length = H.length - (k + 1) :=
                  Nat.mod_eq_of_lt (by omega)
                rw [hm2]
                by_cases hk0 : k = 0
                · subst hk0; simp only [Nat.sub_zero, Nat.mod_self, add_zero]
                  have : H.length - (H.length - 1) = 1 := by omega
                  rw [this]; exact Nat.mod_eq_of_lt (by omega)
                · have hm1 : (H.length - k) % H.length = H.length - k :=
                    Nat.mod_eq_of_lt (by omega)
                  rw [hm1]
                  have : H.length - (H.length - (k + 1)) + (H.length - k) = H.length + 1 := by
                    omega
                  rw [this, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
              calc
                (G.induce {z | allow z = true}).edist ⟨x, hx_a⟩
                    ⟨H[(H.length - (k + 1)) % H.length]'(Nat.mod_lt _ (by omega)),
                      hallow_arc (k + 1) hk⟩
                  ≤ (G.induce {z | allow z = true}).edist ⟨x, hx_a⟩
                      ⟨H[(H.length - k) % H.length]'(Nat.mod_lt _ (by omega)),
                        hallow_arc k hk'⟩ + 1 := by
                    calc
                      _ ≤ _ + (G.induce {z | allow z = true}).edist
                            ⟨H[(H.length - k) % H.length]'(Nat.mod_lt _ (by omega)),
                              hallow_arc k hk'⟩
                            ⟨H[(H.length - (k + 1)) % H.length]'(Nat.mod_lt _ (by omega)),
                              hallow_arc (k + 1) hk⟩ := SimpleGraph.edist_triangle
                      _ = _ := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj_step]
                _ ≤ (k : ℕ∞) + 1 := add_le_add_left (ih hk') 1
                _ = ((k + 1 : ℕ) : ℕ∞) := by simp
          have hed_xy : (G.induce {z | allow z = true}).edist ⟨x, hx_a⟩ ⟨y, hy_a⟩ ≤
              ((H.length - t + 1 : ℕ) : ℕ∞) := by
            have h := hwalk_len (H.length - t + 1) le_rfl
            have heq_sub : (⟨H[(H.length - (H.length - t + 1)) % H.length]'(Nat.mod_lt _
                (by omega)), hallow_arc (H.length - t + 1) le_rfl⟩ : {z | allow z = true}) =
                ⟨y, hy_a⟩ := by
              apply Subtype.ext
              have : (H.length - (H.length - t + 1)) % H.length = t - 1 := by
                have hsub : H.length - (H.length - t + 1) = t - 1 := by omega
                rw [hsub]; exact Nat.mod_eq_of_lt (by omega)
              simpa [this] using hy_eq.symm
            rwa [heq_sub] at h
          have hbfs := timedShortestPath_spec rep allow x y
          cases hQ : (timedShortestPath rep allow x y).ret with
          | none =>
            exfalso
            have hnr := hbfs.2
            rw [hQ] at hnr
            exact hnr hx_a hy_a (SimpleGraph.reachable_of_edist_ne_top
              (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed_xy))
          | some Q =>
            have hQspec := hbfs.2
            rw [hQ] at hQspec
            obtain ⟨_, _, _, _, _, _, _, _, hQlen_ed⟩ := hQspec
            have hQlen_le : Q.length - 1 ≤ H.length - t + 1 :=
              ENat.natCast_le_natCast.mp (hQlen_ed.trans_le hed_xy)
            refine ⟨(x :: rest) ++ (Q.drop 1).dropLast.reverse, rfl, ?_⟩
            simp only [List.length_append, List.length_reverse, List.length_dropLast,
              List.length_drop, ← hτ_eq, hτ_len]
            omega
  have hfold_time := timedFoldl_time_le
    (fun acc τ ↦ seqM (candidateFromTuple rep t τ) fun cand ↦ ⟨pickShorter acc cand, 1⟩)
    none (timedTuples rep.verts t).ret
    (B := 2 * t ^ 2 + 6 * Fintype.card V + 2 * G.edgeFinset.card + 14 + t)
    (fun _ τ hτ ↦ by
      simp only [seqM_time]
      have := (hcand_spec τ hτ).1
      omega)
  have htup_time := timedTuples_time_le rep.verts t
  have htup_len := timedTuples_length rep.verts t
  rw [rep.verts_length] at htup_time htup_len
  have hfold_spec : ∀ (ts : List (List V)) (init : Option (List V)),
      (∀ τ ∈ ts, ∀ L, (candidateFromTuple rep t τ).ret = some L → IsHoleList G t L) →
      (∀ L, init = some L → IsHoleList G t L) →
      let res := ts.foldl (fun acc τ ↦ pickShorter acc (candidateFromTuple rep t τ).ret) init
      (∀ L, res = some L → IsHoleList G t L) ∧
      (∀ L₀, init = some L₀ → ∃ L, res = some L ∧ L.length ≤ L₀.length) ∧
      (∀ τ ∈ ts, ∀ L₀, (candidateFromTuple rep t τ).ret = some L₀ →
        ∃ L, res = some L ∧ L.length ≤ L₀.length) := by
    intro ts
    induction ts with
    | nil =>
      intro init _ hinit
      exact ⟨hinit, fun L₀ h ↦ ⟨L₀, h, le_rfl⟩, fun _ h ↦ absurd h List.not_mem_nil⟩
    | cons τ ts ih =>
      intro init hts hinit
      have hstep : ∀ L, pickShorter init (candidateFromTuple rep t τ).ret = some L →
          IsHoleList G t L := by
        intro L hL
        cases hinit_eq : init with
        | none =>
          simp only [hinit_eq, pickShorter] at hL
          exact hts τ List.mem_cons_self L hL
        | some a =>
          cases hcand_eq : (candidateFromTuple rep t τ).ret with
          | none =>
            simp only [hinit_eq, hcand_eq, pickShorter] at hL
            exact Option.some.inj hL ▸ hinit a hinit_eq
          | some b =>
            simp only [hinit_eq, hcand_eq, pickShorter] at hL
            split_ifs at hL
            · exact Option.some.inj hL ▸ hinit a hinit_eq
            · exact Option.some.inj hL ▸ hts τ List.mem_cons_self b hcand_eq
      have hrec := ih (pickShorter init (candidateFromTuple rep t τ).ret)
        (fun x hx ↦ hts x (List.mem_cons_of_mem τ hx)) hstep
      obtain ⟨r1, r2, r3⟩ := hrec
      refine ⟨r1, fun L₀ h0 ↦ ?_, fun x hx L₀ hx0 ↦ ?_⟩
      · cases hcand_eq : (candidateFromTuple rep t τ).ret with
        | none => exact r2 L₀ (by simp [h0, hcand_eq, pickShorter])
        | some b =>
          by_cases hle : L₀.length ≤ b.length
          · exact r2 L₀ (by simp [h0, hcand_eq, pickShorter, hle])
          · obtain ⟨L, hL, hLle⟩ := r2 b (by simp [h0, hcand_eq, pickShorter, hle])
            exact ⟨L, hL, by omega⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · simp only [List.foldl_cons]
          cases hinit_eq : init with
          | none =>
            simpa [hinit_eq] using r2 L₀ (by simp [hinit_eq, hx0, pickShorter])
          | some a =>
            by_cases hle : a.length ≤ L₀.length
            · obtain ⟨L, hL, hLle⟩ := r2 a (by simp [hinit_eq, hx0, pickShorter, hle])
              exact ⟨L, by simpa [hinit_eq] using hL, by omega⟩
            · simpa [hinit_eq] using r2 L₀ (by simp [hinit_eq, hx0, pickShorter, hle])
        · exact r3 x hx' L₀ hx0
  constructor
  · simp only [findShortestLongHole, charge_time, seqM_time]
    rw [htup_len] at hfold_time
    have hpow : Fintype.card V ^ t ≤ (Fintype.card V + 1) ^ t :=
      Nat.pow_le_pow_left (Nat.le_succ _) t
    have hpow1 : 1 ≤ (Fintype.card V + 1) ^ t := Nat.one_le_pow t _ (Nat.succ_pos _)
    have hmul := Nat.mul_le_mul_right
      (2 * t ^ 2 + 6 * Fintype.card V + 2 * G.edgeFinset.card + 14 + t + 1) hpow
    have hbig : (Fintype.card V + 1) ^ t *
          (2 * t ^ 2 + 6 * Fintype.card V + 2 * G.edgeFinset.card + 14 + t + 1) ≤
        (2 * t ^ 2 + t + 21) * (Fintype.card V + 1) ^ t *
          (Fintype.card V + G.edgeFinset.card + 1) := by
      have h1 : 2 * t ^ 2 + 6 * Fintype.card V + 2 * G.edgeFinset.card + 14 + t + 1 ≤
          (2 * t ^ 2 + t + 21) * (Fintype.card V + G.edgeFinset.card + 1) := by nlinarith
      calc
        _ ≤ (Fintype.card V + 1) ^ t *
              ((2 * t ^ 2 + t + 21) * (Fintype.card V + G.edgeFinset.card + 1)) :=
            Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    nlinarith
  · have hf := hfold_spec (timedTuples rep.verts t).ret none (fun τ hτ ↦ (hcand_spec τ hτ).2)
      (fun _ h ↦ by cases h)
    obtain ⟨hf1, -, hf3⟩ := hf
    have hret : (findShortestLongHole rep t).ret =
        (timedTuples rep.verts t).ret.foldl
          (fun acc τ ↦ pickShorter acc (candidateFromTuple rep t τ).ret) none := by
      simp [findShortestLongHole, timedFoldl_ret]
    rw [hret]
    cases hres : (timedTuples rep.verts t).ret.foldl
        (fun acc τ ↦ pickShorter acc (candidateFromTuple rep t τ).ret) none with
    | none =>
      dsimp only
      rw [hasLongHole_iff]
      rintro ⟨H, hH⟩
      obtain ⟨τ, hτ, L₀, hL₀, _⟩ := hcomplete H hH
      obtain ⟨L, hL, _⟩ := hf3 τ hτ L₀ hL₀
      rw [hres] at hL
      cases hL
    | some L =>
      dsimp only
      rw [isShortestLongHole_iff]
      refine ⟨hf1 L hres, fun H hH ↦ ?_⟩
      obtain ⟨τ, hτ, L₀, hL₀, hL₀le⟩ := hcomplete H hH
      obtain ⟨L', hL', hL'le⟩ := hf3 τ hτ L₀ hL₀
      rw [hres] at hL'
      cases hL'
      exact hL'le.trans hL₀le

end FindHole

end Papers.arxiv_2602_18317

end
