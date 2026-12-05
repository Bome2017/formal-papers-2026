module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Nhat-Minh Nguyen,
   Mélissa Setbel, Sébastien Tixeuil, Yukiko Yamauchi, "The Price of Universal Temporal
   Reachability", arXiv:2603.15176, https://arxiv.org/abs/2603.15176. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TemporalGossip
public import Papers.arxiv_2603_15176.Defs
public import Papers.arxiv_2603_15176.GossipReduction

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# The `2 n - 4` Gossip Lower Bound for Temporally Connected Graphs

This module completes the unconditional proof under standard Lean axioms of the classical
telephone / gossip lower bound (Tijdeman 1971; Baker–Shostak 1972; Hajnal–Milner–Szemerédi 1972;
Bumby 1981, cited as `[Bumby1981Telephones]` at `main.tex:563`): every temporally connected
temporal graph on `n ≥ 4` vertices has at least `2 n - 4` edge-time labels
(`∑_{e ∈ E} |λ(e)| ≥ 2 n - 4`).

## Main results

- `Papers.«arxiv-2603.15176».gossip_lower_bound`: any complete gossip call sequence on `n ≥ 4`
  participants has length at least `2 n - 4`.
- `Papers.«arxiv-2603.15176».two_mul_card_sub_four_le_totalLabels`: any temporally connected
  temporal graph on `n ≥ 4` vertices has `2 n - 4 ≤ G.totalLabels`.
-/

public section

namespace Papers.arxiv_2603_15176

open Finset SimpleGraph

/-! ### Degree-`≤ 1` Case and NOHO `FF`/`LL`/`MM` Decomposition with Time-Reversal Duality -/

section NohoDecomposition

variable {V : Type*}

private lemma card_sym2_toFinset_le_two [DecidableEq V] (e : Sym2 V) : e.toFinset.card ≤ 2 := by
  induction e using Sym2.ind with
  | _ a b => rw [Sym2.toFinset_mk_eq]; exact Finset.card_le_two

private lemma getElem_congr_fin {α : Type*} (l : List α) {i j : Fin l.length} (h : i = j) :
    l[(i : ℕ)] = l[(j : ℕ)] :=
  congrArg (fun k : Fin l.length ↦ l[(k : ℕ)]) h

/-- Every vertex in a complete gossip scheme on `n ≥ 2` vertices participates in at least one
call. -/
private lemma exists_call_mem [Fintype V] (hn : 2 ≤ Fintype.card V)
    (calls : List (Sym2 V)) (hcomp : ∀ u v : V, SimpleGraph.HasTemporalWalk calls u v) (v : V) :
    ∃ i : Fin calls.length, v ∈ calls[(i : ℕ)] := by
  obtain ⟨u, huv⟩ : ∃ u : V, u ≠ v := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    by_cases h : a = v
    · exact ⟨b, by rwa [← h, ne_comm]⟩
    · exact ⟨a, h⟩
  obtain ⟨k, w, t, hw0, hwk, _, hcall⟩ := (SimpleGraph.hasTemporalWalk_iff calls u v).mp (hcomp u v)
  cases k with
  | zero => exact absurd (hw0.symm.trans hwk) huv
  | succ k' =>
    refine ⟨t (Fin.last k'), ?_⟩
    have hc := hcall (Fin.last k')
    simp only [Fin.getElem_fin] at hc
    rw [hc]
    have hlast : (Fin.last k').succ = Fin.last (k' + 1) := rfl
    rw [hlast, hwk]
    simp

/-- If `u` does not appear in any call after `i`, then `u`'s gossip set is already frozen after
`calls.take (i + 1)`. -/
private lemma gossipState_take_eq_of_last [DecidableEq V] (calls : List (Sym2 V))
    (i : Fin calls.length) (u : V)
    (hlast : ∀ j : Fin calls.length, u ∈ calls[(j : ℕ)] → j ≤ i) :
    SimpleGraph.gossipState (calls.take ((i : ℕ) + 1)) u = SimpleGraph.gossipState calls u := by
  have hsplit : calls = calls.take ((i : ℕ) + 1) ++ calls.drop ((i : ℕ) + 1) :=
    (List.take_append_drop ((i : ℕ) + 1) calls).symm
  conv_rhs => rw [hsplit]
  have hnot : ∀ e ∈ calls.drop ((i : ℕ) + 1), u ∉ e := by
    intro e he hmem
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem he
    rw [List.getElem_drop] at hget
    have hlt : (i : ℕ) + 1 + idx < calls.length := by rw [List.length_drop] at hidx; omega
    have hle := hlast ⟨(i : ℕ) + 1 + idx, hlt⟩ (hget.symm ▸ hmem)
    simp only [Fin.le_def] at hle
    omega
  generalize calls.drop ((i : ℕ) + 1) = rem at hnot
  clear * - hnot
  induction rem using List.reverseRecOn with
  | nil => simp
  | append_singleton rs e ih =>
    rw [← List.append_assoc, SimpleGraph.gossipState_concat,
      SimpleGraph.gossipStep_of_not_mem _ (hnot e (List.mem_append_right _ List.mem_cons_self))]
    exact ih fun z hz ↦ hnot z (List.mem_append_left _ hz)

/-- If `u` does not appear in any call before `i`, then `u` only knows `{u}` before `i`. -/
private lemma gossipState_take_eq_singleton_of_first [DecidableEq V] (calls : List (Sym2 V))
    (i : Fin calls.length) (u : V)
    (hfirst : ∀ j : Fin calls.length, u ∈ calls[(j : ℕ)] → i ≤ j) :
    SimpleGraph.gossipState (calls.take (i : ℕ)) u = {u} := by
  have hnot : ∀ e ∈ calls.take (i : ℕ), u ∉ e := by
    intro e he hmem
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem he
    rw [List.getElem_take] at hget
    have hlt : idx < (i : ℕ) := by
      rw [List.length_take] at hidx; exact lt_of_lt_of_le hidx (Nat.min_le_left _ _)
    have hge := hfirst ⟨idx, lt_trans hlt i.isLt⟩ (hget.symm ▸ hmem)
    simp only [Fin.le_def] at hge
    omega
  generalize calls.take (i : ℕ) = pre at hnot
  clear * - hnot
  induction pre using List.reverseRecOn with
  | nil => exact SimpleGraph.gossipState_nil u
  | append_singleton rs e ih =>
    rw [SimpleGraph.gossipState_concat,
      SimpleGraph.gossipStep_of_not_mem _ (hnot e (List.mem_append_right _ List.mem_cons_self))]
    exact ih fun z hz ↦ hnot z (List.mem_append_left _ hz)

/-- Index reversal equivalence `Fin calls.length ≃ Fin calls.reverse.length`. -/
private def revIdxEquiv (calls : List (Sym2 V)) :
    Fin calls.length ≃ Fin calls.reverse.length where
  toFun i := ⟨calls.length - 1 - (i : ℕ), by rw [List.length_reverse]; omega⟩
  invFun j := ⟨calls.length - 1 - (j : ℕ), by
    have := j.isLt.trans_eq List.length_reverse; omega⟩
  left_inv i := Fin.ext (by dsimp only; have := i.isLt; omega)
  right_inv j := Fin.ext (by
    dsimp only; have := j.isLt.trans_eq List.length_reverse; omega)

private lemma getElem_reverse_revIdx (calls : List (Sym2 V)) (i : Fin calls.length) :
    calls.reverse[(revIdxEquiv calls i : ℕ)] = calls[(i : ℕ)] := by
  simp only [revIdxEquiv, Equiv.coe_fn_mk, List.getElem_reverse]
  have hsub : calls.length - 1 - (calls.length - 1 - (i : ℕ)) = (i : ℕ) := by
    have := i.isLt; omega
  congr 1

private lemma getElem_reverse_revIdx_symm (calls : List (Sym2 V)) (j : Fin calls.reverse.length) :
    calls[((revIdxEquiv calls).symm j : ℕ)] = calls.reverse[(j : ℕ)] := by
  rw [← getElem_reverse_revIdx, getElem_congr_fin _ ((revIdxEquiv calls).apply_symm_apply j)]

/-- If some vertex `v` touches at most `1` call in a complete gossip scheme on `n ≥ 4` vertices,
then `calls.length ≥ 2 * n - 3`. -/
private lemma two_mul_sub_three_le_of_deg_le_one [Fintype V]
    (hn : 4 ≤ Fintype.card V) (calls : List (Sym2 V))
    (hnd : ∀ e ∈ calls, ¬ e.IsDiag)
    (hcomp : ∀ u v : V, SimpleGraph.HasTemporalWalk calls u v)
    (v : V) (hdeg : ∀ i j : Fin calls.length, v ∈ calls[(i : ℕ)] → v ∈ calls[(j : ℕ)] → i = j) :
    2 * Fintype.card V - 3 ≤ calls.length := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_call_mem (by omega) calls hcomp v
  generalize he0 : calls[(i₀ : ℕ)] = e₀ at hi₀
  induction e₀ using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by
      have hm := hnd s(x, y) (he0 ▸ List.getElem_mem _)
      simpa [Sym2.mk_isDiag_iff] using hm
    rw [Sym2.mem_iff] at hi₀
    let u : V := if v = x then y else x
    have huv : u ≠ v := by
      dsimp only [u]; rcases hi₀ with rfl | rfl <;> simp [hxy, hxy.symm]
    have he0_eq : calls[(i₀ : ℕ)] = s(v, u) := by
      rw [he0]; dsimp only [u]; rcases hi₀ with rfl | rfl
      · simp
      · simp [hxy.symm, Sym2.eq_swap]
    have hpre_bound : ∀ (cs : List (Sym2 V)) (idx : Fin cs.length),
        (∀ a b, SimpleGraph.HasTemporalWalk cs a b) →
        (∀ j : Fin cs.length, v ∈ cs[(j : ℕ)] → j = idx) →
        cs[(idx : ℕ)] = s(v, u) →
        Fintype.card V - 2 ≤ (idx : ℕ) := by
      intro cs idx hcs huniq_cs hcs_idx
      have hreach : ∀ w : V, ∃ a ∈ ({u, v} : Finset V), CallReach (cs.take (idx : ℕ)) w a := by
        intro w
        by_cases hwv : w = v
        · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v),
            hwv ▸ callReach_refl _ _⟩
        · obtain ⟨k, wk, tk, hwk0, hwkL, hstk, hck⟩ :=
            (SimpleGraph.hasTemporalWalk_iff cs w v).mp (hcs w v)
          cases k with
          | zero => exact absurd (hwk0.symm.trans hwkL) hwv
          | succ k' =>
            have hck_last := hck (Fin.last k')
            simp only [Fin.getElem_fin] at hck_last
            have hlast_v : v ∈ cs[(tk (Fin.last k') : ℕ)] := by
              rw [hck_last]
              simp [show (Fin.last k').succ = Fin.last (k' + 1) from rfl, hwkL]
            have htk_eq : tk (Fin.last k') = idx := huniq_cs _ hlast_v
            have hprev_u : wk (Fin.last k').castSucc = u := by
              have hget_eq : cs[(tk (Fin.last k') : ℕ)] = cs[(idx : ℕ)] :=
                congrArg (fun j : Fin cs.length ↦ cs[(j : ℕ)]) htk_eq
              rw [hget_eq, hcs_idx] at hck_last
              have hlast : (Fin.last k').succ = Fin.last (k' + 1) := rfl
              rw [hlast, hwkL, Sym2.eq_iff] at hck_last
              rcases hck_last with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact absurd h2 huv
              · exact h2.symm
            have hw_reach : SimpleGraph.HasTemporalWalk (cs.take (idx : ℕ)) w u := by
              refine (SimpleGraph.hasTemporalWalk_iff _ w u).mpr
                ⟨k', fun r ↦ wk r.castSucc,
                  fun r ↦ ⟨(tk r.castSucc : ℕ), by
                    have hlt : tk r.castSucc < tk (Fin.last k') := hstk (Fin.castSucc_lt_last r)
                    rw [htk_eq] at hlt
                    rw [List.length_take]
                    exact lt_min hlt (tk r.castSucc).isLt⟩,
                  hwk0, hprev_u, fun a b hab ↦ hstk hab, fun r ↦ ?_⟩
              simp only [Fin.getElem_fin, List.getElem_take]
              have h1 : r.castSucc.succ = r.succ.castSucc := Fin.ext rfl
              rw [← h1]
              simpa only [Fin.getElem_fin] using hck r.castSucc
            exact ⟨u, Finset.mem_insert_self u {v},
              callReach_of_mem_gossipState
                ((SimpleGraph.mem_gossipState_iff_hasTemporalWalk _ w u).mpr hw_reach)⟩
      have h1 := card_le_card_add_length_of_callReach (cs.take (idx : ℕ)) {u, v} hreach
      have h2 : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
      have h3 : (cs.take (idx : ℕ)).length ≤ (idx : ℕ) := List.length_take_le _ _
      omega
    have hpre : Fintype.card V - 2 ≤ (i₀ : ℕ) :=
      hpre_bound calls i₀ hcomp (fun j hj ↦ hdeg j i₀ hj (he0_eq ▸ by simp)) he0_eq
    let rev := revIdxEquiv calls
    have hrev_idx : calls.reverse[(rev i₀ : ℕ)] = s(v, u) := by
      rw [getElem_reverse_revIdx, he0_eq]
    have hrev_uniq : ∀ j : Fin calls.reverse.length, v ∈ calls.reverse[(j : ℕ)] → j = rev i₀ := by
      intro j hj
      have hj' : v ∈ calls[(rev.symm j : ℕ)] := by
        rw [getElem_reverse_revIdx_symm]; exact hj
      have heq := hdeg (rev.symm j) i₀ hj' (he0_eq ▸ by simp)
      exact (rev.symm_apply_eq).mp heq
    have hsuf := hpre_bound calls.reverse (rev i₀)
      (fun a b ↦ (SimpleGraph.hasTemporalWalk_reverse_iff calls a b).mpr (hcomp b a))
      hrev_uniq hrev_idx
    have hrev_val : (rev i₀ : ℕ) = calls.length - 1 - (i₀ : ℕ) := rfl
    have := i₀.isLt
    omega

/-- In a NOHO complete non-diagonal gossip scheme, if `i` is the last call of endpoint `u`, then
`i` is also the last call of the other endpoint `v` (zero `LM`/`FL` calls). -/
private lemma noho_last_call_symm (calls : List (Sym2 V))
    (hnd : ∀ e ∈ calls, ¬ e.IsDiag)
    (hcomp : ∀ u v : V, SimpleGraph.HasTemporalWalk calls u v)
    (hnoho : IsNOHO calls)
    {i : Fin calls.length} {u v : V} (huv : calls[(i : ℕ)] = s(u, v))
    (hlast_u : ∀ j : Fin calls.length, u ∈ calls[(j : ℕ)] → j ≤ i) :
    ∀ j : Fin calls.length, v ∈ calls[(j : ℕ)] → j ≤ i := by
  classical
  intro j hj
  by_contra hgt
  have hij : i < j := not_le.mp hgt
  have hu_all : ∀ w : V, w ∈ SimpleGraph.gossipState (calls.take ((i : ℕ) + 1)) u := fun w ↦ by
    rw [gossipState_take_eq_of_last calls i u hlast_u,
      SimpleGraph.mem_gossipState_iff_hasTemporalWalk]
    exact hcomp w u
  have hv_all : ∀ w : V, w ∈ SimpleGraph.gossipState (calls.take ((i : ℕ) + 1)) v := fun w ↦ by
    have h1 := hu_all w
    rw [List.take_succ_eq_append_getElem i.isLt, SimpleGraph.gossipState_concat, huv,
      SimpleGraph.gossipStep_mk_left] at h1
    rw [List.take_succ_eq_append_getElem i.isLt, SimpleGraph.gossipState_concat, huv,
      SimpleGraph.gossipStep_mk_right]
    exact h1
  generalize hej : calls[(j : ℕ)] = ej at hj
  induction ej using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by
      have hm := hnd s(a, b) (hej ▸ List.getElem_mem _)
      simpa [Sym2.mk_isDiag_iff] using hm
    rw [Sym2.mem_iff] at hj
    let z : V := if v = a then b else a
    have hzv : z ≠ v := by
      dsimp only [z]; rcases hj with rfl | rfl <;> simp [hab, hab.symm]
    have hej_eq : calls[(j : ℕ)] = s(v, z) := by
      rw [hej]; dsimp only [z]; rcases hj with rfl | rfl
      · simp
      · simp [hab.symm, Sym2.eq_swap]
    have hw_zv : WalkRange calls 0 ((i : ℕ) + 1) z v :=
      WalkRange.of_hasTemporalWalk_take
        ((SimpleGraph.mem_gossipState_iff_hasTemporalWalk _ z v).mp (hv_all z))
    have hw_vz : WalkRange calls ((i : ℕ) + 1) calls.length v z :=
      .single j (Nat.succ_le_of_lt hij) j.isLt hej_eq
    exact hnoho z (hasClosedWalk_of_walkRange_ne hzv.symm (Nat.succ_le_of_lt i.isLt) hw_zv hw_vz)

/-- Forward-direction (`FF`/`LL`/`MM`, `R`, `R₀`, `A`) package for a NOHO complete non-diagonal
gossip scheme in which every vertex participates in at least `2` calls. Applying this once to
`calls` and once to `calls.reverse` yields the symmetric `S`, `S₀`, `B` bounds for free. -/
private lemma noho_forward_package [Fintype V] [DecidableEq V]
    (calls : List (Sym2 V)) (hnd : ∀ e ∈ calls, ¬ e.IsDiag)
    (hcomp : ∀ u v : V, SimpleGraph.HasTemporalWalk calls u v)
    (hnoho : IsNOHO calls)
    (hdeg2 : ∀ v : V,
      2 ≤ (Finset.univ.filter (fun i : Fin calls.length ↦ v ∈ calls[(i : ℕ)])).card) :
    ∃ (firstIdx lastIdx : V → Fin calls.length)
      (FF LL MM : Finset (Fin calls.length))
      (R R₀ : V → Finset V) (A : V → Finset (Fin calls.length)),
      (∀ v, v ∈ calls[(firstIdx v : ℕ)]) ∧
      (∀ v, v ∈ calls[(lastIdx v : ℕ)]) ∧
      (∀ {v : V} {i : Fin calls.length}, v ∈ calls[(i : ℕ)] → firstIdx v ≤ i) ∧
      (∀ {v : V} {i : Fin calls.length}, v ∈ calls[(i : ℕ)] → i ≤ lastIdx v) ∧
      (∀ v, firstIdx v < lastIdx v) ∧
      (FF = Finset.univ.image firstIdx) ∧
      (LL = Finset.univ.image lastIdx) ∧
      (MM = Finset.univ \ (FF ∪ LL)) ∧
      Disjoint FF LL ∧
      2 * FF.card = Fintype.card V ∧
      2 * LL.card = Fintype.card V ∧
      (∀ x, R x = Finset.univ.filter
        (fun u ↦ x ∈ SimpleGraph.gossipState (calls.take (lastIdx u : ℕ)) u)) ∧
      (∀ x, R₀ x = (calls[(firstIdx x : ℕ)]).toFinset ∪
        (MM.filter (fun i : Fin calls.length ↦ x ∈ calls[(i : ℕ)])).biUnion
          (fun i ↦ (calls[(i : ℕ)]).toFinset)) ∧
      (∀ x, A x = MM.filter (fun i : Fin calls.length ↦ x ∉ calls[(i : ℕ)] ∧
        ∃ a : V, a ∈ calls[(i : ℕ)] ∧ x ∈ SimpleGraph.gossipState (calls.take (i : ℕ)) a)) ∧
      (∀ x, Fintype.card V ≤ 2 * (R x).card) ∧
      (∀ x, (R x).card ≤ (R₀ x).card + (A x).card) ∧
      (∀ x {i : Fin calls.length}, i ∈ A x → ∀ u, u ∈ calls[(i : ℕ)] → u ∈ R x) ∧
      (∀ x, x ∈ R x) ∧
      (∀ x {i : Fin calls.length} {w : V}, i ∈ MM → calls[(i : ℕ)] = s(x, w) → w ∈ R x) := by
  classical
  let inc (v : V) : Finset (Fin calls.length) :=
    Finset.univ.filter (fun i : Fin calls.length ↦ v ∈ calls[(i : ℕ)])
  have hinc_card : ∀ v : V, 2 ≤ (inc v).card := fun v ↦ hdeg2 v
  have hinc_ne : ∀ v : V, (inc v).Nonempty := fun v ↦
    Finset.card_pos.mp (by have := hinc_card v; omega)
  let firstIdx (v : V) : Fin calls.length := (inc v).min' (hinc_ne v)
  let lastIdx (v : V) : Fin calls.length := (inc v).max' (hinc_ne v)
  have hfirst_mem : ∀ v, v ∈ calls[(firstIdx v : ℕ)] := fun v ↦
    (Finset.mem_filter.mp (Finset.min'_mem (inc v) (hinc_ne v))).2
  have hlast_mem : ∀ v, v ∈ calls[(lastIdx v : ℕ)] := fun v ↦
    (Finset.mem_filter.mp (Finset.max'_mem (inc v) (hinc_ne v))).2
  have hfirst_le : ∀ {v : V} {i : Fin calls.length}, v ∈ calls[(i : ℕ)] → firstIdx v ≤ i := fun hi ↦
    Finset.min'_le (inc _) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hle_last : ∀ {v : V} {i : Fin calls.length}, v ∈ calls[(i : ℕ)] → i ≤ lastIdx v := fun hi ↦
    Finset.le_max' (inc _) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hfirst_lt_last : ∀ v, firstIdx v < lastIdx v := fun v ↦ by
    have hne : firstIdx v ≠ lastIdx v := by
      intro heq
      have hsub : inc v ⊆ {firstIdx v} := fun i hi ↦ by
        rw [Finset.mem_singleton]
        exact le_antisymm (heq ▸ Finset.le_max' (inc v) i hi) (Finset.min'_le (inc v) i hi)
      have h1 := Finset.card_le_card hsub
      have h2 := hinc_card v
      simp at h1
      omega
    exact lt_of_le_of_ne (hfirst_le (hlast_mem v)) hne
  have hlast_symm : ∀ {i : Fin calls.length} {u v : V},
      calls[(i : ℕ)] = s(u, v) → lastIdx u = i → lastIdx v = i := by
    intro i u v huv hlu
    have hle := noho_last_call_symm calls hnd hcomp hnoho huv (fun j hj ↦ hlu ▸ hle_last hj)
    exact le_antisymm (hle (lastIdx v) (hlast_mem v)) (hle_last (huv ▸ by simp))
  have hfirst_symm : ∀ {i : Fin calls.length} {u v : V},
      calls[(i : ℕ)] = s(u, v) → firstIdx u = i → firstIdx v = i := by
    intro i u v huv hfu
    let rev := revIdxEquiv calls
    have hrev_nd : ∀ e ∈ calls.reverse, ¬ e.IsDiag := fun e he ↦ hnd e (List.mem_reverse.mp he)
    have hrev_comp : ∀ a b, SimpleGraph.HasTemporalWalk calls.reverse a b := fun a b ↦
      (SimpleGraph.hasTemporalWalk_reverse_iff calls a b).mpr (hcomp b a)
    have hrev_noho : IsNOHO calls.reverse := (isNOHO_reverse_iff calls).mpr hnoho
    have hirev : calls.reverse[(rev i : ℕ)] = s(u, v) := by
      rw [getElem_reverse_revIdx, huv]
    have hlast_rev_u : ∀ j : Fin calls.reverse.length, u ∈ calls.reverse[(j : ℕ)] → j ≤ rev i := by
      intro j hj
      have hj' : u ∈ calls[(rev.symm j : ℕ)] := by
        rw [getElem_reverse_revIdx_symm]; exact hj
      have hge := hfirst_le hj'
      rw [hfu] at hge
      have h1 : (i : ℕ) ≤ calls.length - 1 - (j : ℕ) := hge
      change (j : ℕ) ≤ calls.length - 1 - (i : ℕ)
      have := j.isLt.trans_eq List.length_reverse
      have := i.isLt
      omega
    have hrev_v := noho_last_call_symm calls.reverse hrev_nd hrev_comp hrev_noho hirev hlast_rev_u
    have hge_v : ∀ j : Fin calls.length, v ∈ calls[(j : ℕ)] → i ≤ j := by
      intro j hj
      have hle := hrev_v (rev j) (by rw [getElem_reverse_revIdx]; exact hj)
      have h1 : calls.length - 1 - (j : ℕ) ≤ calls.length - 1 - (i : ℕ) := hle
      change (i : ℕ) ≤ (j : ℕ)
      have := i.isLt; have := j.isLt
      omega
    exact le_antisymm (hfirst_le (huv ▸ by simp)) (hge_v (firstIdx v) (hfirst_mem v))
  let FF : Finset (Fin calls.length) := Finset.univ.image firstIdx
  let LL : Finset (Fin calls.length) := Finset.univ.image lastIdx
  let MM : Finset (Fin calls.length) := Finset.univ \ (FF ∪ LL)
  have hdisj_FL : Disjoint FF LL := by
    rw [Finset.disjoint_left]
    intro i hiF hiL
    rw [Finset.mem_image] at hiF hiL
    rcases hiF with ⟨u, _, rfl⟩
    rcases hiL with ⟨v, _, hv⟩
    have hmv : v ∈ calls[(firstIdx u : ℕ)] := by
      rw [getElem_congr_fin calls hv.symm]; exact hlast_mem v
    have hmu : u ∈ calls[(firstIdx u : ℕ)] := hfirst_mem u
    generalize he : calls[(firstIdx u : ℕ)] = e at hmu hmv
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mem_iff] at hmu hmv
      rcases hmu with rfl | rfl <;> rcases hmv with rfl | rfl
      · exact ne_of_lt (hfirst_lt_last _) hv.symm
      · exact ne_of_lt (hfirst_lt_last _) ((hfirst_symm he rfl).trans hv.symm)
      · exact ne_of_lt (hfirst_lt_last _) ((hfirst_symm (he.trans Sym2.eq_swap) rfl).trans hv.symm)
      · exact ne_of_lt (hfirst_lt_last _) hv.symm
  have hpair_card : ∀ (f : V → Fin calls.length),
      (∀ v, v ∈ calls[(f v : ℕ)]) →
      (∀ {i : Fin calls.length} {u v : V}, calls[(i : ℕ)] = s(u, v) → f u = i → f v = i) →
      2 * (Finset.univ.image f).card = Fintype.card V := by
    intro f hf_mem hf_symm
    have hfib : ∀ i ∈ Finset.univ.image f, (Finset.univ.filter (fun v : V ↦ f v = i)).card = 2 := by
      intro i hi
      rw [Finset.mem_image] at hi
      rcases hi with ⟨u, _, rfl⟩
      have hmu := hf_mem u
      generalize he : calls[(f u : ℕ)] = e at hmu
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by
          have hm := hnd s(a, b) (he ▸ List.getElem_mem _)
          simpa [Sym2.mk_isDiag_iff] using hm
        have hfa : f a = f u := by
          rw [Sym2.mem_iff] at hmu
          rcases hmu with rfl | rfl
          · rfl
          · exact hf_symm (he.trans Sym2.eq_swap) rfl
        have hfb : f b = f u := hf_symm he hfa
        have hset : Finset.univ.filter (fun v : V ↦ f v = f u) = {a, b} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hfv
            have hmv : v ∈ s(a, b) := by
              rw [← he, getElem_congr_fin calls hfv.symm]; exact hf_mem v
            exact Sym2.mem_iff.mp hmv
          · rintro (rfl | rfl) <;> assumption
        rw [hset, Finset.card_pair hab]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := Finset.univ.image f) (fun v _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ v))
    rw [Finset.card_univ, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      mul_comm] at hsum
    exact hsum.symm
  have hFF_card : 2 * FF.card = Fintype.card V := hpair_card firstIdx hfirst_mem hfirst_symm
  have hLL_card : 2 * LL.card = Fintype.card V := hpair_card lastIdx hlast_mem hlast_symm
  have hMM_strict : ∀ {i : Fin calls.length}, i ∈ MM →
      ∀ u : V, u ∈ calls[(i : ℕ)] → firstIdx u < i ∧ i < lastIdx u := by
    intro i hi u hu
    simp only [MM, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hi
    have hneF : firstIdx u ≠ i := fun h ↦ hi.1 (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, h⟩)
    have hneL : lastIdx u ≠ i := fun h ↦ hi.2 (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, h⟩)
    exact ⟨lt_of_le_of_ne (hfirst_le hu) hneF, lt_of_le_of_ne (hle_last hu) hneL.symm⟩
  let R (x : V) : Finset V :=
    Finset.univ.filter (fun u : V ↦ x ∈ SimpleGraph.gossipState (calls.take (lastIdx u : ℕ)) u)
  let R₀ (x : V) : Finset V :=
    (calls[(firstIdx x : ℕ)]).toFinset ∪
      (MM.filter (fun i : Fin calls.length ↦ x ∈ calls[(i : ℕ)])).biUnion
        (fun i ↦ (calls[(i : ℕ)]).toFinset)
  let A (x : V) : Finset (Fin calls.length) :=
    MM.filter (fun i : Fin calls.length ↦ x ∉ calls[(i : ℕ)] ∧
      ∃ a : V, a ∈ calls[(i : ℕ)] ∧ x ∈ SimpleGraph.gossipState (calls.take (i : ℕ)) a)
  have hR_ge : ∀ x : V, Fintype.card V ≤ 2 * (R x).card := by
    intro x
    have hsub : LL ⊆ (R x).image lastIdx := by
      intro i hi
      rw [Finset.mem_image] at hi
      rcases hi with ⟨u, _, rfl⟩
      have hmu := hlast_mem u
      generalize he : calls[(lastIdx u : ℕ)] = e at hmu
      induction e using Sym2.ind with
      | _ a b =>
        have hla : lastIdx a = lastIdx u := by
          rw [Sym2.mem_iff] at hmu
          rcases hmu with rfl | rfl
          · rfl
          · exact hlast_symm (he.trans Sym2.eq_swap) rfl
        have hlb : lastIdx b = lastIdx u := hlast_symm he hla
        have ha_after : x ∈ SimpleGraph.gossipState (calls.take ((lastIdx u : ℕ) + 1)) a := by
          rw [gossipState_take_eq_of_last calls (lastIdx u) a (fun j hj ↦ hla ▸ hle_last hj),
            SimpleGraph.mem_gossipState_iff_hasTemporalWalk]
          exact hcomp x a
        rw [List.take_succ_eq_append_getElem (lastIdx u).isLt, SimpleGraph.gossipState_concat,
          he, SimpleGraph.gossipStep_mk_left, Finset.mem_union] at ha_after
        rcases ha_after with ha | hb
        · exact Finset.mem_image.mpr
            ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hla.symm ▸ ha⟩, hla⟩
        · exact Finset.mem_image.mpr
            ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlb.symm ▸ hb⟩, hlb⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  have hR_le : ∀ x : V, (R x).card ≤ (R₀ x).card + (A x).card := by
    intro x
    suffices hdiff : (R x \ R₀ x).card ≤ (A x).card by
      have := Finset.card_sdiff_add_card_inter (R x) (R₀ x)
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := R x) (s₂ := R₀ x))
      omega
    have hex_i : ∀ u ∈ R x \ R₀ x, ∃ i : Fin calls.length,
        i ∈ A x ∧ u ∈ calls[(i : ℕ)] ∧
        x ∉ SimpleGraph.gossipState (calls.take (i : ℕ)) u ∧
        x ∈ SimpleGraph.gossipState (calls.take ((i : ℕ) + 1)) u := by
      intro u hu
      rw [Finset.mem_sdiff] at hu
      rcases hu with ⟨huR, hu0⟩
      rw [Finset.mem_filter] at huR
      have hu_ne_x : u ≠ x := fun h ↦ by
        subst h
        exact hu0 (Finset.mem_union_left _ (Sym2.mem_toFinset.mpr (hfirst_mem u)))
      have hex_m : ∃ m : ℕ, m < (lastIdx u : ℕ) ∧
          x ∈ SimpleGraph.gossipState (calls.take (m + 1)) u := by
        have hex0 : ∃ m : ℕ, m ≤ (lastIdx u : ℕ) ∧
            x ∈ SimpleGraph.gossipState (calls.take m) u := ⟨lastIdx u, le_rfl, huR.2⟩
        set m0 := Nat.find hex0 with hm0_def
        have hm0 : m0 ≤ (lastIdx u : ℕ) ∧ x ∈ SimpleGraph.gossipState (calls.take m0) u := by
          rw [hm0_def]; exact Nat.find_spec hex0
        have hm0_pos : 0 < m0 := by
          by_contra h0
          have h0' : m0 = 0 := by omega
          have hm := hm0.2
          rw [h0', List.take_zero, SimpleGraph.gossipState_nil, Finset.mem_singleton] at hm
          exact hu_ne_x hm.symm
        exact ⟨m0 - 1, by omega, by simpa [show m0 - 1 + 1 = m0 by omega] using hm0.2⟩
      set i0 := Nat.find hex_m with hi0_def
      have hi0 : i0 < (lastIdx u : ℕ) ∧ x ∈ SimpleGraph.gossipState (calls.take (i0 + 1)) u := by
        rw [hi0_def]; exact Nat.find_spec hex_m
      let i : Fin calls.length := ⟨i0, lt_trans hi0.1 (lastIdx u).isLt⟩
      have hnot_pre : x ∉ SimpleGraph.gossipState (calls.take (i : ℕ)) u := by
        cases h0 : i0 with
        | zero =>
          simp only [i, h0, List.take_zero, SimpleGraph.gossipState_nil, Finset.mem_singleton]
          exact Ne.symm hu_ne_x
        | succ m' =>
          intro hm
          have hlt : m' < Nat.find hex_m := by rw [← hi0_def]; omega
          exact Nat.find_min hex_m hlt ⟨by omega, by simpa [i, h0] using hm⟩
      have hmem_u : u ∈ calls[(i : ℕ)] := by
        by_contra hnot
        have hm : x ∈ SimpleGraph.gossipState (calls.take ((i : ℕ) + 1)) u := hi0.2
        rw [List.take_succ_eq_append_getElem i.isLt, SimpleGraph.gossipState_concat,
          SimpleGraph.gossipStep_of_not_mem _ hnot] at hm
        exact hnot_pre hm
      have hi_not_L : i ∉ LL := by
        intro hL
        rw [Finset.mem_image] at hL
        rcases hL with ⟨v, _, hv⟩
        have hlu : lastIdx u = i := by
          have hmv : v ∈ calls[(i : ℕ)] := by
            rw [getElem_congr_fin calls hv.symm]; exact hlast_mem v
          generalize he : calls[(i : ℕ)] = e at hmem_u hmv
          induction e using Sym2.ind with
          | _ a b =>
            rw [Sym2.mem_iff] at hmem_u hmv
            rcases hmv with rfl | rfl <;> rcases hmem_u with rfl | rfl
            · exact hv
            · exact hlast_symm he hv
            · exact hlast_symm (he.trans Sym2.eq_swap) hv
            · exact hv
        have : (i : ℕ) < (lastIdx u : ℕ) := hi0.1
        rw [hlu] at this
        exact lt_irrefl _ this
      generalize he : calls[(i : ℕ)] = e at hmem_u
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by
          have hm := hnd s(a, b) (he ▸ List.getElem_mem _)
          simpa [Sym2.mk_isDiag_iff] using hm
        have hm_post : x ∈ SimpleGraph.gossipState (calls.take ((i : ℕ) + 1)) u := hi0.2
        rw [List.take_succ_eq_append_getElem i.isLt, SimpleGraph.gossipState_concat, he,
          SimpleGraph.gossipStep_mk] at hm_post
        rw [Sym2.mem_iff] at hmem_u
        let other : V := if u = a then b else a
        have hother_mem : other ∈ calls[(i : ℕ)] := by
          rw [he]; dsimp only [other]; rcases hmem_u with rfl | rfl <;> simp [hab.symm]
        have hother_knows : x ∈ SimpleGraph.gossipState (calls.take (i : ℕ)) other := by
          rcases hmem_u with rfl | rfl
          · simp only [true_or, ↓reduceIte, Finset.mem_union] at hm_post
            simpa [other] using hm_post.resolve_left hnot_pre
          · simp only [or_true, ↓reduceIte, Finset.mem_union] at hm_post
            simpa [other, hab.symm] using hm_post.resolve_right hnot_pre
        have hi_not_F : i ∉ FF := by
          intro hF
          rw [Finset.mem_image] at hF
          rcases hF with ⟨v, _, hv⟩
          have hfo : firstIdx other = i := by
            have hmv : v ∈ calls[(i : ℕ)] := by
              rw [getElem_congr_fin calls hv.symm]; exact hfirst_mem v
            rw [he, Sym2.mem_iff] at hmv hother_mem
            rcases hmv with rfl | rfl <;> rcases hother_mem with h1 | h1
            · rw [h1]; exact hv
            · rw [h1]; exact hfirst_symm he hv
            · rw [h1]; exact hfirst_symm (he.trans Sym2.eq_swap) hv
            · rw [h1]; exact hv
          have hsing := gossipState_take_eq_singleton_of_first calls i other
            (fun j hj ↦ hfo ▸ hfirst_le hj)
          rw [hsing, Finset.mem_singleton] at hother_knows
          have hfx : firstIdx x = i := by rw [hother_knows]; exact hfo
          have hu_in : u ∈ (calls[(firstIdx x : ℕ)]).toFinset := by
            rw [getElem_congr_fin calls hfx, Sym2.mem_toFinset, he, Sym2.mem_iff]; exact hmem_u
          exact hu0 (Finset.mem_union_left _ hu_in)
        have hi_MM : i ∈ MM := by
          simp only [MM, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
          exact ⟨hi_not_F, hi_not_L⟩
        have hx_not_i : x ∉ calls[(i : ℕ)] := fun hxin ↦ by
          have hu_in : u ∈ (MM.filter (fun j : Fin calls.length ↦ x ∈ calls[(j : ℕ)])).biUnion
              (fun j ↦ (calls[(j : ℕ)]).toFinset) :=
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hi_MM, hxin⟩,
              by rw [Sym2.mem_toFinset, he, Sym2.mem_iff]; exact hmem_u⟩
          exact hu0 (Finset.mem_union_right _ hu_in)
        exact ⟨i, Finset.mem_filter.mpr ⟨hi_MM, hx_not_i, other, hother_mem, hother_knows⟩,
          by rw [he, Sym2.mem_iff]; exact hmem_u, hnot_pre, hi0.2⟩
    by_cases hemp : R x \ R₀ x = ∅
    · simp [hemp]
    obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨i_wit, _⟩ := hex_i u0 hu0
    let f : V → Fin calls.length := fun u ↦
      if h : u ∈ R x \ R₀ x then Classical.choose (hex_i u h) else i_wit
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro u hu
      have hu' : u ∈ R x \ R₀ x := Finset.mem_coe.mp hu
      simp only [f, hu', ↓reduceDIte]
      exact Finset.mem_coe.mpr (Classical.choose_spec (hex_i u hu')).1
    · intro u₁ hu₁ u₂ hu₂ heq
      have hu₁' : u₁ ∈ R x \ R₀ x := Finset.mem_coe.mp hu₁
      have hu₂' : u₂ ∈ R x \ R₀ x := Finset.mem_coe.mp hu₂
      simp only [f, hu₁', hu₂', ↓reduceDIte] at heq
      have h1 := Classical.choose_spec (hex_i u₁ hu₁')
      have h2 := Classical.choose_spec (hex_i u₂ hu₂')
      rw [← heq] at h2
      by_contra hne
      let i := Classical.choose (hex_i u₁ hu₁')
      have hci : calls[(i : ℕ)] = s(u₁, u₂) := by
        have hm1 : u₁ ∈ calls[(i : ℕ)] := h1.2.1
        have hm2 : u₂ ∈ calls[(i : ℕ)] := h2.2.1
        generalize he : calls[(i : ℕ)] = e at hm1 hm2
        induction e using Sym2.ind with
        | _ a b =>
          rw [Sym2.mem_iff] at hm1 hm2
          rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
          · exact absurd rfl hne
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne
      have hm_post : x ∈ SimpleGraph.gossipState (calls.take ((i : ℕ) + 1)) u₁ := h1.2.2.2
      rw [List.take_succ_eq_append_getElem i.isLt, SimpleGraph.gossipState_concat, hci,
        SimpleGraph.gossipStep_mk_left, Finset.mem_union] at hm_post
      rcases hm_post with h | h
      · exact h1.2.2.1 h
      · exact h2.2.2.1 h
  have htake_mono : ∀ {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (u : V),
      SimpleGraph.gossipState (calls.take m₁) u ⊆ SimpleGraph.gossipState (calls.take m₂) u := by
    intro m₁ m₂ hle u
    have hsplit : calls.take m₂ = calls.take m₁ ++ (calls.take m₂).drop m₁ := by
      conv_lhs => rw [← List.take_append_drop m₁ (calls.take m₂)]
      rw [List.take_take, Nat.min_eq_left hle]
    rw [hsplit]
    exact SimpleGraph.gossipState_subset_append _ _ u
  have hA_verts : ∀ (x : V) {i : Fin calls.length}, i ∈ A x →
      ∀ u : V, u ∈ calls[(i : ℕ)] → u ∈ R x := by
    intro x i hi u hu
    simp only [A, Finset.mem_filter] at hi
    rcases hi with ⟨hiMM, _, a, ha_mem, ha_g⟩
    have hlt : i < lastIdx u := (hMM_strict hiMM u hu).2
    have hpost : x ∈ SimpleGraph.gossipState (calls.take ((i : ℕ) + 1)) u := by
      rw [List.take_succ_eq_append_getElem i.isLt, SimpleGraph.gossipState_concat]
      generalize he : calls[(i : ℕ)] = e at hu ha_mem
      induction e using Sym2.ind with
      | _ p q =>
        rw [SimpleGraph.gossipStep_mk]
        rw [Sym2.mem_iff] at hu ha_mem
        rcases hu with rfl | rfl <;> rcases ha_mem with rfl | rfl <;> simp [ha_g]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, htake_mono hlt u hpost⟩
  have hx_R : ∀ x, x ∈ R x := fun x ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, SimpleGraph.self_mem_gossipState _ x⟩
  have hw_R : ∀ (x : V) {i : Fin calls.length} {w : V},
      i ∈ MM → calls[(i : ℕ)] = s(x, w) → w ∈ R x := by
    intro x i w hiMM hpair
    have hlt : i < lastIdx w := (hMM_strict hiMM w (hpair ▸ by simp)).2
    have hpost : x ∈ SimpleGraph.gossipState (calls.take ((i : ℕ) + 1)) w := by
      rw [List.take_succ_eq_append_getElem i.isLt, SimpleGraph.gossipState_concat, hpair,
        SimpleGraph.gossipStep_mk_right, Finset.mem_union]
      exact Or.inl (SimpleGraph.self_mem_gossipState _ x)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, htake_mono hlt w hpost⟩
  exact ⟨firstIdx, lastIdx, FF, LL, MM, R, R₀, A,
    hfirst_mem, hlast_mem, hfirst_le, hle_last, hfirst_lt_last,
    rfl, rfl, rfl, hdisj_FL, hFF_card, hLL_card, (fun _ ↦ rfl), (fun _ ↦ rfl), (fun _ ↦ rfl),
    hR_ge, hR_le, hA_verts, hx_R, hw_R⟩

/-- **Core NOHO bound**: every NOHO non-diagonal complete gossip scheme on `n ≥ 4` vertices
has length `≥ 2 * n - 4`. -/
private lemma noho_gossip_lower_bound [Fintype V] (hn : 4 ≤ Fintype.card V)
    (calls : List (Sym2 V)) (hnd : ∀ e ∈ calls, ¬ e.IsDiag)
    (hcomp : ∀ u v : V, SimpleGraph.HasTemporalWalk calls u v) (hnoho : IsNOHO calls) :
    2 * Fintype.card V - 4 ≤ calls.length := by
  classical
  -- Step 1: If any vertex has degree ≤ 1, we already get `calls.length ≥ 2 * n - 3`.
  by_cases hdeg1 : ∃ v : V,
      (Finset.univ.filter (fun i : Fin calls.length ↦ v ∈ calls[(i : ℕ)])).card ≤ 1
  · rcases hdeg1 with ⟨v, hv⟩
    have huniq : ∀ i j : Fin calls.length, v ∈ calls[(i : ℕ)] → v ∈ calls[(j : ℕ)] → i = j := by
      intro i j hi hj
      by_contra hne
      have hsub : ({i, j} : Finset (Fin calls.length)) ⊆
          Finset.univ.filter (fun k : Fin calls.length ↦ v ∈ calls[(k : ℕ)]) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at h2
      omega
    have := two_mul_sub_three_le_of_deg_le_one hn calls hnd hcomp v huniq
    omega
  push Not at hdeg1
  have hdeg2 : ∀ v : V,
      2 ≤ (Finset.univ.filter (fun i : Fin calls.length ↦ v ∈ calls[(i : ℕ)])).card :=
    fun v ↦ hdeg1 v
  let rev := revIdxEquiv calls
  have hrev_nd : ∀ e ∈ calls.reverse, ¬ e.IsDiag := fun e he ↦ hnd e (List.mem_reverse.mp he)
  have hrev_comp : ∀ a b, SimpleGraph.HasTemporalWalk calls.reverse a b := fun a b ↦
    (SimpleGraph.hasTemporalWalk_reverse_iff calls a b).mpr (hcomp b a)
  have hrev_noho : IsNOHO calls.reverse := (isNOHO_reverse_iff calls).mpr hnoho
  have hrev_deg2 : ∀ v : V,
      2 ≤ (Finset.univ.filter
        (fun j : Fin calls.reverse.length ↦ v ∈ calls.reverse[(j : ℕ)])).card := by
    intro v
    have hcard :
        (Finset.univ.filter (fun j : Fin calls.reverse.length ↦ v ∈ calls.reverse[(j : ℕ)])).card =
        (Finset.univ.filter (fun i : Fin calls.length ↦ v ∈ calls[(i : ℕ)])).card := by
      refine (Finset.card_bij (fun i _ ↦ rev i) ?_ ?_ ?_).symm
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rwa [getElem_reverse_revIdx]
      · intro _ _ _ _ h; exact rev.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨rev.symm j, ?_, rev.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [getElem_reverse_revIdx_symm]; exact hj
    rw [hcard]
    exact hdeg2 v
  -- Obtain forward package on `calls` AND reverse package on `calls.reverse`.
  obtain ⟨firstIdx, lastIdx, FF, LL, MM, R, R₀, A,
    hfirst_mem, hlast_mem, hfirst_le, hle_last, _,
    hFF_def, hLL_def, hMM_def, hdisj_FL, hFF_card, hLL_card,
    _, hR0_def, hA_def, hR_ge, hR_le, hA_verts, hx_R, hw_R⟩ :=
    noho_forward_package calls hnd hcomp hnoho hdeg2
  obtain ⟨firstR, lastR, FFR, LLR, MMR, S, S₀, AR,
    hfirstR_mem, hlastR_mem, hfirstR_le, hle_lastR, _,
    hFFR_def, hLLR_def, hMMR_def, _, _, _,
    _, hS0_def, hAR_def, hS_ge, hS_le, hAR_verts, hx_S, hw_S⟩ :=
    noho_forward_package calls.reverse hrev_nd hrev_comp hrev_noho hrev_deg2
  have hfirstR_eq : ∀ v, firstR v = rev (lastIdx v) := fun v ↦ by
    apply le_antisymm
    · exact hfirstR_le (by rw [getElem_reverse_revIdx]; exact hlast_mem v)
    · have h1 := hle_last (v := v) (i := rev.symm (firstR v))
        (by rw [getElem_reverse_revIdx_symm]; exact hfirstR_mem v)
      have h1' : calls.length - 1 - (firstR v : ℕ) ≤ (lastIdx v : ℕ) := h1
      change calls.length - 1 - (lastIdx v : ℕ) ≤ (firstR v : ℕ)
      have := (firstR v).isLt.trans_eq List.length_reverse
      have := (lastIdx v).isLt
      omega
  have hlastR_eq : ∀ v, lastR v = rev (firstIdx v) := fun v ↦ by
    apply le_antisymm
    · have h1 := hfirst_le (v := v) (i := rev.symm (lastR v))
        (by rw [getElem_reverse_revIdx_symm]; exact hlastR_mem v)
      have h1' : (firstIdx v : ℕ) ≤ calls.length - 1 - (lastR v : ℕ) := h1
      change (lastR v : ℕ) ≤ calls.length - 1 - (firstIdx v : ℕ)
      have := (lastR v).isLt.trans_eq List.length_reverse
      have := (firstIdx v).isLt
      omega
    · exact hle_lastR (by rw [getElem_reverse_revIdx]; exact hfirst_mem v)
  have hMMR_iff : ∀ i : Fin calls.length, rev i ∈ MMR ↔ i ∈ MM := by
    intro i
    simp only [hMMR_def, hMM_def, hFFR_def, hLLR_def, hFF_def, hLL_def,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      hfirstR_eq, hlastR_eq]
    constructor
    · rintro h (⟨v, hv⟩ | ⟨v, hv⟩)
      · exact h (Or.inr ⟨v, congrArg rev hv⟩)
      · exact h (Or.inl ⟨v, congrArg rev hv⟩)
    · rintro h (⟨v, hv⟩ | ⟨v, hv⟩)
      · exact h (Or.inr ⟨v, rev.injective hv⟩)
      · exact h (Or.inl ⟨v, rev.injective hv⟩)
  let B (x : V) : Finset (Fin calls.length) := (AR x).image rev.symm
  have hB_card : ∀ x, (B x).card = (AR x).card := fun x ↦
    Finset.card_image_of_injective _ rev.symm.injective
  have hB_mem : ∀ x i, i ∈ B x ↔ rev i ∈ AR x := fun x i ↦ by
    simp only [B, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩; simpa using hj
    · intro h; exact ⟨rev i, h, rev.symm_apply_apply i⟩
  have hB_sub_MM : ∀ x, B x ⊆ MM := fun x i hi ↦ by
    have h1 := (hB_mem x i).mp hi
    rw [hAR_def, Finset.mem_filter] at h1
    exact (hMMR_iff i).mp h1.1
  have hA_sub_MM : ∀ x, A x ⊆ MM := fun x i hi ↦ by
    rw [hA_def, Finset.mem_filter] at hi; exact hi.1
  have hB_verts : ∀ (x : V) {i : Fin calls.length}, i ∈ B x →
      ∀ u : V, u ∈ calls[(i : ℕ)] → u ∈ S x := fun x i hi u hu ↦
    hAR_verts x ((hB_mem x i).mp hi) u (by rwa [getElem_reverse_revIdx])
  -- Disjointness `Disjoint (A x) (B x)` by NOHO + `WalkRange`.
  have hdisj_AB : ∀ x : V, Disjoint (A x) (B x) := by
    intro x
    rw [Finset.disjoint_left]
    intro i hiA hiB
    rw [hA_def, Finset.mem_filter] at hiA
    have hiAR := (hB_mem x i).mp hiB
    rw [hAR_def, Finset.mem_filter] at hiAR
    rcases hiA.2 with ⟨hx_not, a, ha_mem, ha_g⟩
    rcases hiAR.2 with ⟨_, b, hb_memR, hb_gR⟩
    rw [getElem_reverse_revIdx] at hb_memR
    have ha_ne : a ≠ x := fun h ↦ hx_not (h ▸ ha_mem)
    have hw1 : WalkRange calls 0 (i : ℕ) x a :=
      WalkRange.of_hasTemporalWalk_take
        ((SimpleGraph.mem_gossipState_iff_hasTemporalWalk _ x a).mp ha_g)
    have hrev_take : (calls.reverse.take (rev i : ℕ)).reverse = calls.drop ((i : ℕ) + 1) := by
      have htake_eq : calls.reverse.take (rev i : ℕ) = (calls.drop ((i : ℕ) + 1)).reverse := by
        rw [List.reverse_drop]
        congr 1
        have hval : (rev i : ℕ) = calls.length - 1 - (i : ℕ) := rfl
        have := i.isLt
        omega
      rw [htake_eq, List.reverse_reverse]
    have hb_drop : SimpleGraph.HasTemporalWalk (calls.drop ((i : ℕ) + 1)) b x := by
      rw [← hrev_take, SimpleGraph.hasTemporalWalk_reverse_iff]
      exact (SimpleGraph.mem_gossipState_iff_hasTemporalWalk _ x b).mp hb_gR
    have hw2 : WalkRange calls ((i : ℕ) + 1) calls.length b x :=
      WalkRange.of_hasTemporalWalk_drop hb_drop
    by_cases hab : a = b
    · subst hab
      exact hnoho x (hasClosedWalk_of_walkRange_ne ha_ne (le_of_lt i.isLt) hw1
        (hw2.mono (Nat.le_succ _) le_rfl))
    · have hci : calls[(i : ℕ)] = s(a, b) := by
        generalize he : calls[(i : ℕ)] = e at ha_mem hb_memR
        induction e using Sym2.ind with
        | _ p q =>
          rw [Sym2.mem_iff] at ha_mem hb_memR
          rcases ha_mem with rfl | rfl <;> rcases hb_memR with rfl | rfl
          · exact absurd rfl hab
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hab
      exact hnoho x (hasClosedWalk_of_walkRange_ne ha_ne (le_of_lt i.isLt) hw1
        (.step i le_rfl i.isLt hci hw2))
  have hlen_eq : calls.length = Fintype.card V + MM.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (FF ∪ LL))
    rw [← hMM_def, Finset.card_union_of_disjoint hdisj_FL, Finset.card_univ, Fintype.card_fin] at h1
    omega
  suffices hMM : Fintype.card V - 4 ≤ MM.card by omega
  have hMM_filter_rev : ∀ x : V,
      (MMR.filter (fun j : Fin calls.reverse.length ↦ x ∈ calls.reverse[(j : ℕ)])).biUnion
        (fun j ↦ (calls.reverse[(j : ℕ)]).toFinset) =
      (MM.filter (fun i : Fin calls.length ↦ x ∈ calls[(i : ℕ)])).biUnion
        (fun i ↦ (calls[(i : ℕ)]).toFinset) := by
    intro x
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_filter, Sym2.mem_toFinset]
    constructor
    · rintro ⟨j, ⟨hjM, hxj⟩, huj⟩
      refine ⟨rev.symm j, ⟨(hMMR_iff _).mp (by simpa using hjM), ?_⟩, ?_⟩
      · rw [getElem_reverse_revIdx_symm]; exact hxj
      · rw [getElem_reverse_revIdx_symm]; exact huj
    · rintro ⟨i, ⟨hiM, hxi⟩, hui⟩
      exact ⟨rev i, ⟨(hMMR_iff i).mpr hiM, by rwa [getElem_reverse_revIdx]⟩,
        by rwa [getElem_reverse_revIdx]⟩
  let degM (x : V) : ℕ := (MM.filter (fun i : Fin calls.length ↦ x ∈ calls[(i : ℕ)])).card
  by_cases hzero : ∃ x : V, degM x = 0
  · rcases hzero with ⟨x, hx0⟩
    have hemp : MM.filter (fun i : Fin calls.length ↦ x ∈ calls[(i : ℕ)]) = ∅ :=
      Finset.card_eq_zero.mp hx0
    have hR0 : (R₀ x).card ≤ 2 := by
      rw [hR0_def, hemp, Finset.biUnion_empty, Finset.union_empty]
      exact card_sym2_toFinset_le_two _
    have hS0 : (S₀ x).card ≤ 2 := by
      rw [hS0_def, hMM_filter_rev x, hemp, Finset.biUnion_empty, Finset.union_empty]
      exact card_sym2_toFinset_le_two _
    have hcard_u := Finset.card_le_card (Finset.union_subset (hA_sub_MM x) (hB_sub_MM x))
    rw [Finset.card_union_of_disjoint (hdisj_AB x), hB_card x] at hcard_u
    have := hR_ge x; have := hR_le x; have := hS_ge x; have := hS_le x
    omega
  · push Not at hzero
    by_contra hlt_MM
    have hMM_le : MM.card ≤ Fintype.card V - 5 := by omega
    have hsum_degM : ∑ v : V, degM v = 2 * MM.card := by
      have h1 : ∑ v : V, degM v =
          ∑ i ∈ MM, (Finset.univ.filter (fun v : V ↦ v ∈ calls[(i : ℕ)])).card := by
        simp only [degM, Finset.card_filter]
        exact Finset.sum_comm
      rw [h1]
      have h2 : ∀ i ∈ MM, (Finset.univ.filter (fun v : V ↦ v ∈ calls[(i : ℕ)])).card = 2 := by
        intro i _
        generalize he : calls[(i : ℕ)] = e
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by
            have hm := hnd s(a, b) (he ▸ List.getElem_mem _)
            simpa [Sym2.mk_isDiag_iff] using hm
          have : Finset.univ.filter (fun v : V ↦ v ∈ s(a, b)) = {a, b} := by
            ext v; simp [Sym2.mem_iff]
          rw [this, Finset.card_pair hab]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hex_deg1 : ∃ x : V, degM x = 1 := by
      by_contra hall2
      push Not at hall2
      have hsum_ge : 2 * Fintype.card V ≤ ∑ v : V, degM v := by
        calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [Finset.sum_const, mul_comm]
          _ ≤ ∑ v : V, degM v := Finset.sum_le_sum fun v _ ↦ by
              have h1 := hzero v; have h2 := hall2 v; omega
      omega
    rcases hex_deg1 with ⟨x, hx1⟩
    obtain ⟨ex, hex_eq⟩ := Finset.card_eq_one.mp hx1
    have hex_mem : ex ∈ MM.filter (fun i : Fin calls.length ↦ x ∈ calls[(i : ℕ)]) := by
      rw [hex_eq]; simp
    have hex_MM : ex ∈ MM := (Finset.mem_filter.mp hex_mem).1
    have hx_ex : x ∈ calls[(ex : ℕ)] := (Finset.mem_filter.mp hex_mem).2
    generalize he_ex : calls[(ex : ℕ)] = e_ex at hx_ex
    induction e_ex using Sym2.ind with
    | _ p q =>
      have hpq : p ≠ q := by
        have hm := hnd s(p, q) (he_ex ▸ List.getElem_mem _)
        simpa [Sym2.mk_isDiag_iff] using hm
      rw [Sym2.mem_iff] at hx_ex
      let w : V := if x = p then q else p
      have hwx : w ≠ x := by
        dsimp only [w]; rcases hx_ex with rfl | rfl <;> simp [hpq, hpq.symm]
      have hex_pair : calls[(ex : ℕ)] = s(x, w) := by
        rw [he_ex]; dsimp only [w]; rcases hx_ex with rfl | rfl
        · simp
        · simp [hpq.symm, Sym2.eq_swap]
      have hcard3 : ∀ e : Sym2 V, x ∈ e → (e.toFinset ∪ {x, w}).card ≤ 3 := by
        intro e hxe
        have hsub : e.toFinset ∪ {x, w} ⊆ insert w e.toFinset := by
          intro v hv
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with h | rfl | rfl
          · exact Or.inr h
          · exact Or.inr (Sym2.mem_toFinset.mpr hxe)
          · exact Or.inl rfl
        calc (e.toFinset ∪ {x, w}).card
            ≤ (insert w e.toFinset).card := Finset.card_le_card hsub
          _ ≤ e.toFinset.card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right (card_sym2_toFinset_le_two _) 1
      have hR0 : (R₀ x).card ≤ 3 := by
        rw [hR0_def, hex_eq, Finset.singleton_biUnion, hex_pair, Sym2.toFinset_mk_eq]
        exact hcard3 _ (hfirst_mem x)
      have hS0 : (S₀ x).card ≤ 3 := by
        rw [hS0_def, hMM_filter_rev x, hex_eq, Finset.singleton_biUnion, hex_pair,
          Sym2.toFinset_mk_eq]
        exact hcard3 _ (hfirstR_mem x)
      have hw_R' : w ∈ R x := hw_R x hex_MM hex_pair
      have hw_S' : w ∈ S x :=
        hw_S x ((hMMR_iff ex).mpr hex_MM) (by rw [getElem_reverse_revIdx]; exact hex_pair)
      have hRS_inter : 2 ≤ (R x ∩ S x).card := by
        have hsub : ({x, w} : Finset V) ⊆ R x ∩ S x := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with h | h
          · rw [h]; exact Finset.mem_inter.mpr ⟨hx_R x, hx_S x⟩
          · rw [h]; exact Finset.mem_inter.mpr ⟨hw_R', hw_S'⟩
        simpa [Finset.card_pair hwx.symm] using Finset.card_le_card hsub
      have hex_notA : ex ∉ A x := fun h ↦ by
        rw [hA_def, Finset.mem_filter] at h; exact h.2.1 (hex_pair ▸ by simp)
      have hex_notB : ex ∉ B x := fun h ↦ by
        have h' := (hB_mem x ex).mp h
        rw [hAR_def, Finset.mem_filter] at h'
        exact h'.2.1 (by rw [getElem_reverse_revIdx, hex_pair]; simp)
      let C : Finset (Fin calls.length) := MM \ insert ex (A x ∪ B x)
      have hsub_MM : insert ex (A x ∪ B x) ⊆ MM :=
        Finset.insert_subset_iff.mpr ⟨hex_MM, Finset.union_subset (hA_sub_MM x) (hB_sub_MM x)⟩
      have hMM_card_eq : MM.card = 1 + (A x).card + (AR x).card + C.card := by
        have h1 := Finset.card_sdiff_add_card_eq_card hsub_MM
        have h2 : (insert ex (A x ∪ B x)).card = 1 + (A x).card + (AR x).card := by
          rw [Finset.card_insert_of_notMem (by simp [hex_notA, hex_notB]),
            Finset.card_union_of_disjoint (hdisj_AB x), hB_card x]
          omega
        change C.card + (insert ex (A x ∪ B x)).card = MM.card at h1
        omega
      have hcov_V : (Finset.univ : Finset V) ⊆
          (R x ∪ S x) ∪ C.biUnion (fun i ↦ (calls[(i : ℕ)]).toFinset) := by
        intro v _
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hzero v))
        rw [Finset.mem_filter] at hi
        by_cases hi_in : i ∈ insert ex (A x ∪ B x)
        · apply Finset.mem_union_left
          simp only [Finset.mem_insert, Finset.mem_union] at hi_in
          rcases hi_in with rfl | hiA | hiB
          · rw [hex_pair, Sym2.mem_iff] at hi
            rcases hi.2 with rfl | rfl
            · exact Finset.mem_union_left _ (hx_R _)
            · exact Finset.mem_union_left _ hw_R'
          · exact Finset.mem_union_left _ (hA_verts x hiA v hi.2)
          · exact Finset.mem_union_right _ (hB_verts x hiB v hi.2)
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hi.1, hi_in⟩,
              Sym2.mem_toFinset.mpr hi.2⟩)
      have hn_le : Fintype.card V ≤ (R x ∪ S x).card + 2 * C.card := by
        calc Fintype.card V
            ≤ ((R x ∪ S x) ∪ C.biUnion (fun i ↦ (calls[(i : ℕ)]).toFinset)).card := by
              simpa using Finset.card_le_card hcov_V
          _ ≤ (R x ∪ S x).card + (C.biUnion (fun i ↦ (calls[(i : ℕ)]).toFinset)).card :=
              Finset.card_union_le _ _
          _ ≤ (R x ∪ S x).card + ∑ i ∈ C, (calls[(i : ℕ)]).toFinset.card :=
              Nat.add_le_add_left Finset.card_biUnion_le _
          _ ≤ (R x ∪ S x).card + ∑ _i ∈ C, 2 :=
              Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ card_sym2_toFinset_le_two _) _
          _ = (R x ∪ S x).card + 2 * C.card := by simp [Finset.sum_const, mul_comm]
      have hRS_union := Finset.card_union_add_card_inter (R x) (S x)
      have := hR_ge x; have := hR_le x; have := hS_ge x; have := hS_le x
      omega

/-- **The Gossip / Telephone Theorem** (Tijdeman 1971; Baker–Shostak 1972; Hajnal–Milner–Szemerédi
1972; Bumby 1981, cited at `main.tex:563`): every complete two-person gossip call sequence on
`n ≥ 4` participants has length at least `2 n - 4`. -/
theorem gossip_lower_bound :
    ∀ (n : ℕ), 4 ≤ n →
      ∀ {V : Type*} [Fintype V], Fintype.card V = n →
        ∀ (calls : List (Sym2 V)),
          (∀ u v : V, SimpleGraph.HasTemporalWalk calls u v) →
          2 * n - 4 ≤ calls.length := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hm V _ hcard calls hcomp
    classical
    let calls₀ := calls.filter (fun e ↦ !e.IsDiag)
    have hcomp₀ : ∀ u v : V, SimpleGraph.HasTemporalWalk calls₀ u v := fun u v ↦ by
      rw [← SimpleGraph.mem_gossipState_iff_hasTemporalWalk, gossipState_filter_not_isDiag,
        SimpleGraph.mem_gossipState_iff_hasTemporalWalk]
      exact hcomp u v
    have hnd₀ : ∀ e ∈ calls₀, ¬ e.IsDiag := by
      intro e he
      simpa [calls₀] using (List.mem_filter.mp he).2
    have hlen₀ : calls₀.length ≤ calls.length := List.length_filter_le _ _
    suffices h : 2 * (m + 1) - 4 ≤ calls₀.length by omega
    by_cases hm4 : m + 1 = 4
    · have := gossip_base_four (hcard.trans hm4) calls₀ hcomp₀
      omega
    · by_cases hnoho : IsNOHO calls₀
      · have := noho_gossip_lower_bound (by omega) calls₀ hnd₀ hcomp₀ hnoho
        omega
      · obtain ⟨x, hclosed⟩ := exists_hasClosedWalk_of_not_isNOHO hnoho
        obtain ⟨calls', hlen', hcomp'⟩ := gossip_noho_reduction calls₀ hnd₀ hcomp₀ x hclosed
        have hcard' : Fintype.card {y : V // y ≠ x} = m := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
          omega
        have hih := ih (by omega) hcard' calls' hcomp'
        omega

end NohoDecomposition

/-! ### Bridge from Temporally Connected `TemporalGraph` to Call Sequences (`main.tex:563`) -/

section TemporalGraphBridge

variable {V : Type*} [Fintype V]

/-- **Bumby's `2 n - 4` label lower bound for temporally connected temporal graphs**
(`main.tex:563`): every temporally connected temporal graph `G` on `n ≥ 4` vertices has at least
`2 n - 4` edge-time labels (`∑_{e ∈ E} |λ(e)| ≥ 2 n - 4`). -/
theorem two_mul_card_sub_four_le_totalLabels (hn : 4 ≤ Fintype.card V)
    {G : TemporalGraph V} (hconn : G.TemporallyConnected) :
    2 * Fintype.card V - 4 ≤ G.totalLabels := by
  classical
  let pairsFinset : Finset (Σ e : Sym2 V, ℕ) := G.graph.edgeFinset.sigma fun e ↦ G.labels e
  have hcard_pairs : pairsFinset.card = G.totalLabels := by
    rw [Finset.card_sigma, G.totalLabels_eq_sum_edgeFinset]
  let sortedPairs : List (Σ e : Sym2 V, ℕ) :=
    pairsFinset.toList.mergeSort (fun a b ↦ decide (a.2 ≤ b.2))
  have hperm : sortedPairs.Perm pairsFinset.toList := List.mergeSort_perm _ _
  have hlen_sp : sortedPairs.length = G.totalLabels := by
    rw [hperm.length_eq, Finset.length_toList, hcard_pairs]
  have hsorted : sortedPairs.Pairwise (fun a b ↦ a.2 ≤ b.2) := by
    have hpw := List.pairwise_mergeSort
      (le := fun a b : Σ _ : Sym2 V, ℕ ↦ decide (a.2 ≤ b.2))
      (l := pairsFinset.toList)
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (by intro a b; simp [le_total])
    exact hpw.imp (by intro a b h; simpa using h)
  let calls : List (Sym2 V) := sortedPairs.map Sigma.fst
  have hlen_calls : calls.length = G.totalLabels := by simp [calls, hlen_sp]
  have hfind : ∀ (a b : V) (t : ℕ), t ∈ G.labels s(a, b) →
      ∃ idx : Fin calls.length,
        sortedPairs[(idx : ℕ)]'(by simpa [calls] using idx.isLt) = ⟨s(a, b), t⟩ := by
    intro a b t ht
    have hadj : s(a, b) ∈ G.graph.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr (G.adj_of_mem_labels ht)
    have hmem : (⟨s(a, b), t⟩ : Σ e : Sym2 V, ℕ) ∈ sortedPairs := by
      rw [hperm.mem_iff, Finset.mem_toList, Finset.mem_sigma]
      exact ⟨hadj, ht⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    exact ⟨⟨i, by simpa [calls] using hi⟩, hget⟩
  have hcomp : ∀ u v : V, SimpleGraph.HasTemporalWalk calls u v := by
    intro u v
    obtain ⟨p⟩ := hconn u v
    have hbuild : ∀ (steps : List (V × ℕ)) (a : V) (lo : ℕ),
        (∀ t ∈ walkTimes steps, ∀ i : Fin calls.length, (i : ℕ) < lo →
          (sortedPairs[(i : ℕ)]'(by simpa [calls] using i.isLt)).2 < t) →
        endVertex a steps = v →
        ValidSteps G a steps →
        (walkTimes steps).Pairwise (· < ·) →
        WalkRange calls lo calls.length a v := by
      intro steps
      induction steps with
      | nil =>
        intro a lo _ hend _ _
        cases hend
        exact .refl lo calls.length a
      | cons hd tl ih =>
        intro a lo hlo hend hval hst
        rcases hd with ⟨b, t0⟩
        simp only [walkTimes_cons, List.pairwise_cons] at hst
        obtain ⟨idx0, hidx0⟩ := hfind a b t0 hval.1
        have hlo_le : lo ≤ (idx0 : ℕ) := by
          by_contra hlt
          have h1 := hlo t0 (by simp) idx0 (not_le.mp hlt)
          rw [hidx0] at h1
          exact lt_irrefl _ h1
        have hcall0 : calls[(idx0 : ℕ)] = s(a, b) := by
          simp only [calls, List.getElem_map, hidx0]
        have hrest := ih b ((idx0 : ℕ) + 1)
          (fun t ht i hi ↦ by
            have hle_i : (i : ℕ) ≤ (idx0 : ℕ) := by omega
            have hle_t : (sortedPairs[(i : ℕ)]'(by simpa [calls] using i.isLt)).2 ≤ t0 := by
              rcases eq_or_lt_of_le hle_i with heq | hlt'
              · have : i = idx0 := Fin.ext heq
                rw [this, hidx0]
              · have hp := (List.pairwise_iff_getElem.mp hsorted) (i : ℕ) (idx0 : ℕ)
                  (by simpa [calls] using i.isLt) (by simpa [calls] using idx0.isLt) hlt'
                rwa [hidx0] at hp
            exact lt_of_le_of_lt hle_t (hst.1 t ht))
          hend hval.2 hst.2
        exact .step idx0 hlo_le idx0.isLt hcall0 hrest
    exact (hbuild p.steps u 0 (fun _ _ i hi ↦ absurd hi (Nat.not_lt_zero _))
      p.end_eq p.valid p.strict_times).toHasTemporalWalk
  have hlb := gossip_lower_bound (Fintype.card V) hn rfl calls hcomp
  rwa [hlen_calls] at hlb

end TemporalGraphBridge

end Papers.arxiv_2603_15176
