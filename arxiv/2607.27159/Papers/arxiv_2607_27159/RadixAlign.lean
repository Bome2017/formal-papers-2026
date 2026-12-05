module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import Papers.arxiv_2607_27159.SubsetConv

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LSD streaming radix sort and family alignment (`alignFamilies`)

This module implements streaming LSD radix sort (`radixStep`) and single-pass deduplication
(`dedupMerge`) on multi-tape Turing machines to align arbitrary lists of bounded-weight subsets
`F₁, F₂` onto `lexBounded n s` in `O*((|F₁| + |F₂| + ∑_{i ≤ s} C(n, i)) * poly(n))` time.

## Main definitions

* `Papers.arxiv_2607_27159.lexLe`: lexicographic `≤` on bitvectors.
* `Papers.arxiv_2607_27159.radixStep`: one LSD streaming radix-sort pass.
* `Papers.arxiv_2607_27159.dedupMerge`: single-pass streaming run-deduplication and tag OR.
* `Papers.arxiv_2607_27159.alignFamilies`: align `(F₁, F₂)` onto `lexBounded n s`.

## Main results

* `Papers.arxiv_2607_27159.alignFamilies_eq`: exact alignment specification.
* `Papers.arxiv_2607_27159.computableInO_radixStep`,
  `Papers.arxiv_2607_27159.computableInO_dedupMerge`: linear-pass streaming complexity.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Lexicographic `≤` and LSD streaming radix sort -/

/-- Lexicographic `≤` on bitvectors (`lexLt u v ∨ u = v`). -/
def lexLe (u v : List Bool) : Prop := lexLt u v ∨ u = v

theorem lexLe_refl (u : List Bool) : lexLe u u := Or.inr rfl

theorem lexLe_trans {u v w : List Bool} (h1 : lexLe u v) (h2 : lexLe v w) : lexLe u w := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (lexLt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem lexLe_cons_same (b : Bool) {u v : List Bool} (h : lexLe u v) :
    lexLe (b :: u) (b :: v) := by
  rcases h with h | rfl
  · exact Or.inl ((lexLt_cons_iff b b u v).mpr (Or.inr ⟨rfl, h⟩))
  · exact Or.inr rfl

/-- One LSD streaming radix-sort pass on `List TaggedKey`: stably partitions by the last bit
and rotates keys right by one bit. -/
def radixStep (L : List TaggedKey) : List TaggedKey :=
  (L.flatMap fun p => if p.1.getLast? == some false then [(rotR p.1, p.2)] else []) ++
  (L.flatMap fun p => if p.1.getLast? == some true then [(rotR p.1, p.2)] else [])

private theorem radixStep_props {n t : ℕ} (L : List TaggedKey)
    (hlen : ∀ p ∈ L, p.1.length = n) (hn : 0 < n)
    (hsort : L.Pairwise fun p q => lexLe (p.1.take t) (q.1.take t)) :
    (∀ p ∈ radixStep L, p.1.length = n) ∧
    (radixStep L).length = L.length ∧
    (∀ p, p ∈ radixStep L ↔ (rotL p.1, p.2) ∈ L) ∧
    (radixStep L).Pairwise fun p q => lexLe (p.1.take (t + 1)) (q.1.take (t + 1)) := by
  have hmem_half (b : Bool) (p : TaggedKey) :
      p ∈ (L.flatMap fun q => if q.1.getLast? == some b then [(rotR q.1, q.2)] else []) ↔
        p.1.head? = some b ∧ (rotL p.1, p.2) ∈ L := by
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨q, hqL, hqp⟩
      split_ifs at hqp with hlast
      · simp only [List.mem_singleton] at hqp
        have hql := hlen q hqL
        cases hq : q.1 using List.reverseRecOn with
        | nil => simp [hq] at hql; omega
        | append_singleton pref c =>
          rw [hq] at hlast hqp
          have hlast_eq : (pref ++ [c]).getLast? = some c := by simp
          rw [hlast_eq, beq_iff_eq, Option.some.injEq] at hlast
          subst c
          rw [rotR_append_singleton] at hqp
          subst hqp
          refine ⟨rfl, ?_⟩
          rw [rotL_cons, ← hq]
          exact hqL
      · exact absurd hqp List.not_mem_nil
    · rintro ⟨hhd, hrot⟩
      cases hp : p.1 with
      | nil => simp [hp] at hhd
      | cons c pref =>
        rw [hp] at hhd hrot
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst c
        rw [rotL_cons] at hrot
        refine ⟨(pref ++ [b], p.2), hrot, ?_⟩
        have hlast_eq : (pref ++ [b]).getLast? = some b := by simp
        simp only [hlast_eq, beq_self_eq_true, ↓reduceIte, List.mem_singleton,
          rotR_append_singleton]
        exact Prod.ext hp rfl
  have hlen_out : ∀ p ∈ radixStep L, p.1.length = n := by
    intro p hp
    rw [radixStep, List.mem_append, hmem_half false, hmem_half true] at hp
    rcases hp with ⟨_, h⟩ | ⟨_, h⟩
    · have hl := hlen _ h
      cases hp1 : p.1 with
      | nil => rw [hp1, rotL_nil] at hl; simp at hl; omega
      | cons c pref =>
        rw [hp1, rotL_cons] at hl
        simp only [List.length_append, List.length_singleton] at hl
        rw [List.length_cons]; exact hl
    · have hl := hlen _ h
      cases hp1 : p.1 with
      | nil => rw [hp1, rotL_nil] at hl; simp at hl; omega
      | cons c pref =>
        rw [hp1, rotL_cons] at hl
        simp only [List.length_append, List.length_singleton] at hl
        rw [List.length_cons]; exact hl
  have hmem_out : ∀ p, p ∈ radixStep L ↔ (rotL p.1, p.2) ∈ L := by
    intro p
    rw [radixStep, List.mem_append, hmem_half false, hmem_half true]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      have hl := hlen _ h
      cases hp1 : p.1 with
      | nil => rw [hp1, rotL_nil] at hl; simp at hl; omega
      | cons c pref =>
        cases c
        · exact Or.inl ⟨by simp, by rwa [← hp1]⟩
        · exact Or.inr ⟨by simp, by rwa [← hp1]⟩
  have hlen_eq : (radixStep L).length = L.length := by
    have haux : ∀ xs : List TaggedKey, (∀ p ∈ xs, p.1.length = n) →
        (radixStep xs).length = xs.length := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        have ha := hxs a List.mem_cons_self
        have hxs' : ∀ p ∈ xs, p.1.length = n := fun p hp => hxs p (List.mem_cons_of_mem _ hp)
        cases ha1 : a.1 using List.reverseRecOn with
        | nil => simp [ha1] at ha; omega
        | append_singleton pref c =>
          simp only [radixStep, List.length_append, List.flatMap_cons] at ih ⊢
          have hih := ih hxs'
          cases c <;> simp [ha1] at hih ⊢ <;> omega
    exact haux L hlen
  have hhalf_pw (b : Bool) :
      (L.flatMap fun p => if p.1.getLast? == some b then [(rotR p.1, p.2)] else []).Pairwise
        fun p q => lexLe (p.1.take (t + 1)) (q.1.take (t + 1)) := by
    have haux : ∀ xs : List TaggedKey, (∀ p ∈ xs, p.1.length = n) →
        (xs.Pairwise fun p q => lexLe (p.1.take t) (q.1.take t)) →
        (xs.flatMap fun p => if p.1.getLast? == some b then [(rotR p.1, p.2)] else []).Pairwise
          fun p q => lexLe (p.1.take (t + 1)) (q.1.take (t + 1)) := by
      intro xs hxs hpw
      induction xs with
      | nil => simp
      | cons a xs ih =>
        rw [List.pairwise_cons] at hpw
        have hxs' : ∀ p ∈ xs, p.1.length = n := fun p hp => hxs p (List.mem_cons_of_mem _ hp)
        simp only [List.flatMap_cons]
        split_ifs with ha
        · simp only [List.singleton_append, List.pairwise_cons]
          refine ⟨fun q hq => ?_, ih hxs' hpw.2⟩
          simp only [List.mem_flatMap] at hq
          rcases hq with ⟨y, hyxs, hqy⟩
          split_ifs at hqy with hy
          · simp only [List.mem_singleton] at hqy
            subst hqy
            have hal := hxs a List.mem_cons_self
            have hyl := hxs' y hyxs
            cases ha1 : a.1 using List.reverseRecOn with
            | nil => simp [ha1] at hal; omega
            | append_singleton pa ca =>
              cases hy1 : y.1 using List.reverseRecOn with
              | nil => simp [hy1] at hyl; omega
              | append_singleton py cy =>
                rw [ha1] at ha; rw [hy1] at hy
                have hla : (pa ++ [ca]).getLast? = some ca := by simp
                have hly : (py ++ [cy]).getLast? = some cy := by simp
                rw [hla, beq_iff_eq, Option.some.injEq] at ha
                rw [hly, beq_iff_eq, Option.some.injEq] at hy
                subst ca; subst cy
                rw [rotR_append_singleton, rotR_append_singleton, List.take_succ_cons,
                  List.take_succ_cons]
                refine lexLe_cons_same b ?_
                have hle := hpw.1 y hyxs
                rw [ha1, hy1] at hle
                have hlen_p : pa.length = py.length := by
                  rw [ha1] at hal; rw [hy1] at hyl; simp at hal hyl; omega
                by_cases ht : t ≤ pa.length
                · rw [List.take_append_of_le_length ht,
                    List.take_append_of_le_length (by omega)] at hle
                  exact hle
                · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
                  rw [List.take_of_length_le (by simp; omega),
                    List.take_of_length_le (by simp; omega)] at hle
                  rcases hle with hlt | heq
                  · have hcancel : ∀ (u v : List Bool), u.length = v.length →
                        lexLt (u ++ [b]) (v ++ [b]) → lexLt u v := by
                      intro u
                      induction u with
                      | nil =>
                        intro v hv hlt'
                        cases v with
                        | nil => exact absurd hlt' (lexLt_irrefl [b])
                        | cons => simp at hv
                      | cons x u ihu =>
                        intro v hv hlt'
                        cases v with
                        | nil => simp at hv
                        | cons y v =>
                          simp only [List.cons_append, lexLt_cons_iff] at hlt' ⊢
                          rcases hlt' with h | ⟨rfl, h⟩
                          · exact Or.inl h
                          · exact Or.inr ⟨rfl, ihu v (by simpa using hv) h⟩
                    exact Or.inl (hcancel pa py hlen_p hlt)
                  · exact Or.inr (List.append_inj_left' heq rfl)
          · exact absurd hqy List.not_mem_nil
        · simp only [List.nil_append]
          exact ih hxs' hpw.2
    exact haux L hlen hsort
  have hpw_out : (radixStep L).Pairwise fun p q => lexLe (p.1.take (t + 1)) (q.1.take (t + 1)) := by
    rw [radixStep, List.pairwise_append]
    refine ⟨hhalf_pw false, hhalf_pw true, fun p hp q hq => ?_⟩
    have hp0 := (hmem_half false p).mp hp |>.1
    have hq1 := (hmem_half true q).mp hq |>.1
    cases hp1 : p.1 with
    | nil => simp [hp1] at hp0
    | cons a u =>
      cases hq2 : q.1 with
      | nil => simp [hq2] at hq1
      | cons c v =>
        rw [hp1] at hp0; rw [hq2] at hq1
        simp only [List.head?_cons, Option.some.injEq] at hp0 hq1
        subst a; subst c
        exact Or.inl ((lexLt_cons_iff false true _ _).mpr (Or.inl ⟨rfl, rfl⟩))
  exact ⟨hlen_out, hlen_eq, hmem_out, hpw_out⟩

/-- Invariants preserved across `t ≤ n` passes of `radixStep`. -/
theorem iterate_radixStep_props {n : ℕ} (L : List TaggedKey)
    (hlen : ∀ p ∈ L, p.1.length = n) :
    ∀ t ≤ n,
      (∀ p ∈ radixStep^[t] L, p.1.length = n) ∧
      (radixStep^[t] L).length = L.length ∧
      (∀ p, p ∈ radixStep^[t] L ↔ (rotL^[t] p.1, p.2) ∈ L) ∧
      (radixStep^[t] L).Pairwise fun p q => lexLe (p.1.take t) (q.1.take t) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨hlen, rfl, fun _ => Iff.rfl, ?_⟩
    exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => lexLe_refl []
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    obtain ⟨r1, r2, r3, r4⟩ := radixStep_props (radixStep^[t] L) h1 (by omega) h4
    refine ⟨r1, r2.trans h2, fun p => ?_, r4⟩
    rw [r3, h3, Function.iterate_succ_apply]

/-! ### Deduplicating and merging sorted `TaggedKey` runs (`dedupMerge`) -/

private def dedupNext (q : Option TaggedKey × Option TaggedKey) : Option TaggedKey :=
  match q.1, q.2 with
  | none, some x => some x
  | some a, some x =>
    if a.1 == x.1 then some (a.1, (a.2.1 || x.2.1, a.2.2 || x.2.2)) else some x
  | _, none => none

private def dedupEmit (q : Option TaggedKey × Option TaggedKey) : List TaggedKey :=
  match q.1, q.2 with
  | some a, some x => if a.1 == x.1 then [] else [a]
  | some a, none => [a]
  | none, _ => []

/-- Single-pass streaming deduplication and tag-OR merging on a `lexLe`-sorted `List TaggedKey`. -/
def dedupMerge (L : List TaggedKey) : List TaggedKey :=
  streamFoldEmit dedupNext dedupEmit none (L.map some ++ [none])

private theorem dedupMerge_aux_some (L : List TaggedKey) (a : TaggedKey)
    (hsort : (a :: L).Pairwise fun p q => lexLe p.1 q.1) :
    let out := streamFoldEmit dedupNext dedupEmit (some a) (L.map some ++ [none])
    (out.map Prod.fst).Pairwise lexLt ∧
    (∀ bs, bs ∈ out.map Prod.fst ↔ ∃ tag, (bs, tag) ∈ a :: L) ∧
    (∀ bs b1 b2, (bs, (b1, b2)) ∈ out →
      (b1 = true ↔ ∃ t2, (bs, (true, t2)) ∈ a :: L) ∧
      (b2 = true ↔ ∃ t1, (bs, (t1, true)) ∈ a :: L)) := by
  induction L generalizing a with
  | nil =>
    simp only [List.map_nil, List.nil_append, streamFoldEmit_cons, streamFoldEmit_nil,
      dedupEmit, dedupNext, List.append_nil, List.map_cons, List.pairwise_singleton,
      List.mem_singleton, true_and]
    refine ⟨fun bs => ?_, fun bs b1 b2 h => ?_⟩
    · constructor
      · rintro rfl; exact ⟨a.2, rfl⟩
      · rintro ⟨tag, heq⟩; exact (Prod.mk.inj heq).1
    · rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h2 with ⟨hb1, hb2⟩
      constructor
      · constructor
        · intro ht; exact ⟨a.2.2, Prod.ext h1 (Prod.ext (ht.symm.trans hb1) rfl)⟩
        · rintro ⟨t2, heq⟩; exact hb1.trans (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
      · constructor
        · intro ht; exact ⟨a.2.1, Prod.ext h1 (Prod.ext rfl (ht.symm.trans hb2))⟩
        · rintro ⟨t1, heq⟩; exact hb2.trans (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
  | cons x xs ih =>
    simp only [List.map_cons, List.cons_append, streamFoldEmit_cons, dedupEmit, dedupNext]
    by_cases heq : a.1 = x.1
    · have hbeq : (a.1 == x.1) = true := beq_iff_eq.mpr heq
      simp only [hbeq, ↓reduceIte, List.nil_append]
      let a' : TaggedKey := (a.1, (a.2.1 || x.2.1, a.2.2 || x.2.2))
      have hsort' : (a' :: xs).Pairwise fun p q => lexLe p.1 q.1 := by
        rw [List.pairwise_cons] at hsort
        rw [List.pairwise_cons] at hsort
        exact List.pairwise_cons.mpr ⟨fun q hq => hsort.1 q (List.mem_cons_of_mem _ hq), hsort.2.2⟩
      obtain ⟨hpw, hmem, htag⟩ := ih a' hsort'
      refine ⟨hpw, fun bs => ?_, fun bs b1 b2 h => ?_⟩
      · rw [hmem]
        constructor
        · rintro ⟨tag, hm⟩
          rcases List.mem_cons.mp hm with hm | hm
          · rw [(Prod.mk.inj hm).1]; exact ⟨a.2, List.mem_cons_self⟩
          · exact ⟨tag, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)⟩
        · rintro ⟨tag, hm⟩
          rcases List.mem_cons.mp hm with hm | hm
          · rw [(Prod.mk.inj hm).1]; exact ⟨a'.2, List.mem_cons_self⟩
          · rcases List.mem_cons.mp hm with hm | hm
            · rw [(Prod.mk.inj hm).1, ← heq]; exact ⟨a'.2, List.mem_cons_self⟩
            · exact ⟨tag, List.mem_cons_of_mem _ hm⟩
      · obtain ⟨hb1, hb2⟩ := htag bs b1 b2 h
        constructor
        · rw [hb1]
          constructor
          · rintro ⟨t2, hm⟩
            rcases List.mem_cons.mp hm with hm | hm
            · rcases Prod.mk.inj hm with ⟨hk, h2⟩
              have hor : (a.2.1 || x.2.1) = true := (Prod.mk.inj h2).1.symm
              rcases Bool.or_eq_true_iff.mp hor with ha1 | hx1
              · exact ⟨a.2.2, List.mem_cons.mpr (Or.inl (Prod.ext hk (Prod.ext ha1.symm rfl)))⟩
              · exact ⟨x.2.2, List.mem_cons_of_mem _ (List.mem_cons.mpr
                  (Or.inl (Prod.ext (hk.trans heq) (Prod.ext hx1.symm rfl))))⟩
            · exact ⟨t2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)⟩
          · rintro ⟨t2, hm⟩
            rcases List.mem_cons.mp hm with hm | hm
            · rcases Prod.mk.inj hm with ⟨hk, h2⟩
              have ha1 : a.2.1 = true := (Prod.mk.inj h2).1.symm
              have hor : (a.2.1 || x.2.1) = true := by rw [ha1]; rfl
              exact ⟨a'.2.2, List.mem_cons.mpr (Or.inl (Prod.ext hk (Prod.ext hor.symm rfl)))⟩
            · rcases List.mem_cons.mp hm with hm | hm
              · rcases Prod.mk.inj hm with ⟨hk, h2⟩
                have hx1 : x.2.1 = true := (Prod.mk.inj h2).1.symm
                have hor : (a.2.1 || x.2.1) = true := by rw [hx1, Bool.or_true]
                exact ⟨a'.2.2, List.mem_cons.mpr
                  (Or.inl (Prod.ext (hk.trans heq.symm) (Prod.ext hor.symm rfl)))⟩
              · exact ⟨t2, List.mem_cons_of_mem _ hm⟩
        · rw [hb2]
          constructor
          · rintro ⟨t1, hm⟩
            rcases List.mem_cons.mp hm with hm | hm
            · rcases Prod.mk.inj hm with ⟨hk, h2⟩
              have hor : (a.2.2 || x.2.2) = true := (Prod.mk.inj h2).2.symm
              rcases Bool.or_eq_true_iff.mp hor with ha2 | hx2
              · exact ⟨a.2.1, List.mem_cons.mpr (Or.inl (Prod.ext hk (Prod.ext rfl ha2.symm)))⟩
              · exact ⟨x.2.1, List.mem_cons_of_mem _ (List.mem_cons.mpr
                  (Or.inl (Prod.ext (hk.trans heq) (Prod.ext rfl hx2.symm))))⟩
            · exact ⟨t1, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)⟩
          · rintro ⟨t1, hm⟩
            rcases List.mem_cons.mp hm with hm | hm
            · rcases Prod.mk.inj hm with ⟨hk, h2⟩
              have ha2 : a.2.2 = true := (Prod.mk.inj h2).2.symm
              have hor : (a.2.2 || x.2.2) = true := by rw [ha2]; rfl
              exact ⟨a'.2.1, List.mem_cons.mpr (Or.inl (Prod.ext hk (Prod.ext rfl hor.symm)))⟩
            · rcases List.mem_cons.mp hm with hm | hm
              · rcases Prod.mk.inj hm with ⟨hk, h2⟩
                have hx2 : x.2.2 = true := (Prod.mk.inj h2).2.symm
                have hor : (a.2.2 || x.2.2) = true := by rw [hx2, Bool.or_true]
                exact ⟨a'.2.1, List.mem_cons.mpr
                  (Or.inl (Prod.ext (hk.trans heq.symm) (Prod.ext rfl hor.symm)))⟩
              · exact ⟨t1, List.mem_cons_of_mem _ hm⟩
    · have hbeq : (a.1 == x.1) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
      rw [List.pairwise_cons] at hsort
      obtain ⟨hpw, hmem, htag⟩ := ih x hsort.2
      have haltx : lexLt a.1 x.1 := by
        rcases hsort.1 x List.mem_cons_self with h | h
        · exact h
        · exact absurd h heq
      have halt_all : ∀ y ∈ x :: xs, lexLt a.1 y.1 := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hyxs
        · exact haltx
        · rcases (List.pairwise_cons.mp hsort.2).1 y hyxs with h | h
          · exact lexLt_trans haltx h
          · exact h ▸ haltx
      refine ⟨?_, fun bs => ?_, fun bs b1 b2 h => ?_⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun k hk => ?_, hpw⟩
        obtain ⟨tag, htag_in⟩ := (hmem k).mp hk
        exact halt_all (k, tag) htag_in
      · rw [List.map_cons, List.mem_cons, hmem]
        constructor
        · rintro (rfl | ⟨tag, htag_in⟩)
          · exact ⟨a.2, List.mem_cons_self⟩
          · exact ⟨tag, List.mem_cons_of_mem _ htag_in⟩
        · rintro ⟨tag, hm⟩
          rcases List.mem_cons.mp hm with ha | hrest
          · exact Or.inl (Prod.mk.inj ha).1
          · exact Or.inr ⟨tag, hrest⟩
      · rcases List.mem_cons.mp h with hax | hrest
        · have hnot : ∀ tag, (a.1, tag) ∉ x :: xs := fun tag hm =>
            lexLt_irrefl a.1 (halt_all (a.1, tag) hm)
          rcases Prod.mk.inj hax with ⟨hk, h2⟩
          rcases Prod.mk.inj h2 with ⟨hb1, hb2⟩
          constructor
          · constructor
            · intro h1
              exact ⟨a.2.2, List.mem_cons.mpr
                (Or.inl (Prod.ext hk (Prod.ext (h1.symm.trans hb1) rfl)))⟩
            · rintro ⟨t2, hm⟩
              rcases List.mem_cons.mp hm with ha | hxr
              · exact hb1.trans (Prod.mk.inj (Prod.mk.inj ha).2).1.symm
              · rw [hk] at hxr; exact absurd hxr (hnot _)
          · constructor
            · intro h2
              exact ⟨a.2.1, List.mem_cons.mpr
                (Or.inl (Prod.ext hk (Prod.ext rfl (h2.symm.trans hb2))))⟩
            · rintro ⟨t1, hm⟩
              rcases List.mem_cons.mp hm with ha | hxr
              · exact hb2.trans (Prod.mk.inj (Prod.mk.inj ha).2).2.symm
              · rw [hk] at hxr; exact absurd hxr (hnot _)
        · obtain ⟨hb1, hb2⟩ := htag bs b1 b2 hrest
          have hlt_bs : lexLt a.1 bs := by
            have hkey : bs ∈ (streamFoldEmit dedupNext dedupEmit (some x)
                (xs.map some ++ [none])).map Prod.fst :=
              List.mem_map.mpr ⟨(bs, (b1, b2)), hrest, rfl⟩
            obtain ⟨tag, htag_in⟩ := (hmem bs).mp hkey
            exact halt_all (bs, tag) htag_in
          have hne_a : bs ≠ a.1 := fun h => lexLt_irrefl a.1 (h ▸ hlt_bs)
          constructor
          · rw [hb1]
            constructor
            · rintro ⟨t2, h2⟩; exact ⟨t2, List.mem_cons_of_mem _ h2⟩
            · rintro ⟨t2, h2⟩
              rcases List.mem_cons.mp h2 with ha | hr
              · exact absurd (Prod.mk.inj ha).1 hne_a
              · exact ⟨t2, hr⟩
          · rw [hb2]
            constructor
            · rintro ⟨t1, h1⟩; exact ⟨t1, List.mem_cons_of_mem _ h1⟩
            · rintro ⟨t1, h1⟩
              rcases List.mem_cons.mp h1 with ha | hr
              · exact absurd (Prod.mk.inj ha).1 hne_a
              · exact ⟨t1, hr⟩

private theorem dedupMerge_aux (L : List TaggedKey)
    (hsort : L.Pairwise fun p q => lexLe p.1 q.1) :
    let out := dedupMerge L
    (out.map Prod.fst).Pairwise lexLt ∧
    (∀ bs, bs ∈ out.map Prod.fst ↔ ∃ tag, (bs, tag) ∈ L) ∧
    (∀ bs b1 b2, (bs, (b1, b2)) ∈ out →
      (b1 = true ↔ ∃ t2, (bs, (true, t2)) ∈ L) ∧
      (b2 = true ↔ ∃ t1, (bs, (t1, true)) ∈ L)) := by
  cases L with
  | nil => simp [dedupMerge, dedupEmit, dedupNext]
  | cons a xs =>
    dsimp only [dedupMerge]
    simp only [List.map_cons, List.cons_append, streamFoldEmit_cons, dedupEmit, dedupNext,
      List.nil_append]
    exact dedupMerge_aux_some xs a hsort

/-- Align two arbitrary lists `F₁, F₂` of length-`n`, weight-`≤ s` bitvectors onto
`lexBounded n s` via LSD radix sort and streaming deduplication. -/
def alignFamilies (n s : ℕ) (F1 F2 : List (List Bool)) : List TaggedKey :=
  let base := (lexBounded n s).map fun bs => (bs, (false, false))
  let L1 := F1.map fun bs => (bs, (true, false))
  let L2 := F2.map fun bs => (bs, (false, true))
  dedupMerge (radixStep^[n] (base ++ L1 ++ L2))

/-- Exact specification of `alignFamilies`. -/
theorem alignFamilies_eq {n s : ℕ} {F1 F2 : List (List Bool)}
    (h1 : ∀ bs ∈ F1, bs.length = n ∧ bitWeight bs ≤ s)
    (h2 : ∀ bs ∈ F2, bs.length = n ∧ bitWeight bs ≤ s) :
    alignFamilies n s F1 F2 =
      (lexBounded n s).map fun bs => (bs, (decide (bs ∈ F1), decide (bs ∈ F2))) := by
  dsimp only [alignFamilies]
  set L := (lexBounded n s).map (fun bs => (bs, (false, false))) ++
    F1.map (fun bs => (bs, (true, false))) ++ F2.map (fun bs => (bs, (false, true)))
  have hL_len : ∀ p ∈ L, p.1.length = n := by
    intro p hp
    simp only [L, List.mem_append, List.mem_map] at hp
    rcases hp with (⟨bs, hbs, rfl⟩ | ⟨bs, hbs, rfl⟩) | ⟨bs, hbs, rfl⟩
    · exact (mem_lexBounded_iff.mp hbs).1
    · exact (h1 bs hbs).1
    · exact (h2 bs hbs).1
  obtain ⟨hr_len, _, hr_mem, hr_pw⟩ := iterate_radixStep_props L hL_len n le_rfl
  have hr_sort : (radixStep^[n] L).Pairwise fun p q => lexLe p.1 q.1 := by
    refine hr_pw.imp_of_mem fun {p q} hp hq hle => ?_
    rwa [List.take_of_length_le (hr_len p hp).le, List.take_of_length_le (hr_len q hq).le] at hle
  have hr_same : ∀ p, p ∈ radixStep^[n] L ↔ p ∈ L := fun p => by
    rw [hr_mem]
    by_cases hpl : p.1.length = n
    · rw [iterate_rotL_eq_rotate, ← hpl, List.rotate_length]
    · constructor
      · intro h; exact absurd (by
          have := hL_len _ h; rw [iterate_rotL_eq_rotate, List.length_rotate] at this; exact this)
          hpl
      · intro h; exact absurd (hL_len _ h) hpl
  obtain ⟨hpw_out, hmem_out, htag_out⟩ := dedupMerge_aux (radixStep^[n] L) hr_sort
  have hkeys_eq : (dedupMerge (radixStep^[n] L)).map Prod.fst = lexBounded n s := by
    refine eq_of_pairwise_lexLt hpw_out (pairwise_lexLt_lexBounded n s)
      (fun bs hbs => by
        obtain ⟨tag, htag⟩ := (hmem_out bs).mp hbs
        exact hr_len _ htag)
      (fun bs hbs => (mem_lexBounded_iff.mp hbs).1)
      fun bs => ?_
    rw [hmem_out]
    constructor
    · rintro ⟨tag, htag⟩
      have hL := (hr_same _).mp htag
      simp only [L, List.mem_append, List.mem_map] at hL
      rcases hL with (⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩) | ⟨x, hx, hxe⟩
      · rcases Prod.mk.inj hxe with ⟨rfl, _⟩; exact hx
      · rcases Prod.mk.inj hxe with ⟨rfl, _⟩; exact mem_lexBounded_iff.mpr (h1 x hx)
      · rcases Prod.mk.inj hxe with ⟨rfl, _⟩; exact mem_lexBounded_iff.mpr (h2 x hx)
    · intro hbs
      exact ⟨(false, false), (hr_same _).mpr (by
        simp only [L, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl ⟨bs, hbs, rfl⟩))⟩
  have htag_spec : ∀ p ∈ dedupMerge (radixStep^[n] L),
      p = (p.1, (decide (p.1 ∈ F1), decide (p.1 ∈ F2))) := by
    rintro ⟨bs, b1, b2⟩ hp
    obtain ⟨hb1, hb2⟩ := htag_out bs b1 b2 hp
    have h1_iff : b1 = true ↔ bs ∈ F1 := by
      rw [hb1]
      constructor
      · rintro ⟨t2, ht2⟩
        have hL := (hr_same _).mp ht2
        simp only [L, List.mem_append, List.mem_map] at hL
        rcases hL with (⟨x, _, hxe⟩ | ⟨x, hx, hxe⟩) | ⟨x, _, hxe⟩
        · exact absurd (Prod.mk.inj (Prod.mk.inj hxe).2).1 (by decide)
        · rcases Prod.mk.inj hxe with ⟨rfl, _⟩; exact hx
        · exact absurd (Prod.mk.inj (Prod.mk.inj hxe).2).1 (by decide)
      · intro hF1
        exact ⟨false, (hr_same _).mpr (by
          simp only [L, List.mem_append, List.mem_map]
          exact Or.inl (Or.inr ⟨bs, hF1, rfl⟩))⟩
    have h2_iff : b2 = true ↔ bs ∈ F2 := by
      rw [hb2]
      constructor
      · rintro ⟨t1, ht1⟩
        have hL := (hr_same _).mp ht1
        simp only [L, List.mem_append, List.mem_map] at hL
        rcases hL with (⟨x, _, hxe⟩ | ⟨x, _, hxe⟩) | ⟨x, hx, hxe⟩
        · exact absurd (Prod.mk.inj (Prod.mk.inj hxe).2).2 (by decide)
        · exact absurd (Prod.mk.inj (Prod.mk.inj hxe).2).2 (by decide)
        · rcases Prod.mk.inj hxe with ⟨rfl, _⟩; exact hx
      · intro hF2
        exact ⟨false, (hr_same _).mpr (by
          simp only [L, List.mem_append, List.mem_map]
          exact Or.inr ⟨bs, hF2, rfl⟩)⟩
    congr 1; congr 1
    · exact Bool.eq_iff_iff.mpr (by simpa using h1_iff)
    · exact Bool.eq_iff_iff.mpr (by simpa using h2_iff)
  rw [← hkeys_eq, List.map_map]
  have hmap_id : ∀ xs : List TaggedKey,
      (∀ p ∈ xs, p = (p.1, (decide (p.1 ∈ F1), decide (p.1 ∈ F2)))) →
      xs = xs.map (fun p => (p.1, (decide (p.1 ∈ F1), decide (p.1 ∈ F2)))) := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.map_cons, ← hxs a List.mem_cons_self]
      exact congrArg _ (ih fun p hp => hxs p (List.mem_cons_of_mem _ hp))
  exact hmap_id _ htag_spec

/-! ### Multi-tape Turing-machine complexity of `radixStep` and `dedupMerge` -/

/-- One LSD radix-sort pass is computable in linear pass count times polynomial in the maximum
key length. -/
theorem computableInO_radixStep :
    ∃ d, ComputableInO radixStep (encList encTaggedKey) (encList encTaggedKey)
      (fun L => (encList encTaggedKey L).length +
        (L.length + 1) * (listMax (fun r => (encTaggedKey r).length) L + 1) ^ d)
      (fun L => (encList encTaggedKey L).length +
        (L.length + 1) * (listMax (fun r => (encTaggedKey r).length) L + 1) ^ d) := by
  have hlast (b : Bool) : ComputableInPolyTime
      (fun r : TaggedKey => r.1.getLast? == some b) encTaggedKey encBool := by
    have heq : (fun r : TaggedKey => r.1.getLast? == some b) =
        fun r => decide (r.1.getLast? = some b) := by
      funext r; cases r.1.getLast? with | none => rfl | some c => cases b <;> cases c <;> rfl
    rw [heq]
    exact (ComputableInDegree.eq (encOption encBool)).computableInPolyTime.comp
      ((computableInPolyTime_getLast?_bits.comp (fst encBits (encPair encBool encBool))).prod
        (const (some b)))
  have hcb (b : Bool) : ComputableInPolyTime
      (fun q : Unit × TaggedKey =>
        if q.2.1.getLast? == some b then [(rotR q.2.1, q.2.2)] else [])
      (encPair encUnit encTaggedKey) (encList encTaggedKey) :=
    ((hlast b).comp (snd encUnit encTaggedKey)).ite
      (((computableInPolyTime_rotR.comp
        ((fst encBits (encPair encBool encBool)).comp (snd encUnit encTaggedKey))).prod
        ((snd encBits (encPair encBool encBool)).comp (snd encUnit encTaggedKey))).cons'
        (const []))
      (const [])
  obtain ⟨d0, h0_raw⟩ := computableInO_streamFlatMap (hcb false)
  obtain ⟨d1, h1_raw⟩ := computableInO_streamFlatMap (hcb true)
  have hwrap : ComputableInO (fun L : List TaggedKey => ((), L))
      (encList encTaggedKey) (encPair encUnit (encList encTaggedKey))
      (fun L => (encList encTaggedKey L).length) (fun L => (encList encTaggedKey L).length) := by
    have hp := (ComputableInO.const (encIn := encList encTaggedKey) (encMid := encUnit) ()).prod
      (ComputableInO.id' (encMid := encList encTaggedKey))
    exact hp.mono 2 (fun _ => by omega) (fun _ => by omega)
  let d := max d0 d1
  have happ := ComputableInO.listAppend' (h0_raw.comp hwrap) (h1_raw.comp hwrap)
  refine ⟨d, (happ.of_enc_eq fun _ => rfl).mono 4 (fun L => ?_) (fun L => ?_)⟩
  all_goals
    dsimp only [Function.comp_apply]
    rw [length_encPair, encUnit_apply, List.length_nil, Nat.mul_zero, zero_add, zero_add]
    dsimp only [Prod.snd]
    have hle0 : (listMax (fun r => (encTaggedKey r).length) L + 1) ^ d0 ≤
        (listMax (fun r => (encTaggedKey r).length) L + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hle1 : (listMax (fun r => (encTaggedKey r).length) L + 1) ^ d1 ≤
        (listMax (fun r => (encTaggedKey r).length) L + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have hm0 := Nat.mul_le_mul_left (L.length + 1) hle0
    have hm1 := Nat.mul_le_mul_left (L.length + 1) hle1
    omega

/-- Single-pass `dedupMerge` is computable in linear pass count times polynomial in the maximum
key length. -/
theorem computableInO_dedupMerge :
    ∃ d, ComputableInO dedupMerge (encList encTaggedKey) (encList encTaggedKey)
      (fun L => (encList encTaggedKey L).length +
        (L.length + 1) * (listMax (fun r => (encTaggedKey r).length) L + 1) ^ d)
      (fun L => (encList encTaggedKey L).length +
        (L.length + 1) * (listMax (fun r => (encTaggedKey r).length) L + 1) ^ d) := by
  let encOpt := encOption encTaggedKey
  have hnext : ComputableInPolyTime dedupNext (encPair encOpt encOpt) encOpt := by
    have heq : dedupNext = fun q =>
        q.2.elim none fun x =>
          q.1.elim (some x) fun a =>
            if decide (a.1 = x.1) then some (a.1, (a.2.1 || x.2.1, a.2.2 || x.2.2))
            else some x := by
      funext ⟨o1, o2⟩
      cases o1 <;> cases o2 <;> simp [dedupNext]
    rw [heq]
    refine optionElimWithInput (snd encOpt encOpt) (const none) ?_
    refine optionElimWithInput ((fst encOpt encOpt).comp (fst _ _))
      ((optionSome encTaggedKey).comp (snd _ _)) ?_
    let Q := ((Option TaggedKey × Option TaggedKey) × TaggedKey) × TaggedKey
    let encQ := encPair (encPair (encPair encOpt encOpt) encTaggedKey) encTaggedKey
    have ha1 : ComputableInPolyTime (fun q : Q => q.2.1) encQ encBits := by fun_prop
    have hx1 : ComputableInPolyTime (fun q : Q => q.1.2.1) encQ encBits := by fun_prop
    have ha21 : ComputableInPolyTime (fun q : Q => q.2.2.1) encQ encBool := by fun_prop
    have hx21 : ComputableInPolyTime (fun q : Q => q.1.2.2.1) encQ encBool := by fun_prop
    have ha22 : ComputableInPolyTime (fun q : Q => q.2.2.2) encQ encBool := by fun_prop
    have hx22 : ComputableInPolyTime (fun q : Q => q.1.2.2.2) encQ encBool := by fun_prop
    have hcond : ComputableInPolyTime (fun q : Q => decide (q.2.1 = q.1.2.1)) encQ encBool :=
      (ComputableInDegree.eq encBits).computableInPolyTime.comp (ha1.prod hx1)
    exact hcond.ite
      ((optionSome encTaggedKey).comp
        (ha1.prod ((polyBoolOr ha21 hx21).prod (polyBoolOr ha22 hx22))))
      ((optionSome encTaggedKey).comp ((snd _ _).comp (fst _ _)))
  have hemit : ComputableInPolyTime dedupEmit (encPair encOpt encOpt) (encList encTaggedKey) := by
    have heq : dedupEmit = fun q =>
        q.1.elim [] fun a =>
          q.2.elim [a] fun x => if decide (a.1 = x.1) then [] else [a] := by
      funext ⟨o1, o2⟩
      cases o1 <;> cases o2 <;> simp [dedupEmit]
    rw [heq]
    refine optionElimWithInput (fst encOpt encOpt) (const []) ?_
    refine optionElimWithInput ((snd encOpt encOpt).comp (fst _ _))
      ((snd _ _).cons' (const [])) ?_
    let Q := ((Option TaggedKey × Option TaggedKey) × TaggedKey) × TaggedKey
    let encQ := encPair (encPair (encPair encOpt encOpt) encTaggedKey) encTaggedKey
    have ha1 : ComputableInPolyTime (fun q : Q => q.1.2.1) encQ encBits := by fun_prop
    have hx1 : ComputableInPolyTime (fun q : Q => q.2.1) encQ encBits := by fun_prop
    have hcond : ComputableInPolyTime (fun q : Q => decide (q.1.2.1 = q.2.1)) encQ encBool :=
      (ComputableInDegree.eq encBits).computableInPolyTime.comp (ha1.prod hx1)
    exact hcond.ite (const []) (((snd _ _).comp (fst _ _)).cons' (const []))
  have hst_bd : ∀ (p : Option TaggedKey × List (Option TaggedKey)) (j : ℕ),
      (encOpt (streamState p.1 dedupNext p.2 j)).length ≤
        (encOpt p.1).length + listMax (fun o => (encOpt o).length) p.2 + 8 := by
    intro p j
    have haux : ∀ (xs : List (Option TaggedKey)) (st : Option TaggedKey), xs ⊆ p.2 →
        (encOpt st).length ≤ (encOpt p.1).length + listMax (fun o => (encOpt o).length) p.2 + 8 →
        (encOpt (xs.foldl (fun s a => dedupNext (s, a)) st)).length ≤
          (encOpt p.1).length + listMax (fun o => (encOpt o).length) p.2 + 8 := by
      intro xs
      induction xs with
      | nil => intro st _ h; exact h
      | cons o xs ih =>
        intro st hsub hst
        simp only [List.foldl_cons]
        refine ih _ (fun z hz => hsub (List.mem_cons_of_mem _ hz)) ?_
        have ho_le := le_listMax (f := fun z => (encOpt z).length) (hsub List.mem_cons_self)
        cases st with
        | none =>
          cases o with
          | none => simp [dedupNext, encOpt]
          | some x => simp only [dedupNext]; omega
        | some a =>
          cases o with
          | none => simp [dedupNext, encOpt]
          | some x =>
            simp only [dedupNext]
            split_ifs
            · have hlen_eq : (encOpt (some (a.1, (a.2.1 || x.2.1, a.2.2 || x.2.2)))).length =
                  (encOpt (some a)).length := by
                simp only [encOpt, encOption_some, List.length_cons, length_encPair, encBool_apply]
              omega
            · omega
    exact haux (p.2.take j) p.1 (List.take_subset j p.2) (by omega)
  obtain ⟨dsf, hsf⟩ := computableInO_streamFoldEmit (encA := encOpt) (encS := encOpt)
    (encB := encTaggedKey) hnext hemit
    (fun p => (encOpt p.1).length + listMax (fun o => (encOpt o).length) p.2 + 8)
    (fun p j _ => hst_bd p j)
    (fun p j hj => (le_listMax (f := fun o => (encOpt o).length) (List.getElem_mem hj)).trans
      (by omega))
  -- Build `(none, L.map some ++ [none])` in linear time
  obtain ⟨dm, hmap_some⟩ := computableInO_streamMap (encA := encTaggedKey) (encP := encUnit)
    (encB := encOpt) (f := fun q : Unit × TaggedKey => some q.2)
    ((optionSome encTaggedKey).comp (snd encUnit encTaggedKey))
  have hwrap_u : ComputableInO (fun L : List TaggedKey => ((), L))
      (encList encTaggedKey) (encPair encUnit (encList encTaggedKey))
      (fun L => (encList encTaggedKey L).length) (fun L => (encList encTaggedKey L).length) := by
    have hp := (ComputableInO.const (encIn := encList encTaggedKey) (encMid := encUnit) ()).prod
      (ComputableInO.id' (encMid := encList encTaggedKey))
    exact hp.mono 2 (fun _ => by omega) (fun _ => by omega)
  have hprep := (ComputableInO.const (encIn := encList encTaggedKey) (encMid := encOpt)
      (none : Option TaggedKey)).prod
    (ComputableInO.listAppend' (hmap_some.comp hwrap_u)
      (ComputableInO.const (encIn := encList encTaggedKey) (encMid := encList encOpt) [none]))
  let d := max dm dsf + 2
  refine ⟨d, ((hsf.comp hprep).of_enc_eq fun _ => rfl).mono (2 * 16 ^ d + 64)
    (fun L => ?_) (fun L => ?_)⟩
  all_goals
    dsimp only [Function.comp_apply]
    set A := (encList encTaggedKey L).length
    set M := listMax (fun r => (encTaggedKey r).length) L
    have hlm_opt : listMax (fun o => (encOpt o).length) (L.map some ++ [none]) ≤ M + 1 := by
      refine listMax_le fun o ho => ?_
      rcases List.mem_append.mp ho with h | h
      · rcases List.mem_map.mp h with ⟨r, hr, rfl⟩
        rw [show encOpt (some r) = true :: encTaggedKey r from rfl, List.length_cons]
        have := le_listMax (f := fun r => (encTaggedKey r).length) hr
        omega
      · rw [List.mem_singleton.mp h]
        simp [encOpt]
    have hmap_enc : (encList encOpt (L.map some)).length ≤ A + 2 * L.length := by
      have haux : ∀ xs : List TaggedKey,
          (encList encOpt (xs.map some)).length ≤
            (encList encTaggedKey xs).length + 2 * xs.length := by
        intro xs
        induction xs with
        | nil => simp
        | cons r xs ih =>
          rw [List.map_cons, encList_cons, encList_cons, List.length_append, List.length_append,
            length_frame, length_frame, show encOpt (some r) = true :: encTaggedKey r from rfl,
            List.length_cons, List.length_cons]
          omega
      exact haux L
    have hlist_opt : (encList encOpt (L.map some ++ [none])).length ≤ 2 * A + 2 * L.length + 4 := by
      rw [encList_append, List.length_append, encList_cons, encList_nil, List.length_append,
        length_frame, List.length_nil, show encOpt none = [] from rfl, List.length_nil]
      omega
    have hlen_opt : (L.map some ++ [none]).length = L.length + 1 := by simp
    have hlen_le_A : L.length ≤ A := length_le_length_encList encTaggedKey L
    rw [length_encPair, length_encPair]
    dsimp only [Prod.fst, Prod.snd]
    rw [encUnit_apply, List.length_nil, Nat.mul_zero, zero_add, zero_add,
      show encOpt none = [] from rfl, List.length_nil, Nat.mul_zero, zero_add, zero_add,
      show L.map (fun a => some a) = L.map some from rfl, hlen_opt]
    have hpow_m : (M + 1) ^ dm ≤ (M + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have harg_sf : listMax (fun o => (encOpt o).length) (L.map some ++ [none]) + 8 + 1 ≤
        10 * (M + 1) := by omega
    have hpow_sf : (listMax (fun o => (encOpt o).length) (L.map some ++ [none]) + 8 + 1) ^ dsf ≤
        10 ^ dsf * (M + 1) ^ d := by
      calc _ ≤ (10 * (M + 1)) ^ dsf := Nat.pow_le_pow_left harg_sf dsf
        _ = 10 ^ dsf * (M + 1) ^ dsf := Nat.mul_pow _ _ _
        _ ≤ 10 ^ dsf * (M + 1) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    have h10_le : 10 ^ dsf ≤ 16 ^ d :=
      (Nat.pow_le_pow_left (by decide : 10 ≤ 16) dsf).trans
        (Nat.pow_le_pow_right (by decide : 1 ≤ 16) (by omega))
    have hsf_term : (L.length + 1 + 1) *
        (listMax (fun o => (encOpt o).length) (L.map some ++ [none]) + 8 + 1) ^ dsf ≤
        2 * 16 ^ d * ((L.length + 1) * (M + 1) ^ d) := by
      have h2 : L.length + 1 + 1 ≤ 2 * (L.length + 1) := by omega
      calc _ ≤ (2 * (L.length + 1)) * (16 ^ d * (M + 1) ^ d) :=
            Nat.mul_le_mul h2 (hpow_sf.trans (Nat.mul_le_mul_right _ h10_le))
        _ = 2 * 16 ^ d * ((L.length + 1) * (M + 1) ^ d) := by ring
    have hm_term : (L.length + 1) * (M + 1) ^ dm ≤ (L.length + 1) * (M + 1) ^ d :=
      Nat.mul_le_mul_left _ hpow_m
    set K := 2 * 16 ^ d + 64
    set B := (L.length + 1) * (M + 1) ^ d
    have hK_A : 24 * A ≤ K * A :=
      Nat.mul_le_mul_right A ((by decide : 24 ≤ 64).trans (Nat.le_add_left 64 _))
    have hK_B : (2 * 16 ^ d + 4) * B ≤ K * B :=
      Nat.mul_le_mul_right B (by dsimp [K]; omega)
    have hK_1 : 32 ≤ K := (by decide : 32 ≤ 64).trans (Nat.le_add_left 64 _)
    have hB_split : (2 * 16 ^ d + 4) * B = 2 * 16 ^ d * B + 4 * B := by ring
    have hdist : K * (A + B + 1) = K * A + K * B + K := by ring
    have hnone_enc : (encList encOpt [none]).length = 1 := by
      rw [encList_cons, encList_nil, List.length_append, length_frame,
        show encOpt none = [] from rfl, List.length_nil]
    omega

/-! ### Multi-tape complexity of `alignFamilies` -/

private theorem radixStep_length_le (L : List TaggedKey) : (radixStep L).length ≤ L.length := by
  dsimp only [radixStep]
  rw [List.length_append]
  induction L with
  | nil => simp
  | cons r xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append,
      List.length_cons]
    have h1 : (if (r.1.getLast? == some false) = true then [(rotR r.1, r.2)] else []).length +
        (if (r.1.getLast? == some true) = true then [(rotR r.1, r.2)] else []).length ≤ 1 := by
      cases r.1.getLast? with
      | none => simp
      | some b => cases b <;> simp
    omega

private theorem radixStep_mem_key_length {L : List TaggedKey} {r : TaggedKey}
    (hr : r ∈ radixStep L) : ∃ r0 ∈ L, r.1.length = r0.1.length := by
  dsimp only [radixStep] at hr
  rcases List.mem_append.mp hr with h | h
  · rcases List.mem_flatMap.mp h with ⟨r0, hr0, hmem⟩
    split_ifs at hmem
    · rw [List.mem_singleton.mp hmem]; exact ⟨r0, hr0, length_rotR _⟩
    · exact absurd hmem List.not_mem_nil
  · rcases List.mem_flatMap.mp h with ⟨r0, hr0, hmem⟩
    split_ifs at hmem
    · rw [List.mem_singleton.mp hmem]; exact ⟨r0, hr0, length_rotR _⟩
    · exact absurd hmem List.not_mem_nil

private theorem iterate_radixStep_bounds (L : List TaggedKey) (k : ℕ) :
    (radixStep^[k] L).length ≤ L.length ∧
    ∀ r ∈ radixStep^[k] L, ∃ r0 ∈ L, r.1.length = r0.1.length := by
  induction k with
  | zero => exact ⟨le_rfl, fun r hr => ⟨r, hr, rfl⟩⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(radixStep_length_le _).trans ih.1, fun r hr => ?_⟩
    obtain ⟨r1, hr1, hlen1⟩ := radixStep_mem_key_length hr
    obtain ⟨r0, hr0, hlen0⟩ := ih.2 r1 hr1
    exact ⟨r0, hr0, hlen1.trans hlen0⟩

private theorem length_encTaggedKey_eq (r : TaggedKey) :
    (encTaggedKey r).length = 2 * r.1.length + 5 :=
  length_encTaggedKey r

private theorem computableInO_tagList (t : Bool × Bool) :
    ∃ d, ComputableInO (fun F : List (List Bool) => F.map fun bs => (bs, t))
      (encList encBits) (encList encTaggedKey)
      (fun F => (encList encBits F).length + (F.length + 1) * (listMax List.length F + 1) ^ d)
      (fun F => (encList encBits F).length + (F.length + 1) * (listMax List.length F + 1) ^ d) := by
  obtain ⟨dm, hm⟩ := computableInO_streamMap (encA := encBits) (encP := encUnit)
    (encB := encTaggedKey) (f := fun q : Unit × List Bool => (q.2, t))
    ((snd encUnit encBits).prod (const t))
  have hwrap : ComputableInO (fun F : List (List Bool) => ((), F))
      (encList encBits) (encPair encUnit (encList encBits))
      (fun F => (encList encBits F).length) (fun F => (encList encBits F).length) := by
    have hp := (ComputableInO.const (encIn := encList encBits) (encMid := encUnit) ()).prod
      (ComputableInO.id' (encMid := encList encBits))
    exact hp.mono 2 (fun _ => by omega) (fun _ => by omega)
  refine ⟨dm, ((hm.comp hwrap).of_enc_eq fun _ => rfl).mono 4 (fun F => ?_) (fun F => ?_)⟩
  all_goals
    dsimp only [Function.comp_apply]
    rw [length_encPair, encUnit_apply, List.length_nil, Nat.mul_zero, zero_add, zero_add]
    dsimp only [Prod.snd]
    have hlm : listMax (fun bs => (encBits bs).length) F = listMax List.length F := rfl
    rw [hlm]
    omega

/-- Multi-tape complexity of `alignFamilies`: aligning `(F₁, F₂)` onto `lexBounded n s` takes
time and space
`O((∑_{i ≤ s} C(n, i) + |F₁| + |F₂| + 1) * (n + s + maxLen(F₁) + maxLen(F₂) + 1) ^ d)`. -/
theorem computableInO_alignFamilies :
    ∃ d, ComputableInO
      (fun q : (ℕ × ℕ) × (List (List Bool) × List (List Bool)) =>
        alignFamilies q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encUnary encUnary) (encPair (encList encBits) (encList encBits)))
      (encList encTaggedKey)
      (fun q =>
        ((∑ i ∈ Finset.range (q.1.2 + 1), q.1.1.choose i) + q.2.1.length + q.2.2.length + 1) *
          (q.1.1 + q.1.2 + listMax List.length q.2.1 + listMax List.length q.2.2 + 1) ^ d)
      (fun q =>
        ((∑ i ∈ Finset.range (q.1.2 + 1), q.1.1.choose i) + q.2.1.length + q.2.2.length + 1) *
          (q.1.1 + q.1.2 + listMax List.length q.2.1 + listMax List.length q.2.2 + 1) ^ d) := by
  let encIn := encPair (encPair encUnary encUnary) (encPair (encList encBits) (encList encBits))
  obtain ⟨dlex, hlex0⟩ := computableInO_lexBounded
  obtain ⟨dt0, htag0⟩ := computableInO_tagList (false, false)
  obtain ⟨dt1, htag1⟩ := computableInO_tagList (true, false)
  obtain ⟨dt2, htag2⟩ := computableInO_tagList (false, true)
  obtain ⟨dr, hrad⟩ := computableInO_radixStep
  obtain ⟨dd, hded⟩ := computableInO_dedupMerge
  obtain ⟨Tn0, Sn0, hTn0, hSn0, hunary⟩ := unary_to_binary.exists_computableInO
  have hpoly_n : PolyBounded (fun n : ℕ => (encUnary n).length)
      (fun n => Tn0 n + Sn0 n + ((encNat n).length + 1) ^ 2 + (encNat n).length) := by
    growth_poly
  obtain ⟨cn, en, hcn⟩ := hpoly_n.exists_le
  have hn := hunary.comp ((ComputableInO.fst encUnary encUnary).comp
    (ComputableInO.fst (encPair encUnary encUnary) (encPair (encList encBits) (encList encBits))))
  have hbase := htag0.comp (hlex0.comp
    (ComputableInO.fst (encPair encUnary encUnary) (encPair (encList encBits) (encList encBits))))
  have hL1 := htag1.comp ((ComputableInO.fst (encList encBits) (encList encBits)).comp
    (ComputableInO.snd (encPair encUnary encUnary) (encPair (encList encBits) (encList encBits))))
  have hL2 := htag2.comp ((ComputableInO.snd (encList encBits) (encList encBits)).comp
    (ComputableInO.snd (encPair encUnary encUnary) (encPair (encList encBits) (encList encBits))))
  have hinit := ComputableInO.listAppend' (ComputableInO.listAppend' hbase hL1) hL2
  let S : (ℕ × ℕ) × (List (List Bool) × List (List Bool)) → ℕ := fun q =>
    (∑ i ∈ Finset.range (q.1.2 + 1), q.1.1.choose i) + q.2.1.length + q.2.2.length + 1
  let W : (ℕ × ℕ) × (List (List Bool) × List (List Bool)) → ℕ := fun q =>
    q.1.1 + q.1.2 + listMax List.length q.2.1 + listMax List.length q.2.2 + 1
  let initFn : (ℕ × ℕ) × (List (List Bool) × List (List Bool)) → List TaggedKey := fun q =>
    (lexBounded q.1.1 q.1.2).map (fun bs => (bs, (false, false))) ++
      q.2.1.map (fun bs => (bs, (true, false))) ++
      q.2.2.map (fun bs => (bs, (false, true)))
  have hinit_len : ∀ q, (initFn q).length ≤ S q := by
    intro q
    simp only [initFn, S, List.length_append, List.length_map, length_lexBounded]
    omega
  have hinit_key : ∀ q, ∀ r ∈ initFn q, r.1.length ≤ W q := by
    intro q r hr
    simp only [initFn, List.mem_append, List.mem_map] at hr
    rcases hr with (⟨bs, hbs, rfl⟩ | ⟨bs, hbs, rfl⟩) | ⟨bs, hbs, rfl⟩
    · have := (mem_lexBounded_iff.mp hbs).1; dsimp [W]; omega
    · have := le_listMax (f := List.length) hbs; dsimp [W]; omega
    · have := le_listMax (f := List.length) hbs; dsimp [W]; omega
  have hiter_props : ∀ q k,
      (radixStep^[k] (initFn q)).length ≤ S q ∧
      listMax (fun r => (encTaggedKey r).length) (radixStep^[k] (initFn q)) ≤ 7 * W q ∧
      (encList encTaggedKey (radixStep^[k] (initFn q))).length ≤ 15 * S q * W q := by
    intro q k
    obtain ⟨hlen, hmem⟩ := iterate_radixStep_bounds (initFn q) k
    have hlen' : (radixStep^[k] (initFn q)).length ≤ S q := hlen.trans (hinit_len q)
    have hmax : listMax (fun r => (encTaggedKey r).length) (radixStep^[k] (initFn q)) ≤
        7 * W q := by
      refine listMax_le fun r hr => ?_
      obtain ⟨r0, hr0, heq⟩ := hmem r hr
      have hk0 := hinit_key q r0 hr0
      rw [length_encTaggedKey_eq, heq]
      dsimp only [W] at hk0 ⊢
      omega
    have henc : (encList encTaggedKey (radixStep^[k] (initFn q))).length ≤ 15 * S q * W q := by
      have h1 := length_encList_le encTaggedKey (radixStep^[k] (initFn q)) (b := 7 * W q)
        fun r hr => (le_listMax (f := fun r => (encTaggedKey r).length) hr).trans hmax
      have hW1 : 1 ≤ W q := by dsimp [W]; omega
      have h2 : 2 * (7 * W q) + 1 ≤ 15 * W q := by omega
      calc _ ≤ (radixStep^[k] (initFn q)).length * (2 * (7 * W q) + 1) := h1
        _ ≤ S q * (15 * W q) := Nat.mul_le_mul hlen' h2
        _ = 15 * S q * W q := by ring
    exact ⟨hlen', hmax, henc⟩
  let R : (ℕ × ℕ) × (List (List Bool) × List (List Bool)) → ℕ := fun q =>
    2 * 8 ^ dr * S q * (W q) ^ (dr + 1) + 15 * S q * W q
  have hiter_bd : ∀ q k, k ≤ q.1.1 →
      let st := radixStep^[k] (initFn q)
      (encList encTaggedKey st).length ≤ R q ∧
      (encList encTaggedKey st).length +
        (st.length + 1) * (listMax (fun r => (encTaggedKey r).length) st + 1) ^ dr ≤ R q := by
    intro q k _
    obtain ⟨hlen, hmax, henc⟩ := hiter_props q k
    have hS1 : 1 ≤ S q := by dsimp [S]; omega
    have hW1 : 1 ≤ W q := by dsimp [W]; omega
    have hpow : (listMax (fun r => (encTaggedKey r).length) (radixStep^[k] (initFn q)) + 1) ^ dr ≤
        8 ^ dr * (W q) ^ dr := by
      calc _ ≤ (8 * W q) ^ dr := Nat.pow_le_pow_left (by omega) dr
        _ = 8 ^ dr * (W q) ^ dr := Nat.mul_pow _ _ _
    have hterm : ((radixStep^[k] (initFn q)).length + 1) *
        (listMax (fun r => (encTaggedKey r).length) (radixStep^[k] (initFn q)) + 1) ^ dr ≤
        2 * 8 ^ dr * S q * (W q) ^ (dr + 1) := by
      have hpow1 : (W q) ^ dr ≤ (W q) ^ (dr + 1) := Nat.pow_le_pow_right hW1 (Nat.le_succ _)
      calc _ ≤ (2 * S q) * (8 ^ dr * (W q) ^ (dr + 1)) :=
            Nat.mul_le_mul (by omega) (hpow.trans (Nat.mul_le_mul_left _ hpow1))
        _ = 2 * 8 ^ dr * S q * (W q) ^ (dr + 1) := by ring
    refine ⟨henc.trans (Nat.le_add_left _ _), ?_⟩
    dsimp only [R]
    omega
  have hit := ComputableInO.iterate hn hinit hrad (R := R) (Q := R) (B := R)
    (fun q k hk => (hiter_bd q k hk).2)
    (fun q k hk => (hiter_bd q k hk).2)
    (fun q k hk => (hiter_bd q k hk).1)
  have hfull := hded.comp hit
  let d := max (max (max (max dlex dt0) (max dt1 dt2)) (max (dr + 2) (dd + 1))) (en + 2)
  refine ⟨d, (hfull.of_enc_eq fun _ => rfl).mono (8 * 8 ^ d + 4 * cn + 256)
    (fun q => ?_) (fun q => ?_)⟩
  all_goals
    dsimp only [Function.comp_apply]
    have hS1 : 1 ≤ S q := by dsimp [S]; omega
    have hW1 : 1 ≤ W q := by dsimp [W]; omega
    have hW_pow1 : W q ≤ (W q) ^ d := Nat.le_self_pow (by omega) _
    have hSW_le : S q * W q ≤ S q * (W q) ^ d := Nat.mul_le_mul_left _ hW_pow1
    have hF1_enc : (encList encBits q.2.1).length ≤ 3 * (S q * W q) := by
      have h1 := length_encList_le encBits q.2.1 (b := listMax List.length q.2.1)
        fun bs hbs => le_listMax (f := List.length) hbs
      have h2 : q.2.1.length ≤ S q := by dsimp [S]; omega
      have h3 : 2 * listMax List.length q.2.1 + 1 ≤ 3 * W q := by dsimp [W]; omega
      calc _ ≤ S q * (3 * W q) := h1.trans (Nat.mul_le_mul h2 h3)
        _ = 3 * (S q * W q) := by ring
    have hF2_enc : (encList encBits q.2.2).length ≤ 3 * (S q * W q) := by
      have h1 := length_encList_le encBits q.2.2 (b := listMax List.length q.2.2)
        fun bs hbs => le_listMax (f := List.length) hbs
      have h2 : q.2.2.length ≤ S q := by dsimp [S]; omega
      have h3 : 2 * listMax List.length q.2.2 + 1 ≤ 3 * W q := by dsimp [W]; omega
      calc _ ≤ S q * (3 * W q) := h1.trans (Nat.mul_le_mul h2 h3)
        _ = 3 * (S q * W q) := by ring
    have hlex_enc : (encList encBits (lexBounded q.1.1 q.1.2)).length ≤ 3 * (S q * W q) := by
      have h1 := length_encList_le encBits (lexBounded q.1.1 q.1.2) (b := q.1.1)
        fun bs hbs => by simp [(mem_lexBounded_iff.mp hbs).1]
      have h2 : (lexBounded q.1.1 q.1.2).length ≤ S q := by
        rw [length_lexBounded]; dsimp [S]; omega
      have h3 : 2 * q.1.1 + 1 ≤ 3 * W q := by dsimp [W]; omega
      calc _ ≤ S q * (3 * W q) := h1.trans (Nat.mul_le_mul h2 h3)
        _ = 3 * (S q * W q) := by ring
    have hpair_ns : (encPair encUnary encUnary q.1).length ≤ 3 * W q := by
      rw [length_encPair, encUnary_apply, encUnary_apply, List.length_replicate,
        List.length_replicate]
      dsimp [W]; omega
    have hpair_F : (encPair (encList encBits) (encList encBits) q.2).length ≤ 10 * (S q * W q) := by
      rw [length_encPair]
      have hSW1 : 1 ≤ S q * W q := Nat.mul_pos hS1 hW1
      omega
    have hIn_enc : (encIn q).length ≤ 17 * (S q * W q) := by
      dsimp only [encIn]
      rw [length_encPair]
      have hW_SW : W q ≤ S q * W q := Nat.le_mul_of_pos_left _ hS1
      have hSW1 : 1 ≤ S q * W q := Nat.mul_pos hS1 hW1
      omega
    have htag_enc : ∀ (t : Bool × Bool) (F : List (List Bool)),
        F.length ≤ S q → listMax List.length F ≤ W q →
        (encList encTaggedKey (F.map fun bs => (bs, t))).length ≤ 15 * (S q * W q) := by
      intro t F hFl hFm
      have h1 := length_encList_le encTaggedKey (F.map fun bs => (bs, t)) (b := 7 * W q)
        fun r hr => by
          rcases List.mem_map.mp hr with ⟨bs, hbs, rfl⟩
          rw [length_encTaggedKey_eq]
          dsimp only [Prod.fst]
          have := (le_listMax (f := List.length) hbs).trans hFm
          omega
      rw [List.length_map] at h1
      calc _ ≤ S q * (15 * W q) := h1.trans (Nat.mul_le_mul hFl (by omega))
        _ = 15 * (S q * W q) := by ring
    have hlm_lex : listMax List.length (lexBounded q.1.1 q.1.2) ≤ W q :=
      listMax_le fun bs hbs => by rw [(mem_lexBounded_iff.mp hbs).1]; dsimp [W]; omega
    have hbase_enc : (encList encTaggedKey
        ((lexBounded q.1.1 q.1.2).map fun bs => (bs, (false, false)))).length ≤
        15 * (S q * W q) :=
      htag_enc _ _ (by rw [length_lexBounded]; dsimp [S]; omega) hlm_lex
    have hL1_enc : (encList encTaggedKey (q.2.1.map fun bs => (bs, (true, false)))).length ≤
        15 * (S q * W q) :=
      htag_enc _ _ (by dsimp [S]; omega) (by dsimp [W]; omega)
    have hL2_enc : (encList encTaggedKey (q.2.2.map fun bs => (bs, (false, true)))).length ≤
        15 * (S q * W q) :=
      htag_enc _ _ (by dsimp [S]; omega) (by dsimp [W]; omega)
    have hbL1_enc : (encList encTaggedKey
        ((lexBounded q.1.1 q.1.2).map (fun bs => (bs, (false, false))) ++
          q.2.1.map (fun bs => (bs, (true, false))))).length ≤ 30 * (S q * W q) := by
      rw [encList_append, List.length_append]; omega
    have hlex_term : (∑ i ∈ Finset.range (q.1.2 + 1), q.1.1.choose i) * (q.1.1 + q.1.2 + 1) ^ dlex ≤
        S q * (W q) ^ d :=
      Nat.mul_le_mul (by dsimp [S]; omega)
        ((Nat.pow_le_pow_left (by dsimp [W]; omega) dlex).trans
          (Nat.pow_le_pow_right hW1 (by omega)))
    have ht0_term : ((lexBounded q.1.1 q.1.2).length + 1) *
        (listMax List.length (lexBounded q.1.1 q.1.2) + 1) ^ dt0 ≤ 2 * S q * (W q) ^ d := by
      have h1 : (lexBounded q.1.1 q.1.2).length + 1 ≤ 2 * S q := by
        rw [length_lexBounded]; dsimp [S]; omega
      have h2 : (listMax List.length (lexBounded q.1.1 q.1.2) + 1) ^ dt0 ≤ (W q) ^ d := by
        have hlm1 : listMax List.length (lexBounded q.1.1 q.1.2) + 1 ≤ W q := by
          have : listMax List.length (lexBounded q.1.1 q.1.2) ≤ q.1.1 :=
            listMax_le fun bs hbs => (mem_lexBounded_iff.mp hbs).1.le
          dsimp [W]; omega
        exact (Nat.pow_le_pow_left hlm1 dt0).trans (Nat.pow_le_pow_right hW1 (by omega))
      exact (Nat.mul_le_mul h1 h2).trans_eq (by ring)
    have ht1_term : (q.2.1.length + 1) * (listMax List.length q.2.1 + 1) ^ dt1 ≤
        2 * S q * (W q) ^ d := by
      have h1 : q.2.1.length + 1 ≤ 2 * S q := by dsimp [S]; omega
      have h2 : (listMax List.length q.2.1 + 1) ^ dt1 ≤ (W q) ^ d :=
        (Nat.pow_le_pow_left (by dsimp [W]; omega) dt1).trans
          (Nat.pow_le_pow_right hW1 (by omega))
      exact (Nat.mul_le_mul h1 h2).trans_eq (by ring)
    have ht2_term : (q.2.2.length + 1) * (listMax List.length q.2.2 + 1) ^ dt2 ≤
        2 * S q * (W q) ^ d := by
      have h1 : q.2.2.length + 1 ≤ 2 * S q := by dsimp [S]; omega
      have h2 : (listMax List.length q.2.2 + 1) ^ dt2 ≤ (W q) ^ d :=
        (Nat.pow_le_pow_left (by dsimp [W]; omega) dt2).trans
          (Nat.pow_le_pow_right hW1 (by omega))
      exact (Nat.mul_le_mul h1 h2).trans_eq (by ring)
    have hn_poly : Tn0 q.1.1 + Sn0 q.1.1 + ((encNat q.1.1).length + 1) ^ 2 +
        (encNat q.1.1).length ≤ cn * (W q) ^ en := by
      have h1 := hcn q.1.1
      rw [encUnary_apply, List.length_replicate] at h1
      exact h1.trans (Nat.mul_le_mul_left cn (Nat.pow_le_pow_left (by dsimp [W]; omega) en))
    have hn_mul : (q.1.1 + 1) * ((encNat q.1.1).length + 1) ^ 2 ≤ cn * S q * (W q) ^ d := by
      have h1 : ((encNat q.1.1).length + 1) ^ 2 ≤ cn * (W q) ^ en := by omega
      have h2 : (q.1.1 + 1) * (W q) ^ en ≤ (W q) ^ d := by
        calc (q.1.1 + 1) * (W q) ^ en
            ≤ W q * (W q) ^ en := Nat.mul_le_mul_right _ (by dsimp [W]; omega)
          _ = (W q) ^ (en + 1) := (pow_succ' _ _).symm
          _ ≤ (W q) ^ d := Nat.pow_le_pow_right hW1 (by omega)
      calc (q.1.1 + 1) * ((encNat q.1.1).length + 1) ^ 2
          ≤ (q.1.1 + 1) * (cn * (W q) ^ en) := Nat.mul_le_mul_left _ h1
        _ = cn * ((q.1.1 + 1) * (W q) ^ en) := by ring
        _ ≤ cn * (W q) ^ d := Nat.mul_le_mul_left _ h2
        _ ≤ cn * (W q) ^ d * S q := Nat.le_mul_of_pos_right _ hS1
        _ = cn * S q * (W q) ^ d := by ring
    have hn_lin : Tn0 q.1.1 + Sn0 q.1.1 + (encNat q.1.1).length ≤ cn * S q * (W q) ^ d := by
      have h1 : Tn0 q.1.1 + Sn0 q.1.1 + (encNat q.1.1).length ≤ cn * (W q) ^ en := by omega
      have h2 : (W q) ^ en ≤ (W q) ^ d := Nat.pow_le_pow_right hW1 (by omega)
      calc _ ≤ cn * (W q) ^ d := h1.trans (Nat.mul_le_mul_left _ h2)
        _ ≤ cn * (W q) ^ d * S q := Nat.le_mul_of_pos_right _ hS1
        _ = cn * S q * (W q) ^ d := by ring
    have hR_mul : (q.1.1 + 1) * R q ≤ (2 * 8 ^ d + 15) * (S q * (W q) ^ d) := by
      dsimp only [R]
      have h8 : 8 ^ dr ≤ 8 ^ d := Nat.pow_le_pow_right (by decide : 1 ≤ 8) (by omega)
      have hp1 : (q.1.1 + 1) * (W q) ^ (dr + 1) ≤ (W q) ^ d := by
        calc (q.1.1 + 1) * (W q) ^ (dr + 1)
            ≤ W q * (W q) ^ (dr + 1) := Nat.mul_le_mul_right _ (by dsimp [W]; omega)
          _ = (W q) ^ (dr + 2) := (pow_succ' _ _).symm
          _ ≤ (W q) ^ d := Nat.pow_le_pow_right hW1 (by omega)
      have hp2 : (q.1.1 + 1) * W q ≤ (W q) ^ d := by
        calc (q.1.1 + 1) * W q ≤ W q * W q := Nat.mul_le_mul_right _ (by dsimp [W]; omega)
          _ = (W q) ^ 2 := (sq _).symm
          _ ≤ (W q) ^ d := Nat.pow_le_pow_right hW1 (by omega)
      have ha : (q.1.1 + 1) * (2 * 8 ^ dr * S q * (W q) ^ (dr + 1)) ≤
          2 * 8 ^ d * (S q * (W q) ^ d) := by
        calc _ = 2 * 8 ^ dr * S q * ((q.1.1 + 1) * (W q) ^ (dr + 1)) := by ring
          _ ≤ 2 * 8 ^ d * S q * (W q) ^ d :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h8)) hp1
          _ = 2 * 8 ^ d * (S q * (W q) ^ d) := by ring
      have hb : (q.1.1 + 1) * (15 * S q * W q) ≤ 15 * (S q * (W q) ^ d) := by
        calc _ = 15 * S q * ((q.1.1 + 1) * W q) := by ring
          _ ≤ 15 * S q * (W q) ^ d := Nat.mul_le_mul_left _ hp2
          _ = 15 * (S q * (W q) ^ d) := by ring
      calc (q.1.1 + 1) * (2 * 8 ^ dr * S q * (W q) ^ (dr + 1) + 15 * S q * W q)
          = (q.1.1 + 1) * (2 * 8 ^ dr * S q * (W q) ^ (dr + 1)) +
              (q.1.1 + 1) * (15 * S q * W q) := by ring
        _ ≤ 2 * 8 ^ d * (S q * (W q) ^ d) + 15 * (S q * (W q) ^ d) := Nat.add_le_add ha hb
        _ = (2 * 8 ^ d + 15) * (S q * (W q) ^ d) := by ring
    have hR_le : R q ≤ (2 * 8 ^ d + 15) * (S q * (W q) ^ d) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hR_mul
    obtain ⟨hfin_len, hfin_max, hfin_enc⟩ := hiter_props q q.1.1
    have hfin_enc' : (encList encTaggedKey (radixStep^[q.1.1] (initFn q))).length ≤
        15 * (S q * W q) := by simpa [mul_assoc] using hfin_enc
    have hded_term : ((radixStep^[q.1.1] (initFn q)).length + 1) *
        (listMax (fun r => (encTaggedKey r).length) (radixStep^[q.1.1] (initFn q)) + 1) ^ dd ≤
        2 * 8 ^ d * (S q * (W q) ^ d) := by
      have h8 : 8 ^ dd ≤ 8 ^ d := Nat.pow_le_pow_right (by decide : 1 ≤ 8) (by omega)
      have hpow : (listMax (fun r => (encTaggedKey r).length)
          (radixStep^[q.1.1] (initFn q)) + 1) ^ dd ≤ 8 ^ d * (W q) ^ d := by
        calc _ ≤ (8 * W q) ^ dd := Nat.pow_le_pow_left (by omega) dd
          _ = 8 ^ dd * (W q) ^ dd := Nat.mul_pow _ _ _
          _ ≤ 8 ^ d * (W q) ^ d := Nat.mul_le_mul h8 (Nat.pow_le_pow_right hW1 (by omega))
      calc _ ≤ (2 * S q) * (8 ^ d * (W q) ^ d) := Nat.mul_le_mul (by omega) hpow
        _ = 2 * 8 ^ d * (S q * (W q) ^ d) := by ring
    dsimp only [initFn] at hfin_enc' hded_term
    set M := S q * (W q) ^ d
    set K := 8 * 8 ^ d + 4 * cn + 256
    have hK_M : (6 * 8 ^ d + 2 * cn + 200) * M ≤ K * M :=
      Nat.mul_le_mul_right M (by dsimp [K]; omega)
    have hM_expand : (6 * 8 ^ d + 2 * cn + 200) * M =
        6 * 8 ^ d * M + 2 * cn * M + 200 * M := by ring
    have h2R : 2 * ((q.1.1 + 1) * R q) ≤ (4 * 8 ^ d + 30) * M := by
      have := Nat.mul_le_mul_left 2 hR_mul
      linarith
    have h2R' : (4 * 8 ^ d + 30) * M = 4 * 8 ^ d * M + 30 * M := by ring
    have hmul_dist : K * (M + 1) = K * M + K := by ring
    have h2R_s : R q + R q ≤ (4 * 8 ^ d + 30) * M := by
      have := Nat.mul_le_mul_left 2 hR_le
      linarith
    have hW_M : W q ≤ M := by
      calc W q ≤ S q * W q := Nat.le_mul_of_pos_left _ hS1
        _ ≤ M := hSW_le
    have hcn_M : cn * S q * (W q) ^ d = cn * M := by ring
    have ht_M : 2 * S q * (W q) ^ d = 2 * M := by ring
    have hprod_mul : (q.1.1 + 1) * (R q + R q + ((encNat q.1.1).length + 1) ^ 2) =
        2 * ((q.1.1 + 1) * R q) + (q.1.1 + 1) * ((encNat q.1.1).length + 1) ^ 2 := by ring
    have h8_add : 2 * 8 ^ d * M + 4 * 8 ^ d * M = 6 * 8 ^ d * M := by ring
    have hcn_add : 2 * cn * M = cn * M + cn * M := by ring
    have hlex_eq : (encPair (encPair encUnary encUnary)
        (encPair (encList encBits) (encList encBits)) q).length = (encIn q).length := rfl
    omega

end Papers.arxiv_2607_27159
