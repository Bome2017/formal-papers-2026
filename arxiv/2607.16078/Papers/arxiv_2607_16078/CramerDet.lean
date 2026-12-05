module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Bounded Tuple Enumeration and Exact Integer Determinant

This module provides the exact integer determinant and bounded-tuple enumeration layer used by
`CramerLP.lean` to solve visibility-bounded Stackelberg Vertex Cover LPs in polynomial time on
unary-padded inputs (`VisibilityFPT.lean`):

* `boundedTuples bound len budget`: enumerates tuples of length `len` over `{0, …, bound - 1}`
  with hard size cap `budget`, proved `ComputableInPolyTime` uniformly in `(bound, len, budget)`
  encoded in unary (`encUnary`), and exact whenever `bound ^ len ≤ budget`.
* `allPerms k budget`, `permSignInt k σ`, and `listDet k perms mat`: exact Leibniz determinant
  over binary-encoded integers `encIntBin`, proved `ComputableInPolyTime` and equal to
  `Matrix.det` whenever `k ^ k ≤ budget`.

## Main definitions

* `Papers.arxiv_2607_16078.boundedTuplesStep`, `boundedTuples`.
* `Papers.arxiv_2607_16078.isPermBool`, `allPerms`, `permSignInt`, `listDet`.

## Main results

* `Papers.arxiv_2607_16078.computableInPolyTime_boundedTuples`, `mem_boundedTuples_iff`,
  `nodup_boundedTuples`.
* `Papers.arxiv_2607_16078.computableInPolyTime_allPerms`,
  `computableInPolyTime_permSignInt`, `computableInPolyTime_listDet`.
* `Papers.arxiv_2607_16078.listDet_eq_matrix_det`.
-/

public section

namespace Papers.arxiv_2607_16078

open scoped BigOperators
open Turing.MultiTapeTM ComputableInPolyTime

section BoundedTuples

/-- One Cartesian-product expansion step with hard cap `budget` on the number of tuples. -/
@[expose] def boundedTuplesStep (bound budget : ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  (acc.flatMap fun t => (List.range bound).map fun x => x :: t).take budget

/-- Enumerate tuples of length `len` with entries in `0, …, bound - 1`, capped at `budget`
entries per step so encoded size stays polynomial uniformly on all inputs. -/
@[expose] def boundedTuples (bound len budget : ℕ) : List (List ℕ) :=
  (boundedTuplesStep bound budget)^[len] [[]]

private lemma pt_boundedTuplesStep :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => boundedTuplesStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encList encUnary)))
      (encList (encList encUnary)) := by
  let encP := encPair encUnary encUnary
  let encS := encList (encList encUnary)
  let encIn := encPair encP encS
  have hbound : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst encP encS)
  have hbudget : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst encP encS)
  have hacc : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => p.2) encIn encS :=
    ComputableInPolyTime.snd encP encS
  have hmap : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℕ)) × List ℕ =>
        (List.range q.1.1.1).map fun x => x :: q.2)
      (encPair encIn (encList encUnary)) encS := by
    let encQ := encPair encIn (encList encUnary)
    have hcons : ComputableInPolyTime
        (fun r : List ℕ × ℕ => r.2 :: r.1)
        (encPair (encList encUnary) encUnary) (encList encUnary) :=
      (ComputableInPolyTime.snd (encList encUnary) encUnary).cons'
        (ComputableInPolyTime.fst (encList encUnary) encUnary)
    exact ComputableInPolyTime.mapWith hcons
      (ComputableInPolyTime.snd encIn (encList encUnary))
      (ComputableInPolyTime.unary_range' (hbound.comp (ComputableInPolyTime.fst encIn _)))
  have hflat : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) =>
        p.2.flatMap fun t => (List.range p.1.1).map fun x => x :: t)
      encIn encS :=
    ComputableInPolyTime.flatMapWithInput
      (f := fun (p : (ℕ × ℕ) × List (List ℕ)) (t : List ℕ) =>
        (List.range p.1.1).map fun x => x :: t)
      hacc hmap
  exact (ComputableInPolyTime.listTakeWithInput hflat hbudget).of_enc_eq fun _ =>
    congrArg (encList (encList encUnary)) rfl

/-- Polynomial-time computability of `boundedTuples` with all three arguments in unary. -/
theorem computableInPolyTime_boundedTuples :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => boundedTuples p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encList encUnary)) := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  let encS := encList (encList encUnary)
  have hbound : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ encUnary)
  have hlen : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ encUnary)
  have hbudget : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ encUnary
  have hpar : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.2))
      encIn (encPair encUnary encUnary) := hbound.prod hbudget
  have hsz : PolyBounded (fun p => (encIn p).length)
      (fun p => (p.2 + 1) * (2 * (p.1.2 * (2 * p.1.1 + 1)) + 1)) := by
    have hb : PolyBounded (fun p => (encIn p).length) (fun p => p.1.1) :=
      hbound.polyBounded_length.mono fun p => by simp [encUnary_apply]
    have hl : PolyBounded (fun p => (encIn p).length) (fun p => p.1.2) :=
      hlen.polyBounded_length.mono fun p => by simp [encUnary_apply]
    have hB : PolyBounded (fun p => (encIn p).length) (fun p => p.2 + 1) :=
      (hbudget.polyBounded_length.mono fun p => by simp [encUnary_apply]).add (PolyBounded.const 1)
    exact hB.mul
      (((PolyBounded.const 2).mul (hl.mul (((PolyBounded.const 2).mul hb).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1))
  have hit := ComputableInPolyTime.iterateWith_spec
    (par := fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.2))
    (count := fun p : (ℕ × ℕ) × ℕ => p.1.2)
    (init := fun _ => ([[]] : List (List ℕ)))
    (step := fun par acc => boundedTuplesStep par.1 par.2 acc)
    hpar hlen (ComputableInPolyTime.const [[]]) pt_boundedTuplesStep
    (invariant := fun p i state =>
      state.length ≤ p.2 + 1 ∧ ∀ t ∈ state, t.length = i ∧ ∀ x ∈ t, x < p.1.1)
    (fun _ => ⟨by simp, fun t ht => by rw [List.mem_singleton] at ht; subst ht; simp⟩)
    (fun p i state _ hinv => by
      dsimp only
      refine ⟨?_, fun t ht => ?_⟩
      · have h1 : (boundedTuplesStep p.1.1 p.2 state).length ≤ p.2 := List.length_take_le _ _
        omega
      · have hmem := List.mem_of_mem_take ht
        rw [List.mem_flatMap] at hmem
        obtain ⟨t₀, ht₀, hmap⟩ := hmem
        rw [List.mem_map] at hmap
        obtain ⟨x, hx, rfl⟩ := hmap
        rw [List.mem_range] at hx
        obtain ⟨htLen, htLt⟩ := hinv.2 t₀ ht₀
        refine ⟨by simp [htLen], fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx
        · exact htLt y hy')
    hsz
    (fun p i state hi hinv => by
      have helem : ∀ t ∈ state, (encList encUnary t).length ≤ p.1.2 * (2 * p.1.1 + 1) := by
        intro t ht
        obtain ⟨htLen, htLt⟩ := hinv.2 t ht
        have hx : ∀ x ∈ t, (encUnary x).length ≤ p.1.1 := fun x hx => by
          simp only [encUnary_apply, List.length_replicate]; exact le_of_lt (htLt x hx)
        exact (length_encList_le encUnary t hx).trans
          (Nat.mul_le_mul (by omega) le_rfl)
      exact (length_encList_le (encList encUnary) state helem).trans
        (Nat.mul_le_mul_right _ hinv.1))
  exact hit.1.of_enc_eq fun _ => congrArg encS rfl

private lemma boundedTuples_spec (bound len budget : ℕ) (hcap : bound ^ len ≤ budget) :
    (boundedTuples bound len budget).length = bound ^ len ∧
    (boundedTuples bound len budget).Nodup ∧
    ∀ t : List ℕ, t ∈ boundedTuples bound len budget ↔ t.length = len ∧ ∀ x ∈ t, x < bound := by
  induction len generalizing budget with
  | zero =>
    simp only [boundedTuples, Function.iterate_zero_apply, List.length_singleton, pow_zero,
      List.nodup_singleton, List.mem_singleton, true_and]
    intro t
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ len ih =>
    rcases eq_or_ne bound 0 with rfl | hb
    · rw [boundedTuples, Function.iterate_succ_apply']
      have hfm : ∀ l : List (List ℕ), l.flatMap (fun _ => ([] : List (List ℕ))) = [] := fun l => by
        induction l <;> simp [*]
      simp only [boundedTuplesStep, List.range_zero, List.map_nil, hfm, List.take_nil,
        List.length_nil, zero_pow (Nat.succ_ne_zero len), List.nodup_nil, List.not_mem_nil,
        false_iff, not_and, not_forall, not_lt, true_and]
      intro t hlen
      cases t with
      | nil => simp at hlen
      | cons x _ => exact ⟨x, List.mem_cons_self, Nat.zero_le x⟩
    · have hpos : 1 ≤ bound := Nat.pos_of_ne_zero hb
      have hcapPrev : bound ^ len ≤ budget :=
        le_trans (Nat.pow_le_pow_right hpos (Nat.le_succ len)) hcap
      have hprev := ih budget hcapPrev
      rw [boundedTuples, Function.iterate_succ_apply']
      set prev := (boundedTuplesStep bound budget)^[len] [[]]
      have hprev' : prev.length = bound ^ len ∧ prev.Nodup ∧
          ∀ t : List ℕ, t ∈ prev ↔ t.length = len ∧ ∀ x ∈ t, x < bound := hprev
      have hflatLen : (prev.flatMap fun t => (List.range bound).map fun x => x :: t).length =
          bound ^ (len + 1) := by
        rw [List.length_flatMap]
        have hmap : prev.map (fun t => ((List.range bound).map fun x => x :: t).length) =
            List.replicate prev.length bound :=
          List.eq_replicate_iff.mpr ⟨by simp, fun n hn => by
            rw [List.mem_map] at hn
            obtain ⟨t, _, rfl⟩ := hn
            simp⟩
        rw [hmap, List.sum_replicate, smul_eq_mul, hprev'.1, pow_succ]
      have hstepEq : boundedTuplesStep bound budget prev =
          prev.flatMap fun t => (List.range bound).map fun x => x :: t := by
        dsimp only [boundedTuplesStep]
        exact List.take_of_length_le (hflatLen.le.trans hcap)
      rw [hstepEq]
      refine ⟨hflatLen, ?_, ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun t _ => (List.nodup_range).map (fun _ _ h => (List.cons.inj h).1), ?_⟩
        refine hprev'.2.1.imp ?_
        intro t₁ t₂ hne x hx₁ hx₂
        rw [List.mem_map] at hx₁ hx₂
        obtain ⟨a, _, rfl⟩ := hx₁
        obtain ⟨b, _, hab⟩ := hx₂
        exact hne (List.cons.inj hab).2.symm
      · intro t
        rw [List.mem_flatMap]
        constructor
        · rintro ⟨t₀, ht₀, hmem⟩
          rw [List.mem_map] at hmem
          obtain ⟨x, hx, rfl⟩ := hmem
          rw [List.mem_range] at hx
          obtain ⟨ht0Len, ht0Lt⟩ := (hprev'.2.2 t₀).mp ht₀
          refine ⟨by simp [ht0Len], fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hx
          · exact ht0Lt y hy'
        · rintro ⟨hlen, hlt⟩
          cases t with
          | nil => simp at hlen
          | cons x t₀ =>
            refine ⟨t₀, (hprev'.2.2 t₀).mpr ⟨by simpa using hlen,
              fun y hy => hlt y (List.mem_cons_of_mem _ hy)⟩, ?_⟩
            rw [List.mem_map]
            exact ⟨x, List.mem_range.mpr (hlt x List.mem_cons_self), rfl⟩

theorem mem_boundedTuples_iff {bound len budget : ℕ} (hcap : bound ^ len ≤ budget)
    {t : List ℕ} :
    t ∈ boundedTuples bound len budget ↔ t.length = len ∧ ∀ x ∈ t, x < bound :=
  (boundedTuples_spec bound len budget hcap).2.2 t

theorem nodup_boundedTuples {bound len budget : ℕ} (hcap : bound ^ len ≤ budget) :
    (boundedTuples bound len budget).Nodup :=
  (boundedTuples_spec bound len budget hcap).2.1

end BoundedTuples

section Determinant

/-- Check whether `l` contains every index `0, …, k - 1` (for length-`k` tuples, characterizes
permutations of `Fin k`). -/
@[expose] def isPermBool (k : ℕ) (l : List ℕ) : Bool :=
  (List.range k).all fun j => l.contains j

/-- List of all permutations of `Fin k` represented as length-`k` lists, under budget `budget`. -/
@[expose] def allPerms (k budget : ℕ) : List (List ℕ) :=
  (boundedTuples k k budget).filter (isPermBool k)

/-- Exact sign `±1` of a permutation list `l` on `Fin k` via inversion parity product. -/
@[expose] def permSignInt (k : ℕ) (l : List ℕ) : ℤ :=
  ((List.range k).flatMap fun i =>
    (List.range i).map fun j =>
      if decide (l.getD i 0 ≤ l.getD j 0) then (-1 : ℤ) else 1).prod

/-- Exact Leibniz determinant of a `k × k` integer matrix `mat` using permutation list `perms`. -/
@[expose] def listDet (k : ℕ) (perms : List (List ℕ)) (mat : List (List ℤ)) : ℤ :=
  (perms.map fun σ =>
    permSignInt k σ *
    ((List.range k).map fun i => (mat.getD (σ.getD i 0) []).getD i 0).prod).sum

theorem computableInPolyTime_allPerms :
    ComputableInPolyTime (fun p : ℕ × ℕ => allPerms p.1 p.2)
      (encPair encUnary encUnary) (encList (encList encUnary)) := by
  let encIn := encPair encUnary encUnary
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encIn encUnary :=
    ComputableInPolyTime.fst encUnary encUnary
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd encUnary encUnary
  have htups : ComputableInPolyTime (fun p : ℕ × ℕ => boundedTuples p.1 p.1 p.2)
      encIn (encList (encList encUnary)) :=
    computableInPolyTime_boundedTuples.comp ((hk.prod hk).prod hB)
  have htest : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List ℕ => isPermBool q.1.1 q.2)
      (encPair encIn (encList encUnary)) encBool :=
    ComputableInPolyTime.allWithInput
      (test := fun (q : (ℕ × ℕ) × List ℕ) (j : ℕ) => q.2.contains j)
      (ComputableInPolyTime.unary_range' (hk.comp (ComputableInPolyTime.fst encIn _)))
      (ComputableInPolyTime.contains
        ((ComputableInPolyTime.snd encIn (encList encUnary)).comp
          (ComputableInPolyTime.fst _ encUnary))
        (ComputableInPolyTime.snd _ encUnary))
  exact (ComputableInPolyTime.filterWithInput
    (test := fun (p : ℕ × ℕ) (l : List ℕ) => isPermBool p.1 l) htups htest).of_enc_eq fun _ =>
      congrArg (encList (encList encUnary)) rfl

theorem computableInPolyTime_permSignInt :
    ComputableInPolyTime (fun p : ℕ × List ℕ => permSignInt p.1 p.2)
      (encPair encUnary (encList encUnary)) encIntBin := by
  let encIn := encPair encUnary (encList encUnary)
  let encQ := encPair encIn encUnary
  have hinner : ComputableInPolyTime
      (fun r : ((ℕ × List ℕ) × ℕ) × ℕ =>
        if decide (r.1.1.2.getD r.1.2 0 ≤ r.1.1.2.getD r.2 0) then (-1 : ℤ) else 1)
      (encPair encQ encUnary) encIntBin := by
    let encR := encPair encQ encUnary
    have hl : ComputableInPolyTime (fun r : ((ℕ × List ℕ) × ℕ) × ℕ => r.1.1.2)
        encR (encList encUnary) :=
      (ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.fst encIn encUnary).comp (ComputableInPolyTime.fst encQ encUnary))
    have hi : ComputableInPolyTime (fun r : ((ℕ × List ℕ) × ℕ) × ℕ => r.1.2) encR encUnary :=
      (ComputableInPolyTime.snd encIn encUnary).comp (ComputableInPolyTime.fst encQ encUnary)
    have hj : ComputableInPolyTime (fun r : ((ℕ × List ℕ) × ℕ) × ℕ => r.2) encR encUnary :=
      ComputableInPolyTime.snd encQ encUnary
    have hli := ComputableInPolyTime.listGetDWithInput hl hi 0
    have hlj := ComputableInPolyTime.listGetDWithInput hl hj 0
    exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hli hlj)
      (ComputableInPolyTime.const (-1 : ℤ)) (ComputableInPolyTime.const (1 : ℤ))
  have hrow : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ =>
        (List.range q.2).map fun j =>
          if decide (q.1.2.getD q.2 0 ≤ q.1.2.getD j 0) then (-1 : ℤ) else 1)
      encQ (encList encIntBin) :=
    ComputableInPolyTime.mapWith hinner (ComputableInPolyTime.id' (encIn := encQ))
      (ComputableInPolyTime.unary_range' (ComputableInPolyTime.snd encIn encUnary))
  have hflat : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        (List.range p.1).flatMap fun i =>
          (List.range i).map fun j =>
            if decide (p.2.getD i 0 ≤ p.2.getD j 0) then (-1 : ℤ) else 1)
      encIn (encList encIntBin) :=
    ComputableInPolyTime.flatMapWithInput
      (f := fun (p : ℕ × List ℕ) (i : ℕ) =>
        (List.range i).map fun j =>
          if decide (p.2.getD i 0 ≤ p.2.getD j 0) then (-1 : ℤ) else 1)
      (ComputableInPolyTime.unary_range' (ComputableInPolyTime.fst encUnary _)) hrow
  exact (ComputableInPolyTime.intBin_prod.comp hflat).of_enc_eq fun _ => congrArg encIntBin rfl

theorem computableInPolyTime_listDet :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × List (List ℤ) => listDet p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encUnary))) (encList (encList encIntBin)))
      encIntBin := by
  let encMat := encList (encList encIntBin)
  let encIn := encPair (encPair encUnary (encList (encList encUnary))) encMat
  let encPar := encPair encUnary encMat
  let encQ := encPair encPar (encList encUnary)
  have hpar : ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × List (List ℤ) => (p.1.1, p.2)) encIn encPar :=
    ((ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst _ encMat)).prod
      (ComputableInPolyTime.snd _ encMat)
  have hperms : ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × List (List ℤ) => p.1.2) encIn (encList (encList encUnary)) :=
    (ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst _ encMat)
  have hentry : ComputableInPolyTime
      (fun r : ((ℕ × List (List ℤ)) × List ℕ) × ℕ =>
        (r.1.1.2.getD (r.1.2.getD r.2 0) []).getD r.2 0)
      (encPair encQ encUnary) encIntBin := by
    let encR := encPair encQ encUnary
    have hmat : ComputableInPolyTime
        (fun r : ((ℕ × List (List ℤ)) × List ℕ) × ℕ => r.1.1.2) encR encMat :=
      (ComputableInPolyTime.snd encUnary encMat).comp
        ((ComputableInPolyTime.fst encPar _).comp (ComputableInPolyTime.fst encQ encUnary))
    have hsig : ComputableInPolyTime
        (fun r : ((ℕ × List (List ℤ)) × List ℕ) × ℕ => r.1.2) encR (encList encUnary) :=
      (ComputableInPolyTime.snd encPar _).comp (ComputableInPolyTime.fst encQ encUnary)
    have hi : ComputableInPolyTime
        (fun r : ((ℕ × List (List ℤ)) × List ℕ) × ℕ => r.2) encR encUnary :=
      ComputableInPolyTime.snd encQ encUnary
    have hrowIdx := ComputableInPolyTime.listGetDWithInput hsig hi 0
    have hrow := ComputableInPolyTime.listGetDWithInput hmat hrowIdx []
    exact ComputableInPolyTime.listGetDWithInput hrow hi (0 : ℤ)
  have hterm : ComputableInPolyTime
      (fun q : (ℕ × List (List ℤ)) × List ℕ =>
        permSignInt q.1.1 q.2 *
        ((List.range q.1.1).map fun i => (q.1.2.getD (q.2.getD i 0) []).getD i 0).prod)
      encQ encIntBin := by
    have hsgn := computableInPolyTime_permSignInt.comp
      (((ComputableInPolyTime.fst encUnary encMat).comp
        (ComputableInPolyTime.fst encPar _)).prod (ComputableInPolyTime.snd encPar _))
    have hprod := ComputableInPolyTime.intBin_prod.comp
      (ComputableInPolyTime.mapWith hentry (ComputableInPolyTime.id' (encIn := encQ))
        (ComputableInPolyTime.unary_range'
          ((ComputableInPolyTime.fst encUnary encMat).comp (ComputableInPolyTime.fst encPar _))))
    exact ComputableInPolyTime.intBin_mul' hsgn hprod
  have hterms := ComputableInPolyTime.mapWith hterm hpar hperms
  exact (ComputableInPolyTime.intBin_sum.comp hterms).of_enc_eq fun _ => congrArg encIntBin rfl

/-! ### Exact Agreement of `listDet` with `Matrix.det` -/

/-- Canonical list representation of `σ : Equiv.Perm (Fin k)`. -/
def permToList {k : ℕ} (σ : Equiv.Perm (Fin k)) : List ℕ :=
  (List.finRange k).map fun i => (σ i).val

private lemma permToList_length {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (permToList σ).length = k := by
  simp [permToList]

private lemma permToList_getD {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (permToList σ).getD i.val 0 = (σ i).val := by
  have hlt : i.val < (permToList σ).length := by simp [permToList]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp [permToList]

private lemma signAux_eq_sign {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm.signAux σ = Equiv.Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp [Equiv.Perm.signAux_one]
  | swap_mul f x y hne ih =>
    rw [Equiv.Perm.signAux_mul, Equiv.Perm.signAux_swap hne, ih,
      Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]

private lemma permSignInt_permToList {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    permSignInt k (permToList σ) = (Equiv.Perm.sign σ : ℤ) := by
  rw [← signAux_eq_sign σ, Equiv.Perm.signAux, Units.coe_prod]
  dsimp only [permSignInt]
  have hprodFlatMap : ∀ (l : List ℕ) (f : ℕ → List ℤ),
      (l.flatMap f).prod = (l.map fun x => (f x).prod).prod := fun l f => by
    induction l with
    | nil => simp
    | cons a rest ih => simp [List.flatMap_cons, List.prod_append, ih]
  rw [hprodFlatMap]
  have hlistProd : ∀ (n : ℕ) (f : ℕ → ℤ),
      ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
    intro n f
    have hnd : (List.range n).Nodup := List.nodup_range
    rw [← List.prod_toFinset f hnd]
    congr 1
    ext x
    simp
  rw [hlistProd]
  have hfinRange : ∏ i ∈ Finset.range k,
      ((List.range i).map fun j =>
        if decide ((permToList σ).getD i 0 ≤ (permToList σ).getD j 0) then (-1 : ℤ) else 1).prod =
      ∏ i : Fin k, ∏ j ∈ Finset.range i.val,
        if decide ((permToList σ).getD i.val 0 ≤ (permToList σ).getD j 0) then (-1 : ℤ) else 1 := by
    rw [Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ Finset.range i,
      if decide ((permToList σ).getD i 0 ≤ (permToList σ).getD j 0) then (-1 : ℤ) else 1) k]
    refine Finset.prod_congr rfl fun i _ => hlistProd i _
  rw [hfinRange]
  dsimp only [Equiv.Perm.finPairsLT]
  rw [Finset.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Finset.prod_bij (fun j hj => ⟨j, lt_trans (Finset.mem_range.mp hj) i.isLt⟩)
    (fun j hj => by simpa using hj)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun s hs => ⟨s.val, by simpa using hs, rfl⟩)
    (fun j hj => ?_)
  have hjLt : j < k := lt_trans (Finset.mem_range.mp hj) i.isLt
  have hgetI := permToList_getD σ i
  have hgetJ := permToList_getD σ ⟨j, hjLt⟩
  rw [hgetI, hgetJ]
  by_cases hle : σ i ≤ σ ⟨j, hjLt⟩
  · have hle' : (σ i).val ≤ (σ ⟨j, hjLt⟩).val := hle
    simp [hle, hle']
  · have hle' : ¬((σ i).val ≤ (σ ⟨j, hjLt⟩).val) := hle
    simp [hle, hle']

private lemma permToList_mem_allPerms {k budget : ℕ} (hcap : k ^ k ≤ budget)
    (σ : Equiv.Perm (Fin k)) :
    permToList σ ∈ allPerms k budget := by
  dsimp only [allPerms]
  rw [List.mem_filter, mem_boundedTuples_iff hcap]
  refine ⟨⟨permToList_length σ, fun x hx => ?_⟩, ?_⟩
  · simp only [permToList, List.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact (σ i).isLt
  · simp only [isPermBool, List.all_eq_true, List.mem_range, List.contains_iff_mem]
    intro j hj
    simp only [permToList, List.mem_map]
    exact ⟨σ.symm ⟨j, hj⟩, List.mem_finRange _, by simp⟩

private lemma exists_perm_of_mem_allPerms {k budget : ℕ} (hcap : k ^ k ≤ budget) {l : List ℕ}
    (hl : l ∈ allPerms k budget) :
    ∃ σ : Equiv.Perm (Fin k), permToList σ = l := by
  dsimp only [allPerms] at hl
  rw [List.mem_filter, mem_boundedTuples_iff hcap] at hl
  obtain ⟨⟨hlen, hlt⟩, hperm⟩ := hl
  simp only [isPermBool, List.all_eq_true, List.mem_range, List.contains_iff_mem] at hperm
  let f : Fin k → Fin k := fun i => ⟨l[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp (hperm j.val j.isLt)
    exact ⟨⟨idx, by omega⟩, Fin.ext heq⟩
  have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  apply List.ext_getElem (by simp [permToList, hlen])
  intro i hi1 hi2
  simp [permToList, f]

private lemma permToList_injective {k : ℕ} : Function.Injective (@permToList k) := by
  intro σ₁ σ₂ h
  ext i
  have h1 := permToList_getD σ₁ i
  have h2 := permToList_getD σ₂ i
  rw [h] at h1
  exact h1.symm.trans h2

/-- **Exact Leibniz determinant theorem**: when `k ^ k ≤ budget` and `mat` represents a `k × k`
integer matrix `M : Matrix (Fin k) (Fin k) ℤ`, `listDet k (allPerms k budget) mat = M.det`. -/
theorem listDet_eq_matrix_det {k budget : ℕ} (hcap : k ^ k ≤ budget)
    (M : Matrix (Fin k) (Fin k) ℤ) (mat : List (List ℤ))
    (hmat : ∀ i j : Fin k, (mat.getD i.val []).getD j.val 0 = M i j) :
    listDet k (allPerms k budget) mat = M.det := by
  rw [Matrix.det_apply', listDet]
  have hnd : (allPerms k budget).Nodup := (nodup_boundedTuples hcap).filter _
  rw [← List.sum_toFinset _ hnd]
  symm
  refine Finset.sum_bij (fun σ _ => permToList σ)
    (fun σ _ => List.mem_toFinset.mpr (permToList_mem_allPerms hcap σ))
    (fun _ _ _ _ h => permToList_injective h)
    (fun l hl => by
      obtain ⟨σ, rfl⟩ := exists_perm_of_mem_allPerms hcap (List.mem_toFinset.mp hl)
      exact ⟨σ, Finset.mem_univ σ, rfl⟩)
    (fun σ _ => ?_)
  rw [permSignInt_permToList σ]
  congr 1
  have hndR : (List.range k).Nodup := List.nodup_range
  rw [← List.prod_toFinset _ hndR]
  have hrf : (List.range k).toFinset = Finset.range k := by ext x; simp
  rw [hrf, ← Fin.prod_univ_eq_prod_range
    (fun i => (mat.getD ((permToList σ).getD i 0) []).getD i 0) k]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [permToList_getD σ i, hmat (σ i) i]

end Determinant

end Papers.arxiv_2607_16078
