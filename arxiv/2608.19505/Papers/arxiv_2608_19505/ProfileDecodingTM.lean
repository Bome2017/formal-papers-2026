module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keigo Oka, "Counting Linear Extensions
   Faster than $2^n$", arXiv:2608.19505, https://arxiv.org/abs/2608.19505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19505.ProfileDecoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Multi-Tape Turing-Machine Realization of Lemma 1

This module implements the deterministic profile decoder of Lemma 1 (`lem:profile`, Section 3 of
Keigo Oka, *"Counting Linear Extensions Faster than $2^n$"*, `arXiv:2608.19505`, `main.tex`,
lines 111–145) on concrete list encodings and proves that it is computable in polynomial time on a
multi-tape Turing machine, both when multiplicities are encoded in unary (`encList encUnary`) and
when they are encoded in standard binary (`encList encNat`).

## Main definitions

* `setsToList`, `profileToList`: list encodings of a set family $S : \mathrm{Fin}\,t \to
  \mathrm{Finset}\,(\mathrm{Fin}\,s)$ and a multiplicity profile $m : \mathrm{Fin}\,s \to
  \mathbb{N}$.
* `decodeStepList`, `decodeProfileListCore`, `decodeProfileList`: concrete list-level decoder.

## Main results

* `decodeProfileList_computableInPolyTime_unary`: polynomial-time multi-tape TM computability
  with unary-encoded multiplicities.
* `decodeProfileList_computableInPolyTime`: polynomial-time multi-tape TM computability with
  binary-encoded multiplicities (`encNat`).
* `decodeProfileList_eq_decodeProfile`: exact semantic agreement with the abstract decoder
  `decodeProfile` from `ProfileDecoding`.
* `decodeProfileList_sound`, `decodeProfileList_complete`: combined soundness, completeness, and
  uniqueness for the polynomial-time decoder (Lemma 1).
-/

public section

namespace Papers.arxiv_2608_19505

open Turing.MultiTapeTM

/-! ## Concrete list decoder -/

/-- List incidence-matrix representation of a finite family $S_0, \dots, S_{t-1} \subseteq
\{0, \dots, s-1\}$. -/
def setsToList {t s : ℕ} (S : Fin t → Finset (Fin s)) : List (List Bool) :=
  (List.finRange t).map fun i => (List.finRange s).map fun y => decide (y ∈ S i)

/-- List representation of a multiplicity profile $m : \mathrm{Fin}\,s \to \mathbb{N}$. -/
def profileToList {s : ℕ} (m : Fin s → ℕ) : List ℕ :=
  (List.finRange s).map m

/-- Residual degree $d_y = |\{i \in \mathcal{F} : y \in S_i\}|$ of element $y$ in the concrete
list representation. -/
def remDegree (S : List (List Bool)) (rem : List Bool) (y : ℕ) : ℕ :=
  (S.zip rem).countP fun p => p.2 && p.1.getD y false

/-- Indicator bit vector of the active set $Z = \{y : m_y = d_y > 0\}$ in one round of Lemma 1. -/
def activeSet (S : List (List Bool)) (rem : List Bool) (mult : List ℕ) : List Bool :=
  mult.zipIdx.map fun p => decide (p.1 = remDegree S rem p.2) && decide (0 < p.1)

/-- Cardinality $|S_i \cap Z|$ computed directly on incidence bit vectors. -/
def rowInterCount (row Z : List Bool) : ℕ :=
  (row.zipWith (· && ·) Z).countP id

/-- First index $y < |Z|$ belonging to $S_i \cap Z$, or `none` if disjoint. -/
def rowInterFirst (row Z : List Bool) : Option ℕ :=
  (List.range Z.length).find? fun y => row.getD y false && Z.getD y false

/-- Concrete state tuple `(rem, mult, acc)` of the iterative list profile decoder. -/
abbrev DecodeListTuple : Type := List Bool × List ℕ × List (Option ℕ)

/-- One round of the concrete list profile decoder. Returns `some st` unchanged once all sets
are assigned (`rem` is all `false`), or `none` on failure. -/
def decodeStepList (S : List (List Bool)) (ost : Option DecodeListTuple) :
    Option DecodeListTuple :=
  match ost with
  | none => none
  | some (rem, mult, acc) =>
    if rem.all Bool.not then some (rem, mult, acc)
    else
      let Z := activeSet S rem mult
      if Z.all Bool.not then none
      else if (S.zip rem).any (fun p => p.2 && decide (2 ≤ rowInterCount p.1 Z)) then none
      else
        let rem' := (S.zip rem).map fun p => p.2 && decide (rowInterCount p.1 Z = 0)
        let mult' := (mult.zip Z).map fun p => if p.2 then 0 else p.1
        let acc' := ((S.zip rem).zip acc).map fun q =>
          if q.1.2 && decide (0 < rowInterCount q.1.1 Z) then rowInterFirst q.1.1 Z else q.2
        some (rem', mult', acc')

/-- Core list profile decoder assuming multiplicities are processed in unary. -/
def decodeProfileListCore (S : List (List Bool)) (m : List ℕ) : Option (List ℕ) :=
  if m.sum != S.length then none
  else
    let rem0 : List Bool := List.replicate S.length true
    let acc0 : List (Option ℕ) := List.replicate S.length none
    match (decodeStepList S)^[S.length] (some (rem0, m, acc0)) with
    | none => none
    | some (rem, _, acc) =>
      if rem.all Bool.not && acc.all Option.isSome then
        some (acc.map fun a => a.getD 0)
      else none

/-- Concrete list profile decoder for Lemma 1. Caps entries at `S.length + 1` after rejecting any
entry exceeding `S.length`, enabling polynomial-time execution on both binary and unary
multiplicity inputs. -/
def decodeProfileList (S : List (List Bool)) (m : List ℕ) : Option (List ℕ) :=
  if m.any (fun x => decide (S.length < x)) then none
  else decodeProfileListCore S (m.map fun x => min (S.length + 1) x)

theorem decodeProfileList_eq_core (S : List (List Bool)) (m : List ℕ) :
    decodeProfileList S m = decodeProfileListCore S m := by
  unfold decodeProfileList
  cases hany : m.any (fun x => decide (S.length < x)) with
  | true =>
    simp only [↓reduceIte]
    rw [List.any_eq_true] at hany
    obtain ⟨x, hx, hgt⟩ := hany
    rw [decide_eq_true_iff] at hgt
    have hle : x ≤ m.sum := List.le_sum_of_mem hx
    unfold decodeProfileListCore
    have hne : (m.sum != S.length) = true := by
      simp only [bne_iff_ne, ne_eq]
      omega
    rw [hne]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : ∀ x ∈ m, x ≤ S.length := by
      intro x hx
      have hf := List.any_eq_false.mp hany x hx
      rw [decide_eq_true_iff] at hf
      omega
    have hmap : m.map (fun x => min (S.length + 1) x) = m := by
      apply List.ext_getElem
      · simp
      · intro k hk₁ hk₂
        rw [List.getElem_map]
        have := hle m[k] (List.getElem_mem hk₂)
        omega
    rw [hmap]

/-! ## Polynomial-time multi-tape TM certificates -/

section PolyTimeProofs

private abbrev encDecodeTuple : DecodeListTuple ↪ List Bool :=
  encPair encBits (encPair (encList encUnary) (encList (encOption encUnary)))

private theorem foldl_add_eq (l : List ℕ) (a : ℕ) :
    l.foldl (fun acc x => acc + x) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega

private theorem listSum_unary_polyTime :
    ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have hfold := ComputableInPolyTime.foldl'
    (encIn := encList encUnary) (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
    (list := id) (init := fun _ => 0) (step := fun acc x => acc + x)
    ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
    ComputableInPolyTime.unary_add
    (B := fun l => (encList encUnary l).length) .self
    (fun l i _ => by
      simp only [encUnary_apply, List.length_replicate, id_eq, foldl_add_eq, Nat.zero_add]
      have h1 : (l.take i).sum ≤ l.sum := by
        have hcat := congrArg List.sum (List.take_append_drop i l)
        rw [List.sum_append] at hcat
        omega
      have h2 : l.sum ≤ (encList encUnary l).length := by
        have h := sum_length_le_length_encList (enc := encUnary) l
        simpa [encUnary_apply] using h
      exact h1.trans h2)
  convert hfold using 1
  funext l
  simp [foldl_add_eq]

private theorem remDegree_polyTime :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List Bool) × ℕ => remDegree p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBits) encBits) encUnary) encUnary := by
  unfold remDegree
  have hzip : ComputableInPolyTime
      (fun p : (List (List Bool) × List Bool) × ℕ => p.1.1.zip p.1.2)
      (encPair (encPair (encList encBits) encBits) encUnary)
      (encList (encPair encBits encBool)) := by
    have h1 : ComputableInPolyTime
        (fun p : (List (List Bool) × List Bool) × ℕ => p.1.1)
        (encPair (encPair (encList encBits) encBits) encUnary) (encList encBits) := by fun_prop
    have h2 : ComputableInPolyTime
        (fun p : (List (List Bool) × List Bool) × ℕ => p.1.2)
        (encPair (encPair (encList encBits) encBits) encUnary) (encList encBool) :=
      ComputableInPolyTime.bitsToList.comp (by fun_prop)
    exact (ComputableInPolyTime.zip encBits encBool).comp (h1.prod h2)
  refine ComputableInPolyTime.countPWithInput hzip ?_
  have hb : ComputableInPolyTime
      (fun q : ((List (List Bool) × List Bool) × ℕ) × (List Bool × Bool) => q.2.2)
      (encPair (encPair (encPair (encList encBits) encBits) encUnary) (encPair encBits encBool))
      encBool := by fun_prop
  have hg : ComputableInPolyTime
      (fun q : ((List (List Bool) × List Bool) × ℕ) × (List Bool × Bool) =>
        q.2.1.getD q.1.2 false)
      (encPair (encPair (encPair (encList encBits) encBits) encUnary) (encPair encBits encBool))
      encBool :=
    ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false
  exact hb.bool_and' hg

private theorem activeSet_polyTime :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List Bool) × List ℕ => activeSet p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBits) encBits) (encList encUnary)) encBits := by
  unfold activeSet
  have hzi : ComputableInPolyTime
      (fun p : (List (List Bool) × List Bool) × List ℕ => p.2.zipIdx)
      (encPair (encPair (encList encBits) encBits) (encList encUnary))
      (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.zipIdx encUnary).comp (by fun_prop)
  refine ComputableInPolyTime.mapToBitsWithInput hzi ?_
  have hdeg : ComputableInPolyTime
      (fun q : ((List (List Bool) × List Bool) × List ℕ) × (ℕ × ℕ) =>
        remDegree q.1.1.1 q.1.1.2 q.2.2)
      (encPair (encPair (encPair (encList encBits) encBits) (encList encUnary))
        (encPair encUnary encUnary)) encUnary :=
    remDegree_polyTime.comp ((by fun_prop : ComputableInPolyTime
      (fun q : ((List (List Bool) × List Bool) × List ℕ) × (ℕ × ℕ) => (q.1.1, q.2.2))
      (encPair (encPair (encPair (encList encBits) encBits) (encList encUnary))
        (encPair encUnary encUnary))
      (encPair (encPair (encList encBits) encBits) encUnary)))
  have heq : ComputableInPolyTime
      (fun q : ((List (List Bool) × List Bool) × List ℕ) × (ℕ × ℕ) =>
        decide (q.2.1 = remDegree q.1.1.1 q.1.1.2 q.2.2))
      (encPair (encPair (encPair (encList encBits) encBits) (encList encUnary))
        (encPair encUnary encUnary)) encBool :=
    ComputableInPolyTime.unary_eq' (by fun_prop) hdeg
  have hpos : ComputableInPolyTime
      (fun q : ((List (List Bool) × List Bool) × List ℕ) × (ℕ × ℕ) => decide (0 < q.2.1))
      (encPair (encPair (encPair (encList encBits) encBits) (encList encUnary))
        (encPair encUnary encUnary)) encBool :=
    ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) (by fun_prop)
  exact heq.bool_and' hpos

private theorem rowInterCount_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => rowInterCount p.1 p.2)
      (encPair encBits encBits) encUnary := by
  unfold rowInterCount
  have hz : ComputableInPolyTime
      (fun p : List Bool × List Bool => p.1.zipWith (· && ·) p.2)
      (encPair encBits encBits) encBits :=
    ComputableInPolyTime.bitsZipWith (· && ·)
  exact ComputableInPolyTime.bitsCountPWithInput hz (by fun_prop)

private theorem rowInterFirst_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => rowInterFirst p.1 p.2)
      (encPair encBits encBits) (encOption encUnary) := by
  unfold rowInterFirst
  have hr : ComputableInPolyTime
      (fun p : List Bool × List Bool => List.range p.2.length)
      (encPair encBits encBits) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encBits encBits))
  refine ComputableInPolyTime.findWithInput hr ?_
  have h1 : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => q.1.1.getD q.2 false)
      (encPair (encPair encBits encBits) encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false
  have h2 : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => q.1.2.getD q.2 false)
      (encPair (encPair encBits encBits) encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false
  exact h1.bool_and' h2

private theorem decodeStepListSome_polyTime :
    ComputableInPolyTime
      (fun p : List (List Bool) × DecodeListTuple => decodeStepList p.1 (some p.2))
      (encPair (encList encBits) encDecodeTuple) (encOption encDecodeTuple) := by
  -- Decompose into clean named subcomputations of input `p = (S, (rem, mult, acc))`.
  let encIn := encPair (encList encBits) encDecodeTuple
  have hS : ComputableInPolyTime (fun p : List (List Bool) × DecodeListTuple => p.1)
      encIn (encList encBits) := by fun_prop
  have hrem : ComputableInPolyTime (fun p : List (List Bool) × DecodeListTuple => p.2.1)
      encIn encBits := by fun_prop
  have hmult : ComputableInPolyTime (fun p : List (List Bool) × DecodeListTuple => p.2.2.1)
      encIn (encList encUnary) := by fun_prop
  have hacc : ComputableInPolyTime (fun p : List (List Bool) × DecodeListTuple => p.2.2.2)
      encIn (encList (encOption encUnary)) := by fun_prop
  have hremAll : ComputableInPolyTime
      (fun p : List (List Bool) × DecodeListTuple => p.2.1.all Bool.not) encIn encBool :=
    ComputableInPolyTime.bitsAllWithInput hrem (by fun_prop)
  have hZ : ComputableInPolyTime
      (fun p : List (List Bool) × DecodeListTuple => activeSet p.1 p.2.1 p.2.2.1)
      encIn encBits :=
    activeSet_polyTime.comp ((hS.prod hrem).prod hmult)
  have hZAll : ComputableInPolyTime
      (fun p : List (List Bool) × DecodeListTuple => (activeSet p.1 p.2.1 p.2.2.1).all Bool.not)
      encIn encBool :=
    ComputableInPolyTime.bitsAllWithInput hZ (by fun_prop)
  have hSzip : ComputableInPolyTime
      (fun p : List (List Bool) × DecodeListTuple => p.1.zip p.2.1)
      encIn (encList (encPair encBits encBool)) :=
    (ComputableInPolyTime.zip encBits encBool).comp
      (hS.prod (ComputableInPolyTime.bitsToList.comp hrem))
  have hbad : ComputableInPolyTime
      (fun p : List (List Bool) × DecodeListTuple =>
        (p.1.zip p.2.1).any fun q =>
          q.2 && decide (2 ≤ rowInterCount q.1 (activeSet p.1 p.2.1 p.2.2.1)))
      encIn encBool := by
    refine ComputableInPolyTime.anyWithInput hSzip ?_
    have hrow : ComputableInPolyTime
        (fun x : (List (List Bool) × DecodeListTuple) × (List Bool × Bool) => x.2.1)
        (encPair encIn (encPair encBits encBool)) encBits := by fun_prop
    have hrc : ComputableInPolyTime
        (fun x : (List (List Bool) × DecodeListTuple) × (List Bool × Bool) =>
          rowInterCount x.2.1 (activeSet x.1.1 x.1.2.1 x.1.2.2.1))
        (encPair encIn (encPair encBits encBool)) encUnary :=
      rowInterCount_polyTime.comp
        (hrow.prod (hZ.comp (ComputableInPolyTime.fst encIn (encPair encBits encBool))))
    have hge2 := ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 2) hrc
    exact (by fun_prop : ComputableInPolyTime
      (fun x : (List (List Bool) × DecodeListTuple) × (List Bool × Bool) => x.2.2)
      (encPair encIn (encPair encBits encBool)) encBool).bool_and' hge2
  have hrem' : ComputableInPolyTime
      (fun p : List (List Bool) × DecodeListTuple =>
        (p.1.zip p.2.1).map fun q =>
          q.2 && decide (rowInterCount q.1 (activeSet p.1 p.2.1 p.2.2.1) = 0))
      encIn encBits := by
    refine ComputableInPolyTime.mapToBitsWithInput hSzip ?_
    have hrow : ComputableInPolyTime
        (fun x : (List (List Bool) × DecodeListTuple) × (List Bool × Bool) => x.2.1)
        (encPair encIn (encPair encBits encBool)) encBits := by fun_prop
    have hrc : ComputableInPolyTime
        (fun x : (List (List Bool) × DecodeListTuple) × (List Bool × Bool) =>
          rowInterCount x.2.1 (activeSet x.1.1 x.1.2.1 x.1.2.2.1))
        (encPair encIn (encPair encBits encBool)) encUnary :=
      rowInterCount_polyTime.comp
        (hrow.prod (hZ.comp (ComputableInPolyTime.fst encIn (encPair encBits encBool))))
    have heq0 := ComputableInPolyTime.unary_eq' hrc (ComputableInPolyTime.const 0)
    exact (by fun_prop : ComputableInPolyTime
      (fun x : (List (List Bool) × DecodeListTuple) × (List Bool × Bool) => x.2.2)
      (encPair encIn (encPair encBits encBool)) encBool).bool_and' heq0
  have hmult' : ComputableInPolyTime
      (fun p : List (List Bool) × DecodeListTuple =>
        (p.2.2.1.zip (activeSet p.1 p.2.1 p.2.2.1)).map fun q => if q.2 then 0 else q.1)
      encIn (encList encUnary) := by
    have hmZ : ComputableInPolyTime
        (fun p : List (List Bool) × DecodeListTuple =>
          p.2.2.1.zip (activeSet p.1 p.2.1 p.2.2.1))
        encIn (encList (encPair encUnary encBool)) :=
      (ComputableInPolyTime.zip encUnary encBool).comp
        (hmult.prod (ComputableInPolyTime.bitsToList.comp hZ))
    refine ComputableInPolyTime.mapWithInput hmZ ?_
    exact ComputableInPolyTime.ite (by fun_prop) (ComputableInPolyTime.const 0) (by fun_prop)
  have hacc' : ComputableInPolyTime
      (fun p : List (List Bool) × DecodeListTuple =>
        ((p.1.zip p.2.1).zip p.2.2.2).map fun q =>
          if q.1.2 && decide (0 < rowInterCount q.1.1 (activeSet p.1 p.2.1 p.2.2.1)) then
            rowInterFirst q.1.1 (activeSet p.1 p.2.1 p.2.2.1)
          else q.2)
      encIn (encList (encOption encUnary)) := by
    have hSza : ComputableInPolyTime
        (fun p : List (List Bool) × DecodeListTuple => (p.1.zip p.2.1).zip p.2.2.2)
        encIn (encList (encPair (encPair encBits encBool) (encOption encUnary))) :=
      (ComputableInPolyTime.zip (encPair encBits encBool) (encOption encUnary)).comp
        (hSzip.prod hacc)
    refine ComputableInPolyTime.mapWithInput hSza ?_
    let encQ := encPair (encPair encBits encBool) (encOption encUnary)
    have hZ' : ComputableInPolyTime
        (fun x : (List (List Bool) × DecodeListTuple) × ((List Bool × Bool) × Option ℕ) =>
          activeSet x.1.1 x.1.2.1 x.1.2.2.1)
        (encPair encIn encQ) encBits :=
      hZ.comp (ComputableInPolyTime.fst encIn encQ)
    have hrow : ComputableInPolyTime
        (fun x : (List (List Bool) × DecodeListTuple) × ((List Bool × Bool) × Option ℕ) =>
          x.2.1.1)
        (encPair encIn encQ) encBits := by fun_prop
    have hrc : ComputableInPolyTime
        (fun x : (List (List Bool) × DecodeListTuple) × ((List Bool × Bool) × Option ℕ) =>
          rowInterCount x.2.1.1 (activeSet x.1.1 x.1.2.1 x.1.2.2.1))
        (encPair encIn encQ) encUnary :=
      rowInterCount_polyTime.comp (hrow.prod hZ')
    have hcond : ComputableInPolyTime
        (fun x : (List (List Bool) × DecodeListTuple) × ((List Bool × Bool) × Option ℕ) =>
          x.2.1.2 && decide (0 < rowInterCount x.2.1.1 (activeSet x.1.1 x.1.2.1 x.1.2.2.1)))
        (encPair encIn encQ) encBool :=
      (by fun_prop : ComputableInPolyTime
        (fun x : (List (List Bool) × DecodeListTuple) × ((List Bool × Bool) × Option ℕ) =>
          x.2.1.2)
        (encPair encIn encQ) encBool).bool_and'
        (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hrc)
    have hfirst : ComputableInPolyTime
        (fun x : (List (List Bool) × DecodeListTuple) × ((List Bool × Bool) × Option ℕ) =>
          rowInterFirst x.2.1.1 (activeSet x.1.1 x.1.2.1 x.1.2.2.1))
        (encPair encIn encQ) (encOption encUnary) :=
      rowInterFirst_polyTime.comp (hrow.prod hZ')
    exact ComputableInPolyTime.ite hcond hfirst (by fun_prop)
  have hnext : ComputableInPolyTime
      (fun p : List (List Bool) × DecodeListTuple =>
        some (
          (p.1.zip p.2.1).map (fun q =>
            q.2 && decide (rowInterCount q.1 (activeSet p.1 p.2.1 p.2.2.1) = 0)),
          (p.2.2.1.zip (activeSet p.1 p.2.1 p.2.2.1)).map (fun q => if q.2 then 0 else q.1),
          ((p.1.zip p.2.1).zip p.2.2.2).map (fun q =>
            if q.1.2 && decide (0 < rowInterCount q.1.1 (activeSet p.1 p.2.1 p.2.2.1)) then
              rowInterFirst q.1.1 (activeSet p.1 p.2.1 p.2.2.1)
            else q.2)))
      encIn (encOption encDecodeTuple) :=
    (ComputableInPolyTime.optionSome encDecodeTuple).comp (hrem'.prod (hmult'.prod hacc'))
  have hself : ComputableInPolyTime
      (fun p : List (List Bool) × DecodeListTuple => some p.2)
      encIn (encOption encDecodeTuple) :=
    (ComputableInPolyTime.optionSome encDecodeTuple).comp
      (ComputableInPolyTime.snd (encList encBits) encDecodeTuple)
  exact ComputableInPolyTime.ite hremAll hself
    (ComputableInPolyTime.ite hZAll (ComputableInPolyTime.const none)
      (ComputableInPolyTime.ite hbad (ComputableInPolyTime.const none) hnext))

private theorem decodeStepList_polyTime :
    ComputableInPolyTime
      (fun p : List (List Bool) × Option DecodeListTuple => decodeStepList p.1 p.2)
      (encPair (encList encBits) (encOption encDecodeTuple)) (encOption encDecodeTuple) := by
  have h := ComputableInPolyTime.optionElimWithInput
    (encA := encPair (encList encBits) (encOption encDecodeTuple))
    (encB := encDecodeTuple) (encC := encOption encDecodeTuple)
    (value := fun p : List (List Bool) × Option DecodeListTuple => p.2)
    (fallback := fun _ => none)
    (body := fun p st => decodeStepList p.1 (some st))
    (by fun_prop) (ComputableInPolyTime.const none)
    (decodeStepListSome_polyTime.comp
      ((by fun_prop : ComputableInPolyTime
        (fun q : (List (List Bool) × Option DecodeListTuple) × DecodeListTuple => (q.1.1, q.2))
        (encPair (encPair (encList encBits) (encOption encDecodeTuple)) encDecodeTuple)
        (encPair (encList encBits) encDecodeTuple))))
  convert h using 1
  funext ⟨S, ost⟩
  cases ost <;> rfl

/-- Size invariant maintained across all iterations of `decodeStepList`. -/
private def DecodeSizeInv (S : List (List Bool)) (m : List ℕ)
    (ost : Option DecodeListTuple) : Prop :=
  match ost with
  | none => True
  | some (rem, mult, acc) =>
    rem.length ≤ S.length ∧
    mult.length ≤ m.length ∧
    (encList encUnary mult).length ≤ (encList encUnary m).length ∧
    acc.length ≤ S.length ∧
    ∀ a ∈ acc, ∀ y, a = some y → y < m.length

private theorem decodeSizeInv_step {S : List (List Bool)} {m : List ℕ}
    {ost : Option DecodeListTuple} (h : DecodeSizeInv S m ost) :
    DecodeSizeInv S m (decodeStepList S ost) := by
  cases ost with
  | none => trivial
  | some st =>
    rcases st with ⟨rem, mult, acc⟩
    rcases h with ⟨hremLen, hmultLen, hmultEnc, haccLen, haccBound⟩
    dsimp only [decodeStepList]
    split_ifs
    · exact ⟨hremLen, hmultLen, hmultEnc, haccLen, haccBound⟩
    · trivial
    · trivial
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_map, List.length_zip]
        omega
      · simp only [List.length_map, List.length_zip, activeSet, List.length_zipIdx]
        omega
      · set Z := activeSet S rem mult
        have hsub : ∀ (l : List ℕ) (z : List Bool),
            (encList encUnary ((l.zip z).map fun p => if p.2 then 0 else p.1)).length ≤
              (encList encUnary l).length := by
          intro l z
          induction l generalizing z with
          | nil => simp
          | cons a l ih =>
            cases z with
            | nil => simp
            | cons b z =>
              simp only [List.zip_cons_cons, List.map_cons, encList_cons, List.length_append,
                length_frame, encUnary_apply, List.length_replicate]
              have hih := ih z
              cases b <;> simp <;> omega
        exact (hsub mult Z).trans hmultEnc
      · simp only [List.length_map, List.length_zip]
        omega
      · intro a ha y hy
        rw [List.mem_map] at ha
        obtain ⟨q, hq, rfl⟩ := ha
        split_ifs at hy with hcond
        · unfold rowInterFirst at hy
          have hmem := List.mem_of_find?_eq_some hy
          rw [List.mem_range] at hmem
          simp only [activeSet, List.length_map, List.length_zipIdx] at hmem
          omega
        · exact haccBound q.2 (List.of_mem_zip hq).2 y hy

private theorem length_encOption_decodeTuple_le {S : List (List Bool)} {m : List ℕ}
    {ost : Option DecodeListTuple} (h : DecodeSizeInv S m ost) :
    (encOption encDecodeTuple ost).length ≤
      2 * S.length + 2 * (encList encUnary m).length +
        S.length * (2 * (m.length + 1) + 1) + 4 := by
  cases ost with
  | none =>
    simp only [encOption_none, List.length_nil]
    omega
  | some st =>
    rcases st with ⟨rem, mult, acc⟩
    rcases h with ⟨hremLen, hmultLen, hmultEnc, haccLen, haccBound⟩
    rw [encOption_some, List.length_cons]
    simp only [encDecodeTuple, length_encPair, encBits, Function.Embedding.refl_apply]
    have haccEnc : (encList (encOption encUnary) acc).length ≤
        S.length * (2 * (m.length + 1) + 1) := by
      have h1 := length_encList_le (encOption encUnary) acc (b := m.length + 1) (fun a ha => by
        cases a with
        | none => simp [encOption_none]
        | some y =>
          simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]
          have := haccBound (some y) ha y rfl
          omega)
      exact h1.trans (Nat.mul_le_mul_right _ haccLen)
    omega

/-- Polynomial-time computability of the core profile decoder on unary multiplicities. -/
theorem decodeProfileListCore_computableInPolyTime_unary :
    ComputableInPolyTime
      (fun p : List (List Bool) × List ℕ => decodeProfileListCore p.1 p.2)
      (encPair (encList encBits) (encList encUnary)) (encOption (encList encUnary)) := by
  let encIn := encPair (encList encBits) (encList encUnary)
  have hS : ComputableInPolyTime (fun p : List (List Bool) × List ℕ => p.1)
      encIn (encList encBits) := by fun_prop
  have hm : ComputableInPolyTime (fun p : List (List Bool) × List ℕ => p.2)
      encIn (encList encUnary) := by fun_prop
  have hlenS : ComputableInPolyTime (fun p : List (List Bool) × List ℕ => p.1.length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encBits).comp hS
  have hsumM : ComputableInPolyTime (fun p : List (List Bool) × List ℕ => p.2.sum)
      encIn encUnary :=
    listSum_unary_polyTime.comp hm
  have hbadSum : ComputableInPolyTime
      (fun p : List (List Bool) × List ℕ => p.2.sum != p.1.length) encIn encBool :=
    ComputableInPolyTime.bne hsumM hlenS
  have hinit : ComputableInPolyTime
      (fun p : List (List Bool) × List ℕ =>
        some (List.replicate p.1.length true, p.2,
          List.replicate p.1.length (none : Option ℕ)))
      encIn (encOption encDecodeTuple) := by
    have hr0 : ComputableInPolyTime
        (fun p : List (List Bool) × List ℕ => List.replicate p.1.length true) encIn encBits :=
      (ComputableInPolyTime.bitsReplicate true).comp hlenS
    have ha0 : ComputableInPolyTime
        (fun p : List (List Bool) × List ℕ => List.replicate p.1.length (none : Option ℕ))
        encIn (encList (encOption encUnary)) :=
      ComputableInPolyTime.replicate hlenS (ComputableInPolyTime.const none)
    exact (ComputableInPolyTime.optionSome encDecodeTuple).comp (hr0.prod (hm.prod ha0))
  have hboundPoly : PolyBounded (fun p : List (List Bool) × List ℕ => (encIn p).length)
      (fun p => 2 * p.1.length + 2 * (encList encUnary p.2).length +
        p.1.length * (2 * (p.2.length + 1) + 1) + 4) := by
    refine ⟨fun n => 2 * n + 2 * n + n * (2 * (n + 1) + 1) + 4, by fun_prop, fun p => ?_⟩
    have hSlen : p.1.length ≤ (encIn p).length :=
      (SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) p.1).trans
        (length_le_encPair_left (encList encBits) (encList encUnary) p)
    have hmEnc : (encList encUnary p.2).length ≤ (encIn p).length :=
      length_le_encPair_right (encList encBits) (encList encUnary) p
    have hmlen : p.2.length ≤ (encIn p).length :=
      (SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) p.2).trans hmEnc
    have hmul : p.1.length * (2 * (p.2.length + 1) + 1) ≤
        (encIn p).length * (2 * ((encIn p).length + 1) + 1) :=
      Nat.mul_le_mul hSlen (by omega)
    dsimp only
    omega
  have hloop : ComputableInPolyTime
      (fun p : List (List Bool) × List ℕ =>
        (decodeStepList p.1)^[p.1.length]
          (some (List.replicate p.1.length true, p.2,
            List.replicate p.1.length (none : Option ℕ))))
      encIn (encOption encDecodeTuple) := by
    refine (ComputableInPolyTime.iterateWith_spec hS hlenS hinit decodeStepList_polyTime
      (fun p _ ost => DecodeSizeInv p.1 p.2 ost)
      (fun p => by
        refine ⟨by simp, le_rfl, le_rfl, by simp, fun a ha y hy => ?_⟩
        rw [List.mem_replicate] at ha
        rw [ha.2] at hy
        cases hy)
      (fun p _ _ _ hinv => decodeSizeInv_step hinv)
      hboundPoly
      (fun p _ _ _ hinv => length_encOption_decodeTuple_le hinv)).1
  have hpost : ComputableInPolyTime
      (fun ost : Option DecodeListTuple =>
        match ost with
        | none => none
        | some (rem, _, acc) =>
          if rem.all Bool.not && acc.all Option.isSome then
            some (acc.map fun a => a.getD 0)
          else none)
      (encOption encDecodeTuple) (encOption (encList encUnary)) := by
    have hbody : ComputableInPolyTime
        (fun st : DecodeListTuple =>
          if st.1.all Bool.not && st.2.2.all Option.isSome then
            some (st.2.2.map fun a => a.getD 0)
          else none)
        encDecodeTuple (encOption (encList encUnary)) := by
      have hc1 : ComputableInPolyTime (fun st : DecodeListTuple => st.1.all Bool.not)
          encDecodeTuple encBool :=
        ComputableInPolyTime.bitsAllWithInput (by fun_prop) (by fun_prop)
      have hc2 : ComputableInPolyTime (fun st : DecodeListTuple => st.2.2.all Option.isSome)
          encDecodeTuple encBool :=
        ComputableInPolyTime.allWithInput (by fun_prop)
          (ComputableInPolyTime.optionIsSome (by fun_prop))
      have hmap : ComputableInPolyTime
          (fun st : DecodeListTuple => st.2.2.map fun a => a.getD 0)
          encDecodeTuple (encList encUnary) :=
        ComputableInPolyTime.mapWithInput (by fun_prop)
          (ComputableInPolyTime.optionGetDWithInput (by fun_prop) (ComputableInPolyTime.const 0))
      exact ComputableInPolyTime.ite (hc1.bool_and' hc2)
        ((ComputableInPolyTime.optionSome (encList encUnary)).comp hmap)
        (ComputableInPolyTime.const none)
    have helim := ComputableInPolyTime.optionElimWithInput
      (encA := encOption encDecodeTuple) (encB := encDecodeTuple)
      (encC := encOption (encList encUnary))
      (value := id) (fallback := fun _ => none) (body := fun _ st =>
        if st.1.all Bool.not && st.2.2.all Option.isSome then
          some (st.2.2.map fun a => a.getD 0)
        else none)
      ComputableInPolyTime.id' (ComputableInPolyTime.const none)
      (hbody.comp' (ComputableInPolyTime.snd (encOption encDecodeTuple) encDecodeTuple))
    convert helim using 1
    funext ost
    cases ost with
    | none => rfl
    | some st => rcases st with ⟨rem, mult, acc⟩; rfl
  exact ComputableInPolyTime.ite hbadSum (ComputableInPolyTime.const none) (hpost.comp hloop)

/-- **Lemma 1 (TM complexity, unary multiplicities):** `decodeProfileList` is computable in
polynomial time on a multi-tape Turing machine when multiplicities are encoded in unary. -/
theorem decodeProfileList_computableInPolyTime_unary :
    ComputableInPolyTime
      (fun p : List (List Bool) × List ℕ => decodeProfileList p.1 p.2)
      (encPair (encList encBits) (encList encUnary)) (encOption (encList encUnary)) := by
  convert decodeProfileListCore_computableInPolyTime_unary using 1
  funext p
  exact decodeProfileList_eq_core p.1 p.2

/-- **Lemma 1 (TM complexity, binary multiplicities):** `decodeProfileList` is computable in
polynomial time on a multi-tape Turing machine with standard binary (`encNat`) multiplicity
vectors and output indices. -/
theorem decodeProfileList_computableInPolyTime :
    ComputableInPolyTime
      (fun p : List (List Bool) × List ℕ => decodeProfileList p.1 p.2)
      (encPair (encList encBits) (encList encNat)) (encOption (encList encNat)) := by
  let encIn := encPair (encList encBits) (encList encNat)
  have hS : ComputableInPolyTime (fun p : List (List Bool) × List ℕ => p.1)
      encIn (encList encBits) := by fun_prop
  have hm : ComputableInPolyTime (fun p : List (List Bool) × List ℕ => p.2)
      encIn (encList encNat) := by fun_prop
  have hlenS : ComputableInPolyTime (fun p : List (List Bool) × List ℕ => p.1.length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encBits).comp hS
  have hlenSBin : ComputableInPolyTime (fun p : List (List Bool) × List ℕ => p.1.length)
      encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hlenS
  have hany : ComputableInPolyTime
      (fun p : List (List Bool) × List ℕ => p.2.any fun x => decide (p.1.length < x))
      encIn encBool :=
    ComputableInPolyTime.anyWithInput hm
      (ComputableInPolyTime.binary_lt'
        (hlenSBin.comp (ComputableInPolyTime.fst encIn encNat))
        (ComputableInPolyTime.snd encIn encNat))
  have hcap : ComputableInPolyTime
      (fun p : List (List Bool) × List ℕ => p.2.map fun x => min (p.1.length + 1) x)
      encIn (encList encUnary) := by
    have hlenSucc : ComputableInPolyTime
        (fun q : (List (List Bool) × List ℕ) × ℕ => q.1.1.length + 1)
        (encPair encIn encNat) encUnary :=
      ComputableInPolyTime.unary_succ.comp
        (hlenS.comp (ComputableInPolyTime.fst encIn encNat))
    exact ComputableInPolyTime.mapWithInput hm
      (ComputableInPolyTime.binary_min_unary' hlenSucc (ComputableInPolyTime.snd encIn encNat))
  have hcoreUnary : ComputableInPolyTime
      (fun p : List (List Bool) × List ℕ =>
        decodeProfileListCore p.1 (p.2.map fun x => min (p.1.length + 1) x))
      encIn (encOption (encList encUnary)) :=
    decodeProfileListCore_computableInPolyTime_unary.comp (hS.prod hcap)
  have huToB : ComputableInPolyTime
      (fun o : Option (List ℕ) => o)
      (encOption (encList encUnary)) (encOption (encList encNat)) := by
    have hlist : ComputableInPolyTime (fun l : List ℕ => l)
        (encList encUnary) (encList encNat) := by
      have h := ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary
      convert h using 1
      funext l
      simp
    have h := ComputableInPolyTime.optionMapWithInput
      (encA := encOption (encList encUnary)) (encB := encList encUnary) (encC := encList encNat)
      (value := id) (f := fun _ l => l) ComputableInPolyTime.id'
      (hlist.comp' (ComputableInPolyTime.snd (encOption (encList encUnary)) (encList encUnary)))
    convert h using 1
    funext o
    cases o <;> rfl
  exact ComputableInPolyTime.ite hany (ComputableInPolyTime.const none) (huToB.comp hcoreUnary)

end PolyTimeProofs

/-! ## Semantic equivalence with abstract `decodeProfile` -/

section SemanticBridge

private structure StateMatch {t s : ℕ}
    (st : DecodeState t (Fin s)) (c : DecodeListTuple) : Prop where
  rem_len : c.1.length = t
  rem_get : ∀ i : Fin t, c.1[i.val]'(by omega) = decide (i ∈ st.rem)
  mult_len : c.2.1.length = s
  mult_get : ∀ y : Fin s, c.2.1[y.val]'(by omega) = st.mult y
  acc_len : c.2.2.length = t
  acc_get : ∀ i : Fin t, c.2.2[i.val]'(by omega) = (st.acc i).map Fin.val

/-- Length of `setsToList S` equals `t`. -/
theorem setsToList_length {t s : ℕ} (S : Fin t → Finset (Fin s)) :
    (setsToList S).length = t := by
  simp [setsToList]

/-- Row lookup in `setsToList S`. -/
theorem setsToList_getElem {t s : ℕ} (S : Fin t → Finset (Fin s)) (i : Fin t) :
    (setsToList S)[i.val]'(by simp [setsToList]) =
      (List.finRange s).map (fun y => decide (y ∈ S i)) := by
  simp [setsToList]

/-- Length of `profileToList m` equals `s`. -/
theorem profileToList_length {s : ℕ} (m : Fin s → ℕ) :
    (profileToList m).length = s := by
  simp [profileToList]

/-- Entry lookup in `profileToList m`. -/
theorem profileToList_getElem {s : ℕ} (m : Fin s → ℕ) (j : Fin s) :
    (profileToList m)[j.val]'(by simp [profileToList]) = m j := by
  simp [profileToList]

/-- Sum of `profileToList m` equals `∑ y, m y`. -/
theorem profileToList_sum {s : ℕ} (m : Fin s → ℕ) :
    (profileToList m).sum = ∑ y : Fin s, m y := by
  simp [profileToList, Fin.sum_univ_def]

private theorem setsToList_row_getD {t s : ℕ} (S : Fin t → Finset (Fin s))
    (i : Fin t) (y : Fin s) :
    ((setsToList S)[i.val]'(by simp [setsToList])).getD y.val false = decide (y ∈ S i) := by
  rw [setsToList_getElem, List.getD_eq_getElem?_getD]
  have hy : y.val < ((List.finRange s).map fun z => decide (z ∈ S i)).length := by simp
  rw [List.getElem?_eq_getElem hy, Option.getD_some]
  simp

private theorem countP_finRange_eq_card {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).countP p = (Finset.univ.filter fun i : Fin n => p i = true).card := by
  rw [List.countP_eq_length_filter]
  have hnd : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

private theorem remDegree_eq_card {t s : ℕ} (S : Fin t → Finset (Fin s))
    {st : DecodeState t (Fin s)} {c : DecodeListTuple} (hm : StateMatch st c) (y : Fin s) :
    remDegree (setsToList S) c.1 y.val = (st.rem.filter fun i => y ∈ S i).card := by
  unfold remDegree
  have hzip : (setsToList S).zip c.1 =
      (List.finRange t).map fun i =>
        ((List.finRange s).map (fun z => decide (z ∈ S i)), decide (i ∈ st.rem)) := by
    apply List.ext_getElem
    · simp [setsToList, hm.rem_len]
    · intro k hk₁ hk₂
      simp only [List.length_map, List.length_finRange] at hk₂
      have hi : k < (setsToList S).length := by simp [setsToList, hk₂]
      have hrem : k < c.1.length := by have := hm.rem_len; omega
      rw [List.getElem_zip, List.getElem_map, List.getElem_finRange]
      have h1 := setsToList_getElem S ⟨k, hk₂⟩
      have h2 := hm.rem_get ⟨k, hk₂⟩
      exact Prod.ext h1 h2
  rw [hzip, List.countP_map, countP_finRange_eq_card]
  congr 1
  ext i
  simp only [Function.comp_apply, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  have hget : ((List.finRange s).map fun z => decide (z ∈ S i)).getD y.val false =
      decide (y ∈ S i) := by
    have h := setsToList_row_getD S i y
    rw [setsToList_getElem] at h
    exact h
  rw [hget, decide_eq_true_eq]

private theorem activeSet_eq {t s : ℕ} (S : Fin t → Finset (Fin s))
    {st : DecodeState t (Fin s)} {c : DecodeListTuple} (hm : StateMatch st c) :
    activeSet (setsToList S) c.1 c.2.1 =
      (List.finRange s).map fun y =>
        decide (st.mult y = (st.rem.filter fun i => y ∈ S i).card ∧ 0 < st.mult y) := by
  unfold activeSet
  apply List.ext_getElem
  · simp [hm.mult_len]
  · intro k hk₁ hk₂
    simp only [List.length_map, List.length_finRange] at hk₂
    rw [List.getElem_map, List.getElem_zipIdx, List.getElem_map, List.getElem_finRange]
    simp only [Nat.zero_add, Fin.cast_mk]
    have hmk := hm.mult_get ⟨k, hk₂⟩
    have hdeg := remDegree_eq_card S hm ⟨k, hk₂⟩
    rw [hmk, hdeg]
    simp only [Bool.decide_and]

private theorem rowInterCount_eq_card {s : ℕ} (A Z : Finset (Fin s)) :
    rowInterCount ((List.finRange s).map fun y => decide (y ∈ A))
      ((List.finRange s).map fun y => decide (y ∈ Z)) = (A ∩ Z).card := by
  unfold rowInterCount
  have hzw : ((List.finRange s).map fun y => decide (y ∈ A)).zipWith (· && ·)
      ((List.finRange s).map fun y => decide (y ∈ Z)) =
      (List.finRange s).map fun y => decide (y ∈ A) && decide (y ∈ Z) := by
    apply List.ext_getElem
    · simp
    · intro k hk₁ hk₂
      simp
  rw [hzw, List.countP_map, countP_finRange_eq_card]
  congr 1
  ext y
  simp [Finset.mem_inter]

private theorem rowInterFirst_eq_some {s : ℕ} (A Z : Finset (Fin s))
    {y₀ : Fin s} (huniq : A ∩ Z = {y₀}) :
    rowInterFirst ((List.finRange s).map fun y => decide (y ∈ A))
      ((List.finRange s).map fun y => decide (y ∈ Z)) = some y₀.val := by
  unfold rowInterFirst
  simp only [List.length_map, List.length_finRange]
  have hpred : ∀ k : ℕ, k < s →
      ((((List.finRange s).map fun y => decide (y ∈ A)).getD k false &&
        ((List.finRange s).map fun y => decide (y ∈ Z)).getD k false) = true ↔ k = y₀.val) := by
    intro k hk
    have hA : ((List.finRange s).map fun y => decide (y ∈ A)).getD k false =
        decide ((⟨k, hk⟩ : Fin s) ∈ A) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk]), Option.getD_some]
      simp
    have hZ : ((List.finRange s).map fun y => decide (y ∈ Z)).getD k false =
        decide ((⟨k, hk⟩ : Fin s) ∈ Z) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk]), Option.getD_some]
      simp
    rw [hA, hZ, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      ← Finset.mem_inter, huniq, Finset.mem_singleton, Fin.ext_iff]
  rw [List.find?_eq_some_iff_append]
  refine ⟨(hpred y₀.val y₀.isLt).mpr rfl, List.range y₀.val,
    (List.range s).drop (y₀.val + 1), ?_, ?_⟩
  · have h1 := (List.take_append_drop y₀.val (List.range s)).symm
    rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt y₀.isLt)] at h1
    have h2 : (List.range s).drop y₀.val = y₀.val :: (List.range s).drop (y₀.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [y₀.isLt])]
      simp
    exact h1.trans (congrArg (List.range y₀.val ++ ·) h2)
  · intro b hb
    rw [List.mem_range] at hb
    cases h : (((List.finRange s).map fun y => decide (y ∈ A)).getD b false &&
        ((List.finRange s).map fun y => decide (y ∈ Z)).getD b false) with
    | false => rfl
    | true =>
      have := (hpred b (lt_trans hb y₀.isLt)).mp h
      omega

private theorem all_not_finRange_iff {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ((List.finRange n).map fun i => decide (p i)).all Bool.not = true ↔
      (Finset.univ.filter p) = ∅ := by
  rw [List.all_eq_true]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, Bool.not_eq_true', decide_eq_false_iff_not,
    Finset.eq_empty_iff_forall_notMem, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem rem_all_not_iff {t s : ℕ} {st : DecodeState t (Fin s)} {c : DecodeListTuple}
    (hm : StateMatch st c) :
    c.1.all Bool.not = true ↔ st.rem = ∅ := by
  have hc : c.1 = (List.finRange t).map fun i => decide (i ∈ st.rem) := by
    apply List.ext_getElem
    · simp [hm.rem_len]
    · intro k hk₁ hk₂
      simp only [List.length_map, List.length_finRange] at hk₂
      rw [List.getElem_map, List.getElem_finRange]
      exact hm.rem_get ⟨k, hk₂⟩
  rw [hc, all_not_finRange_iff]
  simp

private theorem decodeStepList_match {t s : ℕ} (S : Fin t → Finset (Fin s)) (stepIdx : ℕ)
    {st : DecodeState t (Fin s)} {c : DecodeListTuple} (hm : StateMatch st c)
    (hne : st.rem ≠ ∅) :
    (decodeStep S stepIdx st = none ∧ decodeStepList (setsToList S) (some c) = none) ∨
      ∃ st' c', decodeStep S stepIdx st = some st' ∧
        decodeStepList (setsToList S) (some c) = some c' ∧ StateMatch st' c' := by
  classical
  rcases c with ⟨rem, mult, acc⟩
  have hremFalse : rem.all Bool.not = false := by
    cases h : rem.all Bool.not with
    | false => rfl
    | true => exact (hne ((rem_all_not_iff hm).mp h)).elim
  set d : Fin s → ℕ := fun y => (st.rem.filter fun i => y ∈ S i).card
  set Zabs : Finset (Fin s) := Finset.univ.filter fun y => st.mult y = d y ∧ 0 < st.mult y
  have hZlist : activeSet (setsToList S) rem mult =
      (List.finRange s).map fun y => decide (y ∈ Zabs) := by
    rw [activeSet_eq S hm]
    congr 1 with y
    simp [Zabs, d]
  have hZall : (activeSet (setsToList S) rem mult).all Bool.not = true ↔ Zabs = ∅ := by
    rw [hZlist, all_not_finRange_iff]
    simp
  have hSzip : (setsToList S).zip rem =
      (List.finRange t).map fun i =>
        ((List.finRange s).map (fun y => decide (y ∈ S i)), decide (i ∈ st.rem)) := by
    apply List.ext_getElem
    · simp [setsToList, hm.rem_len]
    · intro k hk₁ hk₂
      simp only [List.length_map, List.length_finRange] at hk₂
      rw [List.getElem_zip, List.getElem_map, List.getElem_finRange]
      exact Prod.ext (setsToList_getElem S ⟨k, hk₂⟩) (hm.rem_get ⟨k, hk₂⟩)
  have hbad : ((setsToList S).zip rem).any
      (fun p => p.2 && decide (2 ≤ rowInterCount p.1 (activeSet (setsToList S) rem mult))) = true ↔
      ∃ i ∈ st.rem, 2 ≤ (S i ∩ Zabs).card := by
    rw [hSzip, hZlist, List.any_map, List.any_eq_true]
    constructor
    · rintro ⟨i, _, hi⟩
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
        rowInterCount_eq_card] at hi
      exact ⟨i, hi.1, hi.2⟩
    · rintro ⟨i, hi, hcard⟩
      refine ⟨i, List.mem_finRange i, ?_⟩
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
        rowInterCount_eq_card]
      exact ⟨hi, hcard⟩
  dsimp only [decodeStepList]
  simp only [hremFalse, Bool.false_eq_true, ↓reduceIte]
  by_cases hZe : Zabs = ∅
  · left
    have hZtrue : (activeSet (setsToList S) rem mult).all Bool.not = true := hZall.mpr hZe
    simp only [hZtrue, ↓reduceIte]
    exact ⟨decodeStep_eq_none_of_active_empty S stepIdx st hZe, trivial⟩
  · have hZfalse : (activeSet (setsToList S) rem mult).all Bool.not = false := by
      cases h : (activeSet (setsToList S) rem mult).all Bool.not with
      | false => rfl
      | true => exact (hZe (hZall.mp h)).elim
    simp only [hZfalse, Bool.false_eq_true, ↓reduceIte]
    by_cases hTwo : ∃ i ∈ st.rem, 2 ≤ (S i ∩ Zabs).card
    · left
      have hbTrue := hbad.mpr hTwo
      simp only [hbTrue, ↓reduceIte]
      exact ⟨decodeStep_eq_none_of_exists_two S stepIdx st hTwo, trivial⟩
    · right
      have hbFalse : ((setsToList S).zip rem).any
          (fun p => p.2 &&
            decide (2 ≤ rowInterCount p.1 (activeSet (setsToList S) rem mult))) = false := by
        cases h : ((setsToList S).zip rem).any _ with
        | false => rfl
        | true => exact (hTwo (hbad.mp h)).elim
      simp only [hbFalse, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨st', hst', hrem', hmult', haccSome', haccSame'⟩ :=
        decodeStep_eq_some_of_valid S stepIdx st hZe hTwo
      refine ⟨st', _, hst', rfl, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hSzip]
      · intro i
        simp only [hSzip, hZlist, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta,
          rowInterCount_eq_card, hrem']
        simp only [Finset.mem_filter, Finset.card_eq_zero, Bool.decide_and, Zabs, d]
      · simp [hm.mult_len, hZlist]
      · intro y
        have hmz : mult.zip (activeSet (setsToList S) rem mult) =
            (List.finRange s).map fun z => (st.mult z, decide (z ∈ Zabs)) := by
          apply List.ext_getElem
          · simp [hm.mult_len, hZlist]
          · intro k hk₁ hk₂
            simp only [List.length_map, List.length_finRange] at hk₂
            rw [List.getElem_zip, List.getElem_map, List.getElem_finRange]
            refine Prod.ext (hm.mult_get ⟨k, hk₂⟩) ?_
            simp [hZlist]
        simp only [hmz, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta, hmult']
        by_cases hy : y ∈ Zabs
        · have hy' : y ∈ Finset.univ.filter (fun y =>
            st.mult y = (st.rem.filter fun i => y ∈ S i).card ∧ 0 < st.mult y) := hy
          simp [hy, hy']
        · have hy' : y ∉ Finset.univ.filter (fun y =>
            st.mult y = (st.rem.filter fun i => y ∈ S i).card ∧ 0 < st.mult y) := hy
          simp [hy, hy']
      · simp [hSzip, hm.acc_len]
      · intro i
        have hSza : ((setsToList S).zip rem).zip acc =
            (List.finRange t).map fun j =>
              (((List.finRange s).map (fun y => decide (y ∈ S j)), decide (j ∈ st.rem)),
                (st.acc j).map Fin.val) := by
          apply List.ext_getElem
          · simp [hSzip, hm.acc_len]
          · intro k hk₁ hk₂
            simp only [List.length_map, List.length_finRange] at hk₂
            rw [List.getElem_zip, List.getElem_map, List.getElem_finRange]
            refine Prod.ext ?_ (hm.acc_get ⟨k, hk₂⟩)
            simp [hSzip]
        simp only [hSza, hZlist, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta,
          rowInterCount_eq_card]
        by_cases hi : i ∈ st.rem ∧ (S i ∩ Zabs).Nonempty
        · have hcardPos : 0 < (S i ∩ Zabs).card := Finset.card_pos.mpr hi.2
          have hcond : (decide (i ∈ st.rem) && decide (0 < (S i ∩ Zabs).card)) = true := by
            simp [hi.1, hcardPos]
          simp only [hcond, ↓reduceIte]
          have hle1 : (S i ∩ Zabs).card ≤ 1 := by
            by_contra hgt
            exact hTwo ⟨i, hi.1, by omega⟩
          have hcard1 : (S i ∩ Zabs).card = 1 := le_antisymm hle1 hcardPos
          obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hcard1
          rw [haccSome' i y₀ hi.1 hy₀, Option.map_some, rowInterFirst_eq_some (S i) Zabs hy₀]
        · have hcond : (decide (i ∈ st.rem) && decide (0 < (S i ∩ Zabs).card)) = false := by
            cases h1 : decide (i ∈ st.rem) with
            | false => rfl
            | true =>
              simp only [Bool.true_and, decide_eq_false_iff_not, not_lt, Nat.le_zero,
                Finset.card_eq_zero]
              by_contra hne'
              exact hi ⟨of_decide_eq_true h1, Finset.nonempty_iff_ne_empty.mpr hne'⟩
          simp only [hcond, Bool.false_eq_true, ↓reduceIte, haccSame' i hi]

private theorem decodeLoop_match {t s : ℕ} (S : Fin t → Finset (Fin s)) :
    ∀ fuel stepIdx (st : DecodeState t (Fin s)) (c : DecodeListTuple),
      StateMatch st c →
      (∃ st' c', decodeLoop S fuel stepIdx st = some st' ∧
          (decodeStepList (setsToList S))^[fuel] (some c) = some c' ∧
          StateMatch st' c' ∧ st'.rem = ∅) ∨
        (decodeLoop S fuel stepIdx st = none ∧
          ((decodeStepList (setsToList S))^[fuel] (some c) = none ∨
            ∃ c', (decodeStepList (setsToList S))^[fuel] (some c) = some c' ∧
              c'.1.all Bool.not = false)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro stepIdx st c hm
    by_cases hrem : st.rem = ∅
    · left
      refine ⟨st, c, ?_, rfl, hm, hrem⟩
      simp [decodeLoop_zero, hrem]
    · right
      refine ⟨by simp [decodeLoop_zero, hrem], Or.inr ⟨c, rfl, ?_⟩⟩
      cases h : c.1.all Bool.not with
      | false => rfl
      | true => exact (hrem ((rem_all_not_iff hm).mp h)).elim
  | succ fuel ih =>
    intro stepIdx st c hm
    by_cases hrem : st.rem = ∅
    · left
      have hfix : decodeStepList (setsToList S) (some c) = some c := by
        rcases c with ⟨rem, mult, acc⟩
        have hall := (rem_all_not_iff hm).mpr hrem
        simp [decodeStepList, hall]
      have hiter : (decodeStepList (setsToList S))^[fuel + 1] (some c) = some c := by
        clear ih
        induction fuel with
        | zero => simpa using hfix
        | succ n ihn =>
          rw [Function.iterate_succ_apply, hfix]
          exact ihn
      exact ⟨st, c, by simp [decodeLoop_succ, hrem], hiter, hm, hrem⟩
    · rcases decodeStepList_match S stepIdx hm hrem with ⟨h1, h2⟩ | ⟨st₁, c₁, h1, h2, hm₁⟩
      · right
        have hnone : ∀ n, (decodeStepList (setsToList S))^[n] none = none := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply]; exact ihn
        refine ⟨?_, Or.inl ?_⟩
        · simp [decodeLoop_succ, hrem, h1]
        · rw [Function.iterate_succ_apply, h2, hnone]
      · rw [Function.iterate_succ_apply, h2]
        have hloop : decodeLoop S (fuel + 1) stepIdx st = decodeLoop S fuel (stepIdx + 1) st₁ := by
          simp [decodeLoop_succ, hrem, h1]
        rw [hloop]
        exact ih (stepIdx + 1) st₁ c₁ hm₁

/-- **Exact semantic agreement (Lemma 1):** `decodeProfileList` on the list encodings of `S` and
`m` returns the list of decoded indices iff the abstract `decodeProfile S m` succeeds. -/
theorem decodeProfileList_eq_decodeProfile {t s : ℕ}
    (S : Fin t → Finset (Fin s)) (m : Fin s → ℕ) :
    decodeProfileList (setsToList S) (profileToList m) =
      (decodeProfile S m).map fun g => (List.finRange t).map fun i => (g i).val := by
  classical
  rw [decodeProfileList_eq_core]
  unfold decodeProfileListCore
  have hsum : (profileToList m).sum = ∑ y : Fin s, m y := by
    simp [profileToList, Fin.sum_univ_def]
  have hlen : (setsToList S).length = t := setsToList_length S
  rw [hsum, hlen]
  by_cases hsumEq : ∑ y : Fin s, m y = t
  · have hne : (∑ y : Fin s, m y != t) = false := by simp [hsumEq]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    let st0 : DecodeState t (Fin s) := ⟨Finset.univ, m, fun _ => none, fun _ => none⟩
    let c0 : DecodeListTuple :=
      (List.replicate t true, profileToList m, List.replicate t none)
    have hm0 : StateMatch st0 c0 := by
      refine ⟨by simp [c0], fun i => by simp [c0, st0], by simp [c0, profileToList],
        fun y => by simp [c0, profileToList, st0], by simp [c0], fun i => by simp [c0, st0]⟩
    rcases decodeLoop_match S t 0 st0 c0 hm0 with
      ⟨st', c', hloop, hiter, hm', hrem'⟩ | ⟨hloop, hiter⟩
    · rw [decodeProfile_eq_of_loop_some S m hsumEq hloop, hiter]
      rcases c' with ⟨rem', mult', acc'⟩
      have haccLen : acc'.length = t := hm'.acc_len
      have hremAll : rem'.all Bool.not = true := (rem_all_not_iff hm').mpr hrem'
      have haccAll : acc'.all Option.isSome = true ↔ ∀ i : Fin t, (st'.acc i).isSome := by
        rw [List.all_eq_true]
        constructor
        · intro h i
          have hmem : acc'[i.val]'(by omega) ∈ acc' := List.getElem_mem _
          have hspec := h _ hmem
          rw [hm'.acc_get i, Option.isSome_map] at hspec
          exact hspec
        · intro h a ha
          rw [List.mem_iff_getElem] at ha
          obtain ⟨k, hk, rfl⟩ := ha
          have hk' : k < t := by omega
          rw [hm'.acc_get ⟨k, hk'⟩, Option.isSome_map]
          exact h ⟨k, hk'⟩
      by_cases hall : ∀ i : Fin t, (st'.acc i).isSome
      · rw [dite_eq_left hall]
        simp only [hremAll, haccAll.mpr hall, Bool.and_self, ↓reduceIte,
          Option.map_some, Option.some.injEq]
        apply List.ext_getElem
        · simp [haccLen]
        · intro k hk₁ hk₂
          simp only [List.length_map, List.length_finRange] at hk₂
          rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
          have hget := hm'.acc_get ⟨k, hk₂⟩
          dsimp only at hget
          rw [hget]
          cases hacc : st'.acc ⟨k, hk₂⟩ with
          | none =>
            have := hall ⟨k, hk₂⟩
            simp [hacc] at this
          | some y => simp [hacc]
      · have haccFalse : acc'.all Option.isSome = false := by
          cases h : acc'.all Option.isSome with
          | false => rfl
          | true => exact (hall (haccAll.mp h)).elim
        rw [dite_eq_right hall]
        simp only [haccFalse, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.map_none]
    · rw [decodeProfile_eq_of_loop_none S m hloop]
      rcases hiter with hnone | ⟨⟨rem', mult', acc'⟩, hsome, hfalse⟩
      · rw [hnone]; rfl
      · rw [hsome]
        simp only [hfalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  · have hne : (∑ y : Fin s, m y != t) = true := by simp [hsumEq]
    rw [decodeProfile_eq_none_of_sum_ne S m hsumEq]
    simp only [hne, ↓reduceIte, Option.map_none]

/-- **Soundness of the polynomial-time list decoder (Lemma 1):** if `decodeProfileList` returns
`some L`, then `L` encodes a realizable choice vector with profile `m`. -/
theorem decodeProfileList_sound {t s : ℕ}
    (S : Fin t → Finset (Fin s)) (m : Fin s → ℕ) {L : List ℕ}
    (h : decodeProfileList (setsToList S) (profileToList m) = some L) :
    ∃ g : Fin t → Fin s,
      IsRealizableChoice S g ∧ choiceProfile g = m ∧
        L = (List.finRange t).map fun i => (g i).val := by
  rw [decodeProfileList_eq_decodeProfile, Option.map_eq_some_iff] at h
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨hreal, hprof⟩ := decodeProfile_sound S m hg
  exact ⟨g, hreal, hprof, rfl⟩

/-- **Completeness and uniqueness of the polynomial-time list decoder (Lemma 1):** if `g` is
realizable for `S` with profile `m`, then `decodeProfileList` outputs exactly the index list
of `g`. -/
theorem decodeProfileList_complete {t s : ℕ}
    (S : Fin t → Finset (Fin s)) (g : Fin t → Fin s) (hreal : IsRealizableChoice S g) :
    decodeProfileList (setsToList S) (profileToList (choiceProfile g)) =
      some ((List.finRange t).map fun i => (g i).val) := by
  have hne : ∀ i : Fin t, (S i).Nonempty := fun i => ⟨g i, hreal.mem i⟩
  rw [decodeProfileList_eq_decodeProfile, decodeProfile_complete S hne hreal, Option.map_some]

end SemanticBridge

end Papers.arxiv_2608_19505
