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

public import Papers.arxiv_2608_19505.Defs
public import Papers.arxiv_2608_19505.PatternEnumTM
public import Papers.arxiv_2608_19505.RadixMerge
public import Papers.arxiv_2608_19505.LayeredDP
public import Papers.arxiv_2608_19505.StateCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import Papers.arxiv_2608_19505.ProfileDecoding
import Papers.arxiv_2608_19505.MaxAntichainTM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layered Weak-Composition Enumeration for Branch 2 Candidate Profiles

This module enumerates all candidate multiplicity profiles $(M_u)_{u \in X^+}$ summing to
$t = |B^+|$ using `layeredDP` from `LayeredDP.lean`, achieving multi-tape TM time
$O((\binom{n}{k} + 1) \cdot (n + 1)^D)$ whenever $2 k < n$.

## Main definitions

* `CompCtx`, `expandComp`, `initCompLayer`, `compLayer`, `enumProfiles`: layered weak-composition
  enumerator.
* `enumProfilesOfPoset`, `branch2ProfileBound`: poset-level candidate profile enumeration.

## Main results

* `compLayer_invariant`, `length_compLayer_le_choose`, `enumProfiles_spec`: correctness and layer
  cardinality bounds for weak-composition enumeration.
* `enumProfilesOfPoset_inO`: multi-tape TM time and space bound for candidate profile enumeration.
-/

public section

namespace Papers.arxiv_2608_19505

open Turing.MultiTapeTM

/-! ## Part 4: Layered weak-composition enumeration for candidate profiles -/

section ProfileEnumerationTM

/-- Context `(n, s)` for enumerating weak compositions of `t` into `s ≥ 1` parts bounded by `n`. -/
abbrev CompCtx : Type := ℕ × ℕ

/-- One step of weak-composition enumeration. Each entry key packs `s + 2` fixed-width counters
`(j, rem, m_0, …, m_{s-1})` of width `bw = bwOf n` with weight `1`.
- If `j + 1 < s`, branches over `c ∈ {0, …, rem}` setting `m_j := c`, `rem := rem - c`, `j := j+1`.
- If `j + 1 = s`, deterministically sets `m_j := rem`, `rem := 0`, `j := j + 1`. -/
def expandComp (p : CompCtx × Entry) : List Entry :=
  let n := p.1.1
  let s := p.1.2
  let bw := bwOf n
  let vals := unpackList n (s + 2) bw p.2.1
  let j := vals.getD 0 0
  let rem := vals.getD 1 0
  let m := vals.drop 2
  if j + 1 < s then
    (List.range (rem + 1)).map fun c =>
      let m' := (List.range s).map fun i => if i == j then c else m.getD i 0
      (packList bw ((j + 1) :: (rem - c) :: m'), 1)
  else if j + 1 == s then
    let m' := (List.range s).map fun i => if i == j then rem else m.getD i 0
    [(packList bw ((j + 1) :: 0 :: m'), 1)]
  else
    []

/-- Initial entry list for weak-composition enumeration of `t` into `s` parts. -/
def initCompLayer (n t s : ℕ) : List Entry :=
  [(packList (bwOf n) (0 :: t :: List.replicate s 0), 1)]

/-- `r`-th layer of weak-composition enumeration for `s ≥ 1`. -/
def compLayer (n t s r : ℕ) : List Entry :=
  layeredDP expandComp r (n, s) ((s + 2) * bwOf n) (initCompLayer n t s)

/-- Enumerate all candidate profiles `(m_0, …, m_{s-1})` of `t` into `s` parts as entries
`(packList (bwOf n) m, 1)` (returning `[([], 1)]` when `s = 0` and `t = 0`). -/
def enumProfiles (n t s : ℕ) : List Entry :=
  if s == 0 then
    if t == 0 then [([], 1)] else []
  else
    flatMapList (fun q : ℕ × Entry => [(q.2.1.drop (2 * bwOf q.1), 1)]) n (compLayer n t s s)

/-- Every entry emitted by `expandComp` has key length `(s + 2) * bwOf n` and weight `1`. -/
theorem expandComp_mem_props {n s : ℕ} {e e' : Entry}
    (he' : e' ∈ expandComp ((n, s), e)) :
    e'.1.length = (s + 2) * bwOf n ∧ e'.2 = 1 := by
  unfold expandComp at he'
  dsimp only at he'
  split_ifs at he'
  · rw [List.mem_map] at he'
    obtain ⟨_, _, rfl⟩ := he'
    simp [length_packList]
  · rw [List.mem_singleton] at he'
    subst he'
    simp [length_packList]
  · cases he'

/-- `expandComp` emits at most `n + 1` entries from any state. -/
theorem length_expandComp_le (n s : ℕ) (e : Entry) :
    (expandComp ((n, s), e)).length ≤ n + 1 := by
  unfold expandComp
  dsimp only
  split_ifs
  · simp only [List.length_map, List.length_range]
    have hrem : (unpackList n (s + 2) (bwOf n) e.1).getD 1 0 ≤ n := by
      rw [List.getD_eq_getElem?_getD]
      cases h : (unpackList n (s + 2) (bwOf n) e.1)[1]? with
      | none => simp
      | some v =>
        simp only [Option.getD_some]
        exact mem_unpackList_le (List.mem_of_getElem? h)
    omega
  · simp
  · simp

/-- `expandComp` is computable in polynomial time on a multi-tape TM. -/
theorem expandComp_polyTime :
    ComputableInPolyTime expandComp
      (encPair (encPair encUnary encUnary) encEntry) (encList encEntry) := by
  unfold expandComp
  let encIn := encPair (encPair encUnary encUnary) encEntry
  have hn : ComputableInPolyTime (fun p : CompCtx × Entry => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  have hs : ComputableInPolyTime (fun p : CompCtx × Entry => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  have hbits : ComputableInPolyTime (fun p : CompCtx × Entry => p.2.1) encIn encBits :=
    (ComputableInPolyTime.fst encBits encNat).comp (ComputableInPolyTime.snd _ _)
  have hbw : ComputableInPolyTime (fun p : CompCtx × Entry => bwOf p.1.1) encIn encUnary :=
    bwOf_polyTime.comp hn
  have hs2 : ComputableInPolyTime (fun p : CompCtx × Entry => p.1.2 + 2) encIn encUnary :=
    ComputableInPolyTime.unary_add' hs (ComputableInPolyTime.const 2)
  have hvals : ComputableInPolyTime
      (fun p : CompCtx × Entry => unpackList p.1.1 (p.1.2 + 2) (bwOf p.1.1) p.2.1)
      encIn (encList encUnary) :=
    unpackList_polyTime.comp ((hn.prod hs2).prod (hbw.prod hbits))
  have hj : ComputableInPolyTime
      (fun p : CompCtx × Entry => (unpackList p.1.1 (p.1.2 + 2) (bwOf p.1.1) p.2.1).getD 0 0)
      encIn encUnary :=
    (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp
      (hvals.prod (ComputableInPolyTime.const 0))
  have hrem : ComputableInPolyTime
      (fun p : CompCtx × Entry => (unpackList p.1.1 (p.1.2 + 2) (bwOf p.1.1) p.2.1).getD 1 0)
      encIn encUnary :=
    (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp
      (hvals.prod (ComputableInPolyTime.const 1))
  have hm : ComputableInPolyTime
      (fun p : CompCtx × Entry => (unpackList p.1.1 (p.1.2 + 2) (bwOf p.1.1) p.2.1).drop 2)
      encIn (encList encUnary) :=
    ComputableInPolyTime.listDropWithInput hvals (ComputableInPolyTime.const 2)
  have hj1 : ComputableInPolyTime
      (fun p : CompCtx × Entry =>
        (unpackList p.1.1 (p.1.2 + 2) (bwOf p.1.1) p.2.1).getD 0 0 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add' hj (ComputableInPolyTime.const 1)
  have hCond1 : ComputableInPolyTime
      (fun p : CompCtx × Entry =>
        decide ((unpackList p.1.1 (p.1.2 + 2) (bwOf p.1.1) p.2.1).getD 0 0 + 1 < p.1.2))
      encIn encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp hj1)
      (ComputableInPolyTime.unary_to_binary.comp hs)
  have hCond2 : ComputableInPolyTime
      (fun p : CompCtx × Entry =>
        ((unpackList p.1.1 (p.1.2 + 2) (bwOf p.1.1) p.2.1).getD 0 0 + 1) == p.1.2)
      encIn encBool :=
    ComputableInPolyTime.beq hj1 hs
  have hBr1 : ComputableInPolyTime
      (fun p : CompCtx × Entry =>
        let vals := unpackList p.1.1 (p.1.2 + 2) (bwOf p.1.1) p.2.1
        let j := vals.getD 0 0
        let rem := vals.getD 1 0
        let m := vals.drop 2
        (List.range (rem + 1)).map fun c =>
          let m' := (List.range p.1.2).map fun i => if i == j then c else m.getD i 0
          (packList (bwOf p.1.1) ((j + 1) :: (rem - c) :: m'), 1))
      encIn (encList encEntry) := by
    have hRangeRem := ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' hrem (ComputableInPolyTime.const 1))
    refine ComputableInPolyTime.mapWithInput hRangeRem ?_
    let encQ := encPair encIn encUnary
    have hbw' := hbw.comp (ComputableInPolyTime.fst encIn encUnary)
    have hs' := hs.comp (ComputableInPolyTime.fst encIn encUnary)
    have hj' := hj.comp (ComputableInPolyTime.fst encIn encUnary)
    have hj1' := hj1.comp (ComputableInPolyTime.fst encIn encUnary)
    have hrem' := hrem.comp (ComputableInPolyTime.fst encIn encUnary)
    have hm' := hm.comp (ComputableInPolyTime.fst encIn encUnary)
    have hc' := ComputableInPolyTime.snd encIn encUnary
    have hmNew : ComputableInPolyTime
        (fun q : (CompCtx × Entry) × ℕ =>
          (List.range q.1.1.2).map fun i =>
            if i == (unpackList q.1.1.1 (q.1.1.2 + 2) (bwOf q.1.1.1) q.1.2.1).getD 0 0 then q.2
            else ((unpackList q.1.1.1 (q.1.1.2 + 2) (bwOf q.1.1.1) q.1.2.1).drop 2).getD i 0)
        encQ (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hs') ?_
      have hj'' := hj'.comp (ComputableInPolyTime.fst encQ encUnary)
      have hc'' := hc'.comp (ComputableInPolyTime.fst encQ encUnary)
      have hm'' := hm'.comp (ComputableInPolyTime.fst encQ encUnary)
      have hi'' := ComputableInPolyTime.snd encQ encUnary
      exact ComputableInPolyTime.ite (ComputableInPolyTime.beq hi'' hj'') hc''
        ((ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hm''.prod hi''))
    have hRemSub : ComputableInPolyTime
        (fun q : (CompCtx × Entry) × ℕ =>
          (unpackList q.1.1.1 (q.1.1.2 + 2) (bwOf q.1.1.1) q.1.2.1).getD 1 0 - q.2)
        encQ encUnary :=
      ComputableInPolyTime.unary_sub' hrem' hc'
    have hVec := ComputableInPolyTime.cons' hj1' (ComputableInPolyTime.cons' hRemSub hmNew)
    exact (packList_polyTime.comp (hbw'.prod hVec)).prod (ComputableInPolyTime.const 1)
  have hBr2 : ComputableInPolyTime
      (fun p : CompCtx × Entry =>
        let vals := unpackList p.1.1 (p.1.2 + 2) (bwOf p.1.1) p.2.1
        let j := vals.getD 0 0
        let rem := vals.getD 1 0
        let m := vals.drop 2
        let m' := (List.range p.1.2).map fun i => if i == j then rem else m.getD i 0
        [(packList (bwOf p.1.1) ((j + 1) :: 0 :: m'), 1)])
      encIn (encList encEntry) := by
    have hmNew : ComputableInPolyTime
        (fun p : CompCtx × Entry =>
          (List.range p.1.2).map fun i =>
            if i == (unpackList p.1.1 (p.1.2 + 2) (bwOf p.1.1) p.2.1).getD 0 0 then
              (unpackList p.1.1 (p.1.2 + 2) (bwOf p.1.1) p.2.1).getD 1 0
            else ((unpackList p.1.1 (p.1.2 + 2) (bwOf p.1.1) p.2.1).drop 2).getD i 0)
        encIn (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hs) ?_
      have hj' := hj.comp (ComputableInPolyTime.fst encIn encUnary)
      have hrem' := hrem.comp (ComputableInPolyTime.fst encIn encUnary)
      have hm' := hm.comp (ComputableInPolyTime.fst encIn encUnary)
      have hi' := ComputableInPolyTime.snd encIn encUnary
      exact ComputableInPolyTime.ite (ComputableInPolyTime.beq hi' hj') hrem'
        ((ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hm'.prod hi'))
    have hVec := ComputableInPolyTime.cons' hj1
      (ComputableInPolyTime.cons' (ComputableInPolyTime.const 0) hmNew)
    exact ComputableInPolyTime.cons'
      ((packList_polyTime.comp (hbw.prod hVec)).prod (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const [])
  have hIte := ComputableInPolyTime.ite hCond1 hBr1
    (ComputableInPolyTime.ite hCond2 hBr2 (ComputableInPolyTime.const []))
  convert hIte using 1
  funext p
  dsimp only
  by_cases h1 : (unpackList p.1.1 (p.1.2 + 2) (bwOf p.1.1) p.2.1).getD 0 0 + 1 < p.1.2
  · simp only [h1, decide_true, ↓reduceIte]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Valid partial composition predicate at layer `r ≤ s`: `m` has length `s`, entries `i ≥ r` are
`0`, `m.sum ≤ t`, and if `r = s` then `m.sum = t`. -/
def IsPartialComp (t s r : ℕ) (m : List ℕ) : Prop :=
  m.length = s ∧ (∀ i, r ≤ i → m.getD i 0 = 0) ∧ m.sum ≤ t ∧ (r = s → m.sum = t)

/-- Layer invariant for `compLayer n t s r` when `t ≤ n`, `1 ≤ s`, `s ≤ n`, and `r ≤ s`. -/
theorem compLayer_invariant {n t s : ℕ} (ht : t ≤ n) (hs : 1 ≤ s) (hsN : s ≤ n) :
    ∀ r ≤ s,
      let L := compLayer n t s r
      (L.map Prod.fst).Nodup ∧
      (∀ e ∈ L, e.1.length = (s + 2) * bwOf n ∧ 0 < e.2) ∧
      (∀ e ∈ L, ∃ m : List ℕ, IsPartialComp t s r m ∧
        e.1 = packList (bwOf n) (r :: (t - m.sum) :: m)) ∧
      (∀ m : List ℕ, IsPartialComp t s r m →
        packList (bwOf n) (r :: (t - m.sum) :: m) ∈ L.map Prod.fst) := by
  intro r
  induction r with
  | zero =>
    intro _
    have hL : compLayer n t s 0 = initCompLayer n t s := by
      unfold compLayer; exact layeredDP_zero _ _ _ _
    rw [hL]
    unfold initCompLayer
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he; simp [length_packList]
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      refine ⟨List.replicate s 0, ⟨by simp, fun i _ => ?_, by simp, fun h => by omega⟩, by simp⟩
      rw [List.getD_eq_getElem?_getD]
      cases h : (List.replicate s 0)[i]? with
      | none => rfl
      | some v =>
        have hv : i < s ∧ 0 = v := by simpa [List.getElem?_replicate] using h
        exact hv.2.symm
    · intro m ⟨hlen, hzero, _, _⟩
      have hm0 : m = List.replicate s 0 := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi _
        have hget := hzero i (Nat.zero_le i)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hget
        simpa using hget
      subst hm0
      simp
  | succ r ih =>
    intro hr
    obtain ⟨hnd, hprops, hmem, hcomp⟩ := ih (by omega)
    have hStep : compLayer n t s (r + 1) =
        dpLayerStep expandComp (n, s) ((s + 2) * bwOf n) (compLayer n t s r) := by
      unfold compLayer; exact layeredDP_succ _ _ _ _ _
    rw [hStep]
    have hlenExp : ∀ e ∈ compLayer n t s r, ∀ e' ∈ expandComp ((n, s), e),
        e'.1.length = (s + 2) * bwOf n := fun _ _ _ he' => (expandComp_mem_props he').1
    obtain ⟨_, _, hnd', hpos', hmemKey'⟩ :=
      dpLayerStep_spec expandComp (n, s) ((s + 2) * bwOf n) (compLayer n t s r) hlenExp
    have hUnpack : ∀ (m : List ℕ), IsPartialComp t s r m →
        unpackList n (s + 2) (bwOf n) (packList (bwOf n) (r :: (t - m.sum) :: m)) =
          r :: (t - m.sum) :: m := fun m ⟨hlen, _, hsum, _⟩ => by
      have hcap : ∀ v ∈ (r :: (t - m.sum) :: m), v ≤ n := by
        intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl | rfl | hvm
        · omega
        · omega
        · exact (List.le_sum_of_mem hvm).trans (hsum.trans ht)
      have hbw : ∀ v ∈ (r :: (t - m.sum) :: m), v < 2 ^ bwOf n := fun v hv =>
        lt_two_pow_bwOf (hcap v hv)
      have hlen2 : (r :: (t - m.sum) :: m).length = s + 2 := by simp [hlen]
      simpa [hlen2] using unpackList_packList (cap := n) (bw := bwOf n) hcap hbw
    have hSumSet : ∀ (m : List ℕ) (c : ℕ), m.length = s → m.getD r 0 = 0 →
        let m' := (List.range s).map fun i => if i == r then c else m.getD i 0
        m'.length = s ∧ m'.sum = m.sum + c ∧
        (∀ i < s, m'.getD i 0 = if i = r then c else m.getD i 0) := by
      intro m c hlen hr0
      refine ⟨by simp, ?_, ?_⟩
      · have hsplit : ∀ k ≤ s,
            ((List.range k).map fun i => if i == r then c else m.getD i 0).sum =
              ((List.range k).map fun i => m.getD i 0).sum + if r < k then c else 0 := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            intro hk
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton, ihk (by omega)]
            by_cases hkr : k = r
            · subst hkr
              have hlt1 : k < k + 1 := Nat.lt_succ_self k
              have hlt2 : ¬ k < k := Nat.lt_irrefl k
              rw [List.getD_eq_getElem?_getD] at hr0
              simp only [beq_self_eq_true, ↓reduceIte, hlt1, hlt2, List.getD_eq_getElem?_getD,
                hr0, Nat.add_zero]
            · have hbeq : (k == r) = false := by simp [hkr]
              have hiff : r < k + 1 ↔ r < k := by omega
              by_cases hlt : r < k
              · have hlt' : r < k + 1 := hiff.mpr hlt
                simp [hbeq, hlt, hlt']; omega
              · have hlt' : ¬ r < k + 1 := mt hiff.mp hlt
                simp [hbeq, hlt, hlt']
        have hfull := hsplit s le_rfl
        have hrlt : r < s := by omega
        have hmSum : ((List.range s).map fun i => m.getD i 0).sum = m.sum := by
          congr 1
          apply List.ext_getElem (by simp [hlen])
          intro i hi _
          simp only [List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hmSum, ite_eq_left_iff.mpr fun h => (h hrlt).elim] at hfull
        exact hfull
      · intro i hi
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
          List.getElem_map, List.getElem_range]
        by_cases hir : i = r <;> simp [hir]
    refine ⟨hnd', fun e he => ⟨(hpos' e he).2, (hpos' e he).1⟩, ?_, ?_⟩
    · intro e' he'
      have hposSum : 0 < ((compLayer n t s r).map
          fun e => listWeight (expandComp ((n, s), e)) e'.1).sum :=
        (hmemKey' e'.1).mp (List.mem_map_of_mem he')
      have hexPos : ∃ e ∈ compLayer n t s r, 0 < listWeight (expandComp ((n, s), e)) e'.1 := by
        by_contra hall
        push Not at hall
        have hzero : ((compLayer n t s r).map
            fun e => listWeight (expandComp ((n, s), e)) e'.1).sum = 0 := by
          rw [List.sum_eq_zero_iff]
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨e, he, rfl⟩ := hx
          exact Nat.le_zero.mp (hall e he)
        omega
      obtain ⟨e, he, hwtPos⟩ := hexPos
      obtain ⟨m, hm, heKey⟩ := hmem e he
      have hmsum : m.sum ≤ t := hm.2.2.1
      have hexMem : ∃ e2 ∈ expandComp ((n, s), e), e2.1 = e'.1 := by
        rw [listWeight_eq] at hwtPos
        by_contra hnone
        push Not at hnone
        have hf : (expandComp ((n, s), e)).filter (fun x => decide (x.1 = e'.1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx; simp only [decide_eq_true_eq]; exact hnone x hx
        simp [hf] at hwtPos
      obtain ⟨e2, he2, he2Key⟩ := hexMem
      unfold expandComp at he2
      dsimp only at he2
      rw [heKey, hUnpack m hm] at he2
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons,
        List.drop_zero] at he2
      split_ifs at he2 with hlt1 hEq1
      · rw [List.mem_map] at he2
        obtain ⟨c, hcR, rfl⟩ := he2
        have hcle : c ≤ t - m.sum := Nat.lt_succ_iff.mp (List.mem_range.mp hcR)
        obtain ⟨hm'len, hm'sum, hm'get⟩ := hSumSet m c hm.1 (hm.2.1 r le_rfl)
        refine ⟨(List.range s).map fun i => if i == r then c else m.getD i 0,
          ⟨hm'len, fun i hi => ?_, by omega, fun hrs => by omega⟩, ?_⟩
        · by_cases his : i < s
          · rw [hm'get i his, ite_eq_right_iff.mpr fun h => by omega]
            exact hm.2.1 i (by omega)
          · rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by simp; omega), Option.getD_none]
        · dsimp only at he2Key
          rw [← he2Key, hm'sum]
          have hsub : t - m.sum - c = t - (m.sum + c) := by omega
          rw [hsub]
      · rw [List.mem_singleton] at he2
        subst he2
        have hrs : r + 1 = s := by simpa using hEq1
        obtain ⟨hm'len, hm'sum, hm'get⟩ := hSumSet m (t - m.sum) hm.1 (hm.2.1 r le_rfl)
        refine ⟨(List.range s).map fun i => if i == r then t - m.sum else m.getD i 0,
          ⟨hm'len, fun i hi => ?_, by omega, fun _ => by omega⟩, ?_⟩
        · by_cases his : i < s
          · omega
          · rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by simp; omega), Option.getD_none]
        · dsimp only at he2Key
          rw [← he2Key, hm'sum]
          have hsub : 0 = t - (m.sum + (t - m.sum)) := by omega
          rw [hsub]
      · cases he2
    · intro m' hm'
      rw [hmemKey']
      have hm'Len : m'.length = s := hm'.1
      have hm'SumLe : m'.sum ≤ t := hm'.2.2.1
      let c := m'.getD r 0
      let m := (List.range s).map fun i => if i == r then 0 else m'.getD i 0
      have hrlt : r < s := by omega
      have hcr : c ≤ m'.sum := by
        have hget : m'[r]'(by rw [hm'Len]; exact hrlt) = c := by
          dsimp only [c]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hm'Len]; exact hrlt),
            Option.getD_some]
        rw [← hget]
        exact List.le_sum_of_mem (List.getElem_mem _)
      have hmLen : m.length = s := by simp [m]
      have hmGet : ∀ i < s, m.getD i 0 = if i = r then 0 else m'.getD i 0 := fun i hi => by
        dsimp only [m]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
          Option.getD_some, List.getElem_map, List.getElem_range]
        by_cases hir : i = r <;> simp [hir]
      have hmZero : ∀ i, r ≤ i → m.getD i 0 = 0 := fun i hi => by
        by_cases his : i < s
        · rw [hmGet i his]
          by_cases hir : i = r
          · simp [hir]
          · simp only [hir, ↓reduceIte]
            exact hm'.2.1 i (by omega)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      have hm'Eq : m' = (List.range s).map fun i => if i == r then c else m.getD i 0 := by
        apply List.ext_getElem (by simp [hm'Len])
        intro i hi _
        have his : i < s := by omega
        simp only [List.getElem_map, List.getElem_range]
        by_cases hir : i = r
        · subst hir
          simp only [beq_self_eq_true, ↓reduceIte, c]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        · have hbeq : (i == r) = false := by simp [hir]
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          rw [hmGet i his, ite_eq_right_iff.mpr fun h => (hir h).elim,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hmSumEq : m'.sum = m.sum + c := by
        have hss := (hSumSet m c hmLen (hmZero r le_rfl)).2.1
        rwa [← hm'Eq] at hss
      have hmValid : IsPartialComp t s r m :=
        ⟨hmLen, hmZero, by omega, fun h => by omega⟩
      have hmIn := hcomp m hmValid
      rw [List.mem_map] at hmIn
      obtain ⟨e, he, heKey⟩ := hmIn
      have heMemExp : (packList (bwOf n) ((r + 1) :: (t - m'.sum) :: m'), 1) ∈
          expandComp ((n, s), e) := by
        unfold expandComp
        dsimp only
        rw [heKey, hUnpack m hmValid]
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
        by_cases hlt1 : r + 1 < s
        · rw [ite_eq_left_iff.mpr fun h => (h hlt1).elim, List.mem_map]
          refine ⟨c, List.mem_range.mpr (by omega), ?_⟩
          have hsub : t - m.sum - c = t - m'.sum := by omega
          rw [hsub, ← hm'Eq]
        · have hrs : r + 1 = s := by omega
          have hbeq : ((r + 1) == s) = true := by simp [hrs]
          have hm'sumT : m'.sum = t := hm'.2.2.2 hrs
          rw [ite_eq_right_iff.mpr fun h => (hlt1 h).elim,
            ite_eq_left_iff.mpr fun h => (h hbeq).elim, List.mem_singleton]
          have hceq : t - m.sum = c := by omega
          have hrem0 : t - m'.sum = 0 := by omega
          congr 2
          rw [hrem0, hceq, ← hm'Eq]
      have hwtPos : 0 < listWeight (expandComp ((n, s), e))
          (packList (bwOf n) ((r + 1) :: (t - m'.sum) :: m')) := by
        rw [listWeight_eq]
        have hmemF : (packList (bwOf n) ((r + 1) :: (t - m'.sum) :: m'), 1) ∈
            (expandComp ((n, s), e)).filter
              fun x => decide (x.1 = packList (bwOf n) ((r + 1) :: (t - m'.sum) :: m')) :=
          List.mem_filter.mpr ⟨heMemExp, by simp only [decide_eq_true_eq]⟩
        have h1 : 1 ≤ (((expandComp ((n, s), e)).filter
            fun x => decide (x.1 = packList (bwOf n) ((r + 1) :: (t - m'.sum) :: m'))).map
            Prod.snd).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hmemF)
        omega
      have hle : listWeight (expandComp ((n, s), e))
            (packList (bwOf n) ((r + 1) :: (t - m'.sum) :: m')) ≤
          ((compLayer n t s r).map fun e0 =>
            listWeight (expandComp ((n, s), e0))
              (packList (bwOf n) ((r + 1) :: (t - m'.sum) :: m'))).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem he)
      omega

private theorem length_compLayer_le_choose_succ {n s t r : ℕ}
    (ht : t ≤ n) (hs1 : 1 ≤ s) (hsN : s ≤ n) (hr : r ≤ s) :
    (compLayer n t s r).length ≤ (t + r).choose r := by
  obtain ⟨hnd, _, hmem, _⟩ := compLayer_invariant ht hs1 hsN r hr
  have hlen : (compLayer n t s r).length = ((compLayer n t s r).map Prod.fst).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [hlen, ← card_weakCompositions r t]
  refine Finset.card_le_card_of_injOn
    (fun bits =>
      let vals := unpackList n (s + 2) (bwOf n) bits
      let rem := vals.getD 1 0
      let m := vals.drop 2
      fun i : Fin (r + 1) =>
        if i.val < r then ⟨min (m.getD i.val 0) t, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
        else ⟨min rem t, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
    (fun bits hbits => ?_) (fun bits₁ h₁ bits₂ h₂ heq => ?_)
  · rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hbits
    obtain ⟨e, he, rfl⟩ := hbits
    obtain ⟨m, hm, heKey⟩ := hmem e he
    have hmlen : m.length = s := hm.1
    have hmsumLe : m.sum ≤ t := hm.2.2.1
    have hcap : ∀ v ∈ (r :: (t - m.sum) :: m), v ≤ n := fun v hv => by
      simp only [List.mem_cons] at hv
      rcases hv with rfl | rfl | hvm
      · omega
      · omega
      · exact (List.le_sum_of_mem hvm).trans (hmsumLe.trans ht)
    have hunp : unpackList n (s + 2) (bwOf n) e.1 = r :: (t - m.sum) :: m := by
      rw [heKey]
      have hlen2 : (r :: (t - m.sum) :: m).length = s + 2 := by simp [hmlen]
      simpa [hlen2] using unpackList_packList (cap := n) (bw := bwOf n) hcap
        (fun v hv => lt_two_pow_bwOf (hcap v hv))
    rw [Finset.mem_coe, mem_weakCompositions]
    simp only [hunp, List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons,
      List.drop_zero]
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ (Fin.last r).val < r := Nat.lt_irrefl r
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, hlast]
    rw [Nat.min_eq_left (Nat.sub_le t m.sum)]
    have hsumR : ∑ i : Fin r, min (m.getD i.val 0) t = m.sum := by
      have h1 : ∀ i : Fin r, min (m.getD i.val 0) t =
          m[i.val]'(by omega) := fun i => by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact Nat.min_eq_left ((List.le_sum_of_mem (List.getElem_mem _)).trans hmsumLe)
      simp only [h1]
      have hdrop0 : (m.drop r).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro x hx
        rw [List.mem_iff_getElem] at hx
        obtain ⟨idx, hidx, rfl⟩ := hx
        rw [List.getElem_drop]
        have hget := hm.2.1 (r + idx) (Nat.le_add_right r idx)
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp at hidx; omega), Option.getD_some] at hget
        exact hget
      have hms : m.sum = (m.take r).sum := by
        have := congrArg List.sum (List.take_append_drop r m)
        rw [List.sum_append, hdrop0, Nat.add_zero] at this
        exact this.symm
      rw [hms, Fin.sum_univ_def]
      congr 1
      apply List.ext_getElem (by simp [hmlen]; omega)
      intro i hi _
      simp [List.getElem_finRange, List.getElem_take]
    rw [hsumR]
    omega
  · rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at h₁ h₂
    obtain ⟨e₁, he₁, rfl⟩ := h₁
    obtain ⟨e₂, he₂, rfl⟩ := h₂
    obtain ⟨m₁, hm₁, hK₁⟩ := hmem e₁ he₁
    obtain ⟨m₂, hm₂, hK₂⟩ := hmem e₂ he₂
    have hunp : ∀ m, IsPartialComp t s r m →
        unpackList n (s + 2) (bwOf n) (packList (bwOf n) (r :: (t - m.sum) :: m)) =
          r :: (t - m.sum) :: m := fun m hm => by
      have hcap : ∀ v ∈ (r :: (t - m.sum) :: m), v ≤ n := fun v hv => by
        simp only [List.mem_cons] at hv
        rcases hv with rfl | rfl | hvm
        · omega
        · omega
        · exact (List.le_sum_of_mem hvm).trans (hm.2.2.1.trans ht)
      have hlen2 : (r :: (t - m.sum) :: m).length = s + 2 := by simp [hm.1]
      simpa [hlen2] using unpackList_packList (cap := n) (bw := bwOf n) hcap
        (fun v hv => lt_two_pow_bwOf (hcap v hv))
    have hmEq : m₁ = m₂ := by
      apply List.ext_getElem (hm₁.1.trans hm₂.1.symm)
      intro i hi₁ hi₂
      by_cases hir : i < r
      · have hf := congrArg (fun f : Fin (r + 1) → Fin (t + 1) => (f ⟨i, by omega⟩).val) heq
        dsimp only at hf
        simp only [hir, ↓reduceIte] at hf
        rw [hK₁, hK₂, hunp m₁ hm₁, hunp m₂ hm₂] at hf
        simp only [List.drop_succ_cons, List.drop_zero] at hf
        have h1 : m₁.getD i 0 = m₁[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some]
        have h2 : m₂.getD i 0 = m₂[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
        rw [h1, h2, Nat.min_eq_left ((List.le_sum_of_mem (List.getElem_mem hi₁)).trans hm₁.2.2.1),
          Nat.min_eq_left ((List.le_sum_of_mem (List.getElem_mem hi₂)).trans hm₂.2.2.1)] at hf
        exact hf
      · have h1 := hm₁.2.1 i (by omega)
        have h2 := hm₂.2.1 i (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some] at h1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some] at h2
        rw [h1, h2]
    rw [hK₁, hK₂, hmEq]

/-- Exact layer size bound for weak-composition enumeration: at every layer `r ≤ s`, when
`t ≤ n - k`, `2 * s ≤ k`, and `2 * k < n`, `compLayer n t s r` has at most `n.choose k` entries. -/
theorem length_compLayer_le_choose {n k s t r : ℕ}
    (hs1 : 1 ≤ s) (ht : t ≤ n - k) (hs : 2 * s ≤ k) (hk : 2 * k < n) (hr : r ≤ s) :
    (compLayer n t s r).length ≤ n.choose k := by
  have htn : t ≤ n := by omega
  have hsN : s ≤ n := by omega
  by_cases hrs : r = s
  · subst hrs
    obtain ⟨hnd, _, hmem, _⟩ := compLayer_invariant htn hs1 hsN r le_rfl
    have hlen : (compLayer n t r r).length = ((compLayer n t r r).map Prod.fst).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, List.length_map]
    rw [hlen]
    have hcard : ((compLayer n t r r).map Prod.fst).toFinset.card ≤
        (weakCompositions r t).card := by
      refine Finset.card_le_card_of_injOn
        (fun bits =>
          let m := (unpackList n (r + 2) (bwOf n) bits).drop 2
          fun i : Fin r => ⟨min (m.getD i.val 0) t, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
        (fun bits hbits => ?_) (fun bits₁ h₁ bits₂ h₂ heq => ?_)
      · rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hbits
        obtain ⟨e, he, rfl⟩ := hbits
        obtain ⟨m, hm, heKey⟩ := hmem e he
        have hcap : ∀ v ∈ (r :: (t - m.sum) :: m), v ≤ n := fun v hv => by
          simp only [List.mem_cons] at hv
          rcases hv with rfl | rfl | hvm
          · omega
          · omega
          · exact (List.le_sum_of_mem hvm).trans (hm.2.2.1.trans htn)
        have hunp : unpackList n (r + 2) (bwOf n) e.1 = r :: (t - m.sum) :: m := by
          rw [heKey]
          have hlen2 : (r :: (t - m.sum) :: m).length = r + 2 := by simp [hm.1]
          simpa [hlen2] using unpackList_packList (cap := n) (bw := bwOf n) hcap
            (fun v hv => lt_two_pow_bwOf (hcap v hv))
        rw [Finset.mem_coe, mem_weakCompositions]
        simp only [hunp, List.drop_succ_cons, List.drop_zero]
        have hsum : ∑ i : Fin r, min (m.getD i.val 0) t = m.sum := by
          have h1 : ∀ i : Fin r, min (m.getD i.val 0) t =
              m[i.val]'(by rw [hm.1]; exact i.isLt) := by
            intro i
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [hm.1]; exact i.isLt), Option.getD_some]
            exact Nat.min_eq_left ((List.le_sum_of_mem (List.getElem_mem _)).trans hm.2.2.1)
          simp only [h1]
          rw [Fin.sum_univ_def]
          congr 1
          apply List.ext_getElem (by simp [hm.1])
          intro i hi _
          simp [List.getElem_finRange]
        rw [hsum, hm.2.2.2 rfl]
      · rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at h₁ h₂
        obtain ⟨e₁, he₁, rfl⟩ := h₁
        obtain ⟨e₂, he₂, rfl⟩ := h₂
        obtain ⟨m₁, hm₁, hK₁⟩ := hmem e₁ he₁
        obtain ⟨m₂, hm₂, hK₂⟩ := hmem e₂ he₂
        have hunp : ∀ m, IsPartialComp t r r m →
            unpackList n (r + 2) (bwOf n) (packList (bwOf n) (r :: (t - m.sum) :: m)) =
              r :: (t - m.sum) :: m := fun m hm => by
          have hcap : ∀ v ∈ (r :: (t - m.sum) :: m), v ≤ n := fun v hv => by
            simp only [List.mem_cons] at hv
            rcases hv with rfl | rfl | hvm
            · omega
            · omega
            · exact (List.le_sum_of_mem hvm).trans (hm.2.2.1.trans htn)
          have hlen2 : (r :: (t - m.sum) :: m).length = r + 2 := by simp [hm.1]
          simpa [hlen2] using unpackList_packList (cap := n) (bw := bwOf n) hcap
            (fun v hv => lt_two_pow_bwOf (hcap v hv))
        have hmEq : m₁ = m₂ := by
          apply List.ext_getElem (hm₁.1.trans hm₂.1.symm)
          intro i hi₁ hi₂
          have hi : i < r := hm₁.1 ▸ hi₁
          have hf := congrArg (fun f : Fin r → Fin (t + 1) => (f ⟨i, hi⟩).val) heq
          dsimp only at hf
          rw [hK₁, hK₂, hunp m₁ hm₁, hunp m₂ hm₂] at hf
          simp only [List.drop_succ_cons, List.drop_zero] at hf
          have h1 : m₁.getD i 0 = m₁[i] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some]
          have h2 : m₂.getD i 0 = m₂[i] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
          rw [h1, h2, Nat.min_eq_left ((List.le_sum_of_mem (List.getElem_mem hi₁)).trans hm₁.2.2.1),
            Nat.min_eq_left ((List.le_sum_of_mem (List.getElem_mem hi₂)).trans hm₂.2.2.1)] at hf
          exact hf
        rw [hK₁, hK₂, hmEq]
    have hwk : (weakCompositions r t).card = (t + r - 1).choose (r - 1) := by
      have hsub : r - 1 + 1 = r := by omega
      have hadd : t + (r - 1) = t + r - 1 := by omega
      have hcw := card_weakCompositions (r - 1) t
      rw [hsub, hadd] at hcw
      exact hcw
    rw [hwk] at hcard
    exact hcard.trans (candidate_profiles_le_choose hs1 ht hs hk)
  · have hcard := length_compLayer_le_choose_succ htn hs1 hsN hr
    have hle1 : (t + r).choose r ≤ n.choose r := Nat.choose_le_choose r (by omega)
    have hle2 : n.choose r ≤ n.choose k := choose_le_choose_of_le_half (by omega) (by omega)
    exact hcard.trans (hle1.trans hle2)

/-- Complete specification of `enumProfiles n t s` when `t ≤ n`, `s ≤ n`, and `(s = 0 → t = 0)`. -/
theorem enumProfiles_spec {n t s : ℕ} (ht : t ≤ n) (hsN : s ≤ n) (hs0 : s = 0 → t = 0) :
    let L := enumProfiles n t s
    (L.map Prod.fst).Nodup ∧
    (∀ e ∈ L, e.1.length = s * bwOf n ∧ e.2 = 1) ∧
    (∀ e ∈ L, ∃ m : List ℕ, m.length = s ∧ m.sum = t ∧ e.1 = packList (bwOf n) m) ∧
    (∀ m : List ℕ, m.length = s → m.sum = t → packList (bwOf n) m ∈ L.map Prod.fst) := by
  by_cases hs : s = 0
  · subst hs
    have ht0 : t = 0 := hs0 rfl
    subst ht0
    simp only [enumProfiles, beq_self_eq_true, ↓reduceIte]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro e he; simp only [List.mem_singleton] at he; subst he; simp
    · intro e he; simp only [List.mem_singleton] at he; subst he
      exact ⟨[], rfl, rfl, (packList_nil (bwOf n)).symm⟩
    · intro m hm _; cases m with | nil => simp [packList_nil] | cons _ _ => simp at hm
  · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs
    have hbeq : (s == 0) = false := by simp [hs]
    obtain ⟨hnd, _, hmem, hcomp⟩ := compLayer_invariant ht hs1 hsN s le_rfl
    have hDrop : ∀ m : List ℕ,
        (packList (bwOf n) (s :: 0 :: m)).drop (2 * bwOf n) = packList (bwOf n) m := fun m => by
      rw [packList_cons, packList_cons]
      have hlen2 : (packNat (bwOf n) s ++ packNat (bwOf n) 0).length = 2 * bwOf n := by
        simp [length_packNat]; omega
      rw [← List.append_assoc, List.drop_left' hlen2]
    have hEq : enumProfiles n t s =
        (compLayer n t s s).map fun e => (e.1.drop (2 * bwOf n), 1) := by
      unfold enumProfiles
      rw [hbeq, ite_eq_right_iff.mpr (by simp), flatMapList_eq]
      induction (compLayer n t s s) with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.flatMap_cons, List.singleton_append, List.map_cons]
        exact congrArg (_ :: ·) ih
    rw [hEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.map_map]
      have hmapEq : Prod.fst ∘ (fun e : Entry => (e.1.drop (2 * bwOf n), (1 : ℕ))) =
          (fun b : List Bool => b.drop (2 * bwOf n)) ∘ Prod.fst := rfl
      rw [hmapEq, ← List.map_map]
      refine hnd.map_on ?_
      intro b₁ hb₁ b₂ hb₂ hdrop
      rw [List.mem_map] at hb₁ hb₂
      obtain ⟨e₁, he₁, rfl⟩ := hb₁
      obtain ⟨e₂, he₂, rfl⟩ := hb₂
      obtain ⟨m₁, hm₁, hK₁⟩ := hmem e₁ he₁
      obtain ⟨m₂, hm₂, hK₂⟩ := hmem e₂ he₂
      have hs1' : m₁.sum = t := hm₁.2.2.2 rfl
      have hs2' : m₂.sum = t := hm₂.2.2.2 rfl
      rw [hK₁, hK₂, hs1', hs2', Nat.sub_self] at hdrop ⊢
      rw [hDrop m₁, hDrop m₂] at hdrop
      rw [packList_cons, packList_cons, packList_cons, packList_cons, hdrop]
    · intro e he
      rw [List.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he
      obtain ⟨m, hm, heKey⟩ := hmem e0 he0
      have hsumT : m.sum = t := hm.2.2.2 rfl
      rw [heKey, hsumT, Nat.sub_self, hDrop m]
      exact ⟨by rw [length_packList, hm.1], rfl⟩
    · intro e he
      rw [List.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he
      obtain ⟨m, hm, heKey⟩ := hmem e0 he0
      have hsumT : m.sum = t := hm.2.2.2 rfl
      rw [heKey, hsumT, Nat.sub_self, hDrop m]
      exact ⟨m, hm.1, hsumT, rfl⟩
    · intro m hmLen hmSum
      have hmValid : IsPartialComp t s s m :=
        ⟨hmLen, fun i hi => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none],
          hmSum.le, fun _ => hmSum⟩
      have hin := hcomp m hmValid
      rw [List.mem_map] at hin
      obtain ⟨e0, he0, heKey⟩ := hin
      rw [List.mem_map]
      refine ⟨(e0.1.drop (2 * bwOf n), 1), List.mem_map.mpr ⟨e0, he0, rfl⟩, ?_⟩
      dsimp only
      rw [heKey, hmSum, Nat.sub_self, hDrop m]

/-- Unconditional layer bound: for any `t ≤ n - k`, `s ≤ k`, `1 ≤ s`, `r ≤ s`, every layer of
`compLayer n t s r` has length at most `2 ^ n`. -/
theorem length_compLayer_le_two_pow {n k s t r : ℕ}
    (hs1 : 1 ≤ s) (ht : t ≤ n - k) (hs : s ≤ k) (hk : k ≤ n) (hr : r ≤ s) :
    (compLayer n t s r).length ≤ 2 ^ n := by
  have hcard := length_compLayer_le_choose_succ (by omega : t ≤ n) hs1 (by omega : s ≤ n) hr
  have htr : t + r ≤ n := by omega
  have hch : (t + r).choose r ≤ 2 ^ (t + r) := by
    have := Nat.sum_range_choose (t + r)
    have hmem : r ∈ Finset.range (t + r + 1) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans_eq this
  exact hcard.trans (hch.trans (Nat.pow_le_pow_right (by omega) htr))

/-- Upper bound on the candidate-profile layer size for `P : FinitePoset`:
`n.choose k` when `2 * k < n`, and `2 ^ n` unconditionally otherwise. -/
noncomputable def branch2ProfileBound (P : FinitePoset) : ℕ :=
  if 2 * P.coreSize < P.n then P.n.choose P.coreSize else 2 ^ P.n

/-- Definitional expansion of `branch2ProfileBound`. -/
theorem branch2ProfileBound_eq (P : FinitePoset) :
    branch2ProfileBound P =
      if 2 * P.coreSize < P.n then P.n.choose P.coreSize else 2 ^ P.n := by rfl

/-- `branch2ProfileBound P ≤ 2 ^ P.n` unconditionally. -/
theorem branch2ProfileBound_le_two_pow (P : FinitePoset) :
    branch2ProfileBound P ≤ 2 ^ P.n := by
  unfold branch2ProfileBound
  split_ifs
  · have hmem : P.coreSize ∈ Finset.range (P.n + 1) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans_eq (Nat.sum_range_choose P.n)
  · exact le_rfl

/-- Candidate profile enumeration invoked directly on a `FinitePoset`. -/
def enumProfilesOfPoset (P : FinitePoset) : List Entry :=
  let ctx := orientCtx P
  enumProfiles P.n (activeAntichainList ctx.1 ctx.2).length (corePlusList ctx.1 ctx.2).length

/-- Definitional equation for `enumProfilesOfPoset`. -/
theorem enumProfilesOfPoset_eq (P : FinitePoset) :
    enumProfilesOfPoset P =
      enumProfiles P.n (activeAntichainList (orientPoset P).adjMatrix (maxAntichainMask P)).length
        (corePlusList (orientPoset P).adjMatrix (maxAntichainMask P)).length := by
  unfold enumProfilesOfPoset
  dsimp only
  rw [orientCtx_fst, orientCtx_snd]

/-- `enumProfilesOfPoset P` has length at most `branch2ProfileBound P + 1`. -/
theorem length_enumProfilesOfPoset_le (P : FinitePoset) :
    (enumProfilesOfPoset P).length ≤ branch2ProfileBound P + 1 := by
  rw [enumProfilesOfPoset_eq]
  obtain ⟨_, hBcard, hwidthEq, hcoreCard, hcpLe, hmask⟩ := orientAntichain_spec P
  let Q := orientPoset P
  let B := orientAntichain P
  set t := (activeAntichainList Q.adjMatrix (maxAntichainMask P)).length
  set s := (corePlusList Q.adjMatrix (maxAntichainMask P)).length
  have htEq : t = (activeAntichain B).card :=
    length_activeAntichainList Q B (maxAntichainMask P) hmask
  have hsEq : s = (corePlus B).card :=
    length_corePlusList Q B (maxAntichainMask P) hmask
  have hkLeN : P.coreSize ≤ P.n := by rw [P.coreSize_eq]; omega
  have hwLeN : P.width ≤ P.n := by
    rw [P.width_eq]; simpa [FinitePoset.card_elem] using posetWidth_le_card P.Elem
  have htLe : t ≤ P.n - P.coreSize := by
    have h1 : (activeAntichain B).card ≤ B.card :=
      Finset.card_le_card fun b hb => (mem_activeAntichain.mp hb).1
    rw [htEq]; rw [hBcard, hwidthEq] at h1; rw [P.coreSize_eq]; omega
  have hsLe : 2 * s ≤ P.coreSize := by
    have hc1 : (core B).card = P.coreSize := hcoreCard
    have hc2 : 2 * (corePlus B).card ≤ (core B).card := hcpLe
    rw [hsEq]; omega
  by_cases hsz : s = 0
  · rw [hsz]; unfold enumProfiles; simp; split_ifs <;> simp
  · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hsz
    have hbeq : (s == 0) = false := by simp [hsz]
    have hEqL : (enumProfiles P.n t s).length = (compLayer P.n t s s).length := by
      unfold enumProfiles
      rw [hbeq, ite_eq_right_iff.mpr (by simp), flatMapList_eq, List.length_flatMap]
      induction (compLayer P.n t s s) with
      | nil => simp
      | cons _ rest ih => simp; omega
    rw [hEqL]
    refine Nat.le_succ_of_le ?_
    unfold branch2ProfileBound
    split_ifs with h2k
    · exact length_compLayer_le_choose hs1 htLe hsLe h2k le_rfl
    · exact length_compLayer_le_two_pow hs1 htLe (by omega) hkLeN le_rfl

private theorem compLayer_weight_le {n k s t r : ℕ}
    (hs1 : 1 ≤ s) (ht : t ≤ n - k) (hs : s ≤ k) (hk : k ≤ n) (hr : r ≤ s)
    {e : Entry} (he : e ∈ compLayer n t s r) :
    e.2 ≤ 2 ^ n * (n + 1) := by
  cases r with
  | zero =>
    have hL : compLayer n t s 0 = initCompLayer n t s := by
      unfold compLayer; exact layeredDP_zero _ _ _ _
    rw [hL] at he
    simp only [initCompLayer, List.mem_singleton] at he
    subst he
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    nlinarith
  | succ r =>
    have hStep : compLayer n t s (r + 1) =
        dpLayerStep expandComp (n, s) ((s + 2) * bwOf n) (compLayer n t s r) := by
      unfold compLayer; exact layeredDP_succ _ _ _ _ _
    rw [hStep] at he
    have hlenExp : ∀ e0 ∈ compLayer n t s r, ∀ e' ∈ expandComp ((n, s), e0),
        e'.1.length = (s + 2) * bwOf n := fun _ _ _ he' => (expandComp_mem_props he').1
    obtain ⟨hwt, _, _, _, _⟩ :=
      dpLayerStep_spec expandComp (n, s) ((s + 2) * bwOf n) (compLayer n t s r) hlenExp
    have heLe : e.2 ≤ listWeight (dpLayerStep expandComp (n, s) ((s + 2) * bwOf n)
        (compLayer n t s r)) e.1 := by
      rw [listWeight_eq]
      exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_filter.mpr ⟨he, by simp⟩))
    rw [hwt e.1] at heLe
    have hExpWt : ∀ e0 : Entry, listWeight (expandComp ((n, s), e0)) e.1 ≤ n + 1 := fun e0 => by
      rw [listWeight_eq]
      have hall1 : ∀ x ∈ (expandComp ((n, s), e0)).filter (fun y => decide (y.1 = e.1)), x.2 ≤ 1 :=
        fun x hx => (expandComp_mem_props (List.mem_filter.mp hx).1).2.le
      have hsumLe : ∀ L : List Entry, (∀ x ∈ L, x.2 ≤ 1) → (L.map Prod.snd).sum ≤ L.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons a rest ihL =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hL a List.mem_cons_self
          have h2 := ihL fun x hx => hL x (List.mem_cons_of_mem _ hx)
          omega
      exact (hsumLe _ hall1).trans ((List.length_filter_le _ _).trans (length_expandComp_le n s e0))
    have hSum : ((compLayer n t s r).map fun e0 =>
        listWeight (expandComp ((n, s), e0)) e.1).sum ≤ (compLayer n t s r).length * (n + 1) := by
      have haux : ∀ L : List Entry, (∀ e0 ∈ L, listWeight (expandComp ((n, s), e0)) e.1 ≤ n + 1) →
          (L.map fun e0 => listWeight (expandComp ((n, s), e0)) e.1).sum ≤ L.length * (n + 1) := by
        intro L hL
        induction L with
        | nil => simp
        | cons a rest ihL =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h1 := hL a List.mem_cons_self
          have h2 := ihL fun x hx => hL x (List.mem_cons_of_mem _ hx)
          omega
      exact haux _ (fun e0 _ => hExpWt e0)
    have hLen := length_compLayer_le_two_pow hs1 ht hs hk (by omega : r ≤ s)
    exact heLe.trans (hSum.trans (Nat.mul_le_mul_right (n + 1) hLen))

private theorem two_mul_lt_two_pow_aux {d : ℕ} (hd : 3 ≤ d) : 2 * d < 2 ^ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h3 : 3 ≤ d
    · have hih := ih h3; rw [pow_succ]; omega
    · have hd2 : d = 2 := by omega
      subst hd2; decide

/-- **Multi-tape TM time and space bound for `enumProfilesOfPoset`:** enumerates all candidate
profiles in time and space $O((\mathrm{branch2ProfileBound}(P) + 1) \cdot (n + 1)^D)$, which is
$O((\binom{n}{k} + 1) \cdot (n + 1)^D)$ whenever $2 k < n$. -/
theorem enumProfilesOfPoset_inO :
    ∃ D : ℕ, ComputableInO enumProfilesOfPoset encFinitePoset (encList encEntry)
      (fun P => (branch2ProfileBound P + 1) * (P.n + 1) ^ D)
      (fun P => (branch2ProfileBound P + 1) * (P.n + 1) ^ D) := by
  -- Polytime components: `tOf P`, `sOf P`, `steps = sOf P` (binary), `ctx = (P.n, sOf P)`,
  -- `keyLen = (sOf P + 2) * bwOf P.n`, `initL = initCompLayer P.n (tOf P) (sOf P)`.
  let tOf : FinitePoset → ℕ := fun P =>
    (activeAntichainList (orientCtx P).1 (orientCtx P).2).length
  let sOf : FinitePoset → ℕ := fun P =>
    (corePlusList (orientCtx P).1 (orientCtx P).2).length
  have htPT : ComputableInPolyTime tOf encFinitePoset encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp
      (activeAntichainList_polyTime.comp orientCtx_polyTime)
  have hsPT : ComputableInPolyTime sOf encFinitePoset encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp (corePlusList_polyTime.comp orientCtx_polyTime)
  have hStepsPT : ComputableInPolyTime sOf encFinitePoset encNat :=
    ComputableInPolyTime.unary_to_binary.comp hsPT
  have hCtxPT : ComputableInPolyTime (fun P : FinitePoset => (P.n, sOf P))
      encFinitePoset (encPair encUnary encUnary) :=
    n_computableInPolyTime.prod hsPT
  have hBwPT : ComputableInPolyTime (fun P : FinitePoset => bwOf P.n) encFinitePoset encUnary :=
    bwOf_polyTime.comp n_computableInPolyTime
  have hKeyLenPT : ComputableInPolyTime (fun P : FinitePoset => (sOf P + 2) * bwOf P.n)
      encFinitePoset encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' hsPT (ComputableInPolyTime.const 2)) hBwPT
  have hInitPT : ComputableInPolyTime (fun P : FinitePoset => initCompLayer P.n (tOf P) (sOf P))
      encFinitePoset (encList encEntry) := by
    unfold initCompLayer
    have hRep : ComputableInPolyTime (fun P : FinitePoset => List.replicate (sOf P) 0)
        encFinitePoset (encList encUnary) :=
      ComputableInPolyTime.replicate hsPT (ComputableInPolyTime.const 0)
    have hVec := ComputableInPolyTime.cons' (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.cons' htPT hRep)
    exact ComputableInPolyTime.cons'
      ((packList_polyTime.comp (hBwPT.prod hVec)).prod (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const [])
  have hParams : ∀ P : FinitePoset,
      tOf P ≤ P.n - P.coreSize ∧ 2 * sOf P ≤ P.coreSize ∧ P.coreSize ≤ P.n ∧
      (sOf P = 0 → tOf P = 0) := fun P => by
    obtain ⟨hanti, hBcard, hwidthEq, hcoreCard, hcpLe, hmask⟩ := orientAntichain_spec P
    have htEq : tOf P = (activeAntichain (orientAntichain P)).card := by
      dsimp only [tOf]
      rw [orientCtx_fst, orientCtx_snd]
      exact length_activeAntichainList (orientPoset P) (orientAntichain P)
        (maxAntichainMask P) hmask
    have hsEq : sOf P = (corePlus (orientAntichain P)).card := by
      dsimp only [sOf]
      rw [orientCtx_fst, orientCtx_snd]
      exact length_corePlusList (orientPoset P) (orientAntichain P) (maxAntichainMask P) hmask
    have hcoreLeN : P.coreSize ≤ P.n := by rw [P.coreSize_eq]; omega
    have htLeB : (activeAntichain (orientAntichain P)).card ≤ (orientAntichain P).card :=
      Finset.card_le_card fun b hb => (mem_activeAntichain.mp hb).1
    have hBeq : (orientAntichain P).card = P.n - P.coreSize := by
      rw [hBcard, hwidthEq, P.coreSize_eq]
      have hwLe : P.width ≤ P.n := by
        rw [P.width_eq]; simpa [FinitePoset.card_elem] using posetWidth_le_card P.Elem
      omega
    refine ⟨by omega, by omega, hcoreLeN, fun hs0 => ?_⟩
    rw [hsEq] at hs0
    rw [htEq, Finset.card_eq_zero]
    rw [Finset.card_eq_zero] at hs0
    ext b
    simp only [Finset.notMem_empty, iff_false]
    intro hb
    obtain ⟨hbB, x, hxU⟩ := mem_activeAntichain.mp hb
    obtain ⟨hxCore, hbx⟩ := mem_upperCore.mp hxU
    have hxcp : x ∈ corePlus (orientAntichain P) := mem_corePlus.mpr ⟨hxCore, b, hbB, hbx⟩
    rw [hs0] at hxcp
    exact Finset.notMem_empty x hxcp
  obtain ⟨Ts, Ss, hTs, hSs, hStepsO⟩ := hStepsPT.exists_computableInO
  obtain ⟨Tc, Sc, hTc, hSc, hCtxO⟩ := hCtxPT.exists_computableInO
  obtain ⟨Tk, Sk, hTk, hSk, hKeyO⟩ := hKeyLenPT.exists_computableInO
  obtain ⟨Ti, Si, hTi, hSi, hInitO⟩ := hInitPT.exists_computableInO
  obtain ⟨cs, ds, hTsLe⟩ := hTs.exists_le
  obtain ⟨css, dss, hSsLe⟩ := hSs.exists_le
  obtain ⟨cc, dc, hTcLe⟩ := hTc.exists_le
  obtain ⟨csc, dsc, hScLe⟩ := hSc.exists_le
  obtain ⟨ck, dk, hTkLe⟩ := hTk.exists_le
  obtain ⟨csk, dsk, hSkLe⟩ := hSk.exists_le
  obtain ⟨ci, di, hTiLe⟩ := hTi.exists_le
  obtain ⟨csi, dsi, hSiLe⟩ := hSi.exists_le
  let d0 := max 1 (max (max (max ds dss) (max dc dsc)) (max (max dk dsk) (max di dsi)))
  let c0 := max (max (max cs css) (max cc csc)) (max (max ck csk) (max ci csi)) + 4
  let T0 : FinitePoset → ℕ := fun P => c0 * ((encFinitePoset P).length + 1) ^ d0 + c0
  have hLift : ∀ (c d : ℕ) (P : FinitePoset), c ≤ c0 → d ≤ d0 →
      c * ((encFinitePoset P).length + 1) ^ d ≤ T0 P := fun c d P hc hd =>
    (Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos (encFinitePoset P).length) hd)).trans
      (Nat.le_add_right _ _)
  have hSteps0 : ComputableInO sOf encFinitePoset encNat T0 T0 :=
    hStepsO.mono 1
      (fun P => ((hTsLe P).trans (hLift cs ds P (by omega) (by omega))).trans (by omega))
      (fun P => ((hSsLe P).trans (hLift css dss P (by omega) (by omega))).trans (by omega))
  have hCtx0 : ComputableInO (fun P => (P.n, sOf P)) encFinitePoset
      (encPair encUnary encUnary) T0 T0 :=
    hCtxO.mono 1
      (fun P => ((hTcLe P).trans (hLift cc dc P (by omega) (by omega))).trans (by omega))
      (fun P => ((hScLe P).trans (hLift csc dsc P (by omega) (by omega))).trans (by omega))
  have hKey0 : ComputableInO (fun P => (sOf P + 2) * bwOf P.n) encFinitePoset encUnary T0 T0 :=
    hKeyO.mono 1
      (fun P => ((hTkLe P).trans (hLift ck dk P (by omega) (by omega))).trans (by omega))
      (fun P => ((hSkLe P).trans (hLift csk dsk P (by omega) (by omega))).trans (by omega))
  have hInit0 : ComputableInO (fun P => initCompLayer P.n (tOf P) (sOf P))
      encFinitePoset (encList encEntry) T0 T0 :=
    hInitO.mono 1
      (fun P => ((hTiLe P).trans (hLift ci di P (by omega) (by omega))).trans (by omega))
      (fun P => ((hSiLe P).trans (hLift csi dsi P (by omega) (by omega))).trans (by omega))
  let Smax : FinitePoset → ℕ := fun P => max 1 (branch2ProfileBound P)
  let lMax : FinitePoset → ℕ := fun P => 4 * (P.n + 2) * (P.n + 2) + 20
  have hBwLe : ∀ n : ℕ, bwOf n ≤ n + 1 := fun n => by
    rw [bwOf_eq]; have := Nat.size_le_self n; omega
  have hLayerLen : ∀ P r, r ≤ sOf P →
      (compLayer P.n (tOf P) (sOf P) r).length ≤ Smax P := fun P r hr => by
    obtain ⟨ht, hs, hk, _⟩ := hParams P
    by_cases hs0 : sOf P = 0
    · have hr0 : r = 0 := by omega
      subst hr0
      have hL : compLayer P.n (tOf P) (sOf P) 0 = initCompLayer P.n (tOf P) (sOf P) := by
        unfold compLayer; exact layeredDP_zero _ _ _ _
      rw [hL]
      simp [initCompLayer, Smax]
    · have hs1 : 1 ≤ sOf P := Nat.pos_of_ne_zero hs0
      refine le_trans ?_ (le_max_right 1 _)
      unfold branch2ProfileBound
      split_ifs with h2k
      · exact length_compLayer_le_choose hs1 ht hs h2k hr
      · exact length_compLayer_le_two_pow hs1 ht (by omega) hk hr
  have hSz1 : Nat.size 1 = 1 := by decide
  have hElemL : ∀ P r, r ≤ sOf P →
      maxElemLen encEntry (compLayer P.n (tOf P) (sOf P) r) ≤ lMax P := fun P r hr => by
    obtain ⟨ht, hs, hk, _⟩ := hParams P
    have hsLeN : sOf P ≤ P.n := by omega
    refine maxElemLen_le_of_forall encEntry fun e he => ?_
    rw [length_encEntry_le_of_key_weight]
    have hbw := hBwLe P.n
    by_cases hs0 : sOf P = 0
    · have hr0 : r = 0 := by omega
      subst hr0
      have hL : compLayer P.n (tOf P) (sOf P) 0 = initCompLayer P.n (tOf P) (sOf P) := by
        unfold compLayer; exact layeredDP_zero _ _ _ _
      rw [hL] at he
      simp only [initCompLayer, List.mem_singleton] at he
      subst he
      simp only [length_packList, List.length_cons, List.length_replicate, hSz1]
      dsimp only [lMax]
      nlinarith
    · have hs1 : 1 ≤ sOf P := Nat.pos_of_ne_zero hs0
      obtain ⟨_, hprops, _, _⟩ := compLayer_invariant (by omega : tOf P ≤ P.n) hs1 hsLeN r hr
      have hkey := (hprops e he).1
      have hwt := compLayer_weight_le hs1 ht (by omega) hk hr he
      have hsz : e.2.size ≤ 2 * P.n + 1 := by
        apply Nat.size_le.mpr
        have hlt : P.n + 1 < 2 ^ (P.n + 1) := Nat.lt_two_pow_self
        calc e.2 ≤ 2 ^ P.n * (P.n + 1) := hwt
          _ < 2 ^ P.n * 2 ^ (P.n + 1) := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
          _ = 2 ^ (2 * P.n + 1) := by rw [← pow_add]; congr 1; omega
      rw [hkey]
      dsimp only [lMax]
      nlinarith
  obtain ⟨D1, hCompO⟩ := layeredDP_inO
    (encIn := encFinitePoset) (encS := encPair encUnary encUnary)
    expandComp_polyTime (T₀ := T0) (S₀ := T0) (Smax := Smax) (lMax := lMax)
    hSteps0 hCtx0 hKey0 hInit0
    hLayerLen
    (fun P r hr => by
      rw [flatMapList_eq, List.length_flatMap]
      have hsumLe : ∀ L : List Entry,
          (L.map fun e => (expandComp ((P.n, sOf P), e)).length).sum ≤ L.length * (P.n + 1) := by
        intro L
        induction L with
        | nil => simp
        | cons e rest ihL =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h1 := length_expandComp_le P.n (sOf P) e
          omega
      have h1 := hsumLe (compLayer P.n (tOf P) (sOf P) r)
      have hL := hLayerLen P r hr
      have hPn : P.n + 1 ≤ lMax P + 1 := by dsimp only [lMax]; nlinarith
      calc ((compLayer P.n (tOf P) (sOf P) r).map
              fun e => (expandComp ((P.n, sOf P), e)).length).sum
          ≤ (compLayer P.n (tOf P) (sOf P) r).length * (P.n + 1) := h1
        _ ≤ (Smax P + 1) * (lMax P + 1) := Nat.mul_le_mul (by omega) hPn
        _ = (lMax P + 1) * (Smax P + 1) := mul_comm _ _)
    (fun P r hr => ⟨hElemL P r hr, by
      refine maxElemLen_le_of_forall encEntry fun e' he' => ?_
      rw [flatMapList_eq, List.mem_flatMap] at he'
      obtain ⟨e, _, he'⟩ := he'
      obtain ⟨hkey, hwt⟩ := expandComp_mem_props he'
      obtain ⟨_, hs, hk, _⟩ := hParams P
      have hsLeN : sOf P ≤ P.n := by omega
      have hbw := hBwLe P.n
      rw [length_encEntry_le_of_key_weight, hkey, hwt, hSz1]
      dsimp only [lMax]
      nlinarith⟩)
    (fun P => by
      obtain ⟨_, hs, hk, _⟩ := hParams P
      have hsLeN : sOf P ≤ P.n := by omega
      have hbw := hBwLe P.n
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [length_encPair, encUnary_apply, List.length_replicate]
        dsimp only [lMax]; nlinarith
      · dsimp only [lMax]; nlinarith
      · apply Nat.size_le.mpr
        have hS : Smax P + 1 ≤ 2 ^ (P.n + 1) := by
          have h1 : Smax P ≤ 2 ^ P.n :=
            max_le Nat.one_le_two_pow (branch2ProfileBound_le_two_pow P)
          have h2 : 1 ≤ 2 ^ P.n := Nat.one_le_two_pow
          rw [pow_succ]; omega
        let d := lMax P - (P.n + 1)
        have hlGe : 2 * (P.n + 1) + 4 ≤ lMax P := by dsimp only [lMax]; nlinarith
        have hd3 : 3 ≤ d := by dsimp only [d]; omega
        have hAdd : d + (P.n + 1) = lMax P := by dsimp only [d]; omega
        have hL2d : lMax P + 1 ≤ 2 * d := by dsimp only [d]; omega
        have hLt : lMax P + 1 < 2 ^ d := lt_of_le_of_lt hL2d (two_mul_lt_two_pow_aux hd3)
        calc (lMax P + 1) * (Smax P + 1)
            ≤ (lMax P + 1) * 2 ^ (P.n + 1) := Nat.mul_le_mul_left _ hS
          _ < 2 ^ d * 2 ^ (P.n + 1) := Nat.mul_lt_mul_of_pos_right hLt (by positivity)
          _ = 2 ^ (d + (P.n + 1)) := (pow_add 2 d (P.n + 1)).symm
          _ = 2 ^ lMax P := by rw [hAdd]
      · dsimp only [lMax]; nlinarith)
  -- Immediately simplify `hCompO` to a compact `(branch2ProfileBound P + 1) * (P.n + 1) ^ D1'`.
  have hEncLen : ∀ P : FinitePoset, (encFinitePoset P).length + 1 ≤ 3 * (P.n + 1) ^ 2 := fun P => by
    rw [length_encFinitePoset]; nlinarith
  have hLMaxLe : ∀ P : FinitePoset, lMax P + 1 ≤ 40 * (P.n + 1) ^ 2 := fun P => by
    dsimp only [lMax]; nlinarith
  have hSmaxLe : ∀ P : FinitePoset, Smax P + 1 ≤ 2 * (branch2ProfileBound P + 1) := fun P => by
    dsimp only [Smax]
    by_cases h : branch2ProfileBound P = 0
    · simp [h]
    · have : max 1 (branch2ProfileBound P) = branch2ProfileBound P := max_eq_right (by omega)
      omega
  have hPowEncGen : ∀ (D' d : ℕ) (P : FinitePoset), 2 * d ≤ D' →
      ((encFinitePoset P).length + 1) ^ d ≤ 3 ^ d * (P.n + 1) ^ D' := fun D' d P hd => by
    have h2 : ((encFinitePoset P).length + 1) ^ d ≤ 3 ^ d * (P.n + 1) ^ (2 * d) := by
      calc ((encFinitePoset P).length + 1) ^ d
          ≤ (3 * (P.n + 1) ^ 2) ^ d := Nat.pow_le_pow_left (hEncLen P) d
        _ = 3 ^ d * ((P.n + 1) ^ 2) ^ d := mul_pow _ _ _
        _ = 3 ^ d * (P.n + 1) ^ (2 * d) := by rw [← pow_mul]
    exact h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd))
  let D1' := max (2 * d0) (2 * D1 + 1)
  let B1 : FinitePoset → ℕ := fun P => (branch2ProfileBound P + 1) * (P.n + 1) ^ D1'
  have hT0B1 : ∀ P, T0 P ≤ 2 * c0 * 3 ^ d0 * B1 P := fun P => by
    have hUge : (P.n + 1) ^ D1' ≤ B1 P := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h1 := hPowEncGen D1' d0 P (le_max_left _ _)
    have hpos : 1 ≤ 3 ^ d0 * B1 P := Nat.mul_pos (by positivity) (by positivity)
    dsimp only [T0]
    calc c0 * ((encFinitePoset P).length + 1) ^ d0 + c0
        ≤ c0 * (3 ^ d0 * B1 P) + c0 * (3 ^ d0 * B1 P) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ hUge)))
            (Nat.le_mul_of_pos_right _ hpos)
      _ = 2 * c0 * 3 ^ d0 * B1 P := by ring
  have hLay1B1 : ∀ P, (sOf P + 1) * (Smax P + 1) * (lMax P + 1) ^ D1 ≤ 2 * 40 ^ D1 * B1 P :=
    fun P => by
      obtain ⟨_, hs, hk, _⟩ := hParams P
      have h1 : (lMax P + 1) ^ D1 ≤ 40 ^ D1 * (P.n + 1) ^ (2 * D1) := by
        calc (lMax P + 1) ^ D1 ≤ (40 * (P.n + 1) ^ 2) ^ D1 := Nat.pow_le_pow_left (hLMaxLe P) D1
          _ = 40 ^ D1 * ((P.n + 1) ^ 2) ^ D1 := mul_pow _ _ _
          _ = 40 ^ D1 * (P.n + 1) ^ (2 * D1) := by rw [← pow_mul]
      have h2 : (P.n + 1) * (P.n + 1) ^ (2 * D1) ≤ (P.n + 1) ^ D1' := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
      calc (sOf P + 1) * (Smax P + 1) * (lMax P + 1) ^ D1
          ≤ (P.n + 1) * (2 * (branch2ProfileBound P + 1)) * (40 ^ D1 * (P.n + 1) ^ (2 * D1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (hSmaxLe P)) h1
        _ = 2 * 40 ^ D1 * ((branch2ProfileBound P + 1) * ((P.n + 1) * (P.n + 1) ^ (2 * D1))) := by
            ring
        _ ≤ 2 * 40 ^ D1 * B1 P := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
  have hCompSimple : ComputableInO (fun P => compLayer P.n (tOf P) (sOf P) (sOf P))
      encFinitePoset (encList encEntry) B1 B1 := by
    refine hCompO.mono (2 * c0 * 3 ^ d0 + 2 * 40 ^ D1) (fun P => ?_) (fun P => ?_)
    · have h1 := hT0B1 P; have h2 := hLay1B1 P
      calc T0 P + (sOf P + 1) * (Smax P + 1) * (lMax P + 1) ^ D1
          ≤ 2 * c0 * 3 ^ d0 * B1 P + 2 * 40 ^ D1 * B1 P := Nat.add_le_add h1 h2
        _ = (2 * c0 * 3 ^ d0 + 2 * 40 ^ D1) * B1 P := by ring
        _ ≤ (2 * c0 * 3 ^ d0 + 2 * 40 ^ D1) * (B1 P + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    · have h1 := hT0B1 P
      have h2' := hLay1B1 P
      rw [mul_assoc] at h2'
      have h2 : (Smax P + 1) * (lMax P + 1) ^ D1 ≤ 2 * 40 ^ D1 * B1 P :=
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos (sOf P))).trans h2'
      calc T0 P + (Smax P + 1) * (lMax P + 1) ^ D1
          ≤ 2 * c0 * 3 ^ d0 * B1 P + 2 * 40 ^ D1 * B1 P := Nat.add_le_add h1 h2
        _ = (2 * c0 * 3 ^ d0 + 2 * 40 ^ D1) * B1 P := by ring
        _ ≤ (2 * c0 * 3 ^ d0 + 2 * 40 ^ D1) * (B1 P + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  -- Strip the 2-counter header using `flatMapList_inO` and immediately compress to `B2`.
  have hDropPT : ComputableInPolyTime
      (fun q : ℕ × Entry => [(q.2.1.drop (2 * bwOf q.1), 1)])
      (encPair encUnary encEntry) (encList encEntry) := by
    have hbw2 : ComputableInPolyTime (fun q : ℕ × Entry => 2 * bwOf q.1)
        (encPair encUnary encEntry) encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (bwOf_polyTime.comp (ComputableInPolyTime.fst encUnary encEntry))
    have hbits : ComputableInPolyTime (fun q : ℕ × Entry => q.2.1)
        (encPair encUnary encEntry) encBits :=
      (ComputableInPolyTime.fst encBits encNat).comp (ComputableInPolyTime.snd encUnary encEntry)
    exact ComputableInPolyTime.cons'
      ((ComputableInPolyTime.bitsDropWithInput hbits hbw2).prod (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const [])
  obtain ⟨D2, hDropO⟩ := flatMapList_inO hDropPT
  have hnO : ComputableInO FinitePoset.n encFinitePoset encUnary B1 B1 :=
    ((ComputableInO.fst encUnary encUnary).comp_linear hCtx0).mono (2 * c0 * 3 ^ d0)
      (fun P => (hT0B1 P).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
      (fun P => (hT0B1 P).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  have hNonzeroRaw := hDropO.comp (hnO.prod hCompSimple)
  let D2' := max D1' (2 * D2 + 2)
  let B2 : FinitePoset → ℕ := fun P => (branch2ProfileBound P + 1) * (P.n + 1) ^ D2'
  have hB1LeB2 : ∀ P, B1 P ≤ B2 P := fun P =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  have hDropBound : ∀ P,
      ((encPair encUnary (encList encEntry))
          (P.n, compLayer P.n (tOf P) (sOf P) (sOf P))).length +
        ((compLayer P.n (tOf P) (sOf P) (sOf P)).length + 1) *
          (max (encUnary P.n).length
            (maxElemLen encEntry (compLayer P.n (tOf P) (sOf P) (sOf P))) + 1) ^ D2 ≤
      (200 + 2 * 40 ^ D2) * B2 P := fun P => by
    set L := compLayer P.n (tOf P) (sOf P) (sOf P)
    have hLlen : L.length ≤ Smax P := hLayerLen P (sOf P) le_rfl
    have hLmax : maxElemLen encEntry L ≤ lMax P := hElemL P (sOf P) le_rfl
    have hNge1 : 1 ≤ P.n + 1 := Nat.succ_pos _
    have hUge : (P.n + 1) ^ D2' ≤ B2 P := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hEncPairB : (encPair encUnary (encList encEntry) (P.n, L)).length ≤ 200 * B2 P := by
      rw [length_encPair, encUnary_apply, List.length_replicate]
      dsimp only
      have hEncL : (encList encEntry L).length ≤ Smax P * (2 * lMax P + 1) :=
        (length_encList_le encEntry L fun e he =>
          (length_le_maxElemLen_of_mem encEntry he).trans hLmax).trans
          (Nat.mul_le_mul_right _ hLlen)
      have h1 : 2 * lMax P + 1 ≤ 80 * (P.n + 1) ^ 2 := by have := hLMaxLe P; omega
      have h2 : (P.n + 1) ^ 2 ≤ (P.n + 1) ^ D2' := Nat.pow_le_pow_right hNge1 (by omega)
      have h3 : 2 * P.n + 1 ≤ 2 * B2 P := by
        have : P.n + 1 ≤ (P.n + 1) ^ D2' := Nat.le_self_pow (by omega) _
        have : P.n + 1 ≤ B2 P := this.trans hUge
        omega
      have h4 : (encList encEntry L).length ≤ 160 * B2 P := by
        calc (encList encEntry L).length
            ≤ (2 * (branch2ProfileBound P + 1)) * (80 * (P.n + 1) ^ D2') :=
              hEncL.trans (Nat.mul_le_mul (by have := hSmaxLe P; omega)
                (h1.trans (Nat.mul_le_mul_left 80 h2)))
          _ = 160 * B2 P := by ring
      omega
    have hDropB : (L.length + 1) * (max (encUnary P.n).length (maxElemLen encEntry L) + 1) ^ D2 ≤
        2 * 40 ^ D2 * B2 P := by
      have hbase : max (encUnary P.n).length (maxElemLen encEntry L) + 1 ≤ lMax P + 1 := by
        rw [encUnary_apply, List.length_replicate]
        have hPn : P.n ≤ lMax P := by dsimp only [lMax]; nlinarith
        exact Nat.succ_le_succ (max_le hPn hLmax)
      have h1 : (max (encUnary P.n).length (maxElemLen encEntry L) + 1) ^ D2 ≤
          40 ^ D2 * (P.n + 1) ^ (2 * D2) := by
        calc _ ≤ (lMax P + 1) ^ D2 := Nat.pow_le_pow_left hbase D2
          _ ≤ (40 * (P.n + 1) ^ 2) ^ D2 := Nat.pow_le_pow_left (hLMaxLe P) D2
          _ = 40 ^ D2 * ((P.n + 1) ^ 2) ^ D2 := mul_pow _ _ _
          _ = 40 ^ D2 * (P.n + 1) ^ (2 * D2) := by rw [← pow_mul]
      have h2 : (P.n + 1) ^ (2 * D2) ≤ (P.n + 1) ^ D2' :=
        Nat.pow_le_pow_right hNge1 (by omega)
      calc (L.length + 1) * (max (encUnary P.n).length (maxElemLen encEntry L) + 1) ^ D2
          ≤ (2 * (branch2ProfileBound P + 1)) * (40 ^ D2 * (P.n + 1) ^ D2') :=
            Nat.mul_le_mul (by have := hSmaxLe P; omega) (h1.trans (Nat.mul_le_mul_left _ h2))
        _ = 2 * 40 ^ D2 * B2 P := by ring
    calc _ ≤ 200 * B2 P + 2 * 40 ^ D2 * B2 P := Nat.add_le_add hEncPairB hDropB
      _ = (200 + 2 * 40 ^ D2) * B2 P := by ring
  have hNonzeroO : ComputableInO
      (fun P => flatMapList (fun q : ℕ × Entry => [(q.2.1.drop (2 * bwOf q.1), 1)])
        P.n (compLayer P.n (tOf P) (sOf P) (sOf P)))
      encFinitePoset (encList encEntry) B2 B2 := by
    refine hNonzeroRaw.mono (2 + 200 + 2 * 40 ^ D2) (fun P => ?_) (fun P => ?_)
    · have h1 := hB1LeB2 P; have h2 := hDropBound P
      dsimp only [Function.comp_apply]
      calc B1 P + B1 P + _ ≤ B2 P + B2 P + (200 + 2 * 40 ^ D2) * B2 P :=
            Nat.add_le_add (Nat.add_le_add h1 h1) h2
        _ = (2 + 200 + 2 * 40 ^ D2) * B2 P := by ring
        _ ≤ (2 + 200 + 2 * 40 ^ D2) * (B2 P + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    · have h1 := hB1LeB2 P; have h2 := hDropBound P
      dsimp only [Function.comp_apply]
      calc B1 P + B1 P + _ ≤ B2 P + B2 P + (200 + 2 * 40 ^ D2) * B2 P :=
            Nat.add_le_add (Nat.add_le_add h1 h1) h2
        _ = (2 + 200 + 2 * 40 ^ D2) * B2 P := by ring
        _ ≤ (2 + 200 + 2 * 40 ^ D2) * (B2 P + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  -- Combine `sOf P == 0` branch with `hNonzeroO` using `ComputableInO.ite`.
  have hCondPT : ComputableInPolyTime (fun P : FinitePoset => sOf P == 0)
      encFinitePoset encBool :=
    ComputableInPolyTime.beq hsPT (ComputableInPolyTime.const 0)
  have hZeroPT : ComputableInPolyTime
      (fun P : FinitePoset => if tOf P == 0 then [([], 1)] else [])
      encFinitePoset (encList encEntry) :=
    ComputableInPolyTime.ite (ComputableInPolyTime.beq htPT (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const [([], 1)]) (ComputableInPolyTime.const [])
  obtain ⟨Tb, Sb, hTb, hSb, hCondO⟩ := hCondPT.exists_computableInO
  obtain ⟨Tz, Sz, hTz, hSz, hZeroO⟩ := hZeroPT.exists_computableInO
  obtain ⟨cb, db, hTbLe⟩ := hTb.exists_le
  obtain ⟨csb, dsb, hSbLe⟩ := hSb.exists_le
  obtain ⟨cz, dz, hTzLe⟩ := hTz.exists_le
  obtain ⟨csz, dsz, hSzLe⟩ := hSz.exists_le
  let D := max D2' (2 * max (max db dsb) (max dz dsz))
  let U : FinitePoset → ℕ := fun P => (branch2ProfileBound P + 1) * (P.n + 1) ^ D
  have hB2U : ∀ P, B2 P ≤ U P := fun P =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  have hPolyU : ∀ (f : FinitePoset → ℕ) (c d : ℕ),
      (∀ P, f P ≤ c * ((encFinitePoset P).length + 1) ^ d) → 2 * d ≤ D →
      ∀ P, f P ≤ c * 3 ^ d * U P := fun f c d hf hd P => by
    have hUge : (P.n + 1) ^ D ≤ U P := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    calc f P ≤ c * ((encFinitePoset P).length + 1) ^ d := hf P
      _ ≤ c * (3 ^ d * (P.n + 1) ^ D) := Nat.mul_le_mul_left _ (hPowEncGen D d P hd)
      _ ≤ c * (3 ^ d * U P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hUge)
      _ = c * 3 ^ d * U P := by ring
  have hBranch := hCondO.ite hZeroO hNonzeroO
  have hEqFn : (fun P : FinitePoset =>
      if sOf P == 0 then (if tOf P == 0 then [([], 1)] else [])
      else flatMapList (fun q : ℕ × Entry => [(q.2.1.drop (2 * bwOf q.1), 1)]) P.n
        (compLayer P.n (tOf P) (sOf P) (sOf P))) = enumProfilesOfPoset := by
    funext P; rfl
  let C := cb * 3 ^ db + csb * 3 ^ dsb + cz * 3 ^ dz + csz * 3 ^ dsz + 2
  have hDb : 2 * db ≤ D :=
    (Nat.mul_le_mul_left 2 ((le_max_left db dsb).trans (le_max_left _ _))).trans (le_max_right _ _)
  have hDsb : 2 * dsb ≤ D :=
    (Nat.mul_le_mul_left 2 ((le_max_right db dsb).trans (le_max_left _ _))).trans (le_max_right _ _)
  have hDz : 2 * dz ≤ D :=
    (Nat.mul_le_mul_left 2 ((le_max_left dz dsz).trans (le_max_right _ _))).trans (le_max_right _ _)
  have hDsz : 2 * dsz ≤ D :=
    (Nat.mul_le_mul_left 2 ((le_max_right dz dsz).trans (le_max_right _ _))).trans
      (le_max_right _ _)
  refine ⟨D, (hBranch.mono C (fun P => ?_) (fun P => ?_)).of_enc_eq
    (fun P => congrArg (encList encEntry) (congrFun hEqFn P))⟩
  · have hTbU := hPolyU Tb cb db hTbLe hDb P
    have hTzU := hPolyU Tz cz dz hTzLe hDz P
    have hBU := hB2U P
    split_ifs
    · calc Tb P + Tz P ≤ cb * 3 ^ db * U P + cz * 3 ^ dz * U P := Nat.add_le_add hTbU hTzU
        _ = (cb * 3 ^ db + cz * 3 ^ dz) * U P := by ring
        _ ≤ C * (U P + 1) := Nat.mul_le_mul (by dsimp only [C]; omega) (Nat.le_succ _)
    · calc Tb P + B2 P ≤ cb * 3 ^ db * U P + 1 * U P := Nat.add_le_add hTbU (by simpa using hBU)
        _ = (cb * 3 ^ db + 1) * U P := by ring
        _ ≤ C * (U P + 1) := Nat.mul_le_mul (by dsimp only [C]; omega) (Nat.le_succ _)
  · have hSbU := hPolyU Sb csb dsb hSbLe hDsb P
    have hSzU := hPolyU Sz csz dsz hSzLe hDsz P
    have hBU := hB2U P
    split_ifs
    · calc Sb P + Sz P ≤ csb * 3 ^ dsb * U P + csz * 3 ^ dsz * U P := Nat.add_le_add hSbU hSzU
        _ = (csb * 3 ^ dsb + csz * 3 ^ dsz) * U P := by ring
        _ ≤ C * (U P + 1) := Nat.mul_le_mul (by dsimp only [C]; omega) (Nat.le_succ _)
    · calc Sb P + B2 P ≤ csb * 3 ^ dsb * U P + 1 * U P := Nat.add_le_add hSbU (by simpa using hBU)
        _ = (csb * 3 ^ dsb + 1) * U P := by ring
        _ ≤ C * (U P + 1) := Nat.mul_le_mul (by dsimp only [C]; omega) (Nat.le_succ _)

end ProfileEnumerationTM

end Papers.arxiv_2608_19505


