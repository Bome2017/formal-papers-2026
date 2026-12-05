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
public import Papers.arxiv_2608_19505.ProfileDecoding
public import Papers.arxiv_2608_19505.ProfileDecodingTM
public import Papers.arxiv_2608_19505.MaxAntichainTM
public import Papers.arxiv_2608_19505.RadixMerge
public import Papers.arxiv_2608_19505.LayeredDP
public import Papers.arxiv_2608_19505.StateCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branch 2 Preprocessing, Transitive Closure, and Candidate Profile Enumeration

This module builds the polynomial-time and streaming-DP subroutines used by Branch 2
(`Papers.arxiv_2608_19505.Branch2DP`):

1. **Fixed-width bitstring counter packing (`bwOf`, `packNat`, `unpackNat`, `packList`,
   `unpackList`):** encodes and decodes vectors of counters bounded by `n` as fixed-length raw
   bitstrings using `Cslib.BitString.lowBits` and `Cslib.BitString.listRows`.
2. **Poset orientation and subset extraction (`orientPoset`, `orientAntichain`, `orientCtx`,
   `coreList`, `corePlusList`, `antichainListOf`, `activeAntichainList`, `upperIncidence`):**
   orients `P` (replacing by `P.reverse` if needed) so that `2 * s ≤ k` on the same maximum
   antichain, and extracts all index lists and the upper incidence matrix in polynomial time.
3. **Pattern edge construction and $n$-step Boolean transitive closure (`patternEdgeMat`,
   `boolMatTC`, `isAcyclicMat`):** tests consistency of a decoded pattern in polynomial time.
4. **Layered weak-composition enumeration (`enumProfiles`):** enumerates all candidate multiplicity
   profiles $(M_u)_{u \in X^+}$ summing to $t = |B^+|$ in $O((\binom{n}{k} + 1) \cdot (n + 1)^D)$
   multi-tape TM time via `layeredDP_inO`.

## Main definitions

* `bwOf`, `packNat`, `unpackNat`, `packList`, `unpackList`
* `coreList`, `corePlusList`, `antichainListOf`, `activeAntichainList`, `upperIncidence`
* `orientPoset`, `orientAntichain`, `orientCtx`
* `patternEdgeMat`, `boolMatMulOr`, `boolMatTC`, `isAcyclicMat`

## Main results

* `unpackList_packList`: exact round-trip decoding of fixed-width counter vectors.
* `orientAntichain_spec`: `2 * (corePlus (orientAntichain P)).card ≤ ...`.
* `boolMatTC_getD_iff`: exact equivalence between `boolMatTC` and `Relation.TransGen`.
* `isAcyclicMat_boolMatTC_iff`: exact equivalence between `isAcyclicMat` and directed acyclicity.
-/

public section

namespace Papers.arxiv_2608_19505

open Turing.MultiTapeTM

/-! ## Part 1: Fixed-width bitstring counter packing and unpacking -/

section CounterPacking

/-- Fixed bit width sufficient to represent every integer in `{0, …, n}`. -/
def bwOf (n : ℕ) : ℕ :=
  (encNat n).length + 1

/-- `bwOf n = n.size + 1`. -/
theorem bwOf_eq (n : ℕ) : bwOf n = n.size + 1 := by
  unfold bwOf
  rw [encNat_apply, Nat.size_eq_bits_len]

/-- `bwOf n ≤ n + 1`. -/
theorem bwOf_le (n : ℕ) : bwOf n ≤ n + 1 := by
  rw [bwOf_eq]
  have := Nat.size_le_self n
  omega

/-- Every `v ≤ n` satisfies `v < 2 ^ bwOf n`. -/
theorem lt_two_pow_bwOf {n v : ℕ} (hv : v ≤ n) : v < 2 ^ bwOf n := by
  rw [bwOf_eq, pow_succ]
  have h1 := Nat.lt_size_self n
  omega

/-- `bwOf` is computable in polynomial time from unary `n`. -/
theorem bwOf_polyTime : ComputableInPolyTime bwOf encUnary encUnary := by
  unfold bwOf
  have h1 : ComputableInPolyTime (fun n : ℕ => (encNat n).length) encUnary encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp ComputableInPolyTime.unary_to_binary
  exact ComputableInPolyTime.unary_add' h1 (ComputableInPolyTime.const 1)

/-- Pack a natural number `v` into `bw` little-endian bits. -/
def packNat (bw v : ℕ) : List Bool :=
  Cslib.BitString.lowBits bw v

/-- Unpack a little-endian bit word to a unary natural number capped at `cap`. -/
def unpackNat (cap : ℕ) (w : List Bool) : ℕ :=
  Cslib.BitString.boundedBinaryValue cap w.reverse

/-- Length of `packNat bw v` is `bw`. -/
theorem length_packNat (bw v : ℕ) : (packNat bw v).length = bw :=
  Cslib.BitString.length_lowBits bw v

/-- `ofBits (packNat bw v) = v` whenever `v < 2 ^ bw`. -/
theorem ofBits_packNat {bw v : ℕ} (hv : v < 2 ^ bw) : ofBits (packNat bw v) = v := by
  unfold packNat
  induction bw generalizing v with
  | zero =>
    have hv0 : v = 0 := by simp at hv; omega
    subst hv0; simp [Cslib.BitString.lowBits, ofBits]
  | succ bw ih =>
    have hlow : Cslib.BitString.lowBits (bw + 1) v =
        v.testBit 0 :: Cslib.BitString.lowBits bw (v / 2) := by
      simp only [Cslib.BitString.lowBits, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp [Nat.testBit_succ]
    rw [hlow]
    have hv2 : v / 2 < 2 ^ bw := by
      rw [pow_succ'] at hv
      omega
    have hrec := ih hv2
    simp only [ofBits, List.foldr_cons] at hrec ⊢
    rw [hrec, Nat.bit_val]
    have htb : (v.testBit 0).toNat = v % 2 := by
      rw [Nat.testBit_zero]
      by_cases h : v % 2 = 1
      · simp [h]
      · have h0 : v % 2 = 0 := by omega
        simp [h0]
    rw [htb]
    omega

/-- `unpackNat cap w = min cap (ofBits w)`. -/
theorem unpackNat_eq (cap : ℕ) (w : List Bool) : unpackNat cap w = min cap (ofBits w) := by
  unfold unpackNat
  rw [Cslib.BitString.boundedBinaryValue_eq, ← ofBits_reverse, List.reverse_reverse]

/-- Exact round-trip for `unpackNat` on `packNat`. -/
theorem unpackNat_packNat {cap bw v : ℕ} (hvc : v ≤ cap) (hvb : v < 2 ^ bw) :
    unpackNat cap (packNat bw v) = v := by
  rw [unpackNat_eq, ofBits_packNat hvb, Nat.min_eq_right hvc]

/-- Pack a list of natural numbers as concatenated `bw`-bit little-endian blocks. -/
def packList (bw : ℕ) (cs : List ℕ) : List Bool :=
  cs.flatMap (packNat bw)

/-- Unpack `count` consecutive `bw`-bit blocks capped at `cap`. -/
def unpackList (cap count bw : ℕ) (bits : List Bool) : List ℕ :=
  (Cslib.BitString.listRows count bw bits).map (unpackNat cap)

/-- `packList bw [] = []`. -/
@[simp]
theorem packList_nil (bw : ℕ) : packList bw [] = [] := by rfl

/-- `packList bw (a :: rest) = packNat bw a ++ packList bw rest`. -/
theorem packList_cons (bw a : ℕ) (rest : List ℕ) :
    packList bw (a :: rest) = packNat bw a ++ packList bw rest := by rfl

/-- Length of `packList bw cs` is `cs.length * bw`. -/
theorem length_packList (bw : ℕ) (cs : List ℕ) : (packList bw cs).length = cs.length * bw := by
  induction cs with
  | nil => simp [packList]
  | cons a rest ih =>
    simp only [packList, List.flatMap_cons, List.length_append, length_packNat, List.length_cons,
      Nat.succ_mul] at ih ⊢
    omega

/-- Length of `unpackList cap count bw bits` is `count`. -/
theorem length_unpackList (cap count bw : ℕ) (bits : List Bool) :
    (unpackList cap count bw bits).length = count := by
  simp [unpackList]

/-- Every element of `unpackList cap count bw bits` is at most `cap`. -/
theorem mem_unpackList_le {cap count bw : ℕ} {bits : List Bool} {x : ℕ}
    (hx : x ∈ unpackList cap count bw bits) : x ≤ cap := by
  simp only [unpackList, List.mem_map] at hx
  obtain ⟨w, _, rfl⟩ := hx
  rw [unpackNat_eq]
  exact Nat.min_le_left _ _

/-- Exact round-trip decoding of `packList bw cs ++ rest`. -/
theorem unpackList_packList_append {cap bw : ℕ} {cs : List ℕ} (rest : List Bool)
    (hcap : ∀ v ∈ cs, v ≤ cap) (hbw : ∀ v ∈ cs, v < 2 ^ bw) :
    unpackList cap cs.length bw (packList bw cs ++ rest) = cs := by
  apply List.ext_getElem (by simp [unpackList])
  intro j hj₁ hj₂
  simp only [unpackList, Cslib.BitString.listRows, List.getElem_map, List.getElem_range]
  have hrow := Cslib.BitString.listRow_flatMap_append (packNat bw) cs
    (fun a _ => length_packNat bw a) rest j hj₂
  change unpackNat cap (Cslib.BitString.listRow bw j (cs.flatMap (packNat bw) ++ rest)) = cs[j]
  rw [hrow]
  exact unpackNat_packNat (hcap cs[j] (List.getElem_mem hj₂)) (hbw cs[j] (List.getElem_mem hj₂))

/-- Exact round-trip decoding of `packList bw cs`. -/
theorem unpackList_packList {cap bw : ℕ} {cs : List ℕ}
    (hcap : ∀ v ∈ cs, v ≤ cap) (hbw : ∀ v ∈ cs, v < 2 ^ bw) :
    unpackList cap cs.length bw (packList bw cs) = cs := by
  simpa using unpackList_packList_append (cap := cap) (bw := bw) (cs := cs) [] hcap hbw

/-- Injectivity of `packList bw` on equal-length lists bounded by `2 ^ bw`. -/
theorem packList_inj {bw : ℕ} {cs₁ cs₂ : List ℕ}
    (hlen : cs₁.length = cs₂.length)
    (h1 : ∀ v ∈ cs₁, v < 2 ^ bw) (h2 : ∀ v ∈ cs₂, v < 2 ^ bw)
    (heq : packList bw cs₁ = packList bw cs₂) : cs₁ = cs₂ := by
  have hcap1 : ∀ v ∈ cs₁, v ≤ 2 ^ bw := fun v hv => (h1 v hv).le
  have hcap2 : ∀ v ∈ cs₂, v ≤ 2 ^ bw := fun v hv => (h2 v hv).le
  have hL := unpackList_packList (cap := 2 ^ bw) hcap1 h1
  have hR := unpackList_packList (cap := 2 ^ bw) hcap2 h2
  rw [← hL, ← hR, hlen, heq]

/-- `packNat` is polynomial-time on unary `(bw, v)`. -/
theorem packNat_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => packNat p.1 p.2)
      (encPair encUnary encUnary) encBits := by
  unfold packNat
  exact ComputableInPolyTime.bitsLow
    (ComputableInPolyTime.fst encUnary encUnary)
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encUnary encUnary))

/-- `unpackNat` is polynomial-time on `(cap, word)`. -/
theorem unpackNat_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => unpackNat p.1 p.2)
      (encPair encUnary encBits) encUnary := by
  unfold unpackNat
  exact ComputableInPolyTime.bitsBoundedBinaryValueWithInput
    (ComputableInPolyTime.fst encUnary encBits)
    (ComputableInPolyTime.bitsReverse.comp (ComputableInPolyTime.snd encUnary encBits))

/-- `packList` is polynomial-time on `(bw, cs)` with unary elements. -/
theorem packList_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℕ => packList p.1 p.2)
      (encPair encUnary (encList encUnary)) encBits := by
  unfold packList
  refine ComputableInPolyTime.flatMapToBitsWithInput
    (ComputableInPolyTime.snd encUnary (encList encUnary)) ?_
  exact packNat_polyTime.comp
    (((ComputableInPolyTime.fst encUnary (encList encUnary)).comp
      (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))

/-- `unpackList` is polynomial-time on `((cap, count), (bw, bits))`. -/
theorem unpackList_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × List Bool) => unpackList p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encBits)) (encList encUnary) := by
  unfold unpackList
  let encIn := encPair (encPair encUnary encUnary) (encPair encUnary encBits)
  have hcap : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × List Bool) => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  have hcnt : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × List Bool) => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  have hbw : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × List Bool) => p.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.snd _ _)
  have hbits : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × List Bool) => p.2.2) encIn encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.snd _ _)
  have hrows : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × List Bool) => Cslib.BitString.listRows p.1.2 p.2.1 p.2.2)
      encIn (encList encBits) :=
    ComputableInPolyTime.bitsRowsWithInput hcnt hbw hbits
  refine ComputableInPolyTime.mapWithInput hrows ?_
  exact unpackNat_polyTime.comp
    ((hcap.comp (ComputableInPolyTime.fst encIn encBits)).prod
      (ComputableInPolyTime.snd encIn encBits))

end CounterPacking

/-! ## Part 2: Poset orientation and index-list extraction -/

section PosetOrientation

/-- Sorted list of core element indices ($X = V \setminus B$). -/
def coreList (M : List (List Bool)) (maskB : List Bool) : List ℕ :=
  (List.range M.length).filter fun i => !maskB.getD i false

/-- Sorted list of upper-core element indices ($X^+ = \{x \in X : \exists b \in B,\, b < x\}$). -/
def corePlusList (M : List (List Bool)) (maskB : List Bool) : List ℕ :=
  (coreList M maskB).filter fun x =>
    (List.range M.length).any fun b => maskB.getD b false && (M.getD b []).getD x false

/-- Sorted list of antichain indices ($B$). -/
def antichainListOf (M : List (List Bool)) (maskB : List Bool) : List ℕ :=
  (List.range M.length).filter fun b => maskB.getD b false

/-- Sorted list of active antichain indices ($B^+ = \{b \in B : \exists x \in X^+,\, b < x\}$). -/
def activeAntichainList (M : List (List Bool)) (maskB : List Bool) : List ℕ :=
  (antichainListOf M maskB).filter fun b =>
    (corePlusList M maskB).any fun x => (M.getD b []).getD x false

/-- Upper incidence matrix $S[i][j] = \mathbf{1}[b_i < x^+_j]$ for $b_i \in B^+, x^+_j \in X^+$. -/
def upperIncidence (M : List (List Bool)) (maskB : List Bool) : List (List Bool) :=
  (activeAntichainList M maskB).map fun b =>
    (corePlusList M maskB).map fun x => (M.getD b []).getD x false

/-- Orient `P` by replacing it with `P.reverse` whenever `|X| < 2 |X^+|` on `maxAntichainMask P`,
ensuring `2 * s ≤ k` (Equation (3)). -/
def orientPoset (P : FinitePoset) : FinitePoset :=
  if (coreList P.adjMatrix (maxAntichainMask P)).length <
      2 * (corePlusList P.adjMatrix (maxAntichainMask P)).length then
    P.reverse
  else
    P

/-- Oriented Branch 2 context `(M', maskB)` computed from `P`. -/
def orientCtx (P : FinitePoset) : List (List Bool) × List Bool :=
  ((orientPoset P).adjMatrix, maxAntichainMask P)

/-- Pair expansion of `orientCtx P`. -/
theorem orientCtx_eq (P : FinitePoset) :
    orientCtx P = ((orientPoset P).adjMatrix, maxAntichainMask P) := by rfl

/-- First projection of `orientCtx P`. -/
theorem orientCtx_fst (P : FinitePoset) : (orientCtx P).1 = (orientPoset P).adjMatrix := by rfl

/-- Second projection of `orientCtx P`. -/
theorem orientCtx_snd (P : FinitePoset) : (orientCtx P).2 = maxAntichainMask P := by rfl

/-- Element count of `orientPoset P` equals `P.n`. -/
theorem orientPoset_n (P : FinitePoset) : (orientPoset P).n = P.n := by
  unfold orientPoset
  split_ifs <;> rfl

/-- The maximum antichain transferred to `(orientPoset P).Elem`. -/
def orientAntichain (P : FinitePoset) : Finset (orientPoset P).Elem :=
  Finset.univ.filter fun x => (maxAntichainMask P).getD x.val.val false = true

/-- Every element of `orientPoset P` has the same index membership in `orientAntichain P` as in
`maxAntichainMask P`. -/
theorem mem_orientAntichain_iff (P : FinitePoset) (x : (orientPoset P).Elem) :
    x ∈ orientAntichain P ↔ (maxAntichainMask P).getD x.val.val false = true := by
  simp [orientAntichain]

/-- Reversing preserves `numLinearExtensions` for `orientPoset`. -/
theorem numLinearExtensions_orientPoset (P : FinitePoset) :
    (orientPoset P).numLinearExtensions = P.numLinearExtensions := by
  unfold orientPoset
  split_ifs
  · exact P.numLinearExtensions_reverse
  · rfl

private theorem list_filter_range_nodup (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).Nodup :=
  (List.nodup_range).filter p

/-- `coreList` has no duplicate elements. -/
theorem nodup_coreList (M : List (List Bool)) (maskB : List Bool) :
    (coreList M maskB).Nodup :=
  list_filter_range_nodup _ _

/-- `corePlusList` has no duplicate elements. -/
theorem nodup_corePlusList (M : List (List Bool)) (maskB : List Bool) :
    (corePlusList M maskB).Nodup :=
  (list_filter_range_nodup _ _).filter _

/-- `antichainListOf` has no duplicate elements. -/
theorem nodup_antichainListOf (M : List (List Bool)) (maskB : List Bool) :
    (antichainListOf M maskB).Nodup :=
  list_filter_range_nodup _ _

/-- `activeAntichainList` has no duplicate elements. -/
theorem nodup_activeAntichainList (M : List (List Bool)) (maskB : List Bool) :
    (activeAntichainList M maskB).Nodup :=
  (list_filter_range_nodup _ _).filter _

/-- Length of `upperIncidence M maskB` equals `(activeAntichainList M maskB).length`. -/
theorem length_upperIncidence (M : List (List Bool)) (maskB : List Bool) :
    (upperIncidence M maskB).length = (activeAntichainList M maskB).length := by
  simp [upperIncidence]

/-- Row length of `upperIncidence M maskB` equals `(corePlusList M maskB).length`. -/
theorem upperIncidence_row_length (M : List (List Bool)) (maskB : List Bool) {row : List Bool}
    (hrow : row ∈ upperIncidence M maskB) :
    row.length = (corePlusList M maskB).length := by
  simp only [upperIncidence, List.mem_map] at hrow
  obtain ⟨_, _, rfl⟩ := hrow
  simp

/-- Entry `(i, j)` of `upperIncidence M maskB`. -/
theorem upperIncidence_getD (M : List (List Bool)) (maskB : List Bool) {i j : ℕ}
    (hi : i < (activeAntichainList M maskB).length)
    (hj : j < (corePlusList M maskB).length) :
    ((upperIncidence M maskB).getD i []).getD j false =
      (M.getD ((activeAntichainList M maskB)[i]'hi) []).getD
        ((corePlusList M maskB)[j]'hj) false := by
  have hrow : (upperIncidence M maskB).getD i [] =
      (corePlusList M maskB).map fun x =>
        (M.getD ((activeAntichainList M maskB)[i]'hi) []).getD x false := by
    unfold upperIncidence
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
      List.getElem_map]
  rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]), Option.getD_some,
    List.getElem_map]

/-- Membership characterization of `activeAntichainList`. -/
theorem mem_activeAntichainList_def (M : List (List Bool)) (maskB : List Bool) (b : ℕ) :
    b ∈ activeAntichainList M maskB ↔
      b ∈ antichainListOf M maskB ∧
        ((corePlusList M maskB).any fun x => (M.getD b []).getD x false) = true := by
  simp [activeAntichainList]

/-- Membership in `coreList P.adjMatrix mask` for a `Finset P.Elem` represented by `mask`. -/
theorem mem_coreList_iff (P : FinitePoset) (B : Finset P.Elem) (mask : List Bool)
    (hmask : ∀ x : P.Elem, mask.getD x.val.val false = decide (x ∈ B)) (i : ℕ) :
    i ∈ coreList P.adjMatrix mask ↔ ∃ h : i < P.n, (⟨⟨i, h⟩⟩ : P.Elem) ∈ core B := by
  simp only [coreList, FinitePoset.length_adjMatrix, List.mem_filter, List.mem_range,
    Bool.not_eq_true']
  constructor
  · rintro ⟨hi, hfalse⟩
    refine ⟨hi, mem_core.mpr fun hmem => ?_⟩
    have hm := hmask ⟨⟨i, hi⟩⟩
    rw [hfalse, decide_eq_true hmem] at hm
    cases hm
  · rintro ⟨hi, hcore⟩
    refine ⟨hi, ?_⟩
    have hm := hmask ⟨⟨i, hi⟩⟩
    rw [hm]
    exact decide_eq_false (mem_core.mp hcore)

/-- Membership in `corePlusList P.adjMatrix mask` matches `corePlus B`. -/
theorem mem_corePlusList_iff (P : FinitePoset) (B : Finset P.Elem) (mask : List Bool)
    (hmask : ∀ x : P.Elem, mask.getD x.val.val false = decide (x ∈ B)) (i : ℕ) :
    i ∈ corePlusList P.adjMatrix mask ↔ ∃ h : i < P.n, (⟨⟨i, h⟩⟩ : P.Elem) ∈ corePlus B := by
  simp only [corePlusList, FinitePoset.length_adjMatrix, List.mem_filter, List.any_eq_true,
    List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨hcore, b, hbn, hbMask, hlt⟩
    obtain ⟨hi, hcoreE⟩ := (mem_coreList_iff P B mask hmask i).mp hcore
    let bE : P.Elem := ⟨⟨b, hbn⟩⟩
    let xE : P.Elem := ⟨⟨i, hi⟩⟩
    have hbB : bE ∈ B := of_decide_eq_true ((hmask bE).symm.trans hbMask)
    have hlt' : P.lt (bE.val, xE.val) = true := by
      have hget := P.adjMatrix_getD bE.val xE.val
      exact hget.symm.trans hlt
    have hbx : bE < xE := (P.elem_lt_iff bE xE).mpr hlt'
    exact ⟨hi, mem_corePlus.mpr ⟨mem_core.mp hcoreE, bE, hbB, hbx⟩⟩
  · rintro ⟨hi, hcp⟩
    obtain ⟨hxnotB, bE, hbB, hbx⟩ := mem_corePlus.mp hcp
    refine ⟨(mem_coreList_iff P B mask hmask i).mpr ⟨hi, mem_core.mpr hxnotB⟩,
      bE.val.val, bE.val.isLt, ?_, ?_⟩
    · rw [hmask bE]; exact decide_eq_true hbB
    · have hlt : P.lt (bE.val, ⟨i, hi⟩) = true := (P.elem_lt_iff bE ⟨⟨i, hi⟩⟩).mp hbx
      exact (P.adjMatrix_getD bE.val ⟨i, hi⟩).trans hlt

/-- Membership in `antichainListOf P.adjMatrix mask` matches `B`. -/
theorem mem_antichainListOf_iff (P : FinitePoset) (B : Finset P.Elem) (mask : List Bool)
    (hmask : ∀ x : P.Elem, mask.getD x.val.val false = decide (x ∈ B)) (i : ℕ) :
    i ∈ antichainListOf P.adjMatrix mask ↔ ∃ h : i < P.n, (⟨⟨i, h⟩⟩ : P.Elem) ∈ B := by
  simp only [antichainListOf, FinitePoset.length_adjMatrix, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hi, hm⟩
    exact ⟨hi, of_decide_eq_true ((hmask ⟨⟨i, hi⟩⟩).symm.trans hm)⟩
  · rintro ⟨hi, hB⟩
    exact ⟨hi, (hmask ⟨⟨i, hi⟩⟩).trans (decide_eq_true hB)⟩

/-- Membership in `activeAntichainList P.adjMatrix mask` matches `activeAntichain B`. -/
theorem mem_activeAntichainList_iff (P : FinitePoset) (B : Finset P.Elem) (mask : List Bool)
    (hmask : ∀ x : P.Elem, mask.getD x.val.val false = decide (x ∈ B)) (i : ℕ) :
    i ∈ activeAntichainList P.adjMatrix mask ↔
      ∃ h : i < P.n, (⟨⟨i, h⟩⟩ : P.Elem) ∈ activeAntichain B := by
  simp only [activeAntichainList, List.mem_filter, List.any_eq_true]
  constructor
  · rintro ⟨hbList, x, hxList, hlt⟩
    obtain ⟨hi, hbB⟩ := (mem_antichainListOf_iff P B mask hmask i).mp hbList
    obtain ⟨hx, hxcp⟩ := (mem_corePlusList_iff P B mask hmask x).mp hxList
    let bE : P.Elem := ⟨⟨i, hi⟩⟩
    let xE : P.Elem := ⟨⟨x, hx⟩⟩
    have hlt' : P.lt (bE.val, xE.val) = true := (P.adjMatrix_getD bE.val xE.val).symm.trans hlt
    have hbx : bE < xE := (P.elem_lt_iff bE xE).mpr hlt'
    have hxnotB : xE ∉ B := (mem_corePlus.mp hxcp).1
    refine ⟨hi, mem_activeAntichain.mpr ⟨hbB, xE, mem_upperCore.mpr ⟨hxnotB, hbx⟩⟩⟩
  · rintro ⟨hi, hact⟩
    obtain ⟨hbB, xE, hxU⟩ := mem_activeAntichain.mp hact
    obtain ⟨hxnotB, hbx⟩ := mem_upperCore.mp hxU
    have hxcp : xE ∈ corePlus B := mem_corePlus.mpr ⟨hxnotB, ⟨⟨i, hi⟩⟩, hbB, hbx⟩
    refine ⟨(mem_antichainListOf_iff P B mask hmask i).mpr ⟨hi, hbB⟩,
      xE.val.val, (mem_corePlusList_iff P B mask hmask xE.val.val).mpr ⟨xE.val.isLt, hxcp⟩, ?_⟩
    have hlt : P.lt (⟨i, hi⟩, xE.val) = true := (P.elem_lt_iff ⟨⟨i, hi⟩⟩ xE).mp hbx
    exact (P.adjMatrix_getD ⟨i, hi⟩ xE.val).trans hlt

private theorem list_length_eq_finset_card (P : FinitePoset) (L : List ℕ) (S : Finset P.Elem)
    (hnd : L.Nodup) (hmem : ∀ i, i ∈ L ↔ ∃ h : i < P.n, (⟨⟨i, h⟩⟩ : P.Elem) ∈ S) :
    L.length = S.card := by
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun i hi => ⟨⟨i, ((hmem i).mp (List.mem_toFinset.mp hi)).1⟩⟩)
    (fun i hi => ((hmem i).mp (List.mem_toFinset.mp hi)).2)
    (fun i₁ _ i₂ _ h => by simpa using congrArg (fun x : P.Elem => x.val.val) h)
    (fun x hx => ⟨x.val.val, List.mem_toFinset.mpr ((hmem x.val.val).mpr ⟨x.val.isLt, hx⟩),
      by cases x; rfl⟩)

/-- Exact cardinalities of `coreList`, `corePlusList`, `antichainListOf`, `activeAntichainList`. -/
theorem length_coreList (P : FinitePoset) (B : Finset P.Elem) (mask : List Bool)
    (hmask : ∀ x : P.Elem, mask.getD x.val.val false = decide (x ∈ B)) :
    (coreList P.adjMatrix mask).length = (core B).card :=
  list_length_eq_finset_card P _ (core B) (list_filter_range_nodup _ _)
    (mem_coreList_iff P B mask hmask)

/-- Exact length of `corePlusList`. -/
theorem length_corePlusList (P : FinitePoset) (B : Finset P.Elem) (mask : List Bool)
    (hmask : ∀ x : P.Elem, mask.getD x.val.val false = decide (x ∈ B)) :
    (corePlusList P.adjMatrix mask).length = (corePlus B).card :=
  list_length_eq_finset_card P _ (corePlus B) ((list_filter_range_nodup _ _).filter _)
    (mem_corePlusList_iff P B mask hmask)

/-- Exact length of `antichainListOf`. -/
theorem length_antichainListOf (P : FinitePoset) (B : Finset P.Elem) (mask : List Bool)
    (hmask : ∀ x : P.Elem, mask.getD x.val.val false = decide (x ∈ B)) :
    (antichainListOf P.adjMatrix mask).length = B.card :=
  list_length_eq_finset_card P _ B (list_filter_range_nodup _ _)
    (mem_antichainListOf_iff P B mask hmask)

/-- Exact length of `activeAntichainList`. -/
theorem length_activeAntichainList (P : FinitePoset) (B : Finset P.Elem) (mask : List Bool)
    (hmask : ∀ x : P.Elem, mask.getD x.val.val false = decide (x ∈ B)) :
    (activeAntichainList P.adjMatrix mask).length = (activeAntichain B).card :=
  list_length_eq_finset_card P _ (activeAntichain B) ((list_filter_range_nodup _ _).filter _)
    (mem_activeAntichainList_iff P B mask hmask)

/-- `orientAntichain P` is a maximum antichain of `orientPoset P` satisfying `2 * |X^+| ≤ |X|`. -/
theorem orientAntichain_spec (P : FinitePoset) :
    IsAntichain (· ≤ ·) (orientAntichain P : Set (orientPoset P).Elem) ∧
    (orientAntichain P).card = (orientPoset P).width ∧
    (orientPoset P).width = P.width ∧
    (core (orientAntichain P)).card = P.coreSize ∧
    2 * (corePlus (orientAntichain P)).card ≤ (core (orientAntichain P)).card ∧
    (∀ x : (orientPoset P).Elem,
      (maxAntichainMask P).getD x.val.val false = decide (x ∈ orientAntichain P)) := by
  have hcoreOrig : (coreList P.adjMatrix (maxAntichainMask P)).length =
      (core (maxAntichainFinset P)).card :=
    length_coreList P (maxAntichainFinset P) (maxAntichainMask P) (maxAntichainMask_getD P)
  have hcpOrig : (corePlusList P.adjMatrix (maxAntichainMask P)).length =
      (corePlus (maxAntichainFinset P)).card :=
    length_corePlusList P (maxAntichainFinset P) (maxAntichainMask P) (maxAntichainMask_getD P)
  unfold orientAntichain
  suffices hgen : ∀ (Q : FinitePoset), Q = orientPoset P →
      let B : Finset Q.Elem :=
        Finset.univ.filter fun x => (maxAntichainMask P).getD x.val.val false = true
      IsAntichain (· ≤ ·) (B : Set Q.Elem) ∧
      B.card = Q.width ∧
      Q.width = P.width ∧
      (core B).card = P.coreSize ∧
      2 * (corePlus B).card ≤ (core B).card ∧
      (∀ x : Q.Elem, (maxAntichainMask P).getD x.val.val false = decide (x ∈ B)) from
    hgen (orientPoset P) rfl
  intro Q hQ
  by_cases hlt : (coreList P.adjMatrix (maxAntichainMask P)).length <
      2 * (corePlusList P.adjMatrix (maxAntichainMask P)).length
  · have hQrev : Q = P.reverse := by rw [hQ]; unfold orientPoset; simp [hlt]
    subst hQrev
    dsimp only
    set Brev : Finset P.reverse.Elem :=
      Finset.univ.filter fun x => (maxAntichainMask P).getD x.val.val false = true
    have hmaskRev : ∀ x : P.reverse.Elem,
        (maxAntichainMask P).getD x.val.val false = decide (x ∈ Brev) := fun x => by
      by_cases h : (maxAntichainMask P).getD x.val.val false = true
      · rw [h, decide_eq_true (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)]
      · have hf : (maxAntichainMask P).getD x.val.val false = false := Bool.eq_false_iff.mpr h
        rw [hf, decide_eq_false (by
          simp only [Brev, Finset.mem_filter, Finset.mem_univ, true_and, hf,
            Bool.false_eq_true, not_false_eq_true])]
    let e := P.reverseOrderIso
    let emb : P.Elem ↪ P.reverse.Elem :=
      ⟨fun y => ⟨y.val⟩, fun a b h => by cases a; cases b; cases h; rfl⟩
    have hBrev : Brev = (maxAntichainFinset P).map emb := by
      ext x
      simp only [Brev, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hx
        refine ⟨⟨x.val⟩, ?_, by cases x; rfl⟩
        have hm := maxAntichainMask_getD P ⟨x.val⟩
        exact of_decide_eq_true (hm.symm.trans hx)
      · rintro ⟨y, hy, rfl⟩
        have hm := maxAntichainMask_getD P y
        exact hm.trans (decide_eq_true hy)
    have hanti : IsAntichain (· ≤ ·) (Brev : Set P.reverse.Elem) := by
      intro x hx y hy hne hxy
      rw [Finset.mem_coe, hBrev] at hx hy
      simp only [Finset.mem_map, emb] at hx hy
      obtain ⟨x₀, hx₀, rfl⟩ := hx
      obtain ⟨y₀, hy₀, rfl⟩ := hy
      have hne₀ : y₀ ≠ x₀ := fun h => hne (by rw [h])
      have hyx : y₀ ≤ x₀ := by
        rcases (P.reverse.elem_le_iff ⟨x₀.val⟩ ⟨y₀.val⟩).mp hxy with heq | hlt'
        · exact (hne heq).elim
        · exact (P.elem_le_iff y₀ x₀).mpr (Or.inr hlt')
      exact maxAntichainFinset_isAntichain P hy₀ hx₀ hne₀ hyx
    have hwidthRev : P.reverse.width = P.width := by
      rw [P.reverse.width_eq, P.width_eq]
      have h1 : posetWidth P.reverse.Elem = posetWidth P.Elemᵒᵈ := posetWidth_congr e
      rw [h1]
      apply le_antisymm
      · obtain ⟨A, hA, hAc⟩ := exists_max_antichain P.Elemᵒᵈ
        rw [← hAc]
        let A' : Finset P.Elem := A.map OrderDual.ofDual.toEmbedding
        have hA' : IsAntichain (· ≤ ·) (A' : Set P.Elem) := by
          intro x hx y hy hne hxy
          rw [Finset.mem_coe, Finset.mem_map] at hx hy
          obtain ⟨x₁, hx₁, rfl⟩ := hx
          obtain ⟨y₁, hy₁, rfl⟩ := hy
          exact hA hy₁ hx₁ (fun h => hne (by rw [h])) hxy
        simpa [A'] using card_le_posetWidth_of_isAntichain hA'
      · obtain ⟨A, hA, hAc⟩ := exists_max_antichain P.Elem
        rw [← hAc]
        let A' : Finset P.Elemᵒᵈ := A.map OrderDual.toDual.toEmbedding
        have hA' : IsAntichain (· ≤ ·) (A' : Set P.Elemᵒᵈ) := by
          intro x hx y hy hne hxy
          rw [Finset.mem_coe, Finset.mem_map] at hx hy
          obtain ⟨x₁, hx₁, rfl⟩ := hx
          obtain ⟨y₁, hy₁, rfl⟩ := hy
          exact hA hy₁ hx₁ (fun h => hne (by rw [h])) hxy
        simpa [A'] using card_le_posetWidth_of_isAntichain hA'
    have hcardB : Brev.card = P.reverse.width := by
      rw [hBrev, Finset.card_map, card_maxAntichainFinset, hwidthRev]
    have hcardCore : (core Brev).card = P.coreSize := by
      rw [card_core (by rw [← P.reverse.width_eq]; exact hcardB), P.coreSize_eq,
        FinitePoset.card_elem, ← P.reverse.width_eq, hwidthRev]
      rfl
    have hcpLe : 2 * (corePlus Brev).card ≤ (core Brev).card := by
      have hsub : (corePlus Brev).card = (coreMinus (maxAntichainFinset P)).card := by
        refine Finset.card_bij (fun x _ => (⟨x.val⟩ : P.Elem)) (fun x hx => ?_)
          (fun x₁ _ x₂ _ h => by cases x₁; cases x₂; cases h; rfl) (fun y hy => ?_)
        · obtain ⟨hxnotB, b, hb, hbx⟩ := mem_corePlus.mp hx
          refine mem_coreMinus.mpr ⟨fun hmem => hxnotB ?_, ⟨b.val⟩, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (maxAntichainMask_getD P ⟨x.val⟩).trans (decide_eq_true hmem)⟩
          · have hm := maxAntichainMask_getD P ⟨b.val⟩
            exact of_decide_eq_true (hm.symm.trans (Finset.mem_filter.mp hb).2)
          · have hlt' : P.reverse.lt (b.val, x.val) = true := (P.reverse.elem_lt_iff b x).mp hbx
            exact (P.elem_lt_iff ⟨x.val⟩ ⟨b.val⟩).mpr hlt'
        · obtain ⟨hynotB, b, hb, hyb⟩ := mem_coreMinus.mp hy
          refine ⟨⟨y.val⟩, mem_corePlus.mpr ⟨fun hmem => hynotB ?_, ⟨b.val⟩, ?_, ?_⟩, rfl⟩
          · have hm := maxAntichainMask_getD P y
            exact of_decide_eq_true (hm.symm.trans (Finset.mem_filter.mp hmem).2)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (maxAntichainMask_getD P b).trans (decide_eq_true hb)⟩
          · have hlt' : P.lt (y.val, b.val) = true := (P.elem_lt_iff y b).mp hyb
            exact (P.reverse.elem_lt_iff ⟨b.val⟩ ⟨y.val⟩).mpr hlt'
      rw [hsub, hcardCore]
      have hcoreB : (core (maxAntichainFinset P)).card = P.coreSize := by
        rw [card_core (by rw [← P.width_eq]; exact card_maxAntichainFinset P),
          P.coreSize_eq, FinitePoset.card_elem, P.width_eq]
      have hsum := card_coreMinus_add_card_corePlus (maxAntichainFinset_isAntichain P)
        (by rw [← P.width_eq]; exact card_maxAntichainFinset P)
      rw [hcoreOrig, hcpOrig] at hlt
      omega
    exact ⟨hanti, hcardB, hwidthRev, hcardCore, hcpLe, hmaskRev⟩
  · have hQorig : P = Q := by rw [hQ]; unfold orientPoset; simp [hlt]
    rcases hQorig with rfl
    dsimp only
    set Borig : Finset P.Elem :=
      Finset.univ.filter fun x => (maxAntichainMask P).getD x.val.val false = true
    have hBeq : Borig = maxAntichainFinset P := by
      ext x
      simp only [Borig, Finset.mem_filter, Finset.mem_univ, true_and]
      have hm := maxAntichainMask_getD P x
      exact ⟨fun h => of_decide_eq_true (hm.symm.trans h),
        fun h => hm.trans (decide_eq_true h)⟩
    have hmaskOrig : ∀ x : P.Elem,
        (maxAntichainMask P).getD x.val.val false = decide (x ∈ Borig) := fun x => by
      rw [hBeq]; exact maxAntichainMask_getD P x
    have hcardB : Borig.card = P.width := by
      rw [hBeq]; exact card_maxAntichainFinset P
    have hcardCore : (core Borig).card = P.coreSize := by
      rw [card_core (by rw [← P.width_eq]; exact hcardB), P.coreSize_eq, FinitePoset.card_elem,
        P.width_eq]
    have hcpLe : 2 * (corePlus Borig).card ≤ (core Borig).card := by
      rw [hBeq]
      rw [hcoreOrig, hcpOrig] at hlt
      omega
    exact ⟨hBeq ▸ maxAntichainFinset_isAntichain P, hcardB, rfl, hcardCore, hcpLe, hmaskOrig⟩

/-- Polynomial-time certificates for `coreList`, `corePlusList`, `antichainListOf`,
`activeAntichainList`, `upperIncidence`, and `orientCtx`. -/
theorem coreList_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => coreList p.1 p.2)
      (encPair (encList encBits) encBits) (encList encUnary) := by
  unfold coreList
  let encIn := encPair (encList encBits) encBits
  have hRange : ComputableInPolyTime (fun p : List (List Bool) × List Bool => List.range p.1.length)
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp (by fun_prop)
  refine ComputableInPolyTime.filterWithInput hRange ?_
  exact ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsGetDWithInput
      ((ComputableInPolyTime.snd (encList encBits) encBits).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _) false)

private theorem matEntryLookup_polyTime :
    ComputableInPolyTime
      (fun r : ((List (List Bool) × List Bool) × ℕ) × ℕ => (r.1.1.1.getD r.1.2 []).getD r.2 false)
      (encPair (encPair (encPair (encList encBits) encBits) encUnary) encUnary) encBool := by
  let encIn := encPair (encList encBits) encBits
  let encQ := encPair encIn encUnary
  let encR := encPair encQ encUnary
  have hM : ComputableInPolyTime
      (fun r : ((List (List Bool) × List Bool) × ℕ) × ℕ => r.1.1.1) encR (encList encBits) :=
    (ComputableInPolyTime.fst (encList encBits) encBits).comp
      ((ComputableInPolyTime.fst encIn encUnary).comp (ComputableInPolyTime.fst _ _))
  have hb : ComputableInPolyTime
      (fun r : ((List (List Bool) × List Bool) × ℕ) × ℕ => r.1.2) encR encUnary :=
    (ComputableInPolyTime.snd encIn encUnary).comp (ComputableInPolyTime.fst _ _)
  have hx : ComputableInPolyTime
      (fun r : ((List (List Bool) × List Bool) × ℕ) × ℕ => r.2) encR encUnary :=
    ComputableInPolyTime.snd _ _
  have hRow : ComputableInPolyTime
      (fun r : ((List (List Bool) × List Bool) × ℕ) × ℕ => r.1.1.1.getD r.1.2 []) encR encBits :=
    (ComputableInPolyTime.listGetD (encA := encBits) []).comp (hM.prod hb)
  exact ComputableInPolyTime.bitsGetDWithInput hRow hx false

theorem corePlusList_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => corePlusList p.1 p.2)
      (encPair (encList encBits) encBits) (encList encUnary) := by
  unfold corePlusList
  let encIn := encPair (encList encBits) encBits
  refine ComputableInPolyTime.filterWithInput coreList_polyTime ?_
  let encQ := encPair encIn encUnary
  have hRange : ComputableInPolyTime
      (fun q : (List (List Bool) × List Bool) × ℕ => List.range q.1.1.length)
      encQ (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encBits).comp
        ((ComputableInPolyTime.fst (encList encBits) encBits).comp (ComputableInPolyTime.fst _ _)))
  refine ComputableInPolyTime.anyWithInput hRange ?_
  let encR := encPair encQ encUnary
  have hmask : ComputableInPolyTime
      (fun r : ((List (List Bool) × List Bool) × ℕ) × ℕ => r.1.1.2) encR encBits :=
    (ComputableInPolyTime.snd (encList encBits) encBits).comp
      ((ComputableInPolyTime.fst encIn encUnary).comp (ComputableInPolyTime.fst _ _))
  have hswap : ComputableInPolyTime
      (fun r : ((List (List Bool) × List Bool) × ℕ) × ℕ => ((r.1.1, r.2), r.1.2)) encR encR :=
    (((ComputableInPolyTime.fst encIn encUnary).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)).prod
      ((ComputableInPolyTime.snd encIn encUnary).comp (ComputableInPolyTime.fst _ _))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bitsGetDWithInput hmask (ComputableInPolyTime.snd _ _) false)
    (matEntryLookup_polyTime.comp hswap)

theorem antichainListOf_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => antichainListOf p.1 p.2)
      (encPair (encList encBits) encBits) (encList encUnary) := by
  unfold antichainListOf
  let encIn := encPair (encList encBits) encBits
  have hRange : ComputableInPolyTime (fun p : List (List Bool) × List Bool => List.range p.1.length)
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp (by fun_prop)
  refine ComputableInPolyTime.filterWithInput hRange ?_
  exact ComputableInPolyTime.bitsGetDWithInput
    ((ComputableInPolyTime.snd (encList encBits) encBits).comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _) false

theorem activeAntichainList_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => activeAntichainList p.1 p.2)
      (encPair (encList encBits) encBits) (encList encUnary) := by
  unfold activeAntichainList
  let encIn := encPair (encList encBits) encBits
  refine ComputableInPolyTime.filterWithInput antichainListOf_polyTime ?_
  refine ComputableInPolyTime.anyWithInput
    (corePlusList_polyTime.comp (ComputableInPolyTime.fst encIn encUnary))
    matEntryLookup_polyTime

theorem upperIncidence_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => upperIncidence p.1 p.2)
      (encPair (encList encBits) encBits) (encList encBits) := by
  unfold upperIncidence
  let encIn := encPair (encList encBits) encBits
  refine ComputableInPolyTime.mapWithInput activeAntichainList_polyTime ?_
  refine ComputableInPolyTime.mapToBitsWithInput
    (corePlusList_polyTime.comp (ComputableInPolyTime.fst encIn encUnary))
    matEntryLookup_polyTime

theorem orientCtx_polyTime :
    ComputableInPolyTime orientCtx encFinitePoset (encPair (encList encBits) encBits) := by
  have hPair : ComputableInPolyTime
      (fun P : FinitePoset => (P.adjMatrix, maxAntichainMask P))
      encFinitePoset (encPair (encList encBits) encBits) :=
    adjMatrix_computableInPolyTime.prod maxAntichainMask_computableInPolyTime
  have hCoreLen : ComputableInPolyTime
      (fun P : FinitePoset => (coreList P.adjMatrix (maxAntichainMask P)).length)
      encFinitePoset encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp (coreList_polyTime.comp hPair)
  have hCpLen : ComputableInPolyTime
      (fun P : FinitePoset => (corePlusList P.adjMatrix (maxAntichainMask P)).length)
      encFinitePoset encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp (corePlusList_polyTime.comp hPair)
  have hCond : ComputableInPolyTime
      (fun P : FinitePoset =>
        decide ((coreList P.adjMatrix (maxAntichainMask P)).length <
          2 * (corePlusList P.adjMatrix (maxAntichainMask P)).length))
      encFinitePoset encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp hCoreLen)
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hCpLen))
  have hRevAdj : ComputableInPolyTime (fun P : FinitePoset => P.reverse.adjMatrix)
      encFinitePoset (encList encBits) :=
    adjMatrix_computableInPolyTime.comp reverse_computableInPolyTime
  have hAdj : ComputableInPolyTime (fun P : FinitePoset => (orientPoset P).adjMatrix)
      encFinitePoset (encList encBits) := by
    have h := ComputableInPolyTime.ite hCond hRevAdj adjMatrix_computableInPolyTime
    convert h using 1
    funext P
    unfold orientPoset
    by_cases hc : (coreList P.adjMatrix (maxAntichainMask P)).length <
        2 * (corePlusList P.adjMatrix (maxAntichainMask P)).length <;> simp [hc]
  exact hAdj.prod maxAntichainMask_computableInPolyTime

end PosetOrientation

/-! ## Part 3: Pattern edge matrix and polynomial-time Boolean transitive closure -/

section TransitiveClosureTM

/-- Adjacency matrix of `patternEdge` for decoded choice vector `g : List ℕ` (indices into `xPlus`)
on poset adjacency matrix `M` and upper-incidence matrix `S`. -/
def patternEdgeMat (M : List (List Bool)) (xPlus : List ℕ) (S : List (List Bool))
    (g : List ℕ) : List (List Bool) :=
  (List.range M.length).map fun u =>
    (List.range M.length).map fun v =>
      (M.getD u []).getD v false ||
      (List.range g.length).any fun i =>
        let gi := g.getD i 0
        (xPlus.getD gi 0 == u) &&
        (List.range xPlus.length).any fun j =>
          (xPlus.getD j 0 == v) && (S.getD i []).getD j false && !(j == gi)

/-- Row count of `patternEdgeMat` equals `M.length`. -/
theorem length_patternEdgeMat (M : List (List Bool)) (xPlus : List ℕ) (S : List (List Bool))
    (g : List ℕ) : (patternEdgeMat M xPlus S g).length = M.length := by
  simp [patternEdgeMat]

/-- Entry `(u, v)` of `patternEdgeMat` for `u, v < M.length`. -/
theorem patternEdgeMat_getD (M : List (List Bool)) (xPlus : List ℕ) (S : List (List Bool))
    (g : List ℕ) {u v : ℕ} (hu : u < M.length) (hv : v < M.length) :
    ((patternEdgeMat M xPlus S g).getD u []).getD v false =
      ((M.getD u []).getD v false ||
        (List.range g.length).any fun i =>
          let gi := g.getD i 0
          (xPlus.getD gi 0 == u) &&
          (List.range xPlus.length).any fun j =>
            (xPlus.getD j 0 == v) && (S.getD i []).getD j false && !(j == gi)) := by
  have hrow : (patternEdgeMat M xPlus S g).getD u [] =
      (List.range M.length).map fun v' =>
        (M.getD u []).getD v' false ||
        (List.range g.length).any fun i =>
          let gi := g.getD i 0
          (xPlus.getD gi 0 == u) &&
          (List.range xPlus.length).any fun j =>
            (xPlus.getD j 0 == v') && (S.getD i []).getD j false && !(j == gi) := by
    unfold patternEdgeMat
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hu]), Option.getD_some,
      List.getElem_map, List.getElem_range]
  rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hv]), Option.getD_some,
    List.getElem_map, List.getElem_range]

/-- One Boolean path-extension step: `A'[u][v] = A[u][v] || ∃ w, A[u][w] && E[w][v]`. -/
def boolMatMulOr (E A : List (List Bool)) : List (List Bool) :=
  (List.range E.length).map fun u =>
    (List.range E.length).map fun v =>
      (A.getD u []).getD v false ||
      (List.range E.length).any fun w =>
        (A.getD u []).getD w false && (E.getD w []).getD v false

/-- Exact transitive closure of an $n \times n$ Boolean adjacency matrix `E` via $n$ steps of
`boolMatMulOr`. -/
def boolMatTC (E : List (List Bool)) : List (List Bool) :=
  (boolMatMulOr E)^[E.length] E

/-- Acyclicity test on a transitive-closure matrix: no vertex has a self-loop. -/
def isAcyclicMat (TC : List (List Bool)) : Bool :=
  (List.range TC.length).all fun u => !(TC.getD u []).getD u false

/-- `boolMatMulOr E A` always has `E.length` rows, each of length `E.length`. -/
theorem length_boolMatMulOr (E A : List (List Bool)) :
    (boolMatMulOr E A).length = E.length ∧
    ∀ row ∈ boolMatMulOr E A, row.length = E.length := by
  refine ⟨by simp [boolMatMulOr], fun row hrow => ?_⟩
  simp only [boolMatMulOr, List.mem_map, List.mem_range] at hrow
  obtain ⟨_, _, rfl⟩ := hrow
  simp

/-- Entry lookup in `boolMatMulOr E A`. -/
theorem boolMatMulOr_getD (E A : List (List Bool)) {u v : ℕ}
    (hu : u < E.length) (hv : v < E.length) :
    ((boolMatMulOr E A).getD u []).getD v false =
      ((A.getD u []).getD v false ||
        (List.range E.length).any fun w =>
          (A.getD u []).getD w false && (E.getD w []).getD v false) := by
  unfold boolMatMulOr
  have hrow : ((List.range E.length).map fun u =>
      (List.range E.length).map fun v =>
        (A.getD u []).getD v false ||
        (List.range E.length).any fun w =>
          (A.getD u []).getD w false && (E.getD w []).getD v false).getD u [] =
      (List.range E.length).map fun v =>
        (A.getD u []).getD v false ||
        (List.range E.length).any fun w =>
          (A.getD u []).getD w false && (E.getD w []).getD v false := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hu]), Option.getD_some,
      List.getElem_map, List.getElem_range]
  rw [hrow, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hv]), Option.getD_some,
    List.getElem_map, List.getElem_range]

private def ReachIn {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | 0, a, b => R a b
  | k + 1, a, b => ReachIn R k a b ∨ ∃ w, ReachIn R k a w ∧ R w b

private theorem reachIn_mono {α : Type*} {R : α → α → Prop} {k m : ℕ} (hkm : k ≤ m)
    {a b : α} (h : ReachIn R k a b) : ReachIn R m a b := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private theorem reachIn_to_transGen {α : Type*} {R : α → α → Prop} {k : ℕ} {a b : α}
    (h : ReachIn R k a b) : Relation.TransGen R a b := by
  induction k generalizing b with
  | zero => exact Relation.TransGen.single h
  | succ k ih =>
    rcases h with h | ⟨w, hw, hwb⟩
    · exact ih h
    · exact Relation.TransGen.tail (ih hw) hwb

private theorem reachIn_of_path {α : Type*} {R : α → α → Prop} {m : ℕ}
    (p : Fin (m + 2) → α) (hp : ∀ i : Fin (m + 1), R (p i.castSucc) (p i.succ)) :
    ReachIn R m (p 0) (p (Fin.last (m + 1))) := by
  induction m with
  | zero => exact hp 0
  | succ m ih =>
    refine Or.inr ⟨p (Fin.last (m + 1)).castSucc, ?_, ?_⟩
    · exact ih (fun i => p i.castSucc) (fun i => hp i.castSucc)
    · simpa [Fin.last] using hp (Fin.last (m + 1))

private theorem exists_path_of_transGen {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.TransGen R a b) :
    ∃ m : ℕ, ∃ p : Fin (m + 2) → α,
      p 0 = a ∧ p (Fin.last (m + 1)) = b ∧ ∀ i : Fin (m + 1), R (p i.castSucc) (p i.succ) := by
  induction h with
  | @single b' hab =>
    refine ⟨0, fun i => if i.val = 0 then a else b', by simp, by simp [Fin.last], fun i => ?_⟩
    have hi : i = 0 := Fin.ext (by omega)
    subst hi; simpa [Fin.castSucc, Fin.succ] using hab
  | @tail b' c _ hbc ih =>
    obtain ⟨m, p, h0, hlast, hstep⟩ := ih
    refine ⟨m + 1, fun i => if h : i.val < m + 2 then p ⟨i.val, h⟩ else c, ?_, ?_, ?_⟩
    · simpa using h0
    · simp
    · intro i
      by_cases hi : i.val < m + 1
      · have h1 : i.castSucc.val < m + 2 := by simp
        have h2 : i.succ.val < m + 2 := by simp; omega
        simp only [h1, h2, ↓reduceDIte]
        exact hstep ⟨i.val, hi⟩
      · have hieq : i.val = m + 1 := by omega
        have h1 : i.castSucc.val < m + 2 := by simp
        have h2 : ¬ i.succ.val < m + 2 := by simp; omega
        simp only [h1, h2, ↓reduceDIte]
        have heq : (⟨i.castSucc.val, h1⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
          ext; simp [hieq]
        rw [heq, hlast]
        exact hbc

private theorem reachIn_card_of_transGen {α : Type*} [Fintype α] {R : α → α → Prop} {a b : α}
    (h : Relation.TransGen R a b) : ReachIn R (Fintype.card α) a b := by
  classical
  have hex : ∃ m : ℕ, ∃ p : Fin (m + 2) → α,
      p 0 = a ∧ p (Fin.last (m + 1)) = b ∧ ∀ i : Fin (m + 1), R (p i.castSucc) (p i.succ) :=
    exists_path_of_transGen h
  set m := Nat.find hex
  obtain ⟨p, h0, hlast, hstep⟩ := Nat.find_spec hex
  have hmLe : m ≤ Fintype.card α := by
    by_contra hgt
    push Not at hgt
    have hcard : Fintype.card α < Fintype.card (Fin (m + 1)) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨i, j, hij, hpij⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (m + 1) => p k.castSucc) hcard
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hpij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hd : 1 ≤ j.val - i.val := by omega
    let m' := m - (j.val - i.val)
    have hm'lt : m' < m := by omega
    have hcontra : ∃ p' : Fin (m' + 2) → α,
        p' 0 = a ∧ p' (Fin.last (m' + 1)) = b ∧
        ∀ k : Fin (m' + 1), R (p' k.castSucc) (p' k.succ) := by
      let p' : Fin (m' + 2) → α := fun k =>
        if hk : k.val ≤ i.val then p ⟨k.val, by omega⟩
        else p ⟨k.val + (j.val - i.val), by omega⟩
      refine ⟨p', ?_, ?_, ?_⟩
      · simp [p', h0]
      · dsimp only [p', Fin.last]
        split_ifs with hk
        · omega
        · have heq : (⟨m' + 1 + (j.val - i.val), by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
            ext; simp [m']; omega
          rw [heq, hlast]
      · intro k
        by_cases hk1 : k.val < i.val
        · have ha : k.castSucc.val ≤ i.val := by simp; omega
          have hb : k.succ.val ≤ i.val := by simp; omega
          simp only [p', ha, hb, ↓reduceDIte]
          exact hstep ⟨k.val, by omega⟩
        · by_cases hk2 : k.val = i.val
          · have ha : k.castSucc.val ≤ i.val := by simp; omega
            have hb : ¬ k.succ.val ≤ i.val := by simp; omega
            simp only [p', ha, hb, ↓reduceDIte]
            have hpa : p ⟨k.castSucc.val, by omega⟩ = p j.castSucc := by
              have : (⟨k.castSucc.val, by omega⟩ : Fin (m + 2)) = i.castSucc := by ext; simp [hk2]
              rw [this]; exact hpij
            have hpb : (⟨k.succ.val + (j.val - i.val), by omega⟩ : Fin (m + 2)) = j.succ := by
              ext; simp [hk2]; omega
            rw [hpa, hpb]
            exact hstep j
          · have ha : ¬ k.castSucc.val ≤ i.val := by simp; omega
            have hb : ¬ k.succ.val ≤ i.val := by simp; omega
            simp only [p', ha, hb, ↓reduceDIte]
            have hstep' := hstep ⟨k.val + (j.val - i.val), by omega⟩
            have hpa : (⟨k.castSucc.val + (j.val - i.val), by omega⟩ : Fin (m + 2)) =
                (⟨k.val + (j.val - i.val), by omega⟩ : Fin (m + 1)).castSucc := by ext; simp
            have hpb : (⟨k.succ.val + (j.val - i.val), by omega⟩ : Fin (m + 2)) =
                (⟨k.val + (j.val - i.val), by omega⟩ : Fin (m + 1)).succ := by
              ext; simp; omega
            rw [hpa, hpb]
            exact hstep'
    exact Nat.find_min hex hm'lt hcontra
  have hrm : ReachIn R m (p 0) (p (Fin.last (m + 1))) := reachIn_of_path p hstep
  rw [h0, hlast] at hrm
  exact reachIn_mono hmLe hrm

private theorem boolMatMulOr_iter_iff (E : List (List Bool)) (k : ℕ) :
    ∀ u v (hu : u < E.length) (hv : v < E.length),
      (((boolMatMulOr E)^[k] E).getD u []).getD v false = true ↔
        ReachIn (fun a b : Fin E.length => (E.getD a.val []).getD b.val false = true)
          k ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction k with
  | zero =>
    intro u v hu hv
    simp [ReachIn]
  | succ k ih =>
    intro u v hu hv
    rw [Function.iterate_succ_apply', boolMatMulOr_getD E _ hu hv, Bool.or_eq_true,
      List.any_eq_true]
    dsimp only [ReachIn]
    constructor
    · rintro (hprev | ⟨w, hwR, hwAnd⟩)
      · exact Or.inl ((ih u v hu hv).mp hprev)
      · have hw : w < E.length := List.mem_range.mp hwR
        rw [Bool.and_eq_true] at hwAnd
        exact Or.inr ⟨⟨w, hw⟩, (ih u w hu hw).mp hwAnd.1, hwAnd.2⟩
    · rintro (hprev | ⟨w, hwReach, hwEdge⟩)
      · exact Or.inl ((ih u v hu hv).mpr hprev)
      · exact Or.inr ⟨w.val, List.mem_range.mpr w.isLt,
          (Bool.and_eq_true _ _).mpr ⟨(ih u w.val hu w.isLt).mpr hwReach, hwEdge⟩⟩

/-- `boolMatTC E` characterizes `Relation.TransGen` on `Fin E.length`. -/
theorem boolMatTC_getD_iff (E : List (List Bool)) {u v : ℕ}
    (hu : u < E.length) (hv : v < E.length) :
    ((boolMatTC E).getD u []).getD v false = true ↔
      Relation.TransGen (fun a b : Fin E.length => (E.getD a.val []).getD b.val false = true)
        ⟨u, hu⟩ ⟨v, hv⟩ := by
  unfold boolMatTC
  rw [boolMatMulOr_iter_iff E E.length u v hu hv]
  constructor
  · exact reachIn_to_transGen
  · intro h
    simpa [Fintype.card_fin] using reachIn_card_of_transGen h

/-- Row count of `boolMatTC E` equals `E.length`. -/
theorem length_boolMatTC (E : List (List Bool)) : (boolMatTC E).length = E.length := by
  unfold boolMatTC
  cases h : E.length with
  | zero => simp [h]
  | succ m =>
    rw [Function.iterate_succ_apply']
    exact (length_boolMatMulOr E _).1.trans h

/-- `isAcyclicMat (boolMatTC E) = true` iff the directed graph `E` has no directed cycles. -/
theorem isAcyclicMat_boolMatTC_iff (E : List (List Bool)) :
    isAcyclicMat (boolMatTC E) = true ↔
      ∀ u : Fin E.length,
        ¬ Relation.TransGen (fun a b : Fin E.length => (E.getD a.val []).getD b.val false = true)
          u u := by
  unfold isAcyclicMat
  rw [length_boolMatTC, List.all_eq_true]
  constructor
  · intro hall u hloop
    have h := hall u.val (List.mem_range.mpr u.isLt)
    rw [Bool.not_eq_true'] at h
    have ht := (boolMatTC_getD_iff E u.isLt u.isLt).mpr hloop
    rw [h] at ht
    cases ht
  · intro hno u huR
    have hu : u < E.length := List.mem_range.mp huR
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro ht
    exact hno ⟨u, hu⟩ ((boolMatTC_getD_iff E hu hu).mp ht)

/-- Polynomial-time certificate for `patternEdgeMat`. -/
theorem patternEdgeMat_polyTime :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List ℕ) × (List (List Bool) × List ℕ) =>
        patternEdgeMat p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList encBits) (encList encUnary))
        (encPair (encList encBits) (encList encUnary)))
      (encList encBits) := by
  unfold patternEdgeMat
  let encIn := encPair (encPair (encList encBits) (encList encUnary))
    (encPair (encList encBits) (encList encUnary))
  have hM : ComputableInPolyTime
      (fun p : (List (List Bool) × List ℕ) × (List (List Bool) × List ℕ) => p.1.1)
      encIn (encList encBits) :=
    (ComputableInPolyTime.fst (encList encBits) (encList encUnary)).comp
      (ComputableInPolyTime.fst _ _)
  have hxP : ComputableInPolyTime
      (fun p : (List (List Bool) × List ℕ) × (List (List Bool) × List ℕ) => p.1.2)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.snd (encList encBits) (encList encUnary)).comp
      (ComputableInPolyTime.fst _ _)
  have hS : ComputableInPolyTime
      (fun p : (List (List Bool) × List ℕ) × (List (List Bool) × List ℕ) => p.2.1)
      encIn (encList encBits) :=
    (ComputableInPolyTime.fst (encList encBits) (encList encUnary)).comp
      (ComputableInPolyTime.snd _ _)
  have hg : ComputableInPolyTime
      (fun p : (List (List Bool) × List ℕ) × (List (List Bool) × List ℕ) => p.2.2)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.snd (encList encBits) (encList encUnary)).comp
      (ComputableInPolyTime.snd _ _)
  have hRangeN : ComputableInPolyTime
      (fun p : (List (List Bool) × List ℕ) × (List (List Bool) × List ℕ) => List.range p.1.1.length)
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encBits).comp hM)
  refine ComputableInPolyTime.mapWithInput hRangeN ?_
  let encQ := encPair encIn encUnary
  refine ComputableInPolyTime.mapToBitsWithInput
    (hRangeN.comp (ComputableInPolyTime.fst encIn encUnary)) ?_
  let encR := encPair encQ encUnary
  have hM2 : ComputableInPolyTime
      (fun r : (((List (List Bool) × List ℕ) × (List (List Bool) × List ℕ)) × ℕ) × ℕ => r.1.1.1.1)
      encR (encList encBits) :=
    hM.comp ((ComputableInPolyTime.fst encIn encUnary).comp (ComputableInPolyTime.fst _ _))
  have hxP2 : ComputableInPolyTime
      (fun r : (((List (List Bool) × List ℕ) × (List (List Bool) × List ℕ)) × ℕ) × ℕ => r.1.1.1.2)
      encR (encList encUnary) :=
    hxP.comp ((ComputableInPolyTime.fst encIn encUnary).comp (ComputableInPolyTime.fst _ _))
  have hS2 : ComputableInPolyTime
      (fun r : (((List (List Bool) × List ℕ) × (List (List Bool) × List ℕ)) × ℕ) × ℕ => r.1.1.2.1)
      encR (encList encBits) :=
    hS.comp ((ComputableInPolyTime.fst encIn encUnary).comp (ComputableInPolyTime.fst _ _))
  have hg2 : ComputableInPolyTime
      (fun r : (((List (List Bool) × List ℕ) × (List (List Bool) × List ℕ)) × ℕ) × ℕ => r.1.1.2.2)
      encR (encList encUnary) :=
    hg.comp ((ComputableInPolyTime.fst encIn encUnary).comp (ComputableInPolyTime.fst _ _))
  have hu2 : ComputableInPolyTime
      (fun r : (((List (List Bool) × List ℕ) × (List (List Bool) × List ℕ)) × ℕ) × ℕ => r.1.2)
      encR encUnary :=
    (ComputableInPolyTime.snd encIn encUnary).comp (ComputableInPolyTime.fst _ _)
  have hv2 : ComputableInPolyTime
      (fun r : (((List (List Bool) × List ℕ) × (List (List Bool) × List ℕ)) × ℕ) × ℕ => r.2)
      encR encUnary := ComputableInPolyTime.snd _ _
  have hOrig : ComputableInPolyTime
      (fun r : (((List (List Bool) × List ℕ) × (List (List Bool) × List ℕ)) × ℕ) × ℕ =>
        (r.1.1.1.1.getD r.1.2 []).getD r.2 false) encR encBool :=
    ComputableInPolyTime.bitsGetDWithInput
      ((ComputableInPolyTime.listGetD (encA := encBits) []).comp (hM2.prod hu2)) hv2 false
  have hExtra : ComputableInPolyTime
      (fun r : (((List (List Bool) × List ℕ) × (List (List Bool) × List ℕ)) × ℕ) × ℕ =>
        (List.range r.1.1.2.2.length).any fun i =>
          let gi := r.1.1.2.2.getD i 0
          (r.1.1.1.2.getD gi 0 == r.1.2) &&
          (List.range r.1.1.1.2.length).any fun j =>
            (r.1.1.1.2.getD j 0 == r.2) && (r.1.1.2.1.getD i []).getD j false && !(j == gi))
      encR encBool := by
    refine ComputableInPolyTime.anyWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encUnary).comp hg2)) ?_
    let encT := encPair encR encUnary
    have hxP3 := hxP2.comp (ComputableInPolyTime.fst encR encUnary)
    have hS3 := hS2.comp (ComputableInPolyTime.fst encR encUnary)
    have hg3 := hg2.comp (ComputableInPolyTime.fst encR encUnary)
    have hu3 := hu2.comp (ComputableInPolyTime.fst encR encUnary)
    have hv3 := hv2.comp (ComputableInPolyTime.fst encR encUnary)
    have hi3 := ComputableInPolyTime.snd encR encUnary
    have hgi : ComputableInPolyTime
        (fun t : ((((List (List Bool) × List ℕ) × (List (List Bool) × List ℕ)) × ℕ) × ℕ) × ℕ =>
          t.1.1.1.2.2.getD t.2 0) encT encUnary :=
      (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hg3.prod hi3)
    have hEqU : ComputableInPolyTime
        (fun t : ((((List (List Bool) × List ℕ) × (List (List Bool) × List ℕ)) × ℕ) × ℕ) × ℕ =>
          t.1.1.1.1.2.getD (t.1.1.1.2.2.getD t.2 0) 0 == t.1.1.2) encT encBool :=
      ComputableInPolyTime.beq
        ((ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hxP3.prod hgi)) hu3
    have hAnyJ : ComputableInPolyTime
        (fun t : ((((List (List Bool) × List ℕ) × (List (List Bool) × List ℕ)) × ℕ) × ℕ) × ℕ =>
          (List.range t.1.1.1.1.2.length).any fun j =>
            (t.1.1.1.1.2.getD j 0 == t.1.2) &&
            (t.1.1.1.2.1.getD t.2 []).getD j false && !(j == t.1.1.1.2.2.getD t.2 0))
        encT encBool := by
      refine ComputableInPolyTime.anyWithInput
        (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encUnary).comp hxP3)) ?_
      have hxP4 := hxP3.comp (ComputableInPolyTime.fst encT encUnary)
      have hS4 := hS3.comp (ComputableInPolyTime.fst encT encUnary)
      have hv4 := hv3.comp (ComputableInPolyTime.fst encT encUnary)
      have hi4 := hi3.comp (ComputableInPolyTime.fst encT encUnary)
      have hgi4 := hgi.comp (ComputableInPolyTime.fst encT encUnary)
      have hj4 := ComputableInPolyTime.snd encT encUnary
      have hEqV := ComputableInPolyTime.beq
        ((ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hxP4.prod hj4)) hv4
      have hSij := ComputableInPolyTime.bitsGetDWithInput
        ((ComputableInPolyTime.listGetD (encA := encBits) []).comp (hS4.prod hi4)) hj4 false
      have hNe := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq hj4 hgi4)
      exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hEqV hSij) hNe
    exact ComputableInPolyTime.bool_and' hEqU hAnyJ
  exact ComputableInPolyTime.bool_or' hOrig hExtra

/-- Polynomial-time certificate for `boolMatMulOr`. -/
theorem boolMatMulOr_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List (List Bool) => boolMatMulOr p.1 p.2)
      (encPair (encList encBits) (encList encBits)) (encList encBits) := by
  unfold boolMatMulOr
  let encIn := encPair (encList encBits) (encList encBits)
  have hE : ComputableInPolyTime (fun p : List (List Bool) × List (List Bool) => p.1)
      encIn (encList encBits) := by fun_prop
  have hA : ComputableInPolyTime (fun p : List (List Bool) × List (List Bool) => p.2)
      encIn (encList encBits) := by fun_prop
  have hRangeN : ComputableInPolyTime
      (fun p : List (List Bool) × List (List Bool) => List.range p.1.length)
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encBits).comp hE)
  refine ComputableInPolyTime.mapWithInput hRangeN ?_
  let encQ := encPair encIn encUnary
  refine ComputableInPolyTime.mapToBitsWithInput
    (hRangeN.comp (ComputableInPolyTime.fst encIn encUnary)) ?_
  let encR := encPair encQ encUnary
  have hE2 := hE.comp ((ComputableInPolyTime.fst encIn encUnary).comp
    (ComputableInPolyTime.fst encQ encUnary))
  have hA2 := hA.comp ((ComputableInPolyTime.fst encIn encUnary).comp
    (ComputableInPolyTime.fst encQ encUnary))
  have hu2 :=
    (ComputableInPolyTime.snd encIn encUnary).comp (ComputableInPolyTime.fst encQ encUnary)
  have hv2 := ComputableInPolyTime.snd encQ encUnary
  have hAuv := ComputableInPolyTime.bitsGetDWithInput
    ((ComputableInPolyTime.listGetD (encA := encBits) []).comp (hA2.prod hu2)) hv2 false
  have hAnyW : ComputableInPolyTime
      (fun r : ((List (List Bool) × List (List Bool)) × ℕ) × ℕ =>
        (List.range r.1.1.1.length).any fun w =>
          (r.1.1.2.getD r.1.2 []).getD w false && (r.1.1.1.getD w []).getD r.2 false)
      encR encBool := by
    refine ComputableInPolyTime.anyWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encBits).comp hE2)) ?_
    have hE3 := hE2.comp (ComputableInPolyTime.fst encR encUnary)
    have hA3 := hA2.comp (ComputableInPolyTime.fst encR encUnary)
    have hu3 := hu2.comp (ComputableInPolyTime.fst encR encUnary)
    have hv3 := hv2.comp (ComputableInPolyTime.fst encR encUnary)
    have hw3 := ComputableInPolyTime.snd encR encUnary
    have hAuw := ComputableInPolyTime.bitsGetDWithInput
      ((ComputableInPolyTime.listGetD (encA := encBits) []).comp (hA3.prod hu3)) hw3 false
    have hEwv := ComputableInPolyTime.bitsGetDWithInput
      ((ComputableInPolyTime.listGetD (encA := encBits) []).comp (hE3.prod hw3)) hv3 false
    exact ComputableInPolyTime.bool_and' hAuw hEwv
  exact ComputableInPolyTime.bool_or' hAuv hAnyW

/-- Polynomial-time certificate for `boolMatTC`. -/
theorem boolMatTC_polyTime :
    ComputableInPolyTime boolMatTC (encList encBits) (encList encBits) := by
  let step : List (List Bool) × List (List Bool) → List (List Bool) × List (List Bool) :=
    fun p => (p.1, boolMatMulOr p.1 p.2)
  have hStep : ComputableInPolyTime step
      (encPair (encList encBits) (encList encBits))
      (encPair (encList encBits) (encList encBits)) :=
    (ComputableInPolyTime.fst (encList encBits) (encList encBits)).prod boolMatMulOr_polyTime
  have hIterEq : ∀ (E : List (List Bool)) (k : ℕ),
      step^[k] (E, E) = (E, (boolMatMulOr E)^[k] E) := fun E k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
  have hBound : PolyBounded (fun E : List (List Bool) => (encList encBits E).length)
      (fun E : List (List Bool) => 3 * (encList encBits E).length +
        2 * E.length * (2 * E.length + 1) + 4) := by
    refine ⟨fun m => 3 * m + 2 * m * (2 * m + 1) + 4, by fun_prop, fun E => ?_⟩
    have hlen : E.length ≤ (encList encBits E).length := by
      rw [length_encList]
      induction E with
      | nil => simp
      | cons r rest ih => simp only [List.length_cons, List.map_cons, List.sum_cons] at ih ⊢; omega
    nlinarith
  have hIter := ComputableInPolyTime.iterate
    (encIn := encList encBits) (encState := encPair (encList encBits) (encList encBits))
    (count := List.length) (init := fun E => (E, E)) (step := step)
    (ComputableInPolyTime.length_list encBits)
    (ComputableInPolyTime.id'.prod ComputableInPolyTime.id') hStep hBound
    (fun E k _ => by
      rw [hIterEq E k, length_encPair]
      dsimp only
      cases k with
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        omega
      | succ k =>
        rw [Function.iterate_succ_apply']
        obtain ⟨hrows, hrowLen⟩ := length_boolMatMulOr E ((boolMatMulOr E)^[k] E)
        have hEnc := length_encList_le encBits (boolMatMulOr E ((boolMatMulOr E)^[k] E))
          (fun r hr => by simpa [encBits_apply] using (hrowLen r hr).le)
        rw [hrows] at hEnc
        have h2 : E.length * (2 * E.length + 1) ≤ 2 * E.length * (2 * E.length + 1) := by nlinarith
        omega)
  have hSnd := (ComputableInPolyTime.snd (encList encBits) (encList encBits)).comp hIter
  convert hSnd using 1
  funext E
  simp [boolMatTC, hIterEq]

/-- Polynomial-time certificate for `isAcyclicMat`. -/
theorem isAcyclicMat_polyTime :
    ComputableInPolyTime isAcyclicMat (encList encBits) encBool := by
  unfold isAcyclicMat
  refine ComputableInPolyTime.allWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list encBits)) ?_
  have hRow := (ComputableInPolyTime.listGetD (encA := encBits) []).comp
    ((ComputableInPolyTime.fst (encList encBits) encUnary).prod
      (ComputableInPolyTime.snd (encList encBits) encUnary))
  exact ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsGetDWithInput hRow
      (ComputableInPolyTime.snd (encList encBits) encUnary) false)

end TransitiveClosureTM


end Papers.arxiv_2608_19505
