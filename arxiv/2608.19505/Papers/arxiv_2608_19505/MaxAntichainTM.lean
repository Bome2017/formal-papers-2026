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
public import CslibFrontier.Algorithms.WordRAM.ChainCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Algorithms.Lean.MaxFlow.ChainCover
import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Computability.WordRAM.Turing.ListOutput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Multi-Tape TM Maximum Antichain and Poset Primitives

This module bridges `Cslib.Algorithms.WordRAM.ChainCover.computesListInTime_maxAntichain`
(Fulkerson's Hopcroft–Karp reduction on a Word RAM) to `Turing.MultiTapeTM.ComputableInPolyTime`
on `FinitePoset` instances, together with polynomial-time projections (`adjMatrix`, `n`, `reverse`).

## Main definitions

* `FinitePoset.toPosetInstance`: view a `FinitePoset` as a `PosetInstance`.
* `maxAntichainList`, `maxAntichainFinset`, `maxAntichainMask`: maximum antichain of `P` as a
  sorted index list, `Finset P.Elem`, and indicator bit vector of length `P.n`.

## Main results

* `maxAntichainFinset_isAntichain`, `card_maxAntichainFinset`: correctness of the maximum
  antichain computation.
* `adjMatrix_computableInPolyTime`, `n_computableInPolyTime`, `reverse_computableInPolyTime`,
  `maxAntichainList_computableInPolyTime`, `maxAntichainMask_computableInPolyTime`: polynomial
  multi-tape Turing-machine computability of all poset preprocessing primitives.
-/

public section

namespace Papers.arxiv_2608_19505

open Turing.MultiTapeTM

/-! ## Part 1: FinitePoset TM primitives and polynomial-time maximum antichain -/

section MaxAntichainTM

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.ChainCover

/-- View a `FinitePoset` as a `Cslib.Algorithms.WordRAM.ChainCover.PosetInstance`. -/
def FinitePoset.toPosetInstance (P : FinitePoset) : PosetInstance :=
  ⟨P.n, P.lt⟩

/-- Sorted list of indices forming a maximum antichain of `P`, computed via Fulkerson's
Hopcroft–Karp reduction. -/
def maxAntichainList (P : FinitePoset) : List ℕ :=
  P.toPosetInstance.antichainList

/-- The maximum antichain of `P` as a `Finset P.Elem`. -/
def maxAntichainFinset (P : FinitePoset) : Finset P.Elem :=
  (minChainCover P.elemEquivFin.symm).antichain.map P.elemEquivFin.symm.toEmbedding

/-- Indicator bit vector of `maxAntichainList P` of length `P.n`. -/
def maxAntichainMask (P : FinitePoset) : List Bool :=
  (List.range P.n).map fun i => (maxAntichainList P).any fun j => decide (j = i)

theorem FinitePoset.toPosetInstance_eq_ofEnum (P : FinitePoset) :
    P.toPosetInstance = PosetInstance.ofEnum P.elemEquivFin.symm := by
  unfold FinitePoset.toPosetInstance PosetInstance.ofEnum
  congr 1

theorem maxAntichainList_eq_map (P : FinitePoset) :
    maxAntichainList P =
      ((List.finRange P.n).filter fun i =>
        decide (i ∈ (minChainCover P.elemEquivFin.symm).antichain)).map Fin.val := by
  unfold maxAntichainList
  rw [P.toPosetInstance_eq_ofEnum, PosetInstance.antichainList_ofEnum]

theorem mem_maxAntichainList_iff (P : FinitePoset) (i : ℕ) :
    i ∈ maxAntichainList P ↔ ∃ h : i < P.n, (⟨⟨i, h⟩⟩ : P.Elem) ∈ maxAntichainFinset P := by
  rw [maxAntichainList_eq_map, List.mem_map]
  unfold maxAntichainFinset
  simp only [List.mem_filter, List.mem_finRange, true_and,
    Finset.mem_map, Equiv.toEmbedding_apply, FinitePoset.elemEquivFin_symm_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.isLt, a, of_decide_eq_true ha, rfl⟩
  · rintro ⟨h, a, ha, hEq⟩
    have haEq : a = ⟨i, h⟩ := congrArg FinitePoset.Elem.val hEq
    subst haEq
    exact ⟨⟨i, h⟩, decide_eq_true ha, rfl⟩

theorem mem_maxAntichainList_elem_iff (P : FinitePoset) (x : P.Elem) :
    x.val.val ∈ maxAntichainList P ↔ x ∈ maxAntichainFinset P := by
  rw [mem_maxAntichainList_iff]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨x.val.isLt, h⟩

theorem maxAntichainFinset_isAntichain (P : FinitePoset) :
    IsAntichain (· ≤ ·) (maxAntichainFinset P : Set P.Elem) := by
  obtain ⟨-, hanti, -, -⟩ := minChainCover_correct P.elemEquivFin.symm
  unfold maxAntichainFinset
  rwa [Finset.coe_map, Equiv.coe_toEmbedding]

theorem card_maxAntichainFinset (P : FinitePoset) :
    (maxAntichainFinset P).card = P.width := by
  rw [P.width_eq]
  apply le_antisymm
  · exact card_le_posetWidth_of_isAntichain (maxAntichainFinset_isAntichain P)
  · obtain ⟨A, hA, hAcard⟩ := exists_max_antichain P.Elem
    rw [← hAcard]
    have hle := card_le_card_antichain_of_isAntichain P.elemEquivFin.symm hA
    unfold maxAntichainFinset
    rwa [Finset.card_map]

theorem length_maxAntichainList (P : FinitePoset) :
    (maxAntichainList P).length = P.width := by
  unfold maxAntichainList
  rw [P.toPosetInstance_eq_ofEnum, PosetInstance.length_antichainList_ofEnum]
  have h := card_maxAntichainFinset P
  unfold maxAntichainFinset at h
  rwa [Finset.card_map] at h

theorem length_maxAntichainMask (P : FinitePoset) :
    (maxAntichainMask P).length = P.n := by
  simp [maxAntichainMask]

theorem maxAntichainMask_getD (P : FinitePoset) (x : P.Elem) :
    (maxAntichainMask P).getD x.val.val false = decide (x ∈ maxAntichainFinset P) := by
  unfold maxAntichainMask
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [x.val.isLt]), Option.getD_some]
  simp only [List.getElem_map, List.getElem_range]
  cases h : (maxAntichainList P).any (fun j => decide (j = x.val.val)) with
  | true =>
    rw [List.any_eq_true] at h
    obtain ⟨j, hj, hjeq⟩ := h
    rw [decide_eq_true_iff] at hjeq
    subst hjeq
    have hx := (mem_maxAntichainList_elem_iff P x).mp hj
    simp [hx]
  | false =>
    have hnot : x.val.val ∉ maxAntichainList P := by
      intro hmem
      have := List.any_eq_false.mp h _ hmem
      simp at this
    have hx : x ∉ maxAntichainFinset P := fun hx =>
      hnot ((mem_maxAntichainList_elem_iff P x).mpr hx)
    simp [hx]

/-- Reading `P.adjMatrix` directly from `encFinitePoset P` is polynomial-time. -/
theorem adjMatrix_computableInPolyTime :
    ComputableInPolyTime FinitePoset.adjMatrix encFinitePoset (encList encBits) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Computing `P.n` in unary from `encFinitePoset P` is polynomial-time. -/
theorem n_computableInPolyTime :
    ComputableInPolyTime FinitePoset.n encFinitePoset encUnary := by
  have h := (ComputableInPolyTime.length_list encBits).comp adjMatrix_computableInPolyTime
  convert h using 1
  funext P
  exact P.length_adjMatrix.symm

/-- Reversing `P` (transposing its strict comparability matrix) is polynomial-time. -/
theorem reverse_computableInPolyTime :
    ComputableInPolyTime FinitePoset.reverse encFinitePoset encFinitePoset := by
  have hmat : ComputableInPolyTime (fun P : FinitePoset => P.reverse.adjMatrix)
      encFinitePoset (encList encBits) := by
    have hrange : ComputableInPolyTime (fun P : FinitePoset => List.range P.n)
        encFinitePoset (encList encUnary) :=
      ComputableInPolyTime.range.comp n_computableInPolyTime
    have htrans : ComputableInPolyTime
        (fun P : FinitePoset =>
          (List.range P.n).map fun i =>
            (List.range P.n).map fun j => (P.adjMatrix.getD j []).getD i false)
        encFinitePoset (encList encBits) := by
      refine ComputableInPolyTime.mapWithInput hrange ?_
      have hrange2 : ComputableInPolyTime
          (fun p : FinitePoset × ℕ => List.range p.1.n)
          (encPair encFinitePoset encUnary) (encList encUnary) :=
        hrange.comp (ComputableInPolyTime.fst encFinitePoset encUnary)
      refine ComputableInPolyTime.mapToBitsWithInput hrange2 ?_
      have hrow : ComputableInPolyTime
          (fun q : (FinitePoset × ℕ) × ℕ => q.1.1.adjMatrix.getD q.2 [])
          (encPair (encPair encFinitePoset encUnary) encUnary) encBits :=
        ComputableInPolyTime.listGetDWithInput
          (adjMatrix_computableInPolyTime.comp (by fun_prop))
          (ComputableInPolyTime.snd _ _) []
      exact ComputableInPolyTime.bitsGetDWithInput hrow (by fun_prop) false
    convert htrans using 1
    funext P
    apply List.ext_getElem
    · rw [P.reverse.length_adjMatrix, P.reverse_n, List.length_map, List.length_range]
    · intro i hi₁ hi₂
      rw [P.reverse.length_adjMatrix, P.reverse_n] at hi₁
      rw [List.getElem_map, List.getElem_range]
      have hrowEq : P.reverse.adjMatrix[i] =
          (List.finRange P.n).map fun j => P.lt (j, ⟨i, hi₁⟩) :=
        P.reverse_adjMatrix_getElem hi₁
      rw [hrowEq]
      apply List.ext_getElem
      · simp
      · intro j hj₁ hj₂
        simp only [List.length_map, List.length_range] at hj₂
        rw [List.getElem_map, List.getElem_finRange, List.getElem_map, List.getElem_range]
        exact (P.adjMatrix_getD ⟨j, hj₂⟩ ⟨i, hi₁⟩).symm
  exact ComputableInPolyTime.of_enc_eq hmat fun _ => rfl

private theorem wordBound_lt_two_pow (n : ℕ) :
    2 * n * n + 16 * n + 16 < 2 ^ (2 * n + 8) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpow : 2 ^ (2 * (n + 1) + 8) = 4 * 2 ^ (2 * n + 8) := by
      have : 2 * (n + 1) + 8 = (2 * n + 8) + 2 := by omega
      rw [this, pow_add]
      ring
    nlinarith

/-- **Polynomial-time maximum antichain on a multi-tape TM:** bridges `CslibFrontier`'s
$O(n^{5/2})$ word-RAM Hopcroft–Karp chain-cover algorithm to `ComputableInPolyTime`. -/
theorem maxAntichainList_computableInPolyTime :
    ComputableInPolyTime maxAntichainList encFinitePoset (encList encNat) := by
  have hcomp : maxAntichainProgram.ComputesListInTime
      (fun _ (P : FinitePoset) => P.toPosetInstance.encode)
      (fun P _ => chainCoverTime P.n)
      (fun P w => Cslib.WordRAM.Fits w P.toPosetInstance.wordBound)
      maxAntichainList :=
    fun P w hw hfits => computesListInTime_maxAntichain P.toPosetInstance w hw hfits
  let width : FinitePoset → ℕ := fun P => 2 * P.n + 8
  have hwidth : ComputableInPolyTime width encFinitePoset encUnary := by
    have h2n := ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const 2) n_computableInPolyTime
    exact ComputableInPolyTime.unary_add' h2n (ComputableInPolyTime.const 8)
  have hallowed : ∀ P : FinitePoset, Cslib.WordRAM.Fits (width P) P.toPosetInstance.wordBound :=
    fun P => wordBound_lt_two_pow P.n
  have hfits : ∀ P : FinitePoset,
      Cslib.WordRAM.InputFits (width P) P.toPosetInstance.encode :=
    fun P => PosetInstance.inputFits_encode P.toPosetInstance (hallowed P)
  have hencode : ComputableInPolyTime (fun P : FinitePoset => P.toPosetInstance.encode)
      encFinitePoset (encList encNat) := by
    have hnBin : ComputableInPolyTime FinitePoset.n encFinitePoset encNat :=
      ComputableInPolyTime.unary_to_binary.comp n_computableInPolyTime
    have hflat : ComputableInPolyTime (fun P : FinitePoset => P.adjMatrix.flatten)
        encFinitePoset encBits :=
      ComputableInPolyTime.bitsFlatten adjMatrix_computableInPolyTime
    have hwords : ComputableInPolyTime
        (fun P : FinitePoset => P.adjMatrix.flatten.map fun b => if b then 1 else 0)
        encFinitePoset (encList encNat) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.bitsToList.comp hflat)
        (ComputableInPolyTime.ite (by fun_prop)
          (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0))
    have hcons : ComputableInPolyTime
        (fun P : FinitePoset =>
          P.n :: P.adjMatrix.flatten.map fun b => if b then 1 else 0)
        encFinitePoset (encList encNat) :=
      ComputableInPolyTime.cons' hnBin hwords
    convert hcons using 1
    funext P
    rw [P.adjMatrix_flatten_map]
    rfl
  have htime : PolyBounded (fun P : FinitePoset => (encFinitePoset P).length)
      (fun P => chainCoverTime P.n) := by
    refine ⟨fun m => (2 * m + 1) * (112 * m * m + 147 * m + 48) + 19 * m * m + 48 * m + 62,
      by fun_prop, fun P => ?_⟩
    have hn : P.n ≤ (encFinitePoset P).length := n_le_length_encFinitePoset P
    have hsq : Nat.sqrt P.n ≤ P.n := Nat.sqrt_le_self P.n
    unfold chainCoverTime
    have h1 : 2 * Nat.sqrt P.n + 1 ≤ 2 * (encFinitePoset P).length + 1 := by omega
    have h2 : 112 * P.n * P.n + 147 * P.n + 48 ≤
        112 * (encFinitePoset P).length * (encFinitePoset P).length +
          147 * (encFinitePoset P).length + 48 := by nlinarith
    have hmul := Nat.mul_le_mul h1 h2
    nlinarith
  have hlen : PolyBounded (fun P : FinitePoset => (encFinitePoset P).length)
      (fun P => (maxAntichainList P).length) := by
    refine ⟨fun m => m, by fun_prop, fun P => ?_⟩
    dsimp only
    rw [length_maxAntichainList P]
    have h1 : P.width ≤ P.n := by
      rw [P.width_eq]
      simpa [FinitePoset.card_elem] using posetWidth_le_card P.Elem
    exact h1.trans (n_le_length_encFinitePoset P)
  exact hcomp.turingComputableInPolyTime_of_width Cslib.WordRAM.checkedOp_polyTime
    hwidth hallowed hfits hencode htime hlen

/-- Computing the indicator mask of a maximum antichain is polynomial-time on a multi-tape TM. -/
theorem maxAntichainMask_computableInPolyTime :
    ComputableInPolyTime maxAntichainMask encFinitePoset encBits := by
  unfold maxAntichainMask
  have hrange : ComputableInPolyTime (fun P : FinitePoset => List.range P.n)
      encFinitePoset (encList encUnary) :=
    ComputableInPolyTime.range.comp n_computableInPolyTime
  refine ComputableInPolyTime.mapToBitsWithInput hrange ?_
  have hlist : ComputableInPolyTime (fun p : FinitePoset × ℕ => maxAntichainList p.1)
      (encPair encFinitePoset encUnary) (encList encNat) :=
    maxAntichainList_computableInPolyTime.comp
      (ComputableInPolyTime.fst encFinitePoset encUnary)
  refine ComputableInPolyTime.anyWithInput hlist ?_
  have hiBin : ComputableInPolyTime
      (fun q : (FinitePoset × ℕ) × ℕ => q.1.2)
      (encPair (encPair encFinitePoset encUnary) encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  exact ComputableInPolyTime.decide_eq' (by fun_prop) hiBin

end MaxAntichainTM


end Papers.arxiv_2608_19505
