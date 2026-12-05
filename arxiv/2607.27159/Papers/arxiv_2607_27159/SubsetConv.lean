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
public import CslibFrontier.Foundations.BooleanAnalysis.CoveringProduct
public import Papers.arxiv_2607_27159.TrimmedConv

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
# Set-family subset convolution and exact-size table convolution

This module builds on the cyclic-butterfly trimmed Yates transform in `TrimmedConv` to provide:
1. Boolean poly-time combinators (`polyBoolAnd`, `polyBoolOr`, `polyBoolNot`).
2. Set-family subset convolution `familyConv` and its algebraic indicator characterization
   `subsetConvolution_indicator_ne_zero_iff`.
3. Exact-size table convolution `exactSizeConvTable` on `lexBounded n s` tables in
   `O*(∑_{i ≤ s} C(n, i))` multi-tape Turing-machine time (used directly by `Forcing`).

## Main definitions

* `Papers.arxiv_2607_27159.familyConv`: set-family subset convolution `F₁ ⊛ F₂`.
* `Papers.arxiv_2607_27159.toFamily`: Finset of subsets encoded by a list of bitvectors.
* `Papers.arxiv_2607_27159.TaggedKey`, `Papers.arxiv_2607_27159.BoolKey`: table row types.
* `Papers.arxiv_2607_27159.exactSizeConvTable`: exact-size subset convolution on lexicographic
  tables.

## Main results

* `Papers.arxiv_2607_27159.subsetConvolution_indicator_ne_zero_iff`: indicator convolution link.
* `Papers.arxiv_2607_27159.exactSizeConvTable_correct`,
  `Papers.arxiv_2607_27159.computableInO_exactSizeConvTable`: correctness and multi-tape
  complexity of exact-size table convolution.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.BitString

/-! ### Boolean poly-time combinators -/

/-- Polynomial-time boolean conjunction combinator. -/
theorem polyBoolAnd {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x && g x) enc encBool :=
  (ComputableInDegree.of_finite fun q : Bool × Bool => q.1 && q.2).computableInPolyTime.comp
    (hf.prod hg)

/-- Polynomial-time boolean disjunction combinator. -/
theorem polyBoolOr {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x || g x) enc encBool :=
  (ComputableInDegree.of_finite fun q : Bool × Bool => q.1 || q.2).computableInPolyTime.comp
    (hf.prod hg)

/-- Polynomial-time boolean negation combinator. -/
theorem polyBoolNot {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x => !f x) enc encBool :=
  (ComputableInDegree.of_finite Bool.not).computableInPolyTime.comp hf

/-! ### Set-family subset convolution specification -/

/-- Set-family subset convolution `F₁ ⊛ F₂ := {A ⊔ B : A ∈ F₁, B ∈ F₂, Disjoint A B}`
(`main.tex:204`). -/
def familyConv {n : ℕ} (F₁ F₂ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun X => ∃ A ∈ F₁, ∃ B ∈ F₂, Disjoint A B ∧ A ∪ B = X

theorem mem_familyConv_iff {n : ℕ} {F₁ F₂ : Finset (Finset (Fin n))} {X : Finset (Fin n)} :
    X ∈ familyConv F₁ F₂ ↔ ∃ A ∈ F₁, ∃ B ∈ F₂, Disjoint A B ∧ A ∪ B = X := by
  simp [familyConv]

/-- Interpret a list of length-`n` bitvectors as a family of subsets of `Fin n`. -/
def toFamily (n : ℕ) (L : List (List Bool)) : Finset (Finset (Fin n)) :=
  (L.map (setOfBits n)).toFinset

theorem mem_toFamily_iff {n : ℕ} {L : List (List Bool)}
    (hlen : ∀ bs ∈ L, bs.length = n) {S : Finset (Fin n)} :
    S ∈ toFamily n L ↔ bitsOfFinset S ∈ L := by
  simp only [toFamily, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨bs, hbs, rfl⟩
    rwa [bitsOfFinset_setOfBits (hlen bs hbs)]
  · intro h
    exact ⟨bitsOfFinset S, h, setOfBits_bitsOfFinset S⟩

/-- Algebraic link between indicator `subsetConvolution` and `familyConv`. -/
theorem subsetConvolution_indicator_ne_zero_iff {n : ℕ} (F₁ F₂ : Finset (Finset (Fin n)))
    (X : Finset (Fin n)) :
    subsetConvolution (fun A => if A ∈ F₁ then (1 : ℤ) else 0)
      (fun B => if B ∈ F₂ then (1 : ℤ) else 0) X ≠ 0 ↔ X ∈ familyConv F₁ F₂ := by
  let f₁ : Finset (Fin n) → ℤ := fun A => if A ∈ F₁ then 1 else 0
  let f₂ : Finset (Fin n) → ℤ := fun B => if B ∈ F₂ then 1 else 0
  change subsetConvolution f₁ f₂ X ≠ 0 ↔ X ∈ familyConv F₁ F₂
  rw [subsetConvolution, mem_familyConv_iff]
  have hnonneg : ∀ A ∈ X.powerset, (0 : ℤ) ≤ f₁ A * f₂ (X \ A) := fun A _ => by
    dsimp only [f₁, f₂]; split_ifs <;> norm_num
  have hsum_nonneg : (0 : ℤ) ≤ ∑ A ∈ X.powerset, f₁ A * f₂ (X \ A) :=
    Finset.sum_nonneg hnonneg
  constructor
  · intro hne
    have hpos : (0 : ℤ) < ∑ A ∈ X.powerset, f₁ A * f₂ (X \ A) :=
      lt_of_le_of_ne hsum_nonneg hne.symm
    have hex : ∃ A ∈ X.powerset, (0 : ℤ) < f₁ A * f₂ (X \ A) := by
      by_contra hall
      push Not at hall
      have hle := Finset.sum_nonpos hall
      omega
    obtain ⟨A, hAX, hApos⟩ := hex
    have hsub : A ⊆ X := Finset.mem_powerset.mp hAX
    dsimp only [f₁, f₂] at hApos
    by_cases h1 : A ∈ F₁
    · by_cases h2 : X \ A ∈ F₂
      · exact ⟨A, h1, X \ A, h2, disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub⟩
      · simp [h1, h2] at hApos
    · simp [h1] at hApos
  · rintro ⟨A, hA1, B, hB2, hdisj, rfl⟩
    have hmem : A ∈ (A ∪ B).powerset := Finset.mem_powerset.mpr Finset.subset_union_left
    have hsdiff : (A ∪ B) \ A = B := Finset.union_sdiff_cancel_left hdisj
    have hterm : f₁ A * f₂ ((A ∪ B) \ A) = 1 := by
      rw [hsdiff]; dsimp only [f₁, f₂]; simp [hA1, hB2]
    have hge : (1 : ℤ) ≤ ∑ T ∈ (A ∪ B).powerset, f₁ T * f₂ ((A ∪ B) \ T) := by
      rw [← hterm]
      exact Finset.single_le_sum hnonneg hmem
    omega

/-! ### Exact-size table subset convolution (`exactSizeConvTable`) -/

/-- A bit-tagged pair entry `(bs, (b1, b2))` on `lexBounded n s`. -/
abbrev TaggedKey : Type := List Bool × (Bool × Bool)

/-- Encoding of `TaggedKey`. -/
abbrev encTaggedKey : TaggedKey ↪ List Bool := encPair encBits (encPair encBool encBool)

/-- Encoding length of `encTaggedKey`. -/
theorem length_encTaggedKey (r : TaggedKey) :
    (encTaggedKey r).length = 2 * r.1.length + 5 := by
  simp only [encTaggedKey, length_encPair, encBits_apply, encBool_apply, List.length_singleton]

/-- A bit-tagged entry `(bs, b)` on `lexBounded n s`. -/
abbrev BoolKey : Type := List Bool × Bool

/-- Encoding of `BoolKey`. -/
abbrev encBoolKey : BoolKey ↪ List Bool := encPair encBits encBool

/-- Encoding length of `encBoolKey`. -/
theorem length_encBoolKey (r : BoolKey) :
    (encBoolKey r).length = 2 * r.1.length + 2 := by
  simp only [encBoolKey, length_encPair, encBits_apply, encBool_apply, List.length_singleton]

private def exactSizeInitRow (t1 t2 : ℕ) (r : TaggedKey) : YatesRow :=
  (r.1,
    [(if r.2.1 && decide (bitWeight r.1 = t1) then 1 else 0, 0),
     (if r.2.2 && decide (bitWeight r.1 = t2) then 1 else 0, 0)])

private def exactSizeMulRow (r : YatesRow) : YatesRow :=
  (r.1, [((r.2.getD 0 (0, 0)).1 * (r.2.getD 1 (0, 0)).1, 0)])

private def exactSizeExtractRow (t : ℕ) (r : YatesRow) : BoolKey :=
  let z := r.2.getD 0 (0, 0)
  (r.1, decide (bitWeight r.1 = t) && !decide (z.1 = z.2))

/-- Exact-size subset convolution on a `lexBounded n s` table: given `(bs, (b1 bs, b2 bs))`
and target cardinalities `t1, t2` (`t1 + t2 ≤ s`), returns `(bs, b_out bs)` indicating whether
`bs` is the disjoint union of a `t1`-element `b1`-set and a `t2`-element `b2`-set. -/
def exactSizeConvTable (n t1 t2 : ℕ) (L : List TaggedKey) : List BoolKey :=
  let L1 := L.map (exactSizeInitRow t1 t2)
  let L2 := trimmedYates true n L1
  let L3 := L2.map exactSizeMulRow
  let L4 := trimmedYates false n L3
  L4.map (exactSizeExtractRow (t1 + t2))

/-- Correctness of `exactSizeConvTable` on any `lexBounded n s` table with `t1 + t2 ≤ s`. -/
theorem exactSizeConvTable_correct {n s t1 t2 : ℕ} (ht : t1 + t2 ≤ s)
    (b1 b2 : List Bool → Bool) :
    let F₁ : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun A => A.card = t1 ∧ b1 (bitsOfFinset A) = true
    let F₂ : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun B => B.card = t2 ∧ b2 (bitsOfFinset B) = true
    exactSizeConvTable n t1 t2 ((lexBounded n s).map fun bs => (bs, (b1 bs, b2 bs))) =
      (lexBounded n s).map fun bs => (bs, decide (setOfBits n bs ∈ familyConv F₁ F₂)) := by
  intro F₁ F₂
  dsimp only [exactSizeConvTable]
  let InitF : List Bool → List IntPair := fun bs =>
    [(if b1 bs && decide (bitWeight bs = t1) then 1 else 0, 0),
     (if b2 bs && decide (bitWeight bs = t2) then 1 else 0, 0)]
  have hL1 : ((lexBounded n s).map fun bs => (bs, (b1 bs, b2 bs))).map (exactSizeInitRow t1 t2) =
      (lexBounded n s).map fun bs => (bs, InitF bs) := by
    rw [List.map_map]; rfl
  rw [hL1]
  have hInitF : ∀ bs, bs.length = n → bitWeight bs ≤ s →
      (InitF bs).length = 2 ∧ ∀ z ∈ InitF bs, z.1 + z.2 ≤ 1 := by
    intro bs _ _
    refine ⟨rfl, fun z hz => ?_⟩
    simp only [InitF, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> split_ifs <;> omega
  have hInitSnd : ∀ bs, bs.length = n → bitWeight bs ≤ s → ∀ z ∈ InitF bs, z.2 = 0 := by
    intro bs _ _ z hz
    simp only [InitF, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> rfl
  obtain ⟨hY1_eq, hY1_val⟩ := trimmedYates_correct true hInitF
  rw [hY1_eq]
  let MulF : List Bool → List IntPair := fun bs =>
    let v := yatesEval true InitF n bs
    [((v.getD 0 (0, 0)).1 * (v.getD 1 (0, 0)).1, 0)]
  have hL3 : ((lexBounded n s).map fun bs => (bs, yatesEval true InitF n bs)).map exactSizeMulRow =
      (lexBounded n s).map fun bs => (bs, MulF bs) := by
    rw [List.map_map]; rfl
  rw [hL3]
  have hMulF : ∀ bs, bs.length = n → bitWeight bs ≤ s →
      (MulF bs).length = 1 ∧ ∀ z ∈ MulF bs, z.1 + z.2 ≤ 2 ^ n * 2 ^ n := by
    intro bs hlen hwt
    obtain ⟨hvlen, hvbd, _⟩ := hY1_val bs hlen hwt
    refine ⟨rfl, fun z hz => ?_⟩
    simp only [MulF, List.mem_singleton] at hz
    subst hz
    have h0mem : (yatesEval true InitF n bs).getD 0 (0, 0) ∈ yatesEval true InitF n bs := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have h1mem : (yatesEval true InitF n bs).getD 1 (0, 0) ∈ yatesEval true InitF n bs := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hb0 := hvbd _ h0mem
    have hb1 := hvbd _ h1mem
    have hmul : ((yatesEval true InitF n bs).getD 0 (0, 0)).1 *
        ((yatesEval true InitF n bs).getD 1 (0, 0)).1 ≤ 2 ^ n * 2 ^ n :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨hY2_eq, hY2_val⟩ := trimmedYates_correct false hMulF
  rw [hY2_eq, List.map_map]
  refine List.map_congr_left fun bs hbs => ?_
  obtain ⟨hlen, hwt⟩ := mem_lexBounded_iff.mp hbs
  simp only [Function.comp_apply, exactSizeExtractRow]
  congr 1
  let f₁ : Finset (Fin n) → ℤ := fun A => if A ∈ F₁ then 1 else 0
  let f₂ : Finset (Fin n) → ℤ := fun B => if B ∈ F₂ then 1 else 0
  have hf1_eq : ∀ S : Finset (Fin n),
      (if S.card ≤ s then intPairToInt ((InitF (bitsOfFinset S)).getD 0 (0, 0)) else 0) = f₁ S := by
    intro S
    have hcard : bitWeight (bitsOfFinset S) = S.card := by
      rw [bitWeight_eq_card_setOfBits (length_bitsOfFinset S), setOfBits_bitsOfFinset]
    simp only [InitF, List.getD_cons_zero, intPairToInt_eq, Nat.cast_zero, sub_zero, hcard, f₁, F₁,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : S.card = t1 ∧ b1 (bitsOfFinset S) = true
    · have ht1s : t1 ≤ s := by omega
      simp [h1.1, h1.2, ht1s]
    · by_cases hs : S.card ≤ s
      · have hbf : (b1 (bitsOfFinset S) && decide (S.card = t1)) = false := by
          cases hb : b1 (bitsOfFinset S)
          · simp
          · have hne : S.card ≠ t1 := fun heq => h1 ⟨heq, hb⟩
            simp [hne]
        simp [hs, h1, hbf]
      · simp [hs, h1]
  have hf2_eq : ∀ S : Finset (Fin n),
      (if S.card ≤ s then intPairToInt ((InitF (bitsOfFinset S)).getD 1 (0, 0)) else 0) = f₂ S := by
    intro S
    have hcard : bitWeight (bitsOfFinset S) = S.card := by
      rw [bitWeight_eq_card_setOfBits (length_bitsOfFinset S), setOfBits_bitsOfFinset]
    simp only [InitF, List.getD_cons_succ, List.getD_cons_zero, intPairToInt_eq, Nat.cast_zero,
      sub_zero, hcard, f₂, F₂, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h2 : S.card = t2 ∧ b2 (bitsOfFinset S) = true
    · have ht2s : t2 ≤ s := by omega
      simp [h2.1, h2.2, ht2s]
    · by_cases hs : S.card ≤ s
      · have hbf : (b2 (bitsOfFinset S) && decide (S.card = t2)) = false := by
          cases hb : b2 (bitsOfFinset S)
          · simp
          · have hne : S.card ≠ t2 := fun heq => h2 ⟨heq, hb⟩
            simp [hne]
        simp [hs, h2, hbf]
      · simp [hs, h2]
  have hmul_val : ∀ S : Finset (Fin n), S.card ≤ s →
      intPairToInt ((MulF (bitsOfFinset S)).getD 0 (0, 0)) = subsetZeta f₁ S * subsetZeta f₂ S := by
    intro S hS
    have hblen := length_bitsOfFinset S
    have hbwt : bitWeight (bitsOfFinset S) ≤ s := by
      rw [bitWeight_eq_card_setOfBits hblen, setOfBits_bitsOfFinset]; exact hS
    obtain ⟨hvlen, _, hval⟩ := hY1_val (bitsOfFinset S) hblen hbwt
    have h0 := hval 0 (by omega)
    have h1 := hval 1 (by omega)
    simp only [↓reduceIte, setOfBits_bitsOfFinset] at h0 h1
    have h0mem : (yatesEval true InitF n (bitsOfFinset S)).getD 0 (0, 0) ∈
        yatesEval true InitF n (bitsOfFinset S) := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have h1mem : (yatesEval true InitF n (bitsOfFinset S)).getD 1 (0, 0) ∈
        yatesEval true InitF n (bitsOfFinset S) := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hs0 := yatesEval_true_snd_zero hInitSnd n le_rfl (bitsOfFinset S) hblen hbwt _ h0mem
    have hs1 := yatesEval_true_snd_zero hInitSnd n le_rfl (bitsOfFinset S) hblen hbwt _ h1mem
    have h0' : (((yatesEval true InitF n (bitsOfFinset S)).getD 0 (0, 0)).1 : ℤ) =
        subsetZeta f₁ S := by
      have : intPairToInt ((yatesEval true InitF n (bitsOfFinset S)).getD 0 (0, 0)) =
          (((yatesEval true InitF n (bitsOfFinset S)).getD 0 (0, 0)).1 : ℤ) := by
        rw [intPairToInt_eq, hs0]; simp
      rw [← this, h0]
      congr 1; funext T; exact hf1_eq T
    have h1' : (((yatesEval true InitF n (bitsOfFinset S)).getD 1 (0, 0)).1 : ℤ) =
        subsetZeta f₂ S := by
      have : intPairToInt ((yatesEval true InitF n (bitsOfFinset S)).getD 1 (0, 0)) =
          (((yatesEval true InitF n (bitsOfFinset S)).getD 1 (0, 0)).1 : ℤ) := by
        rw [intPairToInt_eq, hs1]; simp
      rw [← this, h1]
      congr 1; funext T; exact hf2_eq T
    rw [show (MulF (bitsOfFinset S)).getD 0 (0, 0) =
        (((yatesEval true InitF n (bitsOfFinset S)).getD 0 (0, 0)).1 *
          ((yatesEval true InitF n (bitsOfFinset S)).getD 1 (0, 0)).1, 0) from rfl,
      intPairToInt_eq]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_mul, h0', h1']
  obtain ⟨_, _, hY2_0⟩ := hY2_val bs hlen hwt
  have hmob := hY2_0 0 (by omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hmob
  have hmob_eq : intPairToInt ((yatesEval false MulF n bs).getD 0 (0, 0)) =
      coveringProduct f₁ f₂ (setOfBits n bs) := by
    rw [hmob, coveringProduct_eq_subsetMobius]
    refine subsetMobius_congr fun T hT => ?_
    have hTcard : T.card ≤ s := by
      have h1 := Finset.card_le_card hT
      rw [← bitWeight_eq_card_setOfBits hlen] at h1
      omega
    simp only [hTcard, ↓reduceIte]
    exact hmul_val T hTcard
  by_cases hcard_eq : bitWeight bs = t1 + t2
  · have hScard : (setOfBits n bs).card = t1 + t2 := by
      rw [← bitWeight_eq_card_setOfBits hlen]; exact hcard_eq
    have hcov : coveringProduct f₁ f₂ (setOfBits n bs) =
        subsetConvolution f₁ f₂ (setOfBits n bs) :=
      coveringProduct_eq_subsetConvolution
        (fun A hA => by
          dsimp [f₁] at hA; split_ifs at hA with h
          · exact (Finset.mem_filter.mp h).2.1
          · exact absurd rfl hA)
        (fun B hB => by
          dsimp [f₂] at hB; split_ifs at hB with h
          · exact (Finset.mem_filter.mp h).2.1
          · exact absurd rfl hB)
        hScard
    have hiff : !decide (((yatesEval false MulF n bs).getD 0 (0, 0)).1 =
        ((yatesEval false MulF n bs).getD 0 (0, 0)).2) = true ↔
        setOfBits n bs ∈ familyConv F₁ F₂ := by
      rw [← subsetConvolution_indicator_ne_zero_iff F₁ F₂ (setOfBits n bs)]
      change _ ↔ subsetConvolution f₁ f₂ (setOfBits n bs) ≠ 0
      rw [← hcov, ← hmob_eq, intPairToInt_eq]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, sub_eq_zero, Nat.cast_inj,
        decide_eq_true_eq]
    simp only [hcard_eq, decide_true, Bool.true_and]
    exact Bool.eq_iff_iff.mpr (by simpa using hiff)
  · have hnot : setOfBits n bs ∉ familyConv F₁ F₂ := by
      rw [mem_familyConv_iff]
      rintro ⟨A, hA, B, hB, hdisj, heq⟩
      have hAc := (Finset.mem_filter.mp hA).2.1
      have hBc := (Finset.mem_filter.mp hB).2.1
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [heq, ← bitWeight_eq_card_setOfBits hlen, hAc, hBc] at hcard
      exact hcard_eq hcard
    simp [hcard_eq, hnot]

/-! ### Multi-tape complexity of `exactSizeConvTable` (factored helpers) -/

private theorem computableInO_exactSizeStep1 {γ : Type} {encIn : γ ↪ List Bool}
    {n s t1 t2 : γ → ℕ} {L : γ → List TaggedKey}
    {Tp Sp Tl Sl : γ → ℕ}
    (ht1 : ComputableInO t1 encIn encUnary Tp Sp)
    (ht2 : ComputableInO t2 encIn encUnary Tp Sp)
    (hL : ComputableInO L encIn (encList encTaggedKey) Tl Sl)
    (htab : ∀ x, ∃ b1 b2 : List Bool → Bool,
      L x = (lexBounded (n x) (s x)).map fun bs => (bs, (b1 bs, b2 bs))) :
    ∃ d, ComputableInO (fun x => (L x).map (exactSizeInitRow (t1 x) (t2 x)))
      encIn (encList encYatesRow)
      (fun x => Tp x + Tl x +
        ((∑ i ∈ Finset.range (s x + 1), (n x).choose i) + 1) * (n x + t1 x + t2 x + 1) ^ d)
      (fun x => Sp x + Sl x +
        ((∑ i ∈ Finset.range (s x + 1), (n x).choose i) + 1) * (n x + t1 x + t2 x + 1) ^ d) := by
  have hinit_cb : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × TaggedKey => exactSizeInitRow q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encTaggedKey) encYatesRow := by
    unfold exactSizeInitRow
    have hbs : ComputableInPolyTime (fun q : (ℕ × ℕ) × TaggedKey => q.2.1)
        (encPair (encPair encUnary encUnary) encTaggedKey) encBits := by fun_prop
    have hb1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × TaggedKey => q.2.2.1)
        (encPair (encPair encUnary encUnary) encTaggedKey) encBool := by fun_prop
    have hb2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × TaggedKey => q.2.2.2)
        (encPair (encPair encUnary encUnary) encTaggedKey) encBool := by fun_prop
    have hwt := computableInPolyTime_bitWeight.comp hbs
    have heq1 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × TaggedKey => decide (bitWeight q.2.1 = q.1.1))
        (encPair (encPair encUnary encUnary) encTaggedKey) encBool :=
      (ComputableInDegree.eq encUnary).computableInPolyTime.comp (hwt.prod (by fun_prop))
    have heq2 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × TaggedKey => decide (bitWeight q.2.1 = q.1.2))
        (encPair (encPair encUnary encUnary) encTaggedKey) encBool :=
      (ComputableInDegree.eq encUnary).computableInPolyTime.comp (hwt.prod (by fun_prop))
    have hz1 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × TaggedKey =>
          (if q.2.2.1 && decide (bitWeight q.2.1 = q.1.1) then (1 : ℕ) else 0, (0 : ℕ)))
        (encPair (encPair encUnary encUnary) encTaggedKey) encIntPair :=
      ((polyBoolAnd hb1 heq1).ite (const 1) (const 0)).prod (const 0)
    have hz2 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × TaggedKey =>
          (if q.2.2.2 && decide (bitWeight q.2.1 = q.1.2) then (1 : ℕ) else 0, (0 : ℕ)))
        (encPair (encPair encUnary encUnary) encTaggedKey) encIntPair :=
      ((polyBoolAnd hb2 heq2).ite (const 1) (const 0)).prod (const 0)
    exact hbs.prod (hz1.cons' (hz2.cons' (const [])))
  obtain ⟨d1, hmap1⟩ := computableInO_streamMap hinit_cb
  have hraw := hmap1.comp ((ht1.prod ht2).prod hL)
  refine ⟨d1 + 2, hraw.mono (12 ^ d1 + 32) (fun x => ?_) (fun x => ?_)⟩
  all_goals
    obtain ⟨b1, b2, hLx⟩ := htab x
    set Sx := ∑ i ∈ Finset.range (s x + 1), (n x).choose i
    set Bx := n x + t1 x + t2 x + 1
    have hlen : (L x).length = Sx := by rw [hLx, List.length_map, length_lexBounded]
    have hrow : ∀ r ∈ L x, (encTaggedKey r).length ≤ 2 * n x + 10 := by
      intro r hr; rw [hLx, List.mem_map] at hr; obtain ⟨bs, hbs, rfl⟩ := hr
      have hbl := (mem_lexBounded_iff.mp hbs).1
      rw [length_encPair, encBits_apply, hbl, length_encPair, encBool_apply, encBool_apply]
      simp
    have hmax := listMax_le hrow
    have hleL : (encList encTaggedKey (L x)).length ≤ Sx * (4 * n x + 21) := by
      have h1 := length_encList_le encTaggedKey (L x) hrow
      rw [hlen] at h1
      exact h1.trans (Nat.mul_le_mul_left _ (by omega))
    have hp_len : (encPair encUnary encUnary (t1 x, t2 x)).length = 2 * t1 x + 1 + t2 x := by
      rw [length_encPair, encUnary_apply, encUnary_apply, List.length_replicate,
        List.length_replicate]
    have hpair_len : (encPair (encPair encUnary encUnary) (encList encTaggedKey)
        ((t1 x, t2 x), L x)).length ≤ 25 * (Sx + 1) * Bx := by
      rw [length_encPair, hp_len]
      have h1 : 2 * (2 * t1 x + 1 + t2 x) + 1 ≤ 4 * Bx := by dsimp only [Bx]; omega
      have h2 : 4 * n x + 21 ≤ 21 * Bx := by dsimp only [Bx]; omega
      have h3 : Sx * (4 * n x + 21) ≤ Sx * (21 * Bx) := Nat.mul_le_mul_left Sx h2
      have h4 : 4 * Bx ≤ 4 * ((Sx + 1) * Bx) :=
        Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have h5 : Sx * (21 * Bx) ≤ 21 * ((Sx + 1) * Bx) := by
        calc Sx * (21 * Bx) = 21 * (Sx * Bx) := by ring
          _ ≤ 21 * ((Sx + 1) * Bx) :=
              Nat.mul_le_mul_left 21 (Nat.mul_le_mul_right Bx (Nat.le_succ _))
      calc 2 * (2 * t1 x + 1 + t2 x) + 1 + (encList encTaggedKey (L x)).length
          ≤ 4 * Bx + Sx * (4 * n x + 21) := by omega
        _ ≤ 4 * ((Sx + 1) * Bx) + 21 * ((Sx + 1) * Bx) := by omega
        _ = 25 * (Sx + 1) * Bx := by ring
    have hBx_pow : Bx ≤ Bx ^ (d1 + 2) := Nat.le_self_pow (by omega) Bx
    have harg : (encPair encUnary encUnary (t1 x, t2 x)).length +
        listMax (fun r => (encTaggedKey r).length) (L x) + 1 ≤ 12 * Bx := by
      rw [hp_len]; dsimp only [Bx]; omega
    have hpow : ((encPair encUnary encUnary (t1 x, t2 x)).length +
        listMax (fun r => (encTaggedKey r).length) (L x) + 1) ^ d1 ≤
        12 ^ d1 * Bx ^ (d1 + 2) := by
      calc _ ≤ (12 * Bx) ^ d1 := Nat.pow_le_pow_left harg d1
        _ = 12 ^ d1 * Bx ^ d1 := Nat.mul_pow _ _ _
        _ ≤ 12 ^ d1 * Bx ^ (d1 + 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    have hterm : ((L x).length + 1) * ((encPair encUnary encUnary (t1 x, t2 x)).length +
        listMax (fun r => (encTaggedKey r).length) (L x) + 1) ^ d1 ≤
        12 ^ d1 * ((Sx + 1) * Bx ^ (d1 + 2)) := by
      rw [hlen]
      calc _ ≤ (Sx + 1) * (12 ^ d1 * Bx ^ (d1 + 2)) := Nat.mul_le_mul_left _ hpow
        _ = 12 ^ d1 * ((Sx + 1) * Bx ^ (d1 + 2)) := by ring
    have hpl : (encPair (encPair encUnary encUnary) (encList encTaggedKey)
        ((t1 x, t2 x), L x)).length ≤ 25 * ((Sx + 1) * Bx ^ (d1 + 2)) := by
      calc _ ≤ 25 * (Sx + 1) * Bx := hpair_len
        _ = 25 * ((Sx + 1) * Bx) := by ring
        _ ≤ 25 * ((Sx + 1) * Bx ^ (d1 + 2)) :=
          Nat.mul_le_mul_left 25 (Nat.mul_le_mul_left _ hBx_pow)
    dsimp only [Function.comp_apply]
    set K := 12 ^ d1 + 32
    have hK2 : 2 ≤ K := (by decide : 2 ≤ 32).trans (Nat.le_add_left 32 _)
    have hK1 : 1 ≤ K := by omega
    have hKM : 25 + 12 ^ d1 ≤ K := by dsimp only [K]; omega
    have hM1 : 25 * ((Sx + 1) * Bx ^ (d1 + 2)) + 12 ^ d1 * ((Sx + 1) * Bx ^ (d1 + 2)) ≤
        K * ((Sx + 1) * Bx ^ (d1 + 2)) := by
      calc _ = (25 + 12 ^ d1) * ((Sx + 1) * Bx ^ (d1 + 2)) := by ring
        _ ≤ K * ((Sx + 1) * Bx ^ (d1 + 2)) := Nat.mul_le_mul_right _ hKM
    have hTp2 : Tp x + Tp x ≤ K * Tp x :=
      (by ring : Tp x + Tp x = 2 * Tp x).le.trans (Nat.mul_le_mul_right _ hK2)
    have hSp2 : Sp x + Sp x ≤ K * Sp x :=
      (by ring : Sp x + Sp x = 2 * Sp x).le.trans (Nat.mul_le_mul_right _ hK2)
    have hTl1 : Tl x ≤ K * Tl x := Nat.le_mul_of_pos_left _ hK1
    have hSl1 : Sl x ≤ K * Sl x := Nat.le_mul_of_pos_left _ hK1
    first
      | calc Tp x + Tp x + Tl x + ((encPair (encPair encUnary encUnary) (encList encTaggedKey)
            ((t1 x, t2 x), L x)).length + ((L x).length + 1) *
              ((encPair encUnary encUnary (t1 x, t2 x)).length +
                listMax (fun r => (encTaggedKey r).length) (L x) + 1) ^ d1)
            ≤ K * Tp x + K * Tl x + K * ((Sx + 1) * Bx ^ (d1 + 2)) := by omega
          _ ≤ K * Tp x + K * Tl x + K * ((Sx + 1) * Bx ^ (d1 + 2)) + K := Nat.le_add_right _ _
          _ = K * (Tp x + Tl x + (Sx + 1) * Bx ^ (d1 + 2) + 1) := by ring
      | calc Sp x + Sp x + Sl x + ((encPair (encPair encUnary encUnary) (encList encTaggedKey)
            ((t1 x, t2 x), L x)).length + ((L x).length + 1) *
              ((encPair encUnary encUnary (t1 x, t2 x)).length +
                listMax (fun r => (encTaggedKey r).length) (L x) + 1) ^ d1)
            ≤ K * Sp x + K * Sl x + K * ((Sx + 1) * Bx ^ (d1 + 2)) := by omega
          _ ≤ K * Sp x + K * Sl x + K * ((Sx + 1) * Bx ^ (d1 + 2)) + K := Nat.le_add_right _ _
          _ = K * (Sp x + Sl x + (Sx + 1) * Bx ^ (d1 + 2) + 1) := by ring

/-- Generic `ComputableInO` theorem for `exactSizeConvTable` on a `lexBounded (n x) (s x)`
table. -/
theorem computableInO_exactSizeConvTable {γ : Type} {encIn : γ ↪ List Bool}
    {n s t1 t2 : γ → ℕ} {L : γ → List TaggedKey}
    {Tp Sp Tl Sl : γ → ℕ}
    (hn : ComputableInO n encIn encUnary Tp Sp)
    (ht1 : ComputableInO t1 encIn encUnary Tp Sp)
    (ht2 : ComputableInO t2 encIn encUnary Tp Sp)
    (hL : ComputableInO L encIn (encList encTaggedKey) Tl Sl)
    (htab : ∀ x, ∃ b1 b2 : List Bool → Bool,
      L x = (lexBounded (n x) (s x)).map fun bs => (bs, (b1 bs, b2 bs))) :
    ∃ d, ComputableInO (fun x => exactSizeConvTable (n x) (t1 x) (t2 x) (L x))
      encIn (encList encBoolKey)
      (fun x => Tp x + Tl x +
        ((∑ i ∈ Finset.range (s x + 1), (n x).choose i) + 1) *
          (n x + t1 x + t2 x + 1) ^ d)
      (fun x => Sp x + Sl x +
        ((∑ i ∈ Finset.range (s x + 1), (n x).choose i) + 1) *
          (n x + t1 x + t2 x + 1) ^ d) := by
  obtain ⟨d1, hL1⟩ := computableInO_exactSizeStep1 ht1 ht2 hL htab
  obtain ⟨Tu, Su, hTu, hSu, hbin⟩ := unary_to_binary.exists_computableInO
  obtain ⟨cnb, enb, hnb_bd⟩ := (hTu.add hSu).exists_le
  have hnb : ComputableInO n encIn encNat
      (fun x => Tp x + (n x + 1) ^ (enb + 1))
      (fun x => Sp x + (n x + 1) ^ (enb + 1)) := by
    refine (hbin.comp hn).mono (cnb + 2) (fun x => ?_) (fun x => ?_)
    all_goals
      have h1 := hnb_bd (n x)
      simp only [encUnary_apply, List.length_replicate] at h1
      have h2 : (n x + 1) ^ enb ≤ (n x + 1) ^ (enb + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have h3 : cnb * (n x + 1) ^ enb ≤ (cnb + 2) * (n x + 1) ^ (enb + 1) :=
        Nat.mul_le_mul (by omega) h2
      have h4 : Tp x ≤ (cnb + 2) * Tp x := Nat.le_mul_of_pos_left _ (by omega)
      have h5 : Sp x ≤ (cnb + 2) * Sp x := Nat.le_mul_of_pos_left _ (by omega)
      first
        | calc Tp x + Tu (n x)
              ≤ (cnb + 2) * Tp x + (cnb + 2) * (n x + 1) ^ (enb + 1) := by omega
            _ ≤ (cnb + 2) * Tp x + (cnb + 2) * (n x + 1) ^ (enb + 1) + (cnb + 2) :=
                Nat.le_add_right _ _
            _ = (cnb + 2) * (Tp x + (n x + 1) ^ (enb + 1) + 1) := by ring
        | calc Sp x + Su (n x)
              ≤ (cnb + 2) * Sp x + (cnb + 2) * (n x + 1) ^ (enb + 1) := by omega
            _ ≤ (cnb + 2) * Sp x + (cnb + 2) * (n x + 1) ^ (enb + 1) + (cnb + 2) :=
                Nat.le_add_right _ _
            _ = (cnb + 2) * (Sp x + (n x + 1) ^ (enb + 1) + 1) := by ring
  obtain ⟨d2, hL2_raw⟩ := computableInO_trimmedYates true (s := s) (W := fun _ => 2)
    (P := fun _ => 1) hnb hL1 fun x => by
    obtain ⟨b1, b2, hLx⟩ := htab x
    refine ⟨fun bs =>
      [(if b1 bs && decide (bitWeight bs = t1 x) then 1 else 0, 0),
       (if b2 bs && decide (bitWeight bs = t2 x) then 1 else 0, 0)], ?_, fun bs _ _ => ?_⟩
    · rw [hLx, List.map_map]; rfl
    · refine ⟨rfl, fun z hz => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> split_ifs <;> omega
  let e2 := max d1 (max (d2 + 1) (max (enb + 1) 3))
  have hL2 : ComputableInO
      (fun x => trimmedYates true (n x) ((L x).map (exactSizeInitRow (t1 x) (t2 x))))
      encIn (encList encYatesRow)
      (fun x => Tp x + Tl x +
        ((∑ i ∈ Finset.range (s x + 1), (n x).choose i) + 1) * (n x + t1 x + t2 x + 1) ^ e2)
      (fun x => Sp x + Sl x +
        ((∑ i ∈ Finset.range (s x + 1), (n x).choose i) + 1) * (n x + t1 x + t2 x + 1) ^ e2) := by
    refine hL2_raw.mono (4 ^ d2 + 16) (fun x => ?_) (fun x => ?_)
    all_goals
      set Sx := ∑ i ∈ Finset.range (s x + 1), (n x).choose i
      set Bx := n x + t1 x + t2 x + 1
      have hBpow : ∀ a ≤ e2, Bx ^ a ≤ Bx ^ e2 := fun _ ha =>
        Nat.pow_le_pow_right (Nat.succ_pos _) ha
      have hencn : (encNat (n x)).length ≤ n x + 1 :=
        length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self.trans (by
          rw [pow_succ']; have := Nat.one_le_two_pow (n := n x); omega))
      have hencn_sq : (n x + 1) * ((encNat (n x)).length + 1) ^ 2 ≤ 4 * ((Sx + 1) * Bx ^ e2) := by
        have h1 : (encNat (n x)).length + 1 ≤ 2 * Bx := by dsimp only [Bx]; omega
        have h2 : ((encNat (n x)).length + 1) ^ 2 ≤ 4 * Bx ^ 2 :=
          (Nat.pow_le_pow_left h1 2).trans_eq (by ring)
        have h3 : (n x + 1) * Bx ^ 2 ≤ Bx ^ 3 := by
          calc (n x + 1) * Bx ^ 2
              ≤ Bx * Bx ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [Bx]; omega)
            _ = Bx ^ 3 := by ring
        calc (n x + 1) * ((encNat (n x)).length + 1) ^ 2
            ≤ (n x + 1) * (4 * Bx ^ 2) := Nat.mul_le_mul_left _ h2
          _ = 4 * ((n x + 1) * Bx ^ 2) := by ring
          _ ≤ 4 * Bx ^ 3 := Nat.mul_le_mul_left 4 h3
          _ ≤ 4 * Bx ^ e2 := Nat.mul_le_mul_left 4 (hBpow 3 (by omega))
          _ ≤ 4 * ((Sx + 1) * Bx ^ e2) :=
            Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have hencn_lin : (encNat (n x)).length ≤ (Sx + 1) * Bx ^ e2 :=
        (by dsimp only [Bx]; omega : (encNat (n x)).length ≤ Bx).trans
          ((Nat.le_self_pow (by omega) Bx).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      have henb_le : (n x + 1) ^ (enb + 1) ≤ (Sx + 1) * Bx ^ e2 :=
        (Nat.pow_le_pow_left (by dsimp only [Bx]; omega) _).trans
          ((hBpow (enb + 1) (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      have hd1_le : (Sx + 1) * Bx ^ d1 ≤ (Sx + 1) * Bx ^ e2 :=
        Nat.mul_le_mul_left _ (hBpow d1 (by omega))
      have hd2_le : (n x + 1) * (Sx + 1) * (n x + 2 + 1 + 1) ^ d2 ≤
          4 ^ d2 * ((Sx + 1) * Bx ^ e2) := by
        have h1 : n x + 2 + 1 + 1 ≤ 4 * Bx := by dsimp only [Bx]; omega
        have h2 : (n x + 2 + 1 + 1) ^ d2 ≤ 4 ^ d2 * Bx ^ d2 :=
          (Nat.pow_le_pow_left h1 d2).trans_eq (Nat.mul_pow _ _ _)
        have h3 : (n x + 1) * Bx ^ d2 ≤ Bx ^ (d2 + 1) := by
          calc (n x + 1) * Bx ^ d2
              ≤ Bx * Bx ^ d2 := Nat.mul_le_mul_right _ (by dsimp only [Bx]; omega)
            _ = Bx ^ (d2 + 1) := (pow_succ' _ _).symm
        calc (n x + 1) * (Sx + 1) * (n x + 2 + 1 + 1) ^ d2
            ≤ (n x + 1) * (Sx + 1) * (4 ^ d2 * Bx ^ d2) := Nat.mul_le_mul_left _ h2
          _ = 4 ^ d2 * ((Sx + 1) * ((n x + 1) * Bx ^ d2)) := by ring
          _ ≤ 4 ^ d2 * ((Sx + 1) * Bx ^ e2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h3.trans (hBpow (d2 + 1) (by omega))))
      have hd2_sp : (Sx + 1) * (n x + 2 + 1 + 1) ^ d2 ≤ 4 ^ d2 * ((Sx + 1) * Bx ^ e2) :=
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (by simpa [Nat.mul_assoc] using hd2_le)
      set K := 4 ^ d2 + 16
      have hK2 : 2 ≤ K := (by decide : 2 ≤ 16).trans (Nat.le_add_left 16 _)
      have hK1 : 1 ≤ K := by omega
      have hKM : 4 ^ d2 + 6 ≤ K := by dsimp only [K]; omega
      have hM : 4 ^ d2 * ((Sx + 1) * Bx ^ e2) + 6 * ((Sx + 1) * Bx ^ e2) ≤
          K * ((Sx + 1) * Bx ^ e2) := by
        calc _ = (4 ^ d2 + 6) * ((Sx + 1) * Bx ^ e2) := by ring
          _ ≤ K * ((Sx + 1) * Bx ^ e2) := Nat.mul_le_mul_right _ hKM
      have hTp2 : Tp x + Tp x ≤ K * Tp x :=
        (by ring : Tp x + Tp x = 2 * Tp x).le.trans (Nat.mul_le_mul_right _ hK2)
      have hSp2 : Sp x + Sp x ≤ K * Sp x :=
        (by ring : Sp x + Sp x = 2 * Sp x).le.trans (Nat.mul_le_mul_right _ hK2)
      have hTl1 : Tl x ≤ K * Tl x := Nat.le_mul_of_pos_left _ hK1
      have hSl1 : Sl x ≤ K * Sl x := Nat.le_mul_of_pos_left _ hK1
      first
        | calc Tp x + (n x + 1) ^ (enb + 1) + (Tp x + Tl x + (Sx + 1) * Bx ^ d1) +
              (n x + 1) * (Sx + 1) * (n x + 2 + 1 + 1) ^ d2 +
              (n x + 1) * ((encNat (n x)).length + 1) ^ 2
              ≤ K * Tp x + K * Tl x + K * ((Sx + 1) * Bx ^ e2) := by omega
            _ ≤ K * Tp x + K * Tl x + K * ((Sx + 1) * Bx ^ e2) + K := Nat.le_add_right _ _
            _ = K * (Tp x + Tl x + (Sx + 1) * Bx ^ e2 + 1) := by ring
        | calc Sp x + (n x + 1) ^ (enb + 1) + (Sp x + Sl x + (Sx + 1) * Bx ^ d1) +
              (Sx + 1) * (n x + 2 + 1 + 1) ^ d2 + (encNat (n x)).length
              ≤ K * Sp x + K * Sl x + K * ((Sx + 1) * Bx ^ e2) := by omega
            _ ≤ K * Sp x + K * Sl x + K * ((Sx + 1) * Bx ^ e2) + K := Nat.le_add_right _ _
            _ = K * (Sp x + Sl x + (Sx + 1) * Bx ^ e2 + 1) := by ring
  have hmul_cb : ComputableInPolyTime
      (fun q : Unit × YatesRow => exactSizeMulRow q.2)
      (encPair encUnit encYatesRow) encYatesRow := by
    unfold exactSizeMulRow
    have hbs : ComputableInPolyTime (fun q : Unit × YatesRow => q.2.1)
        (encPair encUnit encYatesRow) encBits := by fun_prop
    have hv : ComputableInPolyTime (fun q : Unit × YatesRow => q.2.2)
        (encPair encUnit encYatesRow) (encList encIntPair) := by fun_prop
    have h0 : ComputableInPolyTime (fun q : Unit × YatesRow => (q.2.2.getD 0 (0, 0)).1)
        (encPair encUnit encYatesRow) encNat :=
      (fst encNat encNat).comp (listGetDWithInput hv (const 0) (0, 0))
    have h1 : ComputableInPolyTime (fun q : Unit × YatesRow => (q.2.2.getD 1 (0, 0)).1)
        (encPair encUnit encYatesRow) encNat :=
      (fst encNat encNat).comp (listGetDWithInput hv (const 1) (0, 0))
    exact hbs.prod (((binary_mul.comp (h0.prod h1)).prod (const 0)).cons' (const []))
  obtain ⟨d3, hmap3⟩ := computableInO_streamMap hmul_cb
  let e3 := max e2 (d3 + 1)
  have hL3 : ComputableInO
      (fun x => (trimmedYates true (n x) ((L x).map (exactSizeInitRow (t1 x) (t2 x)))).map
        exactSizeMulRow)
      encIn (encList encYatesRow)
      (fun x => Tp x + Tl x +
        ((∑ i ∈ Finset.range (s x + 1), (n x).choose i) + 1) * (n x + t1 x + t2 x + 1) ^ e3)
      (fun x => Sp x + Sl x +
        ((∑ i ∈ Finset.range (s x + 1), (n x).choose i) + 1) * (n x + t1 x + t2 x + 1) ^ e3) := by
    have hwrap : ComputableInO (fun L : List YatesRow => ((), L))
        (encList encYatesRow) (encPair encUnit (encList encYatesRow))
        (fun L => (encList encYatesRow L).length) (fun L => (encList encYatesRow L).length) := by
      have hp := (ComputableInO.const (encIn := encList encYatesRow) (encMid := encUnit) ()).prod
        (ComputableInO.id' (encMid := encList encYatesRow))
      exact hp.mono 2 (fun _ => by omega) (fun _ => by omega)
    refine ((hmap3.comp (hwrap.comp hL2)).of_enc_eq fun _ => rfl).mono (28 ^ d3 + 128)
      (fun x => ?_) (fun x => ?_)
    all_goals
      obtain ⟨b1, b2, hLx⟩ := htab x
      set Sx := ∑ i ∈ Finset.range (s x + 1), (n x).choose i
      set Bx := n x + t1 x + t2 x + 1
      let InitF : List Bool → List IntPair := fun bs =>
        [(if b1 bs && decide (bitWeight bs = t1 x) then 1 else 0, 0),
         (if b2 bs && decide (bitWeight bs = t2 x) then 1 else 0, 0)]
      have hInitF : ∀ bs, bs.length = n x → bitWeight bs ≤ s x →
          (InitF bs).length = 2 ∧ ∀ z ∈ InitF bs, z.1 + z.2 ≤ 1 := fun bs _ _ =>
        ⟨rfl, fun z hz => by
          simp only [InitF, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> split_ifs <;> omega⟩
      obtain ⟨hYeq, hYval⟩ := trimmedYates_correct true hInitF
      have hL2eq : trimmedYates true (n x) ((L x).map (exactSizeInitRow (t1 x) (t2 x))) =
          (lexBounded (n x) (s x)).map fun bs => (bs, yatesEval true InitF (n x) bs) := by
        have h1 : (L x).map (exactSizeInitRow (t1 x) (t2 x)) =
            (lexBounded (n x) (s x)).map fun bs => (bs, InitF bs) := by rw [hLx, List.map_map]; rfl
        rw [h1, hYeq]
      have hlen2 : (trimmedYates true (n x) ((L x).map (exactSizeInitRow (t1 x) (t2 x)))).length =
          Sx := by rw [hL2eq, List.length_map, length_lexBounded]
      have hrow2 : ∀ r ∈ trimmedYates true (n x) ((L x).map (exactSizeInitRow (t1 x) (t2 x))),
          (encYatesRow r).length ≤ 14 * (n x + 1) + 12 := by
        intro r hr; rw [hL2eq, List.mem_map] at hr; obtain ⟨bs, hbs, rfl⟩ := hr
        obtain ⟨hbl, hbw⟩ := mem_lexBounded_iff.mp hbs
        obtain ⟨hvlen, hvbd, _⟩ := hYval bs hbl hbw
        have hlt : ∀ z ∈ yatesEval true InitF (n x) bs, z.1 + z.2 < 2 ^ (n x + 1) := by
          intro z hz; have := hvbd z hz; rw [pow_succ']
          have := Nat.one_le_two_pow (n := n x); omega
        have := length_encYatesRow_le (r := (bs, yatesEval true InitF (n x) bs)) hbl hvlen hlt
        omega
      have hmax2 := listMax_le hrow2
      set Y2 := trimmedYates true (n x) ((L x).map (exactSizeInitRow (t1 x) (t2 x)))
      have hlist2 : (encList encYatesRow Y2).length ≤ 53 * ((Sx + 1) * Bx ^ e3) := by
        have h1 := length_encList_le encYatesRow Y2 hrow2
        rw [hlen2] at h1
        have h2 : 2 * (14 * (n x + 1) + 12) + 1 ≤ 53 * Bx := by dsimp only [Bx]; omega
        have h3 : Bx ≤ Bx ^ e3 := Nat.le_self_pow (by omega) Bx
        calc _ ≤ Sx * (2 * (14 * (n x + 1) + 12) + 1) := h1
          _ ≤ (Sx + 1) * (53 * Bx) := Nat.mul_le_mul (Nat.le_succ _) h2
          _ = 53 * ((Sx + 1) * Bx) := by ring
          _ ≤ 53 * ((Sx + 1) * Bx ^ e3) := Nat.mul_le_mul_left 53 (Nat.mul_le_mul_left _ h3)
      have hd3_term : (Sx + 1) * (0 + listMax (fun r => (encYatesRow r).length) Y2 + 1) ^ d3 ≤
          28 ^ d3 * ((Sx + 1) * Bx ^ e3) := by
        have h1 : 0 + listMax (fun r => (encYatesRow r).length) Y2 + 1 ≤ 28 * Bx := by
          dsimp only [Bx]; omega
        have h2 : _ ^ d3 ≤ 28 ^ d3 * Bx ^ e3 :=
          ((Nat.pow_le_pow_left h1 d3).trans_eq (Nat.mul_pow _ _ _)).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
        calc _ ≤ (Sx + 1) * (28 ^ d3 * Bx ^ e3) := Nat.mul_le_mul_left _ h2
          _ = 28 ^ d3 * ((Sx + 1) * Bx ^ e3) := by ring
      have he2_le : (Sx + 1) * Bx ^ e2 ≤ (Sx + 1) * Bx ^ e3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      dsimp only [Function.comp_apply]
      rw [length_encPair, encUnit_apply, List.length_nil, Nat.mul_zero, zero_add, hlen2]
      set K := 28 ^ d3 + 128
      have hK1 : 1 ≤ K := (by decide : 1 ≤ 128).trans (Nat.le_add_left 128 _)
      have hKM : 107 + 28 ^ d3 ≤ K := by dsimp only [K]; omega
      have hM : 107 * ((Sx + 1) * Bx ^ e3) + 28 ^ d3 * ((Sx + 1) * Bx ^ e3) ≤
          K * ((Sx + 1) * Bx ^ e3) := by
        calc _ = (107 + 28 ^ d3) * ((Sx + 1) * Bx ^ e3) := by ring
          _ ≤ K * ((Sx + 1) * Bx ^ e3) := Nat.mul_le_mul_right _ hKM
      have hTp1 : Tp x ≤ K * Tp x := Nat.le_mul_of_pos_left _ hK1
      have hSp1 : Sp x ≤ K * Sp x := Nat.le_mul_of_pos_left _ hK1
      have hTl1 : Tl x ≤ K * Tl x := Nat.le_mul_of_pos_left _ hK1
      have hSl1 : Sl x ≤ K * Sl x := Nat.le_mul_of_pos_left _ hK1
      first
        | calc (Tp x + Tl x + (Sx + 1) * Bx ^ e2) + (encList encYatesRow Y2).length +
              (1 + (encList encYatesRow Y2).length +
                (Sx + 1) * (0 + listMax (fun r => (encYatesRow r).length) Y2 + 1) ^ d3)
              ≤ K * Tp x + K * Tl x + K * ((Sx + 1) * Bx ^ e3) + K := by omega
            _ = K * (Tp x + Tl x + (Sx + 1) * Bx ^ e3 + 1) := by ring
        | calc (Sp x + Sl x + (Sx + 1) * Bx ^ e2) + (encList encYatesRow Y2).length +
              (1 + (encList encYatesRow Y2).length +
                (Sx + 1) * (0 + listMax (fun r => (encYatesRow r).length) Y2 + 1) ^ d3)
              ≤ K * Sp x + K * Sl x + K * ((Sx + 1) * Bx ^ e3) + K := by omega
            _ = K * (Sp x + Sl x + (Sx + 1) * Bx ^ e3 + 1) := by ring
  obtain ⟨d4, hL4_raw⟩ := computableInO_trimmedYates false (s := s) (W := fun _ => 1)
    (P := fun x => 2 * n x + 1) hnb hL3 fun x => by
    obtain ⟨b1, b2, hLx⟩ := htab x
    let InitF : List Bool → List IntPair := fun bs =>
      [(if b1 bs && decide (bitWeight bs = t1 x) then 1 else 0, 0),
       (if b2 bs && decide (bitWeight bs = t2 x) then 1 else 0, 0)]
    have hInitF : ∀ bs, bs.length = n x → bitWeight bs ≤ s x →
        (InitF bs).length = 2 ∧ ∀ z ∈ InitF bs, z.1 + z.2 ≤ 1 := fun bs _ _ =>
      ⟨rfl, fun z hz => by
        simp only [InitF, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> split_ifs <;> omega⟩
    obtain ⟨hYeq, hYval⟩ := trimmedYates_correct true hInitF
    refine ⟨fun bs =>
      [(((yatesEval true InitF (n x) bs).getD 0 (0, 0)).1 *
        ((yatesEval true InitF (n x) bs).getD 1 (0, 0)).1, 0)], ?_, fun bs hbl hbw => ?_⟩
    · have h1 : (L x).map (exactSizeInitRow (t1 x) (t2 x)) =
          (lexBounded (n x) (s x)).map fun bs => (bs, InitF bs) := by rw [hLx, List.map_map]; rfl
      rw [h1, hYeq, List.map_map]; rfl
    · obtain ⟨hvlen, hvbd, _⟩ := hYval bs hbl hbw
      refine ⟨rfl, fun z hz => ?_⟩
      simp only [List.mem_singleton] at hz; subst hz
      have hb0 := hvbd ((yatesEval true InitF (n x) bs).getD 0 (0, 0))
        (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
      have hb1 := hvbd ((yatesEval true InitF (n x) bs).getD 1 (0, 0))
        (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
      have hmul : ((yatesEval true InitF (n x) bs).getD 0 (0, 0)).1 *
          ((yatesEval true InitF (n x) bs).getD 1 (0, 0)).1 ≤ 2 ^ n x * 2 ^ n x :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2pow : 2 ^ n x * 2 ^ n x < 2 ^ (2 * n x + 1) := by
        rw [← pow_add, ← two_mul, pow_succ']
        have := Nat.one_le_two_pow (n := 2 * n x); omega
      omega
  let e4 := max e3 (max (d4 + 1) (max (enb + 1) 3))
  have hL4 : ComputableInO
      (fun x => trimmedYates false (n x)
        ((trimmedYates true (n x) ((L x).map (exactSizeInitRow (t1 x) (t2 x)))).map
          exactSizeMulRow))
      encIn (encList encYatesRow)
      (fun x => Tp x + Tl x +
        ((∑ i ∈ Finset.range (s x + 1), (n x).choose i) + 1) * (n x + t1 x + t2 x + 1) ^ e4)
      (fun x => Sp x + Sl x +
        ((∑ i ∈ Finset.range (s x + 1), (n x).choose i) + 1) * (n x + t1 x + t2 x + 1) ^ e4) := by
    refine hL4_raw.mono (4 ^ d4 + 16) (fun x => ?_) (fun x => ?_)
    all_goals
      set Sx := ∑ i ∈ Finset.range (s x + 1), (n x).choose i
      set Bx := n x + t1 x + t2 x + 1
      have hBpow : ∀ a ≤ e4, Bx ^ a ≤ Bx ^ e4 := fun _ ha =>
        Nat.pow_le_pow_right (Nat.succ_pos _) ha
      have hencn : (encNat (n x)).length ≤ n x + 1 :=
        length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self.trans (by
          rw [pow_succ']; have := Nat.one_le_two_pow (n := n x); omega))
      have hencn_sq : (n x + 1) * ((encNat (n x)).length + 1) ^ 2 ≤ 4 * ((Sx + 1) * Bx ^ e4) := by
        have h1 : (encNat (n x)).length + 1 ≤ 2 * Bx := by dsimp only [Bx]; omega
        have h2 : ((encNat (n x)).length + 1) ^ 2 ≤ 4 * Bx ^ 2 :=
          (Nat.pow_le_pow_left h1 2).trans_eq (by ring)
        have h3 : (n x + 1) * Bx ^ 2 ≤ Bx ^ 3 := by
          calc (n x + 1) * Bx ^ 2
              ≤ Bx * Bx ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [Bx]; omega)
            _ = Bx ^ 3 := by ring
        calc (n x + 1) * ((encNat (n x)).length + 1) ^ 2
            ≤ (n x + 1) * (4 * Bx ^ 2) := Nat.mul_le_mul_left _ h2
          _ = 4 * ((n x + 1) * Bx ^ 2) := by ring
          _ ≤ 4 * Bx ^ 3 := Nat.mul_le_mul_left 4 h3
          _ ≤ 4 * Bx ^ e4 := Nat.mul_le_mul_left 4 (hBpow 3 (by omega))
          _ ≤ 4 * ((Sx + 1) * Bx ^ e4) :=
            Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have hencn_lin : (encNat (n x)).length ≤ (Sx + 1) * Bx ^ e4 :=
        (by dsimp only [Bx]; omega : (encNat (n x)).length ≤ Bx).trans
          ((Nat.le_self_pow (by omega) Bx).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      have henb_le : (n x + 1) ^ (enb + 1) ≤ (Sx + 1) * Bx ^ e4 :=
        (Nat.pow_le_pow_left (by dsimp only [Bx]; omega) _).trans
          ((hBpow (enb + 1) (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      have he3_le : (Sx + 1) * Bx ^ e3 ≤ (Sx + 1) * Bx ^ e4 :=
        Nat.mul_le_mul_left _ (hBpow e3 (by omega))
      have hd4_le : (n x + 1) * (Sx + 1) * (n x + 1 + (2 * n x + 1) + 1) ^ d4 ≤
          4 ^ d4 * ((Sx + 1) * Bx ^ e4) := by
        have h1 : n x + 1 + (2 * n x + 1) + 1 ≤ 4 * Bx := by dsimp only [Bx]; omega
        have h2 : (n x + 1 + (2 * n x + 1) + 1) ^ d4 ≤ 4 ^ d4 * Bx ^ d4 :=
          (Nat.pow_le_pow_left h1 d4).trans_eq (Nat.mul_pow _ _ _)
        have h3 : (n x + 1) * Bx ^ d4 ≤ Bx ^ (d4 + 1) := by
          calc (n x + 1) * Bx ^ d4
              ≤ Bx * Bx ^ d4 := Nat.mul_le_mul_right _ (by dsimp only [Bx]; omega)
            _ = Bx ^ (d4 + 1) := (pow_succ' _ _).symm
        calc (n x + 1) * (Sx + 1) * (n x + 1 + (2 * n x + 1) + 1) ^ d4
            ≤ (n x + 1) * (Sx + 1) * (4 ^ d4 * Bx ^ d4) := Nat.mul_le_mul_left _ h2
          _ = 4 ^ d4 * ((Sx + 1) * ((n x + 1) * Bx ^ d4)) := by ring
          _ ≤ 4 ^ d4 * ((Sx + 1) * Bx ^ e4) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h3.trans (hBpow (d4 + 1) (by omega))))
      have hd4_sp : (Sx + 1) * (n x + 1 + (2 * n x + 1) + 1) ^ d4 ≤
          4 ^ d4 * ((Sx + 1) * Bx ^ e4) :=
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (by simpa [Nat.mul_assoc] using hd4_le)
      set K := 4 ^ d4 + 16
      have hK2 : 2 ≤ K := (by decide : 2 ≤ 16).trans (Nat.le_add_left 16 _)
      have hK1 : 1 ≤ K := by omega
      have hKM : 4 ^ d4 + 6 ≤ K := by dsimp only [K]; omega
      have hM : 4 ^ d4 * ((Sx + 1) * Bx ^ e4) + 6 * ((Sx + 1) * Bx ^ e4) ≤
          K * ((Sx + 1) * Bx ^ e4) := by
        calc _ = (4 ^ d4 + 6) * ((Sx + 1) * Bx ^ e4) := by ring
          _ ≤ K * ((Sx + 1) * Bx ^ e4) := Nat.mul_le_mul_right _ hKM
      have hTp2 : Tp x + Tp x ≤ K * Tp x :=
        (by ring : Tp x + Tp x = 2 * Tp x).le.trans (Nat.mul_le_mul_right _ hK2)
      have hSp2 : Sp x + Sp x ≤ K * Sp x :=
        (by ring : Sp x + Sp x = 2 * Sp x).le.trans (Nat.mul_le_mul_right _ hK2)
      have hTl1 : Tl x ≤ K * Tl x := Nat.le_mul_of_pos_left _ hK1
      have hSl1 : Sl x ≤ K * Sl x := Nat.le_mul_of_pos_left _ hK1
      first
        | calc Tp x + (n x + 1) ^ (enb + 1) + (Tp x + Tl x + (Sx + 1) * Bx ^ e3) +
              (n x + 1) * (Sx + 1) * (n x + 1 + (2 * n x + 1) + 1) ^ d4 +
              (n x + 1) * ((encNat (n x)).length + 1) ^ 2
              ≤ K * Tp x + K * Tl x + K * ((Sx + 1) * Bx ^ e4) := by omega
            _ ≤ K * Tp x + K * Tl x + K * ((Sx + 1) * Bx ^ e4) + K := Nat.le_add_right _ _
            _ = K * (Tp x + Tl x + (Sx + 1) * Bx ^ e4 + 1) := by ring
        | calc Sp x + (n x + 1) ^ (enb + 1) + (Sp x + Sl x + (Sx + 1) * Bx ^ e3) +
              (Sx + 1) * (n x + 1 + (2 * n x + 1) + 1) ^ d4 + (encNat (n x)).length
              ≤ K * Sp x + K * Sl x + K * ((Sx + 1) * Bx ^ e4) := by omega
            _ ≤ K * Sp x + K * Sl x + K * ((Sx + 1) * Bx ^ e4) + K := Nat.le_add_right _ _
            _ = K * (Sp x + Sl x + (Sx + 1) * Bx ^ e4 + 1) := by ring
  have hext_cb : ComputableInPolyTime
      (fun q : ℕ × YatesRow => exactSizeExtractRow q.1 q.2)
      (encPair encUnary encYatesRow) encBoolKey := by
    unfold exactSizeExtractRow
    have hbs : ComputableInPolyTime (fun q : ℕ × YatesRow => q.2.1)
        (encPair encUnary encYatesRow) encBits := by fun_prop
    have hv : ComputableInPolyTime (fun q : ℕ × YatesRow => q.2.2)
        (encPair encUnary encYatesRow) (encList encIntPair) := by fun_prop
    have hz := listGetDWithInput hv (const 0) (0, 0)
    have heq_wt : ComputableInPolyTime
        (fun q : ℕ × YatesRow => decide (bitWeight q.2.1 = q.1))
        (encPair encUnary encYatesRow) encBool :=
      (ComputableInDegree.eq encUnary).computableInPolyTime.comp
        ((computableInPolyTime_bitWeight.comp hbs).prod (fst encUnary encYatesRow))
    have hne_z : ComputableInPolyTime
        (fun q : ℕ × YatesRow => !decide ((q.2.2.getD 0 (0, 0)).1 = (q.2.2.getD 0 (0, 0)).2))
        (encPair encUnary encYatesRow) encBool :=
      polyBoolNot ((ComputableInDegree.eq encNat).computableInPolyTime.comp
        (((fst encNat encNat).comp hz).prod ((snd encNat encNat).comp hz)))
    exact hbs.prod (polyBoolAnd heq_wt hne_z)
  obtain ⟨d5, hmap5⟩ := computableInO_streamMap hext_cb
  have hsum_t : ComputableInO (fun x => t1 x + t2 x) encIn encUnary
      (fun x => Tp x + Tp x) (fun x => Sp x + Sp x) := by
    have h1 : ComputableInO (fun x => encUnary (t1 x)) encIn encBits Tp Sp :=
      ht1.of_enc_eq fun _ => rfl
    have h2 : ComputableInO (fun x => encUnary (t2 x)) encIn encBits Tp Sp :=
      ht2.of_enc_eq fun _ => rfl
    exact (ComputableInO.bitsAppend' h1 h2).of_enc_eq fun x => by
      rw [encBits_apply, encUnary_apply, encUnary_apply, encUnary_apply, List.replicate_add]
  let e5 := max e4 (d5 + 1)
  refine ⟨e5, (hmap5.comp (hsum_t.prod hL4)).mono (40 ^ d5 + 128) (fun x => ?_) (fun x => ?_)⟩
  all_goals
    obtain ⟨b1, b2, hLx⟩ := htab x
    set Sx := ∑ i ∈ Finset.range (s x + 1), (n x).choose i
    set Bx := n x + t1 x + t2 x + 1
    let InitF : List Bool → List IntPair := fun bs =>
      [(if b1 bs && decide (bitWeight bs = t1 x) then 1 else 0, 0),
       (if b2 bs && decide (bitWeight bs = t2 x) then 1 else 0, 0)]
    have hInitF : ∀ bs, bs.length = n x → bitWeight bs ≤ s x →
        (InitF bs).length = 2 ∧ ∀ z ∈ InitF bs, z.1 + z.2 ≤ 1 := fun bs _ _ =>
      ⟨rfl, fun z hz => by
        simp only [InitF, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> split_ifs <;> omega⟩
    obtain ⟨hY1eq, hY1val⟩ := trimmedYates_correct true hInitF
    let MulF : List Bool → List IntPair := fun bs =>
      [(((yatesEval true InitF (n x) bs).getD 0 (0, 0)).1 *
        ((yatesEval true InitF (n x) bs).getD 1 (0, 0)).1, 0)]
    have hMulF : ∀ bs, bs.length = n x → bitWeight bs ≤ s x →
        (MulF bs).length = 1 ∧ ∀ z ∈ MulF bs, z.1 + z.2 ≤ 2 ^ (2 * n x) := by
      intro bs hbl hbw
      obtain ⟨hvlen, hvbd, _⟩ := hY1val bs hbl hbw
      refine ⟨rfl, fun z hz => ?_⟩
      simp only [MulF, List.mem_singleton] at hz; subst hz
      have hb0 := hvbd ((yatesEval true InitF (n x) bs).getD 0 (0, 0))
        (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
      have hb1 := hvbd ((yatesEval true InitF (n x) bs).getD 1 (0, 0))
        (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
      have hmul : ((yatesEval true InitF (n x) bs).getD 0 (0, 0)).1 *
          ((yatesEval true InitF (n x) bs).getD 1 (0, 0)).1 ≤ 2 ^ n x * 2 ^ n x :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [← pow_add, ← two_mul] at hmul; omega
    obtain ⟨hY2eq, hY2val⟩ := trimmedYates_correct false hMulF
    set Y4 := trimmedYates false (n x)
      ((trimmedYates true (n x) ((L x).map (exactSizeInitRow (t1 x) (t2 x)))).map
        exactSizeMulRow)
    have hL4eq : Y4 =
        (lexBounded (n x) (s x)).map fun bs => (bs, yatesEval false MulF (n x) bs) := by
      have h1 : (L x).map (exactSizeInitRow (t1 x) (t2 x)) =
          (lexBounded (n x) (s x)).map fun bs => (bs, InitF bs) := by rw [hLx, List.map_map]; rfl
      have h3 : ((lexBounded (n x) (s x)).map fun bs =>
          (bs, yatesEval true InitF (n x) bs)).map exactSizeMulRow =
          (lexBounded (n x) (s x)).map fun bs => (bs, MulF bs) := by rw [List.map_map]; rfl
      dsimp only [Y4]
      rw [h1, hY1eq, h3, hY2eq]
    have hlen4 : Y4.length = Sx := by
      rw [hL4eq, List.length_map, length_lexBounded]
    have hrow4 : ∀ r ∈ Y4,
        (encYatesRow r).length ≤ 20 * (n x + 1) + 12 := by
      intro r hr; rw [hL4eq, List.mem_map] at hr; obtain ⟨bs, hbs, rfl⟩ := hr
      obtain ⟨hbl, hbw⟩ := mem_lexBounded_iff.mp hbs
      obtain ⟨hvlen, hvbd, _⟩ := hY2val bs hbl hbw
      have hlt : ∀ z ∈ yatesEval false MulF (n x) bs, z.1 + z.2 < 2 ^ (3 * n x + 1) := by
        intro z hz; have := hvbd z hz
        have h2 : 2 ^ n x * 2 ^ (2 * n x) < 2 ^ (3 * n x + 1) := by
          rw [← pow_add, show n x + 2 * n x = 3 * n x by omega, pow_succ']
          have := Nat.one_le_two_pow (n := 3 * n x); omega
        omega
      have := length_encYatesRow_le (r := (bs, yatesEval false MulF (n x) bs)) hbl hvlen hlt
      omega
    have hmax4 := listMax_le hrow4
    have hlist4 : (encList encYatesRow Y4).length ≤ 65 * ((Sx + 1) * Bx ^ e5) := by
      have h1 := length_encList_le encYatesRow Y4 hrow4
      rw [hlen4] at h1
      have h2 : 2 * (20 * (n x + 1) + 12) + 1 ≤ 65 * Bx := by dsimp only [Bx]; omega
      have h3 : Bx ≤ Bx ^ e5 := Nat.le_self_pow (by omega) Bx
      calc _ ≤ Sx * (2 * (20 * (n x + 1) + 12) + 1) := h1
        _ ≤ (Sx + 1) * (65 * Bx) := Nat.mul_le_mul (Nat.le_succ _) h2
        _ = 65 * ((Sx + 1) * Bx) := by ring
        _ ≤ 65 * ((Sx + 1) * Bx ^ e5) := Nat.mul_le_mul_left 65 (Nat.mul_le_mul_left _ h3)
    have htu : (encUnary (t1 x + t2 x)).length = t1 x + t2 x := by
      rw [encUnary_apply, List.length_replicate]
    have hd5_term : (Sx + 1) * ((encUnary (t1 x + t2 x)).length +
        listMax (fun r => (encYatesRow r).length) Y4 + 1) ^ d5 ≤
        40 ^ d5 * ((Sx + 1) * Bx ^ e5) := by
      have h1 : (encUnary (t1 x + t2 x)).length + listMax (fun r => (encYatesRow r).length) Y4 + 1 ≤
          40 * Bx := by rw [htu]; dsimp only [Bx]; omega
      have h2 : _ ^ d5 ≤ 40 ^ d5 * Bx ^ e5 :=
        ((Nat.pow_le_pow_left h1 d5).trans_eq (Nat.mul_pow _ _ _)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
      calc _ ≤ (Sx + 1) * (40 ^ d5 * Bx ^ e5) := Nat.mul_le_mul_left _ h2
        _ = 40 ^ d5 * ((Sx + 1) * Bx ^ e5) := by ring
    have he4_le : (Sx + 1) * Bx ^ e4 ≤ (Sx + 1) * Bx ^ e5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    have htu_le : 2 * (t1 x + t2 x) + 1 ≤ 3 * ((Sx + 1) * Bx ^ e5) := by
      have h1 : 2 * (t1 x + t2 x) + 1 ≤ 3 * Bx := by dsimp only [Bx]; omega
      exact h1.trans (Nat.mul_le_mul_left 3 ((Nat.le_self_pow (by omega) Bx).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
    dsimp only [Function.comp_apply]
    rw [length_encPair, hlen4]
    set K := 40 ^ d5 + 128
    have hK3 : 3 ≤ K := (by decide : 3 ≤ 128).trans (Nat.le_add_left 128 _)
    have hK1 : 1 ≤ K := by omega
    have hKM : 69 + 40 ^ d5 ≤ K := by dsimp only [K]; omega
    have hM : 69 * ((Sx + 1) * Bx ^ e5) + 40 ^ d5 * ((Sx + 1) * Bx ^ e5) ≤
        K * ((Sx + 1) * Bx ^ e5) := by
      calc _ = (69 + 40 ^ d5) * ((Sx + 1) * Bx ^ e5) := by ring
        _ ≤ K * ((Sx + 1) * Bx ^ e5) := Nat.mul_le_mul_right _ hKM
    have hTp3 : Tp x + Tp x + Tp x ≤ K * Tp x :=
      (by ring : Tp x + Tp x + Tp x = 3 * Tp x).le.trans (Nat.mul_le_mul_right _ hK3)
    have hSp3 : Sp x + Sp x + Sp x ≤ K * Sp x :=
      (by ring : Sp x + Sp x + Sp x = 3 * Sp x).le.trans (Nat.mul_le_mul_right _ hK3)
    have hTl1 : Tl x ≤ K * Tl x := Nat.le_mul_of_pos_left _ hK1
    have hSl1 : Sl x ≤ K * Sl x := Nat.le_mul_of_pos_left _ hK1
    first
      | calc Tp x + Tp x + (Tp x + Tl x + (Sx + 1) * Bx ^ e4) +
            (2 * (encUnary (t1 x + t2 x)).length + 1 + (encList encYatesRow Y4).length +
              (Sx + 1) * ((encUnary (t1 x + t2 x)).length +
                listMax (fun r => (encYatesRow r).length) Y4 + 1) ^ d5)
            ≤ K * Tp x + K * Tl x + K * ((Sx + 1) * Bx ^ e5) := by rw [htu] at *; omega
          _ ≤ K * Tp x + K * Tl x + K * ((Sx + 1) * Bx ^ e5) + K := Nat.le_add_right _ _
          _ = K * (Tp x + Tl x + (Sx + 1) * Bx ^ e5 + 1) := by ring
      | calc Sp x + Sp x + (Sp x + Sl x + (Sx + 1) * Bx ^ e4) +
            (2 * (encUnary (t1 x + t2 x)).length + 1 + (encList encYatesRow Y4).length +
              (Sx + 1) * ((encUnary (t1 x + t2 x)).length +
                listMax (fun r => (encYatesRow r).length) Y4 + 1) ^ d5)
            ≤ K * Sp x + K * Sl x + K * ((Sx + 1) * Bx ^ e5) := by rw [htu] at *; omega
          _ ≤ K * Sp x + K * Sl x + K * ((Sx + 1) * Bx ^ e5) + K := Nat.le_add_right _ _
          _ = K * (Sp x + Sl x + (Sx + 1) * Bx ^ e5 + 1) := by ring

end Papers.arxiv_2607_27159
