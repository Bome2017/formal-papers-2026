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
public import Papers.arxiv_2607_27159.RadixAlign

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trimmed subset convolution theorem (`Theorem lem:construct`)

This module proves Björklund–Husfeldt–Kaski–Koivisto's trimmed subset convolution theorem
(`Theorem lem:construct`, `main.tex:207-209`) on deterministic multi-tape Turing machines:
given set families `F₁, F₂ ⊆ 2^{[n]}` consisting of sets of cardinality bounded by `a` and `b`
respectively, `F₁ ⊛ F₂` can be computed in time `O*(∑_{i ≤ a + b} C(n, i))`.

## Main definitions

* `Papers.arxiv_2607_27159.TrimmedConvInput`: input `(n, a, b, F₁, F₂)` for trimmed subset
  convolution.
* `Papers.arxiv_2607_27159.encTrimmedConvInput`: canonical framing encoding of
  `TrimmedConvInput`.
* `Papers.arxiv_2607_27159.ValidTrimmedConvInput`: validity predicate that `F₁` consists of
  length-`n` bitvectors of weight `≤ a` and `F₂` of length-`n` bitvectors of weight `≤ b`.
* `Papers.arxiv_2607_27159.trimmedConvAlg`: `O*(C(n, ≤ a + b))` multi-tape algorithm computing
  `F₁ ⊛ F₂`.

## Main results

* `Papers.arxiv_2607_27159.trimmedConvAlg_correct`: exact functional correctness and
  duplicate-freeness of `trimmedConvAlg`.
* `Papers.arxiv_2607_27159.computableInO_trimmedConvAlg`: multi-tape Turing-machine runtime
  bound.
* `Papers.arxiv_2607_27159.theorem_trimmed_subset_convolution`: complete statement of
  `Theorem lem:construct` (Björklund–Husfeldt–Kaski–Koivisto 2008).
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.BitString

/-! ### Input structure and encoding for `Theorem lem:construct` -/

/-- Input for trimmed subset convolution (`Theorem lem:construct`): universe size `n`,
cardinality bounds `a, b`, and two families `F1, F2` of subsets of `Fin n` represented as lists
of indicator bitvectors. -/
@[ext]
structure TrimmedConvInput where
  /-- Universe size `n`. -/
  n : ℕ
  /-- Cardinality upper bound `a` for sets in `F1`. -/
  a : ℕ
  /-- Cardinality upper bound `b` for sets in `F2`. -/
  b : ℕ
  /-- First set family `F1 ⊆ 2^{[n]}`. -/
  F1 : List (List Bool)
  /-- Second set family `F2 ⊆ 2^{[n]}`. -/
  F2 : List (List Bool)

/-- Canonical framing encoding of `TrimmedConvInput`. -/
def encTrimmedConvInput : TrimmedConvInput ↪ List Bool where
  toFun x := encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encList encBits) (encList encBits)) ((x.n, (x.a, x.b)), (x.F1, x.F2))
  inj' x y h := by
    have h1 := (encPair (encPair encUnary (encPair encUnary encUnary))
      (encPair (encList encBits) (encList encBits))).injective h
    rcases Prod.mk.inj h1 with ⟨hp, hf⟩
    rcases Prod.mk.inj hp with ⟨hn, hab⟩
    rcases Prod.mk.inj hab with ⟨ha, hb⟩
    rcases Prod.mk.inj hf with ⟨hF1, hF2⟩
    cases x; cases y; simp_all

/-- Validity predicate for `TrimmedConvInput`: every set in `F1` has size `≤ a`, and every set
in `F2` has size `≤ b`. -/
def ValidTrimmedConvInput (x : TrimmedConvInput) : Prop :=
  (∀ bs ∈ x.F1, bs.length = x.n ∧ bitWeight bs ≤ x.a) ∧
  (∀ bs ∈ x.F2, bs.length = x.n ∧ bitWeight bs ≤ x.b)

/-- Cross-module characterization of `ValidTrimmedConvInput`. -/
theorem validTrimmedConvInput_iff {x : TrimmedConvInput} :
    ValidTrimmedConvInput x ↔
      (∀ bs ∈ x.F1, bs.length = x.n ∧ bitWeight bs ≤ x.a) ∧
      (∀ bs ∈ x.F2, bs.length = x.n ∧ bitWeight bs ≤ x.b) := by rfl

/-! ### Ranked trimmed subset convolution algorithm -/

private def rankedInitRow (a b : ℕ) (r : TaggedKey) : YatesRow :=
  let w := bitWeight r.1
  let v1 := (List.range (a + 1)).map fun i => (if r.2.1 && decide (w = i) then 1 else 0, 0)
  let v2 := (List.range (b + 1)).map fun j => (if r.2.2 && decide (w = j) then 1 else 0, 0)
  (r.1, v1 ++ v2)

private def rankedCauchyRow (a b : ℕ) (r : YatesRow) : YatesRow :=
  let h := (List.range (a + b + 1)).map fun m =>
    let s := ((List.range (m + 1)).map fun i =>
      if decide (i ≤ a) && decide (m - i ≤ b) then
        (r.2.getD i (0, 0)).1 * (r.2.getD (a + 1 + (m - i)) (0, 0)).1
      else 0).sum
    (s, 0)
  (r.1, h)

private def rankedExtractPred (r : YatesRow) : Bool :=
  let z := r.2.getD (bitWeight r.1) (0, 0)
  !decide (z.1 = z.2)

/-- Guarded filter restricting a family list to valid length-`n`, weight-`≤ cap` bitvectors. -/
private def cleanFamily (n cap : ℕ) (F : List (List Bool)) : List (List Bool) :=
  F.filter fun bs => decide (bs.length = n) && decide (bitWeight bs ≤ cap)

/-- Complete `O*(C(n, ≤ a + b))` multi-tape Turing-machine algorithm for trimmed subset
convolution (`Theorem lem:construct`). -/
def trimmedConvAlg (x : TrimmedConvInput) : List (List Bool) :=
  let F1' := cleanFamily x.n x.a x.F1
  let F2' := cleanFamily x.n x.b x.F2
  let aligned := alignFamilies x.n (x.a + x.b) F1' F2'
  let L1 := aligned.map (rankedInitRow x.a x.b)
  let L2 := trimmedYates true x.n L1
  let L3 := L2.map (rankedCauchyRow x.a x.b)
  let L4 := trimmedYates false x.n L3
  (L4.filter rankedExtractPred).map Prod.fst

/-! ### Algebraic linearity of `subsetMobius` and correctness of `trimmedConvAlg` -/

private theorem subsetMobius_finset_sum {n : ℕ} {ι : Type*} (I : Finset ι)
    (g : ι → Finset (Fin n) → ℤ) (X : Finset (Fin n)) :
    subsetMobius (fun S => ∑ i ∈ I, g i S) X = ∑ i ∈ I, subsetMobius (g i) X := by
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hsub : X ⊆ (List.finRange n).toFinset := fun a _ =>
    List.mem_toFinset.mpr (List.mem_finRange a)
  rw [← yatesTransform_neg_one_apply hnodup _ hsub,
    yatesTransform_apply_of_subset (-1 : ℤ) hnodup _ hsub]
  have hterm : ∀ i ∈ I, subsetMobius (g i) X =
      ∑ T ∈ X.powerset, (-1 : ℤ) ^ (X \ T).card • g i T := fun i _ => by
    rw [← yatesTransform_neg_one_apply hnodup _ hsub,
      yatesTransform_apply_of_subset (-1 : ℤ) hnodup _ hsub]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [zsmul_eq_mul, Finset.mul_sum]

private theorem cleanFamily_eq_of_valid {n cap : ℕ} {F : List (List Bool)}
    (h : ∀ bs ∈ F, bs.length = n ∧ bitWeight bs ≤ cap) : cleanFamily n cap F = F := by
  rw [cleanFamily, List.filter_eq_self]
  intro bs hbs
  obtain ⟨h1, h2⟩ := h bs hbs
  simp [h1, h2]

private theorem getD_rankedInitRow_left {a b i : ℕ} (hi : i ≤ a) (r : TaggedKey) :
    (rankedInitRow a b r).2.getD i (0, 0) =
      (if r.2.1 && decide (bitWeight r.1 = i) then 1 else 0, 0) := by
  dsimp only [rankedInitRow]
  have hlen1 : ((List.range (a + 1)).map fun k =>
      (if r.2.1 && decide (bitWeight r.1 = k) then 1 else 0, 0)).length = a + 1 := by simp
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen1]; omega),
    List.getElem_append_left (by omega), List.getElem_map, List.getElem_range]

private theorem getD_rankedInitRow_right {a b j : ℕ} (hj : j ≤ b) (r : TaggedKey) :
    (rankedInitRow a b r).2.getD (a + 1 + j) (0, 0) =
      (if r.2.2 && decide (bitWeight r.1 = j) then 1 else 0, 0) := by
  dsimp only [rankedInitRow]
  have hlen1 : ((List.range (a + 1)).map fun k =>
      (if r.2.1 && decide (bitWeight r.1 = k) then 1 else 0, 0)).length = a + 1 := by simp
  have hlen2 : ((List.range (b + 1)).map fun k =>
      (if r.2.2 && decide (bitWeight r.1 = k) then 1 else 0, 0)).length = b + 1 := by simp
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen1, hlen2]; omega),
    List.getElem_append_right (by omega)]
  have hsub : a + 1 + j - ((List.range (a + 1)).map fun k =>
      (if r.2.1 && decide (bitWeight r.1 = k) then 1 else 0, 0)).length = j := by
    rw [hlen1]; omega
  rw [List.getElem_map, List.getElem_range, hsub]

/-- Functional correctness and duplicate-freeness of `trimmedConvAlg`. -/
theorem trimmedConvAlg_correct {x : TrimmedConvInput} (hx : ValidTrimmedConvInput x) :
    (trimmedConvAlg x).Nodup ∧
    (∀ bs ∈ trimmedConvAlg x, bs.length = x.n) ∧
    ∀ X : Finset (Fin x.n),
      bitsOfFinset X ∈ trimmedConvAlg x ↔
        X ∈ familyConv (toFamily x.n x.F1) (toFamily x.n x.F2) := by
  have h1 : ∀ bs ∈ x.F1, bs.length = x.n ∧ bitWeight bs ≤ x.a + x.b :=
    fun bs hbs => ⟨(hx.1 bs hbs).1, (hx.1 bs hbs).2.trans (Nat.le_add_right _ _)⟩
  have h2 : ∀ bs ∈ x.F2, bs.length = x.n ∧ bitWeight bs ≤ x.a + x.b :=
    fun bs hbs => ⟨(hx.2 bs hbs).1, (hx.2 bs hbs).2.trans (Nat.le_add_left _ _)⟩
  have hal : alignFamilies x.n (x.a + x.b) (cleanFamily x.n x.a x.F1) (cleanFamily x.n x.b x.F2) =
      (lexBounded x.n (x.a + x.b)).map fun bs =>
        (bs, (decide (bs ∈ x.F1), decide (bs ∈ x.F2))) := by
    rw [cleanFamily_eq_of_valid hx.1, cleanFamily_eq_of_valid hx.2]
    exact alignFamilies_eq h1 h2
  let InitF : List Bool → List IntPair := fun bs =>
    (rankedInitRow x.a x.b (bs, (decide (bs ∈ x.F1), decide (bs ∈ x.F2)))).2
  have hInitF : ∀ bs, bs.length = x.n → bitWeight bs ≤ x.a + x.b →
      (InitF bs).length = x.a + x.b + 2 ∧ ∀ z ∈ InitF bs, z.1 + z.2 ≤ 1 := by
    intro bs _ _
    refine ⟨by simp [InitF, rankedInitRow]; omega, fun z hz => ?_⟩
    simp only [InitF, rankedInitRow, List.mem_append, List.mem_map] at hz
    rcases hz with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> split_ifs <;> omega
  have hInitSnd : ∀ bs, bs.length = x.n → bitWeight bs ≤ x.a + x.b → ∀ z ∈ InitF bs, z.2 = 0 := by
    intro bs _ _ z hz
    simp only [InitF, rankedInitRow, List.mem_append, List.mem_map] at hz
    rcases hz with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  obtain ⟨hY1_eq, hY1_val⟩ := trimmedYates_correct true hInitF
  let CauchyF : List Bool → List IntPair := fun bs =>
    (rankedCauchyRow x.a x.b (bs, yatesEval true InitF x.n bs)).2
  have hCauchyF : ∀ bs, bs.length = x.n → bitWeight bs ≤ x.a + x.b →
      (CauchyF bs).length = x.a + x.b + 1 ∧
      ∀ z ∈ CauchyF bs, z.1 + z.2 ≤ (x.a + x.b + 1) * 2 ^ (2 * x.n) := by
    intro bs hlen hwt
    obtain ⟨hvlen, hvbd, _⟩ := hY1_val bs hlen hwt
    refine ⟨by simp [CauchyF, rankedCauchyRow], fun z hz => ?_⟩
    simp only [CauchyF, rankedCauchyRow, List.mem_map, List.mem_range] at hz
    obtain ⟨m, hm, rfl⟩ := hz
    simp only [add_zero]
    have hterm : ∀ i ∈ List.range (m + 1),
        (if decide (i ≤ x.a) && decide (m - i ≤ x.b) then
          ((yatesEval true InitF x.n bs).getD i (0, 0)).1 *
            ((yatesEval true InitF x.n bs).getD (x.a + 1 + (m - i)) (0, 0)).1
        else 0) ≤ 2 ^ (2 * x.n) := by
      intro i _
      split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have h0mem : (yatesEval true InitF x.n bs).getD i (0, 0) ∈
            yatesEval true InitF x.n bs := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        have h1mem : (yatesEval true InitF x.n bs).getD (x.a + 1 + (m - i)) (0, 0) ∈
            yatesEval true InitF x.n bs := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        have hb0 := hvbd _ h0mem
        have hb1 := hvbd _ h1mem
        have hmul : ((yatesEval true InitF x.n bs).getD i (0, 0)).1 *
            ((yatesEval true InitF x.n bs).getD (x.a + 1 + (m - i)) (0, 0)).1 ≤
            2 ^ x.n * 2 ^ x.n := Nat.mul_le_mul (by omega) (by omega)
        rwa [← pow_add, ← two_mul] at hmul
      · exact Nat.zero_le _
    have hsum_le : ∀ (L : List ℕ) (B : ℕ), (∀ v ∈ L, v ≤ B) → L.sum ≤ L.length * B := by
      intro L B hLB
      induction L with
      | nil => simp
      | cons a L ih =>
        simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        have ha := hLB a List.mem_cons_self
        have hL := ih fun v hv => hLB v (List.mem_cons_of_mem _ hv)
        omega
    have h1 := hsum_le _ (2 ^ (2 * x.n)) (fun v hv => by
      rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩; exact hterm i hi)
    simp only [List.length_map, List.length_range] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨hY2_eq, hY2_val⟩ := trimmedYates_correct false hCauchyF
  have halg_eq : trimmedConvAlg x =
      ((lexBounded x.n (x.a + x.b)).filter fun bs =>
        rankedExtractPred (bs, yatesEval false CauchyF x.n bs)) := by
    dsimp only [trimmedConvAlg]
    rw [hal]
    have hL1 : (((lexBounded x.n (x.a + x.b)).map fun bs =>
        (bs, (decide (bs ∈ x.F1), decide (bs ∈ x.F2)))).map (rankedInitRow x.a x.b)) =
        (lexBounded x.n (x.a + x.b)).map fun bs => (bs, InitF bs) := by
      rw [List.map_map]; rfl
    rw [hL1, hY1_eq]
    have hL3 : (((lexBounded x.n (x.a + x.b)).map fun bs =>
        (bs, yatesEval true InitF x.n bs)).map (rankedCauchyRow x.a x.b)) =
        (lexBounded x.n (x.a + x.b)).map fun bs => (bs, CauchyF bs) := by
      rw [List.map_map]; rfl
    rw [hL3, hY2_eq, List.filter_map, List.map_map]
    simp [Function.comp_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [halg_eq]; exact (nodup_lexBounded x.n (x.a + x.b)).filter _
  · intro bs hbs
    rw [halg_eq, List.mem_filter] at hbs
    exact (mem_lexBounded_iff.mp hbs.1).1
  · intro X
    rw [halg_eq, List.mem_filter, mem_lexBounded_iff]
    have hXlen := length_bitsOfFinset X
    have hXwt : bitWeight (bitsOfFinset X) = X.card := by
      rw [bitWeight_eq_card_setOfBits hXlen, setOfBits_bitsOfFinset]
    by_cases hXab : X.card ≤ x.a + x.b
    · simp only [hXlen, hXwt, hXab, and_self, true_and]
      let F1s := toFamily x.n x.F1
      let F2s := toFamily x.n x.F2
      let F1r (r : ℕ) : Finset (Finset (Fin x.n)) := F1s.filter fun A => A.card = r
      let F2r (r : ℕ) : Finset (Finset (Fin x.n)) := F2s.filter fun B => B.card = r
      let f1r (r : ℕ) : Finset (Fin x.n) → ℤ := fun A => if A ∈ F1r r then 1 else 0
      let f2r (r : ℕ) : Finset (Fin x.n) → ℤ := fun B => if B ∈ F2r r then 1 else 0
      have hf1_eq : ∀ r ≤ x.a, ∀ S : Finset (Fin x.n),
          (if S.card ≤ x.a + x.b then intPairToInt ((InitF (bitsOfFinset S)).getD r (0, 0))
            else 0) = f1r r S := by
        intro r hr S
        have hSc : bitWeight (bitsOfFinset S) = S.card := by
          rw [bitWeight_eq_card_setOfBits (length_bitsOfFinset S), setOfBits_bitsOfFinset]
        dsimp only [InitF]
        rw [getD_rankedInitRow_left hr, intPairToInt_eq, Nat.cast_zero, sub_zero, hSc]
        simp only [f1r, F1r, F1s, Finset.mem_filter,
          mem_toFamily_iff (fun bs hbs => (hx.1 bs hbs).1)]
        by_cases hS : bitsOfFinset S ∈ x.F1 ∧ S.card = r
        · simp [hS.1, hS.2]; omega
        · by_cases hs : S.card ≤ x.a + x.b
          · simp only [hs, ↓reduceIte, hS]
            have hbf : (decide (bitsOfFinset S ∈ x.F1) && decide (S.card = r)) = false := by
              by_cases hm : bitsOfFinset S ∈ x.F1
              · have hne : S.card ≠ r := fun he => hS ⟨hm, he⟩
                simp [hm, hne]
              · simp [hm]
            simp [hbf]
          · simp [hs, hS]
      have hf2_eq : ∀ r ≤ x.b, ∀ S : Finset (Fin x.n),
          (if S.card ≤ x.a + x.b then
            intPairToInt ((InitF (bitsOfFinset S)).getD (x.a + 1 + r) (0, 0))
            else 0) = f2r r S := by
        intro r hr S
        have hSc : bitWeight (bitsOfFinset S) = S.card := by
          rw [bitWeight_eq_card_setOfBits (length_bitsOfFinset S), setOfBits_bitsOfFinset]
        dsimp only [InitF]
        rw [getD_rankedInitRow_right hr, intPairToInt_eq, Nat.cast_zero, sub_zero, hSc]
        simp only [f2r, F2r, F2s, Finset.mem_filter,
          mem_toFamily_iff (fun bs hbs => (hx.2 bs hbs).1)]
        by_cases hS : bitsOfFinset S ∈ x.F2 ∧ S.card = r
        · simp [hS.1, hS.2]; omega
        · by_cases hs : S.card ≤ x.a + x.b
          · simp only [hs, ↓reduceIte, hS]
            have hbf : (decide (bitsOfFinset S ∈ x.F2) && decide (S.card = r)) = false := by
              by_cases hm : bitsOfFinset S ∈ x.F2
              · have hne : S.card ≠ r := fun he => hS ⟨hm, he⟩
                simp [hm, hne]
              · simp [hm]
            simp [hbf]
          · simp [hs, hS]
      have hcauchy_val : ∀ (m : ℕ) (hm : m ≤ x.a + x.b) (S : Finset (Fin x.n)),
          S.card ≤ x.a + x.b →
          intPairToInt ((CauchyF (bitsOfFinset S)).getD m (0, 0)) =
            ∑ i ∈ Finset.range (m + 1),
              if i ≤ x.a ∧ m - i ≤ x.b then
                subsetZeta (f1r i) S * subsetZeta (f2r (m - i)) S
              else 0 := by
        intro m hm S hS
        have hbl := length_bitsOfFinset S
        have hbw : bitWeight (bitsOfFinset S) ≤ x.a + x.b := by
          rw [bitWeight_eq_card_setOfBits hbl, setOfBits_bitsOfFinset]; exact hS
        obtain ⟨hvlen, _, hval⟩ := hY1_val (bitsOfFinset S) hbl hbw
        dsimp only [CauchyF, rankedCauchyRow]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
          intPairToInt_eq, Nat.cast_zero, sub_zero]
        dsimp only [Prod.fst]
        rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hc : i ≤ x.a ∧ m - i ≤ x.b
        · simp only [hc, decide_true, Bool.and_self, and_self, ↓reduceIte, Nat.cast_mul]
          have hi_val := hval i (by omega)
          have hj_val := hval (x.a + 1 + (m - i)) (by omega)
          simp only [↓reduceIte, setOfBits_bitsOfFinset] at hi_val hj_val
          have hs_i := yatesEval_true_snd_zero hInitSnd x.n le_rfl (bitsOfFinset S) hbl hbw
            ((yatesEval true InitF x.n (bitsOfFinset S)).getD i (0, 0))
            (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
          have hs_j := yatesEval_true_snd_zero hInitSnd x.n le_rfl (bitsOfFinset S) hbl hbw
            ((yatesEval true InitF x.n (bitsOfFinset S)).getD (x.a + 1 + (m - i)) (0, 0))
            (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
          have hi' : (((yatesEval true InitF x.n (bitsOfFinset S)).getD i (0, 0)).1 : ℤ) =
              subsetZeta (f1r i) S := by
            have : intPairToInt ((yatesEval true InitF x.n (bitsOfFinset S)).getD i (0, 0)) =
                (((yatesEval true InitF x.n (bitsOfFinset S)).getD i (0, 0)).1 : ℤ) := by
              rw [intPairToInt_eq, hs_i]; simp
            rw [← this, hi_val]; congr 1; funext T; exact hf1_eq i hc.1 T
          have hj' : (((yatesEval true InitF x.n (bitsOfFinset S)).getD
              (x.a + 1 + (m - i)) (0, 0)).1 : ℤ) = subsetZeta (f2r (m - i)) S := by
            have : intPairToInt ((yatesEval true InitF x.n (bitsOfFinset S)).getD
                (x.a + 1 + (m - i)) (0, 0)) =
                (((yatesEval true InitF x.n (bitsOfFinset S)).getD
                  (x.a + 1 + (m - i)) (0, 0)).1 : ℤ) := by
              rw [intPairToInt_eq, hs_j]; simp
            rw [← this, hj_val]; congr 1; funext T; exact hf2_eq (m - i) hc.2 T
          rw [hi', hj']
        · have hbf : (decide (i ≤ x.a) && decide (m - i ≤ x.b)) = false := by
            by_cases hia : i ≤ x.a
            · have hnb : ¬ m - i ≤ x.b := fun hb => hc ⟨hia, hb⟩
              simp [hia, hnb]
            · simp [hia]
          rw [hbf]; split_ifs <;> simp_all
      obtain ⟨_, _, hY2_j⟩ := hY2_val (bitsOfFinset X) hXlen (by rw [hXwt]; exact hXab)
      have hmob := hY2_j X.card (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, setOfBits_bitsOfFinset] at hmob
      have hmob_eq : intPairToInt ((yatesEval false CauchyF x.n (bitsOfFinset X)).getD X.card
          (0, 0)) =
          ∑ i ∈ Finset.range (X.card + 1),
            if i ≤ x.a ∧ X.card - i ≤ x.b then
              subsetConvolution (f1r i) (f2r (X.card - i)) X
            else 0 := by
        rw [hmob]
        have hcongr : subsetMobius
            (fun S => if S.card ≤ x.a + x.b then
              intPairToInt ((CauchyF (bitsOfFinset S)).getD X.card (0, 0)) else 0) X =
            subsetMobius
              (fun S => ∑ i ∈ Finset.range (X.card + 1),
                if i ≤ x.a ∧ X.card - i ≤ x.b then
                  subsetZeta (f1r i) S * subsetZeta (f2r (X.card - i)) S
                else 0) X := by
          refine subsetMobius_congr fun T hT => ?_
          have hTcard : T.card ≤ x.a + x.b := (Finset.card_le_card hT).trans hXab
          simp only [hTcard, ↓reduceIte]
          exact hcauchy_val X.card hXab T hTcard
        rw [hcongr, subsetMobius_finset_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ X.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hc : i ≤ x.a ∧ X.card - i ≤ x.b
        · simp only [hc, and_self, ↓reduceIte]
          rw [← coveringProduct_eq_subsetMobius]
          exact coveringProduct_eq_subsetConvolution
            (fun A hA => by
              dsimp [f1r, F1r] at hA
              split_ifs at hA with h
              · exact (Finset.mem_filter.mp h).2
              · exact absurd rfl hA)
            (fun B hB => by
              dsimp [f2r, F2r] at hB
              split_ifs at hB with h
              · exact (Finset.mem_filter.mp h).2
              · exact absurd rfl hB)
            (by omega)
        · simp only [hc, ↓reduceIte]
          have hzero : subsetMobius (fun _ : Finset (Fin x.n) => (0 : ℤ)) X = 0 := by
            rw [← yatesTransform_neg_one_apply (List.nodup_finRange x.n) _ (fun a _ =>
              List.mem_toFinset.mpr (List.mem_finRange a)),
              yatesTransform_apply_of_subset (-1 : ℤ) (List.nodup_finRange x.n) _ (fun a _ =>
              List.mem_toFinset.mpr (List.mem_finRange a))]
            simp
          exact hzero
      have hnonneg : ∀ i ∈ Finset.range (X.card + 1),
          (0 : ℤ) ≤ if i ≤ x.a ∧ X.card - i ≤ x.b then
            subsetConvolution (f1r i) (f2r (X.card - i)) X else 0 := by
        intro i _
        split_ifs
        · rw [subsetConvolution]
          refine Finset.sum_nonneg fun A _ => ?_
          dsimp [f1r, f2r]; split_ifs <;> norm_num
        · exact le_rfl
      simp only [rankedExtractPred, hXwt, Bool.not_eq_true', decide_eq_false_iff_not, ← ne_eq]
      have hne_iff : ((yatesEval false CauchyF x.n (bitsOfFinset X)).getD X.card (0, 0)).1 ≠
          ((yatesEval false CauchyF x.n (bitsOfFinset X)).getD X.card (0, 0)).2 ↔
          intPairToInt ((yatesEval false CauchyF x.n (bitsOfFinset X)).getD X.card (0, 0)) ≠ 0 := by
        simp [intPairToInt_eq, sub_eq_zero]
      rw [hne_iff, hmob_eq, mem_familyConv_iff]
      constructor
      · intro hne
        have hpos : (0 : ℤ) < ∑ i ∈ Finset.range (X.card + 1),
            if i ≤ x.a ∧ X.card - i ≤ x.b then
              subsetConvolution (f1r i) (f2r (X.card - i)) X else 0 :=
          lt_of_le_of_ne (Finset.sum_nonneg hnonneg) hne.symm
        have hex : ∃ i ∈ Finset.range (X.card + 1),
            (0 : ℤ) < if i ≤ x.a ∧ X.card - i ≤ x.b then
              subsetConvolution (f1r i) (f2r (X.card - i)) X else 0 := by
          by_contra hall
          push Not at hall
          have := Finset.sum_nonpos hall
          omega
        obtain ⟨i, hi, hipos⟩ := hex
        split_ifs at hipos with hc
        · have hconv := (subsetConvolution_indicator_ne_zero_iff (F1r i) (F2r (X.card - i)) X).mp
            (ne_of_gt hipos)
          rw [mem_familyConv_iff] at hconv
          obtain ⟨A, hA, B, hB, hdisj, hAB⟩ := hconv
          exact ⟨A, (Finset.mem_filter.mp hA).1, B, (Finset.mem_filter.mp hB).1, hdisj, hAB⟩
        · omega
      · rintro ⟨A, hA, B, hB, hdisj, rfl⟩
        have hAa : A.card ≤ x.a := by
          have hmem := (mem_toFamily_iff (fun bs hbs => (hx.1 bs hbs).1)).mp hA
          have hwt := (hx.1 _ hmem).2
          rwa [bitWeight_eq_card_setOfBits (length_bitsOfFinset A), setOfBits_bitsOfFinset] at hwt
        have hBb : B.card ≤ x.b := by
          have hmem := (mem_toFamily_iff (fun bs hbs => (hx.2 bs hbs).1)).mp hB
          have hwt := (hx.2 _ hmem).2
          rwa [bitWeight_eq_card_setOfBits (length_bitsOfFinset B), setOfBits_bitsOfFinset] at hwt
        have hcard_u : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
        have hmem_i : A.card ∈ Finset.range ((A ∪ B).card + 1) :=
          Finset.mem_range.mpr (by omega)
        have hsub : (A ∪ B).card - A.card = B.card := by omega
        have hterm_ne :
            subsetConvolution (f1r A.card) (f2r ((A ∪ B).card - A.card)) (A ∪ B) ≠ 0 := by
          rw [hsub, subsetConvolution_indicator_ne_zero_iff, mem_familyConv_iff]
          exact ⟨A, Finset.mem_filter.mpr ⟨hA, rfl⟩, B, Finset.mem_filter.mpr ⟨hB, rfl⟩, hdisj, rfl⟩
        have hterm_ge : (0 : ℤ) ≤
            subsetConvolution (f1r A.card) (f2r ((A ∪ B).card - A.card)) (A ∪ B) := by
          rw [subsetConvolution]
          refine Finset.sum_nonneg fun T _ => ?_
          dsimp [f1r, f2r]; split_ifs <;> norm_num
        have hcond : A.card ≤ x.a ∧ (A ∪ B).card - A.card ≤ x.b := ⟨hAa, by omega⟩
        have hterm_pos : (0 : ℤ) <
            if A.card ≤ x.a ∧ (A ∪ B).card - A.card ≤ x.b then
              subsetConvolution (f1r A.card) (f2r ((A ∪ B).card - A.card)) (A ∪ B)
            else 0 := by
          split_ifs
          exact lt_of_le_of_ne hterm_ge hterm_ne.symm
        have hle := Finset.single_le_sum hnonneg hmem_i
        omega
    · simp only [hXlen, hXwt, hXab, and_false, false_and, false_iff]
      rw [mem_familyConv_iff]
      rintro ⟨A, hA, B, hB, hdisj, rfl⟩
      have hAa : A.card ≤ x.a := by
        have hmem := (mem_toFamily_iff (fun bs hbs => (hx.1 bs hbs).1)).mp hA
        have hwt := (hx.1 _ hmem).2
        rwa [bitWeight_eq_card_setOfBits (length_bitsOfFinset A), setOfBits_bitsOfFinset] at hwt
      have hBb : B.card ≤ x.b := by
        have hmem := (mem_toFamily_iff (fun bs hbs => (hx.2 bs hbs).1)).mp hB
        have hwt := (hx.2 _ hmem).2
        rwa [bitWeight_eq_card_setOfBits (length_bitsOfFinset B), setOfBits_bitsOfFinset] at hwt
      have := Finset.card_union_of_disjoint hdisj
      omega

/-! ### Multi-tape Turing-machine complexity of `trimmedConvAlg` and `Theorem lem:construct` -/

private theorem poly_le_unary {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) encIn encBool := by
  have heq : (fun x => decide (f x ≤ g x)) = fun x => !(decide (g x < f x)) := by
    funext x
    by_cases h : f x ≤ g x
    · have h' : ¬ g x < f x := by omega
      simp [h, h']
    · have h' : g x < f x := by omega
      simp [h, h']
  rw [heq]
  exact polyBoolNot (binary_lt' (unary_to_binary.comp hg) (unary_to_binary.comp hf))

private theorem computableInPolyTime_rankedInitRow :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × TaggedKey => rankedInitRow q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encTaggedKey) encYatesRow := by
  let encQ := encPair (encPair encUnary encUnary) encTaggedKey
  have ha : ComputableInPolyTime (fun q : (ℕ × ℕ) × TaggedKey => q.1.1) encQ encUnary :=
    (fst encUnary encUnary).comp (fst _ _)
  have hb : ComputableInPolyTime (fun q : (ℕ × ℕ) × TaggedKey => q.1.2) encQ encUnary :=
    (snd encUnary encUnary).comp (fst _ _)
  have hbs : ComputableInPolyTime (fun q : (ℕ × ℕ) × TaggedKey => q.2.1) encQ encBits :=
    (fst encBits (encPair encBool encBool)).comp (snd _ _)
  have hb1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × TaggedKey => q.2.2.1) encQ encBool :=
    (fst encBool encBool).comp ((snd encBits (encPair encBool encBool)).comp (snd _ _))
  have hb2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × TaggedKey => q.2.2.2) encQ encBool :=
    (snd encBool encBool).comp ((snd encBits (encPair encBool encBool)).comp (snd _ _))
  have hw : ComputableInPolyTime (fun q : (ℕ × ℕ) × TaggedKey => bitWeight q.2.1) encQ encUnary :=
    computableInPolyTime_bitWeight.comp hbs
  have hcell : ComputableInPolyTime
      (fun p : (Bool × ℕ) × ℕ => (if p.1.1 && decide (p.1.2 = p.2) then (1 : ℕ) else 0, (0 : ℕ)))
      (encPair (encPair encBool encUnary) encUnary) encIntPair := by
    have heq : ComputableInPolyTime (fun p : (Bool × ℕ) × ℕ => decide (p.1.2 = p.2))
        (encPair (encPair encBool encUnary) encUnary) encBool :=
      (ComputableInDegree.eq encUnary).computableInPolyTime.comp
        (((snd encBool encUnary).comp (fst _ _)).prod (snd _ _))
    have hfl : ComputableInPolyTime (fun p : (Bool × ℕ) × ℕ => p.1.1)
        (encPair (encPair encBool encUnary) encUnary) encBool :=
      (fst encBool encUnary).comp (fst _ _)
    exact ((polyBoolAnd hfl heq).ite (const 1) (const 0)).prod (const 0)
  have hv1 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × TaggedKey =>
        (List.range (q.1.1 + 1)).map fun i =>
          (if q.2.2.1 && decide (bitWeight q.2.1 = i) then (1 : ℕ) else 0, (0 : ℕ)))
      encQ (encList encIntPair) :=
    mapWith hcell (hb1.prod hw) (unary_range' (unary_succ.comp ha))
  have hv2 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × TaggedKey =>
        (List.range (q.1.2 + 1)).map fun j =>
          (if q.2.2.2 && decide (bitWeight q.2.1 = j) then (1 : ℕ) else 0, (0 : ℕ)))
      encQ (encList encIntPair) :=
    mapWith hcell (hb2.prod hw) (unary_range' (unary_succ.comp hb))
  exact hbs.prod ((ComputableInPolyTime.listAppend encIntPair).comp (hv1.prod hv2))

private theorem computableInPolyTime_rankedCauchyRow :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × YatesRow => rankedCauchyRow q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encYatesRow) encYatesRow := by
  let encQ := encPair (encPair encUnary encUnary) encYatesRow
  let encQM := encPair encQ encUnary
  let encQMI := encPair encQM encUnary
  have hterm : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × YatesRow) × ℕ) × ℕ =>
        if decide (p.2 ≤ p.1.1.1.1) && decide (p.1.2 - p.2 ≤ p.1.1.1.2) then
          (p.1.1.2.2.getD p.2 (0, 0)).1 *
            (p.1.1.2.2.getD (p.1.1.1.1 + 1 + (p.1.2 - p.2)) (0, 0)).1
        else 0)
      encQMI encNat := by
    have ha : ComputableInPolyTime (fun p : (((ℕ × ℕ) × YatesRow) × ℕ) × ℕ => p.1.1.1.1)
        encQMI encUnary := by fun_prop
    have hb : ComputableInPolyTime (fun p : (((ℕ × ℕ) × YatesRow) × ℕ) × ℕ => p.1.1.1.2)
        encQMI encUnary := by fun_prop
    have hm : ComputableInPolyTime (fun p : (((ℕ × ℕ) × YatesRow) × ℕ) × ℕ => p.1.2)
        encQMI encUnary := by fun_prop
    have hi : ComputableInPolyTime (fun p : (((ℕ × ℕ) × YatesRow) × ℕ) × ℕ => p.2)
        encQMI encUnary := by fun_prop
    have hv : ComputableInPolyTime (fun p : (((ℕ × ℕ) × YatesRow) × ℕ) × ℕ => p.1.1.2.2)
        encQMI (encList encIntPair) := by fun_prop
    have hmi : ComputableInPolyTime (fun p : (((ℕ × ℕ) × YatesRow) × ℕ) × ℕ => p.1.2 - p.2)
        encQMI encUnary := unary_sub' hm hi
    have hcond : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × YatesRow) × ℕ) × ℕ =>
          decide (p.2 ≤ p.1.1.1.1) && decide (p.1.2 - p.2 ≤ p.1.1.1.2))
        encQMI encBool :=
      polyBoolAnd (poly_le_unary hi ha) (poly_le_unary hmi hb)
    have hidx2 : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × YatesRow) × ℕ) × ℕ => p.1.1.1.1 + 1 + (p.1.2 - p.2))
        encQMI encUnary := unary_add' (unary_succ.comp ha) hmi
    have hg1 : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × YatesRow) × ℕ) × ℕ => (p.1.1.2.2.getD p.2 (0, 0)).1)
        encQMI encNat :=
      (fst encNat encNat).comp (listGetDWithInput hv hi (0, 0))
    have hg2 : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × YatesRow) × ℕ) × ℕ =>
          (p.1.1.2.2.getD (p.1.1.1.1 + 1 + (p.1.2 - p.2)) (0, 0)).1)
        encQMI encNat :=
      (fst encNat encNat).comp (listGetDWithInput hv hidx2 (0, 0))
    exact hcond.ite (binary_mul.comp (hg1.prod hg2)) (const 0)
  have hcell : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × YatesRow) × ℕ =>
        (((List.range (p.2 + 1)).map fun i =>
          if decide (i ≤ p.1.1.1) && decide (p.2 - i ≤ p.1.1.2) then
            (p.1.2.2.getD i (0, 0)).1 *
              (p.1.2.2.getD (p.1.1.1 + 1 + (p.2 - i)) (0, 0)).1
          else 0).sum, (0 : ℕ)))
      encQM encIntPair := by
    have hlist : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × YatesRow) × ℕ =>
          (List.range (p.2 + 1)).map fun i =>
            if decide (i ≤ p.1.1.1) && decide (p.2 - i ≤ p.1.1.2) then
              (p.1.2.2.getD i (0, 0)).1 *
                (p.1.2.2.getD (p.1.1.1 + 1 + (p.2 - i)) (0, 0)).1
            else 0)
        encQM (encList encNat) :=
      mapWith hterm ComputableInPolyTime.id' (unary_range' (unary_succ.comp (snd encQ encUnary)))
    exact (binary_sum.comp hlist).prod (const 0)
  have hbs : ComputableInPolyTime (fun q : (ℕ × ℕ) × YatesRow => q.2.1) encQ encBits :=
    (fst encBits (encList encIntPair)).comp (snd _ _)
  have hab1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × YatesRow => q.1.1 + q.1.2 + 1)
      encQ encUnary :=
    unary_succ.comp (unary_add' ((fst encUnary encUnary).comp (fst _ _))
      ((snd encUnary encUnary).comp (fst _ _)))
  exact hbs.prod (mapWith hcell ComputableInPolyTime.id' (unary_range' hab1))

private theorem computableInPolyTime_rankedExtract :
    ComputableInPolyTime
      (fun q : Unit × YatesRow => if rankedExtractPred q.2 then [q.2.1] else [])
      (encPair encUnit encYatesRow) (encList encBits) := by
  let encQ := encPair encUnit encYatesRow
  have hbs : ComputableInPolyTime (fun q : Unit × YatesRow => q.2.1) encQ encBits :=
    (fst encBits (encList encIntPair)).comp (snd _ _)
  have hv : ComputableInPolyTime (fun q : Unit × YatesRow => q.2.2) encQ (encList encIntPair) :=
    (snd encBits (encList encIntPair)).comp (snd _ _)
  have hz : ComputableInPolyTime
      (fun q : Unit × YatesRow => q.2.2.getD (bitWeight q.2.1) (0, 0)) encQ encIntPair :=
    listGetDWithInput hv (computableInPolyTime_bitWeight.comp hbs) (0, 0)
  have hpred : ComputableInPolyTime (fun q : Unit × YatesRow => rankedExtractPred q.2)
      encQ encBool :=
    polyBoolNot ((ComputableInDegree.eq encNat).computableInPolyTime.comp
      (((fst encNat encNat).comp hz).prod ((snd encNat encNat).comp hz)))
  exact hpred.ite (hbs.cons' (const [])) (const [])

private theorem filter_map_fst_eq_flatMap (L : List YatesRow) :
    (L.filter rankedExtractPred).map Prod.fst =
      L.flatMap fun r => if rankedExtractPred r then [r.1] else [] := by
  induction L with
  | nil => rfl
  | cons r xs ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    cases rankedExtractPred r <;> simp [ih]

private theorem encTrimmedConvInput_apply (x : TrimmedConvInput) :
    encTrimmedConvInput x =
      encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair (encList encBits) (encList encBits)) ((x.n, (x.a, x.b)), (x.F1, x.F2)) := rfl

private def convS (x : TrimmedConvInput) : ℕ :=
  (∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i) + x.F1.length + x.F2.length + 1

private def convW (x : TrimmedConvInput) : ℕ :=
  x.n + x.a + x.b + listMax List.length x.F1 + listMax List.length x.F2 + 1

private theorem length_encTrimmedConvInput_le (x : TrimmedConvInput) :
    (encTrimmedConvInput x).length ≤ 30 * (convS x * convW x) := by
  have hS1 : 1 ≤ convS x := by dsimp [convS]; omega
  have hW1 : 1 ≤ convW x := by dsimp [convW]; omega
  have hSW1 : 1 ≤ convS x * convW x := Nat.mul_pos hS1 hW1
  have hF1e : (encList encBits x.F1).length ≤ 3 * (convS x * convW x) := by
    have h1 := length_encList_le encBits x.F1 (b := listMax List.length x.F1)
      fun bs hbs => le_listMax (f := List.length) hbs
    calc _ ≤ convS x * (3 * convW x) := h1.trans (Nat.mul_le_mul (by dsimp [convS]; omega)
          (by dsimp [convW]; omega))
      _ = 3 * (convS x * convW x) := by ring
  have hF2e : (encList encBits x.F2).length ≤ 3 * (convS x * convW x) := by
    have h1 := length_encList_le encBits x.F2 (b := listMax List.length x.F2)
      fun bs hbs => le_listMax (f := List.length) hbs
    calc _ ≤ convS x * (3 * convW x) := h1.trans (Nat.mul_le_mul (by dsimp [convS]; omega)
          (by dsimp [convW]; omega))
      _ = 3 * (convS x * convW x) := by ring
  have hp1 : (encPair encUnary (encPair encUnary encUnary) (x.n, (x.a, x.b))).length ≤
      5 * convW x := by
    rw [length_encPair, length_encPair]
    dsimp only [Prod.fst, Prod.snd]
    rw [encUnary_apply, encUnary_apply, encUnary_apply,
      List.length_replicate, List.length_replicate, List.length_replicate]
    dsimp [convW]; omega
  have hp2 : (encPair (encList encBits) (encList encBits) (x.F1, x.F2)).length ≤
      10 * (convS x * convW x) := by
    rw [length_encPair]; dsimp only [Prod.fst, Prod.snd]; omega
  have hW_SW : convW x ≤ convS x * convW x := Nat.le_mul_of_pos_left _ hS1
  rw [encTrimmedConvInput_apply, length_encPair]
  dsimp only [Prod.fst, Prod.snd]
  omega

private theorem alignFamilies_clean_uncond (x : TrimmedConvInput) :
    alignFamilies x.n (x.a + x.b) (cleanFamily x.n x.a x.F1) (cleanFamily x.n x.b x.F2) =
      (lexBounded x.n (x.a + x.b)).map fun bs =>
        (bs, (decide (bs ∈ cleanFamily x.n x.a x.F1),
          decide (bs ∈ cleanFamily x.n x.b x.F2))) := by
  refine alignFamilies_eq (fun bs hbs => ?_) (fun bs hbs => ?_)
  · have h := (List.mem_filter.mp hbs).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.trans (Nat.le_add_right _ _)⟩
  · have h := (List.mem_filter.mp hbs).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.trans (Nat.le_add_left _ _)⟩

private def convInitF (x : TrimmedConvInput) (bs : List Bool) : List IntPair :=
  (rankedInitRow x.a x.b (bs, (decide (bs ∈ cleanFamily x.n x.a x.F1),
    decide (bs ∈ cleanFamily x.n x.b x.F2)))).2

private theorem convInitF_spec (x : TrimmedConvInput) (bs : List Bool)
    (_ : bs.length = x.n) (_ : bitWeight bs ≤ x.a + x.b) :
    (convInitF x bs).length = x.a + x.b + 2 ∧ ∀ z ∈ convInitF x bs, z.1 + z.2 ≤ 1 := by
  refine ⟨by simp [convInitF, rankedInitRow]; omega, fun z hz => ?_⟩
  simp only [convInitF, rankedInitRow, List.mem_append, List.mem_map] at hz
  rcases hz with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> split_ifs <;> omega

private theorem computableInO_conv_projs :
    ComputableInO (fun x : TrimmedConvInput => x.n) encTrimmedConvInput encUnary
      (fun x => (encTrimmedConvInput x).length) (fun x => (encTrimmedConvInput x).length) ∧
    ComputableInO (fun x : TrimmedConvInput => (x.a, x.b)) encTrimmedConvInput
      (encPair encUnary encUnary)
      (fun x => (encTrimmedConvInput x).length) (fun x => (encTrimmedConvInput x).length) ∧
    ComputableInO (fun x : TrimmedConvInput => x.a) encTrimmedConvInput encUnary
      (fun x => (encTrimmedConvInput x).length) (fun x => (encTrimmedConvInput x).length) ∧
    ComputableInO (fun x : TrimmedConvInput => x.b) encTrimmedConvInput encUnary
      (fun x => (encTrimmedConvInput x).length) (fun x => (encTrimmedConvInput x).length) ∧
    ComputableInO (fun x : TrimmedConvInput => x.F1) encTrimmedConvInput (encList encBits)
      (fun x => (encTrimmedConvInput x).length) (fun x => (encTrimmedConvInput x).length) ∧
    ComputableInO (fun x : TrimmedConvInput => x.F2) encTrimmedConvInput (encList encBits)
      (fun x => (encTrimmedConvInput x).length) (fun x => (encTrimmedConvInput x).length) := by
  let encUnp := encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encList encBits) (encList encBits))
  have hunp : ComputableInO
      (fun x : TrimmedConvInput => ((x.n, (x.a, x.b)), (x.F1, x.F2)))
      encTrimmedConvInput encUnp
      (fun x => (encTrimmedConvInput x).length) (fun x => (encTrimmedConvInput x).length) :=
    (ComputableInO.id' (encMid := encTrimmedConvInput)).of_enc_eq fun _ => rfl
  have hp1_le : ∀ x : TrimmedConvInput,
      (encPair encUnary (encPair encUnary encUnary) (x.n, (x.a, x.b))).length ≤
        (encTrimmedConvInput x).length := fun x => by
    have h := length_encPair (enc₁ := encPair encUnary (encPair encUnary encUnary))
      (enc₂ := encPair (encList encBits) (encList encBits)) ((x.n, (x.a, x.b)), (x.F1, x.F2))
    rw [encTrimmedConvInput_apply, h]; dsimp only [Prod.fst, Prod.snd]; omega
  have hp2_le : ∀ x : TrimmedConvInput,
      (encPair (encList encBits) (encList encBits) (x.F1, x.F2)).length ≤
        (encTrimmedConvInput x).length := fun x => by
    have h := length_encPair (enc₁ := encPair encUnary (encPair encUnary encUnary))
      (enc₂ := encPair (encList encBits) (encList encBits)) ((x.n, (x.a, x.b)), (x.F1, x.F2))
    rw [encTrimmedConvInput_apply, h]; dsimp only [Prod.fst, Prod.snd]; omega
  have hpab_le : ∀ x : TrimmedConvInput,
      (encPair encUnary encUnary (x.a, x.b)).length ≤ (encTrimmedConvInput x).length := fun x => by
    have h := hp1_le x; rw [length_encPair] at h; dsimp only [Prod.fst, Prod.snd] at h; omega
  have hlen_unp : ∀ x : TrimmedConvInput,
      (encUnp ((x.n, (x.a, x.b)), (x.F1, x.F2))).length = (encTrimmedConvInput x).length :=
    fun _ => rfl
  have hproj : ∀ {β : Type} {encB : β ↪ List Bool} {f : TrimmedConvInput → β}
      {g : ((ℕ × (ℕ × ℕ)) × (List (List Bool) × List (List Bool))) → β}
      (hf : ∀ x, f x = g ((x.n, (x.a, x.b)), (x.F1, x.F2)))
      (hg : ComputableInO g encUnp encB
        (fun p => (encUnp p).length) (fun p => (encUnp p).length)),
      ComputableInO f encTrimmedConvInput encB
        (fun x => (encTrimmedConvInput x).length) (fun x => (encTrimmedConvInput x).length) := by
    intro β encB f g hf hg
    refine ((hg.comp hunp).of_enc_eq fun x => by rw [hf x]; rfl).mono 4
      (fun x => by rw [hlen_unp x]; omega)
      (fun x => by rw [hlen_unp x]; omega)
  have hlin : ∀ {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
      {f : TrimmedConvInput → β} {g : β → γ}
      (hbl : ∀ x, (encB (f x)).length ≤ (encTrimmedConvInput x).length)
      (hf : ComputableInO f encTrimmedConvInput encB
        (fun x => (encTrimmedConvInput x).length) (fun x => (encTrimmedConvInput x).length))
      (hg : ComputableInO g encB encC (fun b => (encB b).length) (fun b => (encB b).length)),
      ComputableInO (fun x => g (f x)) encTrimmedConvInput encC
        (fun x => (encTrimmedConvInput x).length) (fun x => (encTrimmedConvInput x).length) :=
    fun hbl hf hg => (hg.comp hf).mono 4
      (fun x => by have := hbl x; omega) (fun x => by have := hbl x; omega)
  have h1' := hproj (fun _ => rfl) (ComputableInO.fst _ _)
  have h2' := hproj (fun _ => rfl) (ComputableInO.snd _ _)
  have hn := hlin hp1_le h1' (ComputableInO.fst encUnary (encPair encUnary encUnary))
  have hab := hlin hp1_le h1' (ComputableInO.snd encUnary (encPair encUnary encUnary))
  have ha := hlin hpab_le hab (ComputableInO.fst encUnary encUnary)
  have hb := hlin hpab_le hab (ComputableInO.snd encUnary encUnary)
  have hF1 := hlin hp2_le h2' (ComputableInO.fst (encList encBits) (encList encBits))
  have hF2 := hlin hp2_le h2' (ComputableInO.snd (encList encBits) (encList encBits))
  exact ⟨hn, hab, ha, hb, hF1, hF2⟩

private theorem conv_mono_close {a b c d K M : ℕ} (h : a ≤ b * M + c * M + d)
    (hb : b + c ≤ K) (hd : d ≤ K) : a ≤ K * (M + 1) := by
  have h1 : (b + c) * M ≤ K * M := Nat.mul_le_mul_right M hb
  have h2 : (b + c) * M = b * M + c * M := Nat.add_mul b c M
  have h3 : K * (M + 1) = K * M + K := by ring
  omega

private theorem computableInO_conv_nb :
    ∃ cu eu,
      (∀ m, ((encNat m).length + 1) ^ 2 + (encNat m).length ≤ cu * (m + 1) ^ eu) ∧
      ComputableInO (fun x : TrimmedConvInput => x.n) encTrimmedConvInput encNat
        (fun x => convS x * (convW x) ^ (eu + 1)) (fun x => convS x * (convW x) ^ (eu + 1)) := by
  obtain ⟨hn, _, _, _, _, _⟩ := computableInO_conv_projs
  obtain ⟨Tu, Su, hTu, hSu, hbin⟩ := unary_to_binary.exists_computableInO
  have hpoly_u : PolyBounded (fun m : ℕ => (encUnary m).length)
      (fun m => Tu m + Su m + ((encNat m).length + 1) ^ 2 + (encNat m).length) := by
    growth_poly
  obtain ⟨cu, eu, hcu⟩ := hpoly_u.exists_le
  refine ⟨cu, eu, fun m => ?_, (hbin.comp hn).mono (cu + 64) (fun x => ?_) (fun x => ?_)⟩
  · have h := hcu m; rw [encUnary_apply, List.length_replicate] at h; omega
  all_goals
    have hS1 : 1 ≤ convS x := by dsimp [convS]; omega
    have hW1 : 1 ≤ convW x := by dsimp [convW]; omega
    have hIn := length_encTrimmedConvInput_le x
    set M := convS x * (convW x) ^ (eu + 1)
    have hSW : convS x * convW x ≤ M :=
      Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
    have h1 := hcu x.n; rw [encUnary_apply, List.length_replicate] at h1
    have h2 : Tu x.n + Su x.n ≤ cu * M := by
      have hp : (x.n + 1) ^ eu ≤ (convW x) ^ (eu + 1) :=
        (Nat.pow_le_pow_left (by dsimp [convW]; omega) eu).trans
          (Nat.pow_le_pow_right hW1 (Nat.le_succ _))
      calc Tu x.n + Su x.n ≤ cu * (x.n + 1) ^ eu := by omega
        _ ≤ cu * (convW x) ^ (eu + 1) := Nat.mul_le_mul_left _ hp
        _ ≤ cu * (convW x) ^ (eu + 1) * convS x := Nat.le_mul_of_pos_right _ hS1
        _ = cu * M := by dsimp [M]; ring
    exact conv_mono_close (b := cu) (c := 32) (d := 64) (by omega) (by omega) (by omega)

private theorem conv_encNat_bounds {cu eu e : ℕ}
    (hcu : ∀ m, ((encNat m).length + 1) ^ 2 + (encNat m).length ≤ cu * (m + 1) ^ eu)
    (he : eu + 1 ≤ e) (x : TrimmedConvInput) :
    (x.n + 1) * ((encNat x.n).length + 1) ^ 2 ≤ cu * (convS x * (convW x) ^ e) ∧
    (encNat x.n).length ≤ cu * (convS x * (convW x) ^ e) := by
  have hS1 : 1 ≤ convS x := by dsimp [convS]; omega
  have hW1 : 1 ≤ convW x := by dsimp [convW]; omega
  have h1 := hcu x.n
  have h2 : (x.n + 1) * (x.n + 1) ^ eu ≤ (convW x) ^ e :=
    (Nat.mul_le_mul (by dsimp [convW]; omega)
      (Nat.pow_le_pow_left (by dsimp [convW]; omega) eu)).trans
      ((pow_succ' _ _).symm.trans_le (Nat.pow_le_pow_right hW1 he))
  have h3 : (x.n + 1) ^ eu ≤ (convW x) ^ e :=
    (Nat.pow_le_pow_left (by dsimp [convW]; omega) eu).trans
      (Nat.pow_le_pow_right hW1 (by omega))
  refine ⟨?_, ?_⟩
  · calc _ ≤ (x.n + 1) * (cu * (x.n + 1) ^ eu) := Nat.mul_le_mul_left _ (by omega)
      _ = cu * ((x.n + 1) * (x.n + 1) ^ eu) := by ring
      _ ≤ cu * (convW x) ^ e := Nat.mul_le_mul_left _ h2
      _ ≤ cu * (convW x) ^ e * convS x := Nat.le_mul_of_pos_right _ hS1
      _ = cu * (convS x * (convW x) ^ e) := by ring
  · calc (encNat x.n).length ≤ cu * (x.n + 1) ^ eu := by omega
      _ ≤ cu * (convW x) ^ e := Nat.mul_le_mul_left _ h3
      _ ≤ cu * (convW x) ^ e * convS x := Nat.le_mul_of_pos_right _ hS1
      _ = cu * (convS x * (convW x) ^ e) := by ring

private theorem computableInO_trimmedConv_stage1 :
    ∃ e2, ComputableInO
      (fun x : TrimmedConvInput => trimmedYates true x.n ((alignFamilies x.n (x.a + x.b)
        (cleanFamily x.n x.a x.F1) (cleanFamily x.n x.b x.F2)).map (rankedInitRow x.a x.b)))
      encTrimmedConvInput (encList encYatesRow)
      (fun x => convS x * (convW x) ^ e2) (fun x => convS x * (convW x) ^ e2) := by
  obtain ⟨hn, hab_pair, ha, hb, hF1, hF2⟩ := computableInO_conv_projs
  have hab_sum : ComputableInO (fun x : TrimmedConvInput => x.a + x.b) encTrimmedConvInput encUnary
      (fun x => (encTrimmedConvInput x).length) (fun x => (encTrimmedConvInput x).length) := by
    have ha_b : ComputableInO (fun x : TrimmedConvInput => encUnary x.a) encTrimmedConvInput
        encBits (fun x => (encTrimmedConvInput x).length)
        (fun x => (encTrimmedConvInput x).length) := ha.of_enc_eq fun _ => rfl
    have hb_b : ComputableInO (fun x : TrimmedConvInput => encUnary x.b) encTrimmedConvInput
        encBits (fun x => (encTrimmedConvInput x).length)
        (fun x => (encTrimmedConvInput x).length) := hb.of_enc_eq fun _ => rfl
    have hcat := ComputableInO.bitsAppend' ha_b hb_b
    refine (hcat.of_enc_eq fun x => by
      rw [encBits_apply, encUnary_apply, encUnary_apply, encUnary_apply,
        List.replicate_add]).mono 4 (fun _ => by omega) (fun _ => by omega)
  -- Step 1: `cleanFamily`
  have hcleanPred : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool =>
        decide (q.2.length = q.1.1) && decide (bitWeight q.2 ≤ q.1.2))
      (encPair (encPair encUnary encUnary) encBits) encBool :=
    polyBoolAnd
      ((ComputableInDegree.eq encUnary).computableInPolyTime.comp
        ((length_bits.comp (snd _ _)).prod ((fst encUnary encUnary).comp (fst _ _))))
      (poly_le_unary (computableInPolyTime_bitWeight.comp (snd _ _))
        ((snd encUnary encUnary).comp (fst _ _)))
  obtain ⟨dc, hclean_sf⟩ := computableInO_streamFilter hcleanPred
  have hclean_of : ∀ (cap : TrimmedConvInput → ℕ) (F : TrimmedConvInput → List (List Bool)),
      ComputableInO cap encTrimmedConvInput encUnary
        (fun x => (encTrimmedConvInput x).length) (fun x => (encTrimmedConvInput x).length) →
      ComputableInO F encTrimmedConvInput (encList encBits)
        (fun x => (encTrimmedConvInput x).length) (fun x => (encTrimmedConvInput x).length) →
      (∀ x, (F x).length + 1 ≤ convS x) →
      (∀ x, x.n + cap x + listMax List.length (F x) + 1 ≤ convW x) →
      ComputableInO (fun x => cleanFamily x.n (cap x) (F x))
        encTrimmedConvInput (encList encBits)
        (fun x => convS x * (convW x) ^ (dc + 2)) (fun x => convS x * (convW x) ^ (dc + 2)) := by
    intro cap F hcap hF hFl hWm
    have hraw := hclean_sf.comp ((hn.prod hcap).prod hF)
    refine (hraw.of_enc_eq fun _ => rfl).mono (6 ^ dc + 128) (fun x => ?_) (fun x => ?_)
    all_goals
      dsimp only [Function.comp_apply, Prod.fst, Prod.snd]
      have hS1 : 1 ≤ convS x := by dsimp [convS]; omega
      have hW1 : 1 ≤ convW x := by dsimp [convW]; omega
      have hIn := length_encTrimmedConvInput_le x
      have hSW : convS x * convW x ≤ convS x * (convW x) ^ (dc + 2) :=
        Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
      have hFlx := hFl x
      have hWmx := hWm x
      have hp_nc : (encPair encUnary encUnary (x.n, cap x)).length = 2 * x.n + 1 + cap x := by
        rw [length_encPair]; dsimp only [Prod.fst, Prod.snd]
        rw [encUnary_apply, encUnary_apply, List.length_replicate, List.length_replicate]
      have hFe : (encList encBits (F x)).length ≤ 3 * (convS x * convW x) := by
        have h1 := length_encList_le encBits (F x) (b := listMax List.length (F x))
          fun bs hbs => le_listMax (f := List.length) hbs
        calc _ ≤ convS x * (3 * convW x) := h1.trans (Nat.mul_le_mul (by omega) (by omega))
          _ = 3 * (convS x * convW x) := by ring
      have hpair_e : (encPair (encPair encUnary encUnary) (encList encBits)
          ((x.n, cap x), F x)).length ≤ 10 * (convS x * convW x) := by
        rw [length_encPair]; dsimp only [Prod.fst, Prod.snd]; rw [hp_nc]
        have hW_SW : convW x ≤ convS x * convW x := Nat.le_mul_of_pos_left _ hS1
        have hSW1 : 1 ≤ convS x * convW x := Nat.mul_pos hS1 hW1
        have : 2 * (2 * x.n + 1 + cap x) + 1 ≤ 6 * convW x := by omega
        omega
      have harg : (encPair encUnary encUnary (x.n, cap x)).length +
          listMax (fun a => (encBits a).length) (F x) + 1 ≤ 6 * convW x := by
        rw [hp_nc]; change 2 * x.n + 1 + cap x + listMax List.length (F x) + 1 ≤ 6 * convW x
        omega
      have hterm : ((F x).length + 1) * ((encPair encUnary encUnary (x.n, cap x)).length +
          listMax (fun a => (encBits a).length) (F x) + 1) ^ dc ≤
          6 ^ dc * (convS x * (convW x) ^ (dc + 2)) := by
        have h2 : _ ^ dc ≤ 6 ^ dc * (convW x) ^ (dc + 2) :=
          ((Nat.pow_le_pow_left harg dc).trans_eq (Nat.mul_pow _ _ _)).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega)))
        calc _ ≤ convS x * (6 ^ dc * (convW x) ^ (dc + 2)) := Nat.mul_le_mul hFlx h2
          _ = 6 ^ dc * (convS x * (convW x) ^ (dc + 2)) := by ring
      exact conv_mono_close (b := 6 ^ dc) (c := 100) (d := 128)
        (by omega) (by omega) (Nat.le_add_left _ _)
  have hF1' := hclean_of (fun x => x.a) (fun x => x.F1) ha hF1
    (fun x => by dsimp [convS]; omega) (fun x => by dsimp [convW]; omega)
  have hF2' := hclean_of (fun x => x.b) (fun x => x.F2) hb hF2
    (fun x => by dsimp [convS]; omega) (fun x => by dsimp [convW]; omega)
  -- Step 2: `alignFamilies`
  obtain ⟨dal, hal_raw⟩ := computableInO_alignFamilies
  let e_al := max (dc + 2) dal
  have haligned : ComputableInO
      (fun x => alignFamilies x.n (x.a + x.b) (cleanFamily x.n x.a x.F1)
        (cleanFamily x.n x.b x.F2))
      encTrimmedConvInput (encList encTaggedKey)
      (fun x => convS x * (convW x) ^ e_al) (fun x => convS x * (convW x) ^ e_al) := by
    have hraw := hal_raw.comp ((hn.prod hab_sum).prod (hF1'.prod hF2'))
    refine (hraw.of_enc_eq fun _ => rfl).mono (3 ^ dal + 128) (fun x => ?_) (fun x => ?_)
    all_goals
      dsimp only [Function.comp_apply, Prod.fst, Prod.snd]
      have hS1 : 1 ≤ convS x := by dsimp [convS]; omega
      have hW1 : 1 ≤ convW x := by dsimp [convW]; omega
      have hIn := length_encTrimmedConvInput_le x
      have hSW : convS x * convW x ≤ convS x * (convW x) ^ e_al :=
        Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
      have hdc_le : convS x * (convW x) ^ (dc + 2) ≤ convS x * (convW x) ^ e_al :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (le_max_left _ _))
      have hcl1_len : (cleanFamily x.n x.a x.F1).length ≤ x.F1.length := List.length_filter_le _ _
      have hcl2_len : (cleanFamily x.n x.b x.F2).length ≤ x.F2.length := List.length_filter_le _ _
      have hcl1_m : listMax List.length (cleanFamily x.n x.a x.F1) ≤ x.n :=
        listMax_le fun bs hbs => by
          have := (List.mem_filter.mp hbs).2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at this; omega
      have hcl2_m : listMax List.length (cleanFamily x.n x.b x.F2) ≤ x.n :=
        listMax_le fun bs hbs => by
          have := (List.mem_filter.mp hbs).2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at this; omega
      have hal_term : ((∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i) +
            (cleanFamily x.n x.a x.F1).length + (cleanFamily x.n x.b x.F2).length + 1) *
          (x.n + (x.a + x.b) + listMax List.length (cleanFamily x.n x.a x.F1) +
            listMax List.length (cleanFamily x.n x.b x.F2) + 1) ^ dal ≤
          3 ^ dal * (convS x * (convW x) ^ e_al) := by
        have h1 : (∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i) +
            (cleanFamily x.n x.a x.F1).length + (cleanFamily x.n x.b x.F2).length + 1 ≤
            convS x := by dsimp [convS]; omega
        have h2 : x.n + (x.a + x.b) + listMax List.length (cleanFamily x.n x.a x.F1) +
            listMax List.length (cleanFamily x.n x.b x.F2) + 1 ≤ 3 * convW x := by
          dsimp [convW]; omega
        have h3 : _ ^ dal ≤ 3 ^ dal * (convW x) ^ e_al :=
          ((Nat.pow_le_pow_left h2 dal).trans_eq (Nat.mul_pow _ _ _)).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (le_max_right _ _)))
        calc _ ≤ convS x * (3 ^ dal * (convW x) ^ e_al) := Nat.mul_le_mul h1 h3
          _ = 3 ^ dal * (convS x * (convW x) ^ e_al) := by ring
      exact conv_mono_close (b := 3 ^ dal) (c := 70) (d := 128)
        (by omega) (by omega) (Nat.le_add_left _ _)
  -- Step 3: `L1 := aligned.map (rankedInitRow x.a x.b)`
  obtain ⟨d1, hm1⟩ := computableInO_streamMap computableInPolyTime_rankedInitRow
  let e1 := max e_al (d1 + 2)
  have hL1 : ComputableInO
      (fun x => (alignFamilies x.n (x.a + x.b) (cleanFamily x.n x.a x.F1)
        (cleanFamily x.n x.b x.F2)).map (rankedInitRow x.a x.b))
      encTrimmedConvInput (encList encYatesRow)
      (fun x => convS x * (convW x) ^ e1) (fun x => convS x * (convW x) ^ e1) := by
    have hraw := hm1.comp (hab_pair.prod haligned)
    refine (hraw.of_enc_eq fun _ => rfl).mono (2 * 10 ^ d1 + 128) (fun x => ?_) (fun x => ?_)
    all_goals
      dsimp only [Function.comp_apply, Prod.fst, Prod.snd]
      have hS1 : 1 ≤ convS x := by dsimp [convS]; omega
      have hW1 : 1 ≤ convW x := by dsimp [convW]; omega
      have hIn := length_encTrimmedConvInput_le x
      have hSW : convS x * convW x ≤ convS x * (convW x) ^ e1 :=
        Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
      have heal_le : convS x * (convW x) ^ e_al ≤ convS x * (convW x) ^ e1 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (le_max_left _ _))
      set Al := alignFamilies x.n (x.a + x.b) (cleanFamily x.n x.a x.F1)
        (cleanFamily x.n x.b x.F2)
      have hlen_al : Al.length ≤ convS x := by
        dsimp only [Al]
        rw [alignFamilies_clean_uncond x, List.length_map, length_lexBounded]
        dsimp [convS]; omega
      have hrow_al : ∀ r ∈ Al, (encTaggedKey r).length ≤ 7 * convW x := by
        intro r hr
        dsimp only [Al] at hr; rw [alignFamilies_clean_uncond x, List.mem_map] at hr
        obtain ⟨bs, hbs, rfl⟩ := hr
        have hbl := (mem_lexBounded_iff.mp hbs).1
        rw [length_encTaggedKey]; dsimp only
        dsimp [convW]; omega
      have hmax_al := listMax_le hrow_al
      have henc_al : (encList encTaggedKey Al).length ≤ 15 * (convS x * convW x) := by
        have h1 := length_encList_le encTaggedKey Al hrow_al
        calc _ ≤ convS x * (15 * convW x) := h1.trans (Nat.mul_le_mul hlen_al (by omega))
          _ = 15 * (convS x * convW x) := by ring
      have hp_ab : (encPair encUnary encUnary (x.a, x.b)).length = 2 * x.a + 1 + x.b := by
        rw [length_encPair]; dsimp only [Prod.fst, Prod.snd]
        rw [encUnary_apply, encUnary_apply, List.length_replicate, List.length_replicate]
      have hpair_e : (encPair (encPair encUnary encUnary) (encList encTaggedKey)
          ((x.a, x.b), Al)).length ≤ 25 * (convS x * convW x) := by
        rw [length_encPair]; dsimp only [Prod.fst, Prod.snd]; rw [hp_ab]
        have hW_SW : convW x ≤ convS x * convW x := Nat.le_mul_of_pos_left _ hS1
        have hSW1 : 1 ≤ convS x * convW x := Nat.mul_pos hS1 hW1
        have : 2 * (2 * x.a + 1 + x.b) + 1 ≤ 6 * convW x := by dsimp [convW]; omega
        omega
      have harg : (encPair encUnary encUnary (x.a, x.b)).length +
          listMax (fun r => (encTaggedKey r).length) Al + 1 ≤ 10 * convW x := by
        have h1 : 2 * x.a + 1 + x.b + 1 ≤ 3 * convW x := by dsimp [convW]; omega
        rw [hp_ab]; omega
      have hterm : (Al.length + 1) * ((encPair encUnary encUnary (x.a, x.b)).length +
          listMax (fun r => (encTaggedKey r).length) Al + 1) ^ d1 ≤
          2 * 10 ^ d1 * (convS x * (convW x) ^ e1) := by
        have h2 : _ ^ d1 ≤ 10 ^ d1 * (convW x) ^ e1 :=
          ((Nat.pow_le_pow_left harg d1).trans_eq (Nat.mul_pow _ _ _)).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega)))
        calc _ ≤ (2 * convS x) * (10 ^ d1 * (convW x) ^ e1) := Nat.mul_le_mul (by omega) h2
          _ = 2 * 10 ^ d1 * (convS x * (convW x) ^ e1) := by ring
      exact conv_mono_close (b := 2 * 10 ^ d1) (c := 100) (d := 128)
        (by omega) (by omega) (Nat.le_add_left _ _)
  obtain ⟨cu, eu, hcu, hnb⟩ := computableInO_conv_nb
  -- Step 4: `L2 := trimmedYates true x.n L1`
  obtain ⟨d2, hL2_raw⟩ := computableInO_trimmedYates true
    (s := fun x => x.a + x.b) (W := fun x => x.a + x.b + 2) (P := fun _ => 1) hnb hL1 fun x => by
    refine ⟨convInitF x, ?_, fun bs hbl hbw => ?_⟩
    · rw [alignFamilies_clean_uncond x, List.map_map]; rfl
    · obtain ⟨hl, hb⟩ := convInitF_spec x bs hbl hbw
      exact ⟨hl, fun z hz => by have := hb z hz; omega⟩
  let e2 := max (max e1 (eu + 2)) (d2 + 2)
  refine ⟨e2, hL2_raw.mono (2 * 4 ^ d2 + cu + 16) (fun x => ?_) (fun x => ?_)⟩
  all_goals
    have hS1 : 1 ≤ convS x := by dsimp [convS]; omega
    have hW1 : 1 ≤ convW x := by dsimp [convW]; omega
    have heu_le : convS x * (convW x) ^ (eu + 1) ≤ convS x * (convW x) ^ e2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
    have he1_le : convS x * (convW x) ^ e1 ≤ convS x * (convW x) ^ e2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
    have hbase : x.n + (x.a + x.b + 2) + 1 + 1 ≤ 4 * convW x := by dsimp [convW]; omega
    have hpow_d2 : (x.n + (x.a + x.b + 2) + 1 + 1) ^ d2 ≤ 4 ^ d2 * (convW x) ^ d2 :=
      (Nat.pow_le_pow_left hbase d2).trans_eq (Nat.mul_pow _ _ _)
    have hS_bd : (∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i) + 1 ≤ convS x := by
      dsimp [convS]; omega
    have hyt_t : (x.n + 1) * ((∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i) + 1) *
        (x.n + (x.a + x.b + 2) + 1 + 1) ^ d2 ≤ 4 ^ d2 * (convS x * (convW x) ^ e2) := by
      have hnw : (x.n + 1) * (convW x) ^ d2 ≤ (convW x) ^ e2 :=
        (Nat.mul_le_mul_right _ (by dsimp [convW]; omega)).trans
          ((pow_succ' _ _).symm.trans_le (Nat.pow_le_pow_right hW1 (by omega)))
      calc _ ≤ (x.n + 1) * convS x * (4 ^ d2 * (convW x) ^ d2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hS_bd) hpow_d2
        _ = 4 ^ d2 * (convS x * ((x.n + 1) * (convW x) ^ d2)) := by ring
        _ ≤ 4 ^ d2 * (convS x * (convW x) ^ e2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hnw)
    have hyt_s : ((∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i) + 1) *
        (x.n + (x.a + x.b + 2) + 1 + 1) ^ d2 ≤ 4 ^ d2 * (convS x * (convW x) ^ e2) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (by simpa [mul_assoc] using hyt_t)
    obtain ⟨henc_n, henc_s⟩ := conv_encNat_bounds hcu (by omega : eu + 1 ≤ e2) x
    have hKM : (4 ^ d2 + cu + 4) * (convS x * (convW x) ^ e2) ≤
        (2 * 4 ^ d2 + cu + 16) * (convS x * (convW x) ^ e2) := Nat.mul_le_mul_right _ (by omega)
    have hexp : (4 ^ d2 + cu + 4) * (convS x * (convW x) ^ e2) =
        4 ^ d2 * (convS x * (convW x) ^ e2) + cu * (convS x * (convW x) ^ e2) +
          4 * (convS x * (convW x) ^ e2) := by ring
    have hdist : (2 * 4 ^ d2 + cu + 16) * (convS x * (convW x) ^ e2 + 1) =
        (2 * 4 ^ d2 + cu + 16) * (convS x * (convW x) ^ e2) + (2 * 4 ^ d2 + cu + 16) := by ring
    omega

/-- Multi-tape Turing-machine complexity of `trimmedConvAlg`: runs in time and space
`O((∑_{i ≤ a + b} C(n, i) + |F₁| + |F₂| + 1) * (n + a + b + maxLen(F₁) + maxLen(F₂) + 1) ^ d)`. -/
theorem computableInO_trimmedConvAlg :
    ∃ d, ComputableInO trimmedConvAlg encTrimmedConvInput (encList encBits)
      (fun x =>
        ((∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i) + x.F1.length + x.F2.length + 1) *
          (x.n + x.a + x.b + listMax List.length x.F1 + listMax List.length x.F2 + 1) ^ d)
      (fun x =>
        ((∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i) + x.F1.length + x.F2.length + 1) *
          (x.n + x.a + x.b + listMax List.length x.F1 + listMax List.length x.F2 + 1) ^ d) := by
  obtain ⟨_, hab_pair, _, _, _, _⟩ := computableInO_conv_projs
  obtain ⟨e2, hL2⟩ := computableInO_trimmedConv_stage1
  obtain ⟨cu, eu, hcu, hnb⟩ := computableInO_conv_nb
  -- Step 5: `L3 := L2.map (rankedCauchyRow x.a x.b)`
  obtain ⟨d3, hm3⟩ := computableInO_streamMap computableInPolyTime_rankedCauchyRow
  let e3 := max e2 (2 * d3 + 4)
  have hL3 : ComputableInO
      (fun x => (trimmedYates true x.n ((alignFamilies x.n (x.a + x.b)
        (cleanFamily x.n x.a x.F1) (cleanFamily x.n x.b x.F2)).map
          (rankedInitRow x.a x.b))).map (rankedCauchyRow x.a x.b))
      encTrimmedConvInput (encList encYatesRow)
      (fun x => convS x * (convW x) ^ e3) (fun x => convS x * (convW x) ^ e3) := by
    have hraw := hm3.comp (hab_pair.prod hL2)
    refine (hraw.of_enc_eq fun _ => rfl).mono (2 * 30 ^ d3 + 256) (fun x => ?_) (fun x => ?_)
    all_goals
      dsimp only [Function.comp_apply, Prod.fst, Prod.snd]
      have hS1 : 1 ≤ convS x := by dsimp [convS]; omega
      have hW1 : 1 ≤ convW x := by dsimp [convW]; omega
      have hIn := length_encTrimmedConvInput_le x
      have hSW : convS x * convW x ≤ convS x * (convW x) ^ e3 :=
        Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
      have hSW2 : convS x * (convW x) ^ 2 ≤ convS x * (convW x) ^ e3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
      have he2_le : convS x * (convW x) ^ e2 ≤ convS x * (convW x) ^ e3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (le_max_left _ _))
      obtain ⟨hY1eq, hY1val⟩ := trimmedYates_correct true (convInitF_spec x)
      set Y2 := trimmedYates true x.n ((alignFamilies x.n (x.a + x.b)
        (cleanFamily x.n x.a x.F1) (cleanFamily x.n x.b x.F2)).map (rankedInitRow x.a x.b))
      have hY2eq : Y2 = (lexBounded x.n (x.a + x.b)).map fun bs =>
          (bs, yatesEval true (convInitF x) x.n bs) := by
        dsimp only [Y2]; rw [alignFamilies_clean_uncond x, List.map_map]; exact hY1eq
      have hlen2 : Y2.length ≤ convS x := by
        rw [hY2eq, List.length_map, length_lexBounded]; dsimp [convS]; omega
      have hrow2 : ∀ r ∈ Y2, (encYatesRow r).length ≤ 26 * (convW x) ^ 2 := by
        intro r hr; rw [hY2eq, List.mem_map] at hr; obtain ⟨bs, hbs, rfl⟩ := hr
        obtain ⟨hbl, hbw⟩ := mem_lexBounded_iff.mp hbs
        obtain ⟨hvlen, hvbd, _⟩ := hY1val bs hbl hbw
        have hlt : ∀ z ∈ yatesEval true (convInitF x) x.n bs, z.1 + z.2 < 2 ^ (x.n + 1) := by
          intro z hz; have := hvbd z hz; rw [pow_succ']
          have := Nat.one_le_two_pow (n := x.n); omega
        have h1 := length_encYatesRow_le (r := (bs, yatesEval true (convInitF x) x.n bs))
          hbl hvlen hlt
        have hW2 : 1 ≤ (convW x) ^ 2 := Nat.one_le_pow 2 _ hW1
        have hprod : (x.a + x.b + 2) * (x.n + 1) ≤ 2 * (convW x) ^ 2 := by
          have ha1 : x.a + x.b + 2 ≤ 2 * convW x := by dsimp [convW]; omega
          have hn1 : x.n + 1 ≤ convW x := by dsimp [convW]; omega
          calc _ ≤ (2 * convW x) * convW x := Nat.mul_le_mul ha1 hn1
            _ = 2 * (convW x) ^ 2 := by ring
        have hdist_r : (x.a + x.b + 2) * (6 * (x.n + 1) + 5) =
            6 * ((x.a + x.b + 2) * (x.n + 1)) + 5 * (x.a + x.b + 2) := by ring
        have hlin1 : x.n ≤ (convW x) ^ 2 :=
          (by dsimp [convW]; omega : x.n ≤ convW x).trans (Nat.le_self_pow (by decide) _)
        have hlin2 : x.a + x.b + 2 ≤ 2 * (convW x) ^ 2 := by
          have : convW x ≤ (convW x) ^ 2 := Nat.le_self_pow (by decide) _
          dsimp [convW] at this ⊢; omega
        omega
      have hmax2 := listMax_le hrow2
      have henc2 : (encList encYatesRow Y2).length ≤ 53 * (convS x * (convW x) ^ 2) := by
        have h1 := length_encList_le encYatesRow Y2 hrow2
        have hW2 : 1 ≤ (convW x) ^ 2 := Nat.one_le_pow 2 _ hW1
        calc _ ≤ convS x * (53 * (convW x) ^ 2) := h1.trans (Nat.mul_le_mul hlen2 (by omega))
          _ = 53 * (convS x * (convW x) ^ 2) := by ring
      have hp_ab : (encPair encUnary encUnary (x.a, x.b)).length = 2 * x.a + 1 + x.b := by
        rw [length_encPair]; dsimp only [Prod.fst, Prod.snd]
        rw [encUnary_apply, encUnary_apply, List.length_replicate, List.length_replicate]
      have hpair_e : (encPair (encPair encUnary encUnary) (encList encYatesRow)
          ((x.a, x.b), Y2)).length ≤ 64 * (convS x * (convW x) ^ e3) := by
        rw [length_encPair]; dsimp only [Prod.fst, Prod.snd]; rw [hp_ab]
        have hW_M : convW x ≤ convS x * (convW x) ^ e3 :=
          (Nat.le_mul_of_pos_left _ hS1).trans hSW
        have hM1 : 1 ≤ convS x * (convW x) ^ e3 := Nat.mul_pos hS1 (Nat.one_le_pow _ _ hW1)
        have : 2 * (2 * x.a + 1 + x.b) + 1 ≤ 6 * convW x := by dsimp [convW]; omega
        omega
      have harg : (encPair encUnary encUnary (x.a, x.b)).length +
          listMax (fun r => (encYatesRow r).length) Y2 + 1 ≤ 30 * (convW x) ^ 2 := by
        rw [hp_ab]
        have hW_sq : convW x ≤ (convW x) ^ 2 := Nat.le_self_pow (by decide) _
        have : 2 * x.a + 1 + x.b + 1 ≤ 3 * convW x := by dsimp [convW]; omega
        omega
      have hterm : (Y2.length + 1) * ((encPair encUnary encUnary (x.a, x.b)).length +
          listMax (fun r => (encYatesRow r).length) Y2 + 1) ^ d3 ≤
          2 * 30 ^ d3 * (convS x * (convW x) ^ e3) := by
        have h2 : ((encPair encUnary encUnary (x.a, x.b)).length +
            listMax (fun r => (encYatesRow r).length) Y2 + 1) ^ d3 ≤ 30 ^ d3 * (convW x) ^ e3 := by
          calc _ ≤ (30 * (convW x) ^ 2) ^ d3 := Nat.pow_le_pow_left harg d3
            _ = 30 ^ d3 * ((convW x) ^ 2) ^ d3 := Nat.mul_pow _ _ _
            _ = 30 ^ d3 * (convW x) ^ (2 * d3) := by rw [← pow_mul]
            _ ≤ 30 ^ d3 * (convW x) ^ e3 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
        calc _ ≤ (2 * convS x) * (30 ^ d3 * (convW x) ^ e3) := Nat.mul_le_mul (by omega) h2
          _ = 2 * 30 ^ d3 * (convS x * (convW x) ^ e3) := by ring
      exact conv_mono_close (b := 2 * 30 ^ d3) (c := 180) (d := 256)
        (by omega) (by omega) (Nat.le_add_left _ _)
  -- Step 6: `L4 := trimmedYates false x.n L3`
  let CauchyFOf : TrimmedConvInput → List Bool → List IntPair := fun x bs =>
    (rankedCauchyRow x.a x.b (bs, yatesEval true (convInitF x) x.n bs)).2
  have hCauchyF_spec : ∀ x bs, bs.length = x.n → bitWeight bs ≤ x.a + x.b →
      (CauchyFOf x bs).length = x.a + x.b + 1 ∧
      ∀ z ∈ CauchyFOf x bs, z.1 + z.2 ≤ (x.a + x.b + 1) * 2 ^ (2 * x.n) := by
    intro x bs hbl hbw
    obtain ⟨_, hY1val⟩ := trimmedYates_correct true (convInitF_spec x)
    obtain ⟨hvlen, hvbd, _⟩ := hY1val bs hbl hbw
    refine ⟨by simp [CauchyFOf, rankedCauchyRow], fun z hz => ?_⟩
    simp only [CauchyFOf, rankedCauchyRow, List.mem_map, List.mem_range] at hz
    obtain ⟨m, hm, rfl⟩ := hz
    simp only [add_zero]
    have hsum_le : ∀ (L : List ℕ) (B : ℕ), (∀ v ∈ L, v ≤ B) → L.sum ≤ L.length * B := by
      intro L B hLB
      induction L with
      | nil => simp
      | cons a L ih =>
        simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        have ha := hLB a List.mem_cons_self
        have hL := ih fun v hv => hLB v (List.mem_cons_of_mem _ hv)
        omega
    let terms := (List.range (m + 1)).map fun i =>
      if decide (i ≤ x.a) && decide (m - i ≤ x.b) then
        ((yatesEval true (convInitF x) x.n bs).getD i (0, 0)).1 *
          ((yatesEval true (convInitF x) x.n bs).getD (x.a + 1 + (m - i)) (0, 0)).1
      else 0
    have h1 := hsum_le terms (2 ^ (2 * x.n)) fun v hv => by
      rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
      split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hb0 := hvbd ((yatesEval true (convInitF x) x.n bs).getD i (0, 0))
          (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
        have hb1 := hvbd ((yatesEval true (convInitF x) x.n bs).getD (x.a + 1 + (m - i)) (0, 0))
          (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
        have hmul : ((yatesEval true (convInitF x) x.n bs).getD i (0, 0)).1 *
            ((yatesEval true (convInitF x) x.n bs).getD (x.a + 1 + (m - i)) (0, 0)).1 ≤
            2 ^ x.n * 2 ^ x.n := Nat.mul_le_mul (by omega) (by omega)
        rwa [← pow_add, ← two_mul] at hmul
      · exact Nat.zero_le _
    have htlen : terms.length = m + 1 := by simp [terms]
    rw [htlen] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨d4, hL4_raw⟩ := computableInO_trimmedYates false
    (s := fun x => x.a + x.b) (W := fun x => x.a + x.b + 1)
    (P := fun x => 2 * x.n + x.a + x.b + 2) hnb hL3 fun x => by
    obtain ⟨hY1eq, _⟩ := trimmedYates_correct true (convInitF_spec x)
    refine ⟨CauchyFOf x, ?_, fun bs hbl hbw => ?_⟩
    · rw [alignFamilies_clean_uncond x, List.map_map]
      change (trimmedYates true x.n ((lexBounded x.n (x.a + x.b)).map
        fun bs => (bs, convInitF x bs))).map (rankedCauchyRow x.a x.b) = _
      rw [hY1eq, List.map_map]; rfl
    · obtain ⟨hl, hb⟩ := hCauchyF_spec x bs hbl hbw
      refine ⟨hl, fun z hz => ?_⟩
      have h1 := hb z hz
      have h2 : x.a + x.b + 1 < 2 ^ (x.a + x.b + 1) := Nat.lt_two_pow_self
      have h3 : (x.a + x.b + 1) * 2 ^ (2 * x.n) < 2 ^ (x.a + x.b + 1) * 2 ^ (2 * x.n) :=
        Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      have h4 : 2 ^ (x.a + x.b + 1) * 2 ^ (2 * x.n) ≤ 2 ^ (2 * x.n + x.a + x.b + 2) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
  let e4 := max (max e3 (eu + 2)) (d4 + 2)
  have hL4 : ComputableInO
      (fun x => trimmedYates false x.n ((trimmedYates true x.n ((alignFamilies x.n (x.a + x.b)
        (cleanFamily x.n x.a x.F1) (cleanFamily x.n x.b x.F2)).map
          (rankedInitRow x.a x.b))).map (rankedCauchyRow x.a x.b)))
      encTrimmedConvInput (encList encYatesRow)
      (fun x => convS x * (convW x) ^ e4) (fun x => convS x * (convW x) ^ e4) := by
    refine hL4_raw.mono (2 * 6 ^ d4 + cu + 16) (fun x => ?_) (fun x => ?_)
    all_goals
      have hS1 : 1 ≤ convS x := by dsimp [convS]; omega
      have hW1 : 1 ≤ convW x := by dsimp [convW]; omega
      have heu_le : convS x * (convW x) ^ (eu + 1) ≤ convS x * (convW x) ^ e4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
      have he3_le : convS x * (convW x) ^ e3 ≤ convS x * (convW x) ^ e4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
      have hbase : x.n + (x.a + x.b + 1) + (2 * x.n + x.a + x.b + 2) + 1 ≤ 6 * convW x := by
        dsimp [convW]; omega
      have hpow_d4 : (x.n + (x.a + x.b + 1) + (2 * x.n + x.a + x.b + 2) + 1) ^ d4 ≤
          6 ^ d4 * (convW x) ^ d4 :=
        (Nat.pow_le_pow_left hbase d4).trans_eq (Nat.mul_pow _ _ _)
      have hS_bd : (∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i) + 1 ≤ convS x := by
        dsimp [convS]; omega
      have hyt_t : (x.n + 1) * ((∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i) + 1) *
          (x.n + (x.a + x.b + 1) + (2 * x.n + x.a + x.b + 2) + 1) ^ d4 ≤
          6 ^ d4 * (convS x * (convW x) ^ e4) := by
        have hnw : (x.n + 1) * (convW x) ^ d4 ≤ (convW x) ^ e4 := by
          calc (x.n + 1) * (convW x) ^ d4
              ≤ convW x * (convW x) ^ d4 := Nat.mul_le_mul_right _ (by dsimp [convW]; omega)
            _ = (convW x) ^ (d4 + 1) := (pow_succ' _ _).symm
            _ ≤ (convW x) ^ e4 := Nat.pow_le_pow_right hW1 (by omega)
        calc _ ≤ (x.n + 1) * convS x * (6 ^ d4 * (convW x) ^ d4) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hS_bd) hpow_d4
          _ = 6 ^ d4 * (convS x * ((x.n + 1) * (convW x) ^ d4)) := by ring
          _ ≤ 6 ^ d4 * (convS x * (convW x) ^ e4) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hnw)
      have hyt_s : ((∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i) + 1) *
          (x.n + (x.a + x.b + 1) + (2 * x.n + x.a + x.b + 2) + 1) ^ d4 ≤
          6 ^ d4 * (convS x * (convW x) ^ e4) :=
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (by simpa [mul_assoc] using hyt_t)
      obtain ⟨henc_n, henc_s⟩ := conv_encNat_bounds hcu (by omega : eu + 1 ≤ e4) x
      have hKM : (6 ^ d4 + cu + 4) * (convS x * (convW x) ^ e4) ≤
          (2 * 6 ^ d4 + cu + 16) * (convS x * (convW x) ^ e4) := Nat.mul_le_mul_right _ (by omega)
      have hexp : (6 ^ d4 + cu + 4) * (convS x * (convW x) ^ e4) =
          6 ^ d4 * (convS x * (convW x) ^ e4) + cu * (convS x * (convW x) ^ e4) +
            4 * (convS x * (convW x) ^ e4) := by ring
      have hdist : (2 * 6 ^ d4 + cu + 16) * (convS x * (convW x) ^ e4 + 1) =
          (2 * 6 ^ d4 + cu + 16) * (convS x * (convW x) ^ e4) + (2 * 6 ^ d4 + cu + 16) := by ring
      omega
  -- Step 7: extract nonzero keys via single-pass `streamFlatMap`
  obtain ⟨d5, hfm5⟩ := computableInO_streamFlatMap computableInPolyTime_rankedExtract
  have hwrap5 : ComputableInO (fun L : List YatesRow => ((), L))
      (encList encYatesRow) (encPair encUnit (encList encYatesRow))
      (fun L => (encList encYatesRow L).length) (fun L => (encList encYatesRow L).length) := by
    have hp := (ComputableInO.const (encIn := encList encYatesRow) (encMid := encUnit) ()).prod
      (ComputableInO.id' (encMid := encList encYatesRow))
    exact hp.mono 2 (fun _ => by omega) (fun _ => by omega)
  let e5 := max e4 (2 * d5 + 4)
  refine ⟨e5, ((hfm5.comp (hwrap5.comp hL4)).of_enc_eq fun x => by
    dsimp only [Function.comp_apply, trimmedConvAlg]
    rw [filter_map_fst_eq_flatMap]).mono (2 * 40 ^ d5 + 256) (fun x => ?_) (fun x => ?_)⟩
  all_goals
    dsimp only [Function.comp_apply]
    have hS1 : 1 ≤ convS x := by dsimp [convS]; omega
    have hW1 : 1 ≤ convW x := by dsimp [convW]; omega
    have hW2 : 1 ≤ (convW x) ^ 2 := Nat.one_le_pow 2 _ hW1
    have hSW2 : convS x * (convW x) ^ 2 ≤ convS x * (convW x) ^ e5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
    have he4_le : convS x * (convW x) ^ e4 ≤ convS x * (convW x) ^ e5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (le_max_left _ _))
    obtain ⟨hY1eq, _⟩ := trimmedYates_correct true (convInitF_spec x)
    obtain ⟨hY2eq, hY2val⟩ := trimmedYates_correct false (hCauchyF_spec x)
    set Y4 := trimmedYates false x.n ((trimmedYates true x.n ((alignFamilies x.n (x.a + x.b)
      (cleanFamily x.n x.a x.F1) (cleanFamily x.n x.b x.F2)).map
        (rankedInitRow x.a x.b))).map (rankedCauchyRow x.a x.b))
    have hY4eq : Y4 = (lexBounded x.n (x.a + x.b)).map fun bs =>
        (bs, yatesEval false (CauchyFOf x) x.n bs) := by
      dsimp only [Y4]
      rw [alignFamilies_clean_uncond x, List.map_map]
      change trimmedYates false x.n ((trimmedYates true x.n ((lexBounded x.n (x.a + x.b)).map
        fun bs => (bs, convInitF x bs))).map (rankedCauchyRow x.a x.b)) = _
      rw [hY1eq, List.map_map]
      exact hY2eq
    have hlen4 : Y4.length ≤ convS x := by
      rw [hY4eq, List.length_map, length_lexBounded]; dsimp [convS]; omega
    have hrow4 : ∀ r ∈ Y4, (encYatesRow r).length ≤ 36 * (convW x) ^ 2 := by
      intro r hr; rw [hY4eq, List.mem_map] at hr; obtain ⟨bs, hbs, rfl⟩ := hr
      obtain ⟨hbl, hbw⟩ := mem_lexBounded_iff.mp hbs
      obtain ⟨hvlen, hvbd, _⟩ := hY2val bs hbl hbw
      have hlt : ∀ z ∈ yatesEval false (CauchyFOf x) x.n bs,
          z.1 + z.2 < 2 ^ (3 * x.n + x.a + x.b + 2) := by
        intro z hz; have h1 := hvbd z hz
        have h2 : x.a + x.b + 1 < 2 ^ (x.a + x.b + 1) := Nat.lt_two_pow_self
        have h3 : 2 ^ x.n * ((x.a + x.b + 1) * 2 ^ (2 * x.n)) <
            2 ^ x.n * (2 ^ (x.a + x.b + 1) * 2 ^ (2 * x.n)) :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_pos_right h2 (by positivity)) (by positivity)
        have h4 : 2 ^ x.n * (2 ^ (x.a + x.b + 1) * 2 ^ (2 * x.n)) ≤
            2 ^ (3 * x.n + x.a + x.b + 2) := by
          rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h1 := length_encYatesRow_le (r := (bs, yatesEval false (CauchyFOf x) x.n bs))
        hbl hvlen hlt
      have hprod : (x.a + x.b + 1) * (3 * x.n + x.a + x.b + 2) ≤ 4 * (convW x) ^ 2 := by
        have ha1 : x.a + x.b + 1 ≤ convW x := by dsimp [convW]; omega
        have hn1 : 3 * x.n + x.a + x.b + 2 ≤ 4 * convW x := by dsimp [convW]; omega
        calc _ ≤ convW x * (4 * convW x) := Nat.mul_le_mul ha1 hn1
          _ = 4 * (convW x) ^ 2 := by ring
      have hdist_r : (x.a + x.b + 1) * (6 * (3 * x.n + x.a + x.b + 2) + 5) =
          6 * ((x.a + x.b + 1) * (3 * x.n + x.a + x.b + 2)) + 5 * (x.a + x.b + 1) := by ring
      have hlin : x.n + (x.a + x.b + 1) ≤ (convW x) ^ 2 := by
        have : convW x ≤ (convW x) ^ 2 := Nat.le_self_pow (by decide) _
        dsimp [convW] at this ⊢; omega
      omega
    have hmax4 := listMax_le hrow4
    have henc4 : (encList encYatesRow Y4).length ≤ 73 * (convS x * (convW x) ^ 2) := by
      have h1 := length_encList_le encYatesRow Y4 hrow4
      calc _ ≤ convS x * (73 * (convW x) ^ 2) := h1.trans (Nat.mul_le_mul hlen4 (by omega))
        _ = 73 * (convS x * (convW x) ^ 2) := by ring
    rw [length_encPair]
    dsimp only [Prod.fst, Prod.snd]
    rw [encUnit_apply, List.length_nil, Nat.mul_zero, zero_add]
    have harg : 0 + listMax (fun r => (encYatesRow r).length) Y4 + 1 ≤ 40 * (convW x) ^ 2 := by
      omega
    have hterm : (Y4.length + 1) *
        (0 + listMax (fun r => (encYatesRow r).length) Y4 + 1) ^ d5 ≤
        2 * 40 ^ d5 * (convS x * (convW x) ^ e5) := by
      have h2 : (0 + listMax (fun r => (encYatesRow r).length) Y4 + 1) ^ d5 ≤
          40 ^ d5 * (convW x) ^ e5 := by
        calc _ ≤ (40 * (convW x) ^ 2) ^ d5 := Nat.pow_le_pow_left harg d5
          _ = 40 ^ d5 * ((convW x) ^ 2) ^ d5 := Nat.mul_pow _ _ _
          _ = 40 ^ d5 * (convW x) ^ (2 * d5) := by rw [← pow_mul]
          _ ≤ 40 ^ d5 * (convW x) ^ e5 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
      calc _ ≤ (2 * convS x) * (40 ^ d5 * (convW x) ^ e5) := Nat.mul_le_mul (by omega) h2
        _ = 2 * 40 ^ d5 * (convS x * (convW x) ^ e5) := by ring
    change _ ≤ (2 * 40 ^ d5 + 256) * (convS x * (convW x) ^ e5 + 1)
    exact conv_mono_close (b := 2 * 40 ^ d5) (c := 150) (d := 256)
      (by omega) (by omega) (Nat.le_add_left _ _)

private theorem length_le_sum_choose_of_nodup {n cap : ℕ} {F : List (List Bool)}
    (hnd : F.Nodup) (hval : ∀ bs ∈ F, bs.length = n ∧ bitWeight bs ≤ cap) :
    F.length ≤ ∑ i ∈ Finset.range (cap + 1), n.choose i := by
  have hsub : F.toFinset ⊆ (lexBounded n cap).toFinset := by
    intro bs hbs
    exact List.mem_toFinset.mpr (mem_lexBounded_iff.mpr (hval bs (List.mem_toFinset.mp hbs)))
  calc F.length = F.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (lexBounded n cap).toFinset.card := Finset.card_le_card hsub
    _ ≤ (lexBounded n cap).length := List.toFinset_card_le _
    _ = ∑ i ∈ Finset.range (cap + 1), n.choose i := length_lexBounded n cap

/-- **Theorem (`lem:construct`, Björklund–Husfeldt–Kaski–Koivisto 2008, `main.tex:207-209`)**:
Given set families `F₁, F₂ ⊆ 2^{[n]}` consisting of sets of cardinality at most `a` and `b`
respectively (encoded duplicate-free with `a, b ≤ n`), their subset convolution `F₁ ⊛ F₂` is
computable on a deterministic multi-tape Turing machine in time
`O*((∑_{i ≤ a + b} C(n, i)) * poly(n))`. -/
theorem theorem_trimmed_subset_convolution :
    ∃ (f : TrimmedConvInput → List (List Bool)) (T S : TrimmedConvInput → ℕ) (C d : ℕ),
      ComputableInO f encTrimmedConvInput (encList encBits) T S ∧
      (∀ x, ValidTrimmedConvInput x →
        (f x).Nodup ∧
        (∀ bs ∈ f x, bs.length = x.n) ∧
        ∀ X : Finset (Fin x.n),
          bitsOfFinset X ∈ f x ↔
            X ∈ familyConv (toFamily x.n x.F1) (toFamily x.n x.F2)) ∧
      (∀ x, ValidTrimmedConvInput x → x.F1.Nodup → x.F2.Nodup → x.a ≤ x.n → x.b ≤ x.n →
        T x ≤ C * (∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i) * (x.n + 1) ^ d) := by
  obtain ⟨d, hcomp⟩ := computableInO_trimmedConvAlg
  refine ⟨trimmedConvAlg, _, _, 4 * 5 ^ d, d, hcomp, fun x hx => trimmedConvAlg_correct hx, ?_⟩
  intro x hx hnd1 hnd2 ha hb
  have hS_pos : 1 ≤ ∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i := by
    have h0 : 0 ∈ Finset.range (x.a + x.b + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    simpa using Finset.single_le_sum (f := fun i => x.n.choose i) (fun _ _ => Nat.zero_le _) h0
  have hF1_le : x.F1.length ≤ ∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i :=
    (length_le_sum_choose_of_nodup hnd1 hx.1).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  have hF2_le : x.F2.length ≤ ∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i :=
    (length_le_sum_choose_of_nodup hnd2 hx.2).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  have hm1 : listMax List.length x.F1 ≤ x.n := listMax_le fun bs hbs => (hx.1 bs hbs).1.le
  have hm2 : listMax List.length x.F2 ≤ x.n := listMax_le fun bs hbs => (hx.2 bs hbs).1.le
  have hS_tot : (∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i) +
      x.F1.length + x.F2.length + 1 ≤
      4 * ∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i := by omega
  have hW_tot : x.n + x.a + x.b + listMax List.length x.F1 + listMax List.length x.F2 + 1 ≤
      5 * (x.n + 1) := by omega
  have hpow : (x.n + x.a + x.b + listMax List.length x.F1 + listMax List.length x.F2 + 1) ^ d ≤
      5 ^ d * (x.n + 1) ^ d :=
    (Nat.pow_le_pow_left hW_tot d).trans_eq (Nat.mul_pow _ _ _)
  calc _ ≤ (4 * ∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i) * (5 ^ d * (x.n + 1) ^ d) :=
        Nat.mul_le_mul hS_tot hpow
    _ = 4 * 5 ^ d * (∑ i ∈ Finset.range (x.a + x.b + 1), x.n.choose i) * (x.n + 1) ^ d := by ring

end Papers.arxiv_2607_27159
