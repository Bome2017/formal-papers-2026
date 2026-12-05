module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuan Tran, Zixiang Xu,
   "Beating the Ahlswede--Khachatrian bound for the Erdős--Frankl--Pach problem",
   arXiv:2606.23469, https://arxiv.org/abs/2606.23469. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Combinatorics.SetFamily.ErdosFranklPach
import Mathlib.Data.Nat.Bitwise

/-!
# Core 6-Point Gadget, Certificate Table, and Binomial Identities (`arXiv:2606.23469`)

This module defines the 6-point core family `ℬ = ⨆_{i=1}^6 ℬ_i` on `{1, ..., 6}` (represented on
`Fin 6` via `x ↦ x - 1`), the two missing `4`-element patterns `R₁ = 1245` and `R₂ = 2356`, and
the explicit missing-trace certificate map `σ : ℬ \ {1345, 3456} → 2^[6]` from Section 2 of
Tran and Xu (`arXiv:2606.23469`). It also establishes:

1. **Level-size and certificate verification**: exact level sizes `(1, 5, 11, 13, 6, 1)` for
   `ℬ₁, ..., ℬ₆` (`#ℬ = 37`), non-membership of `R₁` and `R₂` in `ℬ`, strict subset inclusions
   `σ(P) ⊂ P`, the certificate property `Q ∩ P ≠ σ(P)` for all `Q ∈ ℬ ∪ {R₁, R₂}` with
   `|Q| ≤ |P|`, and the missing-trace identities for the exceptional patterns `1345`, `3456` and
   recursive cores `R₁`, `R₂`.
2. **Disjoint 6-point + remainder partition embeddings**: `finCoreEmb` and `finRemEmb` splitting
   `Fin n` (`6 ≤ n`) into `Fin 6` and `Fin (n - 6)`, together with `liftPair` and its full
   cardinality, intersection, equality, and inclusion API.
3. **Binomial summation identities**: the Pascal-style identities evaluating the `ℬ`-part
   cardinalities for both `4 ≤ d` (Section 2) and `d = 3` (Appendix A).

## Main declarations

* `Papers.arxiv_2606_23469.pat6`, `Papers.arxiv_2606_23469.coreB1` ..
  `Papers.arxiv_2606_23469.coreB6`, `Papers.arxiv_2606_23469.coreB`,
  `Papers.arxiv_2606_23469.coreR1`, `Papers.arxiv_2606_23469.coreR2`,
  `Papers.arxiv_2606_23469.coreSigma`.
* `Papers.arxiv_2606_23469.card_coreB1` .. `Papers.arxiv_2606_23469.card_coreB6`,
  `Papers.arxiv_2606_23469.card_coreB`, `Papers.arxiv_2606_23469.card_filter_card_coreB`.
* `Papers.arxiv_2606_23469.coreSigma_ssubset`,
  `Papers.arxiv_2606_23469.coreSigma_certificate`,
  `Papers.arxiv_2606_23469.coreB_inter_coreP1345_ne_coreT35`,
  `Papers.arxiv_2606_23469.coreB_inter_coreP3456_ne_coreT45`,
  `Papers.arxiv_2606_23469.coreB_inter_coreR1_ne_coreT4`,
  `Papers.arxiv_2606_23469.coreB_inter_coreR2_ne_coreT3`.
* `Papers.arxiv_2606_23469.finCoreEmb`, `Papers.arxiv_2606_23469.finRemEmb`,
  `Papers.arxiv_2606_23469.liftPair`, `Papers.arxiv_2606_23469.card_liftPair`,
  `Papers.arxiv_2606_23469.liftPair_inter_liftPair`,
  `Papers.arxiv_2606_23469.liftPair_eq_liftPair_iff`,
  `Papers.arxiv_2606_23469.liftPair_subset_liftPair_iff`.
* `Papers.arxiv_2606_23469.core_binomial_sum_four_le`,
  `Papers.arxiv_2606_23469.core_binomial_sum_three`.

## Source correspondence

From `improved_lower_bounds_frankl_pach.tex`:

* **Section 2**: definitions of `ℬ = ⨆_{i=1}^6 ℬ_i`, `R₁ = 1245`, `R₂ = 2356`,
  certificate table `σ(P)`, binomial cardinality identity, and trace avoidance checks.
* **Appendix A**: binomial cardinality identity for `d = 3`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Nat Finset

namespace Papers.arxiv_2606_23469

/-! ### Core 6-point gadget `ℬ`, missing patterns `R₁, R₂`, and certificate table `σ` -/

section CorePatterns

/-- Converts a 1-based subset of `{1, ..., 6}` into a subset of `Fin 6` via `x ↦ (x - 1) % 6`. -/
def pat6 (s : Finset ℕ) : Finset (Fin 6) :=
  s.image fun x ↦ ⟨(x - 1) % 6, Nat.mod_lt _ (by decide)⟩

/-- Definitional unfolding of `pat6`. -/
theorem pat6_def (s : Finset ℕ) :
    pat6 s = s.image fun x ↦ ⟨(x - 1) % 6, Nat.mod_lt _ (by decide)⟩ :=
  rfl

/-- Mapping the empty set under `pat6` yields `∅`. -/
@[simp]
theorem pat6_empty : pat6 ∅ = ∅ :=
  Finset.image_empty _

/-- Level-1 family `ℬ₁ = {1}` on `[6]`. -/
def coreB1 : Finset (Finset (Fin 6)) :=
  {pat6 {1}}

/-- Level-2 family `ℬ₂ = {12, 15, 23, 24, 26}` on `[6]`. -/
def coreB2 : Finset (Finset (Fin 6)) :=
  {pat6 {1, 2}, pat6 {1, 5}, pat6 {2, 3}, pat6 {2, 4}, pat6 {2, 6}}

/-- Level-3 family `ℬ₃` (size `11`) on `[6]`. -/
def coreB3 : Finset (Finset (Fin 6)) :=
  {pat6 {1, 2, 3}, pat6 {1, 2, 4}, pat6 {1, 2, 5}, pat6 {1, 2, 6}, pat6 {1, 3, 5},
    pat6 {1, 5, 6}, pat6 {2, 3, 4}, pat6 {2, 3, 6}, pat6 {2, 4, 6}, pat6 {2, 5, 6},
    pat6 {4, 5, 6}}

/-- Level-4 family `ℬ₄` (size `13`) on `[6]`. -/
def coreB4 : Finset (Finset (Fin 6)) :=
  {pat6 {1, 2, 3, 4}, pat6 {1, 2, 3, 5}, pat6 {1, 2, 3, 6}, pat6 {1, 2, 4, 6},
    pat6 {1, 2, 5, 6}, pat6 {1, 3, 4, 5}, pat6 {1, 3, 4, 6}, pat6 {1, 3, 5, 6},
    pat6 {1, 4, 5, 6}, pat6 {2, 3, 4, 5}, pat6 {2, 3, 4, 6}, pat6 {2, 4, 5, 6},
    pat6 {3, 4, 5, 6}}

/-- Level-5 family `ℬ₅` (size `6`) on `[6]`. -/
def coreB5 : Finset (Finset (Fin 6)) :=
  {pat6 {1, 2, 3, 4, 5}, pat6 {1, 2, 3, 4, 6}, pat6 {1, 2, 3, 5, 6},
    pat6 {1, 2, 4, 5, 6}, pat6 {1, 3, 4, 5, 6}, pat6 {2, 3, 4, 5, 6}}

/-- Level-6 family `ℬ₆ = {123456}` on `[6]`. -/
def coreB6 : Finset (Finset (Fin 6)) :=
  {pat6 {1, 2, 3, 4, 5, 6}}

/-- The 6-point core family `ℬ = ⨆_{i=1}^6 ℬ_i`. -/
def coreB : Finset (Finset (Fin 6)) :=
  coreB1 ∪ coreB2 ∪ coreB3 ∪ coreB4 ∪ coreB5 ∪ coreB6

/-- Definitional unfolding of `coreB`. -/
theorem coreB_def :
    coreB = coreB1 ∪ coreB2 ∪ coreB3 ∪ coreB4 ∪ coreB5 ∪ coreB6 :=
  rfl

/-- First missing 4-element core pattern `R₁ = 1245`. -/
def coreR1 : Finset (Fin 6) :=
  pat6 {1, 2, 4, 5}

/-- Second missing 4-element core pattern `R₂ = 2356`. -/
def coreR2 : Finset (Fin 6) :=
  pat6 {2, 3, 5, 6}

/-- Exceptional core pattern `1345 ∈ ℬ₄`. -/
def coreP1345 : Finset (Fin 6) :=
  pat6 {1, 3, 4, 5}

/-- Exceptional core pattern `3456 ∈ ℬ₄`. -/
def coreP3456 : Finset (Fin 6) :=
  pat6 {3, 4, 5, 6}

/-- Trace pattern `35` on `[6]`. -/
def coreT35 : Finset (Fin 6) :=
  pat6 {3, 5}

/-- Trace pattern `45` on `[6]`. -/
def coreT45 : Finset (Fin 6) :=
  pat6 {4, 5}

/-- Trace pattern `145` on `[6]`. -/
def coreT145 : Finset (Fin 6) :=
  pat6 {1, 4, 5}

/-- Trace pattern `356` on `[6]`. -/
def coreT356 : Finset (Fin 6) :=
  pat6 {3, 5, 6}

/-- Trace pattern `25` on `[6]`. -/
def coreT25 : Finset (Fin 6) :=
  pat6 {2, 5}

/-- Singleton trace pattern `4` on `[6]`. -/
def coreT4 : Finset (Fin 6) :=
  pat6 {4}

/-- Singleton trace pattern `3` on `[6]`. -/
def coreT3 : Finset (Fin 6) :=
  pat6 {3}

/-- Certificate map `σ(P) ⊂ P` for `P ∈ ℬ \ {1345, 3456}` (and `∅` elsewhere). -/
def coreSigma (P : Finset (Fin 6)) : Finset (Fin 6) :=
  if P = pat6 {1, 5} then pat6 {5}
  else if P = pat6 {2, 3} then pat6 {3}
  else if P = pat6 {2, 4} then pat6 {4}
  else if P = pat6 {2, 6} then pat6 {6}
  else if P = pat6 {1, 2, 3} then pat6 {3}
  else if P = pat6 {1, 3, 5} then pat6 {3, 5}
  else if P = pat6 {1, 5, 6} then pat6 {5}
  else if P = pat6 {2, 3, 4} then pat6 {3, 4}
  else if P = pat6 {2, 3, 6} then pat6 {3, 6}
  else if P = pat6 {2, 4, 6} then pat6 {4}
  else if P = pat6 {2, 5, 6} then pat6 {6}
  else if P = pat6 {4, 5, 6} then pat6 {4, 5}
  else if P = pat6 {1, 3, 5, 6} then pat6 {5}
  else if P = pat6 {1, 4, 5, 6} then pat6 {5}
  else if P = pat6 {2, 3, 4, 5} then pat6 {3}
  else if P = pat6 {2, 3, 4, 6} then pat6 {4}
  else if P = pat6 {2, 4, 5, 6} then pat6 {4}
  else if P = pat6 {2, 3, 4, 5, 6} then pat6 {3}
  else ∅

/-- Exact level cardinalities `(1, 5, 11, 13, 6, 1)` and total cardinality `37` of `coreB`. -/
theorem card_coreB1 : #coreB1 = 1 := by decide

/-- Cardinality of `coreB2` is `5`. -/
theorem card_coreB2 : #coreB2 = 5 := by decide

/-- Cardinality of `coreB3` is `11`. -/
theorem card_coreB3 : #coreB3 = 11 := by decide

/-- Cardinality of `coreB4` is `13`. -/
theorem card_coreB4 : #coreB4 = 13 := by decide

/-- Cardinality of `coreB5` is `6`. -/
theorem card_coreB5 : #coreB5 = 6 := by decide

/-- Cardinality of `coreB6` is `1`. -/
theorem card_coreB6 : #coreB6 = 1 := by decide

/-- Total cardinality of `coreB` is `37`. -/
theorem card_coreB : #coreB = 37 := by decide

/-- Every `P ∈ coreB` has cardinality at least `1` and at most `6`. -/
theorem card_mem_coreB_bounds {P : Finset (Fin 6)} (hP : P ∈ coreB) :
    1 ≤ #P ∧ #P ≤ 6 := by
  revert P hP
  decide

/-- Number of members of `coreB` of cardinality `s`. -/
theorem card_filter_card_coreB (s : ℕ) :
    #(coreB.filter fun P ↦ #P = s) =
      if s = 1 then 1
      else if s = 2 then 5
      else if s = 3 then 11
      else if s = 4 then 13
      else if s = 5 then 6
      else if s = 6 then 1
      else 0 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · decide
  rcases eq_or_ne s 1 with rfl | hs1
  · decide
  rcases eq_or_ne s 2 with rfl | hs2
  · decide
  rcases eq_or_ne s 3 with rfl | hs3
  · decide
  rcases eq_or_ne s 4 with rfl | hs4
  · decide
  rcases eq_or_ne s 5 with rfl | hs5
  · decide
  rcases eq_or_ne s 6 with rfl | hs6
  · decide
  have hgt : 7 ≤ s := by omega
  have hempty : coreB.filter (fun P ↦ #P = s) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro P hP
    rw [Finset.mem_filter] at hP
    have hb := (card_mem_coreB_bounds hP.1).2
    omega
  rw [hempty, Finset.card_empty]
  simp [hs1, hs2, hs3, hs4, hs5, hs6]

/-- `R₁ = 1245` does not belong to `ℬ`. -/
theorem coreR1_notMem_coreB : coreR1 ∉ coreB := by decide

/-- `R₂ = 2356` does not belong to `ℬ`. -/
theorem coreR2_notMem_coreB : coreR2 ∉ coreB := by decide

/-- `R₁` has cardinality `4`. -/
theorem card_coreR1 : #coreR1 = 4 := by decide

/-- `R₂` has cardinality `4`. -/
theorem card_coreR2 : #coreR2 = 4 := by decide

/-- `R₁ ≠ R₂`. -/
theorem coreR1_ne_coreR2 : coreR1 ≠ coreR2 := by decide

/-- `1345` belongs to `ℬ`. -/
theorem coreP1345_mem_coreB : coreP1345 ∈ coreB := by decide

/-- `3456` belongs to `ℬ`. -/
theorem coreP3456_mem_coreB : coreP3456 ∈ coreB := by decide

/-- `1345` has cardinality `4`. -/
theorem card_coreP1345 : #coreP1345 = 4 := by decide

/-- `3456` has cardinality `4`. -/
theorem card_coreP3456 : #coreP3456 = 4 := by decide

/-- For every `P ∈ ℬ \ {1345, 3456}`, `σ(P)` is a proper subset of `P`. -/
theorem coreSigma_ssubset {P : Finset (Fin 6)} (hP : P ∈ coreB) (h1 : P ≠ coreP1345)
    (h2 : P ≠ coreP3456) :
    coreSigma P ⊂ P := by
  revert P hP h1 h2
  decide

private def encode6 (P : Finset (Fin 6)) : ℕ :=
  Nat.bit (0 ∈ P) (Nat.bit (1 ∈ P) (Nat.bit (2 ∈ P)
    (Nat.bit (3 ∈ P) (Nat.bit (4 ∈ P) (Nat.bit (5 ∈ P) 0)))))

private lemma bit_eq_bit_iff {b₁ b₂ : Bool} {n₁ n₂ : ℕ} :
    Nat.bit b₁ n₁ = Nat.bit b₂ n₂ ↔ b₁ = b₂ ∧ n₁ = n₂ := by
  cases b₁ <;> cases b₂ <;> simp [Nat.bit] <;> omega

private lemma encode6_inj {A B : Finset (Fin 6)} (h : encode6 A = encode6 B) : A = B := by
  simp only [encode6, bit_eq_bit_iff, decide_eq_decide] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, _⟩
  ext i
  rcases i with ⟨i, hi⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

private lemma encode6_inter (A B : Finset (Fin 6)) :
    encode6 (A ∩ B) = encode6 A &&& encode6 B := by
  simp only [encode6, Finset.mem_inter, Bool.decide_and, Nat.land_bit]
  rfl

private def pop6 (m : ℕ) : ℕ :=
  (if m &&& 1 ≠ 0 then 1 else 0) + (if m &&& 2 ≠ 0 then 1 else 0) +
    (if m &&& 4 ≠ 0 then 1 else 0) + (if m &&& 8 ≠ 0 then 1 else 0) +
    (if m &&& 16 ≠ 0 then 1 else 0) + (if m &&& 32 ≠ 0 then 1 else 0)

private lemma pop6_bit6 (b₀ b₁ b₂ b₃ b₄ b₅ : Bool) :
    pop6 (Nat.bit b₀ (Nat.bit b₁ (Nat.bit b₂ (Nat.bit b₃ (Nat.bit b₄ (Nat.bit b₅ 0)))))) =
      (if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0) +
        (if b₃ then 1 else 0) + (if b₄ then 1 else 0) + (if b₅ then 1 else 0) := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> cases b₅ <;> decide

private lemma card_eq_pop6 (A : Finset (Fin 6)) : #A = pop6 (encode6 A) := by
  have huniv : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  have hsum : #A = ∑ i ∈ (Finset.univ : Finset (Fin 6)), if i ∈ A then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_eq_sum_ones]
  rw [hsum, huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, encode6, pop6_bit6, decide_eq_true_eq]
  omega

private def coreBMasks : Finset ℕ :=
  {1, 3, 17, 6, 10, 34, 7, 11, 19, 35, 21, 49, 14, 38, 42, 50, 56, 15, 23, 39, 43, 51, 29, 45, 53,
    57, 30, 46, 58, 60, 31, 47, 55, 59, 61, 62, 63}

private def sigmaMask (m : ℕ) : ℕ :=
  if m = 17 then 16
  else if m = 6 then 4
  else if m = 10 then 8
  else if m = 34 then 32
  else if m = 7 then 4
  else if m = 21 then 20
  else if m = 49 then 16
  else if m = 14 then 12
  else if m = 38 then 36
  else if m = 42 then 8
  else if m = 50 then 32
  else if m = 56 then 24
  else if m = 53 then 16
  else if m = 57 then 16
  else if m = 30 then 4
  else if m = 46 then 8
  else if m = 58 then 8
  else if m = 62 then 4
  else 0

private lemma mem_coreBMasks_of_mem_coreB :
    ∀ P ∈ coreB, encode6 P ∈ coreBMasks := by
  decide

private lemma encode6_coreSigma :
    ∀ P ∈ coreB, P ≠ coreP1345 → P ≠ coreP3456 →
      encode6 (coreSigma P) = sigmaMask (encode6 P) := by
  decide

private lemma encode6_coreR1 : encode6 coreR1 = 27 := by decide
private lemma encode6_coreR2 : encode6 coreR2 = 54 := by decide
private lemma encode6_coreP1345 : encode6 coreP1345 = 29 := by decide
private lemma encode6_coreP3456 : encode6 coreP3456 = 60 := by decide

private lemma sigmaMask_certificate :
    ∀ m ∈ coreBMasks, m ≠ 29 → m ≠ 60 →
      ∀ q ∈ insert 27 (insert 54 coreBMasks), pop6 q ≤ pop6 m →
        q &&& m ≠ sigmaMask m := by
  decide

/-- Certificate property: for every `P ∈ ℬ \ {1345, 3456}`, there
is no `Q ∈ ℬ ∪ {R₁, R₂}` with `#Q ≤ #P` and `Q ∩ P = σ(P)`. -/
theorem coreSigma_certificate {P Q : Finset (Fin 6)} (hP : P ∈ coreB) (h1 : P ≠ coreP1345)
    (h2 : P ≠ coreP3456) (hQ : Q ∈ insert coreR1 (insert coreR2 coreB)) (hcard : #Q ≤ #P) :
    Q ∩ P ≠ coreSigma P := by
  intro hEq
  have hm : encode6 P ∈ coreBMasks := mem_coreBMasks_of_mem_coreB P hP
  have hm29 : encode6 P ≠ 29 := fun h ↦ h1 (encode6_inj (h.trans encode6_coreP1345.symm))
  have hm60 : encode6 P ≠ 60 := fun h ↦ h2 (encode6_inj (h.trans encode6_coreP3456.symm))
  have hq : encode6 Q ∈ insert 27 (insert 54 coreBMasks) := by
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · rw [encode6_coreR1]
      exact Finset.mem_insert_self 27 _
    · rcases Finset.mem_insert.mp hQ with rfl | hQ
      · rw [encode6_coreR2]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self 54 _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_coreBMasks_of_mem_coreB Q hQ))
  have hpop : pop6 (encode6 Q) ≤ pop6 (encode6 P) := by
    rwa [← card_eq_pop6 Q, ← card_eq_pop6 P]
  have hmask : encode6 Q &&& encode6 P = sigmaMask (encode6 P) := by
    rw [← encode6_inter, ← encode6_coreSigma P hP h1 h2, hEq]
  exact sigmaMask_certificate (encode6 P) hm hm29 hm60 (encode6 Q) hq hpop hmask

/-- `35` is a proper subset of `1345`. -/
theorem coreT35_ssubset_coreP1345 : coreT35 ⊂ coreP1345 := by decide

/-- No `Q ∈ ℬ` satisfies `Q ∩ 1345 = 35`. -/
theorem coreB_inter_coreP1345_ne_coreT35 {Q : Finset (Fin 6)} (hQ : Q ∈ coreB) :
    Q ∩ coreP1345 ≠ coreT35 := by
  revert Q hQ
  decide

/-- `R₁ ∩ 1345 = 145 ≠ 35`. -/
theorem coreR1_inter_coreP1345_ne : coreR1 ∩ coreP1345 ≠ coreT35 := by decide

/-- `R₂ ∩ 1345 = 35`. -/
theorem coreR2_inter_coreP1345_eq : coreR2 ∩ coreP1345 = coreT35 := by decide

/-- `45` is a proper subset of `3456`. -/
theorem coreT45_ssubset_coreP3456 : coreT45 ⊂ coreP3456 := by decide

/-- No `Q ∈ ℬ` satisfies `Q ∩ 3456 = 45`. -/
theorem coreB_inter_coreP3456_ne_coreT45 {Q : Finset (Fin 6)} (hQ : Q ∈ coreB) :
    Q ∩ coreP3456 ≠ coreT45 := by
  revert Q hQ
  decide

/-- `R₁ ∩ 3456 = 45`. -/
theorem coreR1_inter_coreP3456_eq : coreR1 ∩ coreP3456 = coreT45 := by decide

/-- `R₂ ∩ 3456 = 356 ≠ 45`. -/
theorem coreR2_inter_coreP3456_ne : coreR2 ∩ coreP3456 ≠ coreT45 := by decide

/-- `{4}` is a proper subset of `R₁ = 1245`. -/
theorem coreT4_ssubset_coreR1 : coreT4 ⊂ coreR1 := by decide

/-- No `Q ∈ ℬ` satisfies `Q ∩ R₁ = {4}`. -/
theorem coreB_inter_coreR1_ne_coreT4 {Q : Finset (Fin 6)} (hQ : Q ∈ coreB) :
    Q ∩ coreR1 ≠ coreT4 := by
  revert Q hQ
  decide

/-- `R₂ ∩ R₁ = 25 ≠ {4}`. -/
theorem coreR2_inter_coreR1_ne : coreR2 ∩ coreR1 ≠ coreT4 := by decide

/-- `{3}` is a proper subset of `R₂ = 2356`. -/
theorem coreT3_ssubset_coreR2 : coreT3 ⊂ coreR2 := by decide

/-- No `Q ∈ ℬ` satisfies `Q ∩ R₂ = {3}`. -/
theorem coreB_inter_coreR2_ne_coreT3 {Q : Finset (Fin 6)} (hQ : Q ∈ coreB) :
    Q ∩ coreR2 ≠ coreT3 := by
  revert Q hQ
  decide

/-- `R₁ ∩ R₂ = 25 ≠ {3}`. -/
theorem coreR1_inter_coreR2_ne : coreR1 ∩ coreR2 ≠ coreT3 := by decide

end CorePatterns

/-! ### Disjoint partition `Fin 6 ⊔ Fin (n - 6) ↪ Fin n` and `liftPair` API -/

section PartitionEmbeddings

/-- Canonical embedding of the 6-point core `Fin 6` into `Fin n` (`6 ≤ n`) as `{0, ..., 5}`. -/
def finCoreEmb {n : ℕ} (hn : 6 ≤ n) : Fin 6 ↪ Fin n :=
  Fin.castLEEmb hn

/-- Definitional unfolding of `finCoreEmb`. -/
theorem finCoreEmb_def {n : ℕ} (hn : 6 ≤ n) :
    finCoreEmb hn = Fin.castLEEmb hn :=
  rfl

/-- Canonical embedding of the remainder `Fin (n - 6)` into `Fin n` (`6 ≤ n`) as
`{6, ..., n - 1}`. -/
def finRemEmb {n : ℕ} (hn : 6 ≤ n) : Fin (n - 6) ↪ Fin n where
  toFun j := ⟨6 + j.val, by omega⟩
  inj' j₁ j₂ h := Fin.ext (by
    have hj := congrArg Fin.val h
    dsimp at hj
    omega)

/-- Definitional unfolding of `finRemEmb`. -/
theorem finRemEmb_def {n : ℕ} (hn : 6 ≤ n) (j : Fin (n - 6)) :
    finRemEmb hn j = ⟨6 + j.val, by omega⟩ :=
  rfl

/-- The ranges of `finCoreEmb hn` and `finRemEmb hn` are pointwise disjoint. -/
theorem finCoreEmb_ne_finRemEmb {n : ℕ} (hn : 6 ≤ n) (i : Fin 6) (j : Fin (n - 6)) :
    finCoreEmb hn i ≠ finRemEmb hn j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finCoreEmb_def, Fin.castLEEmb_apply, Fin.val_castLE, finRemEmb_def] at hv
  omega

/-- Disjoint union `P ∪ B ⊆ Fin n` of a core subset `P ⊆ Fin 6` and an outside subset
`B ⊆ Fin (n - 6)`. -/
def liftPair {n : ℕ} (hn : 6 ≤ n) (P : Finset (Fin 6)) (B : Finset (Fin (n - 6))) :
    Finset (Fin n) :=
  P.map (finCoreEmb hn) ∪ B.map (finRemEmb hn)

/-- Definitional unfolding of `liftPair`. -/
theorem liftPair_def {n : ℕ} (hn : 6 ≤ n) (P : Finset (Fin 6)) (B : Finset (Fin (n - 6))) :
    liftPair hn P B = P.map (finCoreEmb hn) ∪ B.map (finRemEmb hn) :=
  rfl

/-- The embedded core set `P.map (finCoreEmb hn)` and outside set `B.map (finRemEmb hn)` are
disjoint. -/
theorem disjoint_map_finCoreEmb_finRemEmb {n : ℕ} (hn : 6 ≤ n) (P : Finset (Fin 6))
    (B : Finset (Fin (n - 6))) :
    Disjoint (P.map (finCoreEmb hn)) (B.map (finRemEmb hn)) := by
  rw [Finset.disjoint_left]
  intro x hxP hxB
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hxP
  obtain ⟨j, _, hEq⟩ := Finset.mem_map.mp hxB
  exact finCoreEmb_ne_finRemEmb hn i j hEq.symm

/-- Exact cardinality of `liftPair hn P B`: `#(liftPair hn P B) = #P + #B`. -/
@[simp]
theorem card_liftPair {n : ℕ} (hn : 6 ≤ n) (P : Finset (Fin 6)) (B : Finset (Fin (n - 6))) :
    #(liftPair hn P B) = #P + #B := by
  rw [liftPair_def, Finset.card_union_of_disjoint (disjoint_map_finCoreEmb_finRemEmb hn P B),
    Finset.card_map, Finset.card_map]

/-- Intersection distributes coordinatewise across `liftPair`. -/
@[simp]
theorem liftPair_inter_liftPair {n : ℕ} (hn : 6 ≤ n) (P Q : Finset (Fin 6))
    (B A : Finset (Fin (n - 6))) :
    liftPair hn P B ∩ liftPair hn Q A = liftPair hn (P ∩ Q) (B ∩ A) := by
  simp only [liftPair_def]
  have h1 : P.map (finCoreEmb hn) ∩ A.map (finRemEmb hn) = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (disjoint_map_finCoreEmb_finRemEmb hn P A)
  have h2 : B.map (finRemEmb hn) ∩ Q.map (finCoreEmb hn) = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (disjoint_map_finCoreEmb_finRemEmb hn Q B).symm
  rw [Finset.inter_union_distrib_left, Finset.union_inter_distrib_right,
    Finset.union_inter_distrib_right, h1, h2, Finset.union_empty, Finset.empty_union,
    Finset.map_inter, Finset.map_inter]

/-- Injectivity of `liftPair hn` in both arguments simultaneously. -/
@[simp]
theorem liftPair_eq_liftPair_iff {n : ℕ} (hn : 6 ≤ n) (P Q : Finset (Fin 6))
    (B A : Finset (Fin (n - 6))) :
    liftPair hn P B = liftPair hn Q A ↔ P = Q ∧ B = A := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hP : P = Q := by
    apply Finset.map_injective (finCoreEmb hn)
    ext x
    rw [Finset.mem_map, Finset.mem_map]
    have hx := congrArg (fun S : Finset (Fin n) ↦ x ∈ S) h
    simp only [liftPair_def, Finset.mem_union, Finset.mem_map] at hx
    refine ⟨fun ⟨i, hi, hix⟩ ↦ ?_, fun ⟨i, hi, hix⟩ ↦ ?_⟩
    · rcases hx.mp (Or.inl ⟨i, hi, hix⟩) with hQ | ⟨j, _, hjx⟩
      · exact hQ
      · exact absurd (hix.trans hjx.symm) (finCoreEmb_ne_finRemEmb hn i j)
    · rcases hx.mpr (Or.inl ⟨i, hi, hix⟩) with hP' | ⟨j, _, hjx⟩
      · exact hP'
      · exact absurd (hix.trans hjx.symm) (finCoreEmb_ne_finRemEmb hn i j)
  have hB : B = A := by
    apply Finset.map_injective (finRemEmb hn)
    ext x
    rw [Finset.mem_map, Finset.mem_map]
    have hx := congrArg (fun S : Finset (Fin n) ↦ x ∈ S) h
    simp only [liftPair_def, Finset.mem_union, Finset.mem_map] at hx
    refine ⟨fun ⟨j, hj, hjx⟩ ↦ ?_, fun ⟨j, hj, hjx⟩ ↦ ?_⟩
    · rcases hx.mp (Or.inr ⟨j, hj, hjx⟩) with ⟨i, _, hix⟩ | hA
      · exact absurd (hix.trans hjx.symm) (finCoreEmb_ne_finRemEmb hn i j)
      · exact hA
    · rcases hx.mpr (Or.inr ⟨j, hj, hjx⟩) with ⟨i, _, hix⟩ | hB'
      · exact absurd (hix.trans hjx.symm) (finCoreEmb_ne_finRemEmb hn i j)
      · exact hB'
  exact ⟨hP, hB⟩

/-- Subset inclusion decomposes coordinatewise across `liftPair`. -/
@[simp]
theorem liftPair_subset_liftPair_iff {n : ℕ} (hn : 6 ≤ n) (P Q : Finset (Fin 6))
    (B A : Finset (Fin (n - 6))) :
    liftPair hn P B ⊆ liftPair hn Q A ↔ P ⊆ Q ∧ B ⊆ A := by
  rw [← Finset.inter_eq_left, liftPair_inter_liftPair, liftPair_eq_liftPair_iff,
    Finset.inter_eq_left, Finset.inter_eq_left]

/-- Strict subset in the core component gives a strict subset under `liftPair`. -/
theorem liftPair_ssubset_of_ssubset_left {n : ℕ} (hn : 6 ≤ n) {P Q : Finset (Fin 6)}
    (hPQ : P ⊂ Q) (B : Finset (Fin (n - 6))) :
    liftPair hn P B ⊂ liftPair hn Q B := by
  rw [Finset.ssubset_iff_subset_ne, liftPair_subset_liftPair_iff, ne_eq, liftPair_eq_liftPair_iff]
  exact ⟨⟨hPQ.subset, Finset.Subset.rfl⟩, fun h ↦ hPQ.ne h.1⟩

/-- Strict subset in the remainder component gives a strict subset under `liftPair`. -/
theorem liftPair_ssubset_of_ssubset_right {n : ℕ} (hn : 6 ≤ n) (P : Finset (Fin 6))
    {B A : Finset (Fin (n - 6))} (hBA : B ⊂ A) :
    liftPair hn P B ⊂ liftPair hn P A := by
  rw [Finset.ssubset_iff_subset_ne, liftPair_subset_liftPair_iff, ne_eq, liftPair_eq_liftPair_iff]
  exact ⟨⟨Finset.Subset.rfl, hBA.subset⟩, fun h ↦ hBA.ne h.2⟩

end PartitionEmbeddings

/-! ### Binomial identities for the 6-point core construction -/

section BinomialIdentities

/-- Extended binomial coefficient `extChoose N z` equal to `N.choose z.toNat` for `0 ≤ z` and `0`
for `z < 0`. -/
def extChoose (N : ℕ) (z : ℤ) : ℕ :=
  if 0 ≤ z then N.choose z.toNat else 0

/-- Definitional unfolding of `extChoose`. -/
theorem extChoose_def (N : ℕ) (z : ℤ) :
    extChoose N z = if 0 ≤ z then N.choose z.toNat else 0 :=
  rfl

/-- Evaluation of `extChoose` at nonnegative integer cast. -/
@[simp]
theorem extChoose_natCast (N k : ℕ) :
    extChoose N (k : ℤ) = N.choose k := by
  simp [extChoose_def]

/-- Evaluation of `extChoose` at negative integers. -/
theorem extChoose_neg {N : ℕ} {z : ℤ} (hz : z < 0) :
    extChoose N z = 0 := by
  rw [extChoose_def]
  split_ifs
  · omega
  · rfl

private lemma extChoose_of_lt {N : ℕ} {z : ℤ} (hz : (N : ℤ) < z) :
    extChoose N z = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = (k : ℤ) := ⟨z.toNat, by omega⟩
  rw [extChoose_natCast]
  exact Nat.choose_eq_zero_of_lt (by omega)

/-- Pascal's recurrence `extChoose (N + 1) z = extChoose N (z - 1) + extChoose N z` holds for all
`N : ℕ` and all `z : ℤ`. -/
theorem extChoose_succ (N : ℕ) (z : ℤ) :
    extChoose (N + 1) z = extChoose N (z - 1) + extChoose N z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hz1 : z - 1 < 0 := by omega
    rw [extChoose_neg hz, extChoose_neg hz1, extChoose_neg hz]
  · have hm1 : (0 : ℤ) - 1 < 0 := by decide
    rw [extChoose_neg hm1]
    simp [extChoose_def]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = ((k + 1 : ℕ) : ℤ) := ⟨(z - 1).toNat, by omega⟩
    have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hsub, extChoose_natCast, extChoose_natCast, extChoose_natCast, Nat.choose_succ_succ]

/-- Extended binomial identity for the 6-point core weights `(1, 5, 11, 13, 6, 1)`. -/
theorem core_binomial_identity (N : ℕ) (z : ℤ) :
    extChoose N z + 5 * extChoose N (z - 1) + 11 * extChoose N (z - 2) +
      13 * extChoose N (z - 3) + 6 * extChoose N (z - 4) + extChoose N (z - 5) =
    extChoose (N + 5) z + extChoose (N + 2) (z - 2) + extChoose N (z - 3) := by
  induction N generalizing z with
  | zero =>
    rcases lt_or_ge z 0 with hz0 | hz0
    · simp only [extChoose_neg hz0, extChoose_neg (by omega : z - 1 < 0),
        extChoose_neg (by omega : z - 2 < 0), extChoose_neg (by omega : z - 3 < 0),
        extChoose_neg (by omega : z - 4 < 0), extChoose_neg (by omega : z - 5 < 0)]
    · rcases le_or_gt z 5 with hz5 | hz5
      · rcases (show z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · simp only [extChoose_of_lt (by omega : ((0 : ℕ) : ℤ) < z),
          extChoose_of_lt (by omega : ((0 : ℕ) : ℤ) < z - 1),
          extChoose_of_lt (by omega : ((0 : ℕ) : ℤ) < z - 2),
          extChoose_of_lt (by omega : ((0 : ℕ) : ℤ) < z - 3),
          extChoose_of_lt (by omega : ((0 : ℕ) : ℤ) < z - 4),
          extChoose_of_lt (by omega : ((0 : ℕ) : ℤ) < z - 5),
          extChoose_of_lt (by omega : (((0 + 5 : ℕ) : ℤ)) < z),
          extChoose_of_lt (by omega : (((0 + 2 : ℕ) : ℤ)) < z - 2)]
  | succ N ih =>
    have h1 := ih z
    have h2 := ih (z - 1)
    have hN5 : N + 1 + 5 = (N + 5) + 1 := by omega
    have hN2 : N + 1 + 2 = (N + 2) + 1 := by omega
    rw [hN5, hN2]
    rw [extChoose_succ N z, extChoose_succ N (z - 1), extChoose_succ N (z - 2),
      extChoose_succ N (z - 3), extChoose_succ N (z - 4), extChoose_succ N (z - 5),
      extChoose_succ (N + 5) z, extChoose_succ (N + 2) (z - 2)]
    have ha1 : z - 1 - 1 = z - 2 := by omega
    have ha2 : z - 1 - 2 = z - 3 := by omega
    have ha3 : z - 1 - 3 = z - 4 := by omega
    have ha4 : z - 1 - 4 = z - 5 := by omega
    have ha5 : z - 1 - 5 = z - 6 := by omega
    have hb2 : z - 2 - 1 = z - 3 := by omega
    have hb3 : z - 3 - 1 = z - 4 := by omega
    have hb4 : z - 4 - 1 = z - 5 := by omega
    have hb5 : z - 5 - 1 = z - 6 := by omega
    rw [ha1, ha2, ha3, ha4, ha5] at h2
    rw [ha1, hb2, hb3, hb4, hb5]
    omega

/-- Binomial cardinality identity for the `ℬ`-part of `ℱ₆` when `4 ≤ d` and `6 ≤ n`. -/
theorem core_binomial_sum_four_le {d n : ℕ} (hd : 4 ≤ d) (hn : 6 ≤ n) :
    (n - 6).choose d + 5 * (n - 6).choose (d - 1) + 11 * (n - 6).choose (d - 2) +
      13 * (n - 6).choose (d - 3) + 6 * (n - 6).choose (d - 4) +
      (if 5 ≤ d then (n - 6).choose (d - 5) else 0) =
    (n - 1).choose d + (n - 4).choose (d - 2) + (n - 6).choose (d - 3) := by
  have hid := core_binomial_identity (n - 6) (d : ℤ)
  have h1 : (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) := by omega
  have h2 : (d : ℤ) - 2 = ((d - 2 : ℕ) : ℤ) := by omega
  have h3 : (d : ℤ) - 3 = ((d - 3 : ℕ) : ℤ) := by omega
  have h4 : (d : ℤ) - 4 = ((d - 4 : ℕ) : ℤ) := by omega
  have hn5 : (n - 6) + 5 = n - 1 := by omega
  have hn2 : (n - 6) + 2 = n - 4 := by omega
  rw [extChoose_natCast, h1, extChoose_natCast, h2, extChoose_natCast, h3, extChoose_natCast, h4,
    extChoose_natCast, hn5, hn2, extChoose_natCast, extChoose_natCast] at hid
  by_cases hd5 : 5 ≤ d
  · have h5 : (d : ℤ) - 5 = ((d - 5 : ℕ) : ℤ) := by omega
    rw [h5, extChoose_natCast] at hid
    simpa [hd5] using hid
  · have h5 : (d : ℤ) - 5 < 0 := by omega
    rw [extChoose_neg h5, add_zero] at hid
    simpa [hd5] using hid

/-- Binomial cardinality identity for the `4`-uniform construction `ℱ₃` (`d = 3`, `6 ≤ n`). -/
theorem core_binomial_sum_three {n : ℕ} (hn : 6 ≤ n) :
    (n - 6).choose 3 + 5 * (n - 6).choose 2 + 11 * (n - 6).choose 1 +
      13 * (n - 6).choose 0 =
    (n - 1).choose 3 + n - 3 := by
  have hid := core_binomial_identity (n - 6) (3 : ℤ)
  have hm1 : (3 : ℤ) - 1 = ((2 : ℕ) : ℤ) := rfl
  have hm2 : (3 : ℤ) - 2 = ((1 : ℕ) : ℤ) := rfl
  have hm3 : (3 : ℤ) - 3 = ((0 : ℕ) : ℤ) := rfl
  have hm4 : (3 : ℤ) - 4 < 0 := by decide
  have hm5 : (3 : ℤ) - 5 < 0 := by decide
  have hn5 : (n - 6) + 5 = n - 1 := by omega
  have hn2 : (n - 6) + 2 = n - 4 := by omega
  have hc1 : (n - 4).choose 1 = n - 4 := Nat.choose_one_right (n - 4)
  have hc0 : (n - 6).choose 0 = 1 := Nat.choose_zero_right (n - 6)
  rw [extChoose_neg hm4, extChoose_neg hm5, hm1, hm2, hm3] at hid
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl] at hid
  simp only [extChoose_natCast, Nat.mul_zero, Nat.add_zero, hn5, hn2] at hid
  rw [hc1, hc0] at hid
  omega

end BinomialIdentities

end Papers.arxiv_2606_23469
