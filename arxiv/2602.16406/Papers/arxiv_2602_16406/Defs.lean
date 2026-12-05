module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge,
   "Bounds and Constructions of Codes for Ordered Composite DNA Sequences", arXiv:2602.16406
   (v1), https://arxiv.org/abs/2602.16406. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StickyInsdel
public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Sort
public import Mathlib.NumberTheory.Bertrand
public import TauCeti.InformationTheory.Hamming

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Ordered Composite DNA Codes

Formalization of Section 2 of *Bounds and Constructions of Codes for Ordered Composite DNA
Sequences* (`arXiv:2602.16406v1`): ordered composite letters $\Phi_{q,k}$, alphabet size
$Q_{q,k} = \binom{k+q-1}{q-1}$, radix identification $\Phi_{q,k} \simeq \Sigma_{Q_{q,k}}$,
sequences $\Phi_{q,k}^n$ viewed as $k \times n$ matrices and length-$n$ words, substitution and
deletion error channels (`IsSubCECC`, `IsTotalSubCECC`, `IsDelCDCC`, `IsTotalDelCDCC`,
`IsTChannelSubCECC`, `IsTChannelDelCDCC`), maximum code cardinalities ($A_{q,k}^S$, $A_{q,k}^D$),
code redundancy, and Bertrand's prime selection.

## Main declarations

* `OrderedLetter`, `alphabetSize`, `letterWeight`, `radixCode`, `radixImage`,
  `orderedLetterEquivFin`, `orderedLetterEquivFin_two`: ordered composite letters $\Phi_{q,k}$,
  cardinality $Q_{q,k} = \binom{k+q-1}{q-1}$, and canonical radix bijection onto $\Sigma_{Q_{q,k}}$.
* `OrderedSeq`, `seqRow`, `orderedSeqEquivMatrix`, `orderedSeqEquivWord`, `isValidCol`: length-$n$
  sequences in $\Phi_{q,k}^n$, row extraction, matrix representation, word representation over
  $\Sigma_{Q_{q,k}}$, and column validity.
* `IsSubseqOf`, `delBall`: finite-word deletion subsequences linked to `List.Sublist` and
  `TauCeti.deleteAt`.
* `IsSubCECC`, `IsTotalSubCECC`, `subBall`, `totalSubBall`, `IsDelCDCC`, `IsTotalDelCDCC`,
  `IsTChannelSubCECC`, `IsTChannelDelCDCC`: error-correcting code definitions and valid balls.
* `maxSubCodeCard`, `maxTotalSubCodeCard`, `maxDelCodeCard`, `codeRedundancy`, `bertrandPrime`:
  maximum code sizes $A_{q,k}^S$, $A_{q,k}^D$, code redundancy, and minimal Bertrand prime.

## Source correspondence

* `main.tex`, Section 2 (`\label{sec_pre}`, lines 217–288).
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset

/-! ### 1. Ordered composite letters, weights, and radix bijection -/

section OrderedLetters

/-- Ordered composite letters $\Phi_{q,k}$: nondecreasing length-$k$ vectors over $\Sigma_q$. -/
@[ext]
structure OrderedLetter (q k : ℕ) : Type where
  /-- Coordinate vector of length `k` over `Fin q`. -/
  vec : Fin k → Fin q
  /-- Monotonicity: coordinates are nondecreasing. -/
  mono : Monotone vec

instance instDecidableEqOrderedLetter (q k : ℕ) : DecidableEq (OrderedLetter q k) :=
  fun a b ↦ decidable_of_iff (a.vec = b.vec)
    ⟨fun h ↦ OrderedLetter.ext h, congrArg OrderedLetter.vec⟩

instance instFintypeOrderedLetter (q k : ℕ) : Fintype (OrderedLetter q k) :=
  Fintype.ofEquiv {v : Fin k → Fin q // Monotone v}
    { toFun := fun v ↦ ⟨v.1, v.2⟩
      invFun := fun σ ↦ ⟨σ.vec, σ.mono⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Alphabet size $Q_{q,k} = \binom{k + q - 1}{q - 1}$. -/
def alphabetSize (q k : ℕ) : ℕ :=
  (k + q - 1).choose (q - 1)

theorem alphabetSize_def (q k : ℕ) : alphabetSize q k = (k + q - 1).choose (q - 1) :=
  rfl

@[simp, grind =]
theorem alphabetSize_two (k : ℕ) : alphabetSize 2 k = k + 1 := by
  simp [alphabetSize_def]

theorem alphabetSize_pos {q k : ℕ} (hq : 1 ≤ q) : 0 < alphabetSize q k := by
  rw [alphabetSize_def]
  exact Nat.choose_pos (by omega)

/-- Number of occurrences $\mathrm{wt}_\alpha(\mathbf{s})$ of symbol $\alpha$ in `s`. -/
def letterWeight {n : ℕ} {α : Type*} [DecidableEq α] (a : α) (s : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ s i = a).card

theorem letterWeight_def {n : ℕ} {α : Type*} [DecidableEq α] (a : α) (s : Fin n → α) :
    letterWeight a s = (Finset.univ.filter fun i : Fin n ↦ s i = a).card :=
  rfl

theorem letterWeight_le_length {n : ℕ} {α : Type*} [DecidableEq α] (a : α) (s : Fin n → α) :
    letterWeight a s ≤ n := by
  simpa [letterWeight_def] using
    (Finset.card_filter_le Finset.univ (fun i : Fin n ↦ s i = a))

theorem sum_letterWeight {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (s : Fin n → α) :
    ∑ a : α, letterWeight a s = n := by
  simp only [letterWeight_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private def orderedLetterSuccEquiv (q k : ℕ) :
    OrderedLetter (q + 1) (k + 1) ≃ OrderedLetter (q + 1) k ⊕ OrderedLetter q (k + 1) where
  toFun σ :=
    if h0 : σ.vec 0 = 0 then
      Sum.inl ⟨fun i ↦ σ.vec i.succ, fun _ _ h ↦ σ.mono (Fin.succ_le_succ_iff.mpr h)⟩
    else
      Sum.inr
        ⟨fun i ↦ ⟨(σ.vec i).val - 1, by
          have hpos : 0 < (σ.vec 0).val := Nat.pos_of_ne_zero (fun hv ↦ h0 (Fin.ext hv))
          have hle : (σ.vec 0).val ≤ (σ.vec i).val := σ.mono i.zero_le
          have hlt := (σ.vec i).isLt
          omega⟩,
         fun i j hij ↦ by
          have hle : (σ.vec i).val ≤ (σ.vec j).val := σ.mono hij
          change (σ.vec i).val - 1 ≤ (σ.vec j).val - 1
          omega⟩
  invFun
    | Sum.inl σ =>
      ⟨Fin.cons 0 σ.vec, fun i j ↦ by
        refine Fin.cases (fun _ ↦ Fin.zero_le _) (fun i' ↦ ?_) i
        refine Fin.cases (fun hle ↦ False.elim (Fin.succ_ne_zero i' (le_zero_iff.mp hle)))
          (fun j' hle ↦ by
            simp only [Fin.cons_succ]
            exact σ.mono (Fin.succ_le_succ_iff.mp hle)) j⟩
    | Sum.inr σ =>
      ⟨fun i ↦ ⟨(σ.vec i).val + 1, by omega⟩,
        fun i j hij ↦ Nat.add_le_add_right (σ.mono hij) 1⟩
  left_inv σ := by
    by_cases h0 : σ.vec 0 = 0
    · simp only [h0, ↓reduceDIte]
      ext i
      refine Fin.cases ?_ (fun j ↦ by simp) i
      simp [h0]
    · simp only [h0, ↓reduceDIte]
      ext i
      have hpos : 0 < (σ.vec 0).val := Nat.pos_of_ne_zero (fun hv ↦ h0 (Fin.ext hv))
      have hle : (σ.vec 0).val ≤ (σ.vec i).val := σ.mono i.zero_le
      change (σ.vec i).val - 1 + 1 = (σ.vec i).val
      omega
  right_inv x := by
    rcases x with σ | σ
    · have h0 : (Fin.cons (0 : Fin (q + 1)) σ.vec : Fin (k + 1) → Fin (q + 1)) 0 = 0 := rfl
      simp only [h0, ↓reduceDIte]
      exact congrArg Sum.inl (OrderedLetter.ext (funext fun i ↦ by simp))
    · have h0 : (⟨(σ.vec 0).val + 1, by omega⟩ : Fin (q + 1)) ≠ 0 := by
        intro h
        have := congrArg Fin.val h
        simp at this
      simp only [h0, ↓reduceDIte]
      refine congrArg Sum.inr (OrderedLetter.ext (funext fun i ↦ Fin.ext ?_))
      simp

/-- Cardinality of $\Phi_{q,k}$ equals $Q_{q,k} = \binom{k + q - 1}{q - 1}$ for all $q \ge 1$. -/
@[simp]
theorem card_orderedLetter (q k : ℕ) (hq : 1 ≤ q) :
    Fintype.card (OrderedLetter q k) = alphabetSize q k := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  induction q' generalizing k with
  | zero =>
    have : Unique (OrderedLetter 1 k) :=
      { default := ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
        uniq := fun σ ↦ OrderedLetter.ext (funext fun i ↦ Subsingleton.elim _ _) }
    simp [alphabetSize_def]
  | succ q' ihq =>
    induction k with
    | zero =>
      have : Unique (OrderedLetter (q' + 2) 0) :=
        { default := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
          uniq := fun σ ↦ OrderedLetter.ext (funext fun i ↦ Fin.elim0 i) }
      simp [alphabetSize_def]
    | succ k ihk =>
      rw [Fintype.card_congr (orderedLetterSuccEquiv (q' + 1) k), Fintype.card_sum, ihk,
        ihq (k + 1) (Nat.succ_pos q')]
      have h1 : k + (q' + 1 + 1) - 1 = k + q' + 1 := by omega
      have h2 : k + 1 + (q' + 1) - 1 = k + q' + 1 := by omega
      have h3 : k + 1 + (q' + 1 + 1) - 1 = (k + q' + 1) + 1 := by omega
      have h4 : (q' + 1 + 1) - 1 = q' + 1 := by omega
      have h5 : (q' + 1) - 1 = q' := by omega
      simp only [alphabetSize_def]
      rw [h1, h2, h3, h4, h5]
      exact (add_comm _ _).trans (Nat.choose_succ_succ (k + q' + 1) q').symm

/-- Radix encoding $\sigma \mapsto \sum_{i=1}^{q-1} \mathrm{wt}_i(\sigma)(k+1)^{i-1}$. -/
def radixCode (q k : ℕ) (σ : OrderedLetter q k) : ℕ :=
  ∑ i : Fin (q - 1), letterWeight ⟨i.val + 1, by omega⟩ σ.vec * (k + 1) ^ i.val

theorem radixCode_def (q k : ℕ) (σ : OrderedLetter q k) :
    radixCode q k σ =
      ∑ i : Fin (q - 1), letterWeight ⟨i.val + 1, by omega⟩ σ.vec * (k + 1) ^ i.val :=
  rfl

private lemma monotone_eq_of_letterWeight_eq {q k : ℕ} {σ₁ σ₂ : OrderedLetter q k}
    (hw : ∀ a : Fin q, letterWeight a σ₁.vec = letterWeight a σ₂.vec) : σ₁ = σ₂ := by
  ext j
  have hle_card : ∀ x : Fin q,
      (Finset.univ.filter fun t : Fin k ↦ σ₁.vec t ≤ x).card =
        (Finset.univ.filter fun t : Fin k ↦ σ₂.vec t ≤ x).card := by
    intro x
    have hsplit : ∀ (σ : OrderedLetter q k),
        (Finset.univ.filter fun t : Fin k ↦ σ.vec t ≤ x).card =
          ∑ a ∈ Finset.Iic x, letterWeight a σ.vec := by
      intro σ
      simp only [letterWeight_def, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases htx : σ.vec t ≤ x
      · simp only [htx, ↓reduceIte]
        rw [Finset.sum_eq_single (σ.vec t)]
        · simp
        · intro a _ hne
          simp [hne.symm]
        · intro hnot
          exact False.elim (hnot (Finset.mem_Iic.mpr htx))
      · simp only [htx, ↓reduceIte]
        refine (Finset.sum_eq_zero fun a ha ↦ ?_).symm
        have hne : σ.vec t ≠ a := fun h ↦ htx (h ▸ Finset.mem_Iic.mp ha)
        simp [hne]
    rw [hsplit σ₁, hsplit σ₂]
    exact Finset.sum_congr rfl fun a _ ↦ hw a
  have hlt_eq : ∀ x : Fin q, (σ₁.vec j ≤ x) ↔ (σ₂.vec j ≤ x) := by
    intro x
    have hcard := hle_card x
    have hmono_iff : ∀ (σ : OrderedLetter q k),
        σ.vec j ≤ x ↔ j.val < (Finset.univ.filter fun t : Fin k ↦ σ.vec t ≤ x).card := by
      intro σ
      set S := Finset.univ.filter (fun t : Fin k ↦ σ.vec t ≤ x)
      have hset : S = Finset.univ.filter (fun t : Fin k ↦ t.val < S.card) := by
        have hS_lt : ∀ t ∈ S, t.val < S.card := by
          intro t ht
          have hsub : Finset.Iic t ⊆ S := fun u hu ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ u,
              (σ.mono (Finset.mem_Iic.mp hu)).trans (Finset.mem_filter.mp ht).2⟩
          simpa [Fin.card_Iic] using Finset.card_le_card hsub
        refine Finset.eq_of_subset_of_card_le (fun t ht ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ t, hS_lt t ht⟩) ?_
        have hinj : Set.InjOn (Fin.val : Fin k → ℕ)
            (Finset.univ.filter (fun t : Fin k ↦ t.val < S.card)) :=
          (Fin.val_injective (n := k)).injOn
        rw [← Finset.card_image_of_injOn hinj]
        calc ((Finset.univ.filter fun t : Fin k ↦ t.val < S.card).image Fin.val).card
            ≤ (Finset.range S.card).card := Finset.card_le_card fun m hm ↦ by
              rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
          _ = S.card := Finset.card_range S.card
      have hmem : j ∈ S ↔ j ∈ Finset.univ.filter (fun t : Fin k ↦ t.val < S.card) := by
        rw [← hset]
      simpa [S] using hmem
    rw [hmono_iff σ₁, hmono_iff σ₂, hcard]
  exact le_antisymm ((hlt_eq (σ₂.vec j)).mpr le_rfl) ((hlt_eq (σ₁.vec j)).mp le_rfl)

private lemma nat_radix_sum_inj {m b : ℕ} (hb : 0 < b) {f g : Fin m → ℕ}
    (hf : ∀ i, f i < b) (hg : ∀ i, g i < b)
    (heq : ∑ i : Fin m, f i * b ^ i.val = ∑ i : Fin m, g i * b ^ i.val) : f = g := by
  induction m with
  | zero => exact funext (fun i ↦ Fin.elim0 i)
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    have hmul : ∀ (h : Fin (m + 1) → ℕ),
        (∑ i : Fin m, h i.succ * b ^ i.succ.val) =
          b * ∑ i : Fin m, h i.succ * b ^ i.val := by
      intro h
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, pow_succ']
      ring
    rw [hmul f, hmul g] at heq
    simp only [Fin.val_zero, pow_zero, mul_one] at heq
    have h0 : f 0 = g 0 := by
      have hmod := congrArg (· % b) heq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0),
        Nat.mod_eq_of_lt (hg 0)] using hmod
    have htail : ∑ i : Fin m, f i.succ * b ^ i.val = ∑ i : Fin m, g i.succ * b ^ i.val :=
      Nat.mul_left_cancel hb (by omega)
    have hsucc := ih (fun i ↦ hf i.succ) (fun i ↦ hg i.succ) htail
    ext i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · exact h0
    · exact congrFun hsucc i'

/-- The radix encoding `radixCode q k` is injective on `OrderedLetter q k` when `1 ≤ q`. -/
theorem radixCode_injective {q k : ℕ} (hq : 1 ≤ q) : Function.Injective (radixCode q k) := by
  intro σ₁ σ₂ heq
  have hw_pos : (fun i : Fin (q - 1) ↦ letterWeight ⟨i.val + 1, by omega⟩ σ₁.vec) =
      (fun i : Fin (q - 1) ↦ letterWeight ⟨i.val + 1, by omega⟩ σ₂.vec) :=
    nat_radix_sum_inj (Nat.succ_pos k)
      (fun i ↦ Nat.lt_succ_of_le (letterWeight_le_length _ _))
      (fun i ↦ Nat.lt_succ_of_le (letterWeight_le_length _ _)) heq
  have hw_all : ∀ a : Fin q, letterWeight a σ₁.vec = letterWeight a σ₂.vec := by
    intro a
    by_cases ha : a.val = 0
    · have ha0 : a = ⟨0, hq⟩ := Fin.ext ha
      subst ha0
      obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
      have hs1 := sum_letterWeight σ₁.vec
      have hs2 := sum_letterWeight σ₂.vec
      have hsum_pos :
          ∑ i : Fin (q - 1), letterWeight ⟨i.val + 1, by omega⟩ σ₁.vec =
            ∑ i : Fin (q - 1), letterWeight ⟨i.val + 1, by omega⟩ σ₂.vec :=
        Finset.sum_congr rfl fun i _ ↦ congrFun hw_pos i
      have hsplit : ∀ σ : OrderedLetter q k,
          ∑ c : Fin q, letterWeight c σ.vec =
            letterWeight ⟨0, hq⟩ σ.vec +
              ∑ i : Fin (q - 1), letterWeight ⟨i.val + 1, by omega⟩ σ.vec := by
        intro σ
        let e : Option (Fin (q - 1)) ≃ Fin q :=
          { toFun := fun o ↦ match o with
              | none => ⟨0, hq⟩
              | some i => ⟨i.val + 1, by omega⟩
            invFun := fun b ↦ if hb : b.val = 0 then none else some ⟨b.val - 1, by omega⟩
            left_inv := fun o ↦ match o with
              | none => rfl
              | some i => by simp
            right_inv := fun b ↦ by
              by_cases hb : b.val = 0
              · simp [hb, Fin.ext_iff]
              · simp [hb, Fin.ext_iff]; omega }
        rw [← Equiv.sum_comp e (fun c ↦ letterWeight c σ.vec), Fintype.sum_option]
        rfl
      rw [hsplit σ₁] at hs1
      rw [hsplit σ₂] at hs2
      omega
    · let i : Fin (q - 1) := ⟨a.val - 1, by omega⟩
      have hi : (⟨i.val + 1, by omega⟩ : Fin q) = a := Fin.ext (by simp [i]; omega)
      simpa [hi] using congrFun hw_pos i
  exact monotone_eq_of_letterWeight_eq hw_all

/-- Image $\mathcal{A}_{q,k}$ of `radixCode q k` in $\mathbb{N}$. -/
def radixImage (q k : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (OrderedLetter q k)).image (radixCode q k)

private lemma exists_orderedLetter_of_counts {q k : ℕ} (hq : 1 ≤ q) (c : Fin q → ℕ)
    (hc : ∑ a : Fin q, c a = k) :
    ∃ σ : OrderedLetter q k, ∀ a : Fin q, letterWeight a σ.vec = c a := by
  let prefixSum : Fin q → ℕ := fun a ↦ ∑ b ∈ Finset.Iic a, c b
  have hprefix_mono : Monotone prefixSum := fun a b hab ↦
    Finset.sum_le_sum_of_subset (fun d hd ↦ Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hd).trans hab))
  have hlast : prefixSum ⟨q - 1, by omega⟩ = k := by
    have huniv : Finset.Iic (⟨q - 1, by omega⟩ : Fin q) = Finset.univ := by
      ext b; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]; omega
    simpa [prefixSum, huniv] using hc
  let S (j : Fin k) : Finset (Fin q) := Finset.univ.filter fun b : Fin q ↦ j.val < prefixSum b
  have hSne (j : Fin k) : (S j).Nonempty :=
    ⟨⟨q - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hlast]; exact j.isLt⟩⟩
  let v : Fin k → Fin q := fun j ↦ (S j).min' (hSne j)
  have hv_le_iff (j : Fin k) (b : Fin q) : v j ≤ b ↔ j.val < prefixSum b := by
    constructor
    · intro hvb
      have hmem := Finset.min'_mem (S j) (hSne j)
      exact lt_of_lt_of_le (Finset.mem_filter.mp hmem).2 (hprefix_mono hvb)
    · intro hjb
      exact Finset.min'_le (S j) b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hjb⟩)
  refine ⟨⟨v, fun j₁ j₂ hij ↦
    (hv_le_iff j₁ (v j₂)).mpr (lt_of_le_of_lt hij ((hv_le_iff j₂ (v j₂)).mp le_rfl))⟩, ?_⟩
  intro a
  by_cases ha : a.val = 0
  · have ha0 : a = ⟨0, hq⟩ := Fin.ext ha
    subst ha0
    have hpref0 : prefixSum ⟨0, hq⟩ = c ⟨0, hq⟩ := by
      have hset : Finset.Iic (⟨0, hq⟩ : Fin q) = {⟨0, hq⟩} := by
        ext b; simp [Fin.le_def, Fin.ext_iff]
      simp [prefixSum, hset]
    have heq_iff (j : Fin k) : v j = ⟨0, hq⟩ ↔ j.val < c ⟨0, hq⟩ := by
      have h0_le : v j = ⟨0, hq⟩ ↔ v j ≤ ⟨0, hq⟩ :=
        ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (Fin.le_def.mpr (Nat.zero_le _))⟩
      rw [h0_le, hv_le_iff, hpref0]
    rw [letterWeight_def]
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ v j = ⟨0, hq⟩) =
        Finset.univ.filter (fun j : Fin k ↦ j.val < c ⟨0, hq⟩) := by
      ext j; simp [heq_iff j]
    rw [hfilt]
    rw [← Finset.card_image_of_injOn (Fin.val_injective.injOn)]
    have himg : (Finset.univ.filter (fun j : Fin k ↦ j.val < c ⟨0, hq⟩)).image Fin.val =
        Finset.range (c ⟨0, hq⟩) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hm
        have hle_k : c ⟨0, hq⟩ ≤ k := by
          have := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (c x)) (Finset.mem_univ ⟨0, hq⟩)
          omega
        exact ⟨⟨m, lt_of_lt_of_le hm hle_k⟩, hm, rfl⟩
    rw [himg, Finset.card_range]
  · let prev : Fin q := ⟨a.val - 1, by omega⟩
    have hprev_lt : prev < a := Fin.lt_def.mpr (by simp [prev]; omega)
    have hpref_split : prefixSum a = prefixSum prev + c a := by
      have hIic : Finset.Iic a = insert a (Finset.Iic prev) := by
        ext b; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, prev]; omega
      have hnot : a ∉ Finset.Iic prev := by
        simp only [Finset.mem_Iic, Fin.le_def, prev]; omega
      simp only [prefixSum, hIic, Finset.sum_insert hnot]
      ring
    have heq_iff (j : Fin k) : v j = a ↔ prefixSum prev ≤ j.val ∧ j.val < prefixSum a := by
      have ha_iff : v j = a ↔ v j ≤ a ∧ ¬ (v j ≤ prev) := by
        constructor
        · rintro rfl; exact ⟨le_rfl, not_le_of_gt hprev_lt⟩
        · rintro ⟨hle, hnle⟩
          have hlt : prev < v j := lt_of_not_ge hnle
          exact le_antisymm hle (Fin.le_def.mpr (by
            have h1 : prev.val < (v j).val := hlt
            change a.val - 1 < (v j).val at h1
            omega))
      rw [ha_iff, hv_le_iff, hv_le_iff, not_lt]
      tauto
    rw [letterWeight_def]
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ v j = a) =
        Finset.univ.filter (fun j : Fin k ↦ prefixSum prev ≤ j.val ∧ j.val < prefixSum a) := by
      ext j; simp [heq_iff j]
    rw [hfilt]
    rw [← Finset.card_image_of_injOn (Fin.val_injective.injOn)]
    have himg : (Finset.univ.filter
        (fun j : Fin k ↦ prefixSum prev ≤ j.val ∧ j.val < prefixSum a)).image Fin.val =
        Finset.Ico (prefixSum prev) (prefixSum a) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro ⟨hm1, hm2⟩
        have hle_last : a ≤ ⟨q - 1, by omega⟩ := Fin.le_def.mpr (by change a.val ≤ q - 1; omega)
        have hle_k : prefixSum a ≤ k := by simpa [hlast] using hprefix_mono hle_last
        exact ⟨⟨m, lt_of_lt_of_le hm2 hle_k⟩, ⟨hm1, hm2⟩, rfl⟩
    rw [himg, Nat.card_Ico, hpref_split, Nat.add_sub_cancel_left]

theorem mem_radixImage_iff {q k m : ℕ} (hq : 1 ≤ q) :
    m ∈ radixImage q k ↔
      ∃ n : Fin (q - 1) → ℕ, (∑ i, n i ≤ k) ∧ m = ∑ i, n i * (k + 1) ^ i.val := by
  constructor
  · intro hm
    rcases Finset.mem_image.mp hm with ⟨σ, _, rfl⟩
    refine ⟨fun i ↦ letterWeight ⟨i.val + 1, by omega⟩ σ.vec, ?_, ?_⟩
    · have hsum := sum_letterWeight σ.vec
      let e : Option (Fin (q - 1)) ≃ Fin q :=
        { toFun := fun o ↦ match o with
            | none => ⟨0, hq⟩
            | some i => ⟨i.val + 1, by omega⟩
          invFun := fun b ↦ if hb : b.val = 0 then none else some ⟨b.val - 1, by omega⟩
          left_inv := fun o ↦ match o with
            | none => rfl
            | some i => by simp
          right_inv := fun b ↦ by
            by_cases hb : b.val = 0
            · simp [hb, Fin.ext_iff]
            · simp [hb, Fin.ext_iff]; omega }
      rw [← Equiv.sum_comp e (fun c ↦ letterWeight c σ.vec), Fintype.sum_option] at hsum
      exact Nat.le.intro (by rw [add_comm]; exact hsum)
    · rw [radixCode_def]
  · rintro ⟨n, hsum, rfl⟩
    let c0 : ℕ := k - ∑ i : Fin (q - 1), n i
    let c : Fin q → ℕ := fun a ↦ if ha : a.val = 0 then c0 else n ⟨a.val - 1, by omega⟩
    have hcsum : ∑ a : Fin q, c a = k := by
      let e : Option (Fin (q - 1)) ≃ Fin q :=
        { toFun := fun o ↦ match o with
            | none => ⟨0, hq⟩
            | some i => ⟨i.val + 1, by omega⟩
          invFun := fun b ↦ if hb : b.val = 0 then none else some ⟨b.val - 1, by omega⟩
          left_inv := fun o ↦ match o with
            | none => rfl
            | some i => by simp
          right_inv := fun b ↦ by
            by_cases hb : b.val = 0
            · simp [hb, Fin.ext_iff]
            · simp [hb, Fin.ext_iff]; omega }
      rw [← Equiv.sum_comp e c, Fintype.sum_option]
      have h0 : c (e none) = c0 := by simp [c, e]
      have h1 : ∑ i : Fin (q - 1), c (e (some i)) = ∑ i : Fin (q - 1), n i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [c, e]
      rw [h0, h1]
      dsimp only [c0]
      omega
    obtain ⟨σ, hσ⟩ := exists_orderedLetter_of_counts hq c hcsum
    refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, ?_⟩
    simp only [radixCode_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hσ, c]

/-- Cardinality of $\mathcal{A}_{q,k}$ equals $Q_{q,k}$. -/
@[simp]
theorem card_radixImage (q k : ℕ) (hq : 1 ≤ q) : (radixImage q k).card = alphabetSize q k := by
  rw [radixImage, Finset.card_image_of_injective _ (radixCode_injective hq), Finset.card_univ,
    card_orderedLetter q k hq]

/-- Canonical bijection $\Phi_{q,k} \simeq \Sigma_{Q_{q,k}}$ via the lexicographic order on
$\mathcal{A}_{q,k}$. -/
noncomputable def orderedLetterEquivFin (q k : ℕ) (hq : 1 ≤ q) :
    OrderedLetter q k ≃ Fin (alphabetSize q k) :=
  let iso := (radixImage q k).orderIsoOfFin (card_radixImage q k hq)
  { toFun := fun σ ↦
      iso.symm ⟨radixCode q k σ, Finset.mem_image_of_mem (radixCode q k) (Finset.mem_univ σ)⟩
    invFun := fun a ↦ by
      have ha :
          ((iso a : ℕ)) ∈ (Finset.univ : Finset (OrderedLetter q k)).image (radixCode q k) :=
        (iso a).2
      exact Classical.choose (Finset.mem_image.mp ha)
    left_inv := fun σ ↦ by
      classical
      let y : ↥(radixImage q k) :=
        ⟨radixCode q k σ, Finset.mem_image_of_mem (radixCode q k) (Finset.mem_univ σ)⟩
      have ha :
          ((iso (iso.symm y) : ℕ)) ∈
            (Finset.univ : Finset (OrderedLetter q k)).image (radixCode q k) :=
        (iso (iso.symm y)).2
      have hspec := Classical.choose_spec (Finset.mem_image.mp ha)
      apply radixCode_injective hq
      exact hspec.2.trans (congrArg Subtype.val (iso.apply_symm_apply y))
    right_inv := fun a ↦ by
      classical
      have ha :
          ((iso a : ℕ)) ∈ (Finset.univ : Finset (OrderedLetter q k)).image (radixCode q k) :=
        (iso a).2
      have hspec := Classical.choose_spec (Finset.mem_image.mp ha)
      apply iso.injective
      exact (iso.apply_symm_apply _).trans (Subtype.ext hspec.2) }

@[simp]
theorem orderedLetterEquivFin_apply {q k : ℕ} (hq : 1 ≤ q) (σ : OrderedLetter q k) :
    ((radixImage q k).orderEmbOfFin (card_radixImage q k hq)) (orderedLetterEquivFin q k hq σ) =
      radixCode q k σ := by
  simp only [orderedLetterEquivFin]
  set iso := (radixImage q k).orderIsoOfFin (card_radixImage q k hq)
  change (iso (iso.symm ⟨radixCode q k σ,
    Finset.mem_image_of_mem (radixCode q k) (Finset.mem_univ σ)⟩)).1 = radixCode q k σ
  simp

theorem radixCode_orderedLetterEquivFin_symm {q k : ℕ} (hq : 1 ≤ q)
    (a : Fin (alphabetSize q k)) :
    radixCode q k ((orderedLetterEquivFin q k hq).symm a) =
      ((radixImage q k).orderEmbOfFin (card_radixImage q k hq)) a := by
  simpa using (orderedLetterEquivFin_apply hq ((orderedLetterEquivFin q k hq).symm a)).symm

/-- When $q = 2$, the canonical bijection sends $\sigma \in \Phi_{2,k}$ to
$\mathrm{wt}_1(\sigma)$. -/
@[simp]
theorem orderedLetterEquivFin_two (k : ℕ) (σ : OrderedLetter 2 k) :
    (orderedLetterEquivFin 2 k (by decide) σ).val = letterWeight 1 σ.vec := by
  have hrad : radixCode 2 k σ = letterWeight 1 σ.vec := by
    rw [radixCode_def, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro i _ hi; exfalso; exact hi (Fin.ext (by have := i.isLt; omega))
    · simp
  have himg : radixImage 2 k = Finset.range (k + 1) := by
    ext m
    rw [mem_radixImage_iff (by decide)]
    simp only [Finset.mem_range]
    constructor
    · rintro ⟨n, hle, rfl⟩
      have h0 := Finset.single_le_sum (f := fun i : Fin (2 - 1) ↦ n i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, by omega⟩)
      have hsum1 : ∑ i : Fin (2 - 1), n i * (k + 1) ^ i.val = n ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro i _ hi; exfalso; exact hi (Fin.ext (by have := i.isLt; omega))
        · simp
      rw [hsum1]
      omega
    · intro hm
      refine ⟨fun _ ↦ m, ?_, ?_⟩
      · rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · omega
        · intro i _ hi; exfalso; exact hi (Fin.ext (by have := i.isLt; omega))
        · simp
      · rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro i _ hi; exfalso; exact hi (Fin.ext (by have := i.isLt; omega))
        · simp
  have h1 := orderedLetterEquivFin_apply (by decide : 1 ≤ 2) σ
  rw [hrad] at h1
  have hpos : ∀ idx : Fin (alphabetSize 2 k),
      ((radixImage 2 k).orderEmbOfFin (card_radixImage 2 k (by decide))) idx = idx.val := by
    intro idx
    set f := (radixImage 2 k).orderEmbOfFin (card_radixImage 2 k (by decide))
    have hemb : StrictMono f := f.strictMono
    have hmem : ∀ i : Fin (alphabetSize 2 k), f i < k + 1 := fun i ↦ by
      rw [← Finset.mem_range, ← himg]
      exact Finset.orderEmbOfFin_mem _ _ i
    have hlower : ∀ i : Fin (alphabetSize 2 k), i.val ≤ f i := by
      intro i
      induction hn : i.val generalizing i with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        let j : Fin (alphabetSize 2 k) := ⟨m, by have := i.isLt; omega⟩
        have hlt_ji : j < i := Fin.lt_def.mpr (by simp [j, hn])
        have h1' := ih j rfl
        have h2' := hemb hlt_ji
        omega
    have hupper : ∀ i : Fin (alphabetSize 2 k), f i ≤ i.val := by
      intro i
      have hcard : alphabetSize 2 k = k + 1 := alphabetSize_two k
      suffices ∀ d : ℕ, ∀ i : Fin (alphabetSize 2 k), alphabetSize 2 k - 1 - i.val = d →
          f i ≤ i.val from
        this (alphabetSize 2 k - 1 - i.val) i rfl
      intro d
      induction d with
      | zero =>
        intro i hi
        have := hmem i
        omega
      | succ d ih =>
        intro i hi
        let j : Fin (alphabetSize 2 k) := ⟨i.val + 1, by omega⟩
        have hj_val : j.val = i.val + 1 := rfl
        have hij : i < j := Fin.lt_def.mpr (by simp [j])
        have hj := ih j (by simp [j]; omega)
        have h2' := hemb hij
        omega
    exact le_antisymm (hupper idx) (hlower idx)
  rw [hpos] at h1
  exact h1

end OrderedLetters

/-! ### 2. Sequences, rows, matrix view, and deletion subsequences -/

section Sequences

/-- Ordered composite sequences $\Phi_{q,k}^n$ of length $n$. -/
abbrev OrderedSeq (q k n : ℕ) : Type := Fin n → OrderedLetter q k

/-- The $i$-th row $\mathbf{s}_i \in \Sigma_q^n$ of a sequence $\mathbf{s} \in \Phi_{q,k}^n$. -/
def seqRow {q k n : ℕ} (s : OrderedSeq q k n) (i : Fin k) : Fin n → Fin q :=
  fun j ↦ (s j).vec i

@[simp, grind =]
theorem seqRow_apply {q k n : ℕ} (s : OrderedSeq q k n) (i : Fin k) (j : Fin n) :
    seqRow s i j = (s j).vec i :=
  rfl

theorem seqRow_mono {q k n : ℕ} (s : OrderedSeq q k n) {i₁ i₂ : Fin k} (h : i₁ ≤ i₂) (j : Fin n) :
    seqRow s i₁ j ≤ seqRow s i₂ j :=
  (s j).mono h

/-- Extensionality for `OrderedSeq` via row equality. -/
theorem OrderedSeq.ext_rows {q k n : ℕ} {s₁ s₂ : OrderedSeq q k n}
    (h : ∀ i : Fin k, seqRow s₁ i = seqRow s₂ i) : s₁ = s₂ := by
  funext j
  ext i
  exact congrArg Fin.val (congrFun (h i) j)

/-- Matrix equivalence: $\Phi_{q,k}^n$ matches $k \times n$ matrices with nondecreasing columns. -/
def orderedSeqEquivMatrix (q k n : ℕ) :
    OrderedSeq q k n ≃ {M : Fin k → Fin n → Fin q // ∀ j : Fin n, Monotone (fun i ↦ M i j)} where
  toFun s := ⟨fun i j ↦ seqRow s i j, fun j _ _ h ↦ (s j).mono h⟩
  invFun M j := ⟨fun i ↦ M.1 i j, M.2 j⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

/-- Sequence equivalence $\Phi_{q,k}^n \simeq \Sigma_{Q_{q,k}}^n$. -/
noncomputable def orderedSeqEquivWord (q k n : ℕ) (hq : 1 ≤ q) :
    OrderedSeq q k n ≃ (Fin n → Fin (alphabetSize q k)) :=
  Equiv.piCongrRight fun _ ↦ orderedLetterEquivFin q k hq

@[simp]
theorem orderedSeqEquivWord_apply {q k n : ℕ} (hq : 1 ≤ q) (s : OrderedSeq q k n) (j : Fin n) :
    orderedSeqEquivWord q k n hq s j = orderedLetterEquivFin q k hq (s j) :=
  rfl

/-- Validity of a column vector $\sigma \in \Sigma_q^k$ (nondecreasing coordinates). -/
def isValidCol {q k : ℕ} (col : Fin k → Fin q) : Prop :=
  Monotone col

theorem isValidCol_def {q k : ℕ} (col : Fin k → Fin q) : isValidCol col ↔ Monotone col :=
  Iff.rfl

/-- Subsequence predicate: `y : Fin m → α` is obtained from `x : Fin n → α` by preserving order. -/
def IsSubseqOf {n m : ℕ} {α : Type*} (x : Fin n → α) (y : Fin m → α) : Prop :=
  ∃ f : Fin m ↪o Fin n, y = x ∘ f

theorem isSubseqOf_def {n m : ℕ} {α : Type*} (x : Fin n → α) (y : Fin m → α) :
    IsSubseqOf x y ↔ ∃ f : Fin m ↪o Fin n, y = x ∘ f :=
  Iff.rfl

/-- Characterization of `IsSubseqOf` via `List.Sublist` on `List.ofFn`. -/
theorem isSubseqOf_iff_sublist {n m : ℕ} {α : Type*} (x : Fin n → α) (y : Fin m → α) :
    IsSubseqOf x y ↔ List.Sublist (List.ofFn y) (List.ofFn x) := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨(Fin.castOrderIso (List.length_ofFn (f := x ∘ f))).toOrderEmbedding.trans
      (f.trans (Fin.castOrderIso (List.length_ofFn (f := x)).symm).toOrderEmbedding), fun i ↦ ?_⟩
    rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn, List.getElem_ofFn]
    exact congrArg (fun k : Fin m ↦ x (f k)) (Fin.ext rfl)
  · rintro ⟨e, he⟩
    refine ⟨(Fin.castOrderIso (List.length_ofFn (f := y)).symm).toOrderEmbedding.trans
      (e.trans (Fin.castOrderIso (List.length_ofFn (f := x))).toOrderEmbedding), funext fun i ↦ ?_⟩
    have hi := he (i.cast (List.length_ofFn (f := y)).symm)
    rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn, List.getElem_ofFn] at hi
    exact hi

private lemma orderEmbedding_fin_bounds {m : ℕ} (f : Fin m ↪o Fin (m + 1)) (i : Fin m) :
    i.val ≤ (f i).val ∧ (f i).val ≤ i.val + 1 := by
  constructor
  · induction hn : i.val generalizing i with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      let j : Fin m := ⟨k, by omega⟩
      have hji : j < i := Fin.lt_def.mpr (by simp [j, hn])
      have h1 := ih j rfl
      have h2 := f.strictMono hji
      omega
  · suffices ∀ d : ℕ, ∀ i : Fin m, m - 1 - i.val = d → (f i).val ≤ i.val + 1 from
      this (m - 1 - i.val) i rfl
    intro d
    induction d with
    | zero =>
      intro i hi
      have hlt := (f i).isLt
      omega
    | succ d ih =>
      intro i hi
      let j : Fin m := ⟨i.val + 1, by omega⟩
      have hj_val : j.val = i.val + 1 := rfl
      have hij : i < j := Fin.lt_def.mpr (by simp [j])
      have h1 := ih j (by simp [j]; omega)
      have h2 : (f i).val < (f j).val := f.strictMono hij
      omega

/-- Characterization of single deletion `IsSubseqOf x y` for `y : Fin (n - 1) → α` via
`TauCeti.deleteAt`. -/
theorem isSubseqOf_one_iff_deleteAt {n : ℕ} {α : Type*} (hn : 1 ≤ n)
    (x : Fin n → α) (y : Fin (n - 1) → α) :
    IsSubseqOf x y ↔ ∃ d : Fin n, y = TauCeti.deleteAt x d := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hcard : (Finset.univ \ (Finset.univ.image f)).card = 1 := by
      have hsub : Finset.univ.image f ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Finset.card_image_of_injective _
        f.injective, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      omega
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
    have hd_not : ∀ i : Fin m, f i ≠ d := by
      intro i hi
      have hmem : d ∈ Finset.univ \ (Finset.univ.image f) := hd ▸ Finset.mem_singleton_self d
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    have hfeq : f = d.succAboveOrderEmb := by
      ext i
      rw [Fin.succAboveOrderEmb_apply]
      obtain ⟨hlow, hup⟩ := orderEmbedding_fin_bounds f i
      by_cases hi_lt : i.val < d.val
      · have hi_cs : i.castSucc < d := Fin.lt_def.mpr hi_lt
        rw [Fin.succAbove_of_castSucc_lt _ _ hi_cs]
        rcases eq_or_lt_of_le hlow with h_eq | h_lt
        · exact h_eq.symm
        · exfalso
          have h_all : ∀ t : ℕ, ∀ j : Fin m, j.val = i.val + t → (f j).val = j.val + 1 := by
            intro t
            induction t with
            | zero =>
              intro j hj
              have hjeq : j = i := Fin.ext hj
              rw [hjeq]
              omega
            | succ t ih =>
              intro j hj
              have hjt : i.val + t < m := by have := j.isLt; omega
              let j' : Fin m := ⟨i.val + t, hjt⟩
              have hj'_val : j'.val = i.val + t := rfl
              have h1 := ih j' hj'_val
              have hlt_jj' : j' < j := Fin.lt_def.mpr (by rw [hj'_val, hj]; omega)
              have h2 : (f j').val < (f j).val := f.strictMono hlt_jj'
              have hb' := orderEmbedding_fin_bounds f j
              omega
          have hdm : d.val - 1 < m := by have := d.isLt; omega
          let j0 : Fin m := ⟨d.val - 1, hdm⟩
          have hj0_val : j0.val = i.val + (d.val - 1 - i.val) := by
            change d.val - 1 = i.val + (d.val - 1 - i.val)
            omega
          exact hd_not j0 (Fin.ext (by
            rw [h_all _ j0 hj0_val]
            change d.val - 1 + 1 = d.val
            omega))
      · have hi_ge : d ≤ i.castSucc := Fin.le_def.mpr (not_lt.mp hi_lt)
        rw [Fin.succAbove_of_le_castSucc _ _ hi_ge]
        rcases eq_or_lt_of_le hup with h_eq | h_lt
        · exact h_eq
        · exfalso
          have h_all : ∀ t : ℕ, ∀ j : Fin m, i.val - j.val = t → j ≤ i → (f j).val = j.val := by
            intro t
            induction t with
            | zero =>
              intro j hj hji
              have hji' : j.val ≤ i.val := hji
              have hjeq : j = i := Fin.ext (by omega)
              rw [hjeq]
              omega
            | succ t ih =>
              intro j hj hle'
              have hi_lt_m : i.val < m := i.isLt
              let j' : Fin m := ⟨j.val + 1, by omega⟩
              have hj'_val : j'.val = j.val + 1 := rfl
              have hle_ji : j.val ≤ i.val := hle'
              have h1 := ih j' (by rw [hj'_val]; omega) (Fin.le_def.mpr (by rw [hj'_val]; omega))
              have hlt_jj' : j < j' := Fin.lt_def.mpr (by rw [hj'_val]; omega)
              have h2 : (f j).val < (f j').val := f.strictMono hlt_jj'
              have hb' := orderEmbedding_fin_bounds f j
              omega
          have hi_lt_m : i.val < m := i.isLt
          let j0 : Fin m := ⟨d.val, by omega⟩
          have hj0 : j0 ≤ i := Fin.le_def.mpr (by change d.val ≤ i.val; omega)
          exact hd_not j0 (Fin.ext (by rw [h_all _ j0 rfl hj0]))
    refine ⟨d, funext fun i ↦ ?_⟩
    simp [TauCeti.deleteAt_apply, Fin.deleteIdx_succ, hfeq]
  · rintro ⟨d, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact ⟨d.succAboveOrderEmb, rfl⟩

/-- Deletion ball $\mathcal{D}_t(\mathbf{x})$ of all length-$(n - t)$ subsequences of `x`. -/
noncomputable def delBall {n : ℕ} {α : Type*} [Fintype α] (t : ℕ) (x : Fin n → α) :
    Finset (Fin (n - t) → α) := by
  classical exact Finset.univ.filter (IsSubseqOf x)

@[simp, grind =]
theorem mem_delBall_iff {n t : ℕ} {α : Type*} [Fintype α] (x : Fin n → α)
    (y : Fin (n - t) → α) :
    y ∈ delBall t x ↔ IsSubseqOf x y := by
  classical
  simp [delBall]

end Sequences

/-! ### 3. Composite DNA channel models, valid error balls, and code families -/

section ChannelsAndCodes

/-- Valid substitution ball
$\mathcal{B}_{(e_1,\dots,e_k)}^{(q,k)}(\mathbf{s}) \subseteq \Phi_{q,k}^n$. -/
noncomputable def subBall {q k n : ℕ} (e : Fin k → ℕ) (s : OrderedSeq q k n) :
    Finset (OrderedSeq q k n) := by
  classical
  exact Finset.univ.filter fun y ↦ ∀ i : Fin k, hammingDist (seqRow s i) (seqRow y i) ≤ e i

@[simp, grind =]
theorem mem_subBall_iff {q k n : ℕ} {e : Fin k → ℕ} {s y : OrderedSeq q k n} :
    y ∈ subBall e s ↔ ∀ i : Fin k, hammingDist (seqRow s i) (seqRow y i) ≤ e i := by
  classical
  simp [subBall]

/-- Total valid substitution ball
$\mathcal{B}_e^{(q,k)}(\mathbf{s}) \subseteq \Phi_{q,k}^n$. -/
noncomputable def totalSubBall {q k n : ℕ} (e : ℕ) (s : OrderedSeq q k n) :
    Finset (OrderedSeq q k n) := by
  classical
  exact Finset.univ.filter fun y ↦ ∑ i : Fin k, hammingDist (seqRow s i) (seqRow y i) ≤ e

@[simp, grind =]
theorem mem_totalSubBall_iff {q k n e : ℕ} {s y : OrderedSeq q k n} :
    y ∈ totalSubBall e s ↔ ∑ i : Fin k, hammingDist (seqRow s i) (seqRow y i) ≤ e := by
  classical
  simp [totalSubBall]

/-- An $(e_1, \dots, e_k)$-CECC: no two distinct codewords can yield the same ambient output
$y \in (\Sigma_q^n)^k$ under at most $e_i$ substitutions in row $i$. -/
def IsSubCECC {q k n : ℕ} (e : Fin k → ℕ) (C : Finset (OrderedSeq q k n)) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ y : Fin k → Fin n → Fin q,
    (∀ i : Fin k, hammingDist (seqRow c₁ i) (y i) ≤ e i) →
    (∀ i : Fin k, hammingDist (seqRow c₂ i) (y i) ≤ e i) → c₁ = c₂

/-- A $k$-resolution $e$-CECC: total substitutions across all $k$ rows at most $e$. -/
def IsTotalSubCECC {q k n : ℕ} (e : ℕ) (C : Finset (OrderedSeq q k n)) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ y : Fin k → Fin n → Fin q,
    (∑ i : Fin k, hammingDist (seqRow c₁ i) (y i) ≤ e) →
    (∑ i : Fin k, hammingDist (seqRow c₂ i) (y i) ≤ e) → c₁ = c₂

/-- Disjointness of valid substitution balls for any `(e₁,...,eₖ)`-CECC. -/
theorem pairwiseDisjoint_subBall {q k n : ℕ} {e : Fin k → ℕ} {C : Finset (OrderedSeq q k n)}
    (hC : IsSubCECC e C) :
    (C : Set (OrderedSeq q k n)).PairwiseDisjoint (subBall e) := by
  intro c₁ hc₁ c₂ hc₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  exact hne (hC c₁ hc₁ c₂ hc₂ (seqRow y) (mem_subBall_iff.mp hy₁) (mem_subBall_iff.mp hy₂))

/-- Disjointness of total valid substitution balls for any `e`-CECC. -/
theorem pairwiseDisjoint_totalSubBall {q k n e : ℕ} {C : Finset (OrderedSeq q k n)}
    (hC : IsTotalSubCECC e C) :
    (C : Set (OrderedSeq q k n)).PairwiseDisjoint (totalSubBall e) := by
  intro c₁ hc₁ c₂ hc₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  exact hne (hC c₁ hc₁ c₂ hc₂ (seqRow y) (mem_totalSubBall_iff.mp hy₁)
    (mem_totalSubBall_iff.mp hy₂))

/-- An $(e_1, \dots, e_k)$-CDCC: no two distinct codewords can yield the same tuple of deleted
rows $(y_1, \dots, y_k)$ where $y_i \in \mathcal{D}_{e_i}(\mathbf{c}_i)$. -/
def IsDelCDCC {q k n : ℕ} (e : Fin k → ℕ) (C : Finset (OrderedSeq q k n)) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ y : (i : Fin k) → Fin (n - e i) → Fin q,
    (∀ i : Fin k, IsSubseqOf (seqRow c₁ i) (y i)) →
    (∀ i : Fin k, IsSubseqOf (seqRow c₂ i) (y i)) → c₁ = c₂

/-- Valid deletion ball $\mathcal{B}_{(e_1,\dots,e_k)}^D(\mathbf{s})$ for deletion tuples. -/
noncomputable def delTupleBall {q k n : ℕ} (e : Fin k → ℕ) (s : OrderedSeq q k n) :
    Finset ((i : Fin k) → Fin (n - e i) → Fin q) := by
  classical exact Finset.univ.filter fun y ↦ ∀ i : Fin k, IsSubseqOf (seqRow s i) (y i)

@[simp, grind =]
theorem mem_delTupleBall_iff {q k n : ℕ} {e : Fin k → ℕ} {s : OrderedSeq q k n}
    {y : (i : Fin k) → Fin (n - e i) → Fin q} :
    y ∈ delTupleBall e s ↔ ∀ i : Fin k, IsSubseqOf (seqRow s i) (y i) := by
  classical
  simp [delTupleBall]

/-- An $(e_1, \dots, e_k)$-CDCC is characterized by pairwise disjoint deletion balls. -/
theorem isDelCDCC_iff_pairwiseDisjoint {q k n : ℕ} {e : Fin k → ℕ}
    {C : Finset (OrderedSeq q k n)} :
    IsDelCDCC e C ↔ (C : Set (OrderedSeq q k n)).PairwiseDisjoint (delTupleBall e) := by
  constructor
  · intro hC c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    exact hne (hC c₁ hc₁ c₂ hc₂ y (mem_delTupleBall_iff.mp hy₁) (mem_delTupleBall_iff.mp hy₂))
  · intro hdisj c₁ hc₁ c₂ hc₂ y hy₁ hy₂
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hc₁ hc₂ hne)
      (mem_delTupleBall_iff.mpr hy₁) (mem_delTupleBall_iff.mpr hy₂)

/-- A $k$-resolution $e$-CDCC: total deletions across all $k$ channels equal $e$. -/
def IsTotalDelCDCC {q k n : ℕ} (e : ℕ) (C : Finset (OrderedSeq q k n)) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ d₁ d₂ : Fin k → ℕ,
    (∑ i : Fin k, d₁ i = e) → (∑ i : Fin k, d₂ i = e) →
    (∀ i : Fin k, d₁ i ≤ n) → (∀ i : Fin k, d₂ i ≤ n) →
    ∀ y : Fin k → List (Fin q),
      (∀ i : Fin k, (y i).length = n - d₁ i ∧ List.Sublist (y i) (List.ofFn (seqRow c₁ i))) →
      (∀ i : Fin k, (y i).length = n - d₂ i ∧ List.Sublist (y i) (List.ofFn (seqRow c₂ i))) →
      c₁ = c₂

/-- A $k$-resolution $t$-$(e_1, \dots, e_t)$-CECC: up to $t$ channels introduce substitutions,
with at most $e_j$ substitutions in the $j$-th affected channel. -/
def IsTChannelSubCECC {q k n t : ℕ} (e : Fin t → ℕ) (C : Finset (OrderedSeq q k n)) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ y : Fin k → Fin n → Fin q,
    (∃ (r₁ : ℕ) (hr₁ : r₁ ≤ t) (π₁ : Fin r₁ ↪ Fin k),
      (∀ i : Fin k, i ∉ Set.range π₁ → y i = seqRow c₁ i) ∧
      (∀ j : Fin r₁, hammingDist (seqRow c₁ (π₁ j)) (y (π₁ j)) ≤ e ⟨j.val, by omega⟩)) →
    (∃ (r₂ : ℕ) (hr₂ : r₂ ≤ t) (π₂ : Fin r₂ ↪ Fin k),
      (∀ i : Fin k, i ∉ Set.range π₂ → y i = seqRow c₂ i) ∧
      (∀ j : Fin r₂, hammingDist (seqRow c₂ (π₂ j)) (y (π₂ j)) ≤ e ⟨j.val, by omega⟩)) →
    c₁ = c₂

/-- Simplification of `IsTChannelSubCECC` when $e = (1, \dots, 1)$. -/
theorem isTChannelSubCECC_ones_iff {q k n t : ℕ} (C : Finset (OrderedSeq q k n)) :
    IsTChannelSubCECC (fun _ : Fin t ↦ 1) C ↔
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ y : Fin k → Fin n → Fin q,
        ((Finset.univ.filter fun i : Fin k ↦ seqRow c₁ i ≠ y i).card ≤ t ∧
          ∀ i : Fin k, hammingDist (seqRow c₁ i) (y i) ≤ 1) →
        ((Finset.univ.filter fun i : Fin k ↦ seqRow c₂ i ≠ y i).card ≤ t ∧
          ∀ i : Fin k, hammingDist (seqRow c₂ i) (y i) ≤ 1) →
        c₁ = c₂ := by
  have helper : ∀ (c : OrderedSeq q k n) (y : Fin k → Fin n → Fin q),
      (∃ (r : ℕ) (hr : r ≤ t) (π : Fin r ↪ Fin k),
        (∀ i : Fin k, i ∉ Set.range π → y i = seqRow c i) ∧
        (∀ j : Fin r, hammingDist (seqRow c (π j)) (y (π j)) ≤ 1)) ↔
      ((Finset.univ.filter fun i : Fin k ↦ seqRow c i ≠ y i).card ≤ t ∧
        ∀ i : Fin k, hammingDist (seqRow c i) (y i) ≤ 1) := by
    intro c y
    constructor
    · rintro ⟨r, hr, π, hout, hin⟩
      constructor
      · have hsub :
            Finset.univ.filter (fun i : Fin k ↦ seqRow c i ≠ y i) ⊆ Finset.univ.image π := by
          intro i hi
          by_contra hnot
          have hmem : i ∉ Set.range π := by
            rintro ⟨j, rfl⟩
            exact hnot (Finset.mem_image_of_mem π (Finset.mem_univ j))
          exact (Finset.mem_filter.mp hi).2 (hout i hmem).symm
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_image_le).trans (by simp [hr]))
      · intro i
        by_cases hmem : i ∈ Set.range π
        · rcases hmem with ⟨j, rfl⟩; exact hin j
        · rw [hout i hmem, hammingDist_self]; exact Nat.zero_le 1
    · rintro ⟨hcard, hdist⟩
      set S := Finset.univ.filter (fun i : Fin k ↦ seqRow c i ≠ y i)
      let eS := S.equivFin
      let π : Fin S.card ↪ Fin k := ⟨fun j ↦ (eS.symm j).1, fun a b h ↦
        eS.symm.injective (Subtype.ext h)⟩
      refine ⟨S.card, hcard, π, ?_, fun j ↦ hdist (π j)⟩
      intro i hi
      by_contra hne
      have him : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
      refine hi ⟨eS ⟨i, him⟩, ?_⟩
      change (eS.symm (eS ⟨i, him⟩)).1 = i
      simp
  constructor
  · intro h c₁ hc₁ c₂ hc₂ y hy₁ hy₂
    exact h c₁ hc₁ c₂ hc₂ y ((helper c₁ y).mpr hy₁) ((helper c₂ y).mpr hy₂)
  · intro h c₁ hc₁ c₂ hc₂ y hy₁ hy₂
    exact h c₁ hc₁ c₂ hc₂ y ((helper c₁ y).mp hy₁) ((helper c₂ y).mp hy₂)

/-- A $k$-resolution $t$-$(e_1, \dots, e_t)$-CDCC: up to $t$ channels introduce deletions, with
exact $e_j$ deletions introduced by the $j$-th affected channel. -/
def IsTChannelDelCDCC {q k n t : ℕ} (e : Fin t → ℕ) (C : Finset (OrderedSeq q k n)) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ y : Fin k → List (Fin q),
    (∃ (r₁ : ℕ) (hr₁ : r₁ ≤ t) (π₁ : Fin r₁ ↪ Fin k),
      (∀ i : Fin k, i ∉ Set.range π₁ → y i = List.ofFn (seqRow c₁ i)) ∧
      (∀ j : Fin r₁, List.Sublist (y (π₁ j)) (List.ofFn (seqRow c₁ (π₁ j))) ∧
        e ⟨j.val, by omega⟩ ≤ n ∧ (y (π₁ j)).length = n - e ⟨j.val, by omega⟩)) →
    (∃ (r₂ : ℕ) (hr₂ : r₂ ≤ t) (π₂ : Fin r₂ ↪ Fin k),
      (∀ i : Fin k, i ∉ Set.range π₂ → y i = List.ofFn (seqRow c₂ i)) ∧
      (∀ j : Fin r₂, List.Sublist (y (π₂ j)) (List.ofFn (seqRow c₂ (π₂ j))) ∧
        e ⟨j.val, by omega⟩ ≤ n ∧ (y (π₂ j)).length = n - e ⟨j.val, by omega⟩)) →
    c₁ = c₂

/-- Simplification of `IsTChannelDelCDCC` when $e = (1, \dots, 1)$ and `1 ≤ n`. -/
theorem isTChannelDelCDCC_ones_iff {q k n t : ℕ} (hn : 1 ≤ n) (C : Finset (OrderedSeq q k n)) :
    IsTChannelDelCDCC (fun _ : Fin t ↦ 1) C ↔
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ y : Fin k → List (Fin q),
        ((Finset.univ.filter fun i : Fin k ↦ (y i).length < n).card ≤ t ∧
          ∀ i : Fin k, List.Sublist (y i) (List.ofFn (seqRow c₁ i)) ∧
            ((y i).length = n ∨ (y i).length = n - 1)) →
        ((Finset.univ.filter fun i : Fin k ↦ (y i).length < n).card ≤ t ∧
          ∀ i : Fin k, List.Sublist (y i) (List.ofFn (seqRow c₂ i)) ∧
            ((y i).length = n ∨ (y i).length = n - 1)) →
        c₁ = c₂ := by
  have helper : ∀ (c : OrderedSeq q k n) (y : Fin k → List (Fin q)),
      (∃ (r : ℕ) (hr : r ≤ t) (π : Fin r ↪ Fin k),
        (∀ i : Fin k, i ∉ Set.range π → y i = List.ofFn (seqRow c i)) ∧
        (∀ j : Fin r, List.Sublist (y (π j)) (List.ofFn (seqRow c (π j))) ∧
          1 ≤ n ∧ (y (π j)).length = n - 1)) ↔
      ((Finset.univ.filter fun i : Fin k ↦ (y i).length < n).card ≤ t ∧
        ∀ i : Fin k, List.Sublist (y i) (List.ofFn (seqRow c i)) ∧
          ((y i).length = n ∨ (y i).length = n - 1)) := by
    intro c y
    constructor
    · rintro ⟨r, hr, π, hout, hin⟩
      constructor
      · have hsub : Finset.univ.filter (fun i : Fin k ↦ (y i).length < n) ⊆
            Finset.univ.image π := by
          intro i hi
          by_contra hnot
          have hmem : i ∉ Set.range π := by
            rintro ⟨j, rfl⟩
            exact hnot (Finset.mem_image_of_mem π (Finset.mem_univ j))
          have hlen := congrArg List.length (hout i hmem)
          rw [List.length_ofFn] at hlen
          exact absurd (Finset.mem_filter.mp hi).2 (by omega)
        exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp [hr]))
      · intro i
        by_cases hmem : i ∈ Set.range π
        · rcases hmem with ⟨j, rfl⟩
          exact ⟨(hin j).1, Or.inr (hin j).2.2⟩
        · rw [hout i hmem]
          exact ⟨List.Sublist.refl _, Or.inl (List.length_ofFn)⟩
    · rintro ⟨hcard, hsub⟩
      set S := Finset.univ.filter (fun i : Fin k ↦ (y i).length < n)
      let eS := S.equivFin
      let π : Fin S.card ↪ Fin k := ⟨fun j ↦ (eS.symm j).1, fun a b h ↦
        eS.symm.injective (Subtype.ext h)⟩
      refine ⟨S.card, hcard, π, ?_, fun j ↦ ?_⟩
      · intro i hi
        have hnot_mem : i ∉ S := fun him ↦ by
          refine hi ⟨eS ⟨i, him⟩, ?_⟩
          change (eS.symm (eS ⟨i, him⟩)).1 = i
          simp
        have hge : n ≤ (y i).length :=
          not_lt.mp fun hlt ↦ hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        exact (hsub i).1.eq_of_length_le (by rw [List.length_ofFn]; exact hge)
      · have hjmem : π j ∈ S := (eS.symm j).2
        have hjlt : (y (π j)).length < n := (Finset.mem_filter.mp hjmem).2
        refine ⟨(hsub (π j)).1, hn, ?_⟩
        rcases (hsub (π j)).2 with h_eq | h_sub
        · omega
        · exact h_sub
  constructor
  · intro h c₁ hc₁ c₂ hc₂ y hy₁ hy₂
    exact h c₁ hc₁ c₂ hc₂ y ((helper c₁ y).mpr hy₁) ((helper c₂ y).mpr hy₂)
  · intro h c₁ hc₁ c₂ hc₂ y hy₁ hy₂
    exact h c₁ hc₁ c₂ hc₂ y ((helper c₁ y).mp hy₁) ((helper c₂ y).mp hy₂)

end ChannelsAndCodes

/-! ### 4. Maximum code sizes, redundancy, and Bertrand prime choice -/

section MaximumSizesAndRedundancy

/-- Maximum size $A_{q,k}^S(n; (e_1, \dots, e_k))$ of an $(e_1,\dots,e_k)$-CECC in
$\Phi_{q,k}^n$. -/
noncomputable def maxSubCodeCard (q k n : ℕ) (e : Fin k → ℕ) : ℕ :=
  sSup {m : ℕ | ∃ C : Finset (OrderedSeq q k n), IsSubCECC e C ∧ C.card = m}

private lemma bddAbove_subCodeCard (q k n : ℕ) (e : Fin k → ℕ) :
    BddAbove {m : ℕ | ∃ C : Finset (OrderedSeq q k n), IsSubCECC e C ∧ C.card = m} :=
  ⟨Fintype.card (OrderedSeq q k n), by
    rintro m ⟨C, _, rfl⟩
    exact Finset.card_le_univ C⟩

theorem card_le_maxSubCodeCard {q k n : ℕ} {e : Fin k → ℕ} {C : Finset (OrderedSeq q k n)}
    (hC : IsSubCECC e C) : C.card ≤ maxSubCodeCard q k n e :=
  le_csSup (bddAbove_subCodeCard q k n e) ⟨C, hC, rfl⟩

theorem maxSubCodeCard_le_of_forall {q k n : ℕ} {e : Fin k → ℕ} {M : ℕ}
    (hM : ∀ C : Finset (OrderedSeq q k n), IsSubCECC e C → C.card ≤ M) :
    maxSubCodeCard q k n e ≤ M := by
  refine csSup_le ⟨0, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), Finset.card_empty⟩ ?_
  rintro m ⟨C, hC, rfl⟩
  exact hM C hC

theorem exists_card_eq_maxSubCodeCard (q k n : ℕ) (e : Fin k → ℕ) :
    ∃ C : Finset (OrderedSeq q k n), IsSubCECC e C ∧ C.card = maxSubCodeCard q k n e :=
  Nat.sSup_mem
    ⟨0, show (0 : ℕ) ∈ {m : ℕ | ∃ C : Finset (OrderedSeq q k n), IsSubCECC e C ∧ C.card = m}
      from ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), Finset.card_empty⟩⟩
    (bddAbove_subCodeCard q k n e)

/-- Maximum size $A_{q,k}^S(n; e)$ of a $k$-resolution $e$-CECC in $\Phi_{q,k}^n$. -/
noncomputable def maxTotalSubCodeCard (q k n e : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ C : Finset (OrderedSeq q k n), IsTotalSubCECC e C ∧ C.card = m}

private lemma bddAbove_totalSubCodeCard (q k n e : ℕ) :
    BddAbove {m : ℕ | ∃ C : Finset (OrderedSeq q k n), IsTotalSubCECC e C ∧ C.card = m} :=
  ⟨Fintype.card (OrderedSeq q k n), by
    rintro m ⟨C, _, rfl⟩
    exact Finset.card_le_univ C⟩

theorem card_le_maxTotalSubCodeCard {q k n e : ℕ} {C : Finset (OrderedSeq q k n)}
    (hC : IsTotalSubCECC e C) : C.card ≤ maxTotalSubCodeCard q k n e :=
  le_csSup (bddAbove_totalSubCodeCard q k n e) ⟨C, hC, rfl⟩

theorem maxTotalSubCodeCard_le_of_forall {q k n e M : ℕ}
    (hM : ∀ C : Finset (OrderedSeq q k n), IsTotalSubCECC e C → C.card ≤ M) :
    maxTotalSubCodeCard q k n e ≤ M := by
  refine csSup_le ⟨0, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), Finset.card_empty⟩ ?_
  rintro m ⟨C, hC, rfl⟩
  exact hM C hC

theorem exists_card_eq_maxTotalSubCodeCard (q k n e : ℕ) :
    ∃ C : Finset (OrderedSeq q k n), IsTotalSubCECC e C ∧ C.card = maxTotalSubCodeCard q k n e :=
  Nat.sSup_mem
    ⟨0, show (0 : ℕ) ∈ {m : ℕ | ∃ C : Finset (OrderedSeq q k n), IsTotalSubCECC e C ∧ C.card = m}
      from ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), Finset.card_empty⟩⟩
    (bddAbove_totalSubCodeCard q k n e)

/-- Maximum size $A_{q,k}^D(n; (e_1, \dots, e_k))$ of an $(e_1,\dots,e_k)$-CDCC in
$\Phi_{q,k}^n$. -/
noncomputable def maxDelCodeCard (q k n : ℕ) (e : Fin k → ℕ) : ℕ :=
  sSup {m : ℕ | ∃ C : Finset (OrderedSeq q k n), IsDelCDCC e C ∧ C.card = m}

private lemma bddAbove_delCodeCard (q k n : ℕ) (e : Fin k → ℕ) :
    BddAbove {m : ℕ | ∃ C : Finset (OrderedSeq q k n), IsDelCDCC e C ∧ C.card = m} :=
  ⟨Fintype.card (OrderedSeq q k n), by
    rintro m ⟨C, _, rfl⟩
    exact Finset.card_le_univ C⟩

theorem card_le_maxDelCodeCard {q k n : ℕ} {e : Fin k → ℕ} {C : Finset (OrderedSeq q k n)}
    (hC : IsDelCDCC e C) : C.card ≤ maxDelCodeCard q k n e :=
  le_csSup (bddAbove_delCodeCard q k n e) ⟨C, hC, rfl⟩

theorem maxDelCodeCard_le_of_forall {q k n : ℕ} {e : Fin k → ℕ} {M : ℕ}
    (hM : ∀ C : Finset (OrderedSeq q k n), IsDelCDCC e C → C.card ≤ M) :
    maxDelCodeCard q k n e ≤ M := by
  refine csSup_le ⟨0, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), Finset.card_empty⟩ ?_
  rintro m ⟨C, hC, rfl⟩
  exact hM C hC

theorem exists_card_eq_maxDelCodeCard (q k n : ℕ) (e : Fin k → ℕ) :
    ∃ C : Finset (OrderedSeq q k n), IsDelCDCC e C ∧ C.card = maxDelCodeCard q k n e :=
  Nat.sSup_mem
    ⟨0, show (0 : ℕ) ∈ {m : ℕ | ∃ C : Finset (OrderedSeq q k n), IsDelCDCC e C ∧ C.card = m}
      from ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), Finset.card_empty⟩⟩
    (bddAbove_delCodeCard q k n e)

/-- Redundancy $\log_{Q_{q,k}}\bigl(Q_{q,k}^n / |\mathcal{C}|\bigr)$ of a code $\mathcal{C}$. -/
noncomputable def codeRedundancy (q k n : ℕ) {α : Type*} (C : Finset α) : ℝ :=
  Real.logb (alphabetSize q k : ℝ) ((alphabetSize q k : ℝ) ^ n / (C.card : ℝ))

theorem codeRedundancy_def (q k n : ℕ) {α : Type*} (C : Finset α) :
    codeRedundancy q k n C =
      Real.logb (alphabetSize q k : ℝ) ((alphabetSize q k : ℝ) ^ n / (C.card : ℝ)) :=
  rfl

/-- Redundancy upper bound when `C.card * M ≥ (alphabetSize q k) ^ n`. -/
theorem codeRedundancy_le_logb {q k n : ℕ} {α : Type*} {C : Finset α} {M : ℝ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hC : 0 < C.card) (hM : 0 < M)
    (hbound : (alphabetSize q k : ℝ) ^ n / M ≤ (C.card : ℝ)) :
    codeRedundancy q k n C ≤ Real.logb (alphabetSize q k : ℝ) M := by
  have hQ_gt1 : 1 < alphabetSize q k := by
    rw [← card_orderedLetter q k (by omega)]
    let x0 : OrderedLetter q k := ⟨fun _ ↦ ⟨0, by omega⟩, fun _ _ _ ↦ le_rfl⟩
    let x1 : OrderedLetter q k := ⟨fun _ ↦ ⟨1, by omega⟩, fun _ _ _ ↦ le_rfl⟩
    have hne : x0 ≠ x1 := by
      intro h
      have h01 : (x0.vec ⟨0, hk⟩).val = (x1.vec ⟨0, hk⟩).val :=
        congrArg Fin.val (congrFun (congrArg OrderedLetter.vec h) ⟨0, hk⟩)
      simp [x0, x1] at h01
    exact Fintype.one_lt_card_iff.mpr ⟨x0, x1, hne⟩
  have hbase : (1 : ℝ) < (alphabetSize q k : ℝ) := by exact_mod_cast hQ_gt1
  rw [codeRedundancy_def]
  refine Real.logb_le_logb_of_le hbase (div_pos (pow_pos (by linarith) _) (Nat.cast_pos.mpr hC)) ?_
  exact (div_le_iff₀ (Nat.cast_pos.mpr hC)).mpr
    (by simpa [mul_comm] using (div_le_iff₀ hM).mp hbound)

/-- Minimum prime strictly greater than $m$ (satisfying $m < p < 2m$ when $m \ge 2$ by
Bertrand's postulate). -/
noncomputable def bertrandPrime (m : ℕ) : ℕ := by
  classical exact Nat.find (Nat.exists_infinite_primes (m + 1))

theorem bertrandPrime_prime (m : ℕ) : (bertrandPrime m).Prime := by
  classical
  exact (Nat.find_spec (Nat.exists_infinite_primes (m + 1))).2

theorem lt_bertrandPrime (m : ℕ) : m < bertrandPrime m := by
  classical
  exact (Nat.find_spec (Nat.exists_infinite_primes (m + 1))).1

theorem bertrandPrime_le_of_prime_of_lt {m p : ℕ} (hp : p.Prime) (hmp : m < p) :
    bertrandPrime m ≤ p := by
  classical
  exact Nat.find_min' (Nat.exists_infinite_primes (m + 1)) ⟨hmp, hp⟩

theorem bertrandPrime_lt_two_mul {m : ℕ} (hm : 2 ≤ m) : bertrandPrime m < 2 * m := by
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hle := bertrandPrime_le_of_prime_of_lt hp hmp
  have hne : p ≠ 2 * m := by
    intro heq
    have hdvd : 2 ∣ p := ⟨m, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd
    omega
  omega

end MaximumSizesAndRedundancy

end Papers.arxiv_2602_16406
