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

public import Papers.arxiv_2602_16406.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Code Equivalence for Ordered Composite DNA Codes

Formalization of Section 3 of *Bounds and Constructions of Codes for Ordered Composite DNA
Sequences* (`arXiv:2602.16406v1`): equivalence between code families on $\Phi_{q,k}^n$, channel
reversal equivalence for CECCs and CDCCs, single-channel substitution equivalence via the cyclic
column shift, the valid reversal/identity fragment of single-channel deletion equivalence, and
compiling counterexamples refuting the full claim of Proposition 3.4 and Corollary 3.1(ii).

## Main declarations

* `IsCodeFamilyEquiv`, `isCodeFamilyEquiv_refl`, `isCodeFamilyEquiv_symm`,
  `isCodeFamilyEquiv_trans`, `maxSubCodeCard_eq_of_equiv`, `maxDelCodeCard_eq_of_equiv`:
  code-family equivalence via bijections on $\Phi_{q,k}^n$ and invariance of $A_{q,k}^S$ and
  $A_{q,k}^D$.
* `revLetterEquiv`, `revSeqEquiv`, `isCodeFamilyEquiv_subCECC_rev`,
  `isCodeFamilyEquiv_delCDCC_rev`: channel-reversal bijection and equivalence for CECCs and CDCCs.
* `shiftLetterEquiv`, `shiftSeqEquiv`, `isCodeFamilyEquiv_subCECC_single`: cyclic column-shift
  bijection and single-channel substitution equivalence.
* `isCodeFamilyEquiv_delCDCC_single_of_eq_or_rev`, `maxSubCodeCard_rev`,
  `maxSubCodeCard_single_eq`, `maxDelCodeCard_rev`, `maxDelCodeCard_single_eq_of_eq_or_rev`:
  valid single-channel deletion equivalence for $j \in \{i, k + 1 - i\}$ and Corollary 3.1
  cardinality equalities.
* `proofMapCounterW1`, `proofMapCounterW2`, `not_isDelCDCC_proofMapCounterW`,
  `isDelCDCC_image_proofMapCounterW`, `proofMapCounterU1`, `proofMapCounterU2`,
  `isDelCDCC_proofMapCounterU`, `not_isDelCDCC_image_proofMapCounterU`,
  `shiftSeqEquiv_not_delCDCC_equiv`: failure of `shiftSeqEquiv` to preserve single-channel CDCCs at
  $q = 2, k = 2, n = 4$.
* `maxDelCodeCard_three_three_three_row0_le`, `codeE1_333`,
  `le_maxDelCodeCard_three_three_three_row1`, `maxDelCodeCard_three_three_three_row0_ne_row1`,
  `not_isCodeFamilyEquiv_delCDCC_three_three_three`: sharp upper bound
  $A_{3,3}^D(3; (1,0,0)) \le 364$ and explicit $368$-word $(0,1,0)$-CDCC refuting full
  single-channel deletion equivalence.

## Source correspondence

* `main.tex`, Section 3 (`\label{sec_equiv}`, lines 289–374):
  * Code equivalence definition (lines 296–302): `IsCodeFamilyEquiv`.
  * Proposition 3.1 (`\label{pro_subreverse}`): `isCodeFamilyEquiv_subCECC_rev`.
  * Proposition 3.2 (`\label{pro_subequal}`): `shiftLetterEquiv`, `shiftSeqEquiv`,
    `isCodeFamilyEquiv_subCECC_single`.
  * Proposition 3.3 (`\label{prop_delreverse}`): `isCodeFamilyEquiv_delCDCC_rev`.
  * Proposition 3.4 (`\label{prop_delequal}`): valid fragment
    `isCodeFamilyEquiv_delCDCC_single_of_eq_or_rev`, proof-map counterexamples at
    `(q, k, n) = (2, 2, 4)`, and cardinality counterexample at `(q, k, n) = (3, 3, 3)`.
  * Corollary 3.1: `maxSubCodeCard_rev`, `maxSubCodeCard_single_eq`, `maxDelCodeCard_rev`,
    `maxDelCodeCard_single_eq_of_eq_or_rev`.

## Formalization notes

In `arXiv:2602.16406v1` (Section 3, lines 350–373), Proposition 3.4 and the second half of
Corollary 3.1(ii) hold only when $j = i$ or $j = k + 1 - i$ (1-indexed), and do not hold for
general $i, j \in [k]$. The proof's cyclic column shift $g$ fails to preserve single-channel
deletion-correcting codes in both directions at $q = 2, k = 2, n = 4$, and at
$q = 3, k = 3, n = 3$ we have $A_{3,3}^D(3; (1,0,0)) \le 364 < 368 \le A_{3,3}^D(3; (0,1,0))$.
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset

/-! ### 1. Code family equivalence and subsequence helpers -/

section CodeEquivalence

/-- Two code families `P` and `Q` on $\Phi_{q,k}^n$ are equivalent if there is a bijection
`g : OrderedSeq q k n ≃ OrderedSeq q k n` such that `g` maps `P`-codes into `Q`-codes and `g⁻¹`
maps `Q`-codes back into `P`-codes. -/
def IsCodeFamilyEquiv {q k n : ℕ}
    (P Q : Finset (OrderedSeq q k n) → Prop) : Prop :=
  ∃ g : OrderedSeq q k n ≃ OrderedSeq q k n,
    (∀ C, P C → Q (C.image g)) ∧ (∀ C', Q C' → P (C'.image g.symm))

theorem isCodeFamilyEquiv_def {q k n : ℕ}
    (P Q : Finset (OrderedSeq q k n) → Prop) :
    IsCodeFamilyEquiv P Q ↔
      ∃ g : OrderedSeq q k n ≃ OrderedSeq q k n,
        (∀ C, P C → Q (C.image g)) ∧ (∀ C', Q C' → P (C'.image g.symm)) :=
  Iff.rfl

/-- Characterization of `IsCodeFamilyEquiv` as bidirectional membership preservation along a
bijection `g`. -/
theorem isCodeFamilyEquiv_iff_forall {q k n : ℕ}
    (P Q : Finset (OrderedSeq q k n) → Prop) :
    IsCodeFamilyEquiv P Q ↔
      ∃ g : OrderedSeq q k n ≃ OrderedSeq q k n, ∀ C, P C ↔ Q (C.image g) := by
  rw [isCodeFamilyEquiv_def]
  constructor
  · rintro ⟨g, hPQ, hQP⟩
    refine ⟨g, fun C ↦ ⟨hPQ C, fun hImg ↦ ?_⟩⟩
    have himg_eq : (C.image g).image g.symm = C := by ext c; simp
    simpa [himg_eq] using hQP (C.image g) hImg
  · rintro ⟨g, hiff⟩
    refine ⟨g, fun C hC ↦ (hiff C).mp hC, fun C' hC' ↦ ?_⟩
    have himg_eq : (C'.image g.symm).image g = C' := by ext c; simp
    exact (hiff (C'.image g.symm)).mpr (by simpa [himg_eq] using hC')

/-- Reflexivity of code family equivalence. -/
theorem isCodeFamilyEquiv_refl {q k n : ℕ}
    (P : Finset (OrderedSeq q k n) → Prop) : IsCodeFamilyEquiv P P :=
  ⟨Equiv.refl _, fun _ hC ↦ by simpa using hC, fun _ hC' ↦ by simpa using hC'⟩

/-- Symmetry of code family equivalence. -/
theorem isCodeFamilyEquiv_symm {q k n : ℕ}
    {P Q : Finset (OrderedSeq q k n) → Prop}
    (h : IsCodeFamilyEquiv P Q) : IsCodeFamilyEquiv Q P := by
  rcases (isCodeFamilyEquiv_def P Q).mp h with ⟨g, hPQ, hQP⟩
  exact (isCodeFamilyEquiv_def Q P).mpr ⟨g.symm, hQP, hPQ⟩

/-- Transitivity of code family equivalence. -/
theorem isCodeFamilyEquiv_trans {q k n : ℕ}
    {P Q R : Finset (OrderedSeq q k n) → Prop}
    (h₁ : IsCodeFamilyEquiv P Q) (h₂ : IsCodeFamilyEquiv Q R) :
    IsCodeFamilyEquiv P R := by
  rcases (isCodeFamilyEquiv_def P Q).mp h₁ with ⟨g₁, h₁₂, h₂₁⟩
  rcases (isCodeFamilyEquiv_def Q R).mp h₂ with ⟨g₂, h₂₃, h₃₂⟩
  refine (isCodeFamilyEquiv_def P R).mpr ⟨g₁.trans g₂, fun C hC ↦ ?_, fun C'' hC'' ↦ ?_⟩
  · simpa [Finset.image_image] using h₂₃ (C.image g₁) (h₁₂ C hC)
  · simpa [Finset.image_image] using h₂₁ (C''.image g₂.symm) (h₃₂ C'' hC'')

/-- Equivalent CECC families have equal maximum code sizes. -/
theorem maxSubCodeCard_eq_of_equiv {q k n : ℕ} {e₁ e₂ : Fin k → ℕ}
    (h : IsCodeFamilyEquiv (IsSubCECC (q := q) (k := k) (n := n) e₁) (IsSubCECC e₂)) :
    maxSubCodeCard q k n e₁ = maxSubCodeCard q k n e₂ := by
  rcases (isCodeFamilyEquiv_def _ _).mp h with ⟨g, h₁₂, h₂₁⟩
  apply le_antisymm
  · obtain ⟨C₁, hC₁, hcard₁⟩ := exists_card_eq_maxSubCodeCard q k n e₁
    rw [← hcard₁, ← Finset.card_image_of_injective C₁ g.injective]
    exact card_le_maxSubCodeCard (h₁₂ C₁ hC₁)
  · obtain ⟨C₂, hC₂, hcard₂⟩ := exists_card_eq_maxSubCodeCard q k n e₂
    rw [← hcard₂, ← Finset.card_image_of_injective C₂ g.symm.injective]
    exact card_le_maxSubCodeCard (h₂₁ C₂ hC₂)

/-- Equivalent CDCC families have equal maximum code sizes. -/
theorem maxDelCodeCard_eq_of_equiv {q k n : ℕ} {e₁ e₂ : Fin k → ℕ}
    (h : IsCodeFamilyEquiv (IsDelCDCC (q := q) (k := k) (n := n) e₁) (IsDelCDCC e₂)) :
    maxDelCodeCard q k n e₁ = maxDelCodeCard q k n e₂ := by
  rcases (isCodeFamilyEquiv_def _ _).mp h with ⟨g, h₁₂, h₂₁⟩
  apply le_antisymm
  · obtain ⟨C₁, hC₁, hcard₁⟩ := exists_card_eq_maxDelCodeCard q k n e₁
    rw [← hcard₁, ← Finset.card_image_of_injective C₁ g.injective]
    exact card_le_maxDelCodeCard (h₁₂ C₁ hC₁)
  · obtain ⟨C₂, hC₂, hcard₂⟩ := exists_card_eq_maxDelCodeCard q k n e₂
    rw [← hcard₂, ← Finset.card_image_of_injective C₂ g.symm.injective]
    exact card_le_maxDelCodeCard (h₂₁ C₂ hC₂)

private lemma orderEmbedding_fin_eq_id {n : ℕ} (f : Fin n ↪o Fin n) (i : Fin n) : f i = i := by
  have hlow : ∀ t : Fin n, t.val ≤ (f t).val := by
    intro t
    induction hn : t.val generalizing t with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      let prev : Fin n := ⟨m, by omega⟩
      have hlt : prev < t := Fin.lt_def.mpr (by simp [prev, hn])
      have h1 : m ≤ (f prev).val := ih prev rfl
      have h2 : (f prev).val < (f t).val := f.strictMono hlt
      omega
  have hup : ∀ d : ℕ, ∀ t : Fin n, n - 1 - t.val = d → (f t).val ≤ t.val := by
    intro d
    induction d with
    | zero =>
      intro t ht
      have hlt := (f t).isLt
      omega
    | succ d ih =>
      intro t ht
      let nxt : Fin n := ⟨t.val + 1, by omega⟩
      have hlt : t < nxt := Fin.lt_def.mpr (by simp [nxt])
      have h1 : (f nxt).val ≤ t.val + 1 := ih nxt (by simp [nxt]; omega)
      have h2 : (f t).val < (f nxt).val := f.strictMono hlt
      omega
  exact Fin.ext (le_antisymm (hup (n - 1 - i.val) i rfl) (hlow i))

private lemma isSubseqOf_zero_eq {n : ℕ} {α : Type*} {x y : Fin n → α}
    (h : IsSubseqOf x y) : x = y := by
  rcases (isSubseqOf_def x y).mp h with ⟨f, rfl⟩
  ext i
  exact congrArg x (orderEmbedding_fin_eq_id f i).symm

private lemma isSubseqOf_cast {n m₁ m₂ : ℕ} {α : Type*} (hm : m₁ = m₂)
    {x : Fin n → α} {y : Fin m₁ → α} (h : IsSubseqOf x y) :
    IsSubseqOf x (fun t : Fin m₂ ↦ y (t.cast hm.symm)) := by
  rcases (isSubseqOf_def x y).mp h with ⟨f, rfl⟩
  refine (isSubseqOf_def _ _).mpr ⟨(Fin.castOrderIso hm.symm).toOrderEmbedding.trans f, ?_⟩
  ext t
  rfl

private lemma isSubseqOf_self_cast {n m : ℕ} {α : Type*} (hm : m = n) (x : Fin n → α) :
    IsSubseqOf x (fun t : Fin m ↦ x (t.cast hm)) :=
  (isSubseqOf_def _ _).mpr ⟨(Fin.castOrderIso hm).toOrderEmbedding, rfl⟩

private lemma isSubseqOf_comp {n m : ℕ} {α β : Type*} (φ : α → β)
    {x : Fin n → α} {y : Fin m → α} (h : IsSubseqOf x y) :
    IsSubseqOf (φ ∘ x) (φ ∘ y) := by
  rcases (isSubseqOf_def x y).mp h with ⟨f, rfl⟩
  exact (isSubseqOf_def _ _).mpr ⟨f, rfl⟩

private lemma isSubseqOf_succ_iff {m : ℕ} {α : Type*} (x : Fin (m + 1) → α) (y : Fin m → α) :
    IsSubseqOf x y ↔ ∃ d : Fin (m + 1), ∀ i : Fin m, y i = x (d.succAbove i) := by
  rw [isSubseqOf_one_iff_deleteAt (Nat.succ_pos m)]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d, fun i ↦ by simp [TauCeti.deleteAt_apply]⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, funext fun i ↦ by simpa [TauCeti.deleteAt_apply] using hd i⟩

end CodeEquivalence

/-! ### 2. Channel-reversal equivalence (Propositions 3.1 and 3.3) -/

section ReversalEquivalence

/-- Letter-level channel reversal $\sigma \mapsto [q-1-\sigma_k, \dots, q-1-\sigma_1]^\top$ on
$\Phi_{q,k}$. -/
def revLetterEquiv (q k : ℕ) : OrderedLetter q k ≃ OrderedLetter q k where
  toFun σ :=
    ⟨fun i ↦ Fin.rev (σ.vec (Fin.rev i)), fun i₁ i₂ h ↦ by
      have hrev : Fin.rev i₂ ≤ Fin.rev i₁ := Fin.le_def.mpr (by
        simp only [Fin.val_rev]
        have hi : i₁.val ≤ i₂.val := h
        omega)
      have hmono := σ.mono hrev
      exact Fin.le_def.mpr (by
        simp only [Fin.val_rev]
        have hv : (σ.vec (Fin.rev i₂)).val ≤ (σ.vec (Fin.rev i₁)).val := hmono
        omega)⟩
  invFun σ :=
    ⟨fun i ↦ Fin.rev (σ.vec (Fin.rev i)), fun i₁ i₂ h ↦ by
      have hrev : Fin.rev i₂ ≤ Fin.rev i₁ := Fin.le_def.mpr (by
        simp only [Fin.val_rev]
        have hi : i₁.val ≤ i₂.val := h
        omega)
      have hmono := σ.mono hrev
      exact Fin.le_def.mpr (by
        simp only [Fin.val_rev]
        have hv : (σ.vec (Fin.rev i₂)).val ≤ (σ.vec (Fin.rev i₁)).val := hmono
        omega)⟩
  left_inv σ := by
    ext i
    simp
  right_inv σ := by
    ext i
    simp

@[simp]
theorem revLetterEquiv_apply (q k : ℕ) (σ : OrderedLetter q k) (i : Fin k) :
    (revLetterEquiv q k σ).vec i = Fin.rev (σ.vec (Fin.rev i)) :=
  rfl

@[simp]
theorem revLetterEquiv_symm (q k : ℕ) :
    (revLetterEquiv q k).symm = revLetterEquiv q k :=
  rfl

/-- Sequence-level channel reversal on $\Phi_{q,k}^n$. -/
def revSeqEquiv (q k n : ℕ) : OrderedSeq q k n ≃ OrderedSeq q k n :=
  Equiv.piCongrRight fun _ ↦ revLetterEquiv q k

@[simp]
theorem revSeqEquiv_apply (q k n : ℕ) (s : OrderedSeq q k n) (j : Fin n) :
    revSeqEquiv q k n s j = revLetterEquiv q k (s j) :=
  rfl

@[simp]
theorem revSeqEquiv_symm (q k n : ℕ) :
    (revSeqEquiv q k n).symm = revSeqEquiv q k n := by
  ext s j i
  rfl

@[simp]
theorem seqRow_revSeqEquiv (q k n : ℕ) (s : OrderedSeq q k n) (i : Fin k) (j : Fin n) :
    seqRow (revSeqEquiv q k n s) i j = Fin.rev (seqRow s (Fin.rev i) j) :=
  rfl

private lemma isSubCECC_rev_image {q k n : ℕ} {e : Fin k → ℕ}
    {C : Finset (OrderedSeq q k n)} (hC : IsSubCECC e C) :
    IsSubCECC (e ∘ Fin.rev) (C.image (revSeqEquiv q k n)) := by
  intro c₁' hc₁' c₂' hc₂' y hy₁ hy₂
  rcases Finset.mem_image.mp hc₁' with ⟨c₁, hc₁, rfl⟩
  rcases Finset.mem_image.mp hc₂' with ⟨c₂, hc₂, rfl⟩
  let y' : Fin k → Fin n → Fin q := fun i j ↦ Fin.rev (y (Fin.rev i) j)
  have hdist : ∀ c : OrderedSeq q k n,
      (∀ i, hammingDist (seqRow (revSeqEquiv q k n c) i) (y i) ≤ e (Fin.rev i)) →
      ∀ i, hammingDist (seqRow c i) (y' i) ≤ e i := by
    intro c hc i
    have hi := hc (Fin.rev i)
    rw [Fin.rev_rev] at hi
    have hcomp : hammingDist (seqRow c i) (y' i) =
        hammingDist (seqRow (revSeqEquiv q k n c) (Fin.rev i)) (y (Fin.rev i)) := by
      simp only [hammingDist]
      congr 1
      refine Finset.filter_congr fun j _ ↦ ?_
      simp [y', Fin.rev_eq_iff, eq_comm]
    rw [hcomp]
    exact hi
  have heq : c₁ = c₂ := hC c₁ hc₁ c₂ hc₂ y' (hdist c₁ hy₁) (hdist c₂ hy₂)
  exact congrArg (revSeqEquiv q k n) heq

/-- **Proposition 3.1** (`pro_subreverse`): the families of $(e_1, \dots, e_k)$-CECCs and
$(e_k, \dots, e_1)$-CECCs in $\Phi_{q,k}^n$ are equivalent. -/
theorem isCodeFamilyEquiv_subCECC_rev (q k n : ℕ) (e : Fin k → ℕ) :
    IsCodeFamilyEquiv (IsSubCECC (q := q) (k := k) (n := n) e) (IsSubCECC (e ∘ Fin.rev)) := by
  refine (isCodeFamilyEquiv_def _ _).mpr ⟨revSeqEquiv q k n, ?_, ?_⟩
  · intro C hC
    exact isSubCECC_rev_image hC
  · intro C' hC'
    have herev : (e ∘ Fin.rev) ∘ Fin.rev = e := by
      ext i
      simp
    simpa [revSeqEquiv_symm, herev] using isSubCECC_rev_image hC'

private lemma isDelCDCC_rev_image {q k n : ℕ} {e : Fin k → ℕ}
    {C : Finset (OrderedSeq q k n)} (hC : IsDelCDCC e C) :
    IsDelCDCC (e ∘ Fin.rev) (C.image (revSeqEquiv q k n)) := by
  intro c₁' hc₁' c₂' hc₂' y hy₁ hy₂
  rcases Finset.mem_image.mp hc₁' with ⟨c₁, hc₁, rfl⟩
  rcases Finset.mem_image.mp hc₂' with ⟨c₂, hc₂, rfl⟩
  let y' : (i : Fin k) → Fin (n - e i) → Fin q := fun i t ↦
    Fin.rev (y (Fin.rev i) (t.cast (congrArg (fun idx ↦ n - e idx) (Fin.rev_rev i).symm)))
  have hsub : ∀ c : OrderedSeq q k n,
      (∀ i, IsSubseqOf (seqRow (revSeqEquiv q k n c) i) (y i)) →
      ∀ i, IsSubseqOf (seqRow c i) (y' i) := by
    intro c hc i
    have hcomp : IsSubseqOf (Fin.rev ∘ seqRow (revSeqEquiv q k n c) (Fin.rev i))
        (Fin.rev ∘ y (Fin.rev i)) :=
      isSubseqOf_comp Fin.rev (hc (Fin.rev i))
    have hrow : Fin.rev ∘ seqRow (revSeqEquiv q k n c) (Fin.rev i) = seqRow c i := by
      ext j
      simp
    rw [hrow] at hcomp
    exact isSubseqOf_cast (congrArg (fun idx ↦ n - e idx) (Fin.rev_rev i)) hcomp
  have heq : c₁ = c₂ := hC c₁ hc₁ c₂ hc₂ y' (hsub c₁ hy₁) (hsub c₂ hy₂)
  exact congrArg (revSeqEquiv q k n) heq

/-- **Proposition 3.3** (`prop_delreverse`): the families of $(e_1, \dots, e_k)$-CDCCs and
$(e_k, \dots, e_1)$-CDCCs in $\Phi_{q,k}^n$ are equivalent. -/
theorem isCodeFamilyEquiv_delCDCC_rev (q k n : ℕ) (e : Fin k → ℕ) :
    IsCodeFamilyEquiv (IsDelCDCC (q := q) (k := k) (n := n) e) (IsDelCDCC (e ∘ Fin.rev)) := by
  refine (isCodeFamilyEquiv_def _ _).mpr ⟨revSeqEquiv q k n, ?_, ?_⟩
  · intro C hC
    exact isDelCDCC_rev_image hC
  · intro C' hC'
    have herev : (e ∘ Fin.rev) ∘ Fin.rev = e := by
      ext i
      simp
    simpa [revSeqEquiv_symm, herev] using isDelCDCC_rev_image hC'

end ReversalEquivalence

/-! ### 3. Cyclic column shift and single-channel substitution equivalence (Proposition 3.2) -/

section CyclicShiftEquivalence

/-- Cyclic column-shift bijection $g$ on $\Phi_{q,k}$ mapping
$[s_1, \dots, s_k]^\top \mapsto [q-1-s_k, s_1+q-1-s_k, \dots, s_{k-1}+q-1-s_k]^\top$. -/
def shiftLetterEquiv (q k : ℕ) : OrderedLetter q k ≃ OrderedLetter q k :=
  match k with
  | 0 => Equiv.refl _
  | k' + 1 =>
    { toFun := fun σ ↦
        ⟨Fin.cases (Fin.rev (σ.vec (Fin.last k'))) (fun i : Fin k' ↦
          ⟨(σ.vec i.castSucc).val + (Fin.rev (σ.vec (Fin.last k'))).val, by
            have hle : (σ.vec i.castSucc).val ≤ (σ.vec (Fin.last k')).val :=
              σ.mono (Fin.le_last i.castSucc)
            have hlt := (σ.vec (Fin.last k')).isLt
            rw [Fin.val_rev]
            omega⟩), fun a b ↦ by
          refine Fin.cases ?_ (fun a' ↦ ?_) a <;>
            refine Fin.cases ?_ (fun b' ↦ ?_) b <;> intro hab
          · exact le_rfl
          · simp only [Fin.cases_zero, Fin.cases_succ]
            exact Fin.le_def.mpr (Nat.le_add_left _ _)
          · exact False.elim (Fin.succ_ne_zero a' (le_zero_iff.mp hab))
          · simp only [Fin.cases_succ]
            have ha'b' : a' ≤ b' := Fin.succ_le_succ_iff.mp hab
            have hmono : (σ.vec a'.castSucc).val ≤ (σ.vec b'.castSucc).val :=
              σ.mono (Fin.castSucc_le_castSucc_iff.mpr ha'b')
            exact Fin.le_def.mpr (Nat.add_le_add_right hmono _)⟩
      invFun := fun τ ↦
        ⟨Fin.lastCases (Fin.rev (τ.vec 0)) (fun i : Fin k' ↦
          ⟨(τ.vec i.succ).val - (τ.vec 0).val, by
            have hlt := (τ.vec i.succ).isLt
            omega⟩), fun a b ↦ by
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;>
            refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;> intro hab
          · exact le_rfl
          · exact False.elim ((Fin.castSucc_lt_last b').not_ge hab)
          · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
            have hlt := (τ.vec a'.succ).isLt
            have h0lt := (τ.vec 0).isLt
            exact Fin.le_def.mpr (by rw [Fin.val_rev]; dsimp; omega)
          · simp only [Fin.lastCases_castSucc]
            have ha'b' : a' ≤ b' := Fin.castSucc_le_castSucc_iff.mp hab
            have hmono : (τ.vec a'.succ).val ≤ (τ.vec b'.succ).val :=
              τ.mono (Fin.succ_le_succ_iff.mpr ha'b')
            exact Fin.le_def.mpr (Nat.sub_le_sub_right hmono _)⟩
      left_inv := fun σ ↦ by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [Fin.cases_zero]
        · simp only [Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ, Fin.val_rev]
          omega
      right_inv := fun τ ↦ by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [Fin.cases_zero, Fin.lastCases_last]
        · simp only [Fin.cases_succ, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_rev]
          have h0 : (τ.vec 0).val ≤ (τ.vec j.succ).val := τ.mono (Fin.zero_le j.succ)
          have hlt := (τ.vec 0).isLt
          omega }

@[simp]
theorem shiftLetterEquiv_apply_zero (q k : ℕ) (σ : OrderedLetter q (k + 1)) :
    (shiftLetterEquiv q (k + 1) σ).vec 0 = Fin.rev (σ.vec (Fin.last k)) := by
  simp [shiftLetterEquiv]

@[simp]
theorem shiftLetterEquiv_apply_succ (q k : ℕ) (σ : OrderedLetter q (k + 1)) (i : Fin k) :
    ((shiftLetterEquiv q (k + 1) σ).vec i.succ).val =
      (σ.vec i.castSucc).val + (Fin.rev (σ.vec (Fin.last k))).val :=
  rfl

@[simp]
theorem shiftLetterEquiv_symm_apply_castSucc (q k : ℕ) (τ : OrderedLetter q (k + 1))
    (i : Fin k) :
    ((shiftLetterEquiv q (k + 1)).symm τ).vec i.castSucc =
      ⟨(τ.vec i.succ).val - (τ.vec 0).val, by
        have hlt := (τ.vec i.succ).isLt
        omega⟩ := by
  simp [shiftLetterEquiv]

@[simp]
theorem shiftLetterEquiv_symm_apply_last (q k : ℕ) (τ : OrderedLetter q (k + 1)) :
    ((shiftLetterEquiv q (k + 1)).symm τ).vec (Fin.last k) = Fin.rev (τ.vec 0) := by
  simp [shiftLetterEquiv]

/-- Component-wise cyclic column-shift bijection on $\Phi_{q,k}^n$. -/
def shiftSeqEquiv (q k n : ℕ) : OrderedSeq q k n ≃ OrderedSeq q k n :=
  Equiv.piCongrRight fun _ ↦ shiftLetterEquiv q k

@[simp]
theorem shiftSeqEquiv_apply (q k n : ℕ) (s : OrderedSeq q k n) (j : Fin n) :
    shiftSeqEquiv q k n s j = shiftLetterEquiv q k (s j) :=
  rfl

theorem seqRow_shiftSeqEquiv_zero (q k n : ℕ) (s : OrderedSeq q (k + 1) n) (j : Fin n) :
    seqRow (shiftSeqEquiv q (k + 1) n s) 0 j = Fin.rev (seqRow s (Fin.last k) j) := by
  simp [seqRow_apply]

theorem seqRow_shiftSeqEquiv_succ (q k n : ℕ) (s : OrderedSeq q (k + 1) n)
    (i : Fin k) (j : Fin n) :
    (seqRow (shiftSeqEquiv q (k + 1) n s) i.succ j).val =
      (seqRow s i.castSucc j).val + (Fin.rev (seqRow s (Fin.last k) j)).val :=
  rfl

private lemma isSubCECC_shift_step {q k n s : ℕ} (i : Fin k) :
    IsCodeFamilyEquiv
      (IsSubCECC (q := q) (k := k + 1) (n := n) (fun t ↦ if t = i.castSucc then s else 0))
      (IsSubCECC (fun t ↦ if t = i.succ then s else 0)) := by
  refine (isCodeFamilyEquiv_def _ _).mpr ⟨shiftSeqEquiv q (k + 1) n, ?_, ?_⟩
  · intro C hC c₁' hc₁' c₂' hc₂' y' hy'₁ hy'₂
    rcases Finset.mem_image.mp hc₁' with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp hc₂' with ⟨c₂, hc₂, rfl⟩
    have hy'0_eq : ∀ c ∈ ({c₁, c₂} : Finset (OrderedSeq q (k + 1) n)),
        ∀ (hc : (∀ r, hammingDist (seqRow (shiftSeqEquiv q (k + 1) n c) r) (y' r) ≤
          if r = i.succ then s else 0)),
        y' 0 = seqRow (shiftSeqEquiv q (k + 1) n c) 0 := by
      intro c _ hc
      have h0 := hc 0
      simp only [(Fin.succ_ne_zero i).symm, ↓reduceIte, Nat.le_zero, hammingDist_eq_zero] at h0
      exact h0.symm
    have hy0_c₁ : y' 0 = seqRow (shiftSeqEquiv q (k + 1) n c₁) 0 :=
      hy'0_eq c₁ (by simp) hy'₁
    have hy0_c₂ : y' 0 = seqRow (shiftSeqEquiv q (k + 1) n c₂) 0 :=
      hy'0_eq c₂ (by simp) hy'₂
    let y : Fin (k + 1) → Fin n → Fin q :=
      Fin.lastCases (fun m ↦ Fin.rev (y' 0 m)) (fun r : Fin k ↦ fun m ↦
        ⟨(y' r.succ m).val - (y' 0 m).val, by
          have hlt := (y' r.succ m).isLt
          omega⟩)
    have hy_bound : ∀ c : OrderedSeq q (k + 1) n,
        y' 0 = seqRow (shiftSeqEquiv q (k + 1) n c) 0 →
        (∀ r, hammingDist (seqRow (shiftSeqEquiv q (k + 1) n c) r) (y' r) ≤
          if r = i.succ then s else 0) →
        ∀ r, hammingDist (seqRow c r) (y r) ≤ if r = i.castSucc then s else 0 := by
      intro c h0 hc r
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · have hne : Fin.last k ≠ i.castSucc := ne_of_gt (Fin.castSucc_lt_last i)
        simp only [hne, ↓reduceIte, Nat.le_zero, hammingDist_eq_zero]
        funext m
        dsimp only [y]
        rw [Fin.lastCases_last, h0, seqRow_shiftSeqEquiv_zero, Fin.rev_rev]
      · by_cases hri : r' = i
        · subst hri
          simp only [↓reduceIte]
          refine le_trans ?_ (by simpa using hc r'.succ)
          simp only [hammingDist]
          refine Finset.card_le_card fun m hm ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          intro heq
          apply hm
          dsimp only [y]
          rw [Fin.lastCases_castSucc]
          ext
          dsimp only
          rw [← heq, seqRow_shiftSeqEquiv_succ, h0, seqRow_shiftSeqEquiv_zero]
          omega
        · have hne1 : r'.castSucc ≠ i.castSucc := fun h ↦ hri (Fin.castSucc_inj.mp h)
          have hne2 : r'.succ ≠ i.succ := fun h ↦ hri (Fin.succ_inj.mp h)
          simp only [hne1, ↓reduceIte, Nat.le_zero, hammingDist_eq_zero]
          have hsucc := hc r'.succ
          simp only [hne2, ↓reduceIte, Nat.le_zero, hammingDist_eq_zero] at hsucc
          funext m
          dsimp only [y]
          rw [Fin.lastCases_castSucc]
          ext
          dsimp only
          rw [← hsucc, seqRow_shiftSeqEquiv_succ, h0, seqRow_shiftSeqEquiv_zero]
          omega
    have heq : c₁ = c₂ := hC c₁ hc₁ c₂ hc₂ y
      (hy_bound c₁ hy0_c₁ hy'₁) (hy_bound c₂ hy0_c₂ hy'₂)
    exact congrArg (shiftSeqEquiv q (k + 1) n) heq
  · intro C' hC' c₁ hc₁ c₂ hc₂ y hy₁ hy₂
    rcases Finset.mem_image.mp hc₁ with ⟨c'₁, hc'₁, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨c'₂, hc'₂, rfl⟩
    let c₁ := (shiftSeqEquiv q (k + 1) n).symm c'₁
    let c₂ := (shiftSeqEquiv q (k + 1) n).symm c'₂
    have hlast_eq : ∀ c : OrderedSeq q (k + 1) n,
        (∀ r, hammingDist (seqRow c r) (y r) ≤ if r = i.castSucc then s else 0) →
        y (Fin.last k) = seqRow c (Fin.last k) := by
      intro c hc
      have hlast := hc (Fin.last k)
      have hne : Fin.last k ≠ i.castSucc := ne_of_gt (Fin.castSucc_lt_last i)
      simp only [hne, ↓reduceIte, Nat.le_zero, hammingDist_eq_zero] at hlast
      exact hlast.symm
    have hy_last₁ : y (Fin.last k) = seqRow c₁ (Fin.last k) := hlast_eq c₁ hy₁
    have hy_last₂ : y (Fin.last k) = seqRow c₂ (Fin.last k) := hlast_eq c₂ hy₂
    let y' : Fin (k + 1) → Fin n → Fin q :=
      Fin.cases (fun m ↦ Fin.rev (y (Fin.last k) m)) (fun r : Fin k ↦ fun m ↦
        if hlt : (y r.castSucc m).val + (Fin.rev (y (Fin.last k) m)).val < q then
          ⟨(y r.castSucc m).val + (Fin.rev (y (Fin.last k) m)).val, hlt⟩
        else ⟨0, (y 0 m).pos⟩)
    have hy'_bound : ∀ c' : OrderedSeq q (k + 1) n,
        y (Fin.last k) = seqRow ((shiftSeqEquiv q (k + 1) n).symm c') (Fin.last k) →
        (∀ r, hammingDist (seqRow ((shiftSeqEquiv q (k + 1) n).symm c') r) (y r) ≤
          if r = i.castSucc then s else 0) →
        ∀ r, hammingDist (seqRow c' r) (y' r) ≤ if r = i.succ then s else 0 := by
      intro c' hlast hc r
      let c := (shiftSeqEquiv q (k + 1) n).symm c'
      have hc'_eq : c' = shiftSeqEquiv q (k + 1) n c := by
        simp [c]
      refine Fin.cases ?_ (fun r' ↦ ?_) r
      · simp only [(Fin.succ_ne_zero i).symm, ↓reduceIte, Nat.le_zero, hammingDist_eq_zero]
        funext m
        dsimp only [y']
        rw [Fin.cases_zero, hc'_eq, seqRow_shiftSeqEquiv_zero, hlast]
      · have hval_if : ∀ m, seqRow c r'.castSucc m = y r'.castSucc m →
            y' r'.succ m = seqRow c' r'.succ m := by
          intro m hm
          have hle : (y r'.castSucc m).val ≤ (y (Fin.last k) m).val := by
            rw [← hm, hlast]
            exact seqRow_mono c (Fin.le_last r'.castSucc) m
          have hltq : (y r'.castSucc m).val + (Fin.rev (y (Fin.last k) m)).val < q := by
            have h1 := (y (Fin.last k) m).isLt
            rw [Fin.val_rev]
            omega
          change (if hlt : (y r'.castSucc m).val + (Fin.rev (y (Fin.last k) m)).val < q then
            ⟨(y r'.castSucc m).val + (Fin.rev (y (Fin.last k) m)).val, hlt⟩
            else ⟨0, (y 0 m).pos⟩) = seqRow c' r'.succ m
          simp only [hltq, ↓reduceDIte]
          apply Fin.ext
          change (y r'.castSucc m).val + (Fin.rev (y (Fin.last k) m)).val =
            (seqRow c' r'.succ m).val
          rw [hc'_eq, seqRow_shiftSeqEquiv_succ, hm, hlast]
        by_cases hri : r' = i
        · subst hri
          simp only [↓reduceIte]
          refine le_trans ?_ (by simpa using hc r'.castSucc)
          simp only [hammingDist]
          refine Finset.card_le_card fun m hm ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          intro heq
          exact hm (hval_if m heq).symm
        · have hne1 : r'.succ ≠ i.succ := fun h ↦ hri (Fin.succ_inj.mp h)
          have hne2 : r'.castSucc ≠ i.castSucc := fun h ↦ hri (Fin.castSucc_inj.mp h)
          simp only [hne1, ↓reduceIte, Nat.le_zero, hammingDist_eq_zero]
          have hc_eq := hc r'.castSucc
          simp only [hne2, ↓reduceIte, Nat.le_zero, hammingDist_eq_zero] at hc_eq
          funext m
          exact (hval_if m (congrFun hc_eq m)).symm
    have heq : c'₁ = c'₂ := hC' c'₁ hc'₁ c'₂ hc'₂ y'
      (hy'_bound c'₁ hy_last₁ hy₁) (hy'_bound c'₂ hy_last₂ hy₂)
    exact congrArg (shiftSeqEquiv q (k + 1) n).symm heq

private lemma isSubCECC_zero_equiv_of_nat {q k n s : ℕ} :
    ∀ t : ℕ, (ht : t < k + 1) →
      IsCodeFamilyEquiv
        (IsSubCECC (q := q) (k := k + 1) (n := n) (fun r ↦ if r = 0 then s else 0))
        (IsSubCECC (fun r ↦ if r = ⟨t, ht⟩ then s else 0)) := by
  intro t
  induction t with
  | zero =>
    intro ht
    exact isCodeFamilyEquiv_refl _
  | succ t ih =>
    intro ht
    have ht' : t < k + 1 := Nat.lt_of_succ_lt ht
    let idx : Fin k := ⟨t, by omega⟩
    have hstep := isSubCECC_shift_step (q := q) (k := k) (n := n) (s := s) idx
    have h1 : (fun r : Fin (k + 1) ↦ if r = idx.castSucc then s else 0) =
        (fun r ↦ if r = ⟨t, ht'⟩ then s else 0) := by
      ext r
      simp [idx]
    have h2 : (fun r : Fin (k + 1) ↦ if r = idx.succ then s else 0) =
        (fun r ↦ if r = ⟨t + 1, ht⟩ then s else 0) := by
      ext r
      simp [idx, Fin.ext_iff]
    rw [h1, h2] at hstep
    exact isCodeFamilyEquiv_trans (ih ht') hstep

/-- **Proposition 3.2** (`pro_subequal`): for any channels $i, j \in \Sigma_k$ and any
substitution budget $s \in \mathbb{N}$, the families of $(s \cdot \mathbf{e}_i)$-CECCs and
$(s \cdot \mathbf{e}_j)$-CECCs in $\Phi_{q,k}^n$ are equivalent. -/
theorem isCodeFamilyEquiv_subCECC_single (q k n s : ℕ) (i j : Fin k) :
    IsCodeFamilyEquiv
      (IsSubCECC (q := q) (k := k) (n := n) (fun t ↦ if t = i then s else 0))
      (IsSubCECC (fun t ↦ if t = j then s else 0)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt i.isLt)
  have hi : IsCodeFamilyEquiv
      (IsSubCECC (q := q) (k := k' + 1) (n := n) (fun t ↦ if t = 0 then s else 0))
      (IsSubCECC (fun t ↦ if t = i then s else 0)) := by
    simpa [Fin.eta] using isSubCECC_zero_equiv_of_nat (q := q) (k := k') (n := n) (s := s)
      i.val i.isLt
  have hj : IsCodeFamilyEquiv
      (IsSubCECC (q := q) (k := k' + 1) (n := n) (fun t ↦ if t = 0 then s else 0))
      (IsSubCECC (fun t ↦ if t = j then s else 0)) := by
    simpa [Fin.eta] using isSubCECC_zero_equiv_of_nat (q := q) (k := k') (n := n) (s := s)
      j.val j.isLt
  exact isCodeFamilyEquiv_trans (isCodeFamilyEquiv_symm hi) hj

end CyclicShiftEquivalence

/-! ### 4. Valid single-channel deletion equivalence and Corollary 3.1 -/

section ValidFragmentAndCorollary

/-- Valid fragment of **Proposition 3.4** (`prop_delequal`): equivalence of single-channel CDCC
families holds whenever $j = i$ or $j = \mathrm{rev}(i)$. -/
theorem isCodeFamilyEquiv_delCDCC_single_of_eq_or_rev (q k n s : ℕ) {i j : Fin k}
    (h : j = i ∨ j = Fin.rev i) :
    IsCodeFamilyEquiv
      (IsDelCDCC (q := q) (k := k) (n := n) (fun t ↦ if t = i then s else 0))
      (IsDelCDCC (fun t ↦ if t = j then s else 0)) := by
  rcases h with rfl | rfl
  · exact isCodeFamilyEquiv_refl _
  · have he : ((fun t : Fin k ↦ if t = i then s else 0) ∘ Fin.rev) =
        (fun t : Fin k ↦ if t = Fin.rev i then s else 0) := by
      ext t
      simp only [Function.comp_apply]
      by_cases ht : t = Fin.rev i
      · subst ht
        simp
      · have hne : Fin.rev t ≠ i := fun heq ↦ ht (by rw [← heq, Fin.rev_rev])
        simp [ht, hne]
    simpa [he] using isCodeFamilyEquiv_delCDCC_rev q k n (fun t ↦ if t = i then s else 0)

/-- **Corollary 3.1(i)** (reversal): reversing the channel error counts preserves the maximum
CECC size. -/
theorem maxSubCodeCard_rev (q k n : ℕ) (e : Fin k → ℕ) :
    maxSubCodeCard q k n (e ∘ Fin.rev) = maxSubCodeCard q k n e :=
  (maxSubCodeCard_eq_of_equiv (isCodeFamilyEquiv_subCECC_rev q k n e)).symm

/-- **Corollary 3.1(i)** (single-channel equality): the maximum $(s \cdot \mathbf{e}_i)$-CECC
size is independent of the channel $i$. -/
theorem maxSubCodeCard_single_eq (q k n s : ℕ) (i j : Fin k) :
    maxSubCodeCard q k n (fun t ↦ if t = i then s else 0) =
      maxSubCodeCard q k n (fun t ↦ if t = j then s else 0) :=
  maxSubCodeCard_eq_of_equiv (isCodeFamilyEquiv_subCECC_single q k n s i j)

/-- **Corollary 3.1(ii)** (reversal): reversing the channel deletion counts preserves the maximum
CDCC size. -/
theorem maxDelCodeCard_rev (q k n : ℕ) (e : Fin k → ℕ) :
    maxDelCodeCard q k n (e ∘ Fin.rev) = maxDelCodeCard q k n e :=
  (maxDelCodeCard_eq_of_equiv (isCodeFamilyEquiv_delCDCC_rev q k n e)).symm

/-- **Corollary 3.1(ii)** (valid single-channel fragment): equality of maximum single-channel
CDCC sizes holds when $j = i$ or $j = \mathrm{rev}(i)$. -/
theorem maxDelCodeCard_single_eq_of_eq_or_rev (q k n s : ℕ) {i j : Fin k}
    (h : j = i ∨ j = Fin.rev i) :
    maxDelCodeCard q k n (fun t ↦ if t = i then s else 0) =
      maxDelCodeCard q k n (fun t ↦ if t = j then s else 0) :=
  maxDelCodeCard_eq_of_equiv (isCodeFamilyEquiv_delCDCC_single_of_eq_or_rev q k n s h)

end ValidFragmentAndCorollary

/-! ### 5. Counterexamples to Proposition 3.4 and Corollary 3.1(ii) -/

section Prop34Counterexamples

/-- First witness word `((0,1), (0,0), (0,1), (1,1))` in $\Phi_{2,2}^4$ for the failure of
`shiftSeqEquiv` on $(1,0)$-CDCCs. -/
def proofMapCounterW1 : OrderedSeq 2 2 4
  | 0 => ⟨fun | 0 => 0 | 1 => 1, by decide⟩
  | 1 => ⟨fun | 0 => 0 | 1 => 0, by decide⟩
  | 2 => ⟨fun | 0 => 0 | 1 => 1, by decide⟩
  | 3 => ⟨fun | 0 => 1 | 1 => 1, by decide⟩

/-- Second witness word `((1,1), (0,0), (0,1), (0,1))` in $\Phi_{2,2}^4$ for the failure of
`shiftSeqEquiv` on $(1,0)$-CDCCs. -/
def proofMapCounterW2 : OrderedSeq 2 2 4
  | 0 => ⟨fun | 0 => 1 | 1 => 1, by decide⟩
  | 1 => ⟨fun | 0 => 0 | 1 => 0, by decide⟩
  | 2 => ⟨fun | 0 => 0 | 1 => 1, by decide⟩
  | 3 => ⟨fun | 0 => 0 | 1 => 1, by decide⟩

theorem proofMapCounterW1_ne_W2 : proofMapCounterW1 ≠ proofMapCounterW2 := by
  intro h
  have h0 : (proofMapCounterW1 0).vec 0 = (proofMapCounterW2 0).vec 0 :=
    congrArg (fun s : OrderedSeq 2 2 4 ↦ (s 0).vec 0) h
  exact absurd h0 (by decide)

private lemma isDelCDCC_pair_of_disj_row {idx : Fin 2} {s₁ s₂ : OrderedSeq 2 2 4}
    (hdisj : ∀ p : Fin 4 × Fin 4,
      (fun t : Fin 3 ↦ seqRow s₁ idx (p.1.succAbove t)) ≠
      (fun t : Fin 3 ↦ seqRow s₂ idx (p.2.succAbove t))) :
    IsDelCDCC (fun t : Fin 2 ↦ if t = idx then 1 else 0)
      ({s₁, s₂} : Finset (OrderedSeq 2 2 4)) := by
  intro c₁ hc₁ c₂ hc₂ y hy₁ hy₂
  have hno : ∀ y0 : Fin 3 → Fin 2,
      ¬ (IsSubseqOf (seqRow s₁ idx) y0 ∧ IsSubseqOf (seqRow s₂ idx) y0) := by
    intro y0 ⟨hs₁, hs₂⟩
    rw [isSubseqOf_succ_iff] at hs₁ hs₂
    rcases hs₁ with ⟨d₁, hd₁⟩
    rcases hs₂ with ⟨d₂, hd₂⟩
    exact hdisj (d₁, d₂) (funext fun t ↦ (hd₁ t).symm.trans (hd₂ t))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
  rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
  · rfl
  · exact False.elim (hno _
      ⟨isSubseqOf_cast (by simp) (hy₁ idx), isSubseqOf_cast (by simp) (hy₂ idx)⟩)
  · exact False.elim (hno _
      ⟨isSubseqOf_cast (by simp) (hy₂ idx), isSubseqOf_cast (by simp) (hy₁ idx)⟩)
  · rfl

private lemma not_isDelCDCC_pair_of_common {idx : Fin 2} {s₁ s₂ : OrderedSeq 2 2 4}
    (hne : s₁ ≠ s₂) (d₁ d₂ : Fin 4)
    (hdel : (fun t : Fin 3 ↦ seqRow s₁ idx (d₁.succAbove t)) =
      (fun t : Fin 3 ↦ seqRow s₂ idx (d₂.succAbove t)))
    (hother : ∀ j : Fin 2, j ≠ idx → seqRow s₁ j = seqRow s₂ j) :
    ¬ IsDelCDCC (fun t : Fin 2 ↦ if t = idx then 1 else 0)
        ({s₁, s₂} : Finset (OrderedSeq 2 2 4)) := by
  intro hC
  let y : (i : Fin 2) → Fin (4 - if i = idx then 1 else 0) → Fin 2 := fun i t ↦
    if hi : i = idx then seqRow s₁ idx (d₁.succAbove (t.cast (by simp [hi])))
    else seqRow s₁ i (t.cast (by simp [hi]))
  have hy₁ : ∀ i : Fin 2, IsSubseqOf (seqRow s₁ i) (y i) := by
    intro i
    by_cases hi : i = idx
    · subst i
      let emb : Fin (4 - if idx = idx then 1 else 0) ↪o Fin 4 :=
        (Fin.castOrderIso (by simp)).toOrderEmbedding.trans d₁.succAboveOrderEmb
      refine (isSubseqOf_def _ _).mpr ⟨emb, funext fun t ↦ ?_⟩
      simp [y, emb]
    · let emb : Fin (4 - if i = idx then 1 else 0) ↪o Fin 4 :=
        (Fin.castOrderIso (by simp [hi])).toOrderEmbedding
      refine (isSubseqOf_def _ _).mpr ⟨emb, funext fun t ↦ ?_⟩
      simp [y, hi, emb]
  have hy₂ : ∀ i : Fin 2, IsSubseqOf (seqRow s₂ i) (y i) := by
    intro i
    by_cases hi : i = idx
    · subst i
      let emb : Fin (4 - if idx = idx then 1 else 0) ↪o Fin 4 :=
        (Fin.castOrderIso (by simp)).toOrderEmbedding.trans d₂.succAboveOrderEmb
      refine (isSubseqOf_def _ _).mpr ⟨emb, funext fun t ↦ ?_⟩
      simpa [y, emb] using congrFun hdel (t.cast (by simp))
    · let emb : Fin (4 - if i = idx then 1 else 0) ↪o Fin 4 :=
        (Fin.castOrderIso (by simp [hi])).toOrderEmbedding
      refine (isSubseqOf_def _ _).mpr ⟨emb, funext fun t ↦ ?_⟩
      simpa [y, hi, emb] using congrFun (hother i hi) (t.cast (by simp [hi]))
  exact hne (hC s₁ (by simp) s₂ (by simp) y hy₁ hy₂)

/-- `{proofMapCounterW1, proofMapCounterW2}` is not a $(1,0)$-CDCC because deleting the single `1`
from row $0$ of each word yields `000` while row $1$ is `1011` in both. -/
theorem not_isDelCDCC_proofMapCounterW :
    ¬ IsDelCDCC (fun t : Fin 2 ↦ if t = 0 then 1 else 0)
        ({proofMapCounterW1, proofMapCounterW2} : Finset (OrderedSeq 2 2 4)) := by
  refine not_isDelCDCC_pair_of_common (idx := 0) proofMapCounterW1_ne_W2 3 0 (by decide) ?_
  intro j hj
  fin_cases j
  · exact False.elim (hj rfl)
  · decide

/-- Under `shiftSeqEquiv 2 2 4`, `{proofMapCounterW1, proofMapCounterW2}` maps to a valid
$(0,1)$-CDCC, showing that the inverse of the proof's map fails to preserve CDCCs. -/
theorem isDelCDCC_image_proofMapCounterW :
    IsDelCDCC (fun t : Fin 2 ↦ if t = 1 then 1 else 0)
      (({proofMapCounterW1, proofMapCounterW2} : Finset (OrderedSeq 2 2 4)).image
        (shiftSeqEquiv 2 2 4)) := by
  rw [Finset.image_insert, Finset.image_singleton]
  exact isDelCDCC_pair_of_disj_row (idx := 1) (by decide)

/-- First witness word `((1,1), (0,0), (1,1), (0,1))` in $\Phi_{2,2}^4$ forming a $(1,0)$-CDCC
with `proofMapCounterU2` whose image under `shiftSeqEquiv` fails $(0,1)$-CDCCness. -/
def proofMapCounterU1 : OrderedSeq 2 2 4
  | 0 => ⟨fun | 0 => 1 | 1 => 1, by decide⟩
  | 1 => ⟨fun | 0 => 0 | 1 => 0, by decide⟩
  | 2 => ⟨fun | 0 => 1 | 1 => 1, by decide⟩
  | 3 => ⟨fun | 0 => 0 | 1 => 1, by decide⟩

/-- Second witness word `((0,1), (0,0), (1,1), (1,1))` in $\Phi_{2,2}^4$. -/
def proofMapCounterU2 : OrderedSeq 2 2 4
  | 0 => ⟨fun | 0 => 0 | 1 => 1, by decide⟩
  | 1 => ⟨fun | 0 => 0 | 1 => 0, by decide⟩
  | 2 => ⟨fun | 0 => 1 | 1 => 1, by decide⟩
  | 3 => ⟨fun | 0 => 1 | 1 => 1, by decide⟩

theorem proofMapCounterU1_ne_U2 : proofMapCounterU1 ≠ proofMapCounterU2 := by
  intro h
  have h0 : (proofMapCounterU1 0).vec 0 = (proofMapCounterU2 0).vec 0 :=
    congrArg (fun s : OrderedSeq 2 2 4 ↦ (s 0).vec 0) h
  exact absurd h0 (by decide)

/-- `{proofMapCounterU1, proofMapCounterU2}` is a valid $(1,0)$-CDCC. -/
theorem isDelCDCC_proofMapCounterU :
    IsDelCDCC (fun t : Fin 2 ↦ if t = 0 then 1 else 0)
      ({proofMapCounterU1, proofMapCounterU2} : Finset (OrderedSeq 2 2 4)) :=
  isDelCDCC_pair_of_disj_row (idx := 0) (by decide)

/-- The image of `{proofMapCounterU1, proofMapCounterU2}` under `shiftSeqEquiv 2 2 4` is not a
$(0,1)$-CDCC because row $0$ is `0100` in both images while row $1$ shares `111`. -/
theorem not_isDelCDCC_image_proofMapCounterU :
    ¬ IsDelCDCC (fun t : Fin 2 ↦ if t = 1 then 1 else 0)
        (({proofMapCounterU1, proofMapCounterU2} : Finset (OrderedSeq 2 2 4)).image
          (shiftSeqEquiv 2 2 4)) := by
  rw [Finset.image_insert, Finset.image_singleton]
  refine not_isDelCDCC_pair_of_common (idx := 1)
    (fun h ↦ proofMapCounterU1_ne_U2 ((shiftSeqEquiv 2 2 4).injective h)) 3 0 (by decide) ?_
  intro j hj
  fin_cases j
  · decide
  · exact False.elim (hj rfl)

/-- Both the forward image and preimage conditions of code equivalence fail for
`shiftSeqEquiv 2 2 4` between $(1,0)$-CDCCs and $(0,1)$-CDCCs. -/
theorem shiftSeqEquiv_not_delCDCC_equiv :
    ¬ ((∀ C : Finset (OrderedSeq 2 2 4),
          IsDelCDCC (fun t ↦ if t = 0 then 1 else 0) C →
          IsDelCDCC (fun t ↦ if t = 1 then 1 else 0) (C.image (shiftSeqEquiv 2 2 4))) ∨
       (∀ C' : Finset (OrderedSeq 2 2 4),
          IsDelCDCC (fun t ↦ if t = 1 then 1 else 0) C' →
          IsDelCDCC (fun t ↦ if t = 0 then 1 else 0)
            (C'.image (shiftSeqEquiv 2 2 4).symm))) := by
  rintro (hfwd | hbwd)
  · exact not_isDelCDCC_image_proofMapCounterU
      (hfwd {proofMapCounterU1, proofMapCounterU2} isDelCDCC_proofMapCounterU)
  · have hbad := hbwd _ isDelCDCC_image_proofMapCounterW
    have himg :
        (({proofMapCounterW1, proofMapCounterW2} : Finset (OrderedSeq 2 2 4)).image
          (shiftSeqEquiv 2 2 4)).image (shiftSeqEquiv 2 2 4).symm =
        {proofMapCounterW1, proofMapCounterW2} := by ext x; simp
    rw [himg] at hbad
    exact not_isDelCDCC_proofMapCounterW hbad

private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma exists_fin3 {P : Fin 3 → Prop} : (∃ i : Fin 3, P i) ↔ P 0 ∨ P 1 ∨ P 2 :=
  ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> tauto, fun h ↦ by
    rcases h with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩⟩

private def v2 (y : Fin 3 × Fin 3) : Fin 2 → Fin 3 | 0 => y.1 | 1 => y.2
private def v3 (x : Fin 3 × Fin 3 × Fin 3) : Fin 3 → Fin 3 | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2

private def del1At (d : Fin 3) (x : Fin 3 × Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  match d with | 0 => (x.2.1, x.2.2) | 1 => (x.1, x.2.2) | 2 => (x.1, x.2.1)

private lemma v2_del1At (d : Fin 3) (x : Fin 3 × Fin 3 × Fin 3) :
    v2 (del1At d x) = fun i : Fin 2 ↦ v3 x (d.succAbove i) := by
  ext i; fin_cases d <;> fin_cases i <;> rfl

private lemma isSubseqOf_v3_v2 (x : Fin 3 × Fin 3 × Fin 3) (y : Fin 3 × Fin 3) :
    IsSubseqOf (v3 x) (v2 y) ↔ ∃ d : Fin 3, y = del1At d x := by
  rw [isSubseqOf_succ_iff]
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨d, ?_⟩, fun ⟨d, hd⟩ ↦ ⟨d, ?_⟩⟩
  · have hv : v2 y = v2 (del1At d x) := by rw [v2_del1At]; exact funext hd
    exact Prod.ext (congrFun hv 0) (congrFun hv 1)
  · intro i; rw [hd]; exact congrFun (v2_del1At d x) i

private def pairEq (a₁ a₂ b₁ b₂ : Fin 3) : Bool :=
  Nat.beq a₁.val b₁.val && Nat.beq a₂.val b₂.val

private lemma pairEq_iff (a₁ a₂ b₁ b₂ : Fin 3) :
    pairEq a₁ a₂ b₁ b₂ = true ↔ (a₁, a₂) = (b₁, b₂) := by
  simp [pairEq, Fin.ext_iff, Prod.ext_iff]

private def hasDel1Triple (x : Fin 3 × Fin 3 × Fin 3) (y : Fin 3 × Fin 3) : Bool :=
  pairEq x.2.1 x.2.2 y.1 y.2 || pairEq x.1 x.2.2 y.1 y.2 || pairEq x.1 x.2.1 y.1 y.2

private lemma hasDel1Triple_iff_isSubseqOf (x : Fin 3 × Fin 3 × Fin 3) (y : Fin 3 × Fin 3) :
    hasDel1Triple x y = true ↔ IsSubseqOf (v3 x) (v2 y) := by
  rw [isSubseqOf_v3_v2, exists_fin3]
  simp only [hasDel1Triple, Bool.or_eq_true, pairEq_iff, del1At]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h.symm)
    · exact Or.inl (Or.inr h.symm)
    · exact Or.inr h.symm

private def cliqueCoverE0 (a b c : Fin 3) : List (Fin 3 × Fin 3) :=
  match a, b, c with
  | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 1, 0 | 0, 2, 0 | 1, 0, 0 | 2, 0, 0 => [(0, 0)]
  | 0, 1, 1 | 0, 1, 2 | 0, 2, 1 | 1, 0, 1 | 2, 0, 1 => [(0, 0), (0, 1)]
  | 0, 2, 2 | 2, 0, 2 => [(0, 0), (0, 2), (0, 1)]
  | 1, 0, 2 | 1, 1, 0 | 1, 2, 0 | 2, 1, 0 => [(0, 0), (1, 0)]
  | 1, 1, 1 => [(0, 0), (1, 1)]
  | 1, 1, 2 => [(0, 0), (1, 1), (0, 2)]
  | 1, 2, 1 => [(0, 0), (1, 1), (1, 0), (0, 1)]
  | 1, 2, 2 => [(0, 0), (1, 1), (0, 2), (1, 2)]
  | 2, 1, 1 => [(0, 0), (1, 1), (2, 0)]
  | 2, 1, 2 => [(0, 0), (1, 1), (0, 2), (2, 1)]
  | 2, 2, 0 => [(0, 0), (2, 0), (1, 0)]
  | 2, 2, 1 => [(0, 0), (1, 1), (2, 0), (2, 1)]
  | 2, 2, 2 => [(0, 0), (1, 1), (2, 2), (0, 1), (1, 0)]

private def all3 (f : Fin 3 → Bool) : Bool := f 0 && f 1 && f 2

private lemma all3_eq_true {f : Fin 3 → Bool} : all3 f = true ↔ ∀ i : Fin 3, f i = true := by
  simp only [all3, Bool.and_eq_true, and_assoc]
  exact (forall_fin3 (P := fun i ↦ f i = true)).symm

private def checkCoverA (a : Fin 3) : Bool :=
  all3 fun b ↦ all3 fun c ↦ all3 fun x₀ ↦ all3 fun x₁ ↦ all3 fun x₂ ↦
    if Nat.ble x₀.val a.val && Nat.ble x₁.val b.val && Nat.ble x₂.val c.val then
      (cliqueCoverE0 a b c).any (hasDel1Triple (x₀, x₁, x₂))
    else true

private lemma checkCoverA_eq_true (a : Fin 3) :
    checkCoverA a = true ↔ ∀ b c x₀ x₁ x₂ : Fin 3,
      x₀.val ≤ a.val → x₁.val ≤ b.val → x₂.val ≤ c.val →
      (cliqueCoverE0 a b c).any (hasDel1Triple (x₀, x₁, x₂)) = true := by
  simp only [checkCoverA, all3_eq_true]
  refine ⟨fun h b c x₀ x₁ x₂ hx₀ hx₁ hx₂ ↦ ?_, fun h b c x₀ x₁ x₂ ↦ ?_⟩
  · have hbc := h b c x₀ x₁ x₂
    have hb0 : Nat.ble x₀.val a.val = true := Nat.ble_eq.mpr hx₀
    have hb1 : Nat.ble x₁.val b.val = true := Nat.ble_eq.mpr hx₁
    have hb2 : Nat.ble x₂.val c.val = true := Nat.ble_eq.mpr hx₂
    simpa [hb0, hb1, hb2] using hbc
  · by_cases hcond :
        (Nat.ble x₀.val a.val && Nat.ble x₁.val b.val && Nat.ble x₂.val c.val) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
      exact h b c x₀ x₁ x₂ hcond.1.1 hcond.1.2 hcond.2
    · simp [hcond]

private lemma cliqueCoverE0_covers (r1 r0 : Fin 3 → Fin 3) (hle : ∀ j : Fin 3, r0 j ≤ r1 j) :
    ∃ y ∈ cliqueCoverE0 (r1 0) (r1 1) (r1 2), IsSubseqOf r0 (v2 y) := by
  have hcov : ∀ a : Fin 3, checkCoverA a = true := fun a ↦ by fin_cases a <;> rfl
  have hany := (checkCoverA_eq_true (r1 0)).mp (hcov (r1 0))
    (r1 1) (r1 2) (r0 0) (r0 1) (r0 2) (hle 0) (hle 1) (hle 2)
  rw [List.any_eq_true] at hany
  rcases hany with ⟨y, hy_mem, hy_del⟩
  have hr0 : r0 = v3 (r0 0, r0 1, r0 2) := by ext j; fin_cases j <;> rfl
  refine ⟨y, hy_mem, ?_⟩
  rw [hr0]
  exact (hasDel1Triple_iff_isSubseqOf _ _).mp hy_del

private lemma cliqueCoverE0_weighted_sum :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      (3 - a.val) * (3 - b.val) * (3 - c.val) * (cliqueCoverE0 a b c).length) = 364 := by
  decide

private lemma card_ici_fin3 (x : Fin 3) : Fintype.card {y : Fin 3 // x ≤ y} = 3 - x.val := by
  fin_cases x <;> decide

private lemma card_ge_vec3 (r1 : Fin 3 → Fin 3) :
    (Finset.univ.filter fun r2 : Fin 3 → Fin 3 ↦ ∀ j : Fin 3, r1 j ≤ r2 j).card =
      (3 - (r1 0).val) * (3 - (r1 1).val) * (3 - (r1 2).val) := by
  let e : {r2 : Fin 3 → Fin 3 // ∀ j : Fin 3, r1 j ≤ r2 j} ≃
      ((j : Fin 3) → {x : Fin 3 // r1 j ≤ x}) :=
    { toFun := fun r2 j ↦ ⟨r2.1 j, r2.2 j⟩
      invFun := fun f ↦ ⟨fun j ↦ (f j).1, fun j ↦ (f j).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  simp only [card_ici_fin3, Fin.prod_univ_three]

/-- Sharp upper bound on the maximum size of a $3$-ary $3$-resolution $(1,0,0)$-CDCC of length $3$:
$A_{3,3}^D(3; (1,0,0)) \le 364$. -/
theorem maxDelCodeCard_three_three_three_row0_le :
    maxDelCodeCard 3 3 3 (fun t ↦ if t = 0 then 1 else 0) ≤ 364 := by
  classical
  refine maxDelCodeCard_le_of_forall fun C hC ↦ ?_
  let key : OrderedSeq 3 3 3 → (Fin 3 → Fin 3) × (Fin 3 → Fin 3) :=
    fun c ↦ (seqRow c 1, seqRow c 2)
  have hfib : C.card = ∑ p ∈ Finset.univ, (C.filter fun c ↦ key c = p).card := by
    simpa [Finset.mem_univ] using
      (Finset.card_eq_sum_card_fiberwise (f := key) (s := C) (t := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _)
  rw [hfib, Fintype.sum_prod_type]
  have hzero_ge : ∀ r1 : Fin 3 → Fin 3,
      ∑ r2 : Fin 3 → Fin 3, (C.filter fun c ↦ key c = (r1, r2)).card =
        ∑ r2 ∈ Finset.univ.filter (fun r2 : Fin 3 → Fin 3 ↦ ∀ j, r1 j ≤ r2 j),
          (C.filter fun c ↦ key c = (r1, r2)).card := by
    intro r1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r2 : Fin 3 → Fin 3 ↦ ∀ j, r1 j ≤ r2 j)]
    suffices h0 : ∑ r2 ∈ Finset.univ.filter (fun r2 : Fin 3 → Fin 3 ↦ ¬ ∀ j, r1 j ≤ r2 j),
        (C.filter fun c ↦ key c = (r1, r2)).card = 0 by omega
    refine Finset.sum_eq_zero fun r2 hr2 ↦ ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hkey
    apply (Finset.mem_filter.mp hr2).2
    intro j
    have h12 : seqRow c 1 ≤ seqRow c 2 := fun t ↦ seqRow_mono c (by decide : (1 : Fin 3) ≤ 2) t
    have h1 : seqRow c 1 = r1 := congrArg Prod.fst hkey
    have h2 : seqRow c 2 = r2 := congrArg Prod.snd hkey
    rw [← h1, ← h2]
    exact h12 j
  have hper_fiber : ∀ r1 r2 : Fin 3 → Fin 3,
      (C.filter fun c ↦ key c = (r1, r2)).card ≤
        (cliqueCoverE0 (r1 0) (r1 1) (r1 2)).length := by
    intro r1 r2
    let fib := C.filter fun c ↦ key c = (r1, r2)
    have hcov : ∀ c ∈ fib,
        ∃ y ∈ cliqueCoverE0 (r1 0) (r1 1) (r1 2), IsSubseqOf (seqRow c 0) (v2 y) := by
      intro c hc
      refine cliqueCoverE0_covers r1 (seqRow c 0) fun j ↦ ?_
      have h01 := seqRow_mono c (by decide : (0 : Fin 3) ≤ 1) j
      have h1 : seqRow c 1 = r1 := congrArg Prod.fst (Finset.mem_filter.mp hc).2
      rw [← h1]
      exact h01
    let pick : OrderedSeq 3 3 3 → Fin 3 × Fin 3 := fun c ↦
      if hc : c ∈ fib then Classical.choose (hcov c hc) else (0, 0)
    have hinj : Set.InjOn pick (fib : Set (OrderedSeq 3 3 3)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have hc₁' : c₁ ∈ fib := hc₁
      have hc₂' : c₂ ∈ fib := hc₂
      have hp₁ := Classical.choose_spec (hcov c₁ hc₁')
      have hp₂ := Classical.choose_spec (hcov c₂ hc₂')
      have hpick_eq : Classical.choose (hcov c₁ hc₁') = Classical.choose (hcov c₂ hc₂') := by
        simpa [pick, hc₁', hc₂'] using heq
      let y0 := Classical.choose (hcov c₁ hc₁')
      let yTuple : (i : Fin 3) → Fin (3 - if i = 0 then 1 else 0) → Fin 3 := fun i ↦
        match i with
        | 0 => fun t ↦ v2 y0 (t.cast rfl)
        | 1 => fun t ↦ r1 (t.cast rfl)
        | 2 => fun t ↦ r2 (t.cast rfl)
      have hsub_aux : ∀ c ∈ fib, IsSubseqOf (seqRow c 0) (v2 y0) →
          ∀ i : Fin 3, IsSubseqOf (seqRow c i) (yTuple i) := by
        intro c hc hy0 i
        have hkc := (Finset.mem_filter.mp hc).2
        have h1 : seqRow c 1 = r1 := congrArg Prod.fst hkc
        have h2 : seqRow c 2 = r2 := congrArg Prod.snd hkc
        fin_cases i
        · exact hy0
        · change IsSubseqOf (seqRow c 1) (fun t ↦ r1 (t.cast rfl))
          rw [h1]; exact isSubseqOf_self_cast rfl r1
        · change IsSubseqOf (seqRow c 2) (fun t ↦ r2 (t.cast rfl))
          rw [h2]; exact isSubseqOf_self_cast rfl r2
      exact hC c₁ (Finset.mem_filter.mp hc₁').1 c₂ (Finset.mem_filter.mp hc₂').1 yTuple
        (hsub_aux c₁ hc₁' hp₁.2) (hsub_aux c₂ hc₂' (by simpa [y0, hpick_eq] using hp₂.2))
    calc
      fib.card = (fib.image pick).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (cliqueCoverE0 (r1 0) (r1 1) (r1 2)).toFinset.card := by
        refine Finset.card_le_card fun y hy ↦ ?_
        rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
        simp only [List.mem_toFinset, pick, hc, ↓reduceDIte]
        exact (Classical.choose_spec (hcov c hc)).1
      _ ≤ (cliqueCoverE0 (r1 0) (r1 1) (r1 2)).length := List.toFinset_card_le _
  let e3 : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
    { toFun := fun f ↦ (f 0, f 1, f 2)
      invFun := v3
      left_inv := fun f ↦ by ext j; fin_cases j <;> rfl
      right_inv := fun ⟨a, b, c⟩ ↦ rfl }
  calc
    ∑ r1 : Fin 3 → Fin 3, ∑ r2 : Fin 3 → Fin 3, (C.filter fun c ↦ key c = (r1, r2)).card
        = ∑ r1 : Fin 3 → Fin 3,
            ∑ r2 ∈ Finset.univ.filter (fun r2 : Fin 3 → Fin 3 ↦ ∀ j, r1 j ≤ r2 j),
              (C.filter fun c ↦ key c = (r1, r2)).card :=
          Finset.sum_congr rfl fun r1 _ ↦ hzero_ge r1
    _ ≤ ∑ r1 : Fin 3 → Fin 3,
          ∑ _r2 ∈ Finset.univ.filter (fun r2 : Fin 3 → Fin 3 ↦ ∀ j, r1 j ≤ r2 j),
            (cliqueCoverE0 (r1 0) (r1 1) (r1 2)).length := by
          refine Finset.sum_le_sum fun r1 _ ↦ Finset.sum_le_sum fun r2 _ ↦ hper_fiber r1 r2
    _ = ∑ r1 : Fin 3 → Fin 3,
          (3 - (r1 0).val) * (3 - (r1 1).val) * (3 - (r1 2).val) *
            (cliqueCoverE0 (r1 0) (r1 1) (r1 2)).length := by
          refine Finset.sum_congr rfl fun r1 _ ↦ ?_
          rw [Finset.sum_const, smul_eq_mul, card_ge_vec3]
    _ = ∑ p : Fin 3 × Fin 3 × Fin 3,
          (3 - p.1.val) * (3 - p.2.1.val) * (3 - p.2.2.val) *
            (cliqueCoverE0 p.1 p.2.1 p.2.2).length :=
          (Equiv.sum_comp e3.symm (fun r1 : Fin 3 → Fin 3 ↦
            (3 - (r1 0).val) * (3 - (r1 1).val) * (3 - (r1 2).val) *
              (cliqueCoverE0 (r1 0) (r1 1) (r1 2)).length)).symm
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (3 - a.val) * (3 - b.val) * (3 - c.val) * (cliqueCoverE0 a b c).length := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Fintype.sum_prod_type]
    _ = 364 := cliqueCoverE0_weighted_sum

/-- Explicit 27-element ordering of `Fin 3 × Fin 3 × Fin 3` used by the greedy fiber construction
of `codeE1_333`. -/
def greedyOrderE1 : List (Fin 3 × Fin 3 × Fin 3) :=
  [ (0, 0, 0), (1, 1, 1), (1, 1, 0), (1, 0, 1), (2, 2, 2), (0, 1, 1), (2, 1, 1)
  , (2, 2, 1), (2, 0, 1), (0, 0, 1), (0, 2, 1), (0, 2, 0), (1, 0, 0), (1, 1, 2)
  , (1, 2, 2), (1, 2, 0), (1, 2, 1), (2, 1, 0), (2, 0, 0), (1, 0, 2), (0, 2, 2)
  , (0, 0, 2), (2, 2, 0), (0, 1, 0), (2, 1, 2), (0, 1, 2), (2, 0, 2) ]

/-- Boolean test that two length-3 ternary triples have disjoint single-deletion balls. -/
def tripleDisjoint (u v : Fin 3 × Fin 3 × Fin 3) : Bool :=
  let pne := fun (a₁ a₂ b₁ b₂ : Fin 3) ↦ !(Nat.beq a₁.val b₁.val && Nat.beq a₂.val b₂.val)
  pne u.2.1 u.2.2 v.2.1 v.2.2 && pne u.2.1 u.2.2 v.1 v.2.2 && pne u.2.1 u.2.2 v.1 v.2.1 &&
  pne u.1 u.2.2 v.2.1 v.2.2 && pne u.1 u.2.2 v.1 v.2.2 && pne u.1 u.2.2 v.1 v.2.1 &&
  pne u.1 u.2.1 v.2.1 v.2.2 && pne u.1 u.2.1 v.1 v.2.2 && pne u.1 u.2.1 v.1 v.2.1

private lemma tripleDisjoint_iff (u v : Fin 3 × Fin 3 × Fin 3) :
    tripleDisjoint u v = true ↔
      ∀ y : Fin 2 → Fin 3, ¬ (IsSubseqOf (v3 u) y ∧ IsSubseqOf (v3 v) y) := by
  have h1 : tripleDisjoint u v = true ↔
      ∀ d₁ d₂ : Fin 3, del1At d₁ u ≠ del1At d₂ v := by
    simp only [forall_fin3, del1At]
    simp only [tripleDisjoint, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      Nat.beq_eq, Fin.ext_iff, Prod.ext_iff, ne_eq, not_and, and_assoc]
  rw [h1]
  constructor
  · intro h y ⟨hyu, hyv⟩
    have hy_eq : y = v2 (y 0, y 1) := by ext i; fin_cases i <;> rfl
    rw [hy_eq, isSubseqOf_v3_v2] at hyu hyv
    rcases hyu with ⟨d₁, hd₁⟩
    rcases hyv with ⟨d₂, hd₂⟩
    exact h d₁ d₂ (hd₁.symm.trans hd₂)
  · intro h d₁ d₂ heq
    refine h (v2 (del1At d₁ u)) ⟨?_, ?_⟩
    · exact (isSubseqOf_v3_v2 u _).mpr ⟨d₁, rfl⟩
    · exact (isSubseqOf_v3_v2 v _).mpr ⟨d₂, heq⟩

private lemma tripleDisjoint_self (v : Fin 3 × Fin 3 × Fin 3) : tripleDisjoint v v = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact ((tripleDisjoint_iff v v).mp h) (fun i ↦ v3 v ((0 : Fin 3).succAbove i))
    ⟨(isSubseqOf_succ_iff (v3 v) _).mpr ⟨0, fun _ ↦ rfl⟩,
     (isSubseqOf_succ_iff (v3 v) _).mpr ⟨0, fun _ ↦ rfl⟩⟩

/-- Canonical enumeration of the $6$ ordered pairs $(a, c) \in \Sigma_3^2$ with $a \le c$. -/
def validColPair : Fin 6 → Fin 3 × Fin 3
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (1, 1) | 4 => (1, 2) | 5 => (2, 2)

private lemma validColPair_injective : Function.Injective validColPair := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [validColPair]

/-- Boolean interval-containment check `r0 ≤ v ≤ r2` on `Fin 3 × Fin 3 × Fin 3`. -/
def tripleBetween (r0 r2 v : Fin 3 × Fin 3 × Fin 3) : Bool :=
  Nat.ble r0.1.val v.1.val && Nat.ble r0.2.1.val v.2.1.val &&
  Nat.ble r0.2.2.val v.2.2.val && Nat.ble v.1.val r2.1.val &&
  Nat.ble v.2.1.val r2.2.1.val && Nat.ble v.2.2.val r2.2.2.val

private lemma tripleBetween_iff (r0 r2 v : Fin 3 × Fin 3 × Fin 3) :
    tripleBetween r0 r2 v = true ↔
      (r0.1 ≤ v.1 ∧ r0.2.1 ≤ v.2.1 ∧ r0.2.2 ≤ v.2.2 ∧
       v.1 ≤ r2.1 ∧ v.2.1 ≤ r2.2.1 ∧ v.2.2 ≤ r2.2.2) := by
  simp only [tripleBetween, Bool.and_eq_true, Nat.ble_eq, and_assoc]
  rfl

/-- Greedy single-deletion independent set in the fiber determined by `(row 0, row 2)` pair
`(c₀, c₁, c₂) : Fin 6 × Fin 6 × Fin 6`. -/
def greedyFiberE1 (c₀ c₁ c₂ : Fin 6) : List (Fin 3 × Fin 3 × Fin 3) :=
  let r0 : Fin 3 × Fin 3 × Fin 3 :=
    ((validColPair c₀).1, (validColPair c₁).1, (validColPair c₂).1)
  let r2 : Fin 3 × Fin 3 × Fin 3 :=
    ((validColPair c₀).2, (validColPair c₁).2, (validColPair c₂).2)
  greedyOrderE1.foldl (fun acc v ↦
    if tripleBetween r0 r2 v && acc.all (fun u ↦ tripleDisjoint u v) then v :: acc else acc) []

private lemma greedyFiberE1_spec (c₀ c₁ c₂ : Fin 6) :
    (∀ u ∈ greedyFiberE1 c₀ c₁ c₂,
      tripleBetween ((validColPair c₀).1, (validColPair c₁).1, (validColPair c₂).1)
        ((validColPair c₀).2, (validColPair c₁).2, (validColPair c₂).2) u = true) ∧
      (greedyFiberE1 c₀ c₁ c₂).Pairwise (fun u v ↦ tripleDisjoint u v = true) := by
  let r0 : Fin 3 × Fin 3 × Fin 3 :=
    ((validColPair c₀).1, (validColPair c₁).1, (validColPair c₂).1)
  let r2 : Fin 3 × Fin 3 × Fin 3 :=
    ((validColPair c₀).2, (validColPair c₁).2, (validColPair c₂).2)
  let step : List (Fin 3 × Fin 3 × Fin 3) → Fin 3 × Fin 3 × Fin 3 →
      List (Fin 3 × Fin 3 × Fin 3) :=
    fun acc v ↦
      if tripleBetween r0 r2 v && acc.all (fun u ↦ tripleDisjoint u v) then v :: acc else acc
  suffices h : ∀ (vs acc : List (Fin 3 × Fin 3 × Fin 3)),
      (∀ u ∈ acc, tripleBetween r0 r2 u = true) →
      (acc.Pairwise fun u v ↦ tripleDisjoint u v = true) →
      (∀ u ∈ vs.foldl step acc, tripleBetween r0 r2 u = true) ∧
        (vs.foldl step acc).Pairwise fun u v ↦ tripleDisjoint u v = true from
    h greedyOrderE1 [] (fun _ hmem ↦ False.elim (List.not_mem_nil hmem)) List.Pairwise.nil
  intro vs
  induction vs with
  | nil => intro acc h1 h2; exact ⟨h1, h2⟩
  | cons v vs ih =>
    intro acc h1 h2
    change (∀ u ∈ vs.foldl step (step acc v), _) ∧ (vs.foldl step (step acc v)).Pairwise _
    apply ih
    · intro u hu
      dsimp only [step] at hu
      split_ifs at hu with hcond
      · simp only [Bool.and_eq_true, List.all_eq_true] at hcond
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact hcond.1
        · exact h1 u hu
      · exact h1 u hu
    · dsimp only [step]
      split_ifs with hcond
      · simp only [Bool.and_eq_true, List.all_eq_true] at hcond
        refine List.Pairwise.cons ?_ h2
        intro u hu
        have hdisj := hcond.2 u hu
        rw [tripleDisjoint_iff] at hdisj ⊢
        intro y ⟨hyv, hyu⟩
        exact hdisj y ⟨hyu, hyv⟩
      · exact h2

private lemma greedyFiberE1_nodup (c₀ c₁ c₂ : Fin 6) : (greedyFiberE1 c₀ c₁ c₂).Nodup := by
  refine (greedyFiberE1_spec c₀ c₁ c₂).2.imp ?_
  intro u v huv heq; subst heq; simp [tripleDisjoint_self] at huv

private lemma greedyFiberE1_disjoint {c₀ c₁ c₂ : Fin 6} {r1₁ r1₂ : Fin 3 × Fin 3 × Fin 3}
    (h₁ : r1₁ ∈ greedyFiberE1 c₀ c₁ c₂) (h₂ : r1₂ ∈ greedyFiberE1 c₀ c₁ c₂) (hne : r1₁ ≠ r1₂) :
    ∀ y : Fin 2 → Fin 3, ¬ (IsSubseqOf (v3 r1₁) y ∧ IsSubseqOf (v3 r1₂) y) := by
  have hpair := (greedyFiberE1_spec c₀ c₁ c₂).2
  rw [List.pairwise_iff_getElem] at hpair
  obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem h₁
  obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem h₂
  have hne_idx : i₁ ≠ i₂ := fun heq ↦ hne (hget₁.symm.trans (heq ▸ hget₂))
  rcases lt_or_gt_of_ne hne_idx with hlt | hlt
  · have hdisj := hpair i₁ i₂ hi₁ hi₂ hlt
    rw [hget₁, hget₂] at hdisj
    exact (tripleDisjoint_iff _ _).mp hdisj
  · have hdisj := hpair i₂ i₁ hi₂ hi₁ hlt
    rw [hget₁, hget₂] at hdisj
    intro y ⟨hy1, hy2⟩
    exact (tripleDisjoint_iff _ _).mp hdisj y ⟨hy2, hy1⟩

/-- Construct an ordered sequence in $\Phi_{3,3}^3$ from fiber index `(c₀, c₁, c₂)` and middle
row `r1`. -/
def embedTriple333 (p : Fin 6 × Fin 6 × Fin 6) (r1 : Fin 3 × Fin 3 × Fin 3) :
    OrderedSeq 3 3 3 :=
  let r0 : Fin 3 × Fin 3 × Fin 3 :=
    ((validColPair p.1).1, (validColPair p.2.1).1, (validColPair p.2.2).1)
  let r2 : Fin 3 × Fin 3 × Fin 3 :=
    ((validColPair p.1).2, (validColPair p.2.1).2, (validColPair p.2.2).2)
  if h : r0.1 ≤ r1.1 ∧ r0.2.1 ≤ r1.2.1 ∧ r0.2.2 ≤ r1.2.2 ∧
      r1.1 ≤ r2.1 ∧ r1.2.1 ≤ r2.2.1 ∧ r1.2.2 ≤ r2.2.2 then
    fun j ↦
      ⟨fun i ↦ match i with
        | 0 => match j with | 0 => r0.1 | 1 => r0.2.1 | 2 => r0.2.2
        | 1 => match j with | 0 => r1.1 | 1 => r1.2.1 | 2 => r1.2.2
        | 2 => match j with | 0 => r2.1 | 1 => r2.2.1 | 2 => r2.2.2,
        fun i₁ i₂ hij ↦ by
          fin_cases i₁ <;> fin_cases i₂
          · exact le_rfl
          · fin_cases j <;> dsimp <;> tauto
          · fin_cases j <;> dsimp
            · exact h.1.trans h.2.2.2.1
            · exact h.2.1.trans h.2.2.2.2.1
            · exact h.2.2.1.trans h.2.2.2.2.2
          · exact absurd hij (by decide)
          · exact le_rfl
          · fin_cases j <;> dsimp <;> tauto
          · exact absurd hij (by decide)
          · exact absurd hij (by decide)
          · exact le_rfl⟩
  else
    fun _ ↦ ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩

private lemma embedTriple333_rows {p : Fin 6 × Fin 6 × Fin 6} {r1 : Fin 3 × Fin 3 × Fin 3}
    (hr1 : r1 ∈ greedyFiberE1 p.1 p.2.1 p.2.2) :
    seqRow (embedTriple333 p r1) 0 =
      v3 ((validColPair p.1).1, (validColPair p.2.1).1, (validColPair p.2.2).1) ∧
    seqRow (embedTriple333 p r1) 1 = v3 r1 ∧
    seqRow (embedTriple333 p r1) 2 =
      v3 ((validColPair p.1).2, (validColPair p.2.1).2, (validColPair p.2.2).2) := by
  have hbounds :
      (validColPair p.1).1 ≤ r1.1 ∧ (validColPair p.2.1).1 ≤ r1.2.1 ∧
      (validColPair p.2.2).1 ≤ r1.2.2 ∧ r1.1 ≤ (validColPair p.1).2 ∧
      r1.2.1 ≤ (validColPair p.2.1).2 ∧ r1.2.2 ≤ (validColPair p.2.2).2 :=
    (tripleBetween_iff _ _ _).mp ((greedyFiberE1_spec p.1 p.2.1 p.2.2).1 _ hr1)
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext j
    dsimp only [embedTriple333, seqRow_apply]
    split_ifs
    fin_cases j <;> rfl

/-- Explicit $368$-word $(0,1,0)$-CDCC in $\Phi_{3,3}^3$ built by greedy selection over all $216$
valid `(row 0, row 2)` fibers. -/
@[irreducible] def codeE1_333 : Finset (OrderedSeq 3 3 3) :=
  Finset.univ.biUnion fun p : Fin 6 × Fin 6 × Fin 6 ↦
    (greedyFiberE1 p.1 p.2.1 p.2.2).toFinset.image (embedTriple333 p)

@[simp]
theorem mem_codeE1_333_iff {s : OrderedSeq 3 3 3} :
    s ∈ codeE1_333 ↔ ∃ p : Fin 6 × Fin 6 × Fin 6,
      ∃ r1 ∈ greedyFiberE1 p.1 p.2.1 p.2.2, embedTriple333 p r1 = s := by
  unfold codeE1_333
  simp

private def greedyRow6 (c₀ c₁ : Fin 6) : ℕ :=
  (greedyFiberE1 c₀ c₁ 0).length + ((greedyFiberE1 c₀ c₁ 1).length +
  ((greedyFiberE1 c₀ c₁ 2).length + ((greedyFiberE1 c₀ c₁ 3).length +
  ((greedyFiberE1 c₀ c₁ 4).length + (greedyFiberE1 c₀ c₁ 5).length))))

private def greedyRow36 (c₀ : Fin 6) : ℕ :=
  greedyRow6 c₀ 0 + (greedyRow6 c₀ 1 + (greedyRow6 c₀ 2 +
  (greedyRow6 c₀ 3 + (greedyRow6 c₀ 4 + greedyRow6 c₀ 5))))

private lemma greedyRow36_0 : greedyRow36 0 = 46 := rfl
private lemma greedyRow36_1 : greedyRow36 1 = 73 := rfl
private lemma greedyRow36_2 : greedyRow36 2 = 84 := rfl
private lemma greedyRow36_3 : greedyRow36 3 = 46 := rfl
private lemma greedyRow36_4 : greedyRow36 4 = 73 := rfl
private lemma greedyRow36_5 : greedyRow36 5 = 46 := rfl

private lemma sum_fin6 (f : Fin 6 → ℕ) :
    (∑ i : Fin 6, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private lemma greedyFiberE1_sum_eq :
    (∑ p : Fin 6 × Fin 6 × Fin 6, (greedyFiberE1 p.1 p.2.1 p.2.2).length) = 368 := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun c₀ _ ↦ Fintype.sum_prod_type _).trans ?_
  have hrow : ∀ c₀ : Fin 6,
      (∑ c₁ : Fin 6, ∑ c₂ : Fin 6, (greedyFiberE1 c₀ c₁ c₂).length) = greedyRow36 c₀ := by
    intro c₀; simp only [sum_fin6]; rfl
  simp_rw [hrow]
  rw [sum_fin6, greedyRow36_0, greedyRow36_1, greedyRow36_2, greedyRow36_3,
    greedyRow36_4, greedyRow36_5]

/-- Cardinality of `codeE1_333` equals `368`. -/
theorem card_codeE1_333 : codeE1_333.card = 368 := by
  unfold codeE1_333
  rw [Finset.card_biUnion]
  · have hfib : ∀ p : Fin 6 × Fin 6 × Fin 6,
        ((greedyFiberE1 p.1 p.2.1 p.2.2).toFinset.image (embedTriple333 p)).card =
          (greedyFiberE1 p.1 p.2.1 p.2.2).length := by
      intro p
      rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup (greedyFiberE1_nodup _ _ _)]
      intro r1 hr1 r2 hr2 heq
      have hrow1 := (embedTriple333_rows (List.mem_toFinset.mp hr1)).2.1
      have hrow2 := (embedTriple333_rows (List.mem_toFinset.mp hr2)).2.1
      have hv : v3 r1 = v3 r2 :=
        hrow1.symm.trans ((congrArg (fun s ↦ seqRow s 1) heq).trans hrow2)
      exact Prod.ext (congrFun hv 0) (Prod.ext (congrFun hv 1) (congrFun hv 2))
    rw [Finset.sum_congr rfl fun p _ ↦ hfib p]
    exact greedyFiberE1_sum_eq
  · intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rcases Finset.mem_image.mp hs₁ with ⟨r1₁, hr1₁, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨r1₂, hr1₂, heq⟩
    have hrow₁ := embedTriple333_rows (List.mem_toFinset.mp hr1₁)
    have hrow₂ := embedTriple333_rows (List.mem_toFinset.mp hr1₂)
    have h0 : v3 ((validColPair p₁.1).1, (validColPair p₁.2.1).1, (validColPair p₁.2.2).1) =
        v3 ((validColPair p₂.1).1, (validColPair p₂.2.1).1, (validColPair p₂.2.2).1) :=
      hrow₁.1.symm.trans ((congrArg (fun s ↦ seqRow s 0) heq.symm).trans hrow₂.1)
    have h2 : v3 ((validColPair p₁.1).2, (validColPair p₁.2.1).2, (validColPair p₁.2.2).2) =
        v3 ((validColPair p₂.1).2, (validColPair p₂.2.1).2, (validColPair p₂.2.2).2) :=
      hrow₁.2.2.symm.trans ((congrArg (fun s ↦ seqRow s 2) heq.symm).trans hrow₂.2.2)
    have ha : p₁.1 = p₂.1 := validColPair_injective (Prod.ext (congrFun h0 0) (congrFun h2 0))
    have hb : p₁.2.1 = p₂.2.1 := validColPair_injective (Prod.ext (congrFun h0 1) (congrFun h2 1))
    have hc : p₁.2.2 = p₂.2.2 := validColPair_injective (Prod.ext (congrFun h0 2) (congrFun h2 2))
    exact hne (Prod.ext ha (Prod.ext hb hc))

/-- `codeE1_333` is a valid $3$-ary $3$-resolution $(0,1,0)$-CDCC of length $3$. -/
theorem isDelCDCC_codeE1_333 :
    IsDelCDCC (fun t : Fin 3 ↦ if t = 1 then 1 else 0) codeE1_333 := by
  intro c₁ hc₁ c₂ hc₂ y hy₁ hy₂
  rw [mem_codeE1_333_iff] at hc₁ hc₂
  rcases hc₁ with ⟨⟨a₁, b₁, c₁'⟩, r1₁, hr1₁, rfl⟩
  rcases hc₂ with ⟨⟨a₂, b₂, c₂'⟩, r1₂, hr1₂, rfl⟩
  have hr₁ := embedTriple333_rows hr1₁
  have hr₂ := embedTriple333_rows hr1₂
  have hrow0 : v3 ((validColPair a₁).1, (validColPair b₁).1, (validColPair c₁').1) =
      v3 ((validColPair a₂).1, (validColPair b₂).1, (validColPair c₂').1) :=
    hr₁.1.symm.trans ((isSubseqOf_zero_eq (isSubseqOf_cast rfl (hy₁ 0))).trans
      ((isSubseqOf_zero_eq (isSubseqOf_cast rfl (hy₂ 0))).symm.trans hr₂.1))
  have hrow2 : v3 ((validColPair a₁).2, (validColPair b₁).2, (validColPair c₁').2) =
      v3 ((validColPair a₂).2, (validColPair b₂).2, (validColPair c₂').2) :=
    hr₁.2.2.symm.trans ((isSubseqOf_zero_eq (isSubseqOf_cast rfl (hy₁ 2))).trans
      ((isSubseqOf_zero_eq (isSubseqOf_cast rfl (hy₂ 2))).symm.trans hr₂.2.2))
  have ha : a₁ = a₂ := validColPair_injective (Prod.ext (congrFun hrow0 0) (congrFun hrow2 0))
  have hb : b₁ = b₂ := validColPair_injective (Prod.ext (congrFun hrow0 1) (congrFun hrow2 1))
  have hc : c₁' = c₂' := validColPair_injective (Prod.ext (congrFun hrow0 2) (congrFun hrow2 2))
  subst ha hb hc
  have hy1_1 : IsSubseqOf (v3 r1₁) (fun t : Fin 2 ↦ y 1 (t.cast (by simp))) := by
    rw [← hr₁.2.1]; exact isSubseqOf_cast (by simp) (hy₁ 1)
  have hy1_2 : IsSubseqOf (v3 r1₂) (fun t : Fin 2 ↦ y 1 (t.cast (by simp))) := by
    rw [← hr₂.2.1]; exact isSubseqOf_cast (by simp) (hy₂ 1)
  have hr1_eq : r1₁ = r1₂ := by
    by_contra hne
    exact greedyFiberE1_disjoint hr1₁ hr1₂ hne _ ⟨hy1_1, hy1_2⟩
  subst hr1_eq
  rfl

/-- Lower bound $368 \le A_{3,3}^D(3; (0,1,0))$. -/
theorem le_maxDelCodeCard_three_three_three_row1 :
    368 ≤ maxDelCodeCard 3 3 3 (fun t ↦ if t = 1 then 1 else 0) := by
  calc
    368 = codeE1_333.card := card_codeE1_333.symm
    _ ≤ maxDelCodeCard 3 3 3 (fun t ↦ if t = 1 then 1 else 0) :=
      card_le_maxDelCodeCard isDelCDCC_codeE1_333

/-- Counterexample refuting the general equality in **Corollary 3.1(ii)**:
$A_{3,3}^D(3; (1,0,0)) \ne A_{3,3}^D(3; (0,1,0))$. -/
theorem maxDelCodeCard_three_three_three_row0_ne_row1 :
    maxDelCodeCard 3 3 3 (fun t ↦ if t = 0 then 1 else 0) ≠
      maxDelCodeCard 3 3 3 (fun t ↦ if t = 1 then 1 else 0) := by
  have h0 := maxDelCodeCard_three_three_three_row0_le
  have h1 := le_maxDelCodeCard_three_three_three_row1
  omega

/-- Counterexample refuting the general claim of **Proposition 3.4** (`prop_delequal`):
$(1,0,0)$-CDCCs and $(0,1,0)$-CDCCs in $\Phi_{3,3}^3$ are not equivalent. -/
theorem not_isCodeFamilyEquiv_delCDCC_three_three_three :
    ¬ IsCodeFamilyEquiv
        (IsDelCDCC (q := 3) (k := 3) (n := 3) (fun t ↦ if t = 0 then 1 else 0))
        (IsDelCDCC (fun t ↦ if t = 1 then 1 else 0)) := by
  intro heqv
  exact maxDelCodeCard_three_three_three_row0_ne_row1 (maxDelCodeCard_eq_of_equiv heqv)

end Prop34Counterexamples

end Papers.arxiv_2602_16406
