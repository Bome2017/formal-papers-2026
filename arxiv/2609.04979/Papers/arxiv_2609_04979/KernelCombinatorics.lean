module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, Louxin Zhang, "A Short
   Combinatorial Proof of the Pons-Batle Identity for Counting Tree-Child Networks",
   arXiv:2609.04979, https://arxiv.org/abs/2609.04979v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Kernels, Sequential Edge Insertions, and Target Choices

This module formalizes the combinatorial kernels `Q₀, K₀, K₁, K₂, K₃, K₄` of Yu and Zhang
(`arXiv:2609.04979`), their kernel identities (`lem:kernelid`), and the finite combinatorial
choice types used in root-split edge insertion and non-free leaf counting:

1. **Kernel definitions and identities**: `targetEdgeCountT`, `targetEdgeCountR`, `kernelQ0`,
   `kernelK0`, `kernelK1`, `kernelK2`, `kernelK3`, `kernelK4`, together with
   `ascFactorial_sub_one_add`, `targetEdgeCountT_add_two_mul_R`,
   `kernelQ0_add_targetEdgeCountR`, `kernelK0_eq_K1_add_K3`, `kernelK0_eq_K2_add_K4`, and
   `mul_kernelK0_eq_mul_K4`.
2. **Sequential insertion choices and bucket partitions**: `SeqInsertionChoice`,
   `BucketPartition`, `BucketPartition.insertLast`, `BucketPartition.removeLast`,
   `seqInsertionEquivBucketPartition`, `seqInsertionEquivBucketPartition_bucket_nil_iff`, and the
   counting formulas `card_seqInsertionChoice`, `card_seqInsertionChoice_avoid`,
   `card_seqInsertionChoice_hit`.
3. **Target free-node choices**: `TargetChoiceT`, `TargetChoiceR`, `TargetChoice`, their total
   counts (`card_targetChoiceT`, `card_targetChoiceR`, `card_targetChoice`), and their
   `u₀`-avoiding and `u₀`-containing refinements.

## Main declarations

- `targetEdgeCountT`, `targetEdgeCountR`, `kernelQ0`, `kernelK0`, `kernelK1`, `kernelK2`,
  `kernelK3`, `kernelK4`
- `ascFactorial_sub_one_add`, `targetEdgeCountT_add_two_mul_R`, `kernelQ0_add_targetEdgeCountR`,
  `kernelK0_eq_K1_add_K3`, `kernelK0_eq_K2_add_K4`, `mul_kernelK0_eq_mul_K4`
- `SeqInsertionChoice`, `card_seqInsertionChoice`, `card_seqInsertionChoice_avoid`,
  `card_seqInsertionChoice_hit`
- `BucketPartition`, `BucketPartition.insertLast`, `BucketPartition.removeLast`,
  `seqInsertionEquivBucketPartition`, `seqInsertionEquivBucketPartition_bucket_nil_iff`
- `TargetChoiceT`, `TargetChoiceR`, `TargetChoice`, `card_targetChoiceT`, `card_targetChoiceR`,
  `card_targetChoice`, `card_targetChoiceT_notMem`, `card_targetChoiceT_mem`,
  `card_targetChoiceR_notMem`, `card_targetChoiceR_mem`, `card_targetChoice_notMem_weighted`,
  `card_targetChoice_mem_weighted`

## Source correspondence

- `PB_Proof.tex`, Section 3
  and Section 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04979

open Finset Function

/-! ### 1. Kernels and `lem:kernelid` -/

/-- Target-side choices where every chosen free node is a free tree node (`c` of `p - j - 1`). -/
def targetEdgeCountT (p j c : ℕ) : ℕ :=
  2 ^ c * Nat.choose (p - j - 1) c

theorem targetEdgeCountT_def (p j c : ℕ) :
    targetEdgeCountT p j c = 2 ^ c * Nat.choose (p - j - 1) c := by rfl

@[simp]
theorem targetEdgeCountT_zero (p j : ℕ) : targetEdgeCountT p j 0 = 1 := by
  simp [targetEdgeCountT_def]

/-- Target-side choices where the root is among the `c` chosen free nodes (case **R**). -/
def targetEdgeCountR (p j c : ℕ) : ℕ :=
  if c = 0 then 0 else 2 ^ (c - 1) * Nat.choose (p - j - 1) (c - 1)

theorem targetEdgeCountR_def (p j c : ℕ) :
    targetEdgeCountR p j c =
      if c = 0 then 0 else 2 ^ (c - 1) * Nat.choose (p - j - 1) (c - 1) := by rfl

@[simp]
theorem targetEdgeCountR_zero (p j : ℕ) : targetEdgeCountR p j 0 = 0 := by
  simp [targetEdgeCountR_def]

theorem targetEdgeCountR_succ (p j c : ℕ) :
    targetEdgeCountR p j (c + 1) = 2 ^ c * Nat.choose (p - j - 1) c := by
  simp [targetEdgeCountR_def]

/-- The target-choice factor `Q₀ = 2^c \binom{p-j-1}{c} + 2^{c-1} \binom{p-j-1}{c-1}`. -/
def kernelQ0 (p j c : ℕ) : ℕ :=
  targetEdgeCountT p j c + targetEdgeCountR p j c

theorem kernelQ0_def (p j c : ℕ) :
    kernelQ0 p j c = targetEdgeCountT p j c + targetEdgeCountR p j c := by rfl

@[simp]
theorem kernelQ0_zero (p j : ℕ) : kernelQ0 p j 0 = 1 := by
  simp [kernelQ0_def]

/-- The main root-split kernel `K₀`. -/
def kernelK0 (n m p i j c : ℕ) : ℕ :=
  Nat.choose n m * 2 ^ c * Nat.choose (p - j) c * (2 * m + i - 1).ascFactorial c

theorem kernelK0_def (n m p i j c : ℕ) :
    kernelK0 n m p i j c =
      Nat.choose n m * 2 ^ c * Nat.choose (p - j) c * (2 * m + i - 1).ascFactorial c := by rfl

@[simp]
theorem kernelK0_zero (n m p i j : ℕ) : kernelK0 n m p i j 0 = Nat.choose n m := by
  simp [kernelK0_def]

/-- The source-avoiding kernel `K₁`. -/
def kernelK1 (n m p i j c : ℕ) : ℕ :=
  Nat.choose n m * 2 ^ c * Nat.choose (p - j) c * (2 * m + i - 2).ascFactorial c

theorem kernelK1_def (n m p i j c : ℕ) :
    kernelK1 n m p i j c =
      Nat.choose n m * 2 ^ c * Nat.choose (p - j) c * (2 * m + i - 2).ascFactorial c := by rfl

@[simp]
theorem kernelK1_zero (n m p i j : ℕ) : kernelK1 n m p i j 0 = Nat.choose n m := by
  simp [kernelK1_def]

/-- The target-avoiding kernel `K₂`. -/
def kernelK2 (n m p i j c : ℕ) : ℕ :=
  Nat.choose n m * 2 ^ c * Nat.choose (p - j - 1) c * (2 * m + i - 1).ascFactorial c

theorem kernelK2_def (n m p i j c : ℕ) :
    kernelK2 n m p i j c =
      Nat.choose n m * 2 ^ c * Nat.choose (p - j - 1) c * (2 * m + i - 1).ascFactorial c := by rfl

@[simp]
theorem kernelK2_zero (n m p i j : ℕ) : kernelK2 n m p i j 0 = Nat.choose n m := by
  simp [kernelK2_def]

/-- The source-hitting kernel `K₃`, set to `0` when `c = 0`. -/
def kernelK3 (n m p i j c : ℕ) : ℕ :=
  if c = 0 then 0
  else Nat.choose n m * 2 ^ c * Nat.choose (p - j) c * c * (2 * m + i - 1).ascFactorial (c - 1)

theorem kernelK3_def (n m p i j c : ℕ) :
    kernelK3 n m p i j c =
      if c = 0 then 0
      else Nat.choose n m * 2 ^ c * Nat.choose (p - j) c * c *
        (2 * m + i - 1).ascFactorial (c - 1) := by rfl

@[simp]
theorem kernelK3_zero (n m p i j : ℕ) : kernelK3 n m p i j 0 = 0 := by
  simp [kernelK3_def]

theorem kernelK3_succ (n m p i j c : ℕ) :
    kernelK3 n m p i j (c + 1) =
      Nat.choose n m * 2 ^ (c + 1) * Nat.choose (p - j) (c + 1) * (c + 1) *
        (2 * m + i - 1).ascFactorial c := by
  simp [kernelK3_def]

/-- The target-hitting kernel `K₄`, set to `0` when `c = 0`. -/
def kernelK4 (n m p i j c : ℕ) : ℕ :=
  if c = 0 then 0
  else Nat.choose n m * 2 ^ c * Nat.choose (p - j - 1) (c - 1) *
    (2 * m + i - 1).ascFactorial c

theorem kernelK4_def (n m p i j c : ℕ) :
    kernelK4 n m p i j c =
      if c = 0 then 0
      else Nat.choose n m * 2 ^ c * Nat.choose (p - j - 1) (c - 1) *
        (2 * m + i - 1).ascFactorial c := by rfl

@[simp]
theorem kernelK4_zero (n m p i j : ℕ) : kernelK4 n m p i j 0 = 0 := by
  simp [kernelK4_def]

theorem kernelK4_succ (n m p i j c : ℕ) :
    kernelK4 n m p i j (c + 1) =
      Nat.choose n m * 2 ^ (c + 1) * Nat.choose (p - j - 1) c *
        (2 * m + i - 1).ascFactorial (c + 1) := by
  simp [kernelK4_def]

/-- Rising factorial difference identity `s^{\overline{c}} = (s - 1)^{\overline{c}} +
c \cdot s^{\overline{c-1}}` for `1 ≤ s`. -/
theorem ascFactorial_sub_one_add {s : ℕ} (hs : 1 ≤ s) (c : ℕ) :
    s.ascFactorial c =
      (s - 1).ascFactorial c + (if c = 0 then 0 else c * s.ascFactorial (c - 1)) := by
  cases c with
  | zero => simp
  | succ k =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsucc : t.ascFactorial (k + 1) = t * (t + 1).ascFactorial k := by
      rw [Nat.ascFactorial_succ, ← Nat.succ_eq_add_one, Nat.succ_ascFactorial]
    rw [Nat.ascFactorial_succ, hsucc]
    ring

private theorem two_pow_choose_pred_add {t : ℕ} (ht : 1 ≤ t) (c : ℕ) :
    2 ^ c * Nat.choose (t - 1) c +
        (if c = 0 then 0 else 2 * (2 ^ (c - 1) * Nat.choose (t - 1) (c - 1))) =
      2 ^ c * Nat.choose t c := by
  cases c with
  | zero => simp
  | succ k =>
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' ht
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Nat.choose_succ_succ' u k, Nat.pow_succ']
    ring

/-- Multiplicity-2 root-split combination of case **T** and case **R** target counts (`j < p`). -/
theorem targetEdgeCountT_add_two_mul_R {p j : ℕ} (hjp : j < p) (c : ℕ) :
    targetEdgeCountT p j c + 2 * targetEdgeCountR p j c = 2 ^ c * Nat.choose (p - j) c := by
  rw [targetEdgeCountT_def, targetEdgeCountR_def]
  have hpj : 1 ≤ p - j := by omega
  have hstep := two_pow_choose_pred_add hpj c
  cases c with
  | zero => simp
  | succ k => simpa using hstep

/-- Pascal form for `Q₀` (`j < p`): `Q₀ + targetEdgeCountR = 2^c \binom{p - j}{c}`. -/
theorem kernelQ0_add_targetEdgeCountR {p j : ℕ} (hjp : j < p) (c : ℕ) :
    kernelQ0 p j c + targetEdgeCountR p j c = 2 ^ c * Nat.choose (p - j) c := by
  rw [kernelQ0_def, add_assoc, ← two_mul]
  exact targetEdgeCountT_add_two_mul_R hjp c

/-- Lemma `lem:kernelid`, first identity: `K₀ = K₁ + K₃` when `1 ≤ 2 * m + i - 1`. -/
theorem kernelK0_eq_K1_add_K3 {n m p i j c : ℕ} (hs : 1 ≤ 2 * m + i - 1) :
    kernelK0 n m p i j c = kernelK1 n m p i j c + kernelK3 n m p i j c := by
  rw [kernelK0_def, kernelK1_def, kernelK3_def]
  have hsub : 2 * m + i - 1 - 1 = 2 * m + i - 2 := by omega
  cases c with
  | zero => simp
  | succ k =>
    have hasc := ascFactorial_sub_one_add hs (k + 1)
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsub] at hasc
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hasc]
    ring

/-- Lemma `lem:kernelid`, second identity: `K₀ = K₂ + K₄` when `j < p`. -/
theorem kernelK0_eq_K2_add_K4 {n m p i j c : ℕ} (hjp : j < p) :
    kernelK0 n m p i j c = kernelK2 n m p i j c + kernelK4 n m p i j c := by
  rw [kernelK0_def, kernelK2_def, kernelK4_def]
  have hpj : 1 ≤ p - j := by omega
  cases c with
  | zero => simp
  | succ k =>
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' hpj
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hu, Nat.add_sub_cancel, Nat.choose_succ_succ' u k]
    ring

/-- Lemma `lem:kernelid`, third identity: `c * K₀ = (p - j) * K₄`. -/
theorem mul_kernelK0_eq_mul_K4 (n m p i j c : ℕ) :
    c * kernelK0 n m p i j c = (p - j) * kernelK4 n m p i j c := by
  rw [kernelK0_def, kernelK4_def]
  cases c with
  | zero => simp
  | succ k =>
    by_cases hpj : p - j = 0
    · simp [hpj]
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hpj)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [hu, Nat.add_sub_cancel]
      have hch := Nat.add_one_mul_choose_eq u k
      calc
        (k + 1) * (Nat.choose n m * 2 ^ (k + 1) * Nat.choose (u + 1) (k + 1) *
            (2 * m + i - 1).ascFactorial (k + 1))
          = Nat.choose n m * 2 ^ (k + 1) * (Nat.choose (u + 1) (k + 1) * (k + 1)) *
              (2 * m + i - 1).ascFactorial (k + 1) := by ring
        _ = Nat.choose n m * 2 ^ (k + 1) * ((u + 1) * Nat.choose u k) *
              (2 * m + i - 1).ascFactorial (k + 1) := by rw [← hch]
        _ = (u + 1) * (Nat.choose n m * 2 ^ (k + 1) * Nat.choose u k *
              (2 * m + i - 1).ascFactorial (k + 1)) := by ring

/-! ### 2. Sequential Insertion Choices and Bucket Partitions -/

/-- Sequential choices for inserting `c` cross edges into `E₀`: at step `r : Fin c`, we choose
either one of the original edges `E₀` or the incoming edge of a previously created tree node
`Fin r`. -/
abbrev SeqInsertionChoice (E₀ : Type*) (c : ℕ) : Type _ :=
  (r : Fin c) → E₀ ⊕ Fin r

/-- The number of sequential insertion choices into `E₀` in `c` steps is `|E₀|^{\overline{c}}`. -/
theorem card_seqInsertionChoice (E₀ : Type*) [Fintype E₀] (c : ℕ) :
    Fintype.card (SeqInsertionChoice E₀ c) = (Fintype.card E₀).ascFactorial c := by
  rw [Fintype.card_pi]
  have hprod : ∀ k : ℕ,
      (∏ r : Fin k, Fintype.card (E₀ ⊕ Fin r)) = (Fintype.card E₀).ascFactorial k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fintype.card_sum, Fintype.card_fin, Fin.val_last] at ih ⊢
      rw [ih, Nat.ascFactorial_succ, mul_comm]
  exact hprod c

private def subtypeSumNeEquiv {E₀ : Type*} (e₀ : E₀) (r : ℕ) :
    {x : E₀ ⊕ Fin r // x ≠ Sum.inl e₀} ≃ {e : E₀ // e ≠ e₀} ⊕ Fin r where
  toFun x := match hx : x.1 with
    | Sum.inl e => Sum.inl ⟨e, fun he ↦ x.2 (hx ▸ congrArg Sum.inl he)⟩
    | Sum.inr i => Sum.inr i
  invFun
    | Sum.inl e => ⟨Sum.inl e.1, fun h ↦ e.2 (Sum.inl.inj h)⟩
    | Sum.inr i => ⟨Sum.inr i, by simp⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    cases x <;> rfl
  right_inv y := by
    cases y <;> rfl

/-- Avoidance count: choices never selecting `Sum.inl e₀` have cardinality
`(|E₀| - 1)^{\overline{c}}`. -/
theorem card_seqInsertionChoice_avoid {E₀ : Type*} [Fintype E₀] [DecidableEq E₀]
    (e₀ : E₀) (c : ℕ) :
    Fintype.card {σ : SeqInsertionChoice E₀ c // ∀ r : Fin c, σ r ≠ Sum.inl e₀} =
      (Fintype.card E₀ - 1).ascFactorial c := by
  let heq1 :
      {σ : SeqInsertionChoice E₀ c // ∀ r : Fin c, σ r ≠ Sum.inl e₀} ≃
        ((r : Fin c) → {x : E₀ ⊕ Fin r // x ≠ Sum.inl e₀}) :=
    { toFun := fun σ r ↦ ⟨σ.1 r, σ.2 r⟩
      invFun := fun τ ↦ ⟨fun r ↦ (τ r).1, fun r ↦ (τ r).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have heq2 :
      ((r : Fin c) → {x : E₀ ⊕ Fin r // x ≠ Sum.inl e₀}) ≃
        SeqInsertionChoice {e : E₀ // e ≠ e₀} c :=
    Equiv.piCongrRight fun r ↦ subtypeSumNeEquiv e₀ r
  have h1 : Fintype.card {e : E₀ // e = e₀} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨e₀, rfl⟩, fun y ↦ Subtype.ext y.2⟩
  rw [Fintype.card_congr (heq1.trans heq2), card_seqInsertionChoice,
    Fintype.card_subtype_compl (fun e : E₀ ↦ e = e₀), h1]

/-- Hitting count: choices selecting `Sum.inl e₀` at least once have cardinality
`c * |E₀|^{\overline{c - 1}}` (and `0` for `c = 0`). -/
theorem card_seqInsertionChoice_hit {E₀ : Type*} [Fintype E₀] [DecidableEq E₀]
    (e₀ : E₀) (c : ℕ) :
    Fintype.card {σ : SeqInsertionChoice E₀ c // ∃ r : Fin c, σ r = Sum.inl e₀} =
      if c = 0 then 0 else c * (Fintype.card E₀).ascFactorial (c - 1) := by
  classical
  have hnot :
      Fintype.card {σ : SeqInsertionChoice E₀ c // ∃ r : Fin c, σ r = Sum.inl e₀} =
        Fintype.card {σ : SeqInsertionChoice E₀ c // ¬ ∀ r : Fin c, σ r ≠ Sum.inl e₀} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)
    simp [not_forall]
  rw [hnot, Fintype.card_subtype_compl, card_seqInsertionChoice_avoid e₀ c,
    card_seqInsertionChoice E₀ c]
  have hpos : 1 ≤ Fintype.card E₀ := Fintype.card_pos_iff.mpr ⟨e₀⟩
  have hasc := ascFactorial_sub_one_add hpos c
  omega

/-- A partition of `Fin c` into ordered lists indexed by `E₀`, modeling the sequence of new
subdivision nodes along each original tree edge in `E₀`. -/
structure BucketPartition (E₀ : Type*) [Fintype E₀] (c : ℕ) where
  /-- The ordered list of subdivision steps attached to each edge `e : E₀`. -/
  buckets : E₀ → List (Fin c)
  /-- No subdivision step appears twice within a bucket. -/
  nodup : ∀ e, (buckets e).Nodup
  /-- Distinct buckets have disjoint vertex lists. -/
  disjoint : ∀ e₁ e₂, e₁ ≠ e₂ → List.Disjoint (buckets e₁) (buckets e₂)
  /-- Every subdivision step `r : Fin c` belongs to some bucket. -/
  exists_mem : ∀ r : Fin c, ∃ e : E₀, r ∈ buckets e

namespace BucketPartition

@[ext]
theorem ext {E₀ : Type*} [Fintype E₀] {c : ℕ} {b₁ b₂ : BucketPartition E₀ c}
    (h : ∀ e, b₁.buckets e = b₂.buckets e) : b₁ = b₂ := by
  cases b₁; cases b₂; congr 1; exact funext h

theorem eq_of_mem {E₀ : Type*} [Fintype E₀] {c : ℕ} (b : BucketPartition E₀ c)
    {r : Fin c} {e₁ e₂ : E₀} (h₁ : r ∈ b.buckets e₁) (h₂ : r ∈ b.buckets e₂) : e₁ = e₂ := by
  by_contra hne
  exact b.disjoint e₁ e₂ hne h₁ h₂

theorem existsUnique_mem {E₀ : Type*} [Fintype E₀] {c : ℕ} (b : BucketPartition E₀ c)
    (r : Fin c) : ∃! e : E₀, r ∈ b.buckets e := by
  obtain ⟨e, he⟩ := b.exists_mem r
  exact ⟨e, he, fun _ he' ↦ b.eq_of_mem he' he⟩

theorem buckets_zero {E₀ : Type*} [Fintype E₀] (b : BucketPartition E₀ 0) (e : E₀) :
    b.buckets e = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun r ↦ Fin.elim0 r

private def insertBefore {α : Type*} [DecidableEq α] (a x : α) : List α → List α
  | [] => []
  | y :: ys => if y = a then x :: y :: ys else y :: insertBefore a x ys

private theorem insertBefore_of_notMem {α : Type*} [DecidableEq α] {a x : α} :
    ∀ {l : List α}, a ∉ l → insertBefore a x l = l
  | [], _ => rfl
  | y :: ys, h => by
    have hy : y ≠ a := fun heq ↦ h (by simp [heq])
    have hys : a ∉ ys := fun hmem ↦ h (by simp [hmem])
    simp [insertBefore, hy, insertBefore_of_notMem hys]

private theorem mem_insertBefore_of_mem {α : Type*} [DecidableEq α] {a x y : α} :
    ∀ {l : List α}, y ∈ l → y ∈ insertBefore a x l
  | [], h => by cases h
  | z :: zs, h => by
    simp only [insertBefore]
    split_ifs with hz
    · exact List.mem_cons_of_mem x h
    · rcases List.mem_cons.mp h with rfl | hzs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem z (mem_insertBefore_of_mem hzs)

private theorem mem_of_mem_insertBefore {α : Type*} [DecidableEq α] {a x y : α} :
    ∀ {l : List α}, y ∈ insertBefore a x l → y = x ∨ y ∈ l
  | [], h => by cases h
  | z :: zs, h => by
    simp only [insertBefore] at h
    split_ifs at h with hz
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact .inl rfl
      · exact .inr hmem
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact .inr List.mem_cons_self
      · rcases mem_of_mem_insertBefore hmem with rfl | hzs
        · exact .inl rfl
        · exact .inr (List.mem_cons_of_mem z hzs)

private theorem mem_insertBefore_self {α : Type*} [DecidableEq α] {a x : α} :
    ∀ {l : List α}, a ∈ l → x ∈ insertBefore a x l
  | [], h => by cases h
  | z :: zs, h => by
    simp only [insertBefore]
    split_ifs with hz
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp h with rfl | hzs
      · exact (hz rfl).elim
      · exact List.mem_cons_of_mem z (mem_insertBefore_self hzs)

private theorem nodup_insertBefore {α : Type*} [DecidableEq α] {a x : α} :
    ∀ {l : List α}, x ∉ l → l.Nodup → (insertBefore a x l).Nodup
  | [], _, _ => List.nodup_nil
  | z :: zs, hx, hnd => by
    have hzx : z ≠ x := fun heq ↦ hx (by simp [heq])
    have hxs : x ∉ zs := fun hmem ↦ hx (by simp [hmem])
    obtain ⟨hzs, hnd_zs⟩ := List.nodup_cons.mp hnd
    simp only [insertBefore]
    split_ifs with hz
    · exact List.nodup_cons.mpr ⟨hx, hnd⟩
    · refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, nodup_insertBefore hxs hnd_zs⟩
      rcases mem_of_mem_insertBefore hmem with rfl | hz'
      · exact hzx rfl
      · exact hzs hz'

private theorem insertBefore_eq_nil_iff {α : Type*} [DecidableEq α] {a x : α} :
    ∀ {l : List α}, insertBefore a x l = [] ↔ l = []
  | [] => by simp [insertBefore]
  | z :: zs => by
    simp only [insertBefore]
    split_ifs <;> simp

private theorem insertBefore_append_self {α : Type*} [DecidableEq α] {a x : α} :
    ∀ {xs ys : List α}, a ∉ xs → insertBefore a x (xs ++ a :: ys) = xs ++ x :: a :: ys
  | [], ys, _ => by simp [insertBefore]
  | z :: zs, ys, h => by
    have hza : z ≠ a := fun heq ↦ h (by simp [heq])
    have hzs : a ∉ zs := fun hmem ↦ h (by simp [hmem])
    simp [insertBefore, hza, insertBefore_append_self hzs]

private def uncastLast? {k : ℕ} (x : Fin (k + 1)) : Option (Fin k) :=
  if h : x.val < k then some ⟨x.val, h⟩ else none

private theorem uncastLast?_castSucc {k : ℕ} (j : Fin k) :
    uncastLast? (j.castSucc) = some j := by
  simp [uncastLast?, j.isLt]

private theorem uncastLast?_last {k : ℕ} : uncastLast? (Fin.last k) = none := by
  simp [uncastLast?]

private theorem uncastLast?_eq_some_iff {k : ℕ} {x : Fin (k + 1)} {j : Fin k} :
    uncastLast? x = some j ↔ x = j.castSucc := by
  constructor
  · intro h
    by_cases hx : x.val < k
    · simp only [uncastLast?, hx, ↓reduceDIte, Option.some.injEq] at h
      exact Fin.ext (by simpa [Fin.ext_iff] using h)
    · simp [uncastLast?, hx] at h
  · rintro rfl; exact uncastLast?_castSucc j

private theorem uncastLast?_eq_none_iff {k : ℕ} {x : Fin (k + 1)} :
    uncastLast? x = none ↔ x = Fin.last k := by
  constructor
  · intro h
    by_cases hx : x.val < k
    · simp [uncastLast?, hx] at h
    · exact Fin.ext (by have := x.isLt; simp only [Fin.val_last]; omega)
  · rintro rfl; exact uncastLast?_last

private theorem filterMap_uncastLast?_map_castSucc {k : ℕ} (l : List (Fin k)) :
    (l.map Fin.castSucc).filterMap uncastLast? = l := by
  induction l with
  | nil => rfl
  | cons j js ih => simp [uncastLast?_castSucc, ih]

private theorem filterMap_uncastLast?_insertBefore {k : ℕ} (a : Fin (k + 1)) :
    ∀ l : List (Fin (k + 1)),
      (insertBefore a (Fin.last k) l).filterMap uncastLast? = l.filterMap uncastLast?
  | [] => rfl
  | y :: ys => by
    simp only [insertBefore]
    split_ifs with hy
    · simp [uncastLast?_last]
    · simp only [List.filterMap_cons]
      cases uncastLast? y <;> simp [filterMap_uncastLast?_insertBefore a ys]

private theorem map_castSucc_filterMap_uncastLast? {k : ℕ} :
    ∀ {l : List (Fin (k + 1))}, Fin.last k ∉ l →
      (l.filterMap uncastLast?).map Fin.castSucc = l
  | [], _ => rfl
  | y :: ys, h => by
    have hy : y ≠ Fin.last k := fun heq ↦ h (by simp [heq])
    have hys : Fin.last k ∉ ys := fun hmem ↦ h (by simp [hmem])
    have hne : uncastLast? y ≠ none := fun hnone ↦ hy (uncastLast?_eq_none_iff.mp hnone)
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
    have hyj : y = j.castSucc := uncastLast?_eq_some_iff.mp hj
    have hfm : (y :: ys).filterMap uncastLast? = j :: ys.filterMap uncastLast? := by
      simp [List.filterMap, hj]
    rw [hfm, List.map_cons, hyj, map_castSucc_filterMap_uncastLast? hys]

private def afterElem? {α : Type*} [DecidableEq α] (x : α) : List α → Option α
  | [] => none
  | [_] => none
  | y :: z :: zs => if y = x then some z else afterElem? x (z :: zs)

private theorem afterElem?_append_singleton {α : Type*} [DecidableEq α] {x : α} :
    ∀ {xs : List α}, x ∉ xs → afterElem? x (xs ++ [x]) = none
  | [], _ => rfl
  | [y], h => by
    have hy : y ≠ x := fun heq ↦ h (by simp [heq])
    simp [afterElem?, hy]
  | y :: z :: zs, h => by
    have hy : y ≠ x := fun heq ↦ h (by simp [heq])
    have hzs : x ∉ z :: zs := fun hmem ↦ h (by simp [hmem])
    rw [List.cons_append, List.cons_append, afterElem?,
      ite_eq_right_iff.mpr (fun h' ↦ (hy h').elim), ← List.cons_append]
    exact afterElem?_append_singleton hzs

private theorem afterElem?_insertBefore {α : Type*} [DecidableEq α] {a x : α} :
    ∀ {l : List α}, x ∉ l → a ∈ l → afterElem? x (insertBefore a x l) = some a
  | [], _, ha => by cases ha
  | y :: ys, hx, ha => by
    simp only [insertBefore]
    split_ifs with hy
    · subst hy; simp [afterElem?]
    · have hyx : y ≠ x := fun heq ↦ hx (by simp [heq])
      have hxs : x ∉ ys := fun hmem ↦ hx (by simp [hmem])
      have has : a ∈ ys := (List.mem_cons.mp ha).resolve_left (Ne.symm hy)
      have hne : insertBefore a x ys ≠ [] := by
        intro hnil
        rw [insertBefore_eq_nil_iff] at hnil
        subst hnil; cases has
      obtain ⟨z, zs, hcons⟩ := List.exists_cons_of_ne_nil hne
      have ih := afterElem?_insertBefore hxs has
      rw [hcons] at ih ⊢
      simp [afterElem?, hyx, ih]

private theorem exists_append_singleton_of_afterElem?_none {α : Type*} [DecidableEq α] {x : α} :
    ∀ {l : List α}, l.Nodup → x ∈ l → afterElem? x l = none →
      ∃ xs, x ∉ xs ∧ l = xs ++ [x]
  | [], _, hx, _ => by cases hx
  | [y], _, hx, _ => by
    rcases List.mem_singleton.mp hx with rfl
    exact ⟨[], by simp, rfl⟩
  | y :: z :: zs, hnd, hx, hnone => by
    by_cases hy : y = x
    · simp [afterElem?, hy] at hnone
    · rw [afterElem?, ite_eq_right_iff.mpr (fun h' ↦ (hy h').elim)] at hnone
      obtain ⟨_, hnd_zs⟩ := List.nodup_cons.mp hnd
      have hxs : x ∈ z :: zs := (List.mem_cons.mp hx).resolve_left (Ne.symm hy)
      obtain ⟨xs, hnot, heq⟩ := exists_append_singleton_of_afterElem?_none hnd_zs hxs hnone
      refine ⟨y :: xs, fun hmem ↦ ?_, by rw [heq, List.cons_append]⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hy rfl
      · exact hnot hmem'

private theorem exists_split_of_afterElem?_some {α : Type*} [DecidableEq α] {x z : α} :
    ∀ {l : List α}, l.Nodup → x ∈ l → afterElem? x l = some z →
      ∃ xs ys, x ∉ xs ∧ z ∉ xs ∧ x ≠ z ∧ l = xs ++ x :: z :: ys
  | [], _, hx, _ => by cases hx
  | [_], _, _, h => by simp [afterElem?] at h
  | y :: z' :: zs, hnd, hx, h => by
    by_cases hy : y = x
    · subst hy
      simp only [afterElem?, ↓reduceIte, Option.some.injEq] at h
      subst h
      obtain ⟨hnot, _⟩ := List.nodup_cons.mp hnd
      have hxz : y ≠ z' := fun heq ↦ hnot (by simp [heq])
      exact ⟨[], zs, by simp, by simp, hxz, rfl⟩
    · rw [afterElem?, ite_eq_right_iff.mpr (fun h' ↦ (hy h').elim)] at h
      obtain ⟨hnot, hnd_zs⟩ := List.nodup_cons.mp hnd
      have hxs : x ∈ z' :: zs := (List.mem_cons.mp hx).resolve_left (Ne.symm hy)
      obtain ⟨xs, ys, hnx, hnz, hxz, heq⟩ :=
        exists_split_of_afterElem?_some hnd_zs hxs h
      refine ⟨y :: xs, ys, fun hmem ↦ ?_, fun hmem ↦ ?_, hxz, by rw [heq, List.cons_append]⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hy rfl
        · exact hnx hmem'
      · rcases List.mem_cons.mp hmem with rfl | hmem'
        · have hzmem : z ∈ z' :: zs := by rw [heq]; simp
          exact hnot hzmem
        · exact hnz hmem'

/-- Insert `Fin.last k` into a `BucketPartition E₀ k`, either at the end of bucket `e`
(`Sum.inl e`) or immediately before `s.castSucc` in the bucket containing `s` (`Sum.inr s`). -/
def insertLast {E₀ : Type*} [Fintype E₀] [DecidableEq E₀] {k : ℕ}
    (b : BucketPartition E₀ k) (choice : E₀ ⊕ Fin k) : BucketPartition E₀ (k + 1) where
  buckets e' := match choice with
    | Sum.inl e =>
      if e' = e then (b.buckets e').map Fin.castSucc ++ [Fin.last k]
      else (b.buckets e').map Fin.castSucc
    | Sum.inr s =>
      insertBefore s.castSucc (Fin.last k) ((b.buckets e').map Fin.castSucc)
  nodup e' := by
    have hnot : Fin.last k ∉ (b.buckets e').map Fin.castSucc := by
      simp only [List.mem_map, not_exists, not_and]
      intro j _ hj
      have := congrArg Fin.val hj
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
    have hnd : ((b.buckets e').map Fin.castSucc).Nodup :=
      (b.nodup e').map (Fin.castSucc_injective k)
    cases choice with
    | inl e =>
      dsimp only
      split_ifs
      · exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun x hx y hy ↦ by
          simp only [List.mem_singleton] at hy
          rintro rfl
          exact hnot (hy ▸ hx)⟩
      · exact hnd
    | inr s => exact nodup_insertBefore hnot hnd
  disjoint e₁ e₂ hne := by
    cases choice with
    | inl e =>
      intro x hx₁ hx₂
      dsimp only at hx₁ hx₂
      split_ifs at hx₁ with h₁ <;> split_ifs at hx₂ with h₂
      · exact hne (h₁.trans h₂.symm)
      · rcases List.mem_append.mp hx₁ with hx₁' | hx₁'
        · obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.mp hx₁'
          obtain ⟨j₂, hj₂, hjeq⟩ := List.mem_map.mp hx₂
          have := Fin.castSucc_injective k hjeq
          subst this
          exact b.disjoint e₁ e₂ hne hj₁ hj₂
        · simp only [List.mem_singleton] at hx₁'
          subst hx₁'
          obtain ⟨j₂, _, hj₂⟩ := List.mem_map.mp hx₂
          have := congrArg Fin.val hj₂
          simp only [Fin.val_castSucc, Fin.val_last] at this
          omega
      · rcases List.mem_append.mp hx₂ with hx₂' | hx₂'
        · obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.mp hx₁
          obtain ⟨j₂, hj₂, hjeq⟩ := List.mem_map.mp hx₂'
          have := Fin.castSucc_injective k hjeq
          subst this
          exact b.disjoint e₁ e₂ hne hj₁ hj₂
        · simp only [List.mem_singleton] at hx₂'
          subst hx₂'
          obtain ⟨j₁, _, hj₁⟩ := List.mem_map.mp hx₁
          have := congrArg Fin.val hj₁
          simp only [Fin.val_castSucc, Fin.val_last] at this
          omega
      · obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.mp hx₁
        obtain ⟨j₂, hj₂, hjeq⟩ := List.mem_map.mp hx₂
        have := Fin.castSucc_injective k hjeq
        subst this
        exact b.disjoint e₁ e₂ hne hj₁ hj₂
    | inr s =>
      intro x hx₁ hx₂
      dsimp only at hx₁ hx₂
      rcases mem_of_mem_insertBefore hx₁ with rfl | hx₁' <;>
        rcases mem_of_mem_insertBefore hx₂ with hxeq | hx₂'
      · have hs₁ : s.castSucc ∈ (b.buckets e₁).map Fin.castSucc := by
          by_contra hnot
          rw [insertBefore_of_notMem hnot] at hx₁
          obtain ⟨j, _, hj⟩ := List.mem_map.mp hx₁
          have := congrArg Fin.val hj
          simp only [Fin.val_castSucc, Fin.val_last] at this
          omega
        have hs₂ : s.castSucc ∈ (b.buckets e₂).map Fin.castSucc := by
          by_contra hnot
          rw [insertBefore_of_notMem hnot] at hx₂
          obtain ⟨j, _, hj⟩ := List.mem_map.mp hx₂
          have := congrArg Fin.val hj
          simp only [Fin.val_castSucc, Fin.val_last] at this
          omega
        obtain ⟨j₁, hj₁, hje₁⟩ := List.mem_map.mp hs₁
        obtain ⟨j₂, hj₂, hje₂⟩ := List.mem_map.mp hs₂
        have heq₁ := Fin.castSucc_injective k hje₁
        have heq₂ := Fin.castSucc_injective k hje₂
        subst heq₁ heq₂
        exact b.disjoint e₁ e₂ hne hj₁ hj₂
      · obtain ⟨j, _, hj⟩ := List.mem_map.mp hx₂'
        have := congrArg Fin.val hj
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      · subst hxeq
        obtain ⟨j, _, hj⟩ := List.mem_map.mp hx₁'
        have := congrArg Fin.val hj
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      · obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.mp hx₁'
        obtain ⟨j₂, hj₂, hjeq⟩ := List.mem_map.mp hx₂'
        have := Fin.castSucc_injective k hjeq
        subst this
        exact b.disjoint e₁ e₂ hne hj₁ hj₂
  exists_mem r := by
    cases choice with
    | inl e =>
      refine Fin.lastCases ?_ (fun j ↦ ?_) r
      · exact ⟨e, by simp⟩
      · obtain ⟨e', he'⟩ := b.exists_mem j
        refine ⟨e', ?_⟩
        dsimp only
        split_ifs
        · exact List.mem_append_left _ (List.mem_map_of_mem he')
        · exact List.mem_map_of_mem he'
    | inr s =>
      refine Fin.lastCases ?_ (fun j ↦ ?_) r
      · obtain ⟨e, he⟩ := b.exists_mem s
        exact ⟨e, mem_insertBefore_self (List.mem_map_of_mem he)⟩
      · obtain ⟨e', he'⟩ := b.exists_mem j
        exact ⟨e', mem_insertBefore_of_mem (List.mem_map_of_mem he')⟩

theorem insertLast_buckets_inl_self {E₀ : Type*} [Fintype E₀] [DecidableEq E₀] {k : ℕ}
    (b : BucketPartition E₀ k) (e : E₀) :
    (b.insertLast (Sum.inl e)).buckets e = (b.buckets e).map Fin.castSucc ++ [Fin.last k] := by
  simp [insertLast]

theorem insertLast_buckets_inl_of_ne {E₀ : Type*} [Fintype E₀] [DecidableEq E₀] {k : ℕ}
    (b : BucketPartition E₀ k) {e e' : E₀} (hne : e' ≠ e) :
    (b.insertLast (Sum.inl e)).buckets e' = (b.buckets e').map Fin.castSucc := by
  simp [insertLast, hne]

theorem insertLast_buckets_inr_of_notMem {E₀ : Type*} [Fintype E₀] [DecidableEq E₀] {k : ℕ}
    (b : BucketPartition E₀ k) {s : Fin k} {e' : E₀} (h : s ∉ b.buckets e') :
    (b.insertLast (Sum.inr s)).buckets e' = (b.buckets e').map Fin.castSucc := by
  have hnot : s.castSucc ∉ (b.buckets e').map Fin.castSucc := by
    simp only [List.mem_map, not_exists, not_and]
    intro j hj hjeq
    exact h (Fin.castSucc_injective k hjeq ▸ hj)
  exact insertBefore_of_notMem hnot

theorem insertLast_buckets_inr_mem_split {E₀ : Type*} [Fintype E₀] [DecidableEq E₀] {k : ℕ}
    (b : BucketPartition E₀ k) {s : Fin k} {e : E₀} (hs : s ∈ b.buckets e) :
    ∃ l₁ l₂ : List (Fin k), b.buckets e = l₁ ++ s :: l₂ ∧
      (b.insertLast (Sum.inr s)).buckets e =
        l₁.map Fin.castSucc ++ Fin.last k :: s.castSucc :: l₂.map Fin.castSucc := by
  obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hs
  have hnot : s ∉ l₁ := by
    have hnd := b.nodup e
    rw [heq] at hnd
    exact fun hmem ↦ (List.nodup_append.mp hnd).2.2 s hmem s List.mem_cons_self rfl
  have hnot' : s.castSucc ∉ l₁.map Fin.castSucc := by
    simp only [List.mem_map, not_exists, not_and]
    intro j hj hjeq
    exact hnot (Fin.castSucc_injective k hjeq ▸ hj)
  refine ⟨l₁, l₂, heq, ?_⟩
  simp only [insertLast, heq, List.map_append, List.map_cons]
  exact insertBefore_append_self hnot'

private def removeLastBuckets {E₀ : Type*} [Fintype E₀] {k : ℕ}
    (b' : BucketPartition E₀ (k + 1)) : BucketPartition E₀ k where
  buckets e := (b'.buckets e).filterMap uncastLast?
  nodup e := by
    refine (b'.nodup e).filterMap ?_
    intro x y j hx hy
    rw [uncastLast?_eq_some_iff.mp hx, uncastLast?_eq_some_iff.mp hy]
  disjoint e₁ e₂ hne j hj₁ hj₂ := by
    obtain ⟨x₁, hx₁, hfx₁⟩ := List.mem_filterMap.mp hj₁
    obtain ⟨x₂, hx₂, hfx₂⟩ := List.mem_filterMap.mp hj₂
    rw [uncastLast?_eq_some_iff.mp hfx₁] at hx₁
    rw [uncastLast?_eq_some_iff.mp hfx₂] at hx₂
    exact b'.disjoint e₁ e₂ hne hx₁ hx₂
  exists_mem r := by
    obtain ⟨e, he⟩ := b'.exists_mem r.castSucc
    exact ⟨e, List.mem_filterMap.mpr ⟨r.castSucc, he, uncastLast?_castSucc r⟩⟩

private noncomputable def removeLastChoice {E₀ : Type*} [Fintype E₀] {k : ℕ}
    (b' : BucketPartition E₀ (k + 1)) : E₀ ⊕ Fin k :=
  let e₀ := Classical.choose (b'.exists_mem (Fin.last k))
  match afterElem? (Fin.last k) (b'.buckets e₀) with
  | none => Sum.inl e₀
  | some z =>
    match uncastLast? z with
    | some s => Sum.inr s
    | none => Sum.inl e₀

/-- Remove `Fin.last k` from a `BucketPartition E₀ (k + 1)` and recover the insertion choice
`E₀ ⊕ Fin k`. -/
noncomputable def removeLast {E₀ : Type*} [Fintype E₀] {k : ℕ}
    (b' : BucketPartition E₀ (k + 1)) : BucketPartition E₀ k × (E₀ ⊕ Fin k) :=
  (b'.removeLastBuckets, b'.removeLastChoice)

theorem removeLast_insertLast {E₀ : Type*} [Fintype E₀] [DecidableEq E₀] {k : ℕ}
    (b : BucketPartition E₀ k) (choice : E₀ ⊕ Fin k) :
    (b.insertLast choice).removeLast = (b, choice) := by
  let b' := b.insertLast choice
  have hb : b'.removeLastBuckets = b := by
    refine BucketPartition.ext fun e ↦ ?_
    dsimp only [removeLastBuckets, b', insertLast]
    cases choice with
    | inl e₀ =>
      dsimp only
      split_ifs
      · rw [List.filterMap_append, filterMap_uncastLast?_map_castSucc]
        simp [uncastLast?_last]
      · exact filterMap_uncastLast?_map_castSucc _
    | inr s =>
      rw [filterMap_uncastLast?_insertBefore, filterMap_uncastLast?_map_castSucc]
  have hch : b'.removeLastChoice = choice := by
    dsimp only [removeLastChoice]
    set e₀ := Classical.choose (b'.exists_mem (Fin.last k))
    have he₀ : Fin.last k ∈ b'.buckets e₀ := Classical.choose_spec (b'.exists_mem (Fin.last k))
    cases choice with
    | inl e =>
      have hee₀ : e₀ = e := b'.eq_of_mem he₀ (by simp [b', insertLast])
      have hnot : Fin.last k ∉ (b.buckets e).map Fin.castSucc := by
        simp only [List.mem_map, not_exists, not_and]
        intro j _ hj
        have := congrArg Fin.val hj
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      have hafter : afterElem? (Fin.last k) (b'.buckets e₀) = none := by
        rw [hee₀]
        simp only [b', insertLast, ↓reduceIte]
        exact afterElem?_append_singleton hnot
      rw [hafter, hee₀]
    | inr s =>
      obtain ⟨e, hs⟩ := b.exists_mem s
      have he' : Fin.last k ∈ b'.buckets e := by
        dsimp only [b', insertLast]
        exact mem_insertBefore_self (List.mem_map_of_mem hs)
      have hee₀ : e₀ = e := b'.eq_of_mem he₀ he'
      have hnot : Fin.last k ∉ (b.buckets e).map Fin.castSucc := by
        simp only [List.mem_map, not_exists, not_and]
        intro j _ hj
        have := congrArg Fin.val hj
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      have hafter : afterElem? (Fin.last k) (b'.buckets e₀) = some s.castSucc := by
        rw [hee₀]
        dsimp only [b', insertLast]
        exact afterElem?_insertBefore hnot (List.mem_map_of_mem hs)
      rw [hafter]
      simp [uncastLast?_castSucc]
  exact Prod.ext hb hch

theorem insertLast_removeLast {E₀ : Type*} [Fintype E₀] [DecidableEq E₀] {k : ℕ}
    (b' : BucketPartition E₀ (k + 1)) :
    (b'.removeLast).1.insertLast (b'.removeLast).2 = b' := by
  change b'.removeLastBuckets.insertLast b'.removeLastChoice = b'
  dsimp only [removeLastChoice]
  set e₀ := Classical.choose (b'.exists_mem (Fin.last k))
  have he₀ : Fin.last k ∈ b'.buckets e₀ := Classical.choose_spec (b'.exists_mem (Fin.last k))
  have hother : ∀ e, e ≠ e₀ → Fin.last k ∉ b'.buckets e := fun e hne hmem ↦
    hne (b'.eq_of_mem hmem he₀)
  cases hafter : afterElem? (Fin.last k) (b'.buckets e₀) with
  | none =>
    refine BucketPartition.ext fun e ↦ ?_
    dsimp only [insertLast, removeLastBuckets]
    split_ifs with he
    · subst he
      obtain ⟨xs, hnot, heq⟩ :=
        exists_append_singleton_of_afterElem?_none (b'.nodup e₀) he₀ hafter
      rw [heq, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        uncastLast?_last, List.append_nil, map_castSucc_filterMap_uncastLast? hnot]
    · exact map_castSucc_filterMap_uncastLast? (hother e he)
  | some z =>
    obtain ⟨xs, ys, hnx, _, hxz, heq⟩ :=
      exists_split_of_afterElem?_some (b'.nodup e₀) he₀ hafter
    have hz_ne : z ≠ Fin.last k := hxz.symm
    have hnone : uncastLast? z ≠ none := fun h ↦ hz_ne (uncastLast?_eq_none_iff.mp h)
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hnone
    have hzs : z = s.castSucc := uncastLast?_eq_some_iff.mp hs
    change b'.removeLastBuckets.insertLast (match uncastLast? z with
      | some s => Sum.inr s
      | none => Sum.inl e₀) = b'
    rw [hs]
    refine BucketPartition.ext fun e ↦ ?_
    dsimp only [insertLast, removeLastBuckets]
    by_cases he : e = e₀
    · subst he
      have hnot_rest : Fin.last k ∉ xs ++ z :: ys := by
        have hnd := b'.nodup e₀
        rw [heq] at hnd
        have hcons := (List.nodup_append.mp hnd).2.1
        have hlast : Fin.last k ∉ z :: ys := (List.nodup_cons.mp hcons).1
        simp only [List.mem_append]
        rintro (h₁ | h₂)
        · exact hnx h₁
        · exact hlast h₂
      have hfm : (b'.buckets e₀).filterMap uncastLast? =
          (xs ++ z :: ys).filterMap uncastLast? := by
        rw [heq, List.filterMap_append, List.filterMap_cons, uncastLast?_last,
          List.filterMap_append]
      have hnz_xs : z ∉ xs := by
        have hnd := b'.nodup e₀
        rw [heq] at hnd
        intro hmem
        exact (List.nodup_append.mp hnd).2.2 z hmem z
          (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      rw [hfm, map_castSucc_filterMap_uncastLast? hnot_rest, ← hzs, heq]
      exact insertBefore_append_self hnz_xs
    · have hz_notin : z ∉ b'.buckets e := fun hmem ↦ by
        have hze₀ : z ∈ b'.buckets e₀ := by rw [heq]; simp
        exact he (b'.eq_of_mem hmem hze₀)
      rw [map_castSucc_filterMap_uncastLast? (hother e he)]
      exact insertBefore_of_notMem (hzs ▸ hz_notin)

/-- Step equivalence `BucketPartition E₀ k × (E₀ ⊕ Fin k) ≃ BucketPartition E₀ (k + 1)`. -/
noncomputable def stepEquiv (E₀ : Type*) [Fintype E₀] [DecidableEq E₀] (k : ℕ) :
    BucketPartition E₀ k × (E₀ ⊕ Fin k) ≃ BucketPartition E₀ (k + 1) where
  toFun p := p.1.insertLast p.2
  invFun b' := b'.removeLast
  left_inv p := removeLast_insertLast p.1 p.2
  right_inv b' := insertLast_removeLast b'

end BucketPartition

private def seqInsertionStepEquiv (E₀ : Type*) (k : ℕ) :
    SeqInsertionChoice E₀ (k + 1) ≃ SeqInsertionChoice E₀ k × (E₀ ⊕ Fin k) where
  toFun σ := (fun r ↦ σ r.castSucc, σ (Fin.last k))
  invFun p r := Fin.lastCases (motive := fun i ↦ E₀ ⊕ Fin i.val) p.2 p.1 r
  left_inv σ := by
    funext r
    refine Fin.lastCases ?_ (fun j ↦ ?_) r
    · simp
    · simp
  right_inv p := by
    ext <;> simp

/-- Constructive equivalence between sequential insertion choices and ordered bucket partitions
of `Fin c` indexed by `E₀`. -/
noncomputable def seqInsertionEquivBucketPartition (E₀ : Type*) [Fintype E₀] [DecidableEq E₀] :
    (c : ℕ) → SeqInsertionChoice E₀ c ≃ BucketPartition E₀ c
  | 0 =>
    { toFun := fun _ ↦
        { buckets := fun _ ↦ []
          nodup := fun _ ↦ List.nodup_nil
          disjoint := fun _ _ _ _ hx ↦ by cases hx
          exists_mem := fun r ↦ Fin.elim0 r }
      invFun := fun _ r ↦ Fin.elim0 r
      left_inv := fun σ ↦ funext fun r ↦ Fin.elim0 r
      right_inv := fun b ↦ BucketPartition.ext fun e ↦ (b.buckets_zero e).symm }
  | k + 1 =>
    (seqInsertionStepEquiv E₀ k).trans
      ((Equiv.prodCongr (seqInsertionEquivBucketPartition E₀ k) (Equiv.refl _)).trans
        (BucketPartition.stepEquiv E₀ k))

theorem seqInsertionEquivBucketPartition_succ {E₀ : Type*} [Fintype E₀] [DecidableEq E₀]
    (k : ℕ) (σ : SeqInsertionChoice E₀ (k + 1)) :
    seqInsertionEquivBucketPartition E₀ (k + 1) σ =
      (seqInsertionEquivBucketPartition E₀ k (fun r ↦ σ r.castSucc)).insertLast
        (σ (Fin.last k)) := by
  simp [seqInsertionEquivBucketPartition, seqInsertionStepEquiv, BucketPartition.stepEquiv]

/-- An original edge `e₀ : E₀` receives an empty bucket iff no step chooses `Sum.inl e₀`. -/
theorem seqInsertionEquivBucketPartition_bucket_nil_iff {E₀ : Type*} [Fintype E₀]
    [DecidableEq E₀] (c : ℕ) (σ : SeqInsertionChoice E₀ c) (e₀ : E₀) :
    (seqInsertionEquivBucketPartition E₀ c σ).buckets e₀ = [] ↔
      ∀ r : Fin c, σ r ≠ Sum.inl e₀ := by
  induction c with
  | zero =>
    simp only [seqInsertionEquivBucketPartition, Equiv.coe_fn_mk, true_iff]
    intro r
    exact Fin.elim0 r
  | succ k ih =>
    rw [seqInsertionEquivBucketPartition_succ]
    set b := seqInsertionEquivBucketPartition E₀ k (fun r ↦ σ r.castSucc)
    have ih' : b.buckets e₀ = [] ↔ ∀ r : Fin k, σ r.castSucc ≠ Sum.inl e₀ :=
      ih (fun r ↦ σ r.castSucc)
    have hsplit : (∀ r : Fin (k + 1), σ r ≠ Sum.inl e₀) ↔
        (∀ r : Fin k, σ r.castSucc ≠ Sum.inl e₀) ∧ σ (Fin.last k) ≠ Sum.inl e₀ := by
      constructor
      · intro h
        exact ⟨fun r ↦ h r.castSucc, h (Fin.last k)⟩
      · rintro ⟨h₁, h₂⟩ r
        exact Fin.lastCases h₂ h₁ r
    rw [hsplit]
    cases hlast : σ (Fin.last k) with
    | inl e =>
      by_cases he : e = e₀
      · subst he
        rw [BucketPartition.insertLast_buckets_inl_self]
        simp
      · rw [BucketPartition.insertLast_buckets_inl_of_ne b (Ne.symm he)]
        simp [ih', he]
    | inr s =>
      simp only [BucketPartition.insertLast, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
      rw [BucketPartition.insertBefore_eq_nil_iff, List.map_eq_nil_iff]
      exact ih'

/-! ### 3. Target Free-Node Choices (`Q₀`, `K₂`, `K₄`) -/

/-- Target-side choices where all `c` chosen free nodes come from the free tree nodes `U`. -/
abbrev TargetChoiceT (U : Type*) (c : ℕ) : Type _ :=
  (S : {S : Finset U // S.card = c}) × (S.1 → Bool)

/-- Target-side choices where the root of `A_tgt` is chosen (`0 < c`) together with `c - 1`
free tree nodes in `U`. -/
abbrev TargetChoiceR (U : Type*) (c : ℕ) : Type _ :=
  (S : {S : Finset U // 0 < c ∧ S.card = c - 1}) × (S.1 → Bool)

/-- Full target-side choice space in Lemma `lem:trace`. -/
abbrev TargetChoice (U : Type*) (c : ℕ) : Type _ :=
  TargetChoiceT U c ⊕ TargetChoiceR U c

private theorem targetChoiceT_ext {U : Type*} {c : ℕ} {x y : TargetChoiceT U c}
    (hS : x.1.1 = y.1.1) (hf : ∀ u (hx : u ∈ x.1.1) (hy : u ∈ y.1.1), x.2 ⟨u, hx⟩ = y.2 ⟨u, hy⟩) :
    x = y := by
  rcases x with ⟨⟨Sx, hcx⟩, fx⟩
  rcases y with ⟨⟨Sy, hcy⟩, fy⟩
  dsimp only at hS hf
  subst hS
  have hcx' : hcx = hcy := Subsingleton.elim _ _
  subst hcx'
  congr 1
  funext ⟨u, hu⟩
  exact hf u hu hu

/-- Cardinality of `TargetChoiceT U c`: `2^c \binom{|U|}{c}`. -/
theorem card_targetChoiceT (U : Type*) [Fintype U] [DecidableEq U] (c : ℕ) :
    Fintype.card (TargetChoiceT U c) = 2 ^ c * Nat.choose (Fintype.card U) c := by
  rw [Fintype.card_sigma]
  have hconst : ∀ S : {S : Finset U // S.card = c}, Fintype.card (S.1 → Bool) = 2 ^ c := by
    intro S
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, S.2]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_finset_len, mul_comm]

private def targetChoiceRSuccEquiv (U : Type*) (k : ℕ) :
    TargetChoiceR U (k + 1) ≃ TargetChoiceT U k where
  toFun x := ⟨⟨x.1.1, x.1.2.2⟩, x.2⟩
  invFun y := ⟨⟨y.1.1, Nat.succ_pos k, y.1.2⟩, y.2⟩
  left_inv x := by rcases x with ⟨⟨S, hpos, hcard⟩, f⟩; rfl
  right_inv y := by rcases y with ⟨⟨S, hcard⟩, f⟩; rfl

/-- Cardinality of `TargetChoiceR U c`: `2^{c-1} \binom{|U|}{c-1}` for `c > 0`, and `0` for
`c = 0`. -/
theorem card_targetChoiceR (U : Type*) [Fintype U] [DecidableEq U] (c : ℕ) :
    Fintype.card (TargetChoiceR U c) =
      if c = 0 then 0 else 2 ^ (c - 1) * Nat.choose (Fintype.card U) (c - 1) := by
  cases c with
  | zero =>
    have hempty : IsEmpty (TargetChoiceR U 0) := ⟨fun x ↦ Nat.not_lt_zero 0 x.1.2.1⟩
    simp
  | succ k =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Fintype.card_congr (targetChoiceRSuccEquiv U k), card_targetChoiceT]

/-- Total cardinality of `TargetChoice U c` equals `kernelQ0 (|U| + 1) 0 c`. -/
theorem card_targetChoice (U : Type*) [Fintype U] [DecidableEq U] (c : ℕ) :
    Fintype.card (TargetChoice U c) = kernelQ0 (Fintype.card U + 1) 0 c := by
  rw [Fintype.card_sum, card_targetChoiceT, card_targetChoiceR, kernelQ0_def,
    targetEdgeCountT_def, targetEdgeCountR_def]
  simp

private theorem card_subtype_ne {U : Type*} [Fintype U] [DecidableEq U] (u₀ : U) :
    Fintype.card {u : U // u ≠ u₀} = Fintype.card U - 1 := by
  have h1 : Fintype.card {u : U // u = u₀} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨u₀, rfl⟩, fun y ↦ Subtype.ext y.2⟩
  rw [Fintype.card_subtype_compl (fun u : U ↦ u = u₀), h1]

private def targetChoiceTNotMemEquiv {U : Type*} (u₀ : U) (c : ℕ) :
    {x : TargetChoiceT U c // u₀ ∉ x.1.1} ≃ TargetChoiceT {u : U // u ≠ u₀} c where
  toFun x :=
    let emb : {u // u ∈ x.1.1.1} ↪ {u : U // u ≠ u₀} :=
      ⟨fun u ↦ ⟨u.1, fun heq ↦ by
        have hu := u.2
        rw [heq] at hu
        exact x.2 hu⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val (p := fun u : U ↦ u ≠ u₀)) h)⟩
    ⟨⟨x.1.1.1.attach.map emb, by rw [Finset.card_map, Finset.card_attach, x.1.1.2]⟩,
      fun u ↦ x.1.2 ⟨u.1.1, by
        obtain ⟨⟨v, hv⟩, _, hveq⟩ := Finset.mem_map.mp u.2
        have hvv : v = u.1.1 := congrArg (Subtype.val (p := fun w : U ↦ w ≠ u₀)) hveq
        exact hvv ▸ hv⟩⟩
  invFun y :=
    let emb : {u : U // u ≠ u₀} ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
    ⟨⟨⟨y.1.1.map emb, by rw [Finset.card_map, y.1.2]⟩,
      fun u ↦ y.2 ⟨⟨u.1, fun heq ↦ by
        obtain ⟨⟨v, hv⟩, _, hveq⟩ := Finset.mem_map.mp u.2
        exact hv (hveq.trans heq)⟩, by
        obtain ⟨⟨v, hv⟩, hmem, hveq⟩ := Finset.mem_map.mp u.2
        have hvv : (⟨v, hv⟩ : {u : U // u ≠ u₀}) =
            ⟨u.1, fun heq ↦ hv (hveq.trans heq)⟩ := Subtype.ext hveq
        exact hvv ▸ hmem⟩⟩, by
      simp only [Finset.mem_map, not_exists, not_and]
      rintro ⟨v, hv⟩ _ hveq
      exact hv hveq⟩
  left_inv x := by
    refine Subtype.ext (targetChoiceT_ext (by
      ext u
      constructor
      · intro hu
        obtain ⟨v, hv, hvu⟩ := Finset.mem_map.mp hu
        obtain ⟨⟨w, hw⟩, _, hvw⟩ := Finset.mem_map.mp hv
        have hwv : w = v.1 := congrArg (Subtype.val (p := fun z : U ↦ z ≠ u₀)) hvw
        have hvu' : v.1 = u := hvu
        rw [← hvu', ← hwv]
        exact hw
      · intro hu
        refine Finset.mem_map.mpr ⟨⟨u, fun heq ↦ x.2 (heq ▸ hu)⟩, ?_, rfl⟩
        exact Finset.mem_map.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩) fun u _ _ ↦ rfl)
  right_inv y := by
    refine targetChoiceT_ext (by
      ext ⟨u, hne⟩
      constructor
      · intro hu
        obtain ⟨⟨w, hw⟩, _, hwu⟩ := Finset.mem_map.mp hu
        obtain ⟨⟨v, hv⟩, hvmem, hvw⟩ := Finset.mem_map.mp hw
        have hvw' : v = w := hvw
        have hwu' : w = u := congrArg (Subtype.val (p := fun z : U ↦ z ≠ u₀)) hwu
        have huv : (⟨v, hv⟩ : {u : U // u ≠ u₀}) = ⟨u, hne⟩ := Subtype.ext (hvw'.trans hwu')
        exact huv ▸ hvmem
      · intro hu
        have hmem : u ∈ y.1.1.map ⟨Subtype.val, Subtype.val_injective⟩ :=
          Finset.mem_map.mpr ⟨⟨u, hne⟩, hu, rfl⟩
        exact Finset.mem_map.mpr ⟨⟨u, hmem⟩, Finset.mem_attach _ _, rfl⟩) fun u _ _ ↦ rfl

/-- Count of `TargetChoiceT U c` avoiding `u₀ : U`: `2^c \binom{|U| - 1}{c}`. -/
theorem card_targetChoiceT_notMem {U : Type*} [Fintype U] [DecidableEq U]
    (u₀ : U) (c : ℕ) :
    Fintype.card {x : TargetChoiceT U c // u₀ ∉ x.1.1} =
      2 ^ c * Nat.choose (Fintype.card U - 1) c := by
  rw [Fintype.card_congr (targetChoiceTNotMemEquiv u₀ c), card_targetChoiceT, card_subtype_ne u₀]

private def targetChoiceTMemEquiv {U : Type*} [DecidableEq U] (u₀ : U) (k : ℕ) :
    {x : TargetChoiceT U (k + 1) // u₀ ∈ x.1.1} ≃ TargetChoiceT {u : U // u ≠ u₀} k × Bool where
  toFun x :=
    let emb : {u // u ∈ x.1.1.1.erase u₀} ↪ {u : U // u ≠ u₀} :=
      ⟨fun u ↦ ⟨u.1, Finset.ne_of_mem_erase u.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val (p := fun u : U ↦ u ≠ u₀)) h)⟩
    have hcard : (x.1.1.1.erase u₀).card = k := by
      rw [Finset.card_erase_of_mem x.2, x.1.1.2, Nat.add_sub_cancel]
    (⟨⟨(x.1.1.1.erase u₀).attach.map emb, by rw [Finset.card_map, Finset.card_attach, hcard]⟩,
      fun u ↦ x.1.2 ⟨u.1.1, by
        obtain ⟨⟨v, hv⟩, _, hveq⟩ := Finset.mem_map.mp u.2
        have hvv : v = u.1.1 := congrArg (Subtype.val (p := fun w : U ↦ w ≠ u₀)) hveq
        exact Finset.mem_of_mem_erase (hvv ▸ hv)⟩⟩,
      x.1.2 ⟨u₀, x.2⟩)
  invFun p :=
    let emb : {u : U // u ≠ u₀} ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
    have hnot : u₀ ∉ p.1.1.1.map emb := by
      simp only [Finset.mem_map, not_exists, not_and]
      rintro ⟨v, hv⟩ _ hveq; exact hv hveq
    ⟨⟨⟨insert u₀ (p.1.1.1.map emb), by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, p.1.1.2]⟩,
      fun u ↦ if hu : u.1 = u₀ then p.2 else
        p.1.2 ⟨⟨u.1, hu⟩, by
          have humem := Finset.mem_of_mem_insert_of_ne u.2 hu
          obtain ⟨⟨v, hv⟩, hmem, hveq⟩ := Finset.mem_map.mp humem
          have hvv : (⟨v, hv⟩ : {u : U // u ≠ u₀}) = ⟨u.1, hu⟩ := Subtype.ext hveq
          exact hvv ▸ hmem⟩⟩, Finset.mem_insert_self _ _⟩
  left_inv x := by
    refine Subtype.ext (targetChoiceT_ext (by
      ext u
      constructor
      · intro hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact x.2
        · obtain ⟨v, hv, hvu⟩ := Finset.mem_map.mp hu'
          obtain ⟨⟨w, hw⟩, _, hvw⟩ := Finset.mem_map.mp hv
          have hwv : w = v.1 := congrArg (Subtype.val (p := fun z : U ↦ z ≠ u₀)) hvw
          have hvu' : v.1 = u := hvu
          rw [← hvu', ← hwv]
          exact Finset.mem_of_mem_erase hw
      · intro hu
        by_cases heq : u = u₀
        · subst heq; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨u, heq⟩, ?_, rfl⟩)
          exact Finset.mem_map.mpr
            ⟨⟨u, Finset.mem_erase.mpr ⟨heq, hu⟩⟩, Finset.mem_attach _ _, rfl⟩) fun u hx hy ↦ by
      by_cases hu : u = u₀
      · subst hu; simp
      · simp [hu])
  right_inv p := by
    rcases p with ⟨y, b⟩
    refine Prod.ext (targetChoiceT_ext (by
      ext ⟨u, hne⟩
      constructor
      · intro hu
        obtain ⟨⟨w, hw⟩, _, hwu⟩ := Finset.mem_map.mp hu
        have hwu' : w = u := congrArg (Subtype.val (p := fun z : U ↦ z ≠ u₀)) hwu
        have hmem' := (Finset.mem_erase.mp hw).2
        rcases Finset.mem_insert.mp hmem' with heq | hmem''
        · exact (Finset.ne_of_mem_erase hw heq).elim
        · obtain ⟨⟨z, hz⟩, hzmem, hzw⟩ := Finset.mem_map.mp hmem''
          have hzu : (⟨z, hz⟩ : {u : U // u ≠ u₀}) = ⟨u, hne⟩ :=
            Subtype.ext (hzw.trans hwu')
          exact hzu ▸ hzmem
      · intro hu
        have hmem : u ∈ (insert u₀ (y.1.1.map ⟨Subtype.val, Subtype.val_injective⟩)).erase u₀ :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨⟨u, hne⟩, hu, rfl⟩)⟩
        exact Finset.mem_map.mpr ⟨⟨u, hmem⟩, Finset.mem_attach _ _, rfl⟩) fun ⟨u, hne⟩ _ _ ↦ by
      simp [hne]) (by simp)

/-- Count of `TargetChoiceT U c` containing `u₀ : U`: `2^c \binom{|U| - 1}{c - 1}` for `c > 0`,
and `0` for `c = 0`. -/
theorem card_targetChoiceT_mem {U : Type*} [Fintype U] [DecidableEq U]
    (u₀ : U) (c : ℕ) :
    Fintype.card {x : TargetChoiceT U c // u₀ ∈ x.1.1} =
      if c = 0 then 0 else 2 ^ c * Nat.choose (Fintype.card U - 1) (c - 1) := by
  cases c with
  | zero =>
    have hempty : IsEmpty {x : TargetChoiceT U 0 // u₀ ∈ x.1.1} := by
      refine ⟨fun x ↦ ?_⟩
      have hnil := Finset.card_eq_zero.mp x.1.1.2
      have hmem := x.2
      rw [hnil] at hmem
      exact Finset.notMem_empty _ hmem
    simp
  | succ k =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Fintype.card_congr (targetChoiceTMemEquiv u₀ k), Fintype.card_prod,
      card_targetChoiceT, Fintype.card_bool, card_subtype_ne u₀, Nat.pow_succ']
    ring

/-- Count of `TargetChoiceR U c` avoiding `u₀ : U`: `2^{c-1} \binom{|U| - 1}{c - 1}` for `c > 0`,
and `0` for `c = 0`. -/
theorem card_targetChoiceR_notMem {U : Type*} [Fintype U] [DecidableEq U]
    (u₀ : U) (c : ℕ) :
    Fintype.card {x : TargetChoiceR U c // u₀ ∉ x.1.1} =
      if c = 0 then 0 else 2 ^ (c - 1) * Nat.choose (Fintype.card U - 1) (c - 1) := by
  cases c with
  | zero =>
    have hempty : IsEmpty {x : TargetChoiceR U 0 // u₀ ∉ x.1.1} :=
      ⟨fun x ↦ Nat.not_lt_zero 0 x.1.1.2.1⟩
    simp
  | succ k =>
    have heq : {x : TargetChoiceR U (k + 1) // u₀ ∉ x.1.1} ≃
        {x : TargetChoiceT U k // u₀ ∉ x.1.1} :=
      ⟨fun x ↦ ⟨targetChoiceRSuccEquiv U k x.1, x.2⟩,
        fun y ↦ ⟨(targetChoiceRSuccEquiv U k).symm y.1, y.2⟩,
        fun x ↦ Subtype.ext ((targetChoiceRSuccEquiv U k).left_inv x.1),
        fun y ↦ Subtype.ext ((targetChoiceRSuccEquiv U k).right_inv y.1)⟩
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Fintype.card_congr heq, card_targetChoiceT_notMem u₀ k]

/-- Count of `TargetChoiceR U c` containing `u₀ : U`: `2^{c-1} \binom{|U| - 1}{c - 2}` for
`c ≥ 2`, and `0` for `c ≤ 1`. -/
theorem card_targetChoiceR_mem {U : Type*} [Fintype U] [DecidableEq U]
    (u₀ : U) (c : ℕ) :
    Fintype.card {x : TargetChoiceR U c // u₀ ∈ x.1.1} =
      if c ≤ 1 then 0 else 2 ^ (c - 1) * Nat.choose (Fintype.card U - 1) (c - 2) := by
  cases c with
  | zero =>
    have hempty : IsEmpty {x : TargetChoiceR U 0 // u₀ ∈ x.1.1} :=
      ⟨fun x ↦ Nat.not_lt_zero 0 x.1.1.2.1⟩
    simp
  | succ k =>
    have heq : {x : TargetChoiceR U (k + 1) // u₀ ∈ x.1.1} ≃
        {x : TargetChoiceT U k // u₀ ∈ x.1.1} :=
      ⟨fun x ↦ ⟨targetChoiceRSuccEquiv U k x.1, x.2⟩,
        fun y ↦ ⟨(targetChoiceRSuccEquiv U k).symm y.1, y.2⟩,
        fun x ↦ Subtype.ext ((targetChoiceRSuccEquiv U k).left_inv x.1),
        fun y ↦ Subtype.ext ((targetChoiceRSuccEquiv U k).right_inv y.1)⟩
    rw [Fintype.card_congr heq, card_targetChoiceT_mem u₀ k]
    cases k with
    | zero => simp
    | succ m =>
      have hnot : ¬ m + 2 ≤ 1 := by omega
      simp [hnot]

/-- Weighted sum of `u₀`-avoiding target choices (`T` counted once, `R` counted twice). -/
theorem card_targetChoice_notMem_weighted {U : Type*} [Fintype U] [DecidableEq U]
    (u₀ : U) (c : ℕ) :
    Fintype.card {x : TargetChoiceT U c // u₀ ∉ x.1.1} +
        2 * Fintype.card {x : TargetChoiceR U c // u₀ ∉ x.1.1} =
      2 ^ c * Nat.choose (Fintype.card U) c := by
  rw [card_targetChoiceT_notMem u₀ c, card_targetChoiceR_notMem u₀ c]
  have hpos : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr ⟨u₀⟩
  have hstep := two_pow_choose_pred_add hpos c
  cases c with
  | zero => simp
  | succ k => simpa using hstep

/-- Weighted sum of `u₀`-containing target choices (`T` counted once, `R` counted twice). -/
theorem card_targetChoice_mem_weighted {U : Type*} [Fintype U] [DecidableEq U]
    (u₀ : U) (c : ℕ) :
    Fintype.card {x : TargetChoiceT U c // u₀ ∈ x.1.1} +
        2 * Fintype.card {x : TargetChoiceR U c // u₀ ∈ x.1.1} =
      if c = 0 then 0 else 2 ^ c * Nat.choose (Fintype.card U) (c - 1) := by
  rw [card_targetChoiceT_mem u₀ c, card_targetChoiceR_mem u₀ c]
  have hpos : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr ⟨u₀⟩
  cases c with
  | zero => simp
  | succ k =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hstep := two_pow_choose_pred_add hpos k
    cases k with
    | zero => simp
    | succ m =>
      have hnot : ¬ m + 2 ≤ 1 := by omega
      have hsub : m + 2 - 2 = m := by omega
      simp only [hnot, ↓reduceIte, hsub]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hstep
      have hm : 2 ^ (m + 2) * Nat.choose (Fintype.card U) (m + 1) =
          2 * (2 ^ (m + 1) * Nat.choose (Fintype.card U) (m + 1)) := by
        rw [Nat.pow_succ']; ring
      rw [hm, ← hstep]
      ring

end Papers.arxiv_2609_04979
