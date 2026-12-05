module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Ryabko, "Error correction methods
   based on two-faced processes", arXiv:2601.06447 (v1), https://arxiv.org/abs/2601.06447.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.BinarySymmetric
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Two-Faced Markov Processes and Bayesian Erasure Examples

This module formalizes Section 1 and Section 2.A of Boris Ryabko, *"Error correction methods based
on two-faced processes"* (`arXiv:2601.06447v1`):

1. **Binary words and Bernoulli sources** (`bernoulliBitProb`, `bernoulliWordProb`, `countBit`):
   Letters from $\{0, 1\}$ are represented by `Bool` (`false` for $0$, `true` for $1$, and `!b` for
   $\overline{b}$). A Bernoulli source $B(p)$ generates $0$ with probability $p$ and $1$ with
   probability $q = 1 - p$.
2. **Two-faced transition probability matrices and word laws** (`twoFacedMatrix`,
   `twoFacedMatrixBar`, `twoFacedStepProb`, `twoFacedCondWordProb`, `twoFacedWordProb`):
   Formalizes the recursive definition $T_1 = (p, q)$, $\overline{T}_1 = (q, p)$,
   $T_{k+1} = T_k \parallel \overline{T}_k$, $\overline{T}_{k+1} = \overline{T}_k \parallel T_k$
   (Section 1.A eqs. (1)–(2) and Section 2.A), proving the closed-form parity law
   (`twoFacedMatrix_eq_ite_even`), the concrete matrix entries for orders $s = 1, 2$ and
   $\overline{T}_3$, and the finite-word distributions `twoFacedCondWordProb` and
   `twoFacedWordProb`.
3. **Section 1.B Bayesian posterior erasure error probabilities** (`sec1B_bernoulli_posterior`,
   `singleErasurePosteriorZero`, `singleErasurePosteriorError`, `sec1B_memory1_posterior`,
   `sec1B_memory1_tenBit_posterior`, `sec1B_memory2_posterior`, `sec1B_memory2_tenBit_posterior`,
   `sec1B_memory2_x3_discrepancy`):
   Formalizes case i) ($B(p)$ single-erasure error $q$), the full 10-bit Bayesian posteriors for
   eqs. (5)–(6) (including the discrepancy at $x_3$ in eq. (6), where the true posterior error is
   $q$ rather than $q^3 / (p^3 + q^3)$), their strict decrease with memory $s$, and the entropy
   rate $h_\infty(p) = \mathrm{binEntropy2}\,p$ (via `InformationTheory.binEntropy2`, noting the
   missing minus sign in the printed expression on line 203 via `sec2A_printed_entropy_neg`).
-/

@[expose] public section

namespace Papers.arxiv_2601_06447

open Finset
open scoped BigOperators

/-! ### Section 1.A & Section 2.A: Binary Words, Bernoulli Law, and Two-Faced Matrices -/

/-- Probability assigned by a Bernoulli source $B(p)$ to a single bit $b \in \{0, 1\}$, where
`false` represents $0$ (probability $p$) and `true` represents $1$ (probability $q = 1 - p$). -/
def bernoulliBitProb (p : ℝ) (b : Bool) : ℝ :=
  if b then 1 - p else p

lemma bernoulliBitProb_def (p : ℝ) (b : Bool) :
    bernoulliBitProb p b = if b then 1 - p else p := rfl

@[simp]
lemma bernoulliBitProb_false (p : ℝ) : bernoulliBitProb p false = p := rfl

@[simp]
lemma bernoulliBitProb_true (p : ℝ) : bernoulliBitProb p true = 1 - p := rfl

lemma bernoulliBitProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernoulliBitProb p b := by
  cases b <;> simp [bernoulliBitProb] <;> linarith

lemma bernoulliBitProb_add_not (p : ℝ) (b : Bool) :
    bernoulliBitProb p b + bernoulliBitProb p (!b) = 1 := by
  cases b <;> simp [bernoulliBitProb]

/-- Product probability assigned by an i.i.d. Bernoulli source $B(p)^n$ to a word
$x \in \{0, 1\}^n$. -/
def bernoulliWordProb {n : ℕ} (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, bernoulliBitProb p (x i)

lemma bernoulliWordProb_def {n : ℕ} (p : ℝ) (x : Fin n → Bool) :
    bernoulliWordProb p x = ∏ i : Fin n, bernoulliBitProb p (x i) := rfl

@[simp]
lemma bernoulliWordProb_zero (p : ℝ) (x : Fin 0 → Bool) :
    bernoulliWordProb p x = 1 := by
  simp [bernoulliWordProb]

lemma bernoulliWordProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → Bool) :
    0 ≤ bernoulliWordProb p x :=
  Finset.prod_nonneg fun i _ ↦ bernoulliBitProb_nonneg hp0 hp1 (x i)

lemma sum_bernoulliWordProb (n : ℕ) (p : ℝ) :
    ∑ x : Fin n → Bool, bernoulliWordProb p x = 1 := by
  unfold bernoulliWordProb
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [bernoulliBitProb]

/-- Number of occurrences of a letter $\tau \in \{0, 1\}$ in a binary word $u \in \{0, 1\}^m$. -/
def countBit {m : ℕ} (τ : Bool) (u : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ u i = τ).card

lemma countBit_def {m : ℕ} (τ : Bool) (u : Fin m → Bool) :
    countBit τ u = (Finset.univ.filter fun i : Fin m ↦ u i = τ).card := rfl

lemma countBit_le {m : ℕ} (τ : Bool) (u : Fin m → Bool) :
    countBit τ u ≤ m := by
  unfold countBit
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

lemma countBit_false_add_countBit_true {m : ℕ} (u : Fin m → Bool) :
    countBit false u + countBit true u = m := by
  unfold countBit
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin m ↦ u i = false)
      (Finset.univ.filter fun i : Fin m ↦ u i = true) := by
    rw [Finset.disjoint_filter]
    intro i _ h0 h1
    rw [h0] at h1
    exact Bool.false_ne_true h1
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter fun i : Fin m ↦ u i = false) ∪
      (Finset.univ.filter fun i : Fin m ↦ u i = true) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases u i <;> simp
  rw [hunion, Finset.card_univ, Fintype.card_fin]

lemma countBit_not {m : ℕ} (τ : Bool) (u : Fin m → Bool) :
    countBit τ (fun i ↦ !(u i)) = countBit (!τ) u := by
  unfold countBit
  congr 1
  ext i
  cases u i <;> cases τ <;> simp

lemma bernoulliWordProb_eq_pow_countBit {m : ℕ} (p : ℝ) (u : Fin m → Bool) :
    bernoulliWordProb p u = p ^ countBit false u * (1 - p) ^ countBit true u := by
  unfold bernoulliWordProb countBit
  have hsplit : (Finset.univ : Finset (Fin m)) =
      (Finset.univ.filter fun i : Fin m ↦ u i = false) ∪
      (Finset.univ.filter fun i : Fin m ↦ u i = true) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases u i <;> simp
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin m ↦ u i = false)
      (Finset.univ.filter fun i : Fin m ↦ u i = true) := by
    rw [Finset.disjoint_filter]
    intro i _ h0 h1
    rw [h0] at h1
    exact Bool.false_ne_true h1
  conv_lhs => rw [hsplit]
  rw [Finset.prod_union hdisj]
  congr 1
  · calc
      ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ u i = false), bernoulliBitProb p (u i) =
          ∏ _i ∈ Finset.univ.filter (fun i : Fin m ↦ u i = false), p := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_filter] at hi
        simp [hi.2]
      _ = p ^ (Finset.univ.filter fun i : Fin m ↦ u i = false).card := Finset.prod_const p
  · calc
      ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ u i = true), bernoulliBitProb p (u i) =
          ∏ _i ∈ Finset.univ.filter (fun i : Fin m ↦ u i = true), (1 - p) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_filter] at hi
        simp [hi.2]
      _ = (1 - p) ^ (Finset.univ.filter fun i : Fin m ↦ u i = true).card :=
        Finset.prod_const (1 - p)

/-- Grouping the Bernoulli sum over all words $u \in \{0, 1\}^m$ with
$k = \text{countBit false } u$ in a predicate $P(k)$ yields the binomial distribution sum. -/
theorem sum_bernoulliWordProb_filter_countBit_false (m : ℕ) (p : ℝ) (P : ℕ → Prop)
    [DecidablePred P] :
    (∑ u : Fin m → Bool, if P (countBit false u) then bernoulliWordProb p u else 0) =
      ∑ k ∈ (Finset.range (m + 1)).filter P,
        (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) := by
  simp_rw [bernoulliWordProb_eq_pow_countBit]
  have hfib :
      (∑ u : Fin m → Bool,
        if P (countBit false u) then p ^ countBit false u * (1 - p) ^ countBit true u else 0) =
      ∑ k ∈ Finset.range (m + 1),
        ∑ u ∈ Finset.univ.filter (fun u : Fin m → Bool ↦ countBit false u = k),
          if P (countBit false u) then
            p ^ countBit false u * (1 - p) ^ countBit true u
          else 0 := by
    refine (Finset.sum_fiberwise_of_maps_to (fun u _ ↦ ?_) _).symm
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (countBit_le false u)
  rw [hfib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  by_cases hPk : P k
  · simp only [hPk, ↓reduceIte]
    have hconst :
        ∀ u ∈ Finset.univ.filter (fun u : Fin m → Bool ↦ countBit false u = k),
          (if P (countBit false u) then p ^ countBit false u * (1 - p) ^ countBit true u else 0) =
            p ^ k * (1 - p) ^ (m - k) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have htrue : countBit true u = m - k := by
        have hsum := countBit_false_add_countBit_true u
        omega
      simp [hu.2, hPk, htrue]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    congr 2
    have hbij :
        (Finset.univ.filter fun u : Fin m → Bool ↦ countBit false u = k).card =
          ((Finset.univ : Finset (Fin m)).powersetCard k).card := by
      refine Finset.card_bij
        (fun u _ ↦ Finset.univ.filter fun i : Fin m ↦ u i = false)
        (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_) (fun s hs ↦ ?_)
      · rw [Finset.mem_filter] at hu
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, hu.2⟩
      · ext i
        have hmem : (i ∈ Finset.univ.filter fun j : Fin m ↦ u₁ j = false) ↔
            (i ∈ Finset.univ.filter fun j : Fin m ↦ u₂ j = false) := by
          rw [h]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases h1 : u₁ i <;> cases h2 : u₂ i <;> simp_all
      · rw [Finset.mem_powersetCard] at hs
        refine ⟨fun i ↦ decide (i ∉ s), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          unfold countBit
          have hset : (Finset.univ.filter fun i : Fin m ↦ decide (i ∉ s) = false) = s := by
            ext i
            simp
          rw [hset, hs.2]
        · ext i
          simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · simp only [hPk, ↓reduceIte]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [Finset.mem_filter] at hu
    simp [hu.2, hPk]

/-- Tail of a word of length $k + 1$, obtained by dropping the first letter. -/
def wordTail {k : ℕ} (u : Fin (k + 1) → Bool) : Fin k → Bool :=
  fun i ↦ u i.succ

/-- Recursive definition of the two-faced transition matrices $T_k$ (`twoFacedMatrix p k`) and
$\overline{T}_k$ (`twoFacedMatrixBar p k`) from Section 2.A (lines 192–202):
$T_1 = (p, q)$, $\overline{T}_1 = (q, p)$, $T_{k+1} = T_k \parallel \overline{T}_k$, and
$\overline{T}_{k+1} = \overline{T}_k \parallel T_k$, giving the conditional probability
$\Pr(x_{i+1} = 0 \mid x_{i-k+1}\dots x_i = u)$ for $u \in \{0, 1\}^k$. -/
def twoFacedMatrix (p : ℝ) : (k : ℕ) → (Fin k → Bool) → ℝ
  | 0, _ => p
  | k + 1, u =>
      if u 0 then twoFacedMatrix (1 - p) k (wordTail u)
      else twoFacedMatrix p k (wordTail u)

/-- Dual two-faced transition matrix $\overline{T}_k$, obtained from $T_k$ by exchanging $p$ and
$q = 1 - p$ (Section 2.A, line 200). -/
def twoFacedMatrixBar (p : ℝ) (k : ℕ) (u : Fin k → Bool) : ℝ :=
  twoFacedMatrix (1 - p) k u

@[simp]
lemma twoFacedMatrix_succ_false (p : ℝ) (k : ℕ) (u : Fin (k + 1) → Bool) (h : u 0 = false) :
    twoFacedMatrix p (k + 1) u = twoFacedMatrix p k (wordTail u) := by
  simp [twoFacedMatrix, h]

@[simp]
lemma twoFacedMatrix_succ_true (p : ℝ) (k : ℕ) (u : Fin (k + 1) → Bool) (h : u 0 = true) :
    twoFacedMatrix p (k + 1) u = twoFacedMatrixBar p k (wordTail u) := by
  simp [twoFacedMatrix, twoFacedMatrixBar, h]

/-- Concatenation decomposition $T_{k+1} = T_k \parallel \overline{T}_k$ (Section 2.A, line 195). -/
theorem twoFacedMatrix_succ (p : ℝ) (k : ℕ) (u : Fin (k + 1) → Bool) :
    twoFacedMatrix p (k + 1) u =
      if u 0 then twoFacedMatrixBar p k (wordTail u) else twoFacedMatrix p k (wordTail u) :=
  rfl

/-- Number of `1`s (`true`) in a binary word $u \in \{0, 1\}^k$, equal to $\sum_{j=1}^k u_j$. -/
def onesSum {k : ℕ} (u : Fin k → Bool) : ℕ :=
  ∑ i : Fin k, if u i then 1 else 0

lemma onesSum_def {k : ℕ} (u : Fin k → Bool) :
    onesSum u = ∑ i : Fin k, if u i then 1 else 0 := rfl

lemma onesSum_eq_countBit_true {k : ℕ} (u : Fin k → Bool) :
    onesSum u = countBit true u := by
  simp [onesSum, countBit]

lemma onesSum_succ {k : ℕ} (u : Fin (k + 1) → Bool) :
    onesSum u = (if u 0 then 1 else 0) + onesSum (wordTail u) := by
  unfold onesSum wordTail
  rw [Fin.sum_univ_succ]

/-- Parity characterization of the two-faced transition matrix $T_k$: for any $u \in \{0, 1\}^k$,
$T_k(u) = p$ if $\sum_{j=1}^k u_j$ is even, and $1 - p$ if $\sum_{j=1}^k u_j$ is odd. -/
theorem twoFacedMatrix_eq_ite_even (p : ℝ) :
    ∀ (k : ℕ) (u : Fin k → Bool),
      twoFacedMatrix p k u = if Even (onesSum u) then p else 1 - p
  | 0, u => by simp [twoFacedMatrix, onesSum]
  | k + 1, u => by
      rw [twoFacedMatrix, onesSum_succ]
      cases h0 : u 0
      · simp [twoFacedMatrix_eq_ite_even p k (wordTail u)]
      · simp only [↓reduceIte, twoFacedMatrix_eq_ite_even (1 - p) k (wordTail u)]
        by_cases he : Even (onesSum (wordTail u))
        · have hodd : ¬Even (1 + onesSum (wordTail u)) := by
            rw [add_comm, Nat.even_add_one]
            exact not_not.mpr he
          simp [he, hodd]
        · have heven : Even (1 + onesSum (wordTail u)) := by
            rw [add_comm, Nat.even_add_one]
            exact he
          simp [he, heven]

/-- Parity characterization of $\overline{T}_k$: $\overline{T}_k(u) = 1 - p$ if $\sum_{j=1}^k u_j$
is even, and $p$ if $\sum_{j=1}^k u_j$ is odd. -/
theorem twoFacedMatrixBar_eq_ite_even (p : ℝ) (k : ℕ) (u : Fin k → Bool) :
    twoFacedMatrixBar p k u = if Even (onesSum u) then 1 - p else p := by
  unfold twoFacedMatrixBar
  rw [twoFacedMatrix_eq_ite_even]
  split_ifs <;> ring

/-- Equation (1) (Section 1.A, lines 114–125): transition probabilities of the order-$1$ two-faced
Markov chain $T_1$. -/
theorem twoFacedMatrix_order_one (p : ℝ) :
    twoFacedMatrix p 1 ![false] = p ∧
    twoFacedMatrix p 1 ![true] = 1 - p := by
  simp [twoFacedMatrix]

/-- Equation (2) (Section 1.A, lines 127–136): transition probabilities of the order-$2$ two-faced
Markov chain $T_2$ on `00`, `01`, `10`, `11`. -/
theorem twoFacedMatrix_order_two (p : ℝ) :
    twoFacedMatrix p 2 ![false, false] = p ∧
    twoFacedMatrix p 2 ![false, true] = 1 - p ∧
    twoFacedMatrix p 2 ![true, false] = 1 - p ∧
    twoFacedMatrix p 2 ![true, true] = p := by
  simp [twoFacedMatrix, wordTail]

/-- Section 2.A (line 192): explicit entries of $\overline{T}_1 = (q, p)$. -/
theorem twoFacedMatrixBar_order_one (p : ℝ) :
    twoFacedMatrixBar p 1 ![false] = 1 - p ∧
    twoFacedMatrixBar p 1 ![true] = p := by
  simp [twoFacedMatrixBar, twoFacedMatrix]

/-- Section 2.A (line 194): explicit entries of $\overline{T}_2 = (q, p, p, q)$ on
`00`, `01`, `10`, `11`. -/
theorem twoFacedMatrixBar_order_two (p : ℝ) :
    twoFacedMatrixBar p 2 ![false, false] = 1 - p ∧
    twoFacedMatrixBar p 2 ![false, true] = p ∧
    twoFacedMatrixBar p 2 ![true, false] = p ∧
    twoFacedMatrixBar p 2 ![true, true] = 1 - p := by
  simp [twoFacedMatrixBar, twoFacedMatrix, wordTail]

/-- Section 2.A (line 197): explicit entries of $\overline{T}_3$ on all eight $3$-bit words
`000`, `001`, `010`, `011`, `100`, `101`, `110`, `111`. -/
theorem twoFacedMatrixBar_order_three (p : ℝ) :
    twoFacedMatrixBar p 3 ![false, false, false] = 1 - p ∧
    twoFacedMatrixBar p 3 ![false, false, true] = p ∧
    twoFacedMatrixBar p 3 ![false, true, false] = p ∧
    twoFacedMatrixBar p 3 ![false, true, true] = 1 - p ∧
    twoFacedMatrixBar p 3 ![true, false, false] = p ∧
    twoFacedMatrixBar p 3 ![true, false, true] = 1 - p ∧
    twoFacedMatrixBar p 3 ![true, true, false] = 1 - p ∧
    twoFacedMatrixBar p 3 ![true, true, true] = p := by
  simp [twoFacedMatrixBar, twoFacedMatrix, wordTail]

/-- Conditional transition probability $\Pr(v_{\text{next}} = b \mid \text{history} = u)$ in the
two-faced Markov process of order $k$ with parameter $p$. -/
def twoFacedStepProb (p : ℝ) (k : ℕ) (u : Fin k → Bool) (b : Bool) : ℝ :=
  if b then 1 - twoFacedMatrix p k u else twoFacedMatrix p k u

lemma twoFacedStepProb_eq_bernoulliBitProb (p : ℝ) (k : ℕ) (u : Fin k → Bool) (b : Bool) :
    twoFacedStepProb p k u b =
      bernoulliBitProb p (if Even (onesSum u) then b else !b) := by
  by_cases h : Even (onesSum u) <;> cases b <;>
    simp [twoFacedStepProb, bernoulliBitProb, twoFacedMatrix_eq_ite_even, h]

/-- Concatenation of the $l$-bit initial prefix $w = (w_1, \dots, w_l) = (v_{1-l}, \dots, v_0)$
and the $n$-bit word $v = (v_1, \dots, v_n)$ on `ℕ` (0-indexed: positions $0, \dots, l-1$ are $w$,
and positions $l, \dots, l+n-1$ are $v$). -/
def extendWithPrefix {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool) (k : ℕ) : Bool :=
  if h : k < l then w ⟨k, h⟩
  else if h' : k - l < n then v ⟨k - l, h'⟩
  else false

lemma extendWithPrefix_def {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool) (k : ℕ) :
    extendWithPrefix w v k =
      if h : k < l then w ⟨k, h⟩
      else if h' : k - l < n then v ⟨k - l, h'⟩
      else false := rfl

@[simp]
lemma extendWithPrefix_lt {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool) {k : ℕ} (hk : k < l) :
    extendWithPrefix w v k = w ⟨k, hk⟩ := by
  simp [extendWithPrefix, hk]

@[simp]
lemma extendWithPrefix_add {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool) (i : Fin n) :
    extendWithPrefix w v (l + i.1) = v i := by
  have hnot : ¬(l + i.1 < l) := by omega
  have hsub : l + i.1 - l = i.1 := by omega
  simp [extendWithPrefix, hnot, hsub]

/-- Number of `1`s in the $l$-symbol history window $(v_{i-l}, \dots, v_{i-1})$ immediately
preceding position $i \in \text{Fin } n$ in the extended word $(w, v)$. -/
def windowOnesSum {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool) (i : Fin n) : ℕ :=
  ∑ j : Fin l, if extendWithPrefix w v (i.1 + j.1) then 1 else 0

lemma windowOnesSum_def {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool) (i : Fin n) :
    windowOnesSum w v i = ∑ j : Fin l, if extendWithPrefix w v (i.1 + j.1) then 1 else 0 :=
  rfl

/-- History window $(v_{i-l}, \dots, v_{i-1}) \in \{0, 1\}^l$ preceding position
$i \in \text{Fin } n$ in $(w, v)$. -/
def historyWindow {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool) (i : Fin n) : Fin l → Bool :=
  fun j ↦ extendWithPrefix w v (i.1 + j.1)

lemma historyWindow_def {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool) (i : Fin n) (j : Fin l) :
    historyWindow w v i j = extendWithPrefix w v (i.1 + j.1) := rfl

lemma onesSum_historyWindow {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool) (i : Fin n) :
    onesSum (historyWindow w v i) = windowOnesSum w v i := rfl

/-- Probability assigned to a sequence $v \in \{0, 1\}^n$ by the two-faced Markov process $T_l$ of
order $l$ and parameter $p$ given the initial $l$-letter history $w \in \{0, 1\}^l$. -/
def twoFacedCondWordProb {l n : ℕ} (p : ℝ) (w : Fin l → Bool) (v : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, twoFacedStepProb p l (historyWindow w v i) (v i)

lemma twoFacedCondWordProb_def {l n : ℕ} (p : ℝ) (w : Fin l → Bool) (v : Fin n → Bool) :
    twoFacedCondWordProb p w v =
      ∏ i : Fin n, twoFacedStepProb p l (historyWindow w v i) (v i) := rfl

/-- Joint probability assigned to $v \in \{0, 1\}^n$ by the two-faced Markov process $T_l$ of order
$l$ and parameter $p$ when the initial $l$-letter word $w \in \{0, 1\}^l$ is uniformly distributed
(Theorem 1, lines 237–240). -/
noncomputable def twoFacedWordProb (l : ℕ) {n : ℕ} (p : ℝ) (v : Fin n → Bool) : ℝ :=
  (2 : ℝ) ^ (-(l : ℤ)) * ∑ w : Fin l → Bool, twoFacedCondWordProb p w v

lemma twoFacedWordProb_def (l : ℕ) {n : ℕ} (p : ℝ) (v : Fin n → Bool) :
    twoFacedWordProb l p v =
      (2 : ℝ) ^ (-(l : ℤ)) * ∑ w : Fin l → Bool, twoFacedCondWordProb p w v := rfl

/-! ### Section 1.B: Bayesian Erasure Decoding Error Probabilities for Memory $1$ and $2$ -/

/-- **Section 1.B case i)** (lines 156–157): for a Bernoulli source $B(p)$ with $p \in (0, 1)$,
given all coordinates $j \ne i$ of a length-$n$ word $y$, the posterior probability of the erased
bit $x_i = 0$ is $p$ and the decoding error probability (when replacing $*$ with $0$) is
$q = 1 - p$. -/
theorem sec1B_bernoulli_posterior {n : ℕ} (i : Fin n) (y : Fin n → Bool) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    let obs : (Fin n → Bool) → Prop := fun x ↦ ∀ j : Fin n, j ≠ i → x j = y j
    let denom : ℝ := ∑ x : Fin n → Bool, if obs x then bernoulliWordProb p x else 0
    (∑ x : Fin n → Bool, if obs x ∧ x i = false then bernoulliWordProb p x else 0) / denom = p ∧
    (∑ x : Fin n → Bool, if obs x ∧ x i = true then bernoulliWordProb p x else 0) / denom =
      1 - p := by
  classical
  dsimp only
  let obs : (Fin n → Bool) → Prop := fun x ↦ ∀ j : Fin n, j ≠ i → x j = y j
  let x₀ : Fin n → Bool := Function.update y i false
  let x₁ : Fin n → Bool := Function.update y i true
  have hx₀₁ : x₀ ≠ x₁ := by
    intro h
    have hi := congrFun h i
    simp [x₀, x₁] at hi
  have hobs_iff : ∀ x : Fin n → Bool, obs x ↔ x = x₀ ∨ x = x₁ := by
    intro x
    constructor
    · intro h
      cases hxi : x i
      · left; ext j; by_cases hj : j = i
        · subst hj; simp [x₀, hxi]
        · simp [x₀, hj, h j hj]
      · right; ext j; by_cases hj : j = i
        · subst hj; simp [x₁, hxi]
        · simp [x₁, hj, h j hj]
    · rintro (rfl | rfl) j hj <;> simp [x₀, x₁, hj]
  have hfalse_iff : ∀ x : Fin n → Bool, (obs x ∧ x i = false) ↔ x = x₀ := by
    intro x; rw [hobs_iff]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · rfl
      · simp [x₁] at hx
    · rintro rfl; simp [x₀]
  have htrue_iff : ∀ x : Fin n → Bool, (obs x ∧ x i = true) ↔ x = x₁ := by
    intro x; rw [hobs_iff]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · simp [x₀] at hx
      · rfl
    · rintro rfl; simp [x₁]
  let rest : ℝ := ∏ j ∈ Finset.univ.erase i, bernoulliBitProb p (y j)
  have hrest_pos : 0 < rest := by
    refine Finset.prod_pos fun j _ ↦ ?_
    cases y j <;> simp [bernoulliBitProb] <;> linarith
  have hx0_prob : bernoulliWordProb p x₀ = p * rest := by
    rw [bernoulliWordProb_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest_eq : (∏ j ∈ Finset.univ.erase i, bernoulliBitProb p (x₀ j)) = rest := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [x₀, Finset.ne_of_mem_erase hj]
    rw [hrest_eq]; simp [x₀]
  have hx1_prob : bernoulliWordProb p x₁ = (1 - p) * rest := by
    rw [bernoulliWordProb_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest_eq : (∏ j ∈ Finset.univ.erase i, bernoulliBitProb p (x₁ j)) = rest := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [x₁, Finset.ne_of_mem_erase hj]
    rw [hrest_eq]; simp [x₁]
  have hnum0 :
      (∑ x : Fin n → Bool, if obs x ∧ x i = false then bernoulliWordProb p x else 0) =
        p * rest := by
    have heq : (fun x : Fin n → Bool ↦
        if obs x ∧ x i = false then bernoulliWordProb p x else 0) =
        fun x ↦ if x = x₀ then bernoulliWordProb p x else 0 := by
      ext x; simp [hfalse_iff]
    rw [heq, Finset.sum_ite_eq' Finset.univ x₀]
    simp [hx0_prob]
  have hnum1 :
      (∑ x : Fin n → Bool, if obs x ∧ x i = true then bernoulliWordProb p x else 0) =
        (1 - p) * rest := by
    have heq : (fun x : Fin n → Bool ↦
        if obs x ∧ x i = true then bernoulliWordProb p x else 0) =
        fun x ↦ if x = x₁ then bernoulliWordProb p x else 0 := by
      ext x; simp [htrue_iff]
    rw [heq, Finset.sum_ite_eq' Finset.univ x₁]
    simp [hx1_prob]
  have hdenom :
      (∑ x : Fin n → Bool, if obs x then bernoulliWordProb p x else 0) = rest := by
    have hsplit : (fun x : Fin n → Bool ↦ if obs x then bernoulliWordProb p x else 0) =
        fun x ↦ (if obs x ∧ x i = false then bernoulliWordProb p x else 0) +
          (if obs x ∧ x i = true then bernoulliWordProb p x else 0) := by
      ext x
      by_cases h : obs x <;> cases hx : x i <;> simp [h]
    rw [hsplit, Finset.sum_add_distrib, hnum0, hnum1]
    ring
  rw [hnum0, hnum1, hdenom]
  have hr : rest ≠ 0 := hrest_pos.ne'
  constructor <;> field_simp [hr]

/-- Posterior probability $\Pr(x_i = 0 \mid \text{received})$ of the favored symbol in Section 1.B
cases i), ii), and iii) (lines 156–177, eqs. (5) and (6)):
$p^{s+1} / (p^{s+1} + (1 - p)^{s+1})$ for memory $s$. -/
noncomputable def singleErasurePosteriorZero (p : ℝ) (s : ℕ) : ℝ :=
  p ^ (s + 1) / (p ^ (s + 1) + (1 - p) ^ (s + 1))

/-- Decoding error probability $\Pr(\text{error}) = (1 - p)^{s+1} / (p^{s+1} + (1 - p)^{s+1})$ in
Section 1.B cases i), ii), and iii) (lines 156–177, eqs. (5) and (6)). -/
noncomputable def singleErasurePosteriorError (p : ℝ) (s : ℕ) : ℝ :=
  (1 - p) ^ (s + 1) / (p ^ (s + 1) + (1 - p) ^ (s + 1))

@[simp]
lemma singleErasurePosteriorError_zero (p : ℝ) :
    singleErasurePosteriorError p 0 = 1 - p := by
  unfold singleErasurePosteriorError
  ring_nf

/-- Section 1.B case ii) (lines 159–166, eq. (5)): local Markov transition factor ratio for
order-$1$ two-faced process $T_1$ around an isolated erased bit flanked by equal symbols
($0*0$ or $1*1$). -/
theorem sec1B_memory1_posterior (p : ℝ) :
    (twoFacedStepProb p 1 ![false] false * twoFacedStepProb p 1 ![false] false) /
        (twoFacedStepProb p 1 ![false] false * twoFacedStepProb p 1 ![false] false +
          twoFacedStepProb p 1 ![false] true * twoFacedStepProb p 1 ![true] false) =
      singleErasurePosteriorZero p 1 ∧
    (twoFacedStepProb p 1 ![false] true * twoFacedStepProb p 1 ![true] false) /
        (twoFacedStepProb p 1 ![false] false * twoFacedStepProb p 1 ![false] false +
          twoFacedStepProb p 1 ![false] true * twoFacedStepProb p 1 ![true] false) =
      singleErasurePosteriorError p 1 := by
  simp [twoFacedStepProb, twoFacedMatrix, singleErasurePosteriorZero,
    singleErasurePosteriorError]
  constructor <;> ring

private def tenBitWord1 (b3 b8 : Bool) : Fin 10 → Bool :=
  ![false, false, b3, false, true, true, true, b8, true, true]

private def tenBitWord2 (b3 b8 : Bool) : Fin 10 → Bool :=
  ![false, false, b3, false, true, true, false, b8, true, false]

private lemma twoFacedWordProb_tenBitWord1 (p : ℝ) (b3 b8 : Bool) :
    twoFacedWordProb 1 p (tenBitWord1 b3 b8) =
      (1 / 2 : ℝ) * p ^ 4 * (1 - p) *
        (if b3 then (1 - p) ^ 2 else p ^ 2) * (if b8 then p ^ 2 else (1 - p) ^ 2) := by
  unfold twoFacedWordProb twoFacedCondWordProb
  have hsumw :
      (∑ w : Fin 1 → Bool,
        ∏ i : Fin 10, twoFacedStepProb p 1 (historyWindow w (tenBitWord1 b3 b8) i)
          (tenBitWord1 b3 b8 i)) =
      (∏ i : Fin 10, twoFacedStepProb p 1 (historyWindow ![false] (tenBitWord1 b3 b8) i)
        (tenBitWord1 b3 b8 i)) +
      (∏ i : Fin 10, twoFacedStepProb p 1 (historyWindow ![true] (tenBitWord1 b3 b8) i)
        (tenBitWord1 b3 b8 i)) := by
    let e : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun b _ ↦ b
        invFun := fun w ↦ w 0
        left_inv := fun _ ↦ rfl
        right_inv := fun w ↦ by ext j; fin_cases j; rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_bool, add_comm]
    have h0 : e false = ![false] := by ext j; fin_cases j; rfl
    have h1 : e true = ![true] := by ext j; fin_cases j; rfl
    rw [h0, h1]
  rw [hsumw]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.isValue, Fin.val_zero,
    Fin.val_succ, tenBitWord1, historyWindow_def, extendWithPrefix_def, twoFacedStepProb,
    twoFacedMatrix_eq_ite_even, onesSum_def]
  cases b3 <;> cases b8 <;> norm_num <;> ring

private lemma twoFacedStepProb_two_eval (p : ℝ) (u : Fin 2 → Bool) (c : Bool) :
    twoFacedStepProb p 2 u c =
      if u 0 = u 1 then (if c then 1 - p else p) else (if c then p else 1 - p) := by
  cases h0 : u 0 <;> cases h1 : u 1 <;> cases c <;>
    simp [twoFacedStepProb, twoFacedMatrix, wordTail, h0, h1]

private lemma twoFacedWordProb_tenBitWord2 (p : ℝ) (b3 b8 : Bool) :
    twoFacedWordProb 2 p (tenBitWord2 b3 b8) =
      (1 / 4 : ℝ) * p ^ 3 * (1 - p) *
        (if b3 then 1 - p else p) * (if b8 then p ^ 3 else (1 - p) ^ 3) := by
  unfold twoFacedWordProb twoFacedCondWordProb
  have hprod_split : ∀ w : Fin 2 → Bool,
      (∏ i : Fin 10, twoFacedStepProb p 2 (historyWindow w (tenBitWord2 b3 b8) i)
        (tenBitWord2 b3 b8 i)) =
      (twoFacedStepProb p 2 (historyWindow w (tenBitWord2 b3 b8) 0) false *
       twoFacedStepProb p 2 (historyWindow w (tenBitWord2 b3 b8) 1) false) *
      (∏ k : Fin 8, twoFacedStepProb p 2
        (fun j : Fin 2 ↦ tenBitWord2 b3 b8 ⟨k.1 + j.1, by omega⟩)
        (tenBitWord2 b3 b8 ⟨k.1 + 2, by omega⟩)) := by
    intro w
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
    congr 1
  simp_rw [hprod_split, ← Finset.sum_mul]
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun ⟨a, b⟩ ↦ ![a, b]
      invFun := fun w ↦ (w 0, w 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun w ↦ by ext j; fin_cases j <;> rfl }
  have hpref :
      (∑ w : Fin 2 → Bool,
        twoFacedStepProb p 2 (historyWindow w (tenBitWord2 b3 b8) 0) false *
        twoFacedStepProb p 2 (historyWindow w (tenBitWord2 b3 b8) 1) false) = 1 := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool, twoFacedStepProb_two_eval]
    simp [e, historyWindow_def, extendWithPrefix_def, tenBitWord2]
    ring
  rw [hpref, one_mul]
  rw [Fin.prod_univ_eight]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd,
    tenBitWord2, twoFacedStepProb_two_eval]
  cases b3 <;> cases b8 <;> simp <;> norm_num <;> ring

/-- **Section 1.B case ii) full 10-bit Bayesian posterior** (lines 159–166, eq. (5)):
for the order-$1$ two-faced process $T_1(p)$ ($0 < p < 1$) and the full 10-bit received word
$00*0111*11$, both erased positions $x_3$ (`0`-indexed `2`) and $x_8$ (`0`-indexed `7`) have exact
Bayesian posterior error probability $(1 - p)^2 / (p^2 + (1 - p)^2)$. -/
theorem sec1B_memory1_tenBit_posterior {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let pat : (Fin 10 → Bool) → Prop := fun v ↦
      v 0 = false ∧ v 1 = false ∧ v 3 = false ∧ v 4 = true ∧
      v 5 = true ∧ v 6 = true ∧ v 8 = true ∧ v 9 = true
    let denom : ℝ := ∑ v : Fin 10 → Bool, if pat v then twoFacedWordProb 1 p v else 0
    (∑ v : Fin 10 → Bool, if pat v ∧ v 2 = false then twoFacedWordProb 1 p v else 0) / denom =
      singleErasurePosteriorZero p 1 ∧
    (∑ v : Fin 10 → Bool, if pat v ∧ v 2 = true then twoFacedWordProb 1 p v else 0) / denom =
      singleErasurePosteriorError p 1 ∧
    (∑ v : Fin 10 → Bool, if pat v ∧ v 7 = true then twoFacedWordProb 1 p v else 0) / denom =
      singleErasurePosteriorZero p 1 ∧
    (∑ v : Fin 10 → Bool, if pat v ∧ v 7 = false then twoFacedWordProb 1 p v else 0) / denom =
      singleErasurePosteriorError p 1 := by
  classical
  dsimp only
  let pat : (Fin 10 → Bool) → Prop := fun v ↦
    v 0 = false ∧ v 1 = false ∧ v 3 = false ∧ v 4 = true ∧
    v 5 = true ∧ v 6 = true ∧ v 8 = true ∧ v 9 = true
  have hsum_pat : ∀ (f : (Fin 10 → Bool) → ℝ),
      (∑ v : Fin 10 → Bool, if pat v then f v else 0) =
        f (tenBitWord1 false false) + f (tenBitWord1 false true) +
        f (tenBitWord1 true false) + f (tenBitWord1 true true) := by
    intro f
    rw [← Finset.sum_filter]
    have hbij :
        (∑ v ∈ Finset.univ.filter pat, f v) =
          ∑ x : Bool × Bool, f (tenBitWord1 x.1 x.2) := by
      refine (Finset.sum_bij (fun (x : Bool × Bool) _ ↦ tenBitWord1 x.1 x.2)
        ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro ⟨b3, b8⟩ _
        simp [pat, tenBitWord1]
      · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ heq
        have h2 := congrFun heq 2
        have h7 := congrFun heq 7
        simp only [tenBitWord1, Fin.isValue] at h2 h7
        exact Prod.ext h2 h7
      · intro v hv
        rw [Finset.mem_filter] at hv
        rcases hv.2 with ⟨h0, h1, h3, h4, h5, h6, h8, h9⟩
        refine ⟨(v 2, v 7), Finset.mem_univ _, ?_⟩
        ext i; fin_cases i <;> simp [tenBitWord1, h0, h1, h3, h4, h5, h6, h8, h9]
    rw [hbij, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    ring
  have hdenom :
      (∑ v : Fin 10 → Bool, if pat v then twoFacedWordProb 1 p v else 0) =
        (1 / 2 : ℝ) * p ^ 4 * (1 - p) * (p ^ 2 + (1 - p) ^ 2) ^ 2 := by
    rw [hsum_pat]; simp_rw [twoFacedWordProb_tenBitWord1]; simp; ring
  have h2f :
      (∑ v : Fin 10 → Bool, if pat v ∧ v 2 = false then twoFacedWordProb 1 p v else 0) =
        (1 / 2 : ℝ) * p ^ 4 * (1 - p) * p ^ 2 * (p ^ 2 + (1 - p) ^ 2) := by
    rw [show (∑ v : Fin 10 → Bool, if pat v ∧ v 2 = false then twoFacedWordProb 1 p v else 0) =
        ∑ v : Fin 10 → Bool,
          if pat v then (if v 2 = false then twoFacedWordProb 1 p v else 0) else 0 from
      Finset.sum_congr rfl fun v _ ↦ by by_cases hp : pat v <;> cases h2 : v 2 <;> simp [hp]]
    rw [hsum_pat]; simp_rw [twoFacedWordProb_tenBitWord1]; simp [tenBitWord1]; ring
  have h2t :
      (∑ v : Fin 10 → Bool, if pat v ∧ v 2 = true then twoFacedWordProb 1 p v else 0) =
        (1 / 2 : ℝ) * p ^ 4 * (1 - p) * (1 - p) ^ 2 * (p ^ 2 + (1 - p) ^ 2) := by
    rw [show (∑ v : Fin 10 → Bool, if pat v ∧ v 2 = true then twoFacedWordProb 1 p v else 0) =
        ∑ v : Fin 10 → Bool,
          if pat v then (if v 2 = true then twoFacedWordProb 1 p v else 0) else 0 from
      Finset.sum_congr rfl fun v _ ↦ by by_cases hp : pat v <;> cases h2 : v 2 <;> simp [hp]]
    rw [hsum_pat]; simp_rw [twoFacedWordProb_tenBitWord1]; simp [tenBitWord1]; ring
  have h7t :
      (∑ v : Fin 10 → Bool, if pat v ∧ v 7 = true then twoFacedWordProb 1 p v else 0) =
        (1 / 2 : ℝ) * p ^ 4 * (1 - p) * p ^ 2 * (p ^ 2 + (1 - p) ^ 2) := by
    rw [show (∑ v : Fin 10 → Bool, if pat v ∧ v 7 = true then twoFacedWordProb 1 p v else 0) =
        ∑ v : Fin 10 → Bool,
          if pat v then (if v 7 = true then twoFacedWordProb 1 p v else 0) else 0 from
      Finset.sum_congr rfl fun v _ ↦ by by_cases hp : pat v <;> cases h7 : v 7 <;> simp [hp]]
    rw [hsum_pat]; simp_rw [twoFacedWordProb_tenBitWord1]; simp [tenBitWord1]; ring
  have h7f :
      (∑ v : Fin 10 → Bool, if pat v ∧ v 7 = false then twoFacedWordProb 1 p v else 0) =
        (1 / 2 : ℝ) * p ^ 4 * (1 - p) * (1 - p) ^ 2 * (p ^ 2 + (1 - p) ^ 2) := by
    rw [show (∑ v : Fin 10 → Bool, if pat v ∧ v 7 = false then twoFacedWordProb 1 p v else 0) =
        ∑ v : Fin 10 → Bool,
          if pat v then (if v 7 = false then twoFacedWordProb 1 p v else 0) else 0 from
      Finset.sum_congr rfl fun v _ ↦ by by_cases hp : pat v <;> cases h7 : v 7 <;> simp [hp]]
    rw [hsum_pat]; simp_rw [twoFacedWordProb_tenBitWord1]; simp [tenBitWord1]; ring
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hne : p ^ 2 + (1 - p) ^ 2 ≠ 0 := by positivity
  have hp_ne : p ≠ 0 := hp0.ne'
  have hq_ne : 1 - p ≠ 0 := hq0.ne'
  rw [hdenom, h2f, h2t, h7t, h7f]
  unfold singleErasurePosteriorZero singleErasurePosteriorError
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hp_ne, hq_ne, hne]

/-- Section 1.B case iii) (lines 168–175, eq. (6)): local Markov transition factor ratio for
order-$2$ two-faced process $T_2$ at the eighth position $x_8 = *$ given $x_6 = 1, x_7 = 0$ before
and $x_9 = 1, x_{10} = 0$ after. -/
theorem sec1B_memory2_posterior (p : ℝ) :
    (twoFacedStepProb p 2 ![true, false] true *
        twoFacedStepProb p 2 ![false, true] true *
        twoFacedStepProb p 2 ![true, true] false) /
      (twoFacedStepProb p 2 ![true, false] true *
          twoFacedStepProb p 2 ![false, true] true *
          twoFacedStepProb p 2 ![true, true] false +
        twoFacedStepProb p 2 ![true, false] false *
          twoFacedStepProb p 2 ![false, false] true *
          twoFacedStepProb p 2 ![false, true] false) =
      singleErasurePosteriorZero p 2 ∧
    (twoFacedStepProb p 2 ![true, false] false *
        twoFacedStepProb p 2 ![false, false] true *
        twoFacedStepProb p 2 ![false, true] false) /
      (twoFacedStepProb p 2 ![true, false] true *
          twoFacedStepProb p 2 ![false, true] true *
          twoFacedStepProb p 2 ![true, true] false +
        twoFacedStepProb p 2 ![true, false] false *
          twoFacedStepProb p 2 ![false, false] true *
          twoFacedStepProb p 2 ![false, true] false) =
      singleErasurePosteriorError p 2 := by
  simp [twoFacedStepProb, twoFacedMatrix, wordTail, singleErasurePosteriorZero,
    singleErasurePosteriorError]
  constructor <;> ring

/-- **Section 1.B case iii) full 10-bit Bayesian posterior** (lines 168–175, eq. (6)):
for the order-$2$ two-faced process $T_2(p)$ ($0 < p < 1$) and the full 10-bit received word
$00*0110*10$:
- At $x_8$ (`0`-indexed `7`), the Bayesian posterior error probability is indeed
  $(1 - p)^3 / (p^3 + (1 - p)^3)$.
- At $x_3$ (`0`-indexed `2`), because $x_4 x_5 = 01$ rather than $00$, the transition factor at
  $x_5 = 1$ cancels one factor of $p(1-p)$, giving exact posterior probability $p$ (and error
  probability $1 - p$), rather than $p^3 / (p^3 + (1 - p)^3)$. -/
theorem sec1B_memory2_tenBit_posterior {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let pat : (Fin 10 → Bool) → Prop := fun v ↦
      v 0 = false ∧ v 1 = false ∧ v 3 = false ∧ v 4 = true ∧
      v 5 = true ∧ v 6 = false ∧ v 8 = true ∧ v 9 = false
    let denom : ℝ := ∑ v : Fin 10 → Bool, if pat v then twoFacedWordProb 2 p v else 0
    (∑ v : Fin 10 → Bool, if pat v ∧ v 7 = true then twoFacedWordProb 2 p v else 0) / denom =
      singleErasurePosteriorZero p 2 ∧
    (∑ v : Fin 10 → Bool, if pat v ∧ v 7 = false then twoFacedWordProb 2 p v else 0) / denom =
      singleErasurePosteriorError p 2 ∧
    (∑ v : Fin 10 → Bool, if pat v ∧ v 2 = false then twoFacedWordProb 2 p v else 0) / denom = p ∧
    (∑ v : Fin 10 → Bool, if pat v ∧ v 2 = true then twoFacedWordProb 2 p v else 0) / denom =
      1 - p := by
  classical
  dsimp only
  let pat : (Fin 10 → Bool) → Prop := fun v ↦
    v 0 = false ∧ v 1 = false ∧ v 3 = false ∧ v 4 = true ∧
    v 5 = true ∧ v 6 = false ∧ v 8 = true ∧ v 9 = false
  have hsum_pat : ∀ (f : (Fin 10 → Bool) → ℝ),
      (∑ v : Fin 10 → Bool, if pat v then f v else 0) =
        f (tenBitWord2 false false) + f (tenBitWord2 false true) +
        f (tenBitWord2 true false) + f (tenBitWord2 true true) := by
    intro f
    rw [← Finset.sum_filter]
    have hbij :
        (∑ v ∈ Finset.univ.filter pat, f v) =
          ∑ x : Bool × Bool, f (tenBitWord2 x.1 x.2) := by
      refine (Finset.sum_bij (fun (x : Bool × Bool) _ ↦ tenBitWord2 x.1 x.2)
        ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro ⟨b3, b8⟩ _
        simp [pat, tenBitWord2]
      · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ heq
        have h2 := congrFun heq 2
        have h7 := congrFun heq 7
        simp only [tenBitWord2, Fin.isValue] at h2 h7
        exact Prod.ext h2 h7
      · intro v hv
        rw [Finset.mem_filter] at hv
        rcases hv.2 with ⟨h0, h1, h3, h4, h5, h6, h8, h9⟩
        refine ⟨(v 2, v 7), Finset.mem_univ _, ?_⟩
        ext i; fin_cases i <;> simp [tenBitWord2, h0, h1, h3, h4, h5, h6, h8, h9]
    rw [hbij, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    ring
  have hdenom :
      (∑ v : Fin 10 → Bool, if pat v then twoFacedWordProb 2 p v else 0) =
        (1 / 4 : ℝ) * p ^ 3 * (1 - p) * (p ^ 3 + (1 - p) ^ 3) := by
    rw [hsum_pat]; simp_rw [twoFacedWordProb_tenBitWord2]; simp; ring
  have h7t :
      (∑ v : Fin 10 → Bool, if pat v ∧ v 7 = true then twoFacedWordProb 2 p v else 0) =
        (1 / 4 : ℝ) * p ^ 3 * (1 - p) * p ^ 3 := by
    rw [show (∑ v : Fin 10 → Bool, if pat v ∧ v 7 = true then twoFacedWordProb 2 p v else 0) =
        ∑ v : Fin 10 → Bool,
          if pat v then (if v 7 = true then twoFacedWordProb 2 p v else 0) else 0 from
      Finset.sum_congr rfl fun v _ ↦ by by_cases hp : pat v <;> cases h7 : v 7 <;> simp [hp]]
    rw [hsum_pat]; simp_rw [twoFacedWordProb_tenBitWord2]; simp [tenBitWord2]; ring
  have h7f :
      (∑ v : Fin 10 → Bool, if pat v ∧ v 7 = false then twoFacedWordProb 2 p v else 0) =
        (1 / 4 : ℝ) * p ^ 3 * (1 - p) * (1 - p) ^ 3 := by
    rw [show (∑ v : Fin 10 → Bool, if pat v ∧ v 7 = false then twoFacedWordProb 2 p v else 0) =
        ∑ v : Fin 10 → Bool,
          if pat v then (if v 7 = false then twoFacedWordProb 2 p v else 0) else 0 from
      Finset.sum_congr rfl fun v _ ↦ by by_cases hp : pat v <;> cases h7 : v 7 <;> simp [hp]]
    rw [hsum_pat]; simp_rw [twoFacedWordProb_tenBitWord2]; simp [tenBitWord2]; ring
  have h2f :
      (∑ v : Fin 10 → Bool, if pat v ∧ v 2 = false then twoFacedWordProb 2 p v else 0) =
        (1 / 4 : ℝ) * p ^ 3 * (1 - p) * p * (p ^ 3 + (1 - p) ^ 3) := by
    rw [show (∑ v : Fin 10 → Bool, if pat v ∧ v 2 = false then twoFacedWordProb 2 p v else 0) =
        ∑ v : Fin 10 → Bool,
          if pat v then (if v 2 = false then twoFacedWordProb 2 p v else 0) else 0 from
      Finset.sum_congr rfl fun v _ ↦ by by_cases hp : pat v <;> cases h2 : v 2 <;> simp [hp]]
    rw [hsum_pat]; simp_rw [twoFacedWordProb_tenBitWord2]; simp [tenBitWord2]; ring
  have h2t :
      (∑ v : Fin 10 → Bool, if pat v ∧ v 2 = true then twoFacedWordProb 2 p v else 0) =
        (1 / 4 : ℝ) * p ^ 3 * (1 - p) * (1 - p) * (p ^ 3 + (1 - p) ^ 3) := by
    rw [show (∑ v : Fin 10 → Bool, if pat v ∧ v 2 = true then twoFacedWordProb 2 p v else 0) =
        ∑ v : Fin 10 → Bool,
          if pat v then (if v 2 = true then twoFacedWordProb 2 p v else 0) else 0 from
      Finset.sum_congr rfl fun v _ ↦ by by_cases hp : pat v <;> cases h2 : v 2 <;> simp [hp]]
    rw [hsum_pat]; simp_rw [twoFacedWordProb_tenBitWord2]; simp [tenBitWord2]; ring
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hne : p ^ 3 + (1 - p) ^ 3 ≠ 0 := by positivity
  have hp_ne : p ≠ 0 := hp0.ne'
  have hq_ne : 1 - p ≠ 0 := hq0.ne'
  rw [hdenom, h7t, h7f, h2f, h2t]
  unfold singleErasurePosteriorZero singleErasurePosteriorError
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hp_ne, hq_ne, hne]

/-- **Section 1.B (line 177)**: increasing the memory of the two-faced process from $0$ (Bernoulli)
to $1$ and $2$ strictly reduces `singleErasurePosteriorError` for every $p \in (1/2, 1)$:
$q^3 / (p^3 + q^3) < q^2 / (p^2 + q^2) < q$. -/
theorem singleErasurePosteriorError_strict_decreasing {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) :
    singleErasurePosteriorError p 2 < singleErasurePosteriorError p 1 ∧
    singleErasurePosteriorError p 1 < singleErasurePosteriorError p 0 := by
  set q : ℝ := 1 - p
  have hq_pos : 0 < q := sub_pos.mpr hp1
  have hp_pos : 0 < p := by linarith
  have hqp : q < p := by dsimp [q]; linarith
  have hd1 : 0 < p ^ 2 + q ^ 2 := by positivity
  have hd2 : 0 < p ^ 3 + q ^ 3 := by positivity
  have hd0 : 0 < p ^ 1 + q ^ 1 := by positivity
  constructor
  · unfold singleErasurePosteriorError
    change q ^ 3 / (p ^ 3 + q ^ 3) < q ^ 2 / (p ^ 2 + q ^ 2)
    rw [div_lt_div_iff₀ hd2 hd1]
    have hdiff : (p ^ 3 + q ^ 3) * q ^ 2 - q ^ 3 * (p ^ 2 + q ^ 2) = p ^ 2 * q ^ 2 * (p - q) := by
      ring
    linarith [mul_pos (mul_pos (sq_pos_of_pos hp_pos) (sq_pos_of_pos hq_pos)) (sub_pos.mpr hqp)]
  · unfold singleErasurePosteriorError
    change q ^ 2 / (p ^ 2 + q ^ 2) < q ^ 1 / (p ^ 1 + q ^ 1)
    rw [div_lt_div_iff₀ hd1 hd0]
    have hdiff : (p ^ 2 + q ^ 2) * q ^ 1 - q ^ 2 * (p ^ 1 + q ^ 1) = p * q * (p - q) := by
      ring
    linarith [mul_pos (mul_pos hp_pos hq_pos) (sub_pos.mpr hqp)]

/-- **Discrepancy for $x_3$ in Section 1.B eq. (6)** (lines 172–174): for every $p \in (1/2, 1)$,
the true Bayesian posterior error probability $1 - p$ of $x_3$ in `00*0110*10` strictly exceeds the
printed formula $(1 - p)^3 / (p^3 + (1 - p)^3)$. -/
theorem sec1B_memory2_x3_discrepancy {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) :
    singleErasurePosteriorError p 2 < 1 - p := by
  have h := singleErasurePosteriorError_strict_decreasing hp_half hp1
  have h0 : singleErasurePosteriorError p 0 = 1 - p := singleErasurePosteriorError_zero p
  linarith

/-- **Discrepancy in printed Section 2.A entropy rate formula** (line 203): the printed expression
$p \log_2 p + (1 - p) \log_2(1 - p)$ is strictly negative for all $p \in (0, 1)$ (equaling $-1$ at
$p = 1/2$), missing the leading minus sign of `InformationTheory.binEntropy2 p`. -/
theorem sec2A_printed_entropy_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p) < 0 ∧
    (1 / 2 : ℝ) * Real.logb 2 (1 / 2) + (1 - 1 / 2 : ℝ) * Real.logb 2 (1 - 1 / 2) = -1 ∧
    -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p)) = InformationTheory.binEntropy2 p := by
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : 1 - p < 1 := by linarith
  have hlp : Real.logb 2 p < 0 := Real.logb_neg (by norm_num) hp0 hp1
  have hlq : Real.logb 2 (1 - p) < 0 := Real.logb_neg (by norm_num) hq0 hq1
  have hneg : p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p) < 0 :=
    add_neg (mul_neg_of_pos_of_neg hp0 hlp) (mul_neg_of_pos_of_neg hq0 hlq)
  have hhalf : (1 / 2 : ℝ) * Real.logb 2 (1 / 2) +
      (1 - 1 / 2 : ℝ) * Real.logb 2 (1 - 1 / 2) = -1 := by
    have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    norm_num [hlog]
  have hent : -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p)) =
      InformationTheory.binEntropy2 p := by
    rw [InformationTheory.binEntropy2_eq_logb]
    ring
  exact ⟨hneg, hhalf, hent⟩

end Papers.arxiv_2601_06447
