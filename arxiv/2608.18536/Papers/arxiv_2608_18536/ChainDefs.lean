module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2608_18536.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity

/-!
# Binary String Markov Chain $Q_0$, Combinatorial Sums, and Remark 3.1

This module develops binary strings and their Hamming weights, the concrete CNOT two-bit kernel,
ordered perfect matchings, the string Markov chain $Q_0$ (Algorithm 1),
and its bit-swap and symmetrization invariance (Remark 3.1) from
Section 3 of Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good Stabilizer Codes
from Shallow Clifford Circuits with Random Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.bitStringWeight`,
  `Papers.arxiv_2608_18536.card_filter_bitStringWeight_eq`,
  `Papers.arxiv_2608_18536.sum_three_pow_bitStringWeight`,
  `Papers.arxiv_2608_18536.sum_nonzero_three_pow_bitStringWeight`,
  `Papers.arxiv_2608_18536.sum_Icc_three_pow_mul_choose`: Hamming weight of binary strings and
  combinatorial sums.
* `Papers.arxiv_2608_18536.cnotTwirlTwoBitKernel`,
  `Papers.arxiv_2608_18536.isReversibleTwoBitKernel_cnotTwirlTwoBitKernel`: concrete CNOT-twirl
  two-bit kernel.
* `Papers.arxiv_2608_18536.stringChainCondProb`,
  `Papers.arxiv_2608_18536.stringChainKernel`,
  `Papers.arxiv_2608_18536.swapTwoBitKernel`,
  `Papers.arxiv_2608_18536.symmetrizeTwoBitKernel`,
  `Papers.arxiv_2608_18536.stringChainKernel_swapTwoBitKernel`,
  `Papers.arxiv_2608_18536.stringChainKernel_symmetrizeTwoBitKernel`: string Markov chain $Q_0$
  and Remark 3.1 invariance.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 3 (`\label{sec:markov-chain}`, lines 593–631): `bitStringWeight`,
    `cnotTwirlTwoBitKernel`, Algorithm 1 (`\label{permutation_M}`, `stringChainKernel`),
    Remark 3.1 (`\label{rmk:symmetrize}`, `swapTwoBitKernel`, `symmetrizeTwoBitKernel`,
    `stringChainKernel_swapTwoBitKernel`, `stringChainKernel_symmetrizeTwoBitKernel`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2608_18536

/-! ### 1. Binary Strings, Hamming Weight, and CNOT Two-Bit Kernel -/

/-- Hamming weight $w(y) = |\{i \in [n] : y_i = \mathrm{true}\}|$ of a binary string
$y \in \{0, 1\}^n$. -/
def bitStringWeight {n : ℕ} (y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ y i = true)).card

/-- Unfolding lemma for `bitStringWeight`. -/
lemma bitStringWeight_def {n : ℕ} (y : Fin n → Bool) :
    bitStringWeight y = (Finset.univ.filter (fun i : Fin n ↦ y i = true)).card := rfl

/-- The all-false binary string has Hamming weight $0$. -/
@[simp, grind =]
lemma bitStringWeight_zero (n : ℕ) : bitStringWeight (fun _ : Fin n ↦ false) = 0 := by
  simp [bitStringWeight_def]

/-- The all-true binary string of length $n$ has Hamming weight $n$. -/
@[simp, grind =]
lemma bitStringWeight_allTrue (n : ℕ) : bitStringWeight (fun _ : Fin n ↦ true) = n := by
  simp [bitStringWeight_def]

/-- The Hamming weight of an $n$-bit string is at most $n$. -/
lemma bitStringWeight_le {n : ℕ} (y : Fin n → Bool) : bitStringWeight y ≤ n := by
  rw [bitStringWeight_def]; exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- An $n$-bit string has Hamming weight $0$ if and only if it is the all-false string. -/
@[simp, grind =]
lemma bitStringWeight_eq_zero_iff {n : ℕ} (y : Fin n → Bool) :
    bitStringWeight y = 0 ↔ y = fun _ ↦ false := by
  rw [bitStringWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp [funext_iff]

/-- An $n$-bit string has Hamming weight at least $1$ if and only if it is non-zero. -/
lemma one_le_bitStringWeight_iff {n : ℕ} (y : Fin n → Bool) :
    1 ≤ bitStringWeight y ↔ y ≠ fun _ ↦ false := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, bitStringWeight_eq_zero_iff]

/-- Expression of `bitStringWeight` as a sum of $0/1$ indicators over $\mathrm{Fin}\,n$. -/
lemma bitStringWeight_eq_sum_ite {n : ℕ} (y : Fin n → Bool) :
    bitStringWeight y = ∑ i : Fin n, if y i = true then 1 else 0 := by
  rw [bitStringWeight_def, Finset.card_filter]

/-- Permuting the coordinates of a binary string preserves its Hamming weight. -/
@[simp, grind =]
lemma bitStringWeight_comp_perm {n : ℕ} (y : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    bitStringWeight (y ∘ σ) = bitStringWeight y := by
  rw [bitStringWeight_eq_sum_ite, bitStringWeight_eq_sum_ite]
  exact Equiv.sum_comp σ (fun i ↦ if y i = true then 1 else 0)

/-- The number of binary strings of length $n$ and Hamming weight $w$ is $\binom{n}{w}$. -/
@[simp]
lemma card_filter_bitStringWeight_eq (n w : ℕ) :
    (Finset.univ.filter (fun y : Fin n → Bool ↦ bitStringWeight y = w)).card = n.choose w := by
  have hpow : ((Finset.univ : Finset (Fin n)).powersetCard w).card = n.choose w := by simp
  rw [← hpow]
  refine Finset.card_bij (fun y _ ↦ Finset.univ.filter (fun i : Fin n ↦ y i = true)) ?_ ?_ ?_
  · exact fun y hy ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩
  · intro y₁ _ y₂ _ h; ext i
    have hi := Finset.ext_iff.mp h i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Bool.eq_iff_iff.mpr hi
  · intro s hs; rw [Finset.mem_powersetCard] at hs
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ decide (i ∈ s) = true) = s := by ext i; simp
    exact ⟨fun i ↦ decide (i ∈ s),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [bitStringWeight_def, hfilt, hs.2]⟩, hfilt⟩

/-- Binomial identity $\sum_{w=1}^n 3^w \binom{n}{w} = 4^n - 1$. -/
lemma sum_Icc_three_pow_mul_choose (n : ℕ) :
    ∑ w ∈ Finset.Icc 1 n, (3 : ℝ) ^ w * (n.choose w : ℝ) = (4 : ℝ) ^ n - 1 := by
  have hpow : (4 : ℝ) ^ n = ∑ w ∈ Finset.range (n + 1), (3 : ℝ) ^ w * (n.choose w : ℝ) := by
    have h := add_pow (3 : ℝ) 1 n; simp only [one_pow, mul_one] at h
    rwa [show (3 : ℝ) + 1 = 4 by norm_num] at h
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext w; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hpow, hrange, Finset.sum_insert (by simp)]; simp

/-- Weighted sum over all binary strings $\sum_{y \in \{0, 1\}^n} 3^{w(y)} = 4^n$. -/
lemma sum_three_pow_bitStringWeight (n : ℕ) :
    ∑ y : Fin n → Bool, (3 : ℝ) ^ bitStringWeight y = (4 : ℝ) ^ n := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n → Bool))) (t := Finset.range (n + 1))
    (g := bitStringWeight)
    (fun y _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (bitStringWeight_le y)))]
  have hsum :
      (∑ w ∈ Finset.range (n + 1),
        ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ bitStringWeight y = w),
          (3 : ℝ) ^ bitStringWeight y) =
      ∑ w ∈ Finset.range (n + 1), (3 : ℝ) ^ w * 1 ^ (n - w) * (n.choose w : ℝ) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    calc
      (∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ bitStringWeight y = w),
          (3 : ℝ) ^ bitStringWeight y)
          = ∑ _y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ bitStringWeight y = w),
              (3 : ℝ) ^ w :=
            Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]
      _ = (3 : ℝ) ^ w * 1 ^ (n - w) * (n.choose w : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_filter_bitStringWeight_eq, one_pow,
              mul_one, mul_comm]
  rw [hsum, ← add_pow]; norm_num

/-- Weighted sum over all non-zero binary strings
$\sum_{y \in \{0, 1\}^n \setminus \{0^n\}} 3^{w(y)} = 4^n - 1$. -/
lemma sum_nonzero_three_pow_bitStringWeight (n : ℕ) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ y ≠ fun _ ↦ false),
      (3 : ℝ) ^ bitStringWeight y = (4 : ℝ) ^ n - 1 := by
  have herase : Finset.univ.filter (fun y : Fin n → Bool ↦ y ≠ fun _ ↦ false) =
      Finset.univ.erase (fun _ : Fin n ↦ false) := by ext y; simp [and_comm]
  have h := Finset.add_sum_erase (Finset.univ : Finset (Fin n → Bool))
    (fun y : Fin n → Bool ↦ (3 : ℝ) ^ bitStringWeight y)
    (Finset.mem_univ (fun _ : Fin n ↦ false))
  rw [sum_three_pow_bitStringWeight, bitStringWeight_zero, pow_zero] at h
  rw [herase]; linarith

/-- Concrete reversible two-bit transition kernel corresponding to the CNOT Pauli-twirl kernel. -/
noncomputable def cnotTwirlTwoBitKernel (p q : Bool × Bool) : ℝ :=
  match p, q with
  | (false, false), (false, false) => 1
  | (false, false), _ => 0
  | _, (false, false) => 0
  | (true, true), (true, true) => 5 / 9
  | (true, true), _ => 2 / 9
  | _, (true, true) => 2 / 3
  | _, _ => 1 / 6

/-- The CNOT Pauli-twirl two-bit transition kernel satisfies `IsReversibleTwoBitKernel`. -/
lemma isReversibleTwoBitKernel_cnotTwirlTwoBitKernel :
    IsReversibleTwoBitKernel cnotTwirlTwoBitKernel where
  nonneg p q := by
    rcases p with ⟨_ | _, _ | _⟩ <;> rcases q with ⟨_ | _, _ | _⟩ <;>
      norm_num [cnotTwirlTwoBitKernel]
  row_sum p := by
    rw [Fintype.sum_prod_type]
    rcases p with ⟨_ | _, _ | _⟩ <;> norm_num [Fintype.sum_bool, cnotTwirlTwoBitKernel]
  zero_to_zero := rfl
  nonzero_to_zero p hp := by rcases p with ⟨_ | _, _ | _⟩ <;> [contradiction; rfl; rfl; rfl]
  detailed_balance p q hp hq := by
    rcases p with ⟨_ | _, _ | _⟩ <;> rcases q with ⟨_ | _, _ | _⟩
    all_goals try contradiction
    all_goals norm_num [cnotTwirlTwoBitKernel]
  p11_pos := by norm_num [cnotTwirlTwoBitKernel]
  p11_lt_one := by norm_num [cnotTwirlTwoBitKernel]

/-! ### 2. Ordered Matchings, String Chain $Q_0$, and Remark 3.1 -/

/-- First index $2k$ of the $k$-th matched pair in $\mathrm{Fin}\,n$ for $k < n / 2$. -/
def pairFirstIdx {n : ℕ} (k : Fin (n / 2)) : Fin n := ⟨2 * k.1, by omega⟩

/-- Second index $2k + 1$ of the $k$-th matched pair in $\mathrm{Fin}\,n$ for $k < n / 2$. -/
def pairSecondIdx {n : ℕ} (k : Fin (n / 2)) : Fin n := ⟨2 * k.1 + 1, by omega⟩

/-- Underlying natural number value of `pairFirstIdx`. -/
@[simp, grind =] lemma pairFirstIdx_val {n : ℕ} (k : Fin (n / 2)) :
    (pairFirstIdx k).1 = 2 * k.1 := rfl
/-- Underlying natural number value of `pairSecondIdx`. -/
@[simp, grind =] lemma pairSecondIdx_val {n : ℕ} (k : Fin (n / 2)) :
    (pairSecondIdx k).1 = 2 * k.1 + 1 := rfl

/-- The first and second indices of any matched pair are distinct. -/
lemma pairFirstIdx_ne_pairSecondIdx {n : ℕ} (k : Fin (n / 2)) :
    pairFirstIdx k ≠ pairSecondIdx k := by
  intro h; have hv := congrArg Fin.val h; dsimp [pairFirstIdx, pairSecondIdx] at hv; omega

/-- For even $n$, $\mathrm{Fin}(n / 2) \times \mathrm{Bool}$ is equivalent to $\mathrm{Fin}\,n$ via
$(k, \mathrm{false}) \mapsto 2k$ and $(k, \mathrm{true}) \mapsto 2k + 1$. -/
def pairSlotEquiv {n : ℕ} (hn : Even n) : Fin (n / 2) × Bool ≃ Fin n where
  toFun kb := if kb.2 then pairSecondIdx kb.1 else pairFirstIdx kb.1
  invFun i := (⟨i.1 / 2, by obtain ⟨m, hm⟩ := hn; omega⟩, decide (i.1 % 2 = 1))
  left_inv := by
    rintro ⟨⟨k, hk⟩, _ | _⟩
    · refine Prod.ext (Fin.ext (by dsimp [pairFirstIdx]; omega)) ?_
      change decide (2 * k % 2 = 1) = false; rw [decide_eq_false_iff_not]; omega
    · refine Prod.ext (Fin.ext (by dsimp [pairSecondIdx]; omega)) ?_
      change decide ((2 * k + 1) % 2 = 1) = true; rw [decide_eq_true_iff]; omega
  right_inv := by
    intro ⟨i, hi⟩; by_cases h : i % 2 = 1 <;> simp [h, Fin.ext_iff] <;> omega

/-- Equivalence between $n$-bit strings and families of $n / 2$ two-bit pairs induced by
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$ for even $n$. -/
def stringToPairsEquiv {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n)) :
    (Fin n → Bool) ≃ (Fin (n / 2) → Bool × Bool) :=
  (Equiv.arrowCongr ((pairSlotEquiv hn).trans σ).symm (Equiv.refl Bool)).trans
    ((Equiv.curry (Fin (n / 2)) Bool Bool).trans
      (Equiv.arrowCongr (Equiv.refl (Fin (n / 2)))
        { toFun := fun f ↦ (f false, f true)
          invFun := fun p b ↦ if b then p.2 else p.1
          left_inv := fun f ↦ by ext (_ | _) <;> rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }))

/-- Evaluation of `stringToPairsEquiv` at the $k$-th matched pair. -/
@[simp, grind =]
lemma stringToPairsEquiv_apply {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    (z : Fin n → Bool) (k : Fin (n / 2)) :
    stringToPairsEquiv hn σ z k = (z (σ (pairFirstIdx k)), z (σ (pairSecondIdx k))) := rfl

/-- Summing a function over the $n / 2$ matched pairs induced by $\sigma$ equals its sum over
$\mathrm{Fin}\,n$. -/
lemma sum_pairFirstIdx_add_pairSecondIdx {n : ℕ} (hn : Even n) {M : Type*}
    [AddCommMonoid M] (σ : Equiv.Perm (Fin n)) (f : Fin n → M) :
    (∑ k : Fin (n / 2), (f (σ (pairFirstIdx k)) + f (σ (pairSecondIdx k)))) = ∑ i : Fin n, f i := by
  have h1 : (∑ k : Fin (n / 2), (f (σ (pairFirstIdx k)) + f (σ (pairSecondIdx k)))) =
      ∑ kb : Fin (n / 2) × Bool, f (σ ((pairSlotEquiv hn) kb)) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [pairSlotEquiv, add_comm]
  rw [h1, Equiv.sum_comp (pairSlotEquiv hn) (fun i ↦ f (σ i)), Equiv.sum_comp σ f]

/-- The sum of the two-bit weights across the $n / 2$ matched pairs equals the Hamming weight of
$y$. -/
lemma sum_twoBitWeight_pairs {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    (y : Fin n → Bool) :
    (∑ k : Fin (n / 2), twoBitWeight (y (σ (pairFirstIdx k)), y (σ (pairSecondIdx k)))) =
      bitStringWeight y := by
  simp only [twoBitWeight_def]
  rw [sum_pairFirstIdx_add_pairSecondIdx hn σ (fun i ↦ if y i then 1 else 0),
    bitStringWeight_eq_sum_ite]

/-- Conditional transition probability $\Pr[Y = z \mid \mathcal{O} = \sigma]$ from $y$ to $z$
under a fixed ordered matching $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
def stringChainCondProb {n : ℕ} (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (σ : Equiv.Perm (Fin n)) (y z : Fin n → Bool) : ℝ :=
  ∏ k : Fin (n / 2),
    K (y (σ (pairFirstIdx k)), y (σ (pairSecondIdx k)))
      (z (σ (pairFirstIdx k)), z (σ (pairSecondIdx k)))

/-- Unfolding lemma for `stringChainCondProb`. -/
lemma stringChainCondProb_def {n : ℕ} (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (σ : Equiv.Perm (Fin n)) (y z : Fin n → Bool) :
    stringChainCondProb K σ y z =
      ∏ k : Fin (n / 2),
        K (y (σ (pairFirstIdx k)), y (σ (pairSecondIdx k)))
          (z (σ (pairFirstIdx k)), z (σ (pairSecondIdx k))) := rfl

/-- One-step transition kernel $Q_0(y, z)$ of the string Markov chain (Algorithm 1). -/
noncomputable def stringChainKernel {n : ℕ} (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (y z : Fin n → Bool) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), stringChainCondProb K σ y z) / (n.factorial : ℝ)

/-- Unfolding lemma for `stringChainKernel`. -/
lemma stringChainKernel_def {n : ℕ} (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (y z : Fin n → Bool) :
    stringChainKernel K y z =
      (∑ σ : Equiv.Perm (Fin n), stringChainCondProb K σ y z) / (n.factorial : ℝ) := rfl

/-- Bit-swapped two-bit kernel $\tilde{K}(p, q) = K(\mathrm{swap}(p), \mathrm{swap}(q))$
(Remark 3.1). -/
def swapTwoBitKernel (K : (Bool × Bool) → (Bool × Bool) → ℝ) (p q : Bool × Bool) : ℝ :=
  K (p.2, p.1) (q.2, q.1)

/-- Unfolding lemma for `swapTwoBitKernel`. -/
lemma swapTwoBitKernel_def (K : (Bool × Bool) → (Bool × Bool) → ℝ) (p q : Bool × Bool) :
    swapTwoBitKernel K p q = K (p.2, p.1) (q.2, q.1) := rfl

/-- Symmetrized two-bit kernel $\frac{1}{2}(K + \tilde{K})$ (Remark 3.1). -/
noncomputable def symmetrizeTwoBitKernel (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (p q : Bool × Bool) : ℝ :=
  (K p q + swapTwoBitKernel K p q) / 2

/-- Unfolding lemma for `symmetrizeTwoBitKernel`. -/
lemma symmetrizeTwoBitKernel_def (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (p q : Bool × Bool) :
    symmetrizeTwoBitKernel K p q = (K p q + swapTwoBitKernel K p q) / 2 := rfl

/-- The symmetrization of a reversible two-bit transition kernel is again reversible. -/
lemma IsReversibleTwoBitKernel.symmetrize {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) :
    IsReversibleTwoBitKernel (symmetrizeTwoBitKernel K) where
  nonneg p q := by
    rw [symmetrizeTwoBitKernel_def, swapTwoBitKernel_def]
    linarith [hK.nonneg p q, hK.nonneg (p.2, p.1) (q.2, q.1)]
  row_sum p := by
    have h1 := hK.row_sum p; have h2 := hK.row_sum (p.2, p.1)
    rw [Fintype.sum_prod_type] at h1 h2 ⊢
    simp only [Fintype.sum_bool, symmetrizeTwoBitKernel_def, swapTwoBitKernel_def] at h1 h2 ⊢
    linarith
  zero_to_zero := by simp [symmetrizeTwoBitKernel_def, swapTwoBitKernel_def, hK.zero_to_zero]
  nonzero_to_zero p hp := by
    have hp' : (p.2, p.1) ≠ (false, false) := by rcases p with ⟨_ | _, _ | _⟩ <;> simp at hp ⊢
    simp [symmetrizeTwoBitKernel_def, swapTwoBitKernel_def,
      hK.nonzero_to_zero p hp, hK.nonzero_to_zero (p.2, p.1) hp']
  detailed_balance p q hp hq := by
    have hp' : (p.2, p.1) ≠ (false, false) := by rcases p with ⟨_ | _, _ | _⟩ <;> simp at hp ⊢
    have hq' : (q.2, q.1) ≠ (false, false) := by rcases q with ⟨_ | _, _ | _⟩ <;> simp at hq ⊢
    have hdb1 := hK.detailed_balance p q hp hq
    have hdb2 := hK.detailed_balance (p.2, p.1) (q.2, q.1) hp' hq'
    have hsp : twoBitStatDist (p.2, p.1) = twoBitStatDist p := by
      rcases p with ⟨_ | _, _ | _⟩ <;> rfl
    have hsq : twoBitStatDist (q.2, q.1) = twoBitStatDist q := by
      rcases q with ⟨_ | _, _ | _⟩ <;> rfl
    rw [hsp, hsq] at hdb2
    simp only [symmetrizeTwoBitKernel_def, swapTwoBitKernel_def]; linarith
  p11_pos := by simp [symmetrizeTwoBitKernel_def, swapTwoBitKernel_def, hK.p11_pos]
  p11_lt_one := by simp [symmetrizeTwoBitKernel_def, swapTwoBitKernel_def, hK.p11_lt_one]

/-- Selective pair-flipping map on $\mathrm{Fin}\,n$: for each $k < n / 2$ with $k \notin s$,
swaps $2k$ and $2k + 1$; leaves all other indices fixed. -/
def pairSelectFlipFun {n : ℕ} (s : Finset (Fin (n / 2))) (i : Fin n) : Fin n :=
  if h : i.1 / 2 < n / 2 ∧ i.1 / 2 ∉ s.image Fin.val then
    ⟨2 * (i.1 / 2) + (1 - i.1 % 2), by omega⟩
  else i

/-- `pairSelectFlipFun` is an involution on $\mathrm{Fin}\,n$. -/
lemma pairSelectFlipFun_invol {n : ℕ} (s : Finset (Fin (n / 2))) (i : Fin n) :
    pairSelectFlipFun s (pairSelectFlipFun s i) = i := by
  rcases i with ⟨i, hi⟩; dsimp only [pairSelectFlipFun]; split_ifs with h₁ h₂
  · ext; dsimp; omega
  · exfalso; apply h₂; rwa [show (2 * (i / 2) + (1 - i % 2)) / 2 = i / 2 by omega]
  · rfl

/-- Selective pair-flipping involution on $\mathrm{Fin}\,n$. -/
def pairSelectFlipPerm {n : ℕ} (s : Finset (Fin (n / 2))) : Equiv.Perm (Fin n) where
  toFun := pairSelectFlipFun s
  invFun := pairSelectFlipFun s
  left_inv := pairSelectFlipFun_invol s
  right_inv := pairSelectFlipFun_invol s

private lemma pairSelectFlipPerm_pairFirstIdx_of_mem {n : ℕ} {s : Finset (Fin (n / 2))}
    {k : Fin (n / 2)} (hk : k ∈ s) : pairSelectFlipPerm s (pairFirstIdx k) = pairFirstIdx k := by
  change pairSelectFlipFun s (pairFirstIdx k) = pairFirstIdx k
  dsimp only [pairSelectFlipFun, pairFirstIdx]; split_ifs with h
  · exfalso; apply h.2; rw [show 2 * k.1 / 2 = k.1 by omega]
    exact Finset.mem_image_of_mem Fin.val hk
  · rfl

private lemma pairSelectFlipPerm_pairSecondIdx_of_mem {n : ℕ} {s : Finset (Fin (n / 2))}
    {k : Fin (n / 2)} (hk : k ∈ s) : pairSelectFlipPerm s (pairSecondIdx k) = pairSecondIdx k := by
  change pairSelectFlipFun s (pairSecondIdx k) = pairSecondIdx k
  dsimp only [pairSelectFlipFun, pairSecondIdx]; split_ifs with h
  · exfalso; apply h.2; rw [show (2 * k.1 + 1) / 2 = k.1 by omega]
    exact Finset.mem_image_of_mem Fin.val hk
  · rfl

private lemma pairSelectFlipPerm_pairFirstIdx_of_notMem {n : ℕ} {s : Finset (Fin (n / 2))}
    {k : Fin (n / 2)} (hk : k ∉ s) : pairSelectFlipPerm s (pairFirstIdx k) = pairSecondIdx k := by
  change pairSelectFlipFun s (pairFirstIdx k) = pairSecondIdx k
  dsimp only [pairSelectFlipFun, pairFirstIdx, pairSecondIdx]; split_ifs with h
  · ext; dsimp; omega
  · exfalso; apply h; rw [show 2 * k.1 / 2 = k.1 by omega]
    refine ⟨k.2, ?_⟩; simp only [Finset.mem_image, not_exists, not_and]
    exact fun m hm heq ↦ hk (Fin.ext heq ▸ hm)

private lemma pairSelectFlipPerm_pairSecondIdx_of_notMem {n : ℕ} {s : Finset (Fin (n / 2))}
    {k : Fin (n / 2)} (hk : k ∉ s) : pairSelectFlipPerm s (pairSecondIdx k) = pairFirstIdx k := by
  change pairSelectFlipFun s (pairSecondIdx k) = pairFirstIdx k
  dsimp only [pairSelectFlipFun, pairFirstIdx, pairSecondIdx]; split_ifs with h
  · ext; dsimp; omega
  · exfalso; apply h; rw [show (2 * k.1 + 1) / 2 = k.1 by omega]
    refine ⟨k.2, ?_⟩; simp only [Finset.mem_image, not_exists, not_and]
    exact fun m hm heq ↦ hk (Fin.ext heq ▸ hm)

/-- **Remark 3.1 (Bit-swap invariance)**: switching the $01$ and $10$
rows and columns of $K$ leaves the string chain transition kernel $Q_0$ unchanged. -/
@[simp, grind =]
theorem stringChainKernel_swapTwoBitKernel {n : ℕ} (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (y z : Fin n → Bool) :
    stringChainKernel (swapTwoBitKernel K) y z = stringChainKernel K y z := by
  rw [stringChainKernel_def, stringChainKernel_def]; congr 1
  have hcond : ∀ σ : Equiv.Perm (Fin n),
      stringChainCondProb (swapTwoBitKernel K) σ y z =
        stringChainCondProb K (σ * pairSelectFlipPerm ∅) y z := fun σ ↦ by
    rw [stringChainCondProb_def, stringChainCondProb_def]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : k ∉ (∅ : Finset (Fin (n / 2))) := Finset.notMem_empty k
    simp [Equiv.Perm.mul_apply, swapTwoBitKernel_def,
      pairSelectFlipPerm_pairFirstIdx_of_notMem hk,
      pairSelectFlipPerm_pairSecondIdx_of_notMem hk]
  simp_rw [hcond]
  exact Equiv.sum_comp (Equiv.mulRight (pairSelectFlipPerm ∅))
    (fun σ ↦ stringChainCondProb K σ y z)

/-- **Remark 3.1 (Symmetrization invariance)**: replacing $K$ by its
symmetrization $\frac{1}{2}(K + \tilde{K})$ leaves $Q_0$ unchanged. -/
@[simp, grind =]
theorem stringChainKernel_symmetrizeTwoBitKernel {n : ℕ}
    (K : (Bool × Bool) → (Bool × Bool) → ℝ) (y z : Fin n → Bool) :
    stringChainKernel (symmetrizeTwoBitKernel K) y z = stringChainKernel K y z := by
  rw [stringChainKernel_def, stringChainKernel_def]; congr 1
  have hcond : ∀ σ : Equiv.Perm (Fin n),
      stringChainCondProb (symmetrizeTwoBitKernel K) σ y z =
        (∑ s ∈ (Finset.univ : Finset (Fin (n / 2))).powerset,
          stringChainCondProb K (σ * pairSelectFlipPerm s) y z) * ((2 : ℝ) ^ (n / 2))⁻¹ := by
    intro σ; rw [stringChainCondProb_def]
    simp only [symmetrizeTwoBitKernel_def, div_eq_mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      inv_pow, Finset.prod_add]; congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [stringChainCondProb_def, ← Finset.prod_sdiff (Finset.subset_univ s),
      mul_comm (∏ k ∈ Finset.univ \ s, _)]; congr 1
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp [Equiv.Perm.mul_apply, pairSelectFlipPerm_pairFirstIdx_of_mem hk,
        pairSelectFlipPerm_pairSecondIdx_of_mem hk]
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk' : k ∉ s := (Finset.mem_sdiff.mp hk).2
      simp [Equiv.Perm.mul_apply, swapTwoBitKernel_def,
        pairSelectFlipPerm_pairFirstIdx_of_notMem hk',
        pairSelectFlipPerm_pairSecondIdx_of_notMem hk']
  simp_rw [hcond]; rw [← Finset.sum_mul, Finset.sum_comm]
  have hinner :
      (∑ s ∈ (Finset.univ : Finset (Fin (n / 2))).powerset,
        ∑ σ : Equiv.Perm (Fin n), stringChainCondProb K (σ * pairSelectFlipPerm s) y z) =
      ∑ _s ∈ (Finset.univ : Finset (Fin (n / 2))).powerset,
        ∑ σ : Equiv.Perm (Fin n), stringChainCondProb K σ y z :=
    Finset.sum_congr rfl fun s _ ↦ Equiv.sum_comp (Equiv.mulRight (pairSelectFlipPerm s))
      (fun σ ↦ stringChainCondProb K σ y z)
  rw [hinner, Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; push_cast
  rw [mul_comm ((2 : ℝ) ^ (n / 2)), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-- The string chain transition kernel $Q_0$ is invariant under simultaneous coordinate
permutations. -/
@[simp, grind =]
lemma stringChainKernel_comp_perm {n : ℕ} (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (τ : Equiv.Perm (Fin n)) (y z : Fin n → Bool) :
    stringChainKernel K (y ∘ τ) (z ∘ τ) = stringChainKernel K y z := by
  rw [stringChainKernel_def, stringChainKernel_def]; congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ ↦ stringChainCondProb K σ y z)

end Papers.arxiv_2608_18536
