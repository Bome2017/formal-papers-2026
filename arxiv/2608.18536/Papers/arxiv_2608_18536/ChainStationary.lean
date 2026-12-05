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

public import PaperLib.Probability.MarkovChain.TimeReversal
public import Papers.arxiv_2608_18536.ChainLumpability
public import TauCeti.Probability.MarkovChain.Period

import Mathlib.Tactic.Positivity
import TauCeti.Probability.Kernel.Invariance

/-!
# Lemma 3.2: Stationarity, Detailed Balance, Irreducibility, Aperiodicity, and Time Reversal

This module formalizes Lemma 3.2 (`\label{lem:stationary}`, lines 646–690) of Emile Anand, Elia
Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good Stabilizer Codes from Shallow Clifford
Circuits with Random Matchings* (`arXiv:2608.18536v1`):

1. Detailed balance and stationary distributions $\pi_0(y) = 3^{w(y)} / (4^n - 1)$ and
   $\pi(w) = 3^w \binom{n}{w} / (4^n - 1)$ for $Q_0$, $Q_0^t$, $P$, and $P^t$.
2. Irreducibility (`ProbabilityTheory.Kernel.IsIrreducible`) and aperiodicity
   (`ProbabilityTheory.Kernel.IsAperiodic`, period $1$ and eventually positive transitions) of
   $Q_0$ on $\{0, 1\}^n \setminus \{0^n\}$ and of $P$ on $\{1, \dots, n\}$.
3. `ProbabilityTheory.Kernel.IsReversible` and `Kernel.tfae_isReversible_revPrefix` trajectory
   reversal duality for `stringChainMarkovKernel` and `weightChainMarkovKernel`.

## Main declarations

* `Papers.arxiv_2608_18536.stringStatDist`, `Papers.arxiv_2608_18536.weightStatDist`,
  `Papers.arxiv_2608_18536.stringStatDistPMF`, `Papers.arxiv_2608_18536.weightStatDistPMF`.
* `Papers.arxiv_2608_18536.stringStatDist_mul_stringChainKernel_comm`,
  `Papers.arxiv_2608_18536.stringStatDist_mul_stringChainStepProb_comm`,
  `Papers.arxiv_2608_18536.sum_stringStatDist_mul_stringChainStepProb`: detailed balance and
  stationarity for $Q_0$.
* `Papers.arxiv_2608_18536.weightStatDist_mul_weightChainKernel_comm`,
  `Papers.arxiv_2608_18536.weightStatDist_mul_weightChainStepProb_comm`,
  `Papers.arxiv_2608_18536.sum_weightStatDist_mul_weightChainStepProb`: detailed balance and
  stationarity for $P$.
* `Papers.arxiv_2608_18536.exists_stringChainStepProb_pos`,
  `Papers.arxiv_2608_18536.exists_weightChainStepProb_pos`,
  `Papers.arxiv_2608_18536.isIrreducible_nonzeroStringChainMarkovKernel`,
  `Papers.arxiv_2608_18536.isAperiodic_nonzeroStringChainMarkovKernel`,
  `Papers.arxiv_2608_18536.isIrreducible_nonzeroWeightChainMarkovKernel`,
  `Papers.arxiv_2608_18536.isAperiodic_nonzeroWeightChainMarkovKernel`: irreducibility and
  aperiodicity of $Q_0$ and $P$ on nonzero states.
* `Papers.arxiv_2608_18536.isReversible_stringChainMarkovKernel`,
  `Papers.arxiv_2608_18536.isReversible_weightChainMarkovKernel`,
  `Papers.arxiv_2608_18536.weightChainStatPathLaw_map_revPrefix`: measure-theoretic
  reversibility and backward trajectory invariance.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 3, Lemma 3.2 (`\label{lem:stationary}`, lines 646–690).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. Zero-State Isolation and Unnormalized Detailed Balance -/

/-- The all-zero string transitions to itself with probability $1$ under $Q_0$. -/
lemma stringChainKernel_zero_zero {n : ℕ} {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) :
    stringChainKernel K (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) = 1 := by
  rw [stringChainKernel_def]
  have hcond : ∀ σ : Equiv.Perm (Fin n),
      stringChainCondProb K σ (fun _ ↦ false) (fun _ ↦ false) = 1 := fun σ ↦ by
    rw [stringChainCondProb_def]
    exact Finset.prod_eq_one fun _ _ ↦ hK.zero_to_zero
  simp_rw [hcond]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_one, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- No non-zero string can transition to the all-zero string under $Q_0$. -/
lemma stringChainKernel_nonzero_zero {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {y : Fin n → Bool} (hy : y ≠ fun _ ↦ false) :
    stringChainKernel K y (fun _ ↦ false) = 0 := by
  rw [stringChainKernel_def, div_eq_zero_iff]; left
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ((stringToPairsEquiv hn σ).injective.ne hy)
  rw [stringToPairsEquiv_apply, stringToPairsEquiv_apply] at hk
  rw [stringChainCondProb_def]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (hK.nonzero_to_zero _ hk)

/-- The all-zero string cannot transition to any non-zero string under $Q_0$. -/
lemma stringChainKernel_zero_nonzero {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {z : Fin n → Bool} (hz : z ≠ fun _ ↦ false) :
    stringChainKernel K (fun _ ↦ false) z = 0 := by
  rw [stringChainKernel_def, div_eq_zero_iff]; left
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ((stringToPairsEquiv hn σ).injective.ne hz)
  rw [stringToPairsEquiv_apply, stringToPairsEquiv_apply] at hk
  rw [stringChainCondProb_def]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (hK.zero_to_nonzero hk)

/-- A positive Hamming weight $w \ge 1$ never transitions to weight $0$ under $P$. -/
lemma weightChainKernel_zero_right {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {w : ℕ} (hw : 1 ≤ w) : weightChainKernel n K w 0 = 0 := by
  rw [weightChainKernel_def]; split_ifs with hwn
  · refine Finset.sum_eq_zero fun z hz ↦ ?_
    rw [Finset.mem_filter, bitStringWeight_eq_zero_iff] at hz; rcases hz with ⟨_, rfl⟩
    refine stringChainKernel_nonzero_zero hn hK ?_
    rw [← one_le_bitStringWeight_iff, bitStringWeight_canonicalWeightString hwn]; exact hw
  · rfl

/-- Weight $0$ never transitions to any positive weight $\ell \ge 1$ under $P$. -/
lemma weightChainKernel_zero_left {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : weightChainKernel n K 0 ℓ = 0 := by
  rw [weightChainKernel_def, canonicalWeightString_zero]; simp only [Nat.zero_le, ↓reduceIte]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  refine stringChainKernel_zero_nonzero hn hK ?_
  rw [← one_le_bitStringWeight_iff, (Finset.mem_filter.mp hz).2]; exact hℓ

/-- Under `P`, a positive starting weight `1 ≤ w ≤ n` never hits weight `0` in any number of steps
`t`. -/
lemma weightChainStepProb_zero_right {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (t : ℕ) {w : ℕ} (hw : 1 ≤ w) : weightChainStepProb n K t w 0 = 0 := by
  induction t with
  | zero => rw [weightChainStepProb_zero]; simp [show w ≠ 0 by omega]
  | succ t ih =>
    rw [weightChainStepProb_succ]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    by_cases hu0 : u = 0
    · subst hu0; rw [ih, zero_mul]
    · rw [weightChainKernel_zero_right hn hK (Nat.pos_of_ne_zero hu0), mul_zero]

/-- Unnormalized detailed balance for `stringChainCondProb` under any ordered matching $\sigma$. -/
lemma three_pow_mul_stringChainCondProb_comm {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (σ : Equiv.Perm (Fin n)) (y z : Fin n → Bool) :
    (3 : ℝ) ^ bitStringWeight y * stringChainCondProb K σ y z =
      (3 : ℝ) ^ bitStringWeight z * stringChainCondProb K σ z y := by
  rw [← sum_twoBitWeight_pairs hn σ y, ← sum_twoBitWeight_pairs hn σ z,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    stringChainCondProb_def, stringChainCondProb_def,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ hK.three_pow_twoBitWeight_mul_comm _ _

/-- Unnormalized detailed balance $3^{w(y)} Q_0(y, z) = 3^{w(z)} Q_0(z, y)$. -/
lemma three_pow_mul_stringChainKernel_comm {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (y z : Fin n → Bool) :
    (3 : ℝ) ^ bitStringWeight y * stringChainKernel K y z =
      (3 : ℝ) ^ bitStringWeight z * stringChainKernel K z y := by
  rw [stringChainKernel_def, stringChainKernel_def, mul_div_assoc', mul_div_assoc',
    Finset.mul_sum, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun σ _ ↦ three_pow_mul_stringChainCondProb_comm hn hK σ y z

/-- Unnormalized $t$-step detailed balance $3^{w(y)} Q_0^t(y, z) = 3^{w(z)} Q_0^t(z, y)$. -/
lemma three_pow_mul_stringChainStepProb_comm {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (t : ℕ) (y z : Fin n → Bool) :
    (3 : ℝ) ^ bitStringWeight y * stringChainStepProb K t y z =
      (3 : ℝ) ^ bitStringWeight z * stringChainStepProb K t z y := by
  induction t generalizing y z with
  | zero =>
    simp only [stringChainStepProb_zero]
    by_cases h : y = z
    · subst h; rfl
    · simp [h, Ne.symm h]
  | succ t ih =>
    rw [stringChainStepProb_succ, Finset.mul_sum]
    have hstep : ∀ u : Fin n → Bool,
        (3 : ℝ) ^ bitStringWeight y * (stringChainStepProb K t y u * stringChainKernel K u z) =
          (3 : ℝ) ^ bitStringWeight z * (stringChainKernel K z u * stringChainStepProb K t u y) :=
      fun u ↦ by
        calc
          (3 : ℝ) ^ bitStringWeight y * (stringChainStepProb K t y u * stringChainKernel K u z)
              = ((3 : ℝ) ^ bitStringWeight u * stringChainKernel K u z) *
                  stringChainStepProb K t u y := by rw [← mul_assoc, ih y u]; ring
          _ = (3 : ℝ) ^ bitStringWeight z *
                (stringChainKernel K z u * stringChainStepProb K t u y) := by
                rw [three_pow_mul_stringChainKernel_comm hn hK u z, mul_assoc]
    simp_rw [hstep, ← Finset.mul_sum, ← stringChainStepProb_one K z,
      ← stringChainStepProb_add K 1 t z y, Nat.add_comm 1 t]

/-! ### 2. Stationary Distributions $\pi_0$, $\pi$ and Detailed Balance (Lemma 3.2) -/

/-- Stationary distribution $\pi_0(y) = 3^{w(y)} / (4^n - 1)$ of the string chain $Q_0$
on $\{0, 1\}^n \setminus \{0^n\}$ (Lemma 3.2, line 650). -/
noncomputable def stringStatDist {n : ℕ} (y : Fin n → Bool) : ℝ :=
  if y = (fun _ ↦ false) then 0 else (3 : ℝ) ^ bitStringWeight y / ((4 : ℝ) ^ n - 1)

/-- Unfolding lemma for `stringStatDist`. -/
lemma stringStatDist_def {n : ℕ} (y : Fin n → Bool) :
    stringStatDist y =
      if y = (fun _ ↦ false) then 0 else (3 : ℝ) ^ bitStringWeight y / ((4 : ℝ) ^ n - 1) := rfl

/-- The stationary weight $\pi_0(0^n)$ of the all-zero string is $0$. -/
@[simp, grind =]
lemma stringStatDist_zero (n : ℕ) : stringStatDist (fun _ : Fin n ↦ false) = 0 := by
  simp [stringStatDist_def]

/-- Non-negativity of the string stationary distribution $\pi_0$. -/
lemma stringStatDist_nonneg {n : ℕ} (y : Fin n → Bool) : 0 ≤ stringStatDist y := by
  rw [stringStatDist_def]; split_ifs
  · exact le_rfl
  · exact div_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)))

/-- For $n \ge 1$, the string stationary distribution $\pi_0$ sums to $1$. -/
lemma sum_stringStatDist {n : ℕ} (hn : 1 ≤ n) :
    ∑ y : Fin n → Bool, stringStatDist y = 1 := by
  have h4 : (4 : ℝ) ^ n - 1 ≠ 0 := by
    have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn; linarith
  have hrew : (∑ y : Fin n → Bool, stringStatDist y) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ y ≠ fun _ ↦ false),
        (3 : ℝ) ^ bitStringWeight y / ((4 : ℝ) ^ n - 1) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y = fun _ ↦ false <;> simp [stringStatDist_def, hy]
  rw [hrew]; simp_rw [div_eq_mul_inv, ← Finset.sum_mul,
    sum_nonzero_three_pow_bitStringWeight, mul_inv_cancel₀ h4]

/-- **Lemma 3.2 (Reversibility of $Q_0$)**: $Q_0$ satisfies detailed
balance with respect to $\pi_0$. -/
theorem stringStatDist_mul_stringChainKernel_comm {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (y z : Fin n → Bool) :
    stringStatDist y * stringChainKernel K y z = stringStatDist z * stringChainKernel K z y := by
  by_cases hy : y = fun _ ↦ false
  · subst hy; by_cases hz : z = fun _ ↦ false
    · subst hz; rfl
    · rw [stringStatDist_zero, zero_mul, stringChainKernel_nonzero_zero hn hK hz, mul_zero]
  · by_cases hz : z = fun _ ↦ false
    · subst hz
      rw [stringStatDist_zero, zero_mul, stringChainKernel_nonzero_zero hn hK hy, mul_zero]
    · simp only [stringStatDist_def, hy, hz, ↓reduceIte, div_mul_eq_mul_div]
      rw [three_pow_mul_stringChainKernel_comm hn hK y z]

/-- **Lemma 3.2 ($t$-step reversibility of $Q_0$)**: $Q_0^t$ satisfies
detailed balance with respect to $\pi_0$. -/
theorem stringStatDist_mul_stringChainStepProb_comm {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (t : ℕ) (y z : Fin n → Bool) :
    stringStatDist y * stringChainStepProb K t y z =
      stringStatDist z * stringChainStepProb K t z y := by
  induction t generalizing y z with
  | zero =>
    simp only [stringChainStepProb_zero]
    by_cases h : y = z
    · subst h; rfl
    · simp [h, Ne.symm h]
  | succ t ih =>
    rw [stringChainStepProb_succ, Finset.mul_sum]
    have hstep : ∀ u : Fin n → Bool,
        stringStatDist y * (stringChainStepProb K t y u * stringChainKernel K u z) =
          stringStatDist z * (stringChainKernel K z u * stringChainStepProb K t u y) := fun u ↦ by
      calc
        stringStatDist y * (stringChainStepProb K t y u * stringChainKernel K u z)
            = (stringStatDist u * stringChainKernel K u z) *
                stringChainStepProb K t u y := by rw [← mul_assoc, ih y u]; ring
        _ = stringStatDist z *
              (stringChainKernel K z u * stringChainStepProb K t u y) := by
              rw [stringStatDist_mul_stringChainKernel_comm hn hK u z, mul_assoc]
    simp_rw [hstep, ← Finset.mul_sum, ← stringChainStepProb_one K z,
      ← stringChainStepProb_add K 1 t z y, Nat.add_comm 1 t]

/-- **Lemma 3.2 (Stationarity of $\pi_0$ for $Q_0$)**: $\pi_0$ is
invariant under $Q_0^t$ for all $t \ge 0$. -/
theorem sum_stringStatDist_mul_stringChainStepProb {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (t : ℕ) (z : Fin n → Bool) :
    ∑ y : Fin n → Bool, stringStatDist y * stringChainStepProb K t y z = stringStatDist z := by
  induction t generalizing z with
  | zero => simp
  | succ t ih =>
    simp_rw [stringChainStepProb_succ, Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, ih,
      stringStatDist_mul_stringChainKernel_comm hn hK _ z, ← Finset.mul_sum,
      sum_stringChainKernel hn hK z, mul_one]

/-- Stationary distribution $\pi(w) = 3^w \binom{n}{w} / (4^n - 1)$ of the weight chain $P$
on $\{1, \dots, n\}$ (Lemma 3.2, line 653). -/
noncomputable def weightStatDist (n w : ℕ) : ℝ :=
  if 1 ≤ w ∧ w ≤ n then (3 : ℝ) ^ w * (n.choose w : ℝ) / ((4 : ℝ) ^ n - 1) else 0

/-- Unfolding lemma for `weightStatDist`. -/
lemma weightStatDist_def (n w : ℕ) :
    weightStatDist n w =
      if 1 ≤ w ∧ w ≤ n then (3 : ℝ) ^ w * (n.choose w : ℝ) / ((4 : ℝ) ^ n - 1) else 0 := rfl

/-- The weight stationary distribution $\pi(0)$ vanishes. -/
@[simp, grind =]
lemma weightStatDist_zero (n : ℕ) : weightStatDist n 0 = 0 := by simp [weightStatDist_def]

/-- Non-negativity of the weight stationary distribution $\pi$. -/
lemma weightStatDist_nonneg (n w : ℕ) : 0 ≤ weightStatDist n w := by
  rw [weightStatDist_def]; split_ifs
  · exact div_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)))
  · exact le_rfl

/-- Summing $\pi_0(y)$ over all strings of Hamming weight $w$ yields $\pi(w)$. -/
lemma sum_filter_stringStatDist (n w : ℕ) :
    (∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ bitStringWeight y = w),
      stringStatDist y) = weightStatDist n w := by
  by_cases hw : 1 ≤ w ∧ w ≤ n
  · simp only [weightStatDist_def, hw, and_self, ↓reduceIte]
    have hcongr :
        (∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ bitStringWeight y = w),
          stringStatDist y) =
        ∑ _y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ bitStringWeight y = w),
          (3 : ℝ) ^ w / ((4 : ℝ) ^ n - 1) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_; rw [Finset.mem_filter] at hy
      have hy0 : y ≠ fun _ ↦ false := (one_le_bitStringWeight_iff y).mp (hy.2 ▸ hw.1)
      simp [stringStatDist_def, hy0, hy.2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_filter_bitStringWeight_eq]; ring
  · simp only [weightStatDist_def, hw, ↓reduceIte]
    refine Finset.sum_eq_zero fun y hy ↦ ?_; rw [Finset.mem_filter] at hy
    have hle : w ≤ n := hy.2 ▸ bitStringWeight_le y
    have hw0 : w = 0 := by omega
    simp [(bitStringWeight_eq_zero_iff y).mp (hy.2.trans hw0)]

/-- For $n \ge 1$, the weight stationary distribution $\pi$ sums to $1$ over $\{1, \dots, n\}$. -/
lemma sum_weightStatDist {n : ℕ} (hn : 1 ≤ n) :
    ∑ w ∈ Finset.Icc 1 n, weightStatDist n w = 1 := by
  have h4 : (4 : ℝ) ^ n - 1 ≠ 0 := by
    have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn; linarith
  have hcongr : ∑ w ∈ Finset.Icc 1 n, weightStatDist n w =
      ∑ w ∈ Finset.Icc 1 n, (3 : ℝ) ^ w * (n.choose w : ℝ) / ((4 : ℝ) ^ n - 1) :=
    Finset.sum_congr rfl fun w hw ↦ by rw [Finset.mem_Icc] at hw; simp [weightStatDist_def, hw]
  rw [hcongr]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, sum_Icc_three_pow_mul_choose, mul_inv_cancel₀ h4]

/-- **Lemma 3.2 ($t$-step reversibility of $P$, line 690)**. -/
theorem weightStatDist_mul_weightChainStepProb_comm {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (t w w' : ℕ) :
    weightStatDist n w * weightChainStepProb n K t w w' =
      weightStatDist n w' * weightChainStepProb n K t w' w := by
  have h1 : ∀ a b : ℕ, weightStatDist n a * weightChainStepProb n K t a b =
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ bitStringWeight y = a),
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool ↦ bitStringWeight z = b),
          stringStatDist y * stringChainStepProb K t y z := fun a b ↦ by
    rw [← sum_filter_stringStatDist n a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy ↦ ?_; rw [Finset.mem_filter] at hy
    rw [← Finset.mul_sum, sum_stringChainStepProb_eq_weightChainStepProb, hy.2]
  rw [h1 w w', h1 w' w, Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦
    stringStatDist_mul_stringChainStepProb_comm hn hK t y z

/-- **Lemma 3.2 (One-step reversibility of $P$, line 690)**. -/
theorem weightStatDist_mul_weightChainKernel_comm {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w w' : ℕ) :
    weightStatDist n w * weightChainKernel n K w w' =
      weightStatDist n w' * weightChainKernel n K w' w := by
  by_cases hw : w ≤ n
  · by_cases hw' : w' ≤ n
    · simpa [weightChainStepProb_one K hw, weightChainStepProb_one K hw'] using
        weightStatDist_mul_weightChainStepProb_comm hn hK 1 w w'
    · have h0 : weightStatDist n w' = 0 := by simp [weightStatDist_def, hw']
      have hk0 : weightChainKernel n K w w' = 0 := by
        simp only [weightChainKernel_def, hw, ↓reduceIte]
        exact Finset.sum_eq_zero fun z hz ↦
          (hw' ((Finset.mem_filter.mp hz).2 ▸ bitStringWeight_le z)).elim
      rw [h0, hk0, mul_zero, zero_mul]
  · have h0 : weightStatDist n w = 0 := by simp [weightStatDist_def, hw]
    have hk0 : weightChainKernel n K w' w = 0 := by
      rw [weightChainKernel_def]; split_ifs
      · exact Finset.sum_eq_zero fun z hz ↦
          (hw ((Finset.mem_filter.mp hz).2 ▸ bitStringWeight_le z)).elim
      · rfl
    rw [h0, hk0, zero_mul, mul_zero]

/-- **Lemma 3.2 (Stationarity of $\pi$ for $P$)**: $\pi$ is stationary
for $P^t$ on $\{1, \dots, n\}$. -/
theorem sum_weightStatDist_mul_weightChainStepProb {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (t ℓ : ℕ) :
    ∑ w ∈ Finset.Icc 1 n, weightStatDist n w * weightChainStepProb n K t w ℓ =
      weightStatDist n ℓ := by
  have hrange : ∑ w ∈ Finset.Icc 1 n, weightStatDist n w * weightChainStepProb n K t w ℓ =
      ∑ w ∈ Finset.range (n + 1), weightStatDist n w * weightChainStepProb n K t w ℓ := by
    have hr : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext w; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp), weightStatDist_zero, zero_mul, zero_add]
  rw [hrange, ← sum_filter_stringStatDist n ℓ]
  have hfib : (∑ w ∈ Finset.range (n + 1), weightStatDist n w * weightChainStepProb n K t w ℓ) =
      ∑ w ∈ Finset.range (n + 1),
        ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ bitStringWeight y = w),
          stringStatDist y *
            (∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool ↦ bitStringWeight z = ℓ),
              stringChainStepProb K t y z) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← sum_filter_stringStatDist n w, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy ↦ ?_; rw [Finset.mem_filter] at hy
    rw [sum_stringChainStepProb_eq_weightChainStepProb, hy.2]
  rw [hfib, Finset.sum_fiberwise_of_maps_to
    (fun y _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (bitStringWeight_le y)))]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ sum_stringStatDist_mul_stringChainStepProb hn hK t z

/-! ### 3. Irreducibility and Aperiodicity (Lemma 3.2) -/

private lemma symmetrizeTwoBitKernel_pos_of_up {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) {p q : Bool × Bool}
    (h : (p = (false, false) ∧ q = (false, false)) ∨
      (p ≠ (false, false) ∧ q = (true, true))) :
    0 < symmetrizeTwoBitKernel K p q := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hp, rfl⟩
  · simp [symmetrizeTwoBitKernel_def, swapTwoBitKernel_def, hK.zero_to_zero]
  · rcases p with ⟨_ | _, _ | _⟩
    · contradiction
    · simp only [symmetrizeTwoBitKernel_def, swapTwoBitKernel_def]
      linarith [hK.add_transition_to_11, hK.p11_lt_one]
    · simp only [symmetrizeTwoBitKernel_def, swapTwoBitKernel_def]
      linarith [hK.add_transition_to_11, hK.p11_lt_one]
    · simp [symmetrizeTwoBitKernel_def, swapTwoBitKernel_def, hK.p11_pos]

private lemma stringChainKernel_pos_of_exists_perm {n : ℕ}
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {y z : Fin n → Bool} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ k : Fin (n / 2),
      0 < symmetrizeTwoBitKernel K
        (y (σ (pairFirstIdx k)), y (σ (pairSecondIdx k)))
        (z (σ (pairFirstIdx k)), z (σ (pairSecondIdx k)))) :
    0 < stringChainKernel K y z := by
  rw [← stringChainKernel_symmetrizeTwoBitKernel K y z, stringChainKernel_def]
  refine div_pos ?_ (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hprod : 0 < stringChainCondProb (symmetrizeTwoBitKernel K) σ y z := by
    rw [stringChainCondProb_def]; exact Finset.prod_pos fun k _ ↦ hσ k
  exact hprod.trans_le (Finset.single_le_sum
    (fun τ _ ↦ stringChainCondProb_nonneg hK.symmetrize τ y z) (Finset.mem_univ σ))

/-- **Lemma 3.2 (Aperiodicity of $Q_0$ at $1^n$, line 662)**. -/
theorem stringChainStepProb_one_allTrue_pos {n : ℕ}
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    0 < stringChainStepProb K 1 (fun _ : Fin n ↦ true) (fun _ : Fin n ↦ true) := by
  rw [stringChainStepProb_one]
  exact stringChainKernel_pos_of_exists_perm hK (Equiv.refl (Fin n)) fun _ ↦
    symmetrizeTwoBitKernel_pos_of_up hK (Or.inr ⟨by decide, rfl⟩)

/-- **Lemma 3.2 (Aperiodicity of $P$ at $w = n$, line 689)**. -/
theorem weightChainStepProb_one_self_pos {n : ℕ}
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    0 < weightChainStepProb n K 1 n n := by
  have h := sum_stringChainStepProb_eq_weightChainStepProb K 1 (fun _ : Fin n ↦ true) n
  rw [bitStringWeight_allTrue] at h; rw [← h]
  have h1 : 0 < stringChainStepProb K 1 (fun _ : Fin n ↦ true) (fun _ : Fin n ↦ true) :=
    stringChainStepProb_one_allTrue_pos hK
  exact h1.trans_le (Finset.single_le_sum (fun z _ ↦ stringChainStepProb_nonneg hK 1 _ z)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bitStringWeight_allTrue n⟩))

private lemma stringChainKernel_canonical_odd_pos {n w : ℕ}
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (hw_odd : Odd w) (hwn : w < n) :
    0 < stringChainKernel K (canonicalWeightString n w) (canonicalWeightString n (w + 1)) := by
  obtain ⟨m, rfl⟩ := hw_odd
  refine stringChainKernel_pos_of_exists_perm hK (Equiv.refl (Fin n)) fun k ↦ ?_
  apply symmetrizeTwoBitKernel_pos_of_up hK
  by_cases hkm : k.1 ≤ m
  · right
    have h1 : canonicalWeightString n (2 * m + 1) (pairFirstIdx k) = true := by
      simp [canonicalWeightString_def, pairFirstIdx_val]; omega
    have h2 : canonicalWeightString n (2 * m + 1 + 1) (pairFirstIdx k) = true := by
      simp [canonicalWeightString_def, pairFirstIdx_val]; omega
    have h3 : canonicalWeightString n (2 * m + 1 + 1) (pairSecondIdx k) = true := by
      simp [canonicalWeightString_def, pairSecondIdx_val]; omega
    refine ⟨fun h0 ↦ ?_, Prod.ext h2 h3⟩
    have := congrArg Prod.fst h0; dsimp at this; rw [h1] at this; exact Bool.noConfusion this
  · left
    have h1 : canonicalWeightString n (2 * m + 1) (pairFirstIdx k) = false := by
      simp [canonicalWeightString_def, pairFirstIdx_val]; omega
    have h2 : canonicalWeightString n (2 * m + 1) (pairSecondIdx k) = false := by
      simp [canonicalWeightString_def, pairSecondIdx_val]; omega
    have h3 : canonicalWeightString n (2 * m + 1 + 1) (pairFirstIdx k) = false := by
      simp [canonicalWeightString_def, pairFirstIdx_val]; omega
    have h4 : canonicalWeightString n (2 * m + 1 + 1) (pairSecondIdx k) = false := by
      simp [canonicalWeightString_def, pairSecondIdx_val]; omega
    exact ⟨Prod.ext h1 h2, Prod.ext h3 h4⟩

private lemma stringChainKernel_canonical_even_pos {n w : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) (hw_even : Even w) (hw1 : 1 ≤ w) (hwn : w < n) :
    0 < stringChainKernel K (canonicalWeightString n w) (canonicalWeightString n (w + 2)) := by
  obtain ⟨m, hm⟩ := hw_even; have h2m : w = 2 * m := by omega
  subst h2m; have hm1 : 1 ≤ m := by omega
  have hwn2 : 2 * m + 2 ≤ n := by obtain ⟨r, hr⟩ := hn; omega
  let i₁ : Fin n := ⟨2 * m - 1, by omega⟩; let i₂ : Fin n := ⟨2 * m, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₁ i₂
  refine stringChainKernel_pos_of_exists_perm hK σ fun k ↦ ?_
  apply symmetrizeTwoBitKernel_pos_of_up hK
  by_cases hkm : k.1 ≤ m
  · right
    have hfst_lt : (σ (pairFirstIdx k)).1 < 2 * m := by
      rcases eq_or_lt_of_le hkm with hEq | hLt
      · have hfk : pairFirstIdx k = i₂ := by
          ext; rw [pairFirstIdx_val]; dsimp [i₂]; omega
        rw [hfk]; dsimp [σ]; rw [Equiv.swap_apply_right]; dsimp [i₁]; omega
      · have hne1 : pairFirstIdx k ≠ i₁ := by
          intro h; have := congrArg Fin.val h; rw [pairFirstIdx_val] at this; dsimp [i₁] at this
          omega
        have hne2 : pairFirstIdx k ≠ i₂ := by
          intro h; have := congrArg Fin.val h; rw [pairFirstIdx_val] at this; dsimp [i₂] at this
          omega
        dsimp [σ]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, pairFirstIdx_val]; omega
    have hfst_lt2 : (σ (pairFirstIdx k)).1 < 2 * m + 2 := by omega
    have hsnd_lt2 : (σ (pairSecondIdx k)).1 < 2 * m + 2 := by
      by_cases hEq : pairSecondIdx k = i₁
      · rw [hEq]; dsimp [σ]; rw [Equiv.swap_apply_left]; dsimp [i₂]; omega
      · have hne2 : pairSecondIdx k ≠ i₂ := by
          intro h; have := congrArg Fin.val h; rw [pairSecondIdx_val] at this; dsimp [i₂] at this
          omega
        dsimp [σ]; rw [Equiv.swap_apply_of_ne_of_ne hEq hne2, pairSecondIdx_val]; omega
    have h1 : canonicalWeightString n (2 * m) (σ (pairFirstIdx k)) = true := by
      simp [canonicalWeightString_def, hfst_lt]
    have h2 : canonicalWeightString n (2 * m + 2) (σ (pairFirstIdx k)) = true := by
      simp [canonicalWeightString_def, hfst_lt2]
    have h3 : canonicalWeightString n (2 * m + 2) (σ (pairSecondIdx k)) = true := by
      simp [canonicalWeightString_def, hsnd_lt2]
    refine ⟨fun h0 ↦ ?_, Prod.ext h2 h3⟩
    have := congrArg Prod.fst h0; dsimp at this; rw [h1] at this; exact Bool.noConfusion this
  · left
    have hfk1 : pairFirstIdx k ≠ i₁ := fun h ↦ by
      have := congrArg Fin.val h; rw [pairFirstIdx_val] at this; dsimp [i₁] at this; omega
    have hfk2 : pairFirstIdx k ≠ i₂ := fun h ↦ by
      have := congrArg Fin.val h; rw [pairFirstIdx_val] at this; dsimp [i₂] at this; omega
    have hsk1 : pairSecondIdx k ≠ i₁ := fun h ↦ by
      have := congrArg Fin.val h; rw [pairSecondIdx_val] at this; dsimp [i₁] at this; omega
    have hsk2 : pairSecondIdx k ≠ i₂ := fun h ↦ by
      have := congrArg Fin.val h; rw [pairSecondIdx_val] at this; dsimp [i₂] at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne hfk1 hfk2, Equiv.swap_apply_of_ne_of_ne hsk1 hsk2]
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · dsimp only
      rw [canonicalWeightString_def, pairFirstIdx_val, decide_eq_false_iff_not, not_lt]; omega
    · dsimp only
      rw [canonicalWeightString_def, pairSecondIdx_val, decide_eq_false_iff_not, not_lt]; omega
    · dsimp only
      rw [canonicalWeightString_def, pairFirstIdx_val, decide_eq_false_iff_not, not_lt]; omega
    · dsimp only
      rw [canonicalWeightString_def, pairSecondIdx_val, decide_eq_false_iff_not, not_lt]; omega

private lemma exists_canonical_to_allTrue_pos {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    ∀ d w : ℕ, n - w ≤ d → 1 ≤ w → w ≤ n →
      ∃ t ≥ 1, 0 < stringChainStepProb K t (canonicalWeightString n w) (fun _ ↦ true) := by
  intro d; induction d with
  | zero =>
    intro w hd _ hwn; have hweq : w = n := by omega
    subst hweq; rw [canonicalWeightString_self]
    exact ⟨1, le_rfl, stringChainStepProb_one_allTrue_pos hK⟩
  | succ d ih =>
    intro w hd hw1 hwn
    rcases eq_or_lt_of_le hwn with rfl | hwlt
    · rw [canonicalWeightString_self]; exact ⟨1, le_rfl, stringChainStepProb_one_allTrue_pos hK⟩
    · rcases Nat.even_or_odd w with hwe | hwo
      · have hwn2 : w + 2 ≤ n := by obtain ⟨r, hr⟩ := hn; obtain ⟨m, hm⟩ := hwe; omega
        obtain ⟨t, ht1, htpos⟩ := ih (w + 2) (by omega) (by omega) hwn2
        have hstep1 : 0 < stringChainStepProb K 1 (canonicalWeightString n w)
            (canonicalWeightString n (w + 2)) := by
          rw [stringChainStepProb_one]
          exact stringChainKernel_canonical_even_pos hn hK hwe hw1 hwlt
        refine ⟨1 + t, by omega, ?_⟩; rw [stringChainStepProb_add]
        exact (mul_pos hstep1 htpos).trans_le (Finset.single_le_sum
          (fun u _ ↦ mul_nonneg (stringChainStepProb_nonneg hK 1 _ u)
            (stringChainStepProb_nonneg hK t u _))
          (Finset.mem_univ (canonicalWeightString n (w + 2))))
      · obtain ⟨t, ht1, htpos⟩ := ih (w + 1) (by omega) (by omega) (by omega)
        have hstep1 : 0 < stringChainStepProb K 1 (canonicalWeightString n w)
            (canonicalWeightString n (w + 1)) := by
          rw [stringChainStepProb_one]; exact stringChainKernel_canonical_odd_pos hK hwo hwlt
        refine ⟨1 + t, by omega, ?_⟩; rw [stringChainStepProb_add]
        exact (mul_pos hstep1 htpos).trans_le (Finset.single_le_sum
          (fun u _ ↦ mul_nonneg (stringChainStepProb_nonneg hK 1 _ u)
            (stringChainStepProb_nonneg hK t u _))
          (Finset.mem_univ (canonicalWeightString n (w + 1))))

/-- **Lemma 3.2 (Irreducibility of $Q_0$, line 649)**: for even $n$ and
any non-zero binary strings $y, z \in \{0, 1\}^n \setminus \{0^n\}$, there exists $t \ge 1$ such
that $Q_0^t(y, z) > 0$. -/
theorem exists_stringChainStepProb_pos {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {y z : Fin n → Bool} (hy : y ≠ fun _ ↦ false) (hz : z ≠ fun _ ↦ false) :
    ∃ t ≥ 1, 0 < stringChainStepProb K t y z := by
  have hwy := (one_le_bitStringWeight_iff y).mpr hy
  have hwz := (one_le_bitStringWeight_iff z).mpr hz
  obtain ⟨τy, hτy⟩ := exists_perm_canonicalWeightString y
  obtain ⟨τz, hτz⟩ := exists_perm_canonicalWeightString z
  obtain ⟨t₁, ht₁, hpos₁⟩ := exists_canonical_to_allTrue_pos hn hK (n - bitStringWeight y)
    (bitStringWeight y) le_rfl hwy (bitStringWeight_le y)
  obtain ⟨t₂, ht₂, hpos₂⟩ := exists_canonical_to_allTrue_pos hn hK (n - bitStringWeight z)
    (bitStringWeight z) le_rfl hwz (bitStringWeight_le z)
  have hy_to_all : 0 < stringChainStepProb K t₁ y (fun _ ↦ true) := by
    have hcomp : (fun _ : Fin n ↦ true) ∘ τy = fun _ ↦ true := rfl
    rw [hτy, ← hcomp, stringChainStepProb_comp_perm]; exact hpos₁
  have hz_to_all : 0 < stringChainStepProb K t₂ z (fun _ ↦ true) := by
    have hcomp : (fun _ : Fin n ↦ true) ∘ τz = fun _ ↦ true := rfl
    rw [hτz, ← hcomp, stringChainStepProb_comp_perm]; exact hpos₂
  have hall_to_z : 0 < stringChainStepProb K t₂ (fun _ ↦ true) z := by
    have hdb := three_pow_mul_stringChainStepProb_comm hn hK t₂ z (fun _ ↦ true)
    exact pos_of_mul_pos_right (by rw [← hdb]; exact mul_pos (by positivity) hz_to_all)
      (by positivity)
  refine ⟨t₁ + t₂, by omega, ?_⟩; rw [stringChainStepProb_add]
  exact (mul_pos hy_to_all hall_to_z).trans_le (Finset.single_le_sum
    (fun u _ ↦ mul_nonneg (stringChainStepProb_nonneg hK t₁ y u)
      (stringChainStepProb_nonneg hK t₂ u z))
    (Finset.mem_univ (fun _ ↦ true)))

/-- **Lemma 3.2 (Irreducibility of $P$, line 689)**: for even $n$ and
any weights $w, \ell \in \{1, \dots, n\}$, there exists $t \ge 1$ such that $P^t(w, \ell) > 0$. -/
theorem exists_weightChainStepProb_pos {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {w ℓ : ℕ} (hw1 : 1 ≤ w) (hwn : w ≤ n) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    ∃ t ≥ 1, 0 < weightChainStepProb n K t w ℓ := by
  have hy : canonicalWeightString n w ≠ fun _ ↦ false := by
    rw [← one_le_bitStringWeight_iff, bitStringWeight_canonicalWeightString hwn]; exact hw1
  have hz : canonicalWeightString n ℓ ≠ fun _ ↦ false := by
    rw [← one_le_bitStringWeight_iff, bitStringWeight_canonicalWeightString hℓn]; exact hℓ1
  obtain ⟨t, ht1, htpos⟩ := exists_stringChainStepProb_pos hn hK hy hz
  refine ⟨t, ht1, ?_⟩
  have hsum := sum_stringChainStepProb_eq_weightChainStepProb K t (canonicalWeightString n w) ℓ
  rw [bitStringWeight_canonicalWeightString hwn] at hsum; rw [← hsum]
  exact htpos.trans_le (Finset.single_le_sum (fun u _ ↦ stringChainStepProb_nonneg hK t _ u)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bitStringWeight_canonicalWeightString hℓn⟩))

/-! ### 4. Measure-Theoretic `Kernel.IsReversible` and Time-Reversal Duality -/

/-- Stationary distribution $\pi_0$ as a `PMF (Fin n → Bool)` for $n \ge 1$. -/
noncomputable def stringStatDistPMF {n : ℕ} (hn_pos : 1 ≤ n) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (stringStatDist y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ stringStatDist_nonneg y,
      sum_stringStatDist hn_pos, ENNReal.ofReal_one])

@[simp] lemma stringStatDistPMF_apply {n : ℕ} (hn_pos : 1 ≤ n) (y : Fin n → Bool) :
    stringStatDistPMF hn_pos y = ENNReal.ofReal (stringStatDist y) := by
  simp [stringStatDistPMF]

/-- Stationary distribution $\pi$ as a `PMF (Fin (n + 1))` for $n \ge 1$. -/
noncomputable def weightStatDistPMF {n : ℕ} (hn_pos : 1 ≤ n) : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun w ↦ ENNReal.ofReal (weightStatDist n w.1)) (by
    have hsplit : ∑ w : Fin (n + 1), weightStatDist n w.1 =
        weightStatDist n 0 + ∑ w ∈ Finset.Icc 1 n, weightStatDist n w := by
      rw [Fin.sum_univ_eq_sum_range]
      have hr : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext w; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ weightStatDist_nonneg n w.1, hsplit,
      weightStatDist_zero, zero_add, sum_weightStatDist hn_pos, ENNReal.ofReal_one])

@[simp] lemma weightStatDistPMF_apply {n : ℕ} (hn_pos : 1 ≤ n) (w : Fin (n + 1)) :
    weightStatDistPMF hn_pos w = ENNReal.ofReal (weightStatDist n w.1) := by
  simp [weightStatDistPMF]

/-- Reversibility of `stringChainMarkovKernel` with respect to `stringStatDistPMF`. -/
theorem isReversible_stringChainMarkovKernel {n : ℕ} (hn : Even n) (hn_pos : 1 ≤ n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    (stringChainMarkovKernel hn hK).IsReversible (stringStatDistPMF hn_pos).toMeasure := by
  rw [Kernel.isReversible_iff_singleton]
  intro y z
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    stringChainMarkovKernel_apply_singleton, stringChainMarkovKernel_apply_singleton,
    stringStatDistPMF_apply, stringStatDistPMF_apply,
    ← ENNReal.ofReal_mul (stringStatDist_nonneg y),
    ← ENNReal.ofReal_mul (stringStatDist_nonneg z),
    stringStatDist_mul_stringChainKernel_comm hn hK y z]

/-- Reversibility of `weightChainMarkovKernel` with respect to `weightStatDistPMF`. -/
theorem isReversible_weightChainMarkovKernel {n : ℕ} (hn : Even n) (hn_pos : 1 ≤ n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    (weightChainMarkovKernel hn hK).IsReversible (weightStatDistPMF hn_pos).toMeasure := by
  rw [Kernel.isReversible_iff_singleton]
  intro w w'
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    weightChainMarkovKernel_apply_singleton, weightChainMarkovKernel_apply_singleton,
    weightStatDistPMF_apply, weightStatDistPMF_apply,
    ← ENNReal.ofReal_mul (weightStatDist_nonneg n w.1),
    ← ENNReal.ofReal_mul (weightStatDist_nonneg n w'.1),
    weightStatDist_mul_weightChainKernel_comm hn hK w.1 w'.1]

/-- Invariance of `weightStatDistPMF` under `weightChainMarkovKernel`. -/
lemma invariant_weightChainMarkovKernel {n : ℕ} (hn : Even n) (hn_pos : 1 ≤ n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    (weightChainMarkovKernel hn hK).Invariant (weightStatDistPMF hn_pos).toMeasure :=
  (isReversible_weightChainMarkovKernel hn hn_pos hK).invariant

/-- Backward trajectory invariance under finite-horizon reversal `Kernel.revPrefix` for the
stationary weight chain (from `PaperLib.Probability.MarkovChain.TimeReversal`). -/
theorem weightChainStatPathLaw_map_revPrefix {n : ℕ} (hn : Even n) (hn_pos : 1 ≤ n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) (N : ℕ) :
    ((markovChainLaw (weightStatDistPMF hn_pos).toMeasure
      (weightChainMarkovKernel hn hK)).map fun ω (i : Fin (N + 1)) ↦ ω i.1).map
        (Kernel.revPrefix N) =
      (markovChainLaw (weightStatDistPMF hn_pos).toMeasure
        (weightChainMarkovKernel hn hK)).map fun ω (i : Fin (N + 1)) ↦ ω i.1 := by
  have h12 :
      (weightChainMarkovKernel hn hK).IsReversible (weightStatDistPMF hn_pos).toMeasure ↔
        ∀ M : ℕ,
          ((markovChainLaw (weightStatDistPMF hn_pos).toMeasure
            (weightChainMarkovKernel hn hK)).map fun ω (i : Fin (M + 1)) ↦ ω i.1).map
              (Kernel.revPrefix M) =
            (markovChainLaw (weightStatDistPMF hn_pos).toMeasure
              (weightChainMarkovKernel hn hK)).map fun ω (i : Fin (M + 1)) ↦ ω i.1 :=
    (Kernel.tfae_isReversible_revPrefix (weightChainMarkovKernel hn hK)
      (weightStatDistPMF hn_pos).toMeasure).out 1 2
  exact h12.mp (isReversible_weightChainMarkovKernel hn hn_pos hK) N

/-! ### 5. Measure-Theoretic Irreducibility and Full Aperiodicity on Non-Zero States -/

/-- Set of non-zero binary strings $\{0, 1\}^n \setminus \{0^n\}$ on which $Q_0$ is defined in
Algorithm 1 and Lemma 3.2. -/
def nonzeroStrings (n : ℕ) : Set (Fin n → Bool) := {y | y ≠ fun _ ↦ false}

/-- Measurability of `nonzeroStrings n`. -/
lemma measurableSet_nonzeroStrings (n : ℕ) : MeasurableSet (nonzeroStrings n) :=
  (Set.to_countable _).measurableSet

/-- Set of positive Hamming weights $\{1, \dots, n\}$ on which $P$ is defined in Algorithm 2 and
Lemma 3.2. -/
def nonzeroWeights (n : ℕ) : Set (Fin (n + 1)) := {w | 1 ≤ w.1}

/-- Measurability of `nonzeroWeights n`. -/
lemma measurableSet_nonzeroWeights (n : ℕ) : MeasurableSet (nonzeroWeights n) :=
  (Set.to_countable _).measurableSet

/-- Non-zero strings form a closed set for `stringChainMarkovKernel`. -/
lemma isClosedSet_nonzeroStrings {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    (stringChainMarkovKernel hn hK).IsClosedSet (nonzeroStrings n) := by
  rw [Kernel.isClosedSet_def]
  intro y hy
  have hcompl : (nonzeroStrings n)ᶜ = {fun _ : Fin n ↦ false} := by
    ext z; simp [nonzeroStrings]
  rw [hcompl, stringChainMarkovKernel_apply_singleton, stringChainKernel_nonzero_zero hn hK hy,
    ENNReal.ofReal_zero]

/-- Positive weights form a closed set for `weightChainMarkovKernel`. -/
lemma isClosedSet_nonzeroWeights {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    (weightChainMarkovKernel hn hK).IsClosedSet (nonzeroWeights n) := by
  rw [Kernel.isClosedSet_def]
  intro w hw
  have hcompl : (nonzeroWeights n)ᶜ = {(0 : Fin (n + 1))} := by
    ext u
    simp only [Set.mem_compl_iff, nonzeroWeights, Set.mem_ofPred_eq, not_le, Nat.lt_one_iff,
      Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]
  rw [hcompl, weightChainMarkovKernel_apply_singleton, Fin.val_zero,
    weightChainKernel_zero_right hn hK hw, ENNReal.ofReal_zero]

/-- Restriction of `stringChainMarkovKernel` to $\{0, 1\}^n \setminus \{0^n\}$. -/
noncomputable def nonzeroStringChainMarkovKernel {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    Kernel (nonzeroStrings n) (nonzeroStrings n) :=
  (stringChainMarkovKernel hn hK).subtype (measurableSet_nonzeroStrings n)

/-- Markov-kernel instance on `nonzeroStringChainMarkovKernel`. -/
instance instIsMarkovKernelNonzeroStringChain {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    IsMarkovKernel (nonzeroStringChainMarkovKernel hn hK) :=
  (Kernel.isMarkovKernel_subtype_iff_isClosedSet (measurableSet_nonzeroStrings n)).mpr
    (isClosedSet_nonzeroStrings hn hK)

/-- Restriction of `weightChainMarkovKernel` to $\{1, \dots, n\}$. -/
noncomputable def nonzeroWeightChainMarkovKernel {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    Kernel (nonzeroWeights n) (nonzeroWeights n) :=
  (weightChainMarkovKernel hn hK).subtype (measurableSet_nonzeroWeights n)

/-- Markov-kernel instance on `nonzeroWeightChainMarkovKernel`. -/
instance instIsMarkovKernelNonzeroWeightChain {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    IsMarkovKernel (nonzeroWeightChainMarkovKernel hn hK) :=
  (Kernel.isMarkovKernel_subtype_iff_isClosedSet (measurableSet_nonzeroWeights n)).mpr
    (isClosedSet_nonzeroWeights hn hK)

/-- **Lemma 3.2 (`Kernel.IsIrreducible` for $Q_0$ on $\{0, 1\}^n \setminus \{0^n\}`)**:
every pair of non-zero strings communicates under $Q_0$. -/
theorem isIrreducible_nonzeroStringChainMarkovKernel {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    Kernel.IsIrreducible Measure.count (nonzeroStringChainMarkovKernel hn hK) := by
  rw [nonzeroStringChainMarkovKernel,
    Kernel.isIrreducible_subtype_iff (measurableSet_nonzeroStrings n)
      (isClosedSet_nonzeroStrings hn hK)]
  intro y hy z hz
  rw [Kernel.communicates_def, Kernel.reaches_def, Kernel.reaches_def]
  obtain ⟨t₁, _, ht₁⟩ := exists_stringChainStepProb_pos hn hK hy hz
  obtain ⟨t₂, _, ht₂⟩ := exists_stringChainStepProb_pos hn hK hz hy
  refine ⟨⟨t₁, ?_⟩, ⟨t₂, ?_⟩⟩
  · rw [stringChainMarkovKernel_pow_apply_singleton]; exact ENNReal.ofReal_pos.mpr ht₁
  · rw [stringChainMarkovKernel_pow_apply_singleton]; exact ENNReal.ofReal_pos.mpr ht₂

/-- **Lemma 3.2 (Period $1$ of every non-zero state in $Q_0$,
line 662)**. -/
theorem period_stringChainMarkovKernel_eq_one {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {y : Fin n → Bool} (hy : y ≠ fun _ ↦ false) :
    (stringChainMarkovKernel hn hK).period y = 1 := by
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hy (Subsingleton.elim _ _)
  have hall_ne : (fun _ : Fin n ↦ true) ≠ fun _ ↦ false := by
    intro h
    have := congrFun h ⟨0, hn_pos⟩
    exact Bool.noConfusion this
  have hper_all : (stringChainMarkovKernel hn hK).period (fun _ : Fin n ↦ true) = 1 := by
    refine Kernel.period_eq_one_of_pos_apply ?_
    rw [stringChainMarkovKernel_apply_singleton, ENNReal.ofReal_pos]
    have h1 := stringChainStepProb_one_allTrue_pos (n := n) hK
    rwa [stringChainStepProb_one] at h1
  obtain ⟨t₁, _, ht₁⟩ := exists_stringChainStepProb_pos hn hK hy hall_ne
  obtain ⟨t₂, _, ht₂⟩ := exists_stringChainStepProb_pos hn hK hall_ne hy
  have h1 : 0 < (stringChainMarkovKernel hn hK ^ t₁) y {fun _ ↦ true} := by
    rw [stringChainMarkovKernel_pow_apply_singleton]; exact ENNReal.ofReal_pos.mpr ht₁
  have h2 : 0 < (stringChainMarkovKernel hn hK ^ t₂) (fun _ ↦ true) {y} := by
    rw [stringChainMarkovKernel_pow_apply_singleton]; exact ENNReal.ofReal_pos.mpr ht₂
  exact (Kernel.period_eq_period_of_pos h1 h2).trans hper_all

/-- **Lemma 3.2 (`Kernel.IsAperiodic` for $Q_0$ on $\{0, 1\}^n \setminus \{0^n\}`)**:
every non-zero state of $Q_0$ has period $1$. -/
theorem isAperiodic_nonzeroStringChainMarkovKernel {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    (nonzeroStringChainMarkovKernel hn hK).IsAperiodic := by
  rw [Kernel.isAperiodic_iff]
  intro y
  rw [nonzeroStringChainMarkovKernel,
    Kernel.period_subtype (measurableSet_nonzeroStrings n) (isClosedSet_nonzeroStrings hn hK)]
  exact period_stringChainMarkovKernel_eq_one hn hK y.2

/-- **Lemma 3.2 (Eventually positive transitions of $Q_0$)**: for any two non-zero binary strings
$y, z \in \{0, 1\}^n \setminus \{0^n\}$, $Q_0^t(y, z) > 0$ for all sufficiently large $t$. -/
theorem eventually_stringChainStepProb_pos {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {y z : Fin n → Bool} (hy : y ≠ fun _ ↦ false) (hz : z ≠ fun _ ↦ false) :
    ∀ᶠ t in Filter.atTop, 0 < stringChainStepProb K t y z := by
  let instIrr : Kernel.IsIrreducible Measure.count (nonzeroStringChainMarkovKernel hn hK) :=
    isIrreducible_nonzeroStringChainMarkovKernel hn hK
  have hev := (isAperiodic_nonzeroStringChainMarkovKernel hn hK).eventually_pos_pow_apply_singleton
    ⟨y, hy⟩ ⟨z, hz⟩
  refine hev.mono fun t ht ↦ ?_
  rw [nonzeroStringChainMarkovKernel,
    Kernel.subtype_pow_apply _ (measurableSet_nonzeroStrings n)
      (isClosedSet_nonzeroStrings hn hK),
    Set.image_singleton, stringChainMarkovKernel_pow_apply_singleton] at ht
  exact ENNReal.ofReal_pos.mp ht

/-- **Lemma 3.2 (`Kernel.IsIrreducible` for $P$ on $\{1, \dots, n\}`)**:
every pair of positive weights communicates under $P$. -/
theorem isIrreducible_nonzeroWeightChainMarkovKernel {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    Kernel.IsIrreducible Measure.count (nonzeroWeightChainMarkovKernel hn hK) := by
  rw [nonzeroWeightChainMarkovKernel,
    Kernel.isIrreducible_subtype_iff (measurableSet_nonzeroWeights n)
      (isClosedSet_nonzeroWeights hn hK)]
  intro w hw ℓ hℓ
  rw [Kernel.communicates_def, Kernel.reaches_def, Kernel.reaches_def]
  obtain ⟨t₁, _, ht₁⟩ := exists_weightChainStepProb_pos hn hK hw (Nat.lt_succ_iff.mp w.2)
    hℓ (Nat.lt_succ_iff.mp ℓ.2)
  obtain ⟨t₂, _, ht₂⟩ := exists_weightChainStepProb_pos hn hK hℓ (Nat.lt_succ_iff.mp ℓ.2)
    hw (Nat.lt_succ_iff.mp w.2)
  refine ⟨⟨t₁, ?_⟩, ⟨t₂, ?_⟩⟩
  · rw [weightChainMarkovKernel_pow_apply_singleton]; exact ENNReal.ofReal_pos.mpr ht₁
  · rw [weightChainMarkovKernel_pow_apply_singleton]; exact ENNReal.ofReal_pos.mpr ht₂

/-- **Lemma 3.2 (Period $1$ of every positive weight in $P$,
line 689)**. -/
theorem period_weightChainMarkovKernel_eq_one {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {w : Fin (n + 1)} (hw : 1 ≤ w.1) :
    (weightChainMarkovKernel hn hK).period w = 1 := by
  let topW : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hper_top : (weightChainMarkovKernel hn hK).period topW = 1 := by
    refine Kernel.period_eq_one_of_pos_apply ?_
    rw [weightChainMarkovKernel_apply_singleton, ENNReal.ofReal_pos]
    have h1 := weightChainStepProb_one_self_pos (n := n) hK
    rwa [weightChainStepProb_one K le_rfl] at h1
  have hn_pos : 1 ≤ n := le_trans hw (Nat.lt_succ_iff.mp w.2)
  obtain ⟨t₁, _, ht₁⟩ := exists_weightChainStepProb_pos hn hK hw (Nat.lt_succ_iff.mp w.2)
    hn_pos le_rfl
  obtain ⟨t₂, _, ht₂⟩ := exists_weightChainStepProb_pos hn hK hn_pos le_rfl
    hw (Nat.lt_succ_iff.mp w.2)
  have h1 : 0 < (weightChainMarkovKernel hn hK ^ t₁) w {topW} := by
    rw [weightChainMarkovKernel_pow_apply_singleton]; exact ENNReal.ofReal_pos.mpr ht₁
  have h2 : 0 < (weightChainMarkovKernel hn hK ^ t₂) topW {w} := by
    rw [weightChainMarkovKernel_pow_apply_singleton]; exact ENNReal.ofReal_pos.mpr ht₂
  exact (Kernel.period_eq_period_of_pos h1 h2).trans hper_top

/-- **Lemma 3.2 (`Kernel.IsAperiodic` for $P$ on $\{1, \dots, n\}`)**:
every positive weight $w \in \{1, \dots, n\}$ has period $1$. -/
theorem isAperiodic_nonzeroWeightChainMarkovKernel {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    (nonzeroWeightChainMarkovKernel hn hK).IsAperiodic := by
  rw [Kernel.isAperiodic_iff]
  intro w
  rw [nonzeroWeightChainMarkovKernel,
    Kernel.period_subtype (measurableSet_nonzeroWeights n) (isClosedSet_nonzeroWeights hn hK)]
  exact period_weightChainMarkovKernel_eq_one hn hK w.2

/-- **Lemma 3.2 (Eventually positive transitions of $P$)**: for even $n$ and any positive weights
$w, \ell \in \{1, \dots, n\}$, $P^t(w, \ell) > 0$ for all sufficiently large $t$. -/
theorem eventually_weightChainStepProb_pos {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {w ℓ : ℕ} (hw1 : 1 ≤ w) (hwn : w ≤ n) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    ∀ᶠ t in Filter.atTop, 0 < weightChainStepProb n K t w ℓ := by
  let instIrr : Kernel.IsIrreducible Measure.count (nonzeroWeightChainMarkovKernel hn hK) :=
    isIrreducible_nonzeroWeightChainMarkovKernel hn hK
  let wF : nonzeroWeights n := ⟨⟨w, Nat.lt_succ_of_le hwn⟩, hw1⟩
  let ℓF : nonzeroWeights n := ⟨⟨ℓ, Nat.lt_succ_of_le hℓn⟩, hℓ1⟩
  have hev := (isAperiodic_nonzeroWeightChainMarkovKernel hn hK).eventually_pos_pow_apply_singleton
    wF ℓF
  refine hev.mono fun t ht ↦ ?_
  rw [nonzeroWeightChainMarkovKernel,
    Kernel.subtype_pow_apply _ (measurableSet_nonzeroWeights n)
      (isClosedSet_nonzeroWeights hn hK),
    Set.image_singleton, weightChainMarkovKernel_pow_apply_singleton] at ht
  exact ENNReal.ofReal_pos.mp ht

end Papers.arxiv_2608_18536

