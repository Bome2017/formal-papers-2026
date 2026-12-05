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

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2601_06447.TwoFacedTransform
public import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Erasure Channel Error-Correction Code ($Code_{EC}$) and Claim 1

This module formalizes the $Code_{EC}$ decoder, worked examples, and Claim 1 (Hoeffding's
inequality) from Section 3 and Section 3.A of Boris Ryabko, *"Error correction methods based on
two-faced processes"* (`arXiv:2601.06447v1`):

1. **Erasure channel model and $Code_{EC}$ decoder** (`ecTransmit`, `ecWindowIntact`, `ecNuPrime`,
   `ecMLBit`, `ecPreDecode`, `ecDecode`):
   Formalizes transmission of $v = \phi_{l,w}(x)$ over the binary erasure channel with erasure
   probability $\pi$ (producing letters in `Option Bool`, where `none` represents $*$), the three
   decoding rules i), ii) (eq. (9)), and iii) (eq. (10)), and final inverse transformation
   $x' = \psi_{l,w}(v')$.
2. **Worked examples for memory $l = 1$ and $l = 2$** (`sec3A_example1_memory1`,
   `sec3A_example2_memory2`):
   Formally verifies both worked 10-bit erasure-correction examples in Section 3.A (lines 302–335).
3. **Claim 1 (Hoeffding's inequality for binomial tails)** (`binomial_real_Ici_eq_sum`,
   `claim1_hoeffding_upper_tail`, `claim1_hoeffding_lower_tail`):
   Proves Claim 1 (lines 362–367) from Mathlib's sub-Gaussian Hoeffding inequality
   (`ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`).
-/

@[expose] public section

namespace Papers.arxiv_2601_06447

open Finset MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Section 3.A: Erasure Channel Model and $Code_{EC}$ Decoder -/

/-- Transmission of a binary word $v \in \{0, 1\}^n$ over the Erasure Channel (EC) with erasure
indicator mask $e \in \{0, 1\}^n$: coordinate $i$ is erased (`none`, representing $*$) when
`e i = true` (probability $\pi$) and received intact (`some (v i)`) when `e i = false`
(probability $1 - \pi$). -/
def ecTransmit {n : ℕ} (v e : Fin n → Bool) (i : Fin n) : Option Bool :=
  if e i then none else some (v i)

lemma ecTransmit_def {n : ℕ} (v e : Fin n → Bool) (i : Fin n) :
    ecTransmit v e i = if e i then none else some (v i) := rfl

/-- Extended received sequence $v^*_{-l+1}\dots v^*_0 v^*_1\dots v^*_n$ on `ℕ`, where the initial
$l$ positions $v^*_{-l+1}\dots v^*_0$ are set to the known prefix $w_1\dots w_l$
(Section 3, lines 253–254). -/
def extendReceivedEC {l n : ℕ} (w : Fin l → Bool) (vStar : Fin n → Option Bool) (k : ℕ) :
    Option Bool :=
  if h : k < l then some (w ⟨k, h⟩)
  else if h' : k - l < n then vStar ⟨k - l, h'⟩
  else none

lemma extendReceivedEC_def {l n : ℕ} (w : Fin l → Bool) (vStar : Fin n → Option Bool) (k : ℕ) :
    extendReceivedEC w vStar k =
      if h : k < l then some (w ⟨k, h⟩)
      else if h' : k - l < n then vStar ⟨k - l, h'⟩
      else none := rfl

/-- Condition for case ii) of $Code_{EC}$ at position $i \in \text{Fin } n$ (Section 3.A,
lines 270–290): $i + l < n$ (1-indexed $i \le n - l$) and all $2l$ neighboring positions
$v^*_{i-l},\dots,v^*_{i-1}$ and $v^*_{i+1},\dots,v^*_{i+l}$ required to evaluate $\nu'$ are
non-erased. -/
def ecWindowIntact {l n : ℕ} (w : Fin l → Bool) (vStar : Fin n → Option Bool) (i : Fin n) :
    Bool :=
  decide (i.1 + l < n) &&
  decide (∀ j : Fin l, (extendReceivedEC w vStar (i.1 + j.1)).isSome = true) &&
  decide (∀ j : Fin l,
    (if h : i.1 + 1 + j.1 < n then (vStar ⟨i.1 + 1 + j.1, h⟩).isSome else false) = true)

lemma ecWindowIntact_def {l n : ℕ} (w : Fin l → Bool) (vStar : Fin n → Option Bool) (i : Fin n) :
    ecWindowIntact w vStar i =
      (decide (i.1 + l < n) &&
       decide (∀ j : Fin l, (extendReceivedEC w vStar (i.1 + j.1)).isSome = true) &&
       decide (∀ j : Fin l,
         (if h : i.1 + 1 + j.1 < n then (vStar ⟨i.1 + 1 + j.1, h⟩).isSome else false) = true)) :=
  rfl

/-- Preceding $l$-bit window $(v^*_{i-l}, \dots, v^*_{i-1})$ extracted from the received
sequence. -/
def ecHistoryWindow {l n : ℕ} (w : Fin l → Bool) (vStar : Fin n → Option Bool) (i : Fin n) :
    Fin l → Bool :=
  fun j ↦ (extendReceivedEC w vStar (i.1 + j.1)).getD false

lemma ecHistoryWindow_def {l n : ℕ} (w : Fin l → Bool) (vStar : Fin n → Option Bool)
    (i : Fin n) (j : Fin l) :
    ecHistoryWindow w vStar i j = (extendReceivedEC w vStar (i.1 + j.1)).getD false := rfl

/-- Candidate $(l+1)$-bit subword $(1, v^*_{i+1}, \dots, v^*_{i+l})$ with leading bit set to $1$
(`true`) as in Section 3.A, line 273. -/
def ecCandidateSubword (l : ℕ) {n : ℕ} (vStar : Fin n → Option Bool) (i : Fin n) :
    Fin (l + 1) → Bool :=
  fun k ↦
    if k.1 = 0 then true
    else if h : i.1 + k.1 < n then (vStar ⟨i.1 + k.1, h⟩).getD false
    else false

lemma ecCandidateSubword_def (l : ℕ) {n : ℕ} (vStar : Fin n → Option Bool)
    (i : Fin n) (k : Fin (l + 1)) :
    ecCandidateSubword l vStar i k =
      if k.1 = 0 then true
      else if h : i.1 + k.1 < n then (vStar ⟨i.1 + k.1, h⟩).getD false
      else false := rfl

/-- The statistic $\nu' = \nu_0^{l, v^*_{i-l}\dots v^*_{i-1}}(\psi_{l, v^*_{i-l}\dots v^*_{i-1}}
(1 \, v^*_{i+1}\dots v^*_{i+l}))$ from Section 3.A, line 273. -/
def ecNuPrime {l n : ℕ} (w : Fin l → Bool) (vStar : Fin n → Option Bool) (i : Fin n) : ℕ :=
  nuCount false (ecHistoryWindow w vStar i) (ecCandidateSubword l vStar i)

lemma ecNuPrime_def {l n : ℕ} (w : Fin l → Bool) (vStar : Fin n → Option Bool) (i : Fin n) :
    ecNuPrime w vStar i =
      nuCount false (ecHistoryWindow w vStar i) (ecCandidateSubword l vStar i) := rfl

/-- Maximum-likelihood decision rule (eq. (9), lines 278–285) of $Code_{EC}$: chooses $1$ (`true`)
if $p^{\nu'}(1-p)^{l+1-\nu'} \ge (1-p)^{\nu'} p^{l+1-\nu'}$, and $0$ (`false`) otherwise. -/
noncomputable def ecMLBit (p : ℝ) (l nu' : ℕ) : Bool :=
  decide ((1 - p) ^ nu' * p ^ (l + 1 - nu') ≤ p ^ nu' * (1 - p) ^ (l + 1 - nu'))

lemma ecMLBit_def (p : ℝ) (l nu' : ℕ) :
    ecMLBit p l nu' =
      decide ((1 - p) ^ nu' * p ^ (l + 1 - nu') ≤ p ^ nu' * (1 - p) ^ (l + 1 - nu')) :=
  rfl

/-- For $p \in (1/2, 1)$ and $\nu' \le l + 1$, the likelihood inequality
$p^{\nu'}(1-p)^{l+1-\nu'} \ge (1-p)^{\nu'} p^{l+1-\nu'}$ in eq. (9) is equivalent to
$l + 1 \le 2 \nu'$. -/
theorem ecMLBit_eq_true_iff {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) {l nu' : ℕ}
    (hnu : nu' ≤ l + 1) :
    ecMLBit p l nu' = true ↔ l + 1 ≤ 2 * nu' := by
  unfold ecMLBit
  rw [decide_eq_true_iff]
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hp_pos : 0 < p := by linarith
  have hqp : 1 - p < p := by linarith
  constructor
  · intro hle
    by_contra hnot
    have hlt : 2 * nu' < l + 1 := by omega
    have hd_pos : 0 < (l + 1 - nu') - nu' := by omega
    have hsplit : l + 1 - nu' = nu' + ((l + 1 - nu') - nu') := by omega
    have hpow_lt : (1 - p) ^ ((l + 1 - nu') - nu') < p ^ ((l + 1 - nu') - nu') :=
      pow_lt_pow_left₀ hqp hq_pos.le hd_pos.ne'
    have hbase_pos : 0 < p ^ nu' * (1 - p) ^ nu' :=
      mul_pos (pow_pos hp_pos nu') (pow_pos hq_pos nu')
    have hstrict :
        p ^ nu' * (1 - p) ^ (l + 1 - nu') < (1 - p) ^ nu' * p ^ (l + 1 - nu') := by
      rw [hsplit, pow_add, pow_add]
      calc
        p ^ nu' * ((1 - p) ^ nu' * (1 - p) ^ ((l + 1 - nu') - nu')) =
            (p ^ nu' * (1 - p) ^ nu') * (1 - p) ^ ((l + 1 - nu') - nu') := by ring
        _ < (p ^ nu' * (1 - p) ^ nu') * p ^ ((l + 1 - nu') - nu') :=
            mul_lt_mul_of_pos_left hpow_lt hbase_pos
        _ = (1 - p) ^ nu' * (p ^ nu' * p ^ ((l + 1 - nu') - nu')) := by ring
    linarith
  · intro hge
    have hsplit : nu' = (l + 1 - nu') + (nu' - (l + 1 - nu')) := by omega
    have hpow_le : (1 - p) ^ (nu' - (l + 1 - nu')) ≤ p ^ (nu' - (l + 1 - nu')) :=
      pow_le_pow_left₀ hq_pos.le hqp.le _
    have hbase_nn : 0 ≤ (1 - p) ^ (l + 1 - nu') * p ^ (l + 1 - nu') :=
      mul_nonneg (pow_nonneg hq_pos.le _) (pow_nonneg hp_pos.le _)
    calc
      (1 - p) ^ nu' * p ^ (l + 1 - nu') =
          (1 - p) ^ ((l + 1 - nu') + (nu' - (l + 1 - nu'))) * p ^ (l + 1 - nu') := by
        rw [← hsplit]
      _ = ((1 - p) ^ (l + 1 - nu') * p ^ (l + 1 - nu')) *
            (1 - p) ^ (nu' - (l + 1 - nu')) := by
        rw [pow_add]; ring
      _ ≤ ((1 - p) ^ (l + 1 - nu') * p ^ (l + 1 - nu')) *
            p ^ (nu' - (l + 1 - nu')) :=
        mul_le_mul_of_nonneg_left hpow_le hbase_nn
      _ = p ^ ((l + 1 - nu') + (nu' - (l + 1 - nu'))) * (1 - p) ^ (l + 1 - nu') := by
        rw [pow_add]; ring
      _ = p ^ nu' * (1 - p) ^ (l + 1 - nu') := by rw [← hsplit]

/-- First stage $v^* \mapsto v'$ of the $Code_{EC}$ decoder (Section 3.A, lines 265–300,
eqs. (9)–(10)), where $r \in \{0, 1\}^n$ supplies the fair coin-flip bits in case iii). -/
noncomputable def ecPreDecode (p : ℝ) {l n : ℕ} (w : Fin l → Bool)
    (vStar : Fin n → Option Bool) (r : Fin n → Bool) (i : Fin n) : Bool :=
  match vStar i with
  | some b => b
  | none =>
      if ecWindowIntact w vStar i then
        ecMLBit p l (ecNuPrime w vStar i)
      else
        r i

lemma ecPreDecode_def (p : ℝ) {l n : ℕ} (w : Fin l → Bool)
    (vStar : Fin n → Option Bool) (r : Fin n → Bool) (i : Fin n) :
    ecPreDecode p w vStar r i =
      match vStar i with
      | some b => b
      | none =>
          if ecWindowIntact w vStar i then
            ecMLBit p l (ecNuPrime w vStar i)
          else
            r i := rfl

/-- Complete two-step $Code_{EC}$ decoder $v^* \mapsto v' \mapsto x' = \psi_{l,w}(v')$
(Section 3, lines 256–258 and Section 3.A, line 300). -/
noncomputable def ecDecode (p : ℝ) {l n : ℕ} (w : Fin l → Bool)
    (vStar : Fin n → Option Bool) (r : Fin n → Bool) : Fin n → Bool :=
  psi w (ecPreDecode p w vStar r)

lemma ecDecode_def (p : ℝ) {l n : ℕ} (w : Fin l → Bool)
    (vStar : Fin n → Option Bool) (r : Fin n → Bool) :
    ecDecode p w vStar r = psi w (ecPreDecode p w vStar r) := rfl

/-! ### Section 3.A Worked Examples for Memory $l = 1$ and $l = 2$ (lines 302–335) -/

/-- Erasure pattern for the first worked example ($l = 1$, lines 308–310), where the 2nd and 8th
transmitted bits (0-indexed positions `1` and `7`) of $v = \phi_{1,0}(x) = 0000111111$ are erased,
yielding $0*00111*11$. -/
def example1ErasureMask : Fin 10 → Bool :=
  ![false, true, false, false, false, false, false, true, false, false]

/-- **Section 3.A Worked Example 1** ($l = 1, w = 0, x = 0000100000, p \in (1/2, 1)$,
lines 302–320):
- At the first erased position (0-indexed `1`), $\nu' = \nu_0^{1,0}(10) = 0$ and $v'_2 = 0$.
- At the second erased position (0-indexed `7`), $\nu' = \nu_0^{1,1}(11) = 2$ and $v'_8 = 1$.
- Both erasures are corrected ($v' = v = 0000111111$) and $\psi_{1,0}(v') = x = 0000100000$. -/
theorem sec3A_example1_memory1 {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1)
    (r : Fin 10 → Bool) :
    let w : Fin 1 → Bool := ![false]
    let v := phi w exampleWordX
    let vStar := ecTransmit v example1ErasureMask
    ecNuPrime w vStar (1 : Fin 10) = 0 ∧
    ecNuPrime w vStar (7 : Fin 10) = 2 ∧
    ecPreDecode p w vStar r = exampleWordPhi1 ∧
    ecDecode p w vStar r = exampleWordX := by
  dsimp only
  have hnu1 :
      ecNuPrime ![false] (ecTransmit (phi ![false] exampleWordX) example1ErasureMask)
        (1 : Fin 10) = 0 := by decide
  have hnu7 :
      ecNuPrime ![false] (ecTransmit (phi ![false] exampleWordX) example1ErasureMask)
        (7 : Fin 10) = 2 := by decide
  have hml0 : ecMLBit p 1 0 = false := by
    rw [Bool.eq_false_iff, Ne, ecMLBit_eq_true_iff hp_half hp1 (by decide)]
    decide
  have hml2 : ecMLBit p 1 2 = true := by
    rw [ecMLBit_eq_true_iff hp_half hp1 (by decide)]
    decide
  have hpre :
      ecPreDecode p ![false] (ecTransmit (phi ![false] exampleWordX) example1ErasureMask) r =
        exampleWordPhi1 := by
    ext i
    fin_cases i
    · rfl
    · change (if ecWindowIntact ![false]
          (ecTransmit (phi ![false] exampleWordX) example1ErasureMask) (1 : Fin 10)
        then ecMLBit p 1 (ecNuPrime ![false]
          (ecTransmit (phi ![false] exampleWordX) example1ErasureMask) (1 : Fin 10))
        else r (1 : Fin 10)) = false
      have hint : ecWindowIntact ![false]
          (ecTransmit (phi ![false] exampleWordX) example1ErasureMask) (1 : Fin 10) = true := by
        decide
      simp [hint, hnu1, hml0]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change (if ecWindowIntact ![false]
          (ecTransmit (phi ![false] exampleWordX) example1ErasureMask) (7 : Fin 10)
        then ecMLBit p 1 (ecNuPrime ![false]
          (ecTransmit (phi ![false] exampleWordX) example1ErasureMask) (7 : Fin 10))
        else r (7 : Fin 10)) = true
      have hint : ecWindowIntact ![false]
          (ecTransmit (phi ![false] exampleWordX) example1ErasureMask) (7 : Fin 10) = true := by
        decide
      simp [hint, hnu7, hml2]
    · rfl
    · rfl
  refine ⟨hnu1, hnu7, hpre, ?_⟩
  unfold ecDecode
  rw [hpre, section2B_examples.2.2.1]

/-- Erasure pattern for the second worked example ($l = 2$, lines 322–335), where the 4th and 8th
transmitted bits (0-indexed positions `3` and `7`) of $v = \phi_{2,00}(x) = 0000110110$ are erased,
yielding $000*110*10$. -/
def example2ErasureMask : Fin 10 → Bool :=
  ![false, false, false, true, false, false, false, true, false, false]

/-- **Section 3.A Worked Example 2** ($l = 2, w = 00, x = 0000100000, p \in (1/2, 1)$,
lines 322–335):
- At the first erased position (0-indexed `3`), $\nu' = \nu_0^{2,00}(111) = 1$ and $v'_4 = 0$.
- At the second erased position (0-indexed `7`), $\nu' = \nu_0^{2,10}(110) = 3$ and $v'_8 = 1$.
- Both erasures are corrected ($v' = v = 0000110110$) and $\psi_{2,00}(v') = x = 0000100000$. -/
theorem sec3A_example2_memory2 {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1)
    (r : Fin 10 → Bool) :
    let w : Fin 2 → Bool := ![false, false]
    let v := phi w exampleWordX
    let vStar := ecTransmit v example2ErasureMask
    ecNuPrime w vStar (3 : Fin 10) = 1 ∧
    ecNuPrime w vStar (7 : Fin 10) = 3 ∧
    ecPreDecode p w vStar r = exampleWordPhi2 ∧
    ecDecode p w vStar r = exampleWordX := by
  dsimp only
  have hnu3 :
      ecNuPrime ![false, false]
        (ecTransmit (phi ![false, false] exampleWordX) example2ErasureMask)
        (3 : Fin 10) = 1 := by decide
  have hnu7 :
      ecNuPrime ![false, false]
        (ecTransmit (phi ![false, false] exampleWordX) example2ErasureMask)
        (7 : Fin 10) = 3 := by decide
  have hml1 : ecMLBit p 2 1 = false := by
    rw [Bool.eq_false_iff, Ne, ecMLBit_eq_true_iff hp_half hp1 (by decide)]
    decide
  have hml3 : ecMLBit p 2 3 = true := by
    rw [ecMLBit_eq_true_iff hp_half hp1 (by decide)]
    decide
  have hpre :
      ecPreDecode p ![false, false]
        (ecTransmit (phi ![false, false] exampleWordX) example2ErasureMask) r =
        exampleWordPhi2 := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change (if ecWindowIntact ![false, false]
          (ecTransmit (phi ![false, false] exampleWordX) example2ErasureMask) (3 : Fin 10)
        then ecMLBit p 2 (ecNuPrime ![false, false]
          (ecTransmit (phi ![false, false] exampleWordX) example2ErasureMask) (3 : Fin 10))
        else r (3 : Fin 10)) = false
      have hint : ecWindowIntact ![false, false]
          (ecTransmit (phi ![false, false] exampleWordX) example2ErasureMask) (3 : Fin 10) =
          true := by decide
      simp [hint, hnu3, hml1]
    · rfl
    · rfl
    · rfl
    · change (if ecWindowIntact ![false, false]
          (ecTransmit (phi ![false, false] exampleWordX) example2ErasureMask) (7 : Fin 10)
        then ecMLBit p 2 (ecNuPrime ![false, false]
          (ecTransmit (phi ![false, false] exampleWordX) example2ErasureMask) (7 : Fin 10))
        else r (7 : Fin 10)) = true
      have hint : ecWindowIntact ![false, false]
          (ecTransmit (phi ![false, false] exampleWordX) example2ErasureMask) (7 : Fin 10) =
          true := by decide
      simp [hint, hnu7, hml3]
    · rfl
    · rfl
  refine ⟨hnu3, hnu7, hpre, ?_⟩
  unfold ecDecode
  rw [hpre, section2B_examples.2.2.2]

/-! ### Claim 1: Hoeffding's Binomial Tail Inequality (Section 3.A, lines 362–367) -/

/-- The binomial upper-tail sum $\sum_{i=k}^m \binom{m}{i} p^i (1 - p)^{m-i}$ equals the real
measure `Bin(m, p).real {i : ℕ | k ≤ i}`. -/
lemma binomial_real_Ici_eq_sum (m k : ℕ) (p : unitInterval) :
    Bin(m, p).real {i : ℕ | k ≤ i} =
      ∑ i ∈ (Finset.range (m + 1)).filter (fun i ↦ k ≤ i),
        (m.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (m - i) := by
  have hInd :
      Bin(m, p).real {i : ℕ | k ≤ i} =
        ∫ i, ({i : ℕ | k ≤ i} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) i ∂Bin(m, p) := by
    rw [integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one]
  rw [hInd, integral_binomial]
  rw [← Nat.range_succ_eq_Iic, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hik : k ≤ i <;> simp [Set.indicator, hik]

/-- **Claim 1 (Hoeffding's inequality)** (Section 3.A, lines 362–367):
Let a sequence $x_1 \dots x_m$ ($m > 0$) be generated by a Bernoulli source $B(p)$ ($p \in [0, 1]$).
Then for any $k \ge m p$,
$$\sum_{i=k}^m \binom{m}{i} p^i (1 - p)^{m-i} \le \exp\left(-2 m (k / m - p)^2\right).$$
Proved directly from Mathlib's sub-Gaussian Hoeffding theorem
`ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` and Hoeffding's lemma
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`. -/
theorem claim1_hoeffding_upper_tail {m k : ℕ} (hm : 0 < m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hkm : (m : ℝ) * p ≤ (k : ℝ)) :
    (∑ i ∈ (Finset.range (m + 1)).filter (fun i ↦ k ≤ i),
        (m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i)) ≤
      Real.exp (-2 * (m : ℝ) * ((k : ℝ) / (m : ℝ) - p) ^ 2) := by
  let pI : unitInterval := ⟨p, hp0, hp1⟩
  rw [← binomial_real_Ici_eq_sum m k pI]
  let μ : Measure (Fin m → ℕ) := Measure.pi fun _ : Fin m ↦ Ber((1 : ℕ), 0, pI)
  let Y : Fin m → (Fin m → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
  let X : Fin m → (Fin m → ℕ) → ℝ := fun i ω ↦ Y i ω - p
  have hProb : IsProbabilityMeasure μ := by infer_instance
  have hIndepY : iIndepFun Y μ := by
    simpa [Y, μ, Function.comp_def] using
      (iIndepFun_eval_pi_bernoulliMeasure (Fin m) pI).comp
        (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hIndepX : iIndepFun X μ :=
    hIndepY.comp (fun _ x ↦ x - p) (fun _ ↦ measurable_id.sub_const p)
  have hSubG : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasSubgaussianMGF (X i) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    intro i _
    have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin m ↦ pI) i
    have hmean : μ[Y i] = p :=
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hlaw
    have hmeas : AEMeasurable (Y i) μ := hlaw.aemeasurable
    have hbdd : ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0 : ℝ) 1 := by
      have hm_set : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
        measurableSet_setOfPred.mp isClosed_Icc.measurableSet
      rw [hlaw.ae_iff hm_set, ae_iff]
      exact bernoulliMeasure_apply_of_notMem_of_notMem pI isClosed_Icc.measurableSet.compl
        (by simp) (by simp)
    have hsub := hasSubgaussianMGF_of_mem_Icc hmeas hbdd
    simpa [X, hmean] using hsub
  have hε : 0 ≤ (k : ℝ) - (m : ℝ) * p := sub_nonneg.mpr hkm
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndepX hSubG hε
  have hsumLaw : HasLaw (fun ω : Fin m → ℕ ↦ ∑ i : Fin m, ω i) Bin(m, pI) μ := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin m) pI
  have hset :
      {ω : Fin m → ℕ | (k : ℝ) - (m : ℝ) * p ≤ ∑ i : Fin m, X i ω} =
        {ω : Fin m → ℕ | k ≤ ∑ i : Fin m, ω i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, X, Y, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sub_le_sub_iff_right, ← Nat.cast_sum, Nat.cast_le]
  rw [hset, hsumLaw.measureReal_eq (p := fun i : ℕ ↦ k ≤ i) .of_discrete] at hhoeff
  refine hhoeff.trans_eq ?_
  congr 1
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnorm : ((∑ _i : Fin m, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ≥0) : ℝ) = (m : ℝ) / 4 := by
    simp only [sub_zero, nnNorm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    ring
  rw [hnorm]
  field_simp [hm_ne]
  ring

/-- **Claim 1 (Lower-Tail Hoeffding Inequality)**:
For any $m > 0$, $p \in [0, 1]$, and $k \le m p$,
$$\sum_{i=0}^k \binom{m}{i} p^i (1 - p)^{m-i} \le \exp\left(-2 m (p - k / m)^2\right).$$ -/
theorem claim1_hoeffding_lower_tail {m k : ℕ} (hm : 0 < m) (hkm_le : k ≤ m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hkm : (k : ℝ) ≤ (m : ℝ) * p) :
    (∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i)) ≤
      Real.exp (-2 * (m : ℝ) * (p - (k : ℝ) / (m : ℝ)) ^ 2) := by
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p1 : 1 - p ≤ 1 := by linarith
  have hmk : (m : ℝ) * (1 - p) ≤ ((m - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkm_le]
    linarith
  have hup := claim1_hoeffding_upper_tail hm h1p0 h1p1 hmk
  have hsum_eq :
      (∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i)) =
        ∑ j ∈ (Finset.range (m + 1)).filter (fun j ↦ m - k ≤ j),
          (m.choose j : ℝ) * (1 - p) ^ j * (1 - (1 - p)) ^ (m - j) := by
    refine Finset.sum_bij (fun i _ ↦ m - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_range] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨m - j, ?_, by omega⟩
      rw [Finset.mem_range]
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      have him : i ≤ m := by omega
      have hsub : m - (m - i) = i := Nat.sub_sub_self him
      rw [Nat.choose_symm him, hsub]
      ring
  rw [hsum_eq]
  refine hup.trans_eq ?_
  congr 1
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Nat.cast_sub hkm_le]
  field_simp [hm_ne]
  ring

end Papers.arxiv_2601_06447
