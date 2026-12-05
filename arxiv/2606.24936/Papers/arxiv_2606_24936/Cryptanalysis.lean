module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammet Karagöz, Nihal Özgür, "A
   Matrix-Based Polyalphabetic Algorithm for Information Encoding and Decoding Using Number
   Sequences", arXiv:2606.24936 (v1), https://arxiv.org/abs/2606.24936v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24936.Sequences
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Hamming

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Statistical Cryptanalysis, Hamming Distance, and Effective Key Space

This module formalizes the mathematical definitions and bounds of Section 3 of Karagöz and
Özgür (`arXiv:2606.24936v1`) under standard Lean axioms:
1. Friedman's Index of Coincidence (`indexOfCoincidence`), its bounds $0 \le \mathrm{I.C.} \le 1$,
   its uniform value $(q - 1)/(c q - 1)$, and the equal-split frequency-flattening identity.
2. Pearson's chi-square goodness-of-fit statistic (`pearsonChiSq`), its nonnegativity, and its
   zero-characterization $O = E$.
3. Base-2 Shannon entropy (`shannonEntropy`), its nonnegativity, its maximum-entropy upper bound
   $H \le \log_2 c$, and its uniform value $H = \log_2 c$.
4. Fixed-length 14-bit binary encoding (`bits14`, `ciphertextBits`), exact binary reconstruction,
   row-wise additive Hamming distance decomposition, upper bound $d_H(C, C') \le 14 M$, and the
   worked XOR weight evaluation $d_H(\mathrm{bits}_{14}(7735), \mathrm{bits}_{14}(3189)) = 4$.
5. Modular evaluation of Leonardo numbers via $Q^n \bmod P$ and the effective key-space upper
   bound $\log_2 |\mathcal{K}_{\mathrm{eff}}| \le 2 b_p - \log_2 b_p$.

## Main declarations

- `Papers.arxiv_2606_24936.indexOfCoincidence`: Friedman's Index of Coincidence.
- `Papers.arxiv_2606_24936.indexOfCoincidence_nonneg`,
  `Papers.arxiv_2606_24936.indexOfCoincidence_le_one`,
  `Papers.arxiv_2606_24936.indexOfCoincidence_uniform`,
  `Papers.arxiv_2606_24936.equal_split_friedman_reduction`: bounds and flattening properties of
  the Index of Coincidence.
- `Papers.arxiv_2606_24936.pearsonChiSq`,
  `Papers.arxiv_2606_24936.pearsonChiSq_nonneg`,
  `Papers.arxiv_2606_24936.pearsonChiSq_eq_zero_iff`: Pearson's $\chi^2$ statistic and its
  characterization of uniformity.
- `Papers.arxiv_2606_24936.shannonEntropy`,
  `Papers.arxiv_2606_24936.shannonEntropy_nonneg`,
  `Papers.arxiv_2606_24936.shannonEntropy_le_logb`,
  `Papers.arxiv_2606_24936.shannonEntropy_uniform`: base-2 Shannon entropy and its bounds
  $0 \le H \le \log_2 c$.
- `Papers.arxiv_2606_24936.bits14`, `Papers.arxiv_2606_24936.ciphertextBits`,
  `Papers.arxiv_2606_24936.sum_bits14_mul_two_pow`,
  `Papers.arxiv_2606_24936.hammingDist_ciphertextBits_eq_sum`,
  `Papers.arxiv_2606_24936.hammingDist_ciphertextBits_le`: 14-bit binary encoding and Hamming
  distance decomposition.
- `Papers.arxiv_2606_24936.leonardo_mod_eq_two_mul_Q_pow_add_one`,
  `Papers.arxiv_2606_24936.primeInterval`,
  `Papers.arxiv_2606_24936.effectiveKeySpace`,
  `Papers.arxiv_2606_24936.card_effectiveKeySpace_le`,
  `Papers.arxiv_2606_24936.logb_card_effectiveKeySpace_le`: effective key space and its
  Prime Number Theorem upper bound $\log_2 |\mathcal{K}_{\mathrm{eff}}| \le 2 b_p - \log_2 b_p$.

## Source correspondence

`Karagoz-Ozgur.tex`:
- `\label{subsec:4a}`, `\label{rem:alphabet-size}`: `indexOfCoincidence`,
  `indexOfCoincidence_nonneg`, `indexOfCoincidence_le_one`, `indexOfCoincidence_uniform`,
  `equal_split_friedman_reduction`, `friedman_example_E_three_vs_two`
- `\label{subsec:4b}`, `\label{eq:chi2}`: `pearsonChiSq`, `pearsonChiSq_nonneg`,
  `pearsonChiSq_eq_zero_iff`
- `\label{subsec:4c}`, `\label{eq:entropy}`: `shannonEntropy`, `shannonEntropy_nonneg`,
  `shannonEntropy_le_logb`, `shannonEntropy_uniform`
- `\label{subsec:avalanche}`: `bits14`, `sum_bits14_mul_two_pow`, `ciphertextBits`,
  `hammingDist_ciphertextBits_eq_sum`, `hammingDist_ciphertextBits_le`,
  `hammingDist_bits14_7735_3189`
- `\label{subsec:keyspace}`, `\label{estimate}`: `two_mul_leonardoQMod_pow_entry_add_one`,
  `leonardo_mod_eq_two_mul_Q_pow_add_one`, `primeInterval`, `effectiveKeySpace`,
  `card_effectiveKeySpace_le`, `logb_card_effectiveKeySpace_le`, `keyspace_example_128`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_24936

/-! ### Index of Coincidence (Friedman test) -/

/-- Friedman's Index of Coincidence $\mathrm{I.C.} = \frac{\sum_{i=1}^c n_i(n_i - 1)}{N(N - 1)}$
for symbol frequencies $n_1, \dots, n_c$ in a ciphertext of total length $N$. -/
@[expose] noncomputable def indexOfCoincidence {c : ℕ} (n : Fin c → ℕ) (N : ℕ) : ℝ :=
  (∑ i : Fin c, (n i : ℝ) * ((n i : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))

/-- Definitional equation for `indexOfCoincidence`. -/
theorem indexOfCoincidence_def {c : ℕ} (n : Fin c → ℕ) (N : ℕ) :
    indexOfCoincidence n N =
      (∑ i : Fin c, (n i : ℝ) * ((n i : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) :=
  rfl

private lemma natCast_mul_sub_one_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    have h1 : (0 : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact mul_nonneg h1 h2

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Nonnegativity $\mathrm{I.C.} \ge 0$ for every frequency vector when $N \ge 2$. -/
theorem indexOfCoincidence_nonneg {c N : ℕ} (hN : 2 ≤ N) (n : Fin c → ℕ) :
    0 ≤ indexOfCoincidence n N := by
  rw [indexOfCoincidence_def]
  have hNR : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ natCast_mul_sub_one_nonneg (n i)) (by nlinarith)

/-- Upper bound $\mathrm{I.C.} \le 1$ whenever $N \ge 2$ and $\sum_{i=1}^c n_i = N$. -/
theorem indexOfCoincidence_le_one {c N : ℕ} (hN : 2 ≤ N) {n : Fin c → ℕ}
    (hsum : ∑ i, n i = N) : indexOfCoincidence n N ≤ 1 := by
  rw [indexOfCoincidence_def]
  have hNR : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hden : 0 < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  rw [div_le_one hden]
  have hsumR : ∑ i : Fin c, (n i : ℝ) = N := by exact_mod_cast hsum
  have hsq : ∑ i : Fin c, (n i : ℝ) ^ 2 ≤ (∑ i : Fin c, (n i : ℝ)) ^ 2 :=
    sum_sq_le_sq_sum_nonneg Finset.univ fun i _ ↦ Nat.cast_nonneg (n i)
  have hnum : ∑ i : Fin c, (n i : ℝ) * ((n i : ℝ) - 1) =
      (∑ i : Fin c, (n i : ℝ) ^ 2) - ∑ i : Fin c, (n i : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hnum, hsumR]
  nlinarith

/-- For a uniform frequency vector $n_i = q$ over $c$ symbols with $N = c q \ge 2$,
$\mathrm{I.C.} = \frac{q - 1}{c q - 1}$. -/
theorem indexOfCoincidence_uniform {c q : ℕ} (hc : 0 < c) (hq : 2 ≤ c * q) :
    indexOfCoincidence (fun _ : Fin c ↦ q) (c * q) = ((q : ℝ) - 1) / ((c * q : ℝ) - 1) := by
  rw [indexOfCoincidence_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hcqR : (2 : ℝ) ≤ (c : ℝ) * (q : ℝ) := by exact_mod_cast hq
  have hden1 : (c : ℝ) * (q : ℝ) - 1 ≠ 0 := by linarith
  have hqR : (q : ℝ) ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hcqR
    linarith
  field_simp

/-- Splitting $N = k m$ occurrences equally across $k \ge 1$ alphabets reduces the Friedman
numerator from $N(N - 1)$ to $k m (m - 1) = k m (k m - 1) - (k - 1) k m^2$. -/
theorem equal_split_friedman_reduction (m k : ℕ) (hk : 1 ≤ k) :
    k * (m * (m - 1)) = k * m * (k * m - 1) - (k - 1) * k * m ^ 2 := by
  cases m with
  | zero => simp
  | succ m' =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.succ_sub_one]
      have hsub : (k' + 1) * (m' + 1) - 1 = k' * m' + k' + m' := by
        ring_nf
        omega
      rw [hsub]
      have hmul : (k' + 1) * (m' + 1) * (k' * m' + k' + m') =
          (k' + 1) * ((m' + 1) * m') + k' * (k' + 1) * (m' + 1) ^ 2 := by ring
      omega

/-- Concrete comparison from Section 3.1 for 54 occurrences of `'E'`: equal split across
3 alphabets gives $3 \cdot 18 \cdot 17 = 918$, versus $2 \cdot 27 \cdot 26 = 1404$ for 2 alphabets.
-/
theorem friedman_example_E_three_vs_two :
    3 * (18 * 17) = 918 ∧ 2 * (27 * 26) = 1404 := by
  decide

/-! ### Pearson's Chi-Square Goodness-of-Fit Statistic -/

/-- Pearson's chi-square goodness-of-fit statistic $\chi^2 = \sum_{i=1}^c \frac{(O_i - E_i)^2}{E_i}$
comparing observed frequencies $O_i$ against expected frequencies $E_i$. -/
@[expose] noncomputable def pearsonChiSq {c : ℕ} (O E : Fin c → ℝ) : ℝ :=
  ∑ i : Fin c, (O i - E i) ^ 2 / E i

/-- Definitional equation for `pearsonChiSq`. -/
theorem pearsonChiSq_def {c : ℕ} (O E : Fin c → ℝ) :
    pearsonChiSq O E = ∑ i : Fin c, (O i - E i) ^ 2 / E i :=
  rfl

/-- Nonnegativity $\chi^2 \ge 0$ whenever all expected frequencies $E_i$ are positive. -/
theorem pearsonChiSq_nonneg {c : ℕ} {O E : Fin c → ℝ} (hE : ∀ i, 0 < E i) :
    0 ≤ pearsonChiSq O E :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hE i).le

/-- When $E_i > 0$ for every $i$, $\chi^2 = 0$ if and only if $O = E$. -/
theorem pearsonChiSq_eq_zero_iff {c : ℕ} {O E : Fin c → ℝ} (hE : ∀ i, 0 < E i) :
    pearsonChiSq O E = 0 ↔ O = E := by
  rw [pearsonChiSq_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ div_nonneg (sq_nonneg _) (hE i).le)]
  simp only [Finset.mem_univ, forall_true_left, div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h
    ext i
    rcases h i with hi | hi
    · exact hi
    · exact absurd hi (hE i).ne'
  · intro h i
    exact Or.inl (congrFun h i)

/-! ### Shannon Entropy -/

/-- Base-2 Shannon entropy $H = -\sum_{i=1}^c p_i \log_2 p_i$ (in bits) of a finite probability
vector $(p_1, \dots, p_c)$, using the standard convention $0 \log_2 0 = 0$. -/
@[expose] noncomputable def shannonEntropy {c : ℕ} (p : Fin c → ℝ) : ℝ :=
  - ∑ i : Fin c, p i * Real.logb 2 (p i)

/-- Definitional equation for `shannonEntropy`. -/
theorem shannonEntropy_def {c : ℕ} (p : Fin c → ℝ) :
    shannonEntropy p = - ∑ i : Fin c, p i * Real.logb 2 (p i) :=
  rfl

/-- Nonnegativity $H \ge 0$ for every vector with $0 \le p_i \le 1$. -/
theorem shannonEntropy_nonneg {c : ℕ} {p : Fin c → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    0 ≤ shannonEntropy p := by
  rw [shannonEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hlog : Real.logb 2 (p i) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (hp0 i) (hp1 i)
  have hmul : p i * Real.logb 2 (p i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp0 i) hlog
  linarith

/-- Gibbs / maximum-entropy upper bound $H \le \log_2 c$ for any probability distribution
$(p_1, \dots, p_c)$ on $c > 0$ symbols. -/
theorem shannonEntropy_le_logb {c : ℕ} (hc : 0 < c) {p : Fin c → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : shannonEntropy p ≤ Real.logb 2 c := by
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogc : Real.logb 2 c = ∑ i : Fin c, p i * Real.logb 2 c := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hrew : shannonEntropy p - Real.logb 2 c =
      ∑ i : Fin c, (- p i * Real.logb 2 (p i) - p i * Real.logb 2 c) := by
    rw [shannonEntropy_def]
    nth_rw 1 [hlogc]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm : ∀ i : Fin c,
      - p i * Real.logb 2 (p i) - p i * Real.logb 2 c ≤ (1 / (c : ℝ) - p i) / Real.log 2 := by
    intro i
    rcases eq_or_lt_of_le (hp0 i) with hi0 | hipos
    · rw [← hi0]
      simp only [neg_zero, zero_mul, sub_zero, sub_self]
      exact div_nonneg (by positivity) hlog2.le
    · have hinv : Real.log (1 / ((c : ℝ) * p i)) ≤ 1 / ((c : ℝ) * p i) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [one_div, Real.log_inv, Real.log_mul hcR.ne' hipos.ne'] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv (div_nonneg hipos.le hlog2.le)
      have hlhs : (p i / Real.log 2) * -(Real.log c + Real.log (p i)) =
          - p i * Real.logb 2 (p i) - p i * Real.logb 2 c := by
        rw [Real.logb, Real.logb]
        ring
      have hrhs : (p i / Real.log 2) * (((c : ℝ) * p i)⁻¹ - 1) =
          (1 / (c : ℝ) - p i) / Real.log 2 := by
        have hpi : p i ≠ 0 := hipos.ne'
        have hcne : (c : ℝ) ≠ 0 := hcR.ne'
        field_simp
      linarith
  have hsum_le : shannonEntropy p - Real.logb 2 c ≤
      ∑ i : Fin c, (1 / (c : ℝ) - p i) / Real.log 2 := by
    rw [hrew]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hzero : ∑ i : Fin c, (1 / (c : ℝ) - p i) / Real.log 2 = 0 := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp [mul_inv_cancel₀ hcR.ne', hsum]
  linarith

/-- For the uniform distribution $p_i = 1 / c$ on $c > 0$ symbols, $H = \log_2 c$. -/
theorem shannonEntropy_uniform {c : ℕ} (hc : 0 < c) :
    shannonEntropy (fun _ : Fin c ↦ (1 : ℝ) / c) = Real.logb 2 c := by
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [shannonEntropy_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
    Real.logb_inv]
  calc
    -((c : ℝ) * ((c : ℝ)⁻¹ * -Real.logb 2 c))
      = ((c : ℝ) * (c : ℝ)⁻¹) * Real.logb 2 c := by ring
    _ = Real.logb 2 c := by rw [mul_inv_cancel₀ hcR, one_mul]

/-! ### 14-Bit Binary Encoding, Hamming Distance, and Avalanche Ratio -/

/-- Fixed-length 14-bit binary representation $x \mapsto (b_0, \dots, b_{13}) \in \{0,1\}^{14}$
with $b_l = \mathrm{testBit}(x, l)$, matching $\lceil \log_2 10159 \rceil = 14$. -/
@[expose] def bits14 (x : ℕ) : Fin 14 → Bool :=
  fun l ↦ x.testBit l.1

/-- Definitional equation for `bits14`. -/
theorem bits14_def (x : ℕ) : bits14 x = fun l : Fin 14 ↦ x.testBit l.1 :=
  rfl

/-- Component evaluation of `bits14`. -/
@[simp, grind =]
theorem bits14_apply (x : ℕ) (l : Fin 14) : bits14 x l = x.testBit l.1 :=
  rfl

private lemma sum_testBit_mul_two_pow (k x : ℕ) :
    (∑ l ∈ Finset.range k, (if x.testBit l then 1 else 0) * 2 ^ l) = x % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.testBit_eq_decide_div_mod_eq, Nat.mod_pow_succ]
    have hmod2 : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases hbit : (x / 2 ^ k) % 2 = 1
    · simp [hbit]
    · have h0 : (x / 2 ^ k) % 2 = 0 := by omega
      simp [h0]

/-- Exact binary reconstruction $x = \sum_{l=0}^{13} b_l 2^l$ for every $x < 2^{14}$. -/
theorem sum_bits14_mul_two_pow {x : ℕ} (hx : x < 2 ^ 14) :
    (∑ l : Fin 14, (if bits14 x l then 1 else 0) * 2 ^ l.1) = x := by
  change (∑ l : Fin 14, (if x.testBit l.1 then 1 else 0) * 2 ^ l.1) = x
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ (if x.testBit l then 1 else 0) * 2 ^ l),
    sum_testBit_mul_two_pow, Nat.mod_eq_of_lt hx]

/-- Row-wise concatenation of the 14-bit representations of $M$ ciphertext entries into a bit
string of length $14 M$ (e.g., $N = 36 \cdot 14 = 504$ for a $4 \times 9$ code matrix). -/
@[expose] def ciphertextBits {M : ℕ} (v : Fin M → ℕ) : Fin (M * 14) → Bool :=
  fun idx ↦ bits14 (v ⟨idx.1 / 14, Nat.div_lt_of_lt_mul (Nat.mul_comm M 14 ▸ idx.2)⟩)
    ⟨idx.1 % 14, Nat.mod_lt _ (by decide)⟩

/-- Definitional equation for `ciphertextBits`. -/
theorem ciphertextBits_def {M : ℕ} (v : Fin M → ℕ) :
    ciphertextBits v = fun idx : Fin (M * 14) ↦
      bits14 (v ⟨idx.1 / 14, Nat.div_lt_of_lt_mul (Nat.mul_comm M 14 ▸ idx.2)⟩)
        ⟨idx.1 % 14, Nat.mod_lt _ (by decide)⟩ :=
  rfl

/-- Component evaluation of `ciphertextBits`. -/
@[simp, grind =]
theorem ciphertextBits_apply {M : ℕ} (v : Fin M → ℕ) (idx : Fin (M * 14)) :
    ciphertextBits v idx =
      bits14 (v ⟨idx.1 / 14, Nat.div_lt_of_lt_mul (Nat.mul_comm M 14 ▸ idx.2)⟩)
        ⟨idx.1 % 14, Nat.mod_lt _ (by decide)⟩ :=
  rfl

private def blockBitEquiv (M : ℕ) : Fin M × Fin 14 ≃ Fin (M * 14) where
  toFun p := ⟨p.1.1 * 14 + p.2.1, by omega⟩
  invFun idx :=
    (⟨idx.1 / 14, Nat.div_lt_of_lt_mul (Nat.mul_comm M 14 ▸ idx.2)⟩,
      ⟨idx.1 % 14, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by
    ext <;> dsimp only <;> omega
  right_inv idx := by
    ext
    dsimp only
    omega

/-- Additive decomposition of ciphertext Hamming distance:
$d_H(C, C') = \sum_{i=1}^M d_H(\mathrm{bits}_{14}(v_i), \mathrm{bits}_{14}(w_i))$. -/
theorem hammingDist_ciphertextBits_eq_sum {M : ℕ} (v w : Fin M → ℕ) :
    hammingDist (ciphertextBits v) (ciphertextBits w) =
      ∑ i : Fin M, hammingDist (bits14 (v i)) (bits14 (w i)) := by
  simp only [hammingDist, Finset.card_filter]
  rw [← Equiv.sum_comp (blockBitEquiv M), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have h1 : (blockBitEquiv M (i, l)).1 / 14 = i.1 := by
    simp only [blockBitEquiv, Equiv.coe_fn_mk]
    omega
  have h2 : (blockBitEquiv M (i, l)).1 % 14 = l.1 := by
    simp only [blockBitEquiv, Equiv.coe_fn_mk]
    omega
  have hfin1 : (⟨(blockBitEquiv M (i, l)).1 / 14,
      Nat.div_lt_of_lt_mul (Nat.mul_comm M 14 ▸ (blockBitEquiv M (i, l)).2)⟩ : Fin M) = i :=
    Fin.ext h1
  have hfin2 : (⟨(blockBitEquiv M (i, l)).1 % 14,
      Nat.mod_lt _ (by decide)⟩ : Fin 14) = l :=
    Fin.ext h2
  simp only [ciphertextBits_apply, hfin1, hfin2]

/-- Maximum Hamming distance bound $d_H(C, C') \le 14 M$. -/
theorem hammingDist_ciphertextBits_le {M : ℕ} (v w : Fin M → ℕ) :
    hammingDist (ciphertextBits v) (ciphertextBits w) ≤ M * 14 := by
  simpa using hammingDist_le_card_fintype (x := ciphertextBits v) (y := ciphertextBits w)

/-- Concrete 14-bit Hamming distance verification from Section 3.5: for $x_1 = 7735$ and
$x_1' = 3189$, $d_H(\mathrm{bits}_{14}(7735), \mathrm{bits}_{14}(3189)) = 4$. -/
theorem hammingDist_bits14_7735_3189 :
    hammingDist (bits14 7735) (bits14 3189) = 4 := by
  decide

/-! ### Effective Key Space Upper Bound -/

private lemma leonardoQMod_pow_eq_map (P n : ℕ) :
    leonardoQMod P ^ n = (leonardoQ ^ n).map (Int.castRingHom (ZMod P)) := by
  change ((Int.castRingHom (ZMod P)).mapMatrix leonardoQ) ^ n =
    (Int.castRingHom (ZMod P)).mapMatrix (leonardoQ ^ n)
  rw [map_pow]

/-- Modular $Q$-matrix entry identity $2 (Q^n \bmod P)_{0,2} + 1 \equiv \mathcal{L}_n \pmod P$
for every $P \in \mathbb{N}$ and $n \ge 2$. -/
theorem two_mul_leonardoQMod_pow_entry_add_one (P : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    2 * ((leonardoQMod P ^ n) 0 2) + 1 = (leonardo n : ZMod P) := by
  have hZ : (2 : ℤ) * ((leonardoQ ^ n) 0 2) = (leonardo n : ℤ) - 1 := by
    have hmat := congrFun (congrFun (two_smul_leonardoQ_pow hn) 0) 2
    simpa [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] using hmat
  have hZ' : (2 : ℤ) * ((leonardoQ ^ n) 0 2) + 1 = (leonardo n : ℤ) := by linarith
  have hP := congrArg (Int.cast : ℤ → ZMod P) hZ'
  rw [leonardoQMod_pow_eq_map]
  simpa [Matrix.map_apply] using hP

/-- Modular evaluation of $\mathcal{L}_{s+2} \bmod P$ via the $(0, 2)$ entry of $Q^{s+2} \bmod P$:
$\mathcal{L}_{s+2} \equiv 2 (Q^{s+2} \bmod P)_{0,2} + 1 \pmod P$. -/
theorem leonardo_mod_eq_two_mul_Q_pow_add_one (P s : ℕ) :
    (leonardo (s + 2) : ZMod P) = 2 * ((leonardoQMod P ^ (s + 2)) 0 2) + 1 :=
  (two_mul_leonardoQMod_pow_entry_add_one P (by omega)).symm

/-- The set of $b_p$-bit primes $p \in [2^{b_p - 1}, 2^{b_p})$. -/
@[expose] def primeInterval (b_p : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ (b_p - 1)) (2 ^ b_p)).filter Nat.Prime

/-- Definitional equation for `primeInterval`. -/
theorem primeInterval_def (b_p : ℕ) :
    primeInterval b_p = (Finset.Ico (2 ^ (b_p - 1)) (2 ^ b_p)).filter Nat.Prime :=
  rfl

/-- Membership characterization for `primeInterval`. -/
@[simp]
theorem mem_primeInterval {b_p p : ℕ} :
    p ∈ primeInterval b_p ↔ 2 ^ (b_p - 1) ≤ p ∧ p < 2 ^ b_p ∧ p.Prime := by
  simp [primeInterval_def, and_assoc]

/-- The effective key space $\mathcal{K}_{\mathrm{eff}}(b_s, b_p)$ consisting of all pairs
$(\mathcal{L}_s \bmod p,\, p)$ as $s$ ranges over $b_s$-bit seeds $[1, 2^{b_s})$ and $p$ ranges
over $b_p$-bit primes. -/
@[expose] def effectiveKeySpace (b_s b_p : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico 1 (2 ^ b_s)) ×ˢ primeInterval b_p).image (fun sp ↦ (leonardo sp.1 % sp.2, sp.2))

/-- Definitional equation for `effectiveKeySpace`. -/
theorem effectiveKeySpace_def (b_s b_p : ℕ) :
    effectiveKeySpace b_s b_p =
      ((Finset.Ico 1 (2 ^ b_s)) ×ˢ primeInterval b_p).image
        (fun sp ↦ (leonardo sp.1 % sp.2, sp.2)) :=
  rfl

/-- Algebraic upper bound $|\mathcal{K}_{\mathrm{eff}}(b_s, b_p)| \le 2^{b_p} \pi_{b_p}$,
since every pair $(\mathcal{L}_s \bmod p, p)$ lies in
$[0, 2^{b_p}) \times \mathrm{primeInterval}(b_p)$. -/
theorem card_effectiveKeySpace_le (b_s b_p : ℕ) :
    (effectiveKeySpace b_s b_p).card ≤ 2 ^ b_p * (primeInterval b_p).card := by
  have hsub : effectiveKeySpace b_s b_p ⊆ Finset.range (2 ^ b_p) ×ˢ primeInterval b_p := by
    intro rp hrp
    rw [effectiveKeySpace_def, Finset.mem_image] at hrp
    obtain ⟨sp, hsp, rfl⟩ := hrp
    rw [Finset.mem_product] at hsp
    obtain ⟨_, hp⟩ := hsp
    rw [mem_primeInterval] at hp
    rw [Finset.mem_product, Finset.mem_range]
    exact ⟨(Nat.mod_lt _ hp.2.2.pos).trans hp.2.1, mem_primeInterval.mpr hp⟩
  calc
    (effectiveKeySpace b_s b_p).card
      ≤ (Finset.range (2 ^ b_p) ×ˢ primeInterval b_p).card := Finset.card_le_card hsub
    _ = 2 ^ b_p * (primeInterval b_p).card := by rw [Finset.card_product, Finset.card_range]

/-- Logarithmic effective key-space upper bound
$\log_2 |\mathcal{K}_{\mathrm{eff}}| \le 2 b_p - \log_2 b_p$ under the Prime Number Theorem
density bound $\pi_{b_p} \le 2^{b_p} / b_p$ for $b_p \ge 2$. -/
theorem logb_card_effectiveKeySpace_le {b_s b_p : ℕ} (hb : 2 ≤ b_p)
    (hne : (effectiveKeySpace b_s b_p).Nonempty)
    (hpnt : ((primeInterval b_p).card : ℝ) ≤ (2 : ℝ) ^ b_p / (b_p : ℝ)) :
    Real.logb 2 ((effectiveKeySpace b_s b_p).card : ℝ) ≤
      2 * (b_p : ℝ) - Real.logb 2 (b_p : ℝ) := by
  have hcard_pos : (0 : ℝ) < ((effectiveKeySpace b_s b_p).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hbp_pos : (0 : ℝ) < (b_p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_le : ((effectiveKeySpace b_s b_p).card : ℝ) ≤
      ((2 : ℝ) ^ b_p * (2 : ℝ) ^ b_p) / (b_p : ℝ) := by
    have h1 : ((effectiveKeySpace b_s b_p).card : ℝ) ≤
        (2 : ℝ) ^ b_p * ((primeInterval b_p).card : ℝ) := by
      exact_mod_cast card_effectiveKeySpace_le b_s b_p
    have h2 : (2 : ℝ) ^ b_p * ((primeInterval b_p).card : ℝ) ≤
        (2 : ℝ) ^ b_p * ((2 : ℝ) ^ b_p / (b_p : ℝ)) :=
      mul_le_mul_of_nonneg_left hpnt (by positivity)
    linarith [show (2 : ℝ) ^ b_p * ((2 : ℝ) ^ b_p / (b_p : ℝ)) =
      ((2 : ℝ) ^ b_p * (2 : ℝ) ^ b_p) / (b_p : ℝ) by ring]
  have hlog_le : Real.logb 2 ((effectiveKeySpace b_s b_p).card : ℝ) ≤
      Real.logb 2 (((2 : ℝ) ^ b_p * (2 : ℝ) ^ b_p) / (b_p : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) hcard_pos hcard_le
  rw [Real.logb_div (by positivity) hbp_pos.ne',
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at hlog_le
  linarith

/-- Concrete security-parameter evaluation from Section 3.6: for $b_p = 128$,
$2 b_p - \log_2 b_p = 256 - 7 = 249$. -/
theorem keyspace_example_128 :
    2 * (128 : ℝ) - Real.logb 2 128 = 249 := by
  have h128 : (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
  rw [h128, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

end Papers.arxiv_2606_24936
