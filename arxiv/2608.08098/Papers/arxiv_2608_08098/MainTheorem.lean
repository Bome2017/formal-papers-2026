module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pascal Jelinek, "Binomial coefficients coprime to 6", arXiv:2608.08098 (2026-08-08),
https://arxiv.org/abs/2608.08098. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2608.08098/README.md. -/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Papers.arxiv_2608_08098.LucasAndStein

import PaperLib.NumberTheory.Analytic.ErdosTuran
import Papers.arxiv_2608_08098.KorobovBound

/-!
# Binomial Coefficients Coprime to $6$: Character Sums and Log-Saving Upper Bound

Formalization of the main theorem and proof of Section 2 (together with the Chinese Remainder
Theorem corollary for $\gcd(\binom{n}{m}, 6) = 3$ from Section 1) of Pascal Jelinek,
*Binomial coefficients coprime to 6*, arXiv:2608.08098:

1. **Binary digit sums and odd binomial identities**: row count $2^{s_2(n)}$ of odd binomial
   coefficients (`Nat.card_filter_odd_choose_eq_two_pow_sum_digits`), dyadic total
   $\mathrm{binomNonDivCount}(2, 2^L) = 3^L$ (`Nat.binomNonDivCount_two_pow_eq_three_pow`), and
   the explicit binary digit-tuple sum identity
   (`Nat.sum_prod_choose_digits_eq_binomNonDivCount_two_pow`).
2. **Character orthogonality and binomial folding modulo $3^k$**: definition
   `Nat.oddBinomResidueCount` counting odd $\binom{n}{m}$ with $0 \le m \le n < 2^L$ in prescribed
   residue classes modulo $3^k$, its exact additive-character product formula
   (`Nat.oddBinomResidueCount_eq_char_sum`), and isolation of the main term $3^L / 3^{2k}$
   (`Nat.oddBinomResidueCount_sub_main_eq_char_sum`).
3. **Middle-third norm bound and residue equidistribution**: pointwise norm bound
   $\|1 + e(c / 3^k) + z_2\| \le \sqrt{7}$ when $(c \bmod 3^k) \in [3^{k-1}, 2 \cdot 3^{k-1}]$
   (`CircleMethod.norm_one_add_stdExp_le_sqrt_seven`), non-principal sum estimate
   $\le \sqrt{7}^{L/4} 3^{3L/4} = o(3^{0.99 L})$ (`Nat.sum_erase_zero_prod_norm_le`,
   `Nat.abs_oddBinomResidueCount_sub_le`, `Nat.sqrt_seven_quarter_mul_three_three_quarters_lt`,
   `Nat.isLittleO_sqrt_seven_three_pow`).
4. **Admissible base-$3$ residue pairs, main log-saving theorem, and CRT corollary**: exact count
   $6^k$ of base-$3$ admissible residue pairs (`Nat.card_filter_not_dvd_three_choose_eq_six_pow`),
   dyadic scale bound (`Nat.binomCoprimeCount_six_le_of_scale`), counterexample at $N = 1$
   (`Nat.not_exists_const_binomCoprimeCount_six_at_one`), uniform $N \ge 2$ and asymptotic
   `=O[Filter.atTop]` log-saving bounds (`Nat.exists_const_binomCoprimeCount_six_le`,
   `Nat.isBigO_binomCoprimeCount_six`), and exact order of magnitude for
   $\gcd(\binom{n}{m}, 6) = 3$ (`Nat.binomGcdEqCount_six_three_of_le_three`,
   `Nat.binomGcdEqCount_six_three_bounds`).

## Main declarations

- `Nat.oddBinomResidueCount`: count of odd $\binom{n}{m}$ ($0 \le m \le n < 2^L$) in residue
  classes $(r_1, r_2) \bmod 3^k$.
- `Nat.card_filter_odd_choose_eq_two_pow_sum_digits`,
  `Nat.binomNonDivCount_two_pow_eq_three_pow`,
  `Nat.sum_prod_choose_digits_eq_binomNonDivCount_two_pow`: binary digit-sum and dyadic odd
  binomial identities.
- `Nat.oddBinomResidueCount_eq_char_sum`, `Nat.oddBinomResidueCount_sub_main_eq_char_sum`:
  character-orthogonality product formula and main-term separation.
- `CircleMethod.norm_one_add_stdExp_le_sqrt_seven`, `Nat.sum_erase_zero_prod_norm_le`,
  `Nat.abs_oddBinomResidueCount_sub_le`, `Nat.sqrt_seven_quarter_mul_three_three_quarters_lt`,
  `Nat.isLittleO_sqrt_seven_three_pow`: middle-third factor bound and error-term decay.
- `Nat.card_filter_not_dvd_three_choose_eq_six_pow`, `Nat.binomCoprimeCount_six_le_of_scale`:
  base-$3$ residue filtering.
- `Nat.not_exists_const_binomCoprimeCount_six_at_one`,
  `Nat.exists_const_binomCoprimeCount_six_le`, `Nat.isBigO_binomCoprimeCount_six`: boundary
  refutation at $N = 1$ and repaired log-saving bounds for binomial coefficients coprime to $6$.
- `Nat.binomGcdEqCount_six_three_of_le_three`, `Nat.binomGcdEqCount_six_three_bounds`: sharp
  threshold and order of magnitude for $\gcd(\binom{n}{m}, 6) = 3$.

## Source correspondence

- `main.tex`:
  - Section 1, line 80: `Nat.binomGcdEqCount_six_three_of_le_three`,
    `Nat.binomGcdEqCount_six_three_bounds`.
  - Section 1, `\label{thm_new}` (lines 92–98) and Section 2 (lines 227–240):
    `Nat.not_exists_const_binomCoprimeCount_six_at_one`,
    `Nat.exists_const_binomCoprimeCount_six_le`, `Nat.isBigO_binomCoprimeCount_six`,
    `Nat.card_filter_not_dvd_three_choose_eq_six_pow`, `Nat.binomCoprimeCount_six_le_of_scale`.
  - Section 2, lines 124–140 (`\label{eq_startpoint}`):
    `Nat.card_filter_odd_choose_eq_two_pow_sum_digits`,
    `Nat.binomNonDivCount_two_pow_eq_three_pow`,
    `Nat.sum_prod_choose_digits_eq_binomNonDivCount_two_pow`.
  - Section 2, lines 143–174: `Nat.oddBinomResidueCount`, `Nat.oddBinomResidueCount_eq_char_sum`,
    `Nat.oddBinomResidueCount_sub_main_eq_char_sum`.
  - Section 2, lines 210–226: `CircleMethod.norm_one_add_stdExp_le_sqrt_seven`,
    `Nat.sum_erase_zero_prod_norm_le`, `Nat.abs_oddBinomResidueCount_sub_le`,
    `Nat.sqrt_seven_quarter_mul_three_three_quarters_lt`, `Nat.isLittleO_sqrt_seven_three_pow`.
-/

public section

namespace Papers.arxiv_2608_08098

namespace Nat

/-! ### 1. Binary Digit Sum & Odd Binomial Identities -/

/-- Number of pairs $(n, m)$ with $0 \le m \le n < 2^L$ such that $\binom{n}{m}$ is odd,
$n \equiv r_1 \pmod{3^k}$, and $m \equiv r_2 \pmod{3^k}$. -/
def oddBinomResidueCount (L k r₁ r₂ : ℕ) : ℕ :=
  ((Finset.range (2 ^ L) ×ˢ Finset.range (2 ^ L)).filter fun nm ↦
    nm.2 ≤ nm.1 ∧ Odd (nm.1.choose nm.2) ∧
      nm.1 % 3 ^ k = r₁ % 3 ^ k ∧ nm.2 % 3 ^ k = r₂ % 3 ^ k).card

theorem oddBinomResidueCount_def (L k r₁ r₂ : ℕ) :
    oddBinomResidueCount L k r₁ r₂ =
      ((Finset.range (2 ^ L) ×ˢ Finset.range (2 ^ L)).filter fun nm ↦
        nm.2 ≤ nm.1 ∧ Odd (nm.1.choose nm.2) ∧
          nm.1 % 3 ^ k = r₁ % 3 ^ k ∧ nm.2 % 3 ^ k = r₂ % 3 ^ k).card := by rfl

@[simp, grind =]
theorem oddBinomResidueCount_zero_left (k r₁ r₂ : ℕ) :
    oddBinomResidueCount 0 k r₁ r₂ = if r₁ % 3 ^ k = 0 ∧ r₂ % 3 ^ k = 0 then 1 else 0 := by
  rw [oddBinomResidueCount_def, show Finset.range (2 ^ 0) ×ˢ Finset.range (2 ^ 0) = {(0, 0)} by
    decide, Finset.filter_singleton]
  rcases eq_or_ne (r₁ % 3 ^ k) 0 with h1 | h1 <;>
    rcases eq_or_ne (r₂ % 3 ^ k) 0 with h2 | h2 <;> simp [h1, h2, Ne.symm]

/-- The number of odd binomial coefficients $\binom{n}{m}$ with $0 \le m \le n < 2^L$ equals
$3^L$. -/
@[simp, grind =]
theorem binomNonDivCount_two_pow_eq_three_pow (L : ℕ) :
    binomNonDivCount 2 (2 ^ L) = 3 ^ L := by
  simpa using Prime.binomNonDivCount_prime_pow Nat.prime_two L

private lemma odd_choose_iff_not_two_dvd (n m : ℕ) : Odd (n.choose m) ↔ ¬ 2 ∣ n.choose m := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]

private lemma card_product_filter_le_eq_sum_range (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    ((Finset.range N ×ˢ Finset.range N).filter fun nm ↦ nm.2 ≤ nm.1 ∧ P nm.1 nm.2).card =
      ∑ n ∈ Finset.range N, ((Finset.range (n + 1)).filter fun m ↦ P n m).card := by
  let S := (Finset.range N).sigma fun n ↦ (Finset.range (n + 1)).filter fun m ↦ P n m
  rw [show (∑ n ∈ Finset.range N, ((Finset.range (n + 1)).filter fun m ↦ P n m).card) =
    S.card from (Finset.card_sigma _ _).symm]
  refine Finset.card_bij (fun nm _ ↦ ⟨nm.1, nm.2⟩) ?_ ?_ ?_
  · rintro ⟨n, m⟩ hnm; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hnm
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hnm.1.1,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hnm.2.1), hnm.2.2⟩⟩
  · rintro ⟨n₁, m₁⟩ _ ⟨n₂, m₂⟩ _ h; rw [Sigma.ext_iff] at h; rcases h with ⟨rfl, he⟩; cases he; rfl
  · rintro ⟨n, m⟩ hnm; simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hnm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp hnm.2.1
    exact ⟨(n, m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hnm.1, Finset.mem_range.mpr (hmn.trans_lt hnm.1)⟩,
      hmn, hnm.2.2⟩, rfl⟩

private lemma card_product_filter_le_odd_eq_binomNonDivCount (N : ℕ) :
    ((Finset.range N ×ˢ Finset.range N).filter fun nm ↦
      nm.2 ≤ nm.1 ∧ Odd (nm.1.choose nm.2)).card = binomNonDivCount 2 N := by
  rw [card_product_filter_le_eq_sum_range N (fun n m ↦ Odd (n.choose m)), binomNonDivCount_def]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg Finset.card
    (Finset.filter_congr fun m _ ↦ odd_choose_iff_not_two_dvd n m)

@[simp, grind =]
theorem oddBinomResidueCount_zero_mod (L r₁ r₂ : ℕ) :
    oddBinomResidueCount L 0 r₁ r₂ = 3 ^ L := by
  rw [oddBinomResidueCount_def]
  have hcongr : ((Finset.range (2 ^ L) ×ˢ Finset.range (2 ^ L)).filter fun nm ↦
      nm.2 ≤ nm.1 ∧ Odd (nm.1.choose nm.2) ∧ nm.1 % 3 ^ 0 = r₁ % 3 ^ 0 ∧
        nm.2 % 3 ^ 0 = r₂ % 3 ^ 0) =
      (Finset.range (2 ^ L) ×ˢ Finset.range (2 ^ L)).filter fun nm ↦
        nm.2 ≤ nm.1 ∧ Odd (nm.1.choose nm.2) :=
    Finset.filter_congr fun _ _ ↦ by simp [Nat.mod_one]
  rw [hcongr, card_product_filter_le_odd_eq_binomNonDivCount, binomNonDivCount_two_pow_eq_three_pow]

/-- For every $n \in \mathbb{N}$, the number of integers $0 \le m \le n$ with $\binom{n}{m}$ odd
equals $2^{s_2(n)}$, where $s_2(n)$ is the sum of the base-$2$ digits of $n$. -/
theorem card_filter_odd_choose_eq_two_pow_sum_digits (n : ℕ) :
    ((Finset.range (n + 1)).filter fun m ↦ Odd (n.choose m)).card =
      2 ^ (Nat.digits 2 n).sum := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [Finset.filter_singleton]
    · let q := n / 2; let r := n % 2
      have hq_lt : q < n := Nat.div_lt_self hn_pos (by decide)
      have hr_lt : r < 2 := Nat.mod_lt n (by decide)
      have hdig : Nat.digits 2 n = r :: Nat.digits 2 q := Nat.digits_def' (by decide) hn_pos
      have hbij : ((Finset.range (n + 1)).filter fun m ↦ Odd (n.choose m)).card =
          (((Finset.range (q + 1)).filter fun t ↦ Odd (q.choose t)) ×ˢ
            Finset.range (r + 1)).card := by
        refine Finset.card_bij (fun m _ ↦ (m / 2, m % 2)) ?_ ?_ ?_
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_range, odd_choose_iff_not_two_dvd,
            Prime.not_dvd_choose_iff_digits_le Nat.prime_two] at hm
          have h0 : m % 2 ≤ r := by simpa using hm.2 0
          have hq_ndvd : ¬ 2 ∣ q.choose (m / 2) :=
            (Prime.not_dvd_choose_iff_digits_le Nat.prime_two).mpr fun j ↦ by
              simpa [pow_succ', ← Nat.div_div_eq_div_mul] using hm.2 (j + 1)
          have hmq : m / 2 ≤ q := by
            by_contra hgt
            exact hq_ndvd (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgt) ▸ dvd_zero 2)
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmq),
              (odd_choose_iff_not_two_dvd _ _).mpr hq_ndvd⟩,
            Finset.mem_range.mpr (Nat.lt_succ_of_le h0)⟩
        · intro m₁ _ m₂ _ heq; simp only [Prod.mk.injEq] at heq
          rw [← Nat.div_add_mod m₁ 2, ← Nat.div_add_mod m₂ 2, heq.1, heq.2]
        · rintro ⟨t, u⟩ htu
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range,
            odd_choose_iff_not_two_dvd, Prime.not_dvd_choose_iff_digits_le Nat.prime_two] at htu
          have hu_le : u ≤ r := Nat.lt_succ_iff.mp htu.2
          have hu2 : u < 2 := hu_le.trans_lt hr_lt
          have hmn : 2 * t + u ≤ n := by
            have hn_eq : n = 2 * q + r := (Nat.div_add_mod n 2).symm
            have ht_le : t ≤ q := Nat.lt_succ_iff.mp htu.1.1; omega
          refine ⟨2 * t + u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmn),
            (odd_choose_iff_not_two_dvd _ _).mpr
              ((Prime.not_dvd_choose_iff_digits_le Nat.prime_two).mpr fun i ↦ ?_)⟩, ?_⟩
          · cases i with
            | zero => simpa [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hu2] using hu_le
            | succ j =>
              rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
                Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt hu2, add_zero]
              exact htu.1.2 j
          · simp [Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt hu2,
              Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hu2]
      have hr_card : (Finset.range (r + 1)).card = 2 ^ r := by
        rw [Finset.card_range]; interval_cases r <;> rfl
      rw [hbij, Finset.card_product, ih q hq_lt, hr_card, hdig, List.sum_cons, pow_add, mul_comm]

/-- Explicit binary digit-tuple sum identity (`\label{eq_startpoint}`) for the number of odd
binomial coefficients $\binom{n}{m}$ with $0 \le m \le n < 2^L$. -/
theorem sum_prod_choose_digits_eq_binomNonDivCount_two_pow (L : ℕ) :
    (∑ f : Fin L → Fin 2, ∏ i : Fin L, ∑ m ≤ (f i).val, ((f i).val).choose m) =
      binomNonDivCount 2 (2 ^ L) := by
  have hinner : ∀ d : Fin 2, (∑ m ≤ d.val, d.val.choose m) = 2 ^ d.val := fun d ↦ by
    fin_cases d <;> decide
  simp_rw [hinner]
  rw [← Fintype.prod_sum (fun (_ : Fin L) (d : Fin 2) ↦ 2 ^ d.val)]
  simp [show (∑ d : Fin 2, 2 ^ d.val) = 3 by decide]

/-! ### 2. Character Orthogonality & Binomial Folding Modulo $3^k$ -/

private def digitPairN (d : Fin 3) : ℕ := if d.val = 0 then 0 else 1
private def digitPairM (d : Fin 3) : ℕ := if d.val = 2 then 1 else 0
private def binaryEval (L : ℕ) (f : Fin L → ℕ) : ℕ := ∑ i : Fin L, f i * 2 ^ i.val
private def packDigitPair (a b : ℕ) : Fin 3 := if a = 0 then 0 else if b = 0 then 1 else 2

private lemma binaryEval_lt {L : ℕ} {f : Fin L → ℕ} (hf : ∀ i, f i < 2) :
    binaryEval L f < 2 ^ L := by
  induction L with
  | zero => simp [binaryEval]
  | succ L ih =>
    rw [binaryEval, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one]
    have htail : ∑ x : Fin L, f x.succ * 2 ^ (x.succ).val =
        2 * binaryEval L (fun x ↦ f x.succ) := by
      rw [binaryEval, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [Fin.val_succ, pow_succ']; ring
    have h0 := hf 0; have hrec := ih (fun x ↦ hf x.succ)
    rw [htail, pow_succ']; omega

private lemma binaryEval_digit {L : ℕ} {f : Fin L → ℕ} (hf : ∀ i, f i < 2) (i : Fin L) :
    binaryEval L f / 2 ^ i.val % 2 = f i := by
  induction L with
  | zero => exact Fin.elim0 i
  | succ L ih =>
    have hsplit : binaryEval (L + 1) f = f 0 + 2 * binaryEval L (fun x ↦ f x.succ) := by
      rw [binaryEval, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, binaryEval,
        Finset.mul_sum]
      refine congrArg (f 0 + ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
      rw [Fin.val_succ, pow_succ']; ring
    rw [hsplit]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.div_eq_of_lt (hf 0), zero_add]
      exact ih (fun x ↦ hf x.succ) j

private lemma binaryEval_of_digits {L n : ℕ} (hn : n < 2 ^ L) :
    binaryEval L (fun i ↦ n / 2 ^ i.val % 2) = n := by
  induction L generalizing n with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at hn; subst hn; simp [binaryEval]
  | succ L ih =>
    rw [binaryEval, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Nat.div_one, mul_one]
    have htail : (∑ x : Fin L, (n / 2 ^ (x.succ).val % 2) * 2 ^ (x.succ).val) =
        2 * binaryEval L (fun x ↦ (n / 2) / 2 ^ x.val % 2) := by
      rw [binaryEval, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]; ring
    rw [htail, ih (Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])), Nat.mod_add_div]

private lemma digitPair_lt_two (d : Fin 3) : digitPairN d < 2 ∧ digitPairM d < 2 := by
  fin_cases d <;> decide

private lemma digitPair_le (d : Fin 3) : digitPairM d ≤ digitPairN d := by
  fin_cases d <;> decide

private lemma packDigitPair_spec {a b : ℕ} (ha : a < 2) (hb : b ≤ a) :
    digitPairN (packDigitPair a b) = a ∧ digitPairM (packDigitPair a b) = b := by
  interval_cases a <;> interval_cases b <;> decide

private lemma stdExp_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    CircleMethod.stdExp (∑ i ∈ s, g i) = ∏ i ∈ s, CircleMethod.stdExp (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, CircleMethod.stdExp_add, ih, Finset.prod_insert ha]

private lemma indicator_mod_eq_char_sum {M : ℕ} (hM : 0 < M) (x r : ℕ) :
    (if x % M = r % M then (1 : ℂ) else 0) =
      (1 / (M : ℂ)) *
        ∑ a ∈ Finset.range M, CircleMethod.stdExp (((a : ℝ) * ((x : ℝ) - (r : ℝ))) / M) := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have horth := CircleMethod.sum_range_stdExp_int_mul_div M ((x : ℤ) - (r : ℤ))
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at horth; rw [horth]
  by_cases hmod : x % M = r % M
  · have hdvd : (M : ℤ) ∣ (x : ℤ) - (r : ℤ) := Int.dvd_of_emod_eq_zero <| by
      have hmodZ : (x : ℤ) % (M : ℤ) = (r : ℤ) % (M : ℤ) := by exact_mod_cast hmod
      rw [Int.sub_emod, hmodZ, sub_self, Int.zero_emod]
    simp [hmod, hdvd, hM_ne]
  · have hndvd : ¬ ((M : ℤ) ∣ (x : ℤ) - (r : ℤ)) := fun ⟨q, hq⟩ ↦ hmod <| by
      have hx_eq : (x : ℤ) = (r : ℤ) + q * (M : ℤ) := by linarith
      have hmodZ : (x : ℤ) % (M : ℤ) = (r : ℤ) % (M : ℤ) := by
        rw [hx_eq, Int.add_mul_emod_self_right]
      exact Int.ofNat.inj hmodZ
    simp [hmod, hndvd]

private lemma oddBinomResidueCount_eq_sum_digit_tuples (L k r₁ r₂ : ℕ) :
    (oddBinomResidueCount L k r₁ r₂ : ℂ) =
      ∑ t : Fin L → Fin 3,
        (if binaryEval L (fun i ↦ digitPairN (t i)) % 3 ^ k = r₁ % 3 ^ k then (1 : ℂ) else 0) *
          (if binaryEval L (fun i ↦ digitPairM (t i)) % 3 ^ k = r₂ % 3 ^ k
            then (1 : ℂ) else 0) := by
  let M : ℕ := 3 ^ k
  let D : Finset (ℕ × ℕ) := (Finset.range (2 ^ L) ×ˢ Finset.range (2 ^ L)).filter
    fun nm ↦ nm.2 ≤ nm.1 ∧ Odd (nm.1.choose nm.2)
  have hcount : (oddBinomResidueCount L k r₁ r₂ : ℂ) =
      ∑ nm ∈ D, (if nm.1 % M = r₁ % M then (1 : ℂ) else 0) *
        (if nm.2 % M = r₂ % M then (1 : ℂ) else 0) := by
    rw [oddBinomResidueCount_def]
    have hfilt : ((Finset.range (2 ^ L) ×ˢ Finset.range (2 ^ L)).filter fun nm ↦
        nm.2 ≤ nm.1 ∧ Odd (nm.1.choose nm.2) ∧ nm.1 % M = r₁ % M ∧ nm.2 % M = r₂ % M) =
        D.filter (fun nm ↦ nm.1 % M = r₁ % M ∧ nm.2 % M = r₂ % M) := by
      ext nm; simp only [D, Finset.mem_filter]; tauto
    rw [show 3 ^ k = M from rfl, hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun nm _ ↦ ?_
    by_cases h1 : nm.1 % M = r₁ % M <;> by_cases h2 : nm.2 % M = r₂ % M <;> simp [h1, h2]
  rw [hcount]; symm
  refine Finset.sum_bij (fun t _ ↦
    (binaryEval L (fun i ↦ digitPairN (t i)), binaryEval L (fun i ↦ digitPairM (t i))))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t _
    have hn_lt := binaryEval_lt (fun i ↦ (digitPair_lt_two (t i)).1)
    have hm_lt := binaryEval_lt (fun i ↦ (digitPair_lt_two (t i)).2)
    have hmn : binaryEval L (fun i ↦ digitPairM (t i)) ≤
        binaryEval L (fun i ↦ digitPairN (t i)) :=
      Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (digitPair_le (t i))
    have hndvd : ¬ 2 ∣ (binaryEval L (fun i ↦ digitPairN (t i))).choose
        (binaryEval L (fun i ↦ digitPairM (t i))) := by
      rw [Prime.not_dvd_choose_iff_digits_le Nat.prime_two]; intro j
      rcases lt_or_ge j L with hj | hj
      · let idx : Fin L := ⟨j, hj⟩
        have h1 := binaryEval_digit (fun i ↦ (digitPair_lt_two (t i)).2) idx
        have h2 := binaryEval_digit (fun i ↦ (digitPair_lt_two (t i)).1) idx
        simpa [idx] using h1.trans_le ((digitPair_le (t idx)).trans_eq h2.symm)
      · rw [Nat.div_eq_of_lt (hm_lt.trans_le (Nat.pow_le_pow_right (by decide) hj)), Nat.zero_mod]
        exact Nat.zero_le _
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hn_lt, Finset.mem_range.mpr hm_lt⟩,
      hmn, (odd_choose_iff_not_two_dvd _ _).mpr hndvd⟩
  · intro t₁ _ t₂ _ heq; simp only [Prod.mk.injEq] at heq; funext i
    have eqN : digitPairN (t₁ i) = digitPairN (t₂ i) := by
      rw [← binaryEval_digit (fun x ↦ (digitPair_lt_two (t₁ x)).1) i,
        ← binaryEval_digit (fun x ↦ (digitPair_lt_two (t₂ x)).1) i, heq.1]
    have eqM : digitPairM (t₁ i) = digitPairM (t₂ i) := by
      rw [← binaryEval_digit (fun x ↦ (digitPair_lt_two (t₁ x)).2) i,
        ← binaryEval_digit (fun x ↦ (digitPair_lt_two (t₂ x)).2) i, heq.2]
    have hi1 := (t₁ i).isLt; have hi2 := (t₂ i).isLt
    ext; dsimp [digitPairN, digitPairM] at eqN eqM; split_ifs at eqN eqM <;> omega
  · rintro ⟨n, m⟩ hnm
    simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      odd_choose_iff_not_two_dvd, Prime.not_dvd_choose_iff_digits_le Nat.prime_two] at hnm
    let t : Fin L → Fin 3 := fun i ↦ packDigitPair (n / 2 ^ i.val % 2) (m / 2 ^ i.val % 2)
    have ht_spec : ∀ i : Fin L, digitPairN (t i) = n / 2 ^ i.val % 2 ∧
        digitPairM (t i) = m / 2 ^ i.val % 2 := fun i ↦
      packDigitPair_spec (Nat.mod_lt _ (by decide)) (hnm.2.2 i.val)
    refine ⟨t, Finset.mem_univ _, Prod.ext ?_ ?_⟩
    · simp_rw [(ht_spec _).1]; exact binaryEval_of_digits hnm.1.1
    · simp_rw [(ht_spec _).2]; exact binaryEval_of_digits hnm.1.2

/-- Exact character-orthogonality and binomial-folding formula for `Nat.oddBinomResidueCount`:
for all $L, k, r_1, r_2 \in \mathbb{N}$,
$$\mathrm{oddBinomResidueCount}(L, k, r_1, r_2) = \frac{1}{3^{2k}}
\sum_{a, b < 3^k} e\!\left(-\frac{a r_1 + b r_2}{3^k}\right)
\prod_{i < L} \left(1 + e\!\left(\frac{a 2^i}{3^k}\right) +
e\!\left(\frac{(a + b) 2^i}{3^k}\right)\right).$$ -/
theorem oddBinomResidueCount_eq_char_sum (L k r₁ r₂ : ℕ) :
    (oddBinomResidueCount L k r₁ r₂ : ℂ) =
      (1 / (3 ^ (2 * k) : ℂ)) *
        ∑ a ∈ Finset.range (3 ^ k), ∑ b ∈ Finset.range (3 ^ k),
          CircleMethod.stdExp (-((a * r₁ + b * r₂ : ℕ) : ℝ) / (3 ^ k : ℕ)) *
            ∏ i ∈ Finset.range L,
              (1 + CircleMethod.stdExp (((a * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ)) +
                CircleMethod.stdExp ((((a + b) * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ))) := by
  let M : ℕ := 3 ^ k
  have hM_pos : 0 < M := pow_pos (by decide) k
  rw [oddBinomResidueCount_eq_sum_digit_tuples, show 3 ^ k = M from rfl]
  simp_rw [indicator_mod_eq_char_sum hM_pos]
  have hM_sq : (1 / (M : ℂ)) * (1 / (M : ℂ)) = 1 / (3 ^ (2 * k) : ℂ) := by
    dsimp [M]; push_cast; rw [one_div_mul_one_div, ← pow_add, two_mul]
  have hpull :
      (∑ t : Fin L → Fin 3,
        ((1 / (M : ℂ)) * ∑ a ∈ Finset.range M,
          CircleMethod.stdExp (((a : ℝ) * ((binaryEval L (fun i ↦ digitPairN (t i)) : ℝ) -
            (r₁ : ℝ))) / M)) *
        ((1 / (M : ℂ)) * ∑ b ∈ Finset.range M,
          CircleMethod.stdExp (((b : ℝ) * ((binaryEval L (fun i ↦ digitPairM (t i)) : ℝ) -
            (r₂ : ℝ))) / M))) =
      (1 / (3 ^ (2 * k) : ℂ)) * ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
        CircleMethod.stdExp (-((a * r₁ + b * r₂ : ℕ) : ℝ) / M) *
          ∑ t : Fin L → Fin 3, CircleMethod.stdExp
            (((a : ℝ) * (binaryEval L (fun i ↦ digitPairN (t i)) : ℝ) +
              (b : ℝ) * (binaryEval L (fun i ↦ digitPairM (t i)) : ℝ)) / M) := by
    have h1 : ∀ t : Fin L → Fin 3,
        ((1 / (M : ℂ)) * ∑ a ∈ Finset.range M,
          CircleMethod.stdExp (((a : ℝ) * ((binaryEval L (fun i ↦ digitPairN (t i)) : ℝ) -
            (r₁ : ℝ))) / M)) *
        ((1 / (M : ℂ)) * ∑ b ∈ Finset.range M,
          CircleMethod.stdExp (((b : ℝ) * ((binaryEval L (fun i ↦ digitPairM (t i)) : ℝ) -
            (r₂ : ℝ))) / M)) =
        (1 / (3 ^ (2 * k) : ℂ)) * ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
          CircleMethod.stdExp (-((a * r₁ + b * r₂ : ℕ) : ℝ) / M) * CircleMethod.stdExp
            (((a : ℝ) * (binaryEval L (fun i ↦ digitPairN (t i)) : ℝ) +
              (b : ℝ) * (binaryEval L (fun i ↦ digitPairM (t i)) : ℝ)) / M) := fun t ↦ by
      rw [mul_mul_mul_comm, hM_sq, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]; congr 1; push_cast; ring
    simp_rw [h1, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hpull]; congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ congrArg (_ * ·) ?_
  have hfold : ∀ t : Fin L → Fin 3,
      CircleMethod.stdExp (((a : ℝ) * (binaryEval L (fun i ↦ digitPairN (t i)) : ℝ) +
        (b : ℝ) * (binaryEval L (fun i ↦ digitPairM (t i)) : ℝ)) / M) =
      ∏ i : Fin L, CircleMethod.stdExp
        ((((a * digitPairN (t i) + b * digitPairM (t i)) * 2 ^ i.val : ℕ) : ℝ) / M) := fun t ↦ by
    rw [← stdExp_sum]; congr 1
    simp only [binaryEval, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  simp_rw [hfold]
  rw [← Fintype.prod_sum (fun (i : Fin L) (d : Fin 3) ↦
    CircleMethod.stdExp ((((a * digitPairN d + b * digitPairM d) * 2 ^ i.val : ℕ) : ℝ) / M)),
    Fin.prod_univ_eq_prod_range (fun m : ℕ ↦ ∑ d : Fin 3,
      CircleMethod.stdExp ((((a * digitPairN d + b * digitPairM d) * 2 ^ m : ℕ) : ℝ) / M))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_three]
  change CircleMethod.stdExp ((((a * 0 + b * 0) * 2 ^ i : ℕ) : ℝ) / M) +
      CircleMethod.stdExp ((((a * 1 + b * 0) * 2 ^ i : ℕ) : ℝ) / M) +
      CircleMethod.stdExp ((((a * 1 + b * 1) * 2 ^ i : ℕ) : ℝ) / M) = _
  simp [M]

/-- Separation of the $(a, b) = (0, 0)$ main term $3^L / 3^{2k}$ from
`Nat.oddBinomResidueCount`. -/
theorem oddBinomResidueCount_sub_main_eq_char_sum (L k r₁ r₂ : ℕ) :
    (oddBinomResidueCount L k r₁ r₂ : ℂ) - (3 : ℂ) ^ L / (3 : ℂ) ^ (2 * k) =
      (1 / (3 ^ (2 * k) : ℂ)) *
        ∑ ab ∈ (Finset.range (3 ^ k) ×ˢ Finset.range (3 ^ k)).erase (0, 0),
          CircleMethod.stdExp (-((ab.1 * r₁ + ab.2 * r₂ : ℕ) : ℝ) / (3 ^ k : ℕ)) *
            ∏ i ∈ Finset.range L,
              (1 + CircleMethod.stdExp (((ab.1 * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ)) +
                CircleMethod.stdExp ((((ab.1 + ab.2) * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ))) := by
  rw [oddBinomResidueCount_eq_char_sum, ← Finset.sum_product']
  have hmem : ((0 : ℕ), (0 : ℕ)) ∈ Finset.range (3 ^ k) ×ˢ Finset.range (3 ^ k) :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (pow_pos (by decide) k),
      Finset.mem_range.mpr (pow_pos (by decide) k)⟩
  rw [← Finset.add_sum_erase _ _ hmem, mul_add]
  have hzero : (1 / (3 ^ (2 * k) : ℂ)) *
      (CircleMethod.stdExp (-((0 * r₁ + 0 * r₂ : ℕ) : ℝ) / (3 ^ k : ℕ)) *
        ∏ i ∈ Finset.range L,
          (1 + CircleMethod.stdExp (((0 * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ)) +
            CircleMethod.stdExp ((((0 + 0) * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ)))) =
      (3 : ℂ) ^ L / (3 : ℂ) ^ (2 * k) := by
    simp only [zero_mul, add_zero, Nat.cast_zero, neg_zero, zero_div, CircleMethod.stdExp_zero,
      one_mul, Finset.prod_const, Finset.card_range]
    norm_num; ring
  rw [hzero, add_sub_cancel_left]

end Nat

namespace CircleMethod

open _root_.CircleMethod

/-! ### 3. Middle-Third Triangle Norm Bound $\le \sqrt{7}$ -/

/-- If $k \ge 1$, $(c \bmod 3^k) \in [3^{k-1}, 2 \cdot 3^{k-1}]$, and $\|z_2\| = 1$, then
$\|1 + e(c / 3^k) + z_2\| \le \sqrt{7}$. -/
theorem norm_one_add_stdExp_le_sqrt_seven {k : ℕ} (hk : 1 ≤ k) {c : ℤ}
    (hc : c % (3 ^ k : ℤ) ∈ Set.Icc (3 ^ (k - 1) : ℤ) (2 * 3 ^ (k - 1)))
    {z₂ : ℂ} (hz₂ : ‖z₂‖ = 1) :
    ‖1 + stdExp ((c : ℝ) / (3 ^ k : ℕ)) + z₂‖ ≤ Real.sqrt 7 := by
  let r : ℤ := c % (3 ^ k : ℤ); let q : ℤ := c / (3 ^ k : ℤ)
  have h3k_pos : (0 : ℝ) < (3 ^ k : ℕ) := by positivity
  have h3k_eq : ((3 ^ k : ℕ) : ℝ) = 3 * ((3 ^ (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 3 ^ k = 3 * 3 ^ (k - 1) by
      nth_rw 1 [show k = k - 1 + 1 by omega]; rw [pow_succ'])
  have hper : stdExp ((c : ℝ) / (3 ^ k : ℕ)) = stdExp ((r : ℝ) / (3 ^ k : ℕ)) := by
    have hc_eq : (c : ℝ) = ((3 ^ k : ℕ) : ℝ) * (q : ℝ) + (r : ℝ) := by
      exact_mod_cast (Int.mul_ediv_add_emod c (3 ^ k : ℤ)).symm
    rw [show (c : ℝ) / (3 ^ k : ℕ) = (r : ℝ) / (3 ^ k : ℕ) + (q : ℝ) by
      rw [hc_eq]; field_simp [h3k_pos.ne']; ring, stdExp_add_intCast]
  rw [hper]
  let t : ℝ := (r : ℝ) / (3 ^ k : ℕ)
  have ht_lo : 1 / 3 ≤ t := by
    dsimp [t]; rw [h3k_eq, le_div_iff₀ (by positivity)]
    linarith [show ((3 ^ (k - 1) : ℕ) : ℝ) ≤ (r : ℝ) by exact_mod_cast hc.1]
  have ht_hi : t ≤ 2 / 3 := by
    dsimp [t]; rw [h3k_eq, div_le_iff₀ (by positivity)]
    linarith [show (r : ℝ) ≤ 2 * ((3 ^ (k - 1) : ℕ) : ℝ) by exact_mod_cast hc.2]
  let φ : ℝ := 2 * Real.pi * t - Real.pi
  have hφ_abs : |φ| ≤ Real.pi / 3 :=
    abs_le.mpr ⟨by dsimp [φ]; nlinarith [Real.pi_pos], by dsimp [φ]; nlinarith [Real.pi_pos]⟩
  have hcos_φ : 1 / 2 ≤ Real.cos φ := by
    rw [← Real.cos_abs φ, ← Real.cos_pi_div_three]
    exact Real.antitoneOn_cos
      (Set.mem_Icc.mpr ⟨abs_nonneg φ, hφ_abs.trans (by linarith [Real.pi_pos])⟩)
      (Set.mem_Icc.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩) hφ_abs
  have hcos_t : Real.cos (2 * Real.pi * t) ≤ -1 / 2 := by
    rw [show 2 * Real.pi * t = φ + Real.pi by dsimp [φ]; ring, Real.cos_add_pi]; linarith
  have hnorm_sq : ‖1 + stdExp t‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, re_stdExp, Complex.add_im, Complex.one_im,
      zero_add, im_stdExp]
    nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * t)]
  calc ‖1 + stdExp t + z₂‖
      ≤ ‖1 + stdExp t‖ + ‖z₂‖ := norm_add_le _ _
    _ ≤ 1 + 1 := add_le_add (by nlinarith [norm_nonneg (1 + stdExp t)]) hz₂.le
    _ = Real.sqrt (2 ^ 2) := by rw [Real.sqrt_sq zero_le_two]; norm_num
    _ ≤ Real.sqrt 7 := Real.sqrt_le_sqrt (by norm_num)

end CircleMethod

namespace Nat

/-! ### 4. Error Term & Residue Count Bounds -/

private lemma prod_norm_three_term_le {k L a b : ℕ} (hk : 2 ≤ k) (ha : a < 3 ^ k)
    (hb : b < 3 ^ k) (hne : (a, b) ≠ (0, 0))
    (hL : 300 * Real.sqrt (3 ^ k) * (k : ℝ) ^ 2 < (L : ℝ)) :
    (∏ i ∈ Finset.range L,
        ‖1 + CircleMethod.stdExp (((a * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ)) +
          CircleMethod.stdExp ((((a + b) * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ))‖) ≤
      (Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4) := by
  let f : ℕ → ℝ := fun i ↦
    ‖1 + CircleMethod.stdExp (((a * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ)) +
      CircleMethod.stdExp ((((a + b) * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ))‖
  have hf_le3 : ∀ i, f i ≤ 3 := fun i ↦ by
    dsimp [f]
    calc ‖1 + CircleMethod.stdExp (((a * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ)) +
            CircleMethod.stdExp ((((a + b) * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ))‖
        ≤ ‖(1 : ℂ) + CircleMethod.stdExp (((a * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ))‖ +
            ‖CircleMethod.stdExp ((((a + b) * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ))‖ := norm_add_le _ _
      _ ≤ ‖(1 : ℂ)‖ + ‖CircleMethod.stdExp (((a * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ))‖ +
            ‖CircleMethod.stdExp ((((a + b) * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ))‖ := by
          gcongr; exact norm_add_le _ _
      _ = 3 := by norm_num
  have hex_c : ∃ c : ℤ, ¬ (3 ^ k : ℤ) ∣ c ∧
      ∀ i : ℕ, ((c * (2 ^ i : ℤ)) % (3 ^ k : ℤ)) ∈ Set.Icc (3 ^ (k - 1) : ℤ) (2 * 3 ^ (k - 1)) →
        f i ≤ Real.sqrt 7 := by
    by_cases ha0 : a = 0
    · subst ha0
      have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ hne (Prod.ext rfl hb0)
      refine ⟨(b : ℤ), fun hdvd ↦ absurd
        (Nat.le_of_dvd hb_pos (Int.ofNat_dvd.mp (by simpa using hdvd))) (not_le.mpr hb),
        fun i hi ↦ ?_⟩
      dsimp [f]; rw [add_right_comm, show ((((0 + b) * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ)) =
        (((b * (2 ^ i : ℕ) : ℕ) : ℤ) : ℝ) / (3 ^ k : ℕ) by push_cast; ring]
      exact CircleMethod.norm_one_add_stdExp_le_sqrt_seven (by omega)
        (by simpa using hi) (CircleMethod.norm_stdExp _)
    · refine ⟨(a : ℤ), fun hdvd ↦ absurd
        (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (Int.ofNat_dvd.mp (by simpa using hdvd)))
        (not_le.mpr ha), fun i hi ↦ ?_⟩
      dsimp [f]; rw [show (((a * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ)) =
        (((a * (2 ^ i : ℕ) : ℕ) : ℤ) : ℝ) / (3 ^ k : ℕ) by push_cast; ring]
      exact CircleMethod.norm_one_add_stdExp_le_sqrt_seven (by omega)
        (by simpa using hi) (CircleMethod.norm_stdExp _)
  obtain ⟨c, hc_ndvd, hc_bound⟩ := hex_c
  let P : ℕ → Prop := fun i ↦
    ((c * (2 ^ i : ℤ)) % (3 ^ k : ℤ)) ∈ Set.Icc (3 ^ (k - 1) : ℤ) (2 * 3 ^ (k - 1))
  let S : Finset ℕ := (Finset.range L).filter P
  have hS_gt : (L : ℝ) / 4 < (S.card : ℝ) :=
    CircleMethod.card_filter_pow_two_mem_middleThird_ge hk hc_ndvd hL
  have hS_le : S.card ≤ L := (Finset.card_filter_le _ _).trans_eq (Finset.card_range L)
  have hcompl_card : ((Finset.range L).filter (fun i ↦ ¬ P i)).card = L - S.card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range L) P
    rw [Finset.card_range] at hsum; dsimp [S]; omega
  have hprod_S : (∏ i ∈ S, f i) ≤ (Real.sqrt 7) ^ S.card := by
    calc ∏ i ∈ S, f i
        ≤ ∏ _i ∈ S, Real.sqrt 7 := by
          gcongr with i hi
          exact hc_bound i (Finset.mem_filter.mp hi).2
      _ = (Real.sqrt 7) ^ S.card := by simp
  have hprod_Sc : (∏ i ∈ (Finset.range L).filter (fun i ↦ ¬ P i), f i) ≤
      (3 : ℝ) ^ (L - S.card) := by
    calc ∏ i ∈ (Finset.range L).filter (fun i ↦ ¬ P i), f i
        ≤ ∏ _i ∈ (Finset.range L).filter (fun i ↦ ¬ P i), (3 : ℝ) := by
          gcongr with i _
          exact hf_le3 i
      _ = (3 : ℝ) ^ (L - S.card) := by simp [hcompl_card]
  have hratio_le1 : Real.sqrt 7 / 3 ≤ 1 := by
    rw [div_le_one (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpow_id1 : (Real.sqrt 7) ^ S.card * (3 : ℝ) ^ (L - S.card) =
      (Real.sqrt 7 / 3) ^ (S.card : ℝ) * (3 : ℝ) ^ (L : ℝ) := by
    rw [Real.div_rpow (Real.sqrt_nonneg 7) (by norm_num), Real.rpow_natCast, Real.rpow_natCast,
      Real.rpow_natCast, div_mul_eq_mul_div, mul_div_assoc]; congr 1
    rw [eq_div_iff (pow_ne_zero S.card (by norm_num)), ← pow_add, Nat.sub_add_cancel hS_le]
  have hpow_id2 : (Real.sqrt 7 / 3) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (L : ℝ) =
      (Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4) := by
    rw [Real.div_rpow (Real.sqrt_nonneg 7) (by norm_num), div_mul_eq_mul_div, mul_div_assoc,
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 3)]; congr 2; ring
  calc ∏ i ∈ Finset.range L, f i
      = (∏ i ∈ S, f i) * ∏ i ∈ (Finset.range L).filter (fun i ↦ ¬ P i), f i :=
        (Finset.prod_filter_mul_prod_filter_not (Finset.range L) P f).symm
    _ ≤ (Real.sqrt 7) ^ S.card * (3 : ℝ) ^ (L - S.card) :=
        mul_le_mul hprod_S hprod_Sc (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ = (Real.sqrt 7 / 3) ^ (S.card : ℝ) * (3 : ℝ) ^ (L : ℝ) := hpow_id1
    _ ≤ (Real.sqrt 7 / 3) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (L : ℝ) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge (by positivity) hratio_le1 hS_gt.le) (by positivity)
    _ = (Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4) := hpow_id2

/-- Non-principal character-sum bound: for $k \ge 2$ and $L > 300 \sqrt{3^k}\,k^2$, the average
over $(a, b) \in \{0, \dots, 3^k - 1\}^2 \setminus \{(0, 0)\}$ of the product of norms is at most
$\sqrt{7}^{L/4} 3^{3L/4}$. -/
theorem sum_erase_zero_prod_norm_le {k L : ℕ} (hk : 2 ≤ k)
    (hL : 300 * Real.sqrt (3 ^ k) * (k : ℝ) ^ 2 < (L : ℝ)) :
    (1 / (3 : ℝ) ^ (2 * k)) *
        ∑ ab ∈ (Finset.range (3 ^ k) ×ˢ Finset.range (3 ^ k)).erase (0, 0),
          ∏ i ∈ Finset.range L,
            ‖1 + CircleMethod.stdExp (((ab.1 * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ)) +
              CircleMethod.stdExp ((((ab.1 + ab.2) * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ))‖ ≤
      (Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4) := by
  let P' := (Finset.range (3 ^ k) ×ˢ Finset.range (3 ^ k)).erase (0, 0)
  let B : ℝ := (Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4)
  have hcard_le : (P'.card : ℝ) ≤ (3 : ℝ) ^ (2 * k) := by
    exact_mod_cast (Finset.card_erase_le.trans_eq
      (by simp [Finset.card_product, ← pow_add, two_mul] :
        (Finset.range (3 ^ k) ×ˢ Finset.range (3 ^ k)).card = 3 ^ (2 * k)))
  calc (1 / (3 : ℝ) ^ (2 * k)) * ∑ ab ∈ P',
          ∏ i ∈ Finset.range L,
            ‖1 + CircleMethod.stdExp (((ab.1 * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ)) +
              CircleMethod.stdExp ((((ab.1 + ab.2) * 2 ^ i : ℕ) : ℝ) / (3 ^ k : ℕ))‖
      ≤ (1 / (3 : ℝ) ^ (2 * k)) * ∑ _ab ∈ P', B := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ab hab ↦ ?_) (by positivity)
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hab
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
        exact prod_norm_three_term_le hk (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hne hL
    _ = ((P'.card : ℝ) / (3 : ℝ) ^ (2 * k)) * B := by simp [div_eq_inv_mul, mul_assoc]
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard_le)
        (by positivity)
    _ = B := one_mul B

/-- Quantitative equidistribution of odd binomial coefficients in any pair of residue classes
modulo $3^k$: for $k \ge 2$ and $L > 300 \sqrt{3^k}\,k^2$,
$\left|\mathrm{oddBinomResidueCount}(L, k, r_1, r_2) - 3^L / 3^{2k}\right| \le
\sqrt{7}^{L/4} 3^{3L/4}$. -/
theorem abs_oddBinomResidueCount_sub_le {k L : ℕ} (hk : 2 ≤ k)
    (hL : 300 * Real.sqrt (3 ^ k) * (k : ℝ) ^ 2 < (L : ℝ)) (r₁ r₂ : ℕ) :
    |(oddBinomResidueCount L k r₁ r₂ : ℝ) - (3 : ℝ) ^ L / (3 : ℝ) ^ (2 * k)| ≤
      (Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4) := by
  have hnorm_eq : |(oddBinomResidueCount L k r₁ r₂ : ℝ) - (3 : ℝ) ^ L / (3 : ℝ) ^ (2 * k)| =
      ‖(oddBinomResidueCount L k r₁ r₂ : ℂ) - (3 : ℂ) ^ L / (3 : ℂ) ^ (2 * k)‖ := by
    rw [show ((oddBinomResidueCount L k r₁ r₂ : ℂ) - (3 : ℂ) ^ L / (3 : ℂ) ^ (2 * k)) =
      (((oddBinomResidueCount L k r₁ r₂ : ℝ) - (3 : ℝ) ^ L / (3 : ℝ) ^ (2 * k) : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, oddBinomResidueCount_sub_main_eq_char_sum, norm_mul,
    show ‖(1 / (3 ^ (2 * k) : ℂ))‖ = 1 / (3 : ℝ) ^ (2 * k) by
      rw [one_div, norm_inv, Complex.norm_pow, Complex.norm_ofNat, one_div]]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_congr rfl fun ab _ ↦
    by rw [norm_mul, CircleMethod.norm_stdExp, one_mul, norm_prod]]
  exact sum_erase_zero_prod_norm_le hk hL

/-- Base growth comparison $\sqrt{7}^{1/4} \cdot 3^{3/4} < 3^{0.99}$. -/
theorem sqrt_seven_quarter_mul_three_three_quarters_lt :
    (Real.sqrt 7) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ) < (3 : ℝ) ^ (0.99 : ℝ) := by
  have h7_8 : (Real.sqrt 7) ^ (1 / 4 : ℝ) = (7 : ℝ) ^ (1 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; norm_num
  have hlog : 5 * Real.log 7 < 9 * Real.log 3 := by
    have hl := Real.log_lt_log (by positivity) (by norm_num : (7 : ℝ) ^ (5 : ℕ) < (3 : ℝ) ^ (9 : ℕ))
    rwa [Real.log_pow, Real.log_pow] at hl
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [h7_8, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 7),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), ← Real.exp_add]
  exact Real.exp_lt_exp.mpr (by nlinarith)

/-- Asymptotic decay $\sqrt{7}^{L/4} 3^{3L/4} = o(3^{0.99 L})$ as $L \to \infty$. -/
theorem isLittleO_sqrt_seven_three_pow :
    (fun L : ℕ ↦ (Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4)) =o[Filter.atTop]
      (fun L : ℕ ↦ (3 : ℝ) ^ ((0.99 : ℝ) * (L : ℝ))) := by
  let α : ℝ := (Real.sqrt 7) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ)
  let β : ℝ := (3 : ℝ) ^ (0.99 : ℝ)
  have htend : Filter.Tendsto (fun L : ℕ ↦ (α / β) ^ L) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).mpr sqrt_seven_quarter_mul_three_three_quarters_lt)
  rw [Asymptotics.isLittleO_iff_tendsto' (Filter.Eventually.of_forall fun L h0 ↦
    absurd h0 (Real.rpow_pos_of_pos (by norm_num) _).ne')]
  refine htend.congr fun L ↦ ?_
  have hnum : (Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4) = α ^ L := by
    dsimp [α]; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (Real.sqrt_nonneg 7), ← Real.rpow_mul (by norm_num)]; congr 2 <;> ring
  have hden : (3 : ℝ) ^ ((0.99 : ℝ) * (L : ℝ)) = β ^ L := by
    dsimp [β]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [div_pow, hnum, hden]

/-! ### 5. Admissible Base-$3$ Residue Pairs & Main Log-Saving Theorem -/

private lemma mod_three_pow_digit {a k j : ℕ} (hj : j < k) :
    (a % 3 ^ k) / 3 ^ j % 3 = a / 3 ^ j % 3 := by
  have hpow : 3 ^ k = 3 ^ j * (3 * 3 ^ (k - 1 - j)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  conv_rhs => rw [← Nat.div_add_mod a (3 ^ k)]
  rw [show 3 ^ k * (a / 3 ^ k) = 3 ^ j * ((a / 3 ^ k) * 3 ^ (k - 1 - j) * 3) by rw [hpow]; ring,
    Nat.mul_add_div (pow_pos (by decide) j), Nat.mul_add_mod_self_right]

private lemma not_dvd_three_choose_mod_three_pow {n m : ℕ} (h : ¬ 3 ∣ n.choose m) (k : ℕ) :
    m % 3 ^ k ≤ n % 3 ^ k ∧ ¬ 3 ∣ (n % 3 ^ k).choose (m % 3 ^ k) := by
  have hndvd : ¬ 3 ∣ (n % 3 ^ k).choose (m % 3 ^ k) := by
    rw [Prime.not_dvd_choose_iff_digits_le Nat.prime_three] at h ⊢; intro j
    rcases lt_or_ge j k with hj | hj
    · rw [mod_three_pow_digit hj, mod_three_pow_digit hj]; exact h j
    · rw [Nat.div_eq_of_lt ((Nat.mod_lt m (pow_pos (by decide) k)).trans_le
        (Nat.pow_le_pow_right (by decide) hj)), Nat.zero_mod]
      exact Nat.zero_le _
  exact ⟨by by_contra hgt; exact hndvd (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgt) ▸
    dvd_zero 3), hndvd⟩

/-- Exactly $6^k$ residue pairs $(r_1, r_2) \in \{0, \dots, 3^k - 1\}^2$ satisfy $r_2 \le r_1$
and $3 \nmid \binom{r_1}{r_2}$. -/
theorem card_filter_not_dvd_three_choose_eq_six_pow (k : ℕ) :
    ((Finset.range (3 ^ k) ×ˢ Finset.range (3 ^ k)).filter fun r ↦
      r.2 ≤ r.1 ∧ ¬ 3 ∣ r.1.choose r.2).card = 6 ^ k := by
  rw [card_product_filter_le_eq_sum_range (3 ^ k) (fun r₁ r₂ ↦ ¬ 3 ∣ r₁.choose r₂),
    ← binomNonDivCount_def, Prime.binomNonDivCount_prime_pow Nat.prime_three]

/-- Explicit scale upper bound for `Nat.binomCoprimeCount 6 N` whenever $N \le 2^L$, $k \ge 2$,
and $L > 300 \sqrt{3^k}\,k^2$. -/
theorem binomCoprimeCount_six_le_of_scale {N L k : ℕ} (hN : N ≤ 2 ^ L) (hk : 2 ≤ k)
    (hL : 300 * Real.sqrt (3 ^ k) * (k : ℝ) ^ 2 < (L : ℝ)) :
    (binomCoprimeCount 6 N : ℝ) ≤
      (6 : ℝ) ^ k * ((3 : ℝ) ^ L / (3 : ℝ) ^ (2 * k) +
        (Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4)) := by
  let A := (Finset.range (3 ^ k) ×ˢ Finset.range (3 ^ k)).filter fun r ↦
    r.2 ≤ r.1 ∧ ¬ 3 ∣ r.1.choose r.2
  let C := (Finset.range (2 ^ L) ×ˢ Finset.range (2 ^ L)).filter fun nm ↦
    nm.2 ≤ nm.1 ∧ Nat.Coprime (nm.1.choose nm.2) 6
  have hcop_card : binomCoprimeCount 6 (2 ^ L) = C.card := by
    rw [binomCoprimeCount_def,
      ← card_product_filter_le_eq_sum_range (2 ^ L) (fun n m ↦ Nat.Coprime (n.choose m) 6)]
  have hsub : C ⊆ A.biUnion fun r ↦
      (Finset.range (2 ^ L) ×ˢ Finset.range (2 ^ L)).filter fun nm ↦
        nm.2 ≤ nm.1 ∧ Odd (nm.1.choose nm.2) ∧
          nm.1 % 3 ^ k = r.1 % 3 ^ k ∧ nm.2 % 3 ^ k = r.2 % 3 ^ k := by
    rintro ⟨n, m⟩ hnm
    simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hnm
    have hcop := hnm.2.2
    have hndvd2 : ¬ 2 ∣ n.choose m := fun h2 ↦ by
      have hg : 2 ∣ Nat.gcd (n.choose m) 6 := Nat.dvd_gcd h2 (by decide)
      rw [Nat.Coprime] at hcop; rw [hcop] at hg; omega
    have hndvd3 : ¬ 3 ∣ n.choose m := fun h3 ↦ by
      have hg : 3 ∣ Nat.gcd (n.choose m) 6 := Nat.dvd_gcd h3 (by decide)
      rw [Nat.Coprime] at hcop; rw [hcop] at hg; omega
    obtain ⟨hmod_le, hmod_ndvd3⟩ := not_dvd_three_choose_mod_three_pow hndvd3 k
    have h3k_pos : 0 < 3 ^ k := pow_pos (by decide) k
    exact Finset.mem_biUnion.mpr ⟨(n % 3 ^ k, m % 3 ^ k),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n h3k_pos),
        Finset.mem_range.mpr (Nat.mod_lt m h3k_pos)⟩, hmod_le, hmod_ndvd3⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hnm.1.1,
        Finset.mem_range.mpr hnm.1.2⟩, hnm.2.1, (odd_choose_iff_not_two_dvd n m).mpr hndvd2,
        (Nat.mod_mod _ _).symm, (Nat.mod_mod _ _).symm⟩⟩
  have hsum_nat : binomCoprimeCount 6 N ≤ ∑ r ∈ A, oddBinomResidueCount L k r.1 r.2 :=
    (binomCoprimeCount_mono 6 hN).trans (hcop_card.trans_le
      ((Finset.card_le_card hsub).trans Finset.card_biUnion_le))
  calc (binomCoprimeCount 6 N : ℝ)
      ≤ ∑ r ∈ A, (oddBinomResidueCount L k r.1 r.2 : ℝ) := by exact_mod_cast hsum_nat
    _ ≤ ∑ _r ∈ A, ((3 : ℝ) ^ L / (3 : ℝ) ^ (2 * k) +
          (Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4)) :=
        Finset.sum_le_sum fun r _ ↦ by
          linarith [(abs_le.mp (abs_oddBinomResidueCount_sub_le hk hL r.1 r.2)).2]
    _ = (6 : ℝ) ^ k * ((3 : ℝ) ^ L / (3 : ℝ) ^ (2 * k) +
          (Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4)) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_filter_not_dvd_three_choose_eq_six_pow,
          Nat.cast_pow, Nat.cast_ofNat]

/-- Boundary discrepancy at $N = 1$: for every $\varepsilon < 2(1 - \log 2 / \log 3)$, no
constant $C \in \mathbb{R}$ satisfies
$\mathrm{binomCoprimeCount}(6, N) \le C \, N^{\log 3 / \log 2} / (\log N)^{2(1 - \log_3 2) -
\varepsilon}$ for all $N > 0$, because $\mathrm{binomCoprimeCount}(6, 1) = 1$ whereas
$\log 1 = 0$. -/
theorem not_exists_const_binomCoprimeCount_six_at_one {ε : ℝ}
    (hε : ε < 2 * (1 - Real.log 2 / Real.log 3)) :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      (binomCoprimeCount 6 N : ℝ) ≤
        C * ((N : ℝ) ^ (Real.log 3 / Real.log 2) /
          Real.log N ^ (2 * (1 - Real.logb 3 2) - ε)) := by
  rintro ⟨C, hC⟩
  have h1 := hC 1 (by decide)
  have hexp_ne : 2 * (1 - Real.logb 3 2) - ε ≠ 0 := by rw [Real.logb]; linarith
  simp only [binomCoprimeCount_one, Nat.cast_one, Real.one_rpow, Real.log_one,
    Real.zero_rpow hexp_ne, div_zero, mul_zero] at h1
  linarith

private lemma korobov_cond_of_large {η : ℝ} (hη₀ : 0 < η) {L k : ℕ} (hL_pos : (0 : ℝ) < L)
    (hk_le : (k : ℝ) ≤ (2 - η) * Real.log L / Real.log 3)
    (hk_le2 : (k : ℝ) ≤ (2 / Real.log 3) * Real.log L)
    (hL_gt : (300 * ((2 / Real.log 3) * (8 / η)) ^ 2) ^ (4 / η) < (L : ℝ)) :
    300 * Real.sqrt (3 ^ k) * (k : ℝ) ^ 2 < (L : ℝ) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let K₁ : ℝ := 300 * ((2 / Real.log 3) * (8 / η)) ^ 2
  have hK₁_pos : 0 < K₁ := by positivity
  have hsqrt : Real.sqrt (3 ^ k) ≤ (L : ℝ) ^ (1 - η / 2) := by
    have h1 : Real.sqrt (3 ^ k) = (3 : ℝ) ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
    have h2 : (3 : ℝ) ^ ((k : ℝ) / 2) ≤
        (3 : ℝ) ^ (((1 - η / 2) * Real.log L) / Real.log 3) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (k : ℝ) / 2 ≤ ((2 - η) * Real.log L / Real.log 3) / 2 := by linarith
      linarith [show ((2 - η) * Real.log L / Real.log 3) / 2 =
        ((1 - η / 2) * Real.log L) / Real.log 3 by ring]
    have h3 : (3 : ℝ) ^ (((1 - η / 2) * Real.log L) / Real.log 3) = (L : ℝ) ^ (1 - η / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hL_pos]
      congr 1; field_simp [hlog3_pos.ne']
    exact (h1 ▸ h2).trans_eq h3
  have hlog_pow : Real.log L ≤ (8 / η) * (L : ℝ) ^ (η / 8) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (η / 8))
    rw [Real.log_rpow hL_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left
      (show (η / 8) * Real.log L ≤ (L : ℝ) ^ (η / 8) by linarith)
      (by positivity : (0 : ℝ) ≤ 8 / η)
    rwa [show (8 / η) * ((η / 8) * Real.log L) = Real.log L by field_simp [hη₀.ne']] at h2
  have hk_sq : (k : ℝ) ^ 2 ≤ ((2 / Real.log 3) * (8 / η)) ^ 2 * (L : ℝ) ^ (η / 4) := by
    have hk_bound : (k : ℝ) ≤ ((2 / Real.log 3) * (8 / η)) * (L : ℝ) ^ (η / 8) :=
      (hk_le2.trans (mul_le_mul_of_nonneg_left hlog_pow (by positivity))).trans_eq (by ring)
    calc (k : ℝ) ^ 2
        ≤ (((2 / Real.log 3) * (8 / η)) * (L : ℝ) ^ (η / 8)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) hk_bound 2
      _ = ((2 / Real.log 3) * (8 / η)) ^ 2 * ((L : ℝ) ^ (η / 8)) ^ (2 : ℕ) := by ring
      _ = ((2 / Real.log 3) * (8 / η)) ^ 2 * (L : ℝ) ^ (η / 4) := by
          rw [← Real.rpow_natCast ((L : ℝ) ^ (η / 8)), ← Real.rpow_mul hL_pos.le]
          congr 2; push_cast; ring
  have hK₁_lt : K₁ < (L : ℝ) ^ (η / 4) := by
    have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hK₁_pos.le _) hL_gt
      (by positivity : 0 < η / 4)
    rwa [← Real.rpow_mul hK₁_pos.le,
      show (4 / η) * (η / 4) = 1 by field_simp [hη₀.ne'], Real.rpow_one] at hr
  calc 300 * Real.sqrt (3 ^ k) * (k : ℝ) ^ 2
      ≤ 300 * (L : ℝ) ^ (1 - η / 2) *
          (((2 / Real.log 3) * (8 / η)) ^ 2 * (L : ℝ) ^ (η / 4)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hk_sq
          (sq_nonneg _) (by positivity)
    _ = K₁ * ((L : ℝ) ^ (1 - η / 2) * (L : ℝ) ^ (η / 4)) := by dsimp [K₁]; ring
    _ = K₁ * (L : ℝ) ^ (1 - η / 4) := by rw [← Real.rpow_add hL_pos]; congr 2; ring
    _ < (L : ℝ) ^ (η / 4) * (L : ℝ) ^ (1 - η / 4) :=
        mul_lt_mul_of_pos_right hK₁_lt (Real.rpow_pos_of_pos hL_pos _)
    _ = (L : ℝ) := by rw [← Real.rpow_add hL_pos, add_sub_cancel, Real.rpow_one]

private lemma scale_choice_estimates {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) :
    ∃ L₀ : ℕ, 9 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let k := ⌊(2 - η) * Real.log L / Real.log 3⌋₊
      2 ≤ k ∧ 300 * Real.sqrt (3 ^ k) * (k : ℝ) ^ 2 < (L : ℝ) ∧
        (6 : ℝ) ^ k * ((Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4)) ≤
          (3 : ℝ) ^ L / (3 / 2 : ℝ) ^ k := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let K₁ : ℝ := 300 * ((2 / Real.log 3) * (8 / η)) ^ 2
  let c : ℝ := Real.log 3 / 500
  have hc_pos : 0 < c := by positivity
  let L₀ : ℕ := max 9 (⌈max (K₁ ^ (4 / η)) (c⁻¹ ^ 5)⌉₊ + 1)
  refine ⟨L₀, le_max_left _ _, fun L hL ↦ ?_⟩
  intro k
  have hL9 : 9 ≤ L := (le_max_left 9 _).trans hL
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hL_gt : max (K₁ ^ (4 / η)) (c⁻¹ ^ 5) < (L : ℝ) := by
    have hgt_nat : ⌈max (K₁ ^ (4 / η)) (c⁻¹ ^ 5)⌉₊ < L := by
      have := (le_max_right 9 _).trans hL; omega
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hgt_nat)
  have hlogL_ge : 2 * Real.log 3 ≤ Real.log L := by
    have h9 : Real.log ((3 : ℝ) ^ (2 : ℕ)) ≤ Real.log L :=
      Real.log_le_log (by positivity) (by exact_mod_cast (show 3 ^ 2 ≤ L by omega))
    rwa [Real.log_pow, Nat.cast_ofNat] at h9
  have hlogL_pos : 0 < Real.log L := lt_of_lt_of_le (by positivity) hlogL_ge
  have hk_ge2 : 2 ≤ k := Nat.le_floor (by rw [Nat.cast_ofNat, le_div_iff₀ hlog3_pos]; nlinarith)
  have hk_le : (k : ℝ) ≤ (2 - η) * Real.log L / Real.log 3 :=
    Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hlogL_pos.le) hlog3_pos.le)
  have hk_le2 : (k : ℝ) ≤ (2 / Real.log 3) * Real.log L :=
    (hk_le.trans (div_le_div_of_nonneg_right (by nlinarith : (2 - η) * Real.log L ≤ 2 * Real.log L)
      hlog3_pos.le)).trans_eq (by ring)
  refine ⟨hk_ge2,
    korobov_cond_of_large hη₀ hL_pos hk_le hk_le2 ((le_max_left _ _).trans_lt hL_gt), ?_⟩
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ k)]
  have hcomb : (6 : ℝ) ^ k *
      ((Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4)) * (3 / 2 : ℝ) ^ k =
      (3 : ℝ) ^ (2 * k) * ((Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4)) := by
    rw [mul_right_comm, ← mul_pow, show (6 : ℝ) * (3 / 2) = 3 ^ 2 by norm_num, pow_mul]
  rw [hcomb]
  have h3_2k : (3 : ℝ) ^ (2 * k) ≤ (L : ℝ) ^ 4 := by
    have h1 : (3 : ℝ) ^ (2 * k) ≤ (3 : ℝ) ^ ((4 / Real.log 3) * Real.log L) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      linarith [show (4 / Real.log 3) * Real.log L = 2 * ((2 / Real.log 3) * Real.log L) by ring,
        hk_le2]
    have h2 : (3 : ℝ) ^ ((4 / Real.log 3) * Real.log L) = (L : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast (L : ℝ) 4, Real.rpow_def_of_pos (by norm_num),
        Real.rpow_def_of_pos hL_pos]
      congr 1; push_cast; field_simp [hlog3_pos.ne']
    exact h1.trans_eq h2
  have herr_99 : (Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4) ≤
      (3 : ℝ) ^ ((0.99 : ℝ) * (L : ℝ)) := by
    have hpow := pow_le_pow_left₀ (by positivity)
      sqrt_seven_quarter_mul_three_three_quarters_lt.le L
    have hnum : ((Real.sqrt 7) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ)) ^ L =
        (Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4) := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (Real.sqrt_nonneg 7), ← Real.rpow_mul (by norm_num)]; congr 2 <;> ring
    have hden : ((3 : ℝ) ^ (0.99 : ℝ)) ^ L = (3 : ℝ) ^ ((0.99 : ℝ) * (L : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rwa [hnum, hden] at hpow
  have hL4_01 : (L : ℝ) ^ 4 ≤ (3 : ℝ) ^ ((0.01 : ℝ) * (L : ℝ)) := by
    have hc_lt : c⁻¹ ^ 5 < (L : ℝ) := (le_max_right _ _).trans_lt hL_gt
    have h1_lt : 1 < c ^ 5 * (L : ℝ) := by
      rw [inv_pow] at hc_lt; linarith [(inv_lt_iff_one_lt_mul₀ (pow_pos hc_pos 5)).mp hc_lt]
    have hL4_le : (L : ℝ) ^ 4 ≤ (c * (L : ℝ)) ^ 5 := by
      calc (L : ℝ) ^ 4 = 1 * (L : ℝ) ^ 4 := (one_mul _).symm
        _ ≤ (c ^ 5 * (L : ℝ)) * (L : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right h1_lt.le (by positivity)
        _ = (c * (L : ℝ)) ^ 5 := by ring
    have hu : c * (L : ℝ) ≤ Real.exp (c * (L : ℝ)) :=
      (by linarith : c * (L : ℝ) ≤ c * (L : ℝ) + 1).trans (Real.add_one_le_exp _)
    refine hL4_le.trans ((pow_le_pow_left₀ (by positivity) hu 5).trans_eq ?_)
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    congr 1; dsimp [c]; ring
  calc (3 : ℝ) ^ (2 * k) * ((Real.sqrt 7) ^ ((L : ℝ) / 4) * (3 : ℝ) ^ (3 * (L : ℝ) / 4))
      ≤ (3 : ℝ) ^ ((0.01 : ℝ) * (L : ℝ)) * (3 : ℝ) ^ ((0.99 : ℝ) * (L : ℝ)) :=
        mul_le_mul (h3_2k.trans hL4_01) herr_99 (by positivity) (by positivity)
    _ = (3 : ℝ) ^ L := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_natCast 3 L]; congr 1; ring

/-- **Main Theorem** (uniform explicit form for $N \ge 2$): for every $\varepsilon > 0$, there
exists $C > 0$ such that for every integer $N \ge 2$,
$$\mathrm{binomCoprimeCount}(6, N) \le C \,
\frac{N^{\log 3 / \log 2}}{(\log N)^{2(1 - \log_3 2) - \varepsilon}}.$$ -/
theorem exists_const_binomCoprimeCount_six_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (binomCoprimeCount 6 N : ℝ) ≤
        C * ((N : ℝ) ^ (Real.log 3 / Real.log 2) /
          Real.log N ^ (2 * (1 - Real.logb 3 2) - ε)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2_lt_3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  let γ : ℝ := 1 - Real.logb 3 2
  have hγ_pos : 0 < γ := by
    dsimp [γ]; rw [Real.logb, sub_pos, div_lt_one hlog3_pos]; exact hlog2_lt_3
  have hγ_lt1 : γ < 1 := by dsimp [γ]; rw [Real.logb, sub_lt_self_iff]; positivity
  have h3_rpow_γ : (3 : ℝ) ^ γ = 3 / 2 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), show Real.log 3 * γ = Real.log (3 / 2) by
      dsimp [γ]; rw [Real.logb, Real.log_div (by norm_num) (by norm_num)]
      field_simp [hlog3_pos.ne'], Real.exp_log (by norm_num)]
  let η : ℝ := min 1 (ε / 2)
  have hη₀ : 0 < η := lt_min zero_lt_one (by linarith)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hη_eps : η ≤ ε / 2 := min_le_right _ _
  obtain ⟨L₀, _, hscale⟩ := scale_choice_estimates hη₀ hη₁
  let N₀ : ℕ := max (2 ^ L₀ + 1) (⌈Real.exp 1⌉₊ + 2)
  let rhs : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (Real.log 3 / Real.log 2) / Real.log m ^ (2 * γ - ε)
  have hrhs_pos : ∀ {m : ℕ}, 2 ≤ m → 0 < rhs m := fun {m} hm ↦ by
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    exact _root_.div_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (Real.log_pos hm1) _)
  let C : ℝ := 9 + ∑ m ∈ Finset.Ico 2 N₀, (binomCoprimeCount 6 m : ℝ) / rhs m
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico 2 N₀, (binomCoprimeCount 6 m : ℝ) / rhs m :=
    Finset.sum_nonneg fun m hm ↦
      div_nonneg (Nat.cast_nonneg _) (hrhs_pos (Finset.mem_Ico.mp hm).1).le
  refine ⟨C, by dsimp [C]; linarith, fun N hN2 ↦ ?_⟩
  change (binomCoprimeCount 6 N : ℝ) ≤ C * rhs N
  by_cases hNN₀ : N < N₀
  · have hsingle : (binomCoprimeCount 6 N : ℝ) / rhs N ≤
        ∑ m ∈ Finset.Ico 2 N₀, (binomCoprimeCount 6 m : ℝ) / rhs m :=
      Finset.single_le_sum (fun m hm ↦
        div_nonneg (Nat.cast_nonneg _) (hrhs_pos (Finset.mem_Ico.mp hm).1).le)
        (Finset.mem_Ico.mpr ⟨hN2, hNN₀⟩)
    exact (div_le_iff₀ (hrhs_pos hN2)).mp (by dsimp [C]; linarith)
  · have hN_ge : N₀ ≤ N := not_lt.mp hNN₀
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    let L : ℕ := Nat.log 2 (N - 1) + 1
    have hL1 : 1 ≤ L := Nat.le_add_left 1 _
    have hN_gt_pow : 2 ^ (L - 1) < N := by
      have hle : 2 ^ (L - 1) ≤ N - 1 := by dsimp [L]; exact Nat.pow_log_le_self 2 (by omega)
      omega
    have hN_le_pow : N ≤ 2 ^ L := by
      have hlt : N - 1 < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) (N - 1); omega
    have hLL₀ : L₀ ≤ L := ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hN_ge))
        hN_le_pow)).le
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    let k : ℕ := ⌊(2 - η) * Real.log L / Real.log 3⌋₊
    obtain ⟨hk2, hkor, herr_le⟩ := hscale L hLL₀
    have hmain_eq : (6 : ℝ) ^ k * ((3 : ℝ) ^ L / (3 : ℝ) ^ (2 * k)) =
        (3 : ℝ) ^ L / (3 / 2 : ℝ) ^ k := by
      rw [pow_mul, show (3 : ℝ) ^ 2 = 9 by norm_num]; field_simp; rw [← mul_pow]; norm_num
    have hstep1 : (binomCoprimeCount 6 N : ℝ) ≤ 2 * ((3 : ℝ) ^ L / (3 / 2 : ℝ) ^ k) := by
      have hb := binomCoprimeCount_six_le_of_scale hN_le_pow hk2 hkor
      rw [mul_add, hmain_eq] at hb; linarith [herr_le]
    have h3L_le : (3 : ℝ) ^ L ≤ 3 * (N : ℝ) ^ (Real.log 3 / Real.log 2) := by
      have hsplit : (3 : ℝ) ^ L = 3 * (3 : ℝ) ^ (L - 1) := by
        nth_rw 1 [show L = L - 1 + 1 by omega]; rw [_root_.pow_succ']
      have hlog_lt : ((L - 1 : ℕ) : ℝ) * Real.log 2 < Real.log N := by
        have hlt := Real.log_lt_log (by positivity)
          (by exact_mod_cast hN_gt_pow : ((2 : ℝ) ^ (L - 1)) < (N : ℝ))
        rwa [Real.log_pow] at hlt
      have hpow_le : (3 : ℝ) ^ (L - 1) ≤ (N : ℝ) ^ (Real.log 3 / Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hN_pos]
        refine Real.exp_le_exp.mpr ?_
        have hm := mul_lt_mul_of_pos_left ((lt_div_iff₀ hlog2_pos).mpr hlog_lt) hlog3_pos
        linarith [show Real.log 3 * (Real.log N / Real.log 2) =
          Real.log N * (Real.log 3 / Real.log 2) by ring]
      rw [hsplit]; exact mul_le_mul_of_nonneg_left hpow_le (by norm_num)
    have hexp_N : 1 ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le hN_pos]
      have hceil : ⌈Real.exp 1⌉₊ < N := by
        have := (le_max_right (2 ^ L₀ + 1) _).trans hN_ge; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil.le)
    have hlogN_le_L : Real.log N ≤ (L : ℝ) := by
      have h1 := Real.log_le_log hN_pos (by exact_mod_cast hN_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ L)
      rw [Real.log_pow] at h1; nlinarith
    have hden_ge : (3 : ℝ) ^ (-γ) * Real.log N ^ (2 * γ - ε) ≤ (3 / 2 : ℝ) ^ k := by
      have hk_gt : (2 - η) * Real.log L / Real.log 3 - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
      have h32_k : (3 / 2 : ℝ) ^ k = (3 : ℝ) ^ (γ * (k : ℝ)) := by
        rw [← h3_rpow_γ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (mul_le_mul_of_nonneg_left hk_gt.le hγ_pos.le)
      have h2 : (3 : ℝ) ^ (γ * ((2 - η) * Real.log L / Real.log 3 - 1)) =
          (3 : ℝ) ^ (-γ) * (L : ℝ) ^ (2 * γ - γ * η) := by
        rw [show γ * ((2 - η) * Real.log L / Real.log 3 - 1) =
            -γ + ((2 * γ - γ * η) / Real.log 3) * Real.log L by ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        congr 1; rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hL_pos]
        congr 1; field_simp [hlog3_pos.ne']
      have h3 : Real.log N ^ (2 * γ - ε) ≤ (L : ℝ) ^ (2 * γ - γ * η) :=
        (Real.rpow_le_rpow_of_exponent_le hexp_N (by nlinarith)).trans
          (Real.rpow_le_rpow (by linarith) hlogN_le_L (by nlinarith))
      exact ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq h2.symm).trans
        (h1.trans_eq h32_k.symm)
    have h9_rhs : 2 * ((3 * (N : ℝ) ^ (Real.log 3 / Real.log 2)) /
        ((3 : ℝ) ^ (-γ) * Real.log N ^ (2 * γ - ε))) = 9 * rhs N := by
      have h3_neg : (3 : ℝ) ^ (-γ) = (2 / 3 : ℝ) := by
        rw [Real.rpow_neg (by norm_num), h3_rpow_γ]; norm_num
      dsimp [rhs]; rw [h3_neg]
      field_simp [(Real.rpow_pos_of_pos (by linarith : 0 < Real.log N) (2 * γ - ε)).ne']; ring
    calc (binomCoprimeCount 6 N : ℝ)
        ≤ 2 * ((3 : ℝ) ^ L / (3 / 2 : ℝ) ^ k) := hstep1
      _ ≤ 2 * ((3 * (N : ℝ) ^ (Real.log 3 / Real.log 2)) /
            ((3 : ℝ) ^ (-γ) * Real.log N ^ (2 * γ - ε))) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) h3L_le
            (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_pos_of_pos (by linarith) _)) hden_ge) zero_le_two
      _ = 9 * rhs N := h9_rhs
      _ ≤ C * rhs N := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (hrhs_pos hN2).le

/-- **Main Theorem** (asymptotic Big-O form on $\mathbb{N}$): for every $\varepsilon > 0$,
$$\mathrm{binomCoprimeCount}(6, N) = O\!\left(
\frac{N^{\log 3 / \log 2}}{(\log N)^{2(1 - \log_3 2) - \varepsilon}}\right)
\quad (N \to \infty).$$ -/
theorem isBigO_binomCoprimeCount_six (ε : ℝ) (hε : 0 < ε) :
    (fun N : ℕ ↦ (binomCoprimeCount 6 N : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (Real.log 3 / Real.log 2) /
        Real.log N ^ (2 * (1 - Real.logb 3 2) - ε)) := by
  obtain ⟨C, _, hC⟩ := exists_const_binomCoprimeCount_six_le ε hε
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hrhs_pos : 0 < (N : ℝ) ^ (Real.log 3 / Real.log 2) /
      Real.log N ^ (2 * (1 - Real.logb 3 2) - ε) :=
    _root_.div_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (Real.log_pos hN1) _)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_pos.le]
  exact hC N hN

/-! ### 6. Chinese Remainder Theorem Corollary for $\gcd(\binom{n}{m}, 6) = 3$ -/

/-- For $N \le 3$, no binomial coefficient $\binom{n}{m}$ with $0 \le m \le n < N$ satisfies
$\gcd(\binom{n}{m}, 6) = 3$. -/
theorem binomGcdEqCount_six_three_of_le_three {N : ℕ} (hN : N ≤ 3) :
    binomGcdEqCount 6 3 N = 0 := by
  rw [binomGcdEqCount_def]; interval_cases N <;> decide

/-- Chinese Remainder Theorem bounds for $\gcd(\binom{n}{m}, 6) = 3$: there exists $c_2 > 0$ such
that $c_2 N^{\log 3 / \log 2} \le \mathrm{binomGcdEqCount}(6, 3, N)$ for all $N \ge 4$, and
$\mathrm{binomGcdEqCount}(6, 3, N) \le N^{\log 3 / \log 2}$ for all $N \in \mathbb{N}$. -/
theorem binomGcdEqCount_six_three_bounds :
    (∃ c₂ : ℝ, 0 < c₂ ∧
        ∀ N : ℕ, 4 ≤ N →
          c₂ * (N : ℝ) ^ (Real.log 3 / Real.log 2) ≤ (binomGcdEqCount 6 3 N : ℝ)) ∧
      ∀ N : ℕ, (binomGcdEqCount 6 3 N : ℝ) ≤ (N : ℝ) ^ (Real.log 3 / Real.log 2) := by
  refine ⟨?_, fun N ↦ ?_⟩
  · have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog2_lt_3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    let β : ℝ := 1 - Real.logb 3 2
    have hβ_pos : 0 < β := by
      dsimp [β]; rw [Real.logb, sub_pos, div_lt_one hlog3_pos]; exact hlog2_lt_3
    obtain ⟨C, hC_pos, hC⟩ := exists_const_binomCoprimeCount_six_le β hβ_pos
    let M : ℕ := max 4 (⌈Real.exp ((4 * C) ^ (1 / β))⌉₊ + 1)
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hMpow_pos : 0 < (M : ℝ) ^ (Real.log 3 / Real.log 2) := Real.rpow_pos_of_pos hM_pos _
    refine ⟨min (1 / 4) (1 / (M : ℝ) ^ (Real.log 3 / Real.log 2)),
      lt_min (by norm_num) (one_div_pos.mpr hMpow_pos), fun N hN4 ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hNpow_pos : 0 < (N : ℝ) ^ (Real.log 3 / Real.log 2) := Real.rpow_pos_of_pos hN_pos _
    by_cases hNM : M ≤ N
    · have hexp_le : Real.exp ((4 * C) ^ (1 / β)) ≤ (N : ℝ) := by
        have hceil : ⌈Real.exp ((4 * C) ^ (1 / β))⌉₊ < N := by
          have := (le_max_right 4 _).trans hNM; omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast hceil.le)
      have hlog_ge : (4 * C) ^ (1 / β) ≤ Real.log N := (Real.le_log_iff_exp_le hN_pos).mpr hexp_le
      have h4C_le : 4 * C ≤ Real.log N ^ β := by
        have hr := Real.rpow_le_rpow (by positivity) hlog_ge hβ_pos.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ_pos.ne', Real.rpow_one] at hr
      have hlog_pos : 0 < Real.log N :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hlog_ge
      have hlog_pow_pos : 0 < Real.log N ^ β := Real.rpow_pos_of_pos hlog_pos β
      have hcop_le : (binomCoprimeCount 6 N : ℝ) ≤
          (1 / 4 : ℝ) * (N : ℝ) ^ (Real.log 3 / Real.log 2) := by
        have hmain := hC N (by omega)
        rw [show 2 * (1 - Real.logb 3 2) - β = β by dsimp [β]; ring] at hmain
        have hdiv_le : C / Real.log N ^ β ≤ 1 / 4 :=
          (div_le_div_iff₀ hlog_pow_pos (by norm_num)).mpr (by linarith)
        calc (binomCoprimeCount 6 N : ℝ)
            ≤ C * ((N : ℝ) ^ (Real.log 3 / Real.log 2) / Real.log N ^ β) := hmain
          _ = (C / Real.log N ^ β) * (N : ℝ) ^ (Real.log 3 / Real.log 2) := by ring
          _ ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (Real.log 3 / Real.log 2) :=
              mul_le_mul_of_nonneg_right hdiv_le hNpow_pos.le
      have h2_gt : (1 / 2 : ℝ) * (N : ℝ) ^ (Real.log 3 / Real.log 2) <
          (binomNonDivCount 2 N : ℝ) := by
        simpa [show (2 * (2 + 1) / 2 : ℕ) = 3 by decide] using
          Prime.half_rpow_lt_binomNonDivCount Nat.prime_two (by omega : 1 ≤ N)
      have hcop_le_two : binomCoprimeCount 6 N ≤ binomNonDivCount 2 N := by
        rw [binomCoprimeCount_def, binomNonDivCount_def]
        refine Finset.sum_le_sum fun n _ ↦ Finset.card_le_card fun m hm ↦ ?_
        simp only [Finset.mem_filter] at hm ⊢
        refine ⟨hm.1, fun h2 ↦ ?_⟩
        have hg : 2 ∣ Nat.gcd (n.choose m) 6 := Nat.dvd_gcd h2 (by decide)
        rw [Nat.Coprime] at hm; rw [hm.2] at hg; omega
      have hcast_eq : (binomGcdEqCount 6 3 N : ℝ) =
          (binomNonDivCount 2 N : ℝ) - (binomCoprimeCount 6 N : ℝ) := by
        rw [binomGcdEqCount_six_three_eq N, Nat.cast_sub hcop_le_two]
      have hmin_le := mul_le_mul_of_nonneg_right
        (min_le_left (1 / 4 : ℝ) (1 / (M : ℝ) ^ (Real.log 3 / Real.log 2))) hNpow_pos.le
      linarith
    · have hN_ge1 : (1 : ℝ) ≤ (binomGcdEqCount 6 3 N : ℝ) := by
        have h4_val : 1 ≤ binomGcdEqCount 6 3 4 := by rw [binomGcdEqCount_def]; decide
        exact_mod_cast h4_val.trans (binomGcdEqCount_mono 6 3 hN4)
      have hpow_le : (N : ℝ) ^ (Real.log 3 / Real.log 2) ≤ (M : ℝ) ^ (Real.log 3 / Real.log 2) :=
        Real.rpow_le_rpow hN_pos.le (Nat.cast_le.mpr (Nat.lt_of_not_ge hNM).le) (by positivity)
      calc min (1 / 4 : ℝ) (1 / (M : ℝ) ^ (Real.log 3 / Real.log 2)) *
            (N : ℝ) ^ (Real.log 3 / Real.log 2)
          ≤ (1 / (M : ℝ) ^ (Real.log 3 / Real.log 2)) * (M : ℝ) ^ (Real.log 3 / Real.log 2) :=
            mul_le_mul (min_le_right _ _) hpow_le hNpow_pos.le (by positivity)
        _ = 1 := one_div_mul_cancel hMpow_pos.ne'
        _ ≤ (binomGcdEqCount 6 3 N : ℝ) := hN_ge1
  · have hle : binomGcdEqCount 6 3 N ≤ binomNonDivCount 2 N := by
      rw [binomGcdEqCount_six_three_eq]; exact Nat.sub_le _ _
    have h2 := Prime.binomNonDivCount_le_rpow Nat.prime_two N
    rw [show (2 * (2 + 1) / 2 : ℕ) = 3 by decide] at h2
    exact (Nat.cast_le.mpr hle).trans (by simpa using h2)

end Nat

end Papers.arxiv_2608_08098
