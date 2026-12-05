module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Caballero and Diego Villamizar, "On the cycle structure of the symmetric tensor power
of permutations", arXiv:2605.27214, https://arxiv.org/abs/2605.27214. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Papers.arxiv_2605_27214.CycleStructure
public import Papers.arxiv_2605_27214.EigenvaluesTrace
public import Papers.arxiv_2605_27214.FixedPoints

import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2605.27214`

Compiling counterexamples under standard Lean axioms on genuine canonical carriers for the
statement and intermediate-equation discrepancies in Sebastian Caballero and Diego Villamizar,
*"On the cycle structure of the symmetric tensor power of permutations"* (`arXiv:2605.27214`),
corresponding to the entries documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2605_27214.erratum_eigenvalues_strict_bound_fin_two`
- `Papers.arxiv_2605_27214.erratum_cor_three_two_counterexample_fin_two`
- `Papers.arxiv_2605_27214.erratum_eq_divBin_counterexample`
- `Papers.arxiv_2605_27214.erratum_eq_inverse_counterexample`
- `Papers.arxiv_2605_27214.printedBoundaryK`,
  `Papers.arxiv_2605_27214.printedBoundaryK_def`,
  `Papers.arxiv_2605_27214.printedBoundaryN`,
  `Papers.arxiv_2605_27214.printedBoundaryN_def`
- `Papers.arxiv_2605_27214.erratum_boundaryK_counterexample`
- `Papers.arxiv_2605_27214.erratum_boundaryN_counterexample`
- `Papers.arxiv_2605_27214.erratum_genFunc_printed_rhs_counterexample`

## Source correspondence

- §2 Lemma `\label{lemma:eigenvalues}` (`main.tex`, lines 231, 235):
  `erratum_eigenvalues_strict_bound_fin_two`.
- §3 Corollary (`main.tex`, lines 283–288):
  `erratum_cor_three_two_counterexample_fin_two`.
- §4 Proof of Thm. `\label{theo:recur}`, Eqs. `\label{eq:divBin}` and `\label{eq:inverse}`
  (`main.tex`, lines 393, 400): `erratum_eq_divBin_counterexample`,
  `erratum_eq_inverse_counterexample`.
- §4 Corollary `\label{eq:genFunc}` (`main.tex`, lines 434–440): `printedBoundaryK`,
  `printedBoundaryN`, `erratum_boundaryK_counterexample`, `erratum_boundaryN_counterexample`,
  `erratum_genFunc_printed_rhs_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical explanations and exact repairs.
-/

public section

namespace Papers.arxiv_2605_27214

open ArithmeticFunction MvPowerSeries

/-- Counterexample for the printed strict bound $0 \le k < \ell - 1$ in Lemma
`\label{lemma:eigenvalues}` (`main.tex`, lines 231, 235): for $\sigma = (0\,1) \in \mathfrak{S}_2$
($\ell = 2$), $-1$ is an eigenvalue of $A_\sigma$ of multiplicity $1$, yet no $k < 2 - 1$ satisfies
$\exp(2\pi i k / 2) = -1$ (the missing index is $k = \ell - 1 = 1$). -/
theorem erratum_eigenvalues_strict_bound_fin_two :
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    (σ.permMatrix ℂ).charpoly.roots.count (-1) = 1 ∧
      ¬ ∃ k < 2 - 1, cycleRootOfUnity 2 k = -1 := by
  intro σ
  have hcyc : σ.cycleType = {2} := by
    rw [(Equiv.Perm.isCycle_swap (by decide : (0 : Fin 2) ≠ 1)).cycleType]
    decide
  have hsupp : σ.support = Finset.univ := by
    ext x; fin_cases x <;> simp [σ]
  have hfct : σ.fullCycleType = {2} := by
    rw [Equiv.Perm.fullCycleType_eq_cycleType hsupp, hcyc]
  refine ⟨?_, ?_⟩
  · rw [count_neg_one_roots_charpoly_permMatrix, hfct]; decide
  · rintro ⟨k, hk, heq⟩
    have hk0 : k = 0 := by omega
    rw [hk0, cycleRootOfUnity_zero] at heq
    norm_num at heq

/-- Counterexample for §3 Corollary (`main.tex`, lines 283–288) at $n = 2$, $a = 0 < b = 1$,
$k = 2$: the actual $2$-cycle count is $C_2((0\,1)^{\odot 2}) = 1$, whereas the printed formula
with lower index $n - 3$ yields $3/2 \ne 1$ under the standard negative-index convention
$\binom{\cdot}{-1} = 0$ and $1/2 \ne 1$ under truncated natural-number subtraction `2 - 3 = 0`. -/
theorem erratum_cor_three_two_counterexample_fin_two :
    cycleCount (permSymTensorPower (Equiv.swap (0 : Fin 2) 1) 2) 2 = 1 ∧
      ((((2 + 2 - 1).choose (2 - 1) : ℚ) - 0) / 2 = 3 / 2 ∧
        (3 / 2 : ℚ) ≠ (cycleCount (permSymTensorPower (Equiv.swap (0 : Fin 2) 1) 2) 2 : ℚ)) ∧
      ((((2 + 2 - 1).choose (2 - 1) : ℚ) -
        ∑ ℓ ∈ Finset.range (2 / 2 + 1),
          ((2 - 2 * ℓ + 2 - 3).choose (2 - 3) : ℚ)) / 2 = 1 / 2 ∧
        (1 / 2 : ℚ) ≠ (cycleCount (permSymTensorPower (Equiv.swap (0 : Fin 2) 1) 2) 2 : ℚ)) := by
  have hc : (cycleCount (permSymTensorPower (Equiv.swap (0 : Fin 2) 1) 2) 2 : ℚ) = 1 := by
    rw [cycleCount_permSymTensorPower_swap_two (by decide : (0 : Fin 2) < 1) 2]
    norm_num [Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_succ_succ]
  have hc_nat : cycleCount (permSymTensorPower (Equiv.swap (0 : Fin 2) 1) 2) 2 = 1 := by
    exact_mod_cast hc
  refine ⟨hc_nat, ⟨by norm_num, by rw [hc]; norm_num⟩, ?_⟩
  have hbad : (((2 + 2 - 1).choose (2 - 1) : ℚ) -
      ∑ ℓ ∈ Finset.range (2 / 2 + 1), ((2 - 2 * ℓ + 2 - 3).choose (2 - 3) : ℚ)) / 2 = 1 / 2 := by
    norm_num [Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_succ_succ]
  exact ⟨hbad, by rw [hc]; norm_num⟩

/-- Counterexample for Eq. `\label{eq:divBin}` (`main.tex`, line 393) when $s \nmid \ell$:
for $\ell = 6$, $s = 4$, $k = 3$ ($1 \le s \le \ell$, $1 < \ell$, $1 < k$), the left-hand side
$\sum_{e \mid 4} e \cdot C^{(6,e)}_{6,3}$ equals $2$, whereas the printed right-hand side with
$[4 \mid 6 \text{ and } (6/4) \mid 3]$ evaluates to $0$. -/
theorem erratum_eq_divBin_counterexample :
    (∑ e ∈ (4 : ℕ).divisors, e * initialCycleCount 6 e 6 3 le_rfl) = 2 ∧
      (if 4 ∣ 6 ∧ (6 / 4) ∣ 3 then (4 + 3 / (6 / 4) - 1).choose (4 - 1) else 0) = 0 ∧
      (∑ e ∈ (4 : ℕ).divisors, e * initialCycleCount 6 e 6 3 le_rfl) ≠
        (if 4 ∣ 6 ∧ (6 / 4) ∣ 3 then (4 + 3 / (6 / 4) - 1).choose (4 - 1) else 0) := by
  have hlhs : (∑ e ∈ (4 : ℕ).divisors, e * initialCycleCount 6 e 6 3 le_rfl) = 2 := by
    rw [sum_divisors_mul_initialCycleCount_diag (by decide) (by decide) 3]
    decide
  have hrhs : (if 4 ∣ 6 ∧ (6 / 4) ∣ 3 then (4 + 3 / (6 / 4) - 1).choose (4 - 1) else 0) = 0 := by
    decide
  exact ⟨hlhs, hrhs, by omega⟩

/-- Counterexample for Eq. `\label{eq:inverse}` (`main.tex`, line 400) when $s \nmid \ell$:
for $\ell = 6$, $s = 4$, $k = 3$ ($1 \le s \le \ell$, $1 < \ell$, $1 < k$), the left-hand side
$4 \cdot C^{(6,4)}_{6,3}$ equals $0$, whereas the printed Möbius sum on the right-hand side equals
$-2$ (from $e = 2$, $4/2 = 2 \mid 6$, $6/2 = 3 \mid 3$). -/
theorem erratum_eq_inverse_counterexample :
    (4 : ℚ) * (initialCycleCount 6 4 6 3 le_rfl : ℚ) = 0 ∧
      (∑ e ∈ (4 : ℕ).divisors, (moebius e : ℚ) *
        (if (4 / e) ∣ 6 ∧ (6 / (4 / e)) ∣ 3 then
          ((4 / e + 3 / (6 / (4 / e)) - 1).choose (4 / e - 1) : ℚ) else 0)) = -2 ∧
      (4 : ℚ) * (initialCycleCount 6 4 6 3 le_rfl : ℚ) ≠
        ∑ e ∈ (4 : ℕ).divisors, (moebius e : ℚ) *
          (if (4 / e) ∣ 6 ∧ (6 / (4 / e)) ∣ 3 then
            ((4 / e + 3 / (6 / (4 / e)) - 1).choose (4 / e - 1) : ℚ) else 0) := by
  have hlhs : (4 : ℚ) * (initialCycleCount 6 4 6 3 le_rfl : ℚ) = 0 := by
    rw [initialCycleCount_diag_eq_zero_of_not_dvd (by decide) (by decide) (by decide)]
    norm_num
  have hdiv4 : (4 : ℕ).divisors = {1, 2, 4} := by decide
  have hm4 : moebius 4 = 0 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, moebius_apply_prime_pow Nat.prime_two (by decide)]
    simp
  have hrhs : (∑ e ∈ (4 : ℕ).divisors, (moebius e : ℚ) *
      (if (4 / e) ∣ 6 ∧ (6 / (4 / e)) ∣ 3 then
        ((4 / e + 3 / (6 / (4 / e)) - 1).choose (4 / e - 1) : ℚ) else 0)) = -2 := by
    rw [hdiv4, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h1 : ¬ ((4 / 1) ∣ 6 ∧ (6 / (4 / 1)) ∣ 3) := by decide
    have h2 : (4 / 2) ∣ 6 ∧ (6 / (4 / 2)) ∣ 3 := by decide
    simp only [moebius_apply_one, moebius_apply_prime Nat.prime_two, hm4, Int.cast_zero, zero_mul,
      add_zero, ite_eq_right h1, ite_eq_left h2]
    norm_num [show (4 : ℕ) / 2 = 2 by decide, show (6 : ℕ) / 2 = 3 by decide, Nat.choose_one_right]
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

private noncomputable def p2Err (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

private lemma p2Err_zero (a b : ℕ) : p2Err a b 0 = a := by simp [p2Err]

private lemma p2Err_one (a b : ℕ) : p2Err a b 1 = b := by simp [p2Err]

private lemma p2Err_inj {a b c d : ℕ} : p2Err a b = p2Err c d ↔ a = c ∧ b = d :=
  ⟨fun h ↦ ⟨(p2Err_zero a b).symm.trans ((congrFun (congrArg DFunLike.coe h) 0).trans
      (p2Err_zero c d)),
    (p2Err_one a b).symm.trans ((congrFun (congrArg DFunLike.coe h) 1).trans (p2Err_one c d))⟩,
   fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩

private lemma coeff_p2_one (n k : ℕ) :
    coeff (p2Err n k) (1 : MvPowerSeries (Fin 2) ℚ) = if n = 0 ∧ k = 0 then 1 else 0 := by
  have hz : p2Err n k = 0 ↔ n = 0 ∧ k = 0 := by
    rw [show (0 : Fin 2 →₀ ℕ) = p2Err 0 0 by simp [p2Err]]; exact p2Err_inj
  simp only [coeff_one, hz]

private lemma coeff_p2_X0_pow_mul (a n k : ℕ) (φ : MvPowerSeries (Fin 2) ℚ) :
    coeff (p2Err n k) ((X 0 : MvPowerSeries (Fin 2) ℚ) ^ a * φ) =
      if a ≤ n then coeff (p2Err (n - a) k) φ else 0 := by
  have hle : Finsupp.single (0 : Fin 2) a ≤ p2Err n k ↔ a ≤ n := by
    simp [Finsupp.le_def, p2Err]
  have hsub : p2Err n k - Finsupp.single (0 : Fin 2) a = p2Err (n - a) k := by
    ext j; fin_cases j <;> simp [p2Err]
  rw [X_pow_eq, coeff_monomial_mul, one_mul, hsub]
  simp only [hle]

private lemma coeff_p2_X1_pow_mul (b n k : ℕ) (φ : MvPowerSeries (Fin 2) ℚ) :
    coeff (p2Err n k) ((X 1 : MvPowerSeries (Fin 2) ℚ) ^ b * φ) =
      if b ≤ k then coeff (p2Err n (k - b)) φ else 0 := by
  have hle : Finsupp.single (1 : Fin 2) b ≤ p2Err n k ↔ b ≤ k := by
    simp [Finsupp.le_def, p2Err]
  have hsub : p2Err n k - Finsupp.single (1 : Fin 2) b = p2Err n (k - b) := by
    ext j; fin_cases j <;> simp [p2Err]
  rw [X_pow_eq, coeff_monomial_mul, one_mul, hsub]
  simp only [hle]

private noncomputable def invSeriesErr (q e : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun m ↦ if m 0 = 0 ∧ q ∣ m 1 then ((m 1 / q + e - 1).choose (m 1 / q) : ℚ) else 0

private lemma coeff_p2_invSeriesErr (q e n k : ℕ) :
    coeff (p2Err n k) (invSeriesErr q e) =
      if n = 0 ∧ q ∣ k then ((k / q + e - 1).choose (k / q) : ℚ) else 0 := by
  dsimp only [coeff_apply, invSeriesErr]; rw [p2Err_zero, p2Err_one]

private lemma invSeriesErr_mul_one_sub_y_pow {q : ℕ} (hq : 1 ≤ q) (e : ℕ) :
    ((1 - (X 1 : MvPowerSeries (Fin 2) ℚ) ^ q) ^ e)⁻¹ = invSeriesErr q e := by
  have hmul : ∀ d, invSeriesErr q d * (1 - (X 1 : MvPowerSeries (Fin 2) ℚ) ^ q) ^ d = 1 := by
    intro d
    induction d with
    | zero =>
      rw [pow_zero, mul_one]; ext m
      rw [show m = p2Err (m 0) (m 1) by ext j; fin_cases j <;> simp [p2Err]]
      rw [coeff_p2_invSeriesErr, coeff_p2_one]
      rcases m 1 with _ | k'
      · by_cases hm0 : m 0 = 0 <;> simp [hm0]
      · rw [ite_eq_right (by omega : ¬(m 0 = 0 ∧ k' + 1 = 0))]
        by_cases hc : m 0 = 0 ∧ q ∣ k' + 1
        · rw [ite_eq_left hc, Nat.add_zero, Nat.choose_eq_zero_of_lt (Nat.sub_lt (Nat.div_pos
            (Nat.le_of_dvd (Nat.succ_pos k') hc.2) hq) Nat.zero_lt_one), Nat.cast_zero]
        · rw [ite_eq_right hc]
    | succ d ih =>
      have hstep : invSeriesErr q (d + 1) * (1 - (X 1 : MvPowerSeries (Fin 2) ℚ) ^ q) =
          invSeriesErr q d := by
        ext m
        rw [show m = p2Err (m 0) (m 1) by ext j; fin_cases j <;> simp [p2Err]]
        rw [show invSeriesErr q (d + 1) * (1 - (X 1 : MvPowerSeries (Fin 2) ℚ) ^ q) =
          invSeriesErr q (d + 1) - (X 1 : MvPowerSeries (Fin 2) ℚ) ^ q * invSeriesErr q (d + 1)
          by ring, map_sub, coeff_p2_X1_pow_mul, coeff_p2_invSeriesErr, coeff_p2_invSeriesErr,
          coeff_p2_invSeriesErr]
        by_cases hm0 : m 0 = 0
        · by_cases hqm : q ∣ m 1
          · obtain ⟨c, hc⟩ := hqm
            rcases c with _ | c
            · have hnot : ¬ q ≤ m 1 := by omega
              rw [ite_eq_right hnot, ite_eq_left ⟨hm0, 0, hc⟩, ite_eq_left ⟨hm0, 0, hc⟩, hc,
                mul_zero, Nat.zero_div, Nat.choose_zero_right, Nat.choose_zero_right]
              ring
            · have hqle : q ≤ m 1 := by rw [hc]; nlinarith
              rw [ite_eq_left hqle, ite_eq_left ⟨hm0, c + 1, hc⟩,
                show m 1 - q = q * c by rw [hc, mul_add, mul_one, Nat.add_sub_cancel],
                ite_eq_left ⟨hm0, c, rfl⟩, ite_eq_left ⟨hm0, c + 1, hc⟩,
                show m 1 / q = c + 1 by rw [hc, Nat.mul_div_right _ hq],
                Nat.mul_div_right _ hq, show c + 1 + (d + 1) - 1 = c + d + 1 by omega,
                show c + 1 + d - 1 = c + d by omega, show c + (d + 1) - 1 = c + d by omega,
                Nat.choose_succ_succ' (c + d) c]
              push_cast; ring
          · have hnd : q ≤ m 1 → ¬ q ∣ m 1 - q := fun hle' ⟨c, hc⟩ ↦ hqm ⟨c + 1, by
              rw [mul_add, mul_one, ← hc, Nat.sub_add_cancel hle']⟩
            by_cases hle' : q ≤ m 1
            · simp only [hm0, hqm, hle', hnd hle', and_false, ↓reduceIte, sub_self]
            · simp only [hm0, hqm, hle', and_false, ↓reduceIte, sub_self]
        · simp only [hm0, false_and, ↓reduceIte, ite_self, sub_self]
      rw [pow_succ', ← mul_assoc, hstep, ih]
  have hnz : constantCoeff ((1 - (X 1 : MvPowerSeries (Fin 2) ℚ) ^ q) ^ e) ≠ 0 := by
    rw [map_pow, map_sub, map_one, map_pow, constantCoeff_X, zero_pow (by omega)]
    norm_num
  exact ((MvPowerSeries.eq_inv_iff_mul_eq_one hnz).mpr (hmul e)).symm

/-- Printed expression for $\mathcal{A}_{s,\ell}(x,y)$ in Corollary 4.1 (`main.tex`, line 438),
with exponents $e\ell/s$ and $re\ell/s$. -/
noncomputable def printedBoundaryK (s ℓ : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  let x : MvPowerSeries (Fin 2) ℚ := X 0
  let y : MvPowerSeries (Fin 2) ℚ := X 1
  (if s = ℓ then x ^ ℓ * y else 0) +
    (if s ∣ ℓ then C ((s : ℚ)⁻¹) else 0) * x ^ ℓ *
      ∑ e ∈ s.divisors, C (moebius (s / e) : ℚ) *
        (((1 - y ^ (e * ℓ / s)) ^ e)⁻¹ -
          ∑ r ∈ Finset.range ((2 * e + ℓ - 1) / ℓ),
            C (((e + r - 1).choose (e - 1) : ℚ)) * y ^ (r * (e * ℓ / s)))

/-- Unfolding identity for `printedBoundaryK`. -/
theorem printedBoundaryK_def (s ℓ : ℕ) : printedBoundaryK s ℓ =
    let x : MvPowerSeries (Fin 2) ℚ := X 0
    let y : MvPowerSeries (Fin 2) ℚ := X 1
    (if s = ℓ then x ^ ℓ * y else 0) +
      (if s ∣ ℓ then C ((s : ℚ)⁻¹) else 0) * x ^ ℓ *
        ∑ e ∈ s.divisors, C (moebius (s / e) : ℚ) *
          (((1 - y ^ (e * ℓ / s)) ^ e)⁻¹ -
            ∑ r ∈ Finset.range ((2 * e + ℓ - 1) / ℓ),
              C (((e + r - 1).choose (e - 1) : ℚ)) * y ^ (r * (e * ℓ / s))) := by rfl

/-- Printed expression for $\mathcal{B}_{s,\ell}(x,y)$ in Corollary 4.1 (`main.tex`, line 439),
omitting the factor $(1 - x)^{-1}$ on $[s = \ell]x^\ell y$. -/
noncomputable def printedBoundaryN (s ℓ : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  let x : MvPowerSeries (Fin 2) ℚ := X 0
  let y : MvPowerSeries (Fin 2) ℚ := X 1
  (if s = ℓ then x ^ ℓ * y else 0) +
    (if s = 1 then x ^ (ℓ + 1) * y * ((1 - x) ^ 2)⁻¹ else 0)

/-- Unfolding identity for `printedBoundaryN`. -/
theorem printedBoundaryN_def (s ℓ : ℕ) : printedBoundaryN s ℓ =
    let x : MvPowerSeries (Fin 2) ℚ := X 0
    let y : MvPowerSeries (Fin 2) ℚ := X 1
    (if s = ℓ then x ^ ℓ * y else 0) +
      (if s = 1 then x ^ (ℓ + 1) * y * ((1 - x) ^ 2)⁻¹ else 0) := by rfl

private lemma coeff_p2_X0_X1_pow (a b n k : ℕ) :
    coeff (p2Err n k) ((X 0 : MvPowerSeries (Fin 2) ℚ) ^ a * X 1 ^ b) =
      if n = a ∧ k = b then 1 else 0 := by
  have heq : (X 0 : MvPowerSeries (Fin 2) ℚ) ^ a * X 1 ^ b =
      monomial (R := ℚ) (p2Err a b) 1 := by
    rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, mul_one]; rfl
  rw [heq, coeff_monomial]
  simp only [p2Err_inj, eq_comm]

private lemma coeff_p2_X0_sq_X1 (n k : ℕ) :
    coeff (p2Err n k) ((X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2 * X 1) =
      if n = 2 ∧ k = 1 then 1 else 0 := by
  simpa only [pow_one] using coeff_p2_X0_X1_pow 2 1 n k

private lemma printedBoundaryK_two_two_simplify :
    printedBoundaryK 2 2 = (X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2 * X 1 +
      C ((2 : ℚ)⁻¹) * (X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2 *
        (- (invSeriesErr 1 1 - 1) + (invSeriesErr 2 2 - (1 + C (2 : ℚ) * X 1 ^ 2))) := by
  rw [printedBoundaryK_def]; dsimp only
  rw [ite_eq_left rfl, ite_eq_left (dvd_refl 2),
    show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp only [Nat.div_self (by decide : 0 < 2), Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    show 2 / 1 = 2 by rfl, moebius_apply_one, moebius_apply_prime Nat.prime_two, Int.cast_neg,
    Int.cast_one, map_neg, map_one, neg_mul, one_mul]
  rw [invSeriesErr_mul_one_sub_y_pow (by decide) 1,
    invSeriesErr_mul_one_sub_y_pow (by decide) 2,
    Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp

private lemma printedBoundaryN_two_two_simplify :
    printedBoundaryN 2 2 = (X 0 : MvPowerSeries (Fin 2) ℚ) ^ 2 * X 1 := by
  rw [printedBoundaryN_def]; dsimp only
  rw [ite_eq_left rfl, ite_eq_right (by decide : (2 : ℕ) ≠ 1), add_zero]

/-- Counterexample for the printed $\mathcal{A}_{s,\ell}(x,y)$ in Corollary 4.1 (`main.tex`,
line 438), which writes exponent $e\ell/s$ instead of $\ell/e$: at $s = \ell = 2$ ($1 \le s \le
\ell$ and $1 < \ell$), the true series `cycleCountBoundaryK 2 2` has $x^2 y$-coefficient $1$,
whereas the printed expression has $x^2 y$-coefficient $1/2 \ne 1$. -/
theorem erratum_boundaryK_counterexample :
    coeff (Finsupp.single 0 2 + Finsupp.single 1 1) (cycleCountBoundaryK 2 2) = 1 ∧
      coeff (Finsupp.single 0 2 + Finsupp.single 1 1) (printedBoundaryK 2 2) = 1 / 2 ∧
      cycleCountBoundaryK 2 2 ≠ printedBoundaryK 2 2 := by
  change coeff (p2Err 2 1) (cycleCountBoundaryK 2 2) = 1 ∧
    coeff (p2Err 2 1) (printedBoundaryK 2 2) = 1 / 2 ∧
    cycleCountBoundaryK 2 2 ≠ printedBoundaryK 2 2
  have htrue : coeff (p2Err 2 1) (cycleCountBoundaryK 2 2) = 1 := by
    rw [coeff_cycleCountBoundaryK, p2Err_zero, p2Err_one, ite_eq_left ⟨rfl, le_rfl⟩,
      initialCycleCount_k_one le_rfl (by decide) 2]
    norm_num
  have h01 : coeff (p2Err 0 1) (invSeriesErr 1 1 - 1) = 1 := by
    rw [map_sub, coeff_p2_invSeriesErr, coeff_p2_one]; norm_num
  have h02 : coeff (p2Err 0 1) (invSeriesErr 2 2 - (1 + C (2 : ℚ) * X 1 ^ 2)) = 0 := by
    rw [map_sub, map_add, coeff_C_mul, coeff_p2_invSeriesErr, coeff_p2_one,
      show coeff (p2Err 0 1) ((X 1 : MvPowerSeries (Fin 2) ℚ) ^ 2) = 0 from by
        have h := coeff_p2_X0_X1_pow 0 2 0 1; rw [pow_zero, one_mul] at h; rw [h]; decide]
    norm_num
  have hprint : coeff (p2Err 2 1) (printedBoundaryK 2 2) = 1 / 2 := by
    rw [printedBoundaryK_two_two_simplify, map_add, coeff_p2_X0_sq_X1, ite_eq_left ⟨rfl, rfl⟩,
      mul_assoc, coeff_C_mul, coeff_p2_X0_pow_mul, ite_eq_left le_rfl, Nat.sub_self, map_add,
      map_neg, h01, h02]
    norm_num
  refine ⟨htrue, hprint, fun heq ↦ ?_⟩
  have := congrArg (coeff (p2Err 2 1)) heq
  rw [htrue, hprint] at this
  norm_num at this

/-- Counterexample for the printed $\mathcal{B}_{s,\ell}(x,y)$ in Corollary 4.1 (`main.tex`,
line 439), which omits $(1-x)^{-1}$ on $[s=\ell] x^\ell y$: at $s = \ell = 2$, the true series
`cycleCountBoundaryN 2 2` has $x^3 y$-coefficient $C^{(2,2)}_{3,1} = 1$, whereas the printed
expression $x^2 y$ has $x^3 y$-coefficient $0$. -/
theorem erratum_boundaryN_counterexample :
    coeff (Finsupp.single 0 3 + Finsupp.single 1 1) (cycleCountBoundaryN 2 2) = 1 ∧
      coeff (Finsupp.single 0 3 + Finsupp.single 1 1) (printedBoundaryN 2 2) = 0 ∧
      cycleCountBoundaryN 2 2 ≠ printedBoundaryN 2 2 := by
  change coeff (p2Err 3 1) (cycleCountBoundaryN 2 2) = 1 ∧
    coeff (p2Err 3 1) (printedBoundaryN 2 2) = 0 ∧
    cycleCountBoundaryN 2 2 ≠ printedBoundaryN 2 2
  have htrue : coeff (p2Err 3 1) (cycleCountBoundaryN 2 2) = 1 := by
    rw [coeff_cycleCountBoundaryN, p2Err_zero, p2Err_one,
      dite_eq_left (⟨by decide, rfl⟩ : 2 ≤ 3 ∧ 1 = 1),
      initialCycleCount_k_one (by decide) (by decide) 2]
    norm_num
  have hprint : coeff (p2Err 3 1) (printedBoundaryN 2 2) = 0 := by
    rw [printedBoundaryN_two_two_simplify, coeff_p2_X0_sq_X1]; decide
  refine ⟨htrue, hprint, fun heq ↦ ?_⟩
  have := congrArg (coeff (p2Err 3 1)) heq
  rw [htrue, hprint] at this
  norm_num at this

/-- Substituting the printed `printedBoundaryK 2 2` and `printedBoundaryN 2 2` into Eq.
`\label{eq:genFunc}` (`main.tex`, line 434) fails to recover `cycleCountGenSeries 2 2`, differing
already at the $x^2 y$-coefficient ($1/2 \ne 1$). -/
theorem erratum_genFunc_printed_rhs_counterexample :
    let x : MvPowerSeries (Fin 2) ℚ := X 0
    let y : MvPowerSeries (Fin 2) ℚ := X 1
    coeff (Finsupp.single 0 2 + Finsupp.single 1 1) (cycleCountGenSeries 2 2) = 1 ∧
      coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
        ((printedBoundaryK 2 2 * (1 - y) + printedBoundaryN 2 2 * (1 - x) -
          (if (2 : ℕ) = 2 then x ^ 2 * y else 0)) * (1 - x - y)⁻¹) = 1 / 2 ∧
      cycleCountGenSeries 2 2 ≠
        (printedBoundaryK 2 2 * (1 - y) + printedBoundaryN 2 2 * (1 - x) -
          (if (2 : ℕ) = 2 then x ^ 2 * y else 0)) * (1 - x - y)⁻¹ := by
  intro x y
  change coeff (p2Err 2 1) (cycleCountGenSeries 2 2) = 1 ∧
    coeff (p2Err 2 1) ((printedBoundaryK 2 2 * (1 - y) + printedBoundaryN 2 2 * (1 - x) -
      (if (2 : ℕ) = 2 then x ^ 2 * y else 0)) * (1 - x - y)⁻¹) = 1 / 2 ∧
    cycleCountGenSeries 2 2 ≠
      (printedBoundaryK 2 2 * (1 - y) + printedBoundaryN 2 2 * (1 - x) -
        (if (2 : ℕ) = 2 then x ^ 2 * y else 0)) * (1 - x - y)⁻¹
  set rhs := (printedBoundaryK 2 2 * (1 - y) + printedBoundaryN 2 2 * (1 - x) -
    (if (2 : ℕ) = 2 then x ^ 2 * y else 0)) * (1 - x - y)⁻¹
  have htrue : coeff (p2Err 2 1) (cycleCountGenSeries 2 2) = 1 := by
    rw [coeff_cycleCountGenSeries, p2Err_zero, p2Err_one,
      dite_eq_left (⟨le_rfl, le_rfl⟩ : 2 ≤ 2 ∧ 1 ≤ 1)]
    simpa [p2Err] using erratum_boundaryK_counterexample.1
  have hnz : constantCoeff (1 - x - y) ≠ 0 := by
    rw [map_sub, map_sub, map_one, constantCoeff_X, constantCoeff_X]; norm_num
  have hmul_eq : rhs * (1 - x - y) = printedBoundaryK 2 2 * (1 - y) +
      printedBoundaryN 2 2 * (1 - x) - x ^ 2 * y := by
    dsimp only [rhs]; rw [ite_eq_left rfl, mul_assoc, MvPowerSeries.inv_mul_cancel _ hnz, mul_one]
  have hbk_lt : ∀ n k, n < 2 ∨ k < 1 → coeff (p2Err n k) (printedBoundaryK 2 2) = 0 := by
    intro n k hnk
    rw [printedBoundaryK_two_two_simplify, map_add, coeff_p2_X0_sq_X1, ite_eq_right (by omega),
      zero_add, mul_assoc, coeff_C_mul, coeff_p2_X0_pow_mul]
    rcases hnk with hn | hk
    · rw [ite_eq_right (by omega), mul_zero]
    · obtain rfl : k = 0 := by omega
      split_ifs with h2n
      · rw [map_add, map_neg, map_sub, map_sub, map_add, coeff_C_mul, coeff_p2_invSeriesErr,
          coeff_p2_invSeriesErr, coeff_p2_one,
          show coeff (p2Err (n - 2) 0) ((X 1 : MvPowerSeries (Fin 2) ℚ) ^ 2) = 0 from by
            have h := coeff_p2_X0_X1_pow 0 2 (n - 2) 0
            rw [pow_zero, one_mul] at h; rw [h]; simp]
        by_cases hn2 : n = 2
        · subst hn2; norm_num
        · have hne : n - 2 ≠ 0 := by omega
          simp [hne]
      · rw [mul_zero]
  have hbn_lt : ∀ n k, n < 2 ∨ k < 1 → coeff (p2Err n k) (printedBoundaryN 2 2) = 0 :=
    fun n k hnk ↦ by
      rw [printedBoundaryN_two_two_simplify, coeff_p2_X0_sq_X1, ite_eq_right (by omega)]
  have hxy_lt : ∀ n k, n < 2 ∨ k < 1 → coeff (p2Err n k) (x ^ 2 * y) = 0 :=
    fun n k hnk ↦ by dsimp [x, y]; rw [coeff_p2_X0_sq_X1, ite_eq_right (by omega)]
  have hmul_sub_x : ∀ (n k : ℕ) (φ : MvPowerSeries (Fin 2) ℚ),
      coeff (p2Err n k) (φ * (1 - x)) =
        coeff (p2Err n k) φ - if 1 ≤ n then coeff (p2Err (n - 1) k) φ else 0 := fun n k φ ↦ by
    rw [show φ * (1 - x) = φ - X 0 ^ 1 * φ by dsimp [x]; ring, map_sub, coeff_p2_X0_pow_mul]
  have hmul_sub_y : ∀ (n k : ℕ) (φ : MvPowerSeries (Fin 2) ℚ),
      coeff (p2Err n k) (φ * (1 - y)) =
        coeff (p2Err n k) φ - if 1 ≤ k then coeff (p2Err n (k - 1)) φ else 0 := fun n k φ ↦ by
    rw [show φ * (1 - y) = φ - X 1 ^ 1 * φ by dsimp [y]; ring, map_sub, coeff_p2_X1_pow_mul]
  have hmul_sub_xy : ∀ (n k : ℕ) (φ : MvPowerSeries (Fin 2) ℚ),
      coeff (p2Err n k) (φ * (1 - x - y)) = coeff (p2Err n k) φ -
        (if 1 ≤ n then coeff (p2Err (n - 1) k) φ else 0) -
        (if 1 ≤ k then coeff (p2Err n (k - 1)) φ else 0) := fun n k φ ↦ by
    rw [show φ * (1 - x - y) = φ * (1 - x) - X 1 ^ 1 * φ by dsimp [x, y]; ring, map_sub,
      hmul_sub_x, coeff_p2_X1_pow_mul]
  have hrhs_lt : ∀ d n k : ℕ, n + k = d → n < 2 ∨ k < 1 → coeff (p2Err n k) rhs = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro n k hd hnk
      have hlhs := congrArg (coeff (p2Err n k)) hmul_eq
      rw [hmul_sub_xy, map_sub, map_add, hmul_sub_y, hmul_sub_x] at hlhs
      have ha1 : coeff (p2Err n k) (printedBoundaryK 2 2) = 0 := hbk_lt n k hnk
      have ha2 : (if 1 ≤ k then coeff (p2Err n (k - 1)) (printedBoundaryK 2 2) else 0) = 0 := by
        split_ifs with hk1
        · exact hbk_lt n (k - 1) (by omega)
        · rfl
      have hb1 : coeff (p2Err n k) (printedBoundaryN 2 2) = 0 := hbn_lt n k hnk
      have hb2 : (if 1 ≤ n then coeff (p2Err (n - 1) k) (printedBoundaryN 2 2) else 0) = 0 := by
        split_ifs with hn1
        · exact hbn_lt (n - 1) k (by omega)
        · rfl
      have hc0 : coeff (p2Err n k) (x ^ 2 * y) = 0 := hxy_lt n k hnk
      have hr1 : (if 1 ≤ n then coeff (p2Err (n - 1) k) rhs else 0) = 0 := by
        split_ifs with hn1
        · exact ih (n - 1 + k) (by omega) (n - 1) k rfl (by omega)
        · rfl
      have hr2 : (if 1 ≤ k then coeff (p2Err n (k - 1)) rhs else 0) = 0 := by
        split_ifs with hk1
        · exact ih (n + (k - 1)) (by omega) n (k - 1) rfl (by omega)
        · rfl
      rw [ha1, ha2, hb1, hb2, hc0, hr1, hr2] at hlhs
      linarith
  have hrhs21 : coeff (p2Err 2 1) rhs = 1 / 2 := by
    have hlhs := congrArg (coeff (p2Err 2 1)) hmul_eq
    rw [hmul_sub_xy, map_sub, map_add, hmul_sub_y, hmul_sub_x] at hlhs
    have hbk21 : coeff (p2Err 2 1) (printedBoundaryK 2 2) = 1 / 2 := by
      simpa [p2Err] using erratum_boundaryK_counterexample.2.1
    have hbk20 : coeff (p2Err 2 0) (printedBoundaryK 2 2) = 0 := hbk_lt 2 0 (Or.inr (by decide))
    have hbn21 : coeff (p2Err 2 1) (printedBoundaryN 2 2) = 1 := by
      rw [printedBoundaryN_two_two_simplify, coeff_p2_X0_sq_X1, ite_eq_left ⟨rfl, rfl⟩]
    have hbn11 : coeff (p2Err 1 1) (printedBoundaryN 2 2) = 0 := hbn_lt 1 1 (Or.inl (by decide))
    have hxy21 : coeff (p2Err 2 1) (x ^ 2 * y) = 1 := by
      dsimp [x, y]; rw [coeff_p2_X0_sq_X1, ite_eq_left ⟨rfl, rfl⟩]
    have hr11 : coeff (p2Err 1 1) rhs = 0 := hrhs_lt 2 1 1 rfl (Or.inl (by decide))
    have hr20 : coeff (p2Err 2 0) rhs = 0 := hrhs_lt 2 2 0 rfl (Or.inr (by decide))
    simp only [Nat.reduceSub, show 1 ≤ (2 : ℕ) by decide, show 1 ≤ (1 : ℕ) by decide, ↓reduceIte]
      at hlhs
    rw [hbk21, hbk20, hbn21, hbn11, hxy21, hr11, hr20] at hlhs
    linarith
  refine ⟨htrue, hrhs21, fun heq ↦ ?_⟩
  have := congrArg (coeff (p2Err 2 1)) heq
  rw [htrue, hrhs21] at this
  norm_num at this

end Papers.arxiv_2605_27214
