module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvarado, Nicolás Arévalo-Hurtado,
   "The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$", arXiv:2601.05915,
   https://arxiv.org/abs/2601.05915, DOI: https://doi.org/10.3934/dcds.2026169. Original paper
   copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05915.SchneiderCoding

import PaperLib.Dynamics.BirkhoffSum.Basic

/-!
# Rational Approximation and Coincidence with the Lyapunov Exponent for $T_p$

Generalized Euler--Wallis convergents $p_n(x)/q_n(x)$, exact $p$-adic approximation error, and
dynamical Birkhoff-mean representation of the Diophantine approximation rate for the $p$-adic
Schneider continued-fraction map $T_p$ on `↥(IsLocalRing.maximalIdeal ℤ_[p])` under standard Lean
axioms:
1. **Euler--Wallis convergents and continued-fraction truncations**: recursive numerator and
   denominator sequences `convNum` and `convDen`, rational convergents `convergent`, unit-norm
   denominators `¬ ((p : ℤ) ∣ convDen x n)` and `‖(convDen x n : ℚ_[p])‖ = 1`, exact determinant
   identity $p_{n+1} q_n - p_n q_{n+1} = (-1)^n p^{a_1 + \cdots + a_{n+1}}$, coprimality
   `IsCoprime (convNum x n) (convDen x n)`, Möbius branch evaluation along `orbitWord`, truncation
   and continued-fraction tail identities, and exact $p$-adic error
   $\|x - p_n(x)/q_n(x)\|_p = p^{-(a_1(x) + \cdots + a_{n+1}(x))}$.
2. **Approximation potentials, Birkhoff telescoping, and Lyapunov coincidence**: auxiliary
   potentials `psiTwo` ($\psi_2$) and `approxPotential` ($\varphi$), exact evaluations
   $\psi_2(x) = p^{a_2(x)}$ and $\varphi(x) = p^{a_3(x)}$, telescoping Birkhoff sum identity, local
   constancy of $\log \varphi$ on cylinders of length $3$, equivalence of `HasApproxRate` with
   Birkhoff-average convergence of $\log \varphi$ and with `HasLyapunovExp`, and exact equality of
   level sets `approxRateLevelSet p α = lyapunovLevelSet p α` and
   `boundedApproxRateLevelSet p n α = boundedLyapunovLevelSet p n α`.

## Main declarations
- `Papers.arxiv_2601_05915.convNum`, `Papers.arxiv_2601_05915.convDen`,
  `Papers.arxiv_2601_05915.convergent`, `Papers.arxiv_2601_05915.not_dvd_convDen`,
  `Papers.arxiv_2601_05915.norm_padic_convDen_eq_one`,
  `Papers.arxiv_2601_05915.convDen_ne_zero`,
  `Papers.arxiv_2601_05915.convNum_mul_convDen_sub`,
  `Papers.arxiv_2601_05915.isCoprime_convNum_convDen`.
- `Papers.arxiv_2601_05915.orbitWord`,
  `Papers.arxiv_2601_05915.coe_padic_wordBranch_orbitWord`,
  `Papers.arxiv_2601_05915.coe_padic_convergent_eq_wordBranch`,
  `Papers.arxiv_2601_05915.wordBranch_orbitWord_iterate`,
  `Papers.arxiv_2601_05915.coe_padic_eq_convNum_convDen_iterate`,
  `Papers.arxiv_2601_05915.norm_sub_convergent`,
  `Papers.arxiv_2601_05915.neg_log_norm_sub_convergent`,
  `Papers.arxiv_2601_05915.tendsto_convergent`.
- `Papers.arxiv_2601_05915.psiTwo`, `Papers.arxiv_2601_05915.approxPotential`,
  `Papers.arxiv_2601_05915.birkhoffSum_log_approxPotential`,
  `Papers.arxiv_2601_05915.log_approxPotential_eq`,
  `Papers.arxiv_2601_05915.log_approxPotential_eq_on_wordCylinder_three`.
- `Papers.arxiv_2601_05915.HasApproxRate`, `Papers.arxiv_2601_05915.approxRateLevelSet`,
  `Papers.arxiv_2601_05915.boundedApproxRateLevelSet`,
  `Papers.arxiv_2601_05915.hasApproxRate_iff_tendsto_birkhoffAverage`,
  `Papers.arxiv_2601_05915.HasApproxRate.neg_limUnder_eq_limUnder_birkhoffAverage`,
  `Papers.arxiv_2601_05915.hasApproxRate_iff_hasLyapunovExp`,
  `Papers.arxiv_2601_05915.HasLyapunovExp.lyapunovExp_eq_neg_limUnder`,
  `Papers.arxiv_2601_05915.approxRateLevelSet_eq_lyapunovLevelSet`,
  `Papers.arxiv_2601_05915.boundedApproxRateLevelSet_eq_boundedLyapunovLevelSet`.

## Source correspondence
Sections 1 and 5 of Matias Alvarado and Nicolás Arévalo-Hurtado,
*The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$* (`arXiv:2601.05915`):
- Section 1 (`\label{SchneiderContinued}`, lines 491--496, 542--559): `convNum`, `convDen`,
  `convergent`, `orbitWord`, `coe_padic_convergent_eq_wordBranch`, `wordBranch_orbitWord_iterate`,
  `coe_padic_eq_convNum_convDen_iterate`, `HasLyapunovExp.lyapunovExp_eq_neg_limUnder`,
  `approxRateLevelSet_eq_lyapunovLevelSet`.
- Lemma 5.1 (`\label{Lemma1}`, lines 891--920): `psiTwo`, `approxPotential`, `HasApproxRate`,
  `approxPotential_eq_inv_norm_sub_div`, `birkhoffSum_log_approxPotential`,
  `hasApproxRate_iff_tendsto_birkhoffAverage`,
  `HasApproxRate.neg_limUnder_eq_limUnder_birkhoffAverage`.
- Proposition 5.2 (`\label{Proposition 52}`, lines 922--947): `log_approxPotential`,
  `log_approxPotential_eq_valuation`, `log_approxPotential_eq`,
  `log_approxPotential_eq_on_wordCylinder_three`, `isLocallyConstant_log_approxPotential`.
- Lines 948--963: `hasApproxRate_iff_hasLyapunovExp`, `approxRateLevelSet_eq_lyapunovLevelSet`,
  `boundedApproxRateLevelSet_eq_boundedLyapunovLevelSet`.

## Formalization Notes
None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2601_05915

/-! ### Generalized Euler--Wallis Convergents and Continued-Fraction Truncations -/

section Convergents
variable {p : ℕ} [hp : Fact p.Prime]
/-- Recursive Euler--Wallis numerator sequence $p_n(x) \in \mathbb{Z}$ of the $p$-adic Schneider
continued-fraction expansion of `x : ↥(IsLocalRing.maximalIdeal ℤ_[p])`:
$p_0(x) = 0$, $p_1(x) = p^{a_1(x)}$, and
$p_{n+2}(x) = b_{n+2}(x) p_{n+1}(x) + p^{a_{n+2}(x)} p_n(x)$. -/
noncomputable def convNum (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : ℕ → ℤ
  | 0 => 0
  | 1 => (p : ℤ) ^ digitA x
  | n + 2 =>
    (iterDigitB p (n + 1) x : ℤ) * convNum x (n + 1) +
      (p : ℤ) ^ iterDigitA p (n + 1) x * convNum x n
/-- Base case `convNum x 0 = 0`. -/
@[simp, grind =]
theorem convNum_zero (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : convNum x 0 = 0 := rfl
/-- Base case `convNum x 1 = (p : ℤ) ^ digitA x`. -/
@[simp, grind =]
theorem convNum_one (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    convNum x 1 = (p : ℤ) ^ digitA x := rfl
/-- Two-step Euler--Wallis recurrence for `convNum x (n + 2)`. -/
@[simp, grind =]
theorem convNum_add_two (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (n : ℕ) :
    convNum x (n + 2) =
      (iterDigitB p (n + 1) x : ℤ) * convNum x (n + 1) +
        (p : ℤ) ^ iterDigitA p (n + 1) x * convNum x n := rfl
/-- Recursive Euler--Wallis denominator sequence $q_n(x) \in \mathbb{Z}$ of the $p$-adic Schneider
continued-fraction expansion of `x : ↥(IsLocalRing.maximalIdeal ℤ_[p])`:
$q_0(x) = 1$, $q_1(x) = b_1(x)$, and
$q_{n+2}(x) = b_{n+2}(x) q_{n+1}(x) + p^{a_{n+2}(x)} q_n(x)$. -/
noncomputable def convDen (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : ℕ → ℤ
  | 0 => 1
  | 1 => (digitB x : ℤ)
  | n + 2 =>
    (iterDigitB p (n + 1) x : ℤ) * convDen x (n + 1) +
      (p : ℤ) ^ iterDigitA p (n + 1) x * convDen x n
/-- Base case `convDen x 0 = 1`. -/
@[simp, grind =]
theorem convDen_zero (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : convDen x 0 = 1 := rfl
/-- Base case `convDen x 1 = (digitB x : ℤ)`. -/
@[simp, grind =]
theorem convDen_one (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    convDen x 1 = (digitB x : ℤ) := rfl
/-- Two-step Euler--Wallis recurrence for `convDen x (n + 2)`. -/
@[simp, grind =]
theorem convDen_add_two (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (n : ℕ) :
    convDen x (n + 2) =
      (iterDigitB p (n + 1) x : ℤ) * convDen x (n + 1) +
        (p : ℤ) ^ iterDigitA p (n + 1) x * convDen x n := rfl
section
variable (p)
/-- The $n$-th rational convergent $p_n(x) / q_n(x) \in \mathbb{Q}$ of the $p$-adic Schneider
continued-fraction expansion of `x`. -/
noncomputable def convergent (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (n : ℕ) : ℚ :=
  (convNum x n : ℚ) / (convDen x n : ℚ)
/-- Definitional unfolding of `convergent p x n`. -/
lemma convergent_def (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (n : ℕ) :
    convergent p x n = (convNum x n : ℚ) / (convDen x n : ℚ) := rfl
/-- Base value `convergent p x 0 = 0`. -/
@[simp, grind =]
theorem convergent_zero (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : convergent p x 0 = 0 := by
  simp [convergent_def]
/-- First rational convergent `convergent p x 1 = (p : ℚ) ^ digitA x / (digitB x : ℚ)`. -/
@[simp, grind =]
theorem convergent_one (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    convergent p x 1 = (p : ℚ) ^ digitA x / (digitB x : ℚ) := by
  simp [convergent_def]
/-- Step formula for `convergent p x (n + 2)` in terms of `convNum` and `convDen`. -/
@[grind =]
theorem convergent_add_two (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (n : ℕ) :
    convergent p x (n + 2) =
      (((iterDigitB p (n + 1) x : ℤ) * convNum x (n + 1) +
          (p : ℤ) ^ iterDigitA p (n + 1) x * convNum x n : ℤ) : ℚ) /
        (((iterDigitB p (n + 1) x : ℤ) * convDen x (n + 1) +
            (p : ℤ) ^ iterDigitA p (n + 1) x * convDen x n : ℤ) : ℚ) := by
  rw [convergent_def, convNum_add_two, convDen_add_two]
end
/-- Shift relation expressing `convNum x (m + 1)` and `convDen x (m + 1)` via `schneiderMap p x`. -/
private lemma convNum_and_convDen_succ_eq (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    ∀ m : ℕ,
      (convNum x (m + 1) = (p : ℤ) ^ digitA x * convDen (schneiderMap p x) m ∧
        convDen x (m + 1) =
          (digitB x : ℤ) * convDen (schneiderMap p x) m + convNum (schneiderMap p x) m) ∧
      (convNum x (m + 2) = (p : ℤ) ^ digitA x * convDen (schneiderMap p x) (m + 1) ∧
        convDen x (m + 2) =
          (digitB x : ℤ) * convDen (schneiderMap p x) (m + 1) +
            convNum (schneiderMap p x) (m + 1))
  | 0 => by
    simp only [Nat.zero_add, convNum_add_two, convDen_add_two, convNum_one, convNum_zero,
      convDen_one, convDen_zero, iterDigitB_succ, iterDigitB_zero, iterDigitA_succ,
      iterDigitA_zero]
    exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
  | m + 1 => by
    obtain ⟨⟨hn1, hd1⟩, ⟨hn2, hd2⟩⟩ := convNum_and_convDen_succ_eq x m
    refine ⟨⟨hn2, hd2⟩, ?_⟩
    rw [convNum_add_two x (m + 1), convDen_add_two x (m + 1),
      convNum_add_two (schneiderMap p x) m, convDen_add_two (schneiderMap p x) m,
      iterDigitB_succ p (m + 1) x, iterDigitA_succ p (m + 1) x, hn1, hd1, hn2, hd2]
    exact ⟨by ring, by ring⟩
/-- First-step shift identity `p_{m+1}(x) = p^{a_1(x)} q_m(T_p x)`. -/
theorem convNum_succ_eq (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (m : ℕ) :
    convNum x (m + 1) = (p : ℤ) ^ digitA x * convDen (schneiderMap p x) m :=
  (convNum_and_convDen_succ_eq x m).1.1
/-- First-step shift identity `q_{m+1}(x) = b_1(x) q_m(T_p x) + p_m(T_p x)`. -/
theorem convDen_succ_eq (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (m : ℕ) :
    convDen x (m + 1) =
      (digitB x : ℤ) * convDen (schneiderMap p x) m + convNum (schneiderMap p x) m :=
  (convNum_and_convDen_succ_eq x m).1.2
/-- For every `x ∈ (finiteExpansionSet p)ᶜ` and `n : ℕ`, the prime `p` does not divide the
convergent denominator `convDen x n`. -/
theorem not_dvd_convDen {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) : ∀ n : ℕ, ¬ ((p : ℤ) ∣ convDen x n)
  | 0 => by
    rw [convDen_zero]; exact (Nat.prime_iff_prime_int.mp hp.out).not_dvd_one
  | 1 => by
    rw [convDen_one, Int.natCast_dvd_natCast]
    have hx0 : x ≠ 0 := ne_zero_of_mem_compl_finiteExpansionSet hx
    intro hdvd
    exact (Nat.le_of_dvd (one_le_digitB_of_ne_zero hx0) hdvd).not_gt (digitB_lt_p x)
  | n + 2 => by
    have ih := not_dvd_convDen hx (n + 1)
    rw [convDen_add_two]
    have hne : (schneiderMap p)^[n + 1] x ≠ 0 := mem_compl_finiteExpansionSet_iff.mp hx (n + 1)
    have ha : 1 ≤ iterDigitA p (n + 1) x := by
      rw [iterDigitA_def]; exact one_le_digitA_of_ne_zero hne
    have hb1 : 1 ≤ iterDigitB p (n + 1) x := by
      rw [iterDigitB_def]; exact one_le_digitB_of_ne_zero hne
    have hbp : iterDigitB p (n + 1) x < p := by
      rw [iterDigitB_def]; exact digitB_lt_p _
    have hp_pow : (p : ℤ) ∣ (p : ℤ) ^ iterDigitA p (n + 1) x * convDen x n :=
      (dvd_pow_self (p : ℤ) (by omega)).mul_right _
    intro hdvd
    have hmul : (p : ℤ) ∣ (iterDigitB p (n + 1) x : ℤ) * convDen x (n + 1) :=
      (dvd_add_left hp_pow).mp hdvd
    rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd hmul with hpb | hpq
    · rw [Int.natCast_dvd_natCast] at hpb
      exact (Nat.le_of_dvd hb1 hpb).not_gt hbp
    · exact ih hpq
/-- For `x ∈ (finiteExpansionSet p)ᶜ`, every convergent denominator `convDen x n` has $p$-adic norm
`1` in `ℤ_[p]`. -/
theorem norm_padicInt_convDen_eq_one {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (n : ℕ) : ‖(convDen x n : ℤ_[p])‖ = 1 :=
  PadicInt.isUnit_iff.mp (PadicInt.isUnit_intCast_iff.mpr (not_dvd_convDen hx n))
/-- For `x ∈ (finiteExpansionSet p)ᶜ`, every convergent denominator `convDen x n` has $p$-adic norm
`1` in `ℚ_[p]`. -/
theorem norm_padic_convDen_eq_one {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (n : ℕ) : ‖(convDen x n : ℚ_[p])‖ = 1 := by
  rw [← PadicInt.coe_intCast, PadicInt.norm_coe]; exact norm_padicInt_convDen_eq_one hx n
/-- For `x ∈ (finiteExpansionSet p)ᶜ`, every convergent denominator `convDen x n` is nonzero. -/
theorem convDen_ne_zero {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (n : ℕ) : convDen x n ≠ 0 :=
  fun h0 ↦ not_dvd_convDen hx n (h0 ▸ dvd_zero (p : ℤ))
/-- Exact Euler--Wallis determinant identity
$p_{n+1}(x) q_n(x) - p_n(x) q_{n+1}(x) = (-1)^n p^{\sum_{k=0}^n a_{k+1}(x)}$. -/
theorem convNum_mul_convDen_sub (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (n : ℕ) :
    convNum x (n + 1) * convDen x n - convNum x n * convDen x (n + 1) =
      (-1) ^ n * (p : ℤ) ^ (∑ k ∈ Finset.range (n + 1), iterDigitA p k x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep :
        convNum x (n + 2) * convDen x (n + 1) - convNum x (n + 1) * convDen x (n + 2) =
          -(p : ℤ) ^ iterDigitA p (n + 1) x *
            (convNum x (n + 1) * convDen x n - convNum x n * convDen x (n + 1)) := by
      rw [convNum_add_two, convDen_add_two]; ring
    rw [hstep, ih, Finset.sum_range_succ _ (n + 1), pow_add, pow_succ]; ring
/-- For `x ∈ (finiteExpansionSet p)ᶜ`, the convergent numerator `convNum x n` and denominator
`convDen x n` are coprime integers for every `n : ℕ`. -/
theorem isCoprime_convNum_convDen {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (n : ℕ) : IsCoprime (convNum x n) (convDen x n) := by
  have hcop_p : IsCoprime (p : ℤ) (convDen x n) :=
    (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr (not_dvd_convDen hx n)
  let S : ℕ := ∑ k ∈ Finset.range (n + 1), iterDigitA p k x
  have hcop_pow : IsCoprime ((p : ℤ) ^ S) (convDen x n) := hcop_p.pow_left
  obtain ⟨u, v, huv⟩ := hcop_pow
  have hdet : convNum x (n + 1) * convDen x n - convNum x n * convDen x (n + 1) =
      (-1) ^ n * (p : ℤ) ^ S := convNum_mul_convDen_sub x n
  have hsign : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by rw [← mul_pow]; norm_num
  refine ⟨-u * (-1) ^ n * convDen x (n + 1), u * (-1) ^ n * convNum x (n + 1) + v, ?_⟩
  calc
    (-u * (-1) ^ n * convDen x (n + 1)) * convNum x n +
        (u * (-1) ^ n * convNum x (n + 1) + v) * convDen x n
      = u * (-1) ^ n *
          (convNum x (n + 1) * convDen x n - convNum x n * convDen x (n + 1)) +
        v * convDen x n := by ring
    _ = u * (-1) ^ n * ((-1) ^ n * (p : ℤ) ^ S) + v * convDen x n := by rw [hdet]
    _ = u * (((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n)) * (p : ℤ) ^ S + v * convDen x n := by ring
    _ = u * (p : ℤ) ^ S + v * convDen x n := by rw [hsign, mul_one]
    _ = 1 := huv
section
variable (p)
/-- The length-$n$ symbolic prefix word $((a_1(x), b_1(x)), \dots, (a_n(x), b_n(x)))$ of an
infinite-expansion point `x ∈ (finiteExpansionSet p)ᶜ`. -/
noncomputable def orbitWord (x : ↥(IsLocalRing.maximalIdeal ℤ_[p]))
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (n : ℕ) : List (SchneiderSymbol p) :=
  List.ofFn fun i : Fin n ↦ codingSymm p ⟨x, hx⟩ i.1
/-- Definitional unfolding of `orbitWord p x hx n`. -/
lemma orbitWord_def (x : ↥(IsLocalRing.maximalIdeal ℤ_[p]))
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (n : ℕ) :
    orbitWord p x hx n = List.ofFn fun i : Fin n ↦ codingSymm p ⟨x, hx⟩ i.1 := rfl
end
/-- `orbitWord p x hx n` has length `n`. -/
@[simp, grind =]
theorem length_orbitWord {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (n : ℕ) : (orbitWord p x hx n).length = n := by
  rw [orbitWord_def, List.length_ofFn]
/-- Empty prefix word `orbitWord p x hx 0 = []`. -/
@[simp, grind =]
theorem orbitWord_zero {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) : orbitWord p x hx 0 = [] := by
  rw [orbitWord_def, List.ofFn_zero]
private lemma codingSymm_fst_eq {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (k : ℕ) :
    ((codingSymm p ⟨x, hx⟩ k).1 : ℕ) = iterDigitA p k x :=
  codingHomeomorph_symm_apply_fst ⟨x, hx⟩ k
private lemma codingSymm_snd_eq {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (k : ℕ) :
    ((codingSymm p ⟨x, hx⟩ k).2 : ℕ) = iterDigitB p k x :=
  codingHomeomorph_symm_apply_snd ⟨x, hx⟩ k
private lemma codingSymm_succ_eq {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (k : ℕ) :
    codingSymm p ⟨x, hx⟩ (k + 1) =
      codingSymm p ⟨schneiderMap p x, schneiderMap_mem_compl_finiteExpansionSet hx⟩ k :=
  Prod.ext
    (Subtype.ext (by rw [codingSymm_fst_eq, codingSymm_fst_eq, iterDigitA_succ]))
    (Subtype.ext (by rw [codingSymm_snd_eq, codingSymm_snd_eq, iterDigitB_succ]))
/-- Recursive head-tail decomposition of `orbitWord p x hx (n + 1)`. -/
theorem orbitWord_succ {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (n : ℕ) :
    orbitWord p x hx (n + 1) =
      codingSymm p ⟨x, hx⟩ 0 ::
        orbitWord p (schneiderMap p x) (schneiderMap_mem_compl_finiteExpansionSet hx) n := by
  rw [orbitWord_def, orbitWord_def, List.ofFn_succ]
  exact congrArg (_ :: ·) (congrArg List.ofFn (funext fun i ↦ codingSymm_succ_eq hx i.1))
/-- Valuation-digit sum along `orbitWord p x hx n`. -/
@[simp, grind =]
theorem wordSumA_orbitWord {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (n : ℕ) :
    wordSumA (orbitWord p x hx n) = ∑ k ∈ Finset.range n, iterDigitA p k x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [orbitWord_succ, wordSumA_cons, ih (schneiderMap_mem_compl_finiteExpansionSet hx),
      Finset.sum_range_succ', codingSymm_fst_eq, iterDigitA_zero]
    simp only [iterDigitA_succ, add_comm]
/-- For `x ∈ (finiteExpansionSet p)ᶜ`, `n ≥ 1`, and any `z ∈ pℤ_p`, the Möbius denominator
`convDen x n + z * convDen x (n - 1)` has $p$-adic norm `1` in `ℚ_[p]`. -/
theorem norm_padic_convDen_add_mul_eq_one {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) {n : ℕ} (_hn : 1 ≤ n)
    (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    ‖(convDen x n : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convDen x (n - 1) : ℚ_[p])‖ = 1 := by
  have hqm : ‖(convDen x (n - 1) : ℚ_[p])‖ = 1 := norm_padic_convDen_eq_one hx (n - 1)
  have hz_lt : ‖((z : ℤ_[p]) : ℚ_[p])‖ < 1 := by
    rw [PadicInt.norm_coe]; exact mem_maximalIdeal_iff_norm_lt_one.mp z.2
  have hprod_lt : ‖((z : ℤ_[p]) : ℚ_[p]) * (convDen x (n - 1) : ℚ_[p])‖ < 1 := by
    rw [norm_mul, hqm, mul_one]; exact hz_lt
  have h1 : ‖(convDen x n : ℤ_[p]) + (z : ℤ_[p]) * (convDen x (n - 1) : ℤ_[p])‖ = 1 := by
    have ha : ‖(convDen x n : ℤ_[p])‖ = 1 := norm_padicInt_convDen_eq_one hx n
    have hb : ‖(z : ℤ_[p]) * (convDen x (n - 1) : ℤ_[p])‖ < 1 := by
      rwa [← PadicInt.norm_coe, PadicInt.coe_mul, PadicInt.coe_intCast]
    rw [PadicInt.norm_add_eq_max_of_ne (by linarith), ha, max_eq_left hb.le]
  rw [← PadicInt.coe_intCast, ← PadicInt.coe_intCast (convDen x (n - 1)), ← PadicInt.coe_mul,
    ← PadicInt.coe_add, PadicInt.norm_coe]
  exact h1
private lemma coe_padic_wordBranch_orbitWord_succ {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (m : ℕ) (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    ((wordBranch (orbitWord p x hx (m + 1)) z : ℤ_[p]) : ℚ_[p]) =
      ((convNum x (m + 1) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convNum x m : ℚ_[p])) /
        ((convDen x (m + 1) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convDen x m : ℚ_[p])) := by
  induction m generalizing x z with
  | zero =>
    rw [orbitWord_succ, orbitWord_zero, wordBranch_cons, wordBranch_nil, coe_padic_invBranch,
      codingSymm_fst_eq, codingSymm_snd_eq, iterDigitA_zero, iterDigitB_zero, convNum_one,
      convNum_zero, convDen_one, convDen_zero]
    push_cast; simp
  | succ m ih =>
    let hx' := schneiderMap_mem_compl_finiteExpansionSet hx
    let y := schneiderMap p x
    let w := wordBranch (orbitWord p y hx' (m + 1)) z
    have hw : ((w : ℤ_[p]) : ℚ_[p]) =
        ((convNum y (m + 1) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convNum y m : ℚ_[p])) /
          ((convDen y (m + 1) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convDen y m : ℚ_[p])) :=
      ih hx' z
    rw [orbitWord_succ, wordBranch_cons]
    change ((invBranch (codingSymm p ⟨x, hx⟩ 0) w : ℤ_[p]) : ℚ_[p]) = _
    rw [coe_padic_invBranch, codingSymm_fst_eq, codingSymm_snd_eq, iterDigitA_zero,
      iterDigitB_zero]
    have hDy_ne :
        ((convDen y (m + 1) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convDen y m : ℚ_[p])) ≠ 0 := by
      intro h0
      have h1 := norm_padic_convDen_add_mul_eq_one (n := m + 1) hx' (by omega) z
      rw [Nat.add_sub_cancel] at h1; dsimp only [y] at h0; rw [h0, norm_zero] at h1; norm_num at h1
    have hDx_ne :
        ((convDen x (m + 2) : ℚ_[p]) +
          ((z : ℤ_[p]) : ℚ_[p]) * (convDen x (m + 1) : ℚ_[p])) ≠ 0 := by
      intro h0
      have h1 := norm_padic_convDen_add_mul_eq_one (n := m + 2) hx (by omega) z
      rw [show m + 2 - 1 = m + 1 from rfl, h0, norm_zero] at h1; norm_num at h1
    have hbw_ne : ((digitB x : ℚ_[p]) + ((w : ℤ_[p]) : ℚ_[p])) ≠ 0 := by
      intro h0
      have h1 := norm_symbol_add_eq_one (codingSymm p ⟨x, hx⟩ 0) w
      rw [codingSymm_snd_eq, iterDigitB_zero, h0, norm_zero] at h1; norm_num at h1
    have hN1 : (convNum x (m + 2) : ℚ_[p]) =
        (p : ℚ_[p]) ^ digitA x * (convDen y (m + 1) : ℚ_[p]) := by
      exact_mod_cast convNum_succ_eq x (m + 1)
    have hN0 : (convNum x (m + 1) : ℚ_[p]) =
        (p : ℚ_[p]) ^ digitA x * (convDen y m : ℚ_[p]) := by
      exact_mod_cast convNum_succ_eq x m
    have hD1 : (convDen x (m + 2) : ℚ_[p]) =
        (digitB x : ℚ_[p]) * (convDen y (m + 1) : ℚ_[p]) + (convNum y (m + 1) : ℚ_[p]) := by
      exact_mod_cast convDen_succ_eq x (m + 1)
    have hD0 : (convDen x (m + 1) : ℚ_[p]) =
        (digitB x : ℚ_[p]) * (convDen y m : ℚ_[p]) + (convNum y m : ℚ_[p]) := by
      exact_mod_cast convDen_succ_eq x m
    rw [div_eq_div_iff hbw_ne hDx_ne, hw]
    have hclear :
        ((digitB x : ℚ_[p]) +
            ((convNum y (m + 1) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convNum y m : ℚ_[p])) /
              ((convDen y (m + 1) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convDen y m : ℚ_[p]))) *
          ((convDen y (m + 1) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convDen y m : ℚ_[p])) =
        (convDen x (m + 2) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convDen x (m + 1) : ℚ_[p]) := by
      rw [add_mul, div_mul_cancel₀ _ hDy_ne, hD1, hD0]; ring
    apply mul_right_cancel₀ hDy_ne
    calc
      (p : ℚ_[p]) ^ digitA x *
          ((convDen x (m + 2) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convDen x (m + 1) : ℚ_[p])) *
          ((convDen y (m + 1) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convDen y m : ℚ_[p]))
        = ((convNum x (m + 2) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convNum x (m + 1) : ℚ_[p])) *
            ((convDen x (m + 2) : ℚ_[p]) +
              ((z : ℤ_[p]) : ℚ_[p]) * (convDen x (m + 1) : ℚ_[p])) := by
          rw [hN1, hN0]; ring
      _ = ((convNum x (m + 2) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convNum x (m + 1) : ℚ_[p])) *
            (((digitB x : ℚ_[p]) +
                ((convNum y (m + 1) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convNum y m : ℚ_[p])) /
                  ((convDen y (m + 1) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convDen y m : ℚ_[p]))) *
              ((convDen y (m + 1) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convDen y m : ℚ_[p]))) := by
          rw [hclear]
      _ = ((convNum x (m + 2) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convNum x (m + 1) : ℚ_[p])) *
            ((digitB x : ℚ_[p]) +
              ((convNum y (m + 1) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convNum y m : ℚ_[p])) /
                ((convDen y (m + 1) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convDen y m : ℚ_[p]))) *
            ((convDen y (m + 1) : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convDen y m : ℚ_[p])) := by
          ring
/-- **Möbius branch identity** along `orbitWord`: for `x ∈ (finiteExpansionSet p)ᶜ`, `n ≥ 1`, and
`z : ↥(IsLocalRing.maximalIdeal ℤ_[p])`, `wordBranch (orbitWord p x hx n) z` equals
`(p_n(x) + z p_{n-1}(x)) / (q_n(x) + z q_{n-1}(x))` in `ℚ_[p]`. -/
theorem coe_padic_wordBranch_orbitWord {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) {n : ℕ} (hn : 1 ≤ n)
    (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    ((wordBranch (orbitWord p x hx n) z : ℤ_[p]) : ℚ_[p]) =
      ((convNum x n : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convNum x (n - 1) : ℚ_[p])) /
        ((convDen x n : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]) * (convDen x (n - 1) : ℚ_[p])) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm 1 m] using coe_padic_wordBranch_orbitWord_succ hx m z
/-- For `x ∈ (finiteExpansionSet p)ᶜ` and `1 ≤ n`, the rational convergent `convergent p x n`
coincides in `ℚ_[p]` with the finite continued-fraction truncation
`wordBranch (orbitWord p x hx n) 0`. -/
theorem coe_padic_convergent_eq_wordBranch {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) {n : ℕ} (hn : 1 ≤ n) :
    (convergent p x n : ℚ_[p]) = ((wordBranch (orbitWord p x hx n) 0 : ℤ_[p]) : ℚ_[p]) := by
  rw [coe_padic_wordBranch_orbitWord hx hn 0, convergent_def]; simp
/-- For every `x ∈ (finiteExpansionSet p)ᶜ` and `n : ℕ`, applying the composite inverse branch
along `orbitWord p x hx n` to `(schneiderMap p)^[n] x` recovers `x`. -/
@[simp, grind =]
theorem wordBranch_orbitWord_iterate {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (n : ℕ) :
    wordBranch (orbitWord p x hx n) ((schneiderMap p)^[n] x) = x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [orbitWord_succ, wordBranch_cons, Function.iterate_succ_apply,
      ih (schneiderMap_mem_compl_finiteExpansionSet hx)]
    exact invBranch_schneiderMap (ne_zero_of_mem_compl_finiteExpansionSet hx)
      (by rw [codingSymm_fst_eq, iterDigitA_zero]) (by rw [codingSymm_snd_eq, iterDigitB_zero])
/-- Continued-fraction tail identity in convergent form: for `x ∈ (finiteExpansionSet p)ᶜ` and
`1 ≤ n`, `x = (p_n(x) + T_p^n(x) p_{n-1}(x)) / (q_n(x) + T_p^n(x) q_{n-1}(x))` in `ℚ_[p]`. -/
theorem coe_padic_eq_convNum_convDen_iterate {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) {n : ℕ} (hn : 1 ≤ n) :
    ((x : ℤ_[p]) : ℚ_[p]) =
      ((convNum x n : ℚ_[p]) +
          (((schneiderMap p)^[n] x : ℤ_[p]) : ℚ_[p]) * (convNum x (n - 1) : ℚ_[p])) /
        ((convDen x n : ℚ_[p]) +
          (((schneiderMap p)^[n] x : ℤ_[p]) : ℚ_[p]) * (convDen x (n - 1) : ℚ_[p])) := by
  conv_lhs => rw [← wordBranch_orbitWord_iterate hx n]
  exact coe_padic_wordBranch_orbitWord hx hn ((schneiderMap p)^[n] x)
/-- **Exact $p$-adic approximation error**: for `x ∈ (finiteExpansionSet p)ᶜ` and `1 ≤ n`,
`‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x n : ℚ_[p])‖ = p ^ (-(a_1(x) + ⋯ + a_{n+1}(x)))`. -/
theorem norm_sub_convergent {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) {n : ℕ} (hn : 1 ≤ n) :
    ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x n : ℚ_[p])‖ =
      (p : ℝ) ^ (-((∑ k ∈ Finset.range (n + 1), iterDigitA p k x : ℕ) : ℤ)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  rw [coe_padic_convergent_eq_wordBranch hx hn, ← PadicInt.coe_sub, PadicInt.norm_coe]
  change dist x (wordBranch (orbitWord p x hx n) 0) = _
  have hdist_eq : dist x (wordBranch (orbitWord p x hx n) 0) =
      dist (wordBranch (orbitWord p x hx n) ((schneiderMap p)^[n] x))
        (wordBranch (orbitWord p x hx n) 0) :=
    congrArg (dist · (wordBranch (orbitWord p x hx n) 0)) (wordBranch_orbitWord_iterate hx n).symm
  rw [hdist_eq, dist_wordBranch, wordSumA_orbitWord]
  have hdist : dist ((schneiderMap p)^[n] x) 0 = (p : ℝ) ^ (-(iterDigitA p n x : ℤ)) := by
    change ‖((schneiderMap p)^[n] x : ℤ_[p]) - (0 : ℤ_[p])‖ = _
    rw [sub_zero, norm_coe_eq_zpow_neg_digitA (mem_compl_finiteExpansionSet_iff.mp hx n),
      ← iterDigitA_def]
  rw [hdist, ← zpow_add₀ hp0.ne', Finset.sum_range_succ]; congr 1; omega
/-- For `x ∈ (finiteExpansionSet p)ᶜ` and `1 ≤ n`, the $p$-adic approximation error
`‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x n : ℚ_[p])‖` is strictly positive. -/
theorem norm_sub_convergent_pos {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) {n : ℕ} (hn : 1 ≤ n) :
    0 < ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x n : ℚ_[p])‖ := by
  rw [norm_sub_convergent hx hn]; exact zpow_pos (Nat.cast_pos.mpr hp.out.pos) _
/-- For `x ∈ (finiteExpansionSet p)ᶜ` and `1 ≤ n`, the $p$-adic approximation error
`‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x n : ℚ_[p])‖` is nonzero. -/
theorem norm_sub_convergent_ne_zero {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) {n : ℕ} (hn : 1 ≤ n) :
    ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x n : ℚ_[p])‖ ≠ 0 :=
  (norm_sub_convergent_pos hx hn).ne'
/-- Exact logarithmic approximation error formula for `x ∈ (finiteExpansionSet p)ᶜ` and `1 ≤ n`. -/
theorem neg_log_norm_sub_convergent {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) {n : ℕ} (hn : 1 ≤ n) :
    -Real.log ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x n : ℚ_[p])‖ =
      (∑ k ∈ Finset.range (n + 1), (iterDigitA p k x : ℝ)) * Real.log p := by
  rw [norm_sub_convergent hx hn, Real.log_zpow]; push_cast; ring
/-- For every `x ∈ (finiteExpansionSet p)ᶜ`, the sequence of rational convergents `convergent p x n`
converges to `x` in the $p$-adic topology of `ℚ_[p]`. -/
theorem tendsto_convergent {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) :
    Tendsto (fun n : ℕ ↦ (convergent p x n : ℚ_[p])) atTop (𝓝 ((x : ℤ_[p]) : ℚ_[p])) := by
  have hcoe : Continuous fun y : ↥(IsLocalRing.maximalIdeal ℤ_[p]) ↦ ((y : ℤ_[p]) : ℚ_[p]) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hx_eq : codingMap p ((codingHomeomorph p).symm ⟨x, hx⟩) = x :=
    congrArg Subtype.val ((codingHomeomorph p).apply_symm_apply ⟨x, hx⟩)
  have hbr : Tendsto
      (fun n : ℕ ↦ ((wordBranch (orbitWord p x hx n) 0 : ℤ_[p]) : ℚ_[p]))
      atTop (𝓝 ((x : ℤ_[p]) : ℚ_[p])) := by
    have ht := (hcoe.tendsto _).comp
      (tendsto_wordBranch_codingMap ((codingHomeomorph p).symm ⟨x, hx⟩))
    rwa [hx_eq] at ht
  exact hbr.congr' ((eventually_ge_atTop 1).mono fun n hn ↦
    (coe_padic_convergent_eq_wordBranch hx hn).symm)

end Convergents

/-! ### Potentials $\psi_2$ and $\varphi$, Lemma 5.1, Proposition 5.2, and $\lambda_p$ -/

section ApproximationPotentialsAndSpectra
variable {p : ℕ} [hp : Fact p.Prime]
section
variable (p)
/-- Auxiliary Diophantine potential
$\psi_2(x) = p^{-a_1(x)} \|x - p^{a_1(x)} / b_1(x)\|_p^{-1}$. -/
noncomputable def psiTwo (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : ℝ :=
  (p : ℝ) ^ (-(digitA x : ℤ)) *
    ‖((x : ℤ_[p]) : ℚ_[p]) - (p : ℚ_[p]) ^ digitA x / (digitB x : ℚ_[p])‖⁻¹
/-- Definitional unfolding of `psiTwo p x`. -/
lemma psiTwo_def (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    psiTwo p x =
      (p : ℝ) ^ (-(digitA x : ℤ)) *
        ‖((x : ℤ_[p]) : ℚ_[p]) - (p : ℚ_[p]) ^ digitA x / (digitB x : ℚ_[p])‖⁻¹ := rfl
/-- Approximation potential $\varphi(x) = p^{a_2(x)} \psi_2(T_p(x)) / \psi_2(x)$. -/
noncomputable def approxPotential (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : ℝ :=
  (p : ℝ) ^ iterDigitA p 1 x * psiTwo p (schneiderMap p x) / psiTwo p x
/-- Definitional unfolding of `approxPotential p x`. -/
lemma approxPotential_def (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    approxPotential p x =
      (p : ℝ) ^ iterDigitA p 1 x * psiTwo p (schneiderMap p x) / psiTwo p x := rfl
end
/-- On `(finiteExpansionSet p)ᶜ`, `psiTwo p x = (p : ℝ) ^ iterDigitA p 1 x`. -/
theorem psiTwo_eq_pow_iterDigitA_one {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) : psiTwo p x = (p : ℝ) ^ iterDigitA p 1 x := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hconv1 : (convergent p x 1 : ℚ_[p]) = (p : ℚ_[p]) ^ digitA x / (digitB x : ℚ_[p]) := by
    rw [convergent_one]; push_cast; rfl
  have hnorm :
      ‖((x : ℤ_[p]) : ℚ_[p]) - (p : ℚ_[p]) ^ digitA x / (digitB x : ℚ_[p])‖ =
        (p : ℝ) ^ (-((digitA x + iterDigitA p 1 x : ℕ) : ℤ)) := by
    rw [← hconv1, norm_sub_convergent hx le_rfl, Finset.sum_range_succ, Finset.sum_range_one,
      iterDigitA_zero]
  rw [psiTwo_def, hnorm, ← zpow_neg, ← zpow_add₀ hp0.ne']
  have hexp : -(digitA x : ℤ) + - -((digitA x + iterDigitA p 1 x : ℕ) : ℤ) =
      (iterDigitA p 1 x : ℤ) := by omega
  rw [hexp, zpow_natCast]
/-- On `(finiteExpansionSet p)ᶜ`, `psiTwo p x` is strictly positive. -/
theorem psiTwo_pos {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) : 0 < psiTwo p x := by
  rw [psiTwo_eq_pow_iterDigitA_one hx]; exact pow_pos (Nat.cast_pos.mpr hp.out.pos) _
/-- On `(finiteExpansionSet p)ᶜ`, `approxPotential p x = (p : ℝ) ^ iterDigitA p 2 x`. -/
theorem approxPotential_eq_pow_iterDigitA_two {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) :
    approxPotential p x = (p : ℝ) ^ iterDigitA p 2 x := by
  rw [approxPotential_def, psiTwo_eq_pow_iterDigitA_one hx,
    psiTwo_eq_pow_iterDigitA_one (schneiderMap_mem_compl_finiteExpansionSet hx),
    ← iterDigitA_succ p 1 x]
  exact mul_div_cancel_left₀ _ (pow_pos (Nat.cast_pos.mpr hp.out.pos) _).ne'
/-- On `(finiteExpansionSet p)ᶜ`, `approxPotential p x` coincides with
`geomPotential p ((schneiderMap p)^[2] x)`. -/
theorem approxPotential_eq_geomPotential_iterate_two {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) :
    approxPotential p x = geomPotential p ((schneiderMap p)^[2] x) := by
  rw [approxPotential_eq_pow_iterDigitA_two hx, geomPotential_def, iterDigitA_def]
/-- On `(finiteExpansionSet p)ᶜ`, `approxPotential p x` is strictly positive. -/
theorem approxPotential_pos {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) : 0 < approxPotential p x := by
  rw [approxPotential_eq_pow_iterDigitA_two hx]; exact pow_pos (Nat.cast_pos.mpr hp.out.pos) _
/-- Error-ratio representation of `approxPotential`: for `x ∈ (finiteExpansionSet p)ᶜ`,
`approxPotential p x = ‖x - convergent p x 2‖⁻¹ / ‖x - convergent p x 1‖⁻¹`. -/
theorem approxPotential_eq_inv_norm_sub_div {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) :
    approxPotential p x =
      ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x 2 : ℚ_[p])‖⁻¹ /
        ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x 1 : ℚ_[p])‖⁻¹ := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  rw [approxPotential_eq_pow_iterDigitA_two hx, norm_sub_convergent hx (by omega),
    norm_sub_convergent hx le_rfl, ← zpow_neg, ← zpow_neg, neg_neg, neg_neg, zpow_natCast,
    zpow_natCast, Finset.sum_range_succ _ 2, pow_add]
  exact (mul_div_cancel_left₀ _ (pow_pos hp0 _).ne').symm
/-- Logarithmic evaluation `Real.log (approxPotential p x) = (iterDigitA p 2 x : ℝ) * Real.log p`
for `x ∈ (finiteExpansionSet p)ᶜ`. -/
theorem log_approxPotential {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) :
    Real.log (approxPotential p x) = (iterDigitA p 2 x : ℝ) * Real.log p := by
  rw [approxPotential_eq_pow_iterDigitA_two hx, Real.log_pow]
/-- Valuation form `Real.log (approxPotential p x) = v_p(T_p^2 x) * Real.log p` for
`x ∈ (finiteExpansionSet p)ᶜ`. -/
theorem log_approxPotential_eq_valuation {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) :
    Real.log (approxPotential p x) =
      (((schneiderMap p)^[2] x : ℤ_[p]).valuation : ℝ) * Real.log p := by
  rw [log_approxPotential hx, iterDigitA_def, digitA_def]
/-- Pointwise valuation and digit evaluation of `Real.log (approxPotential p x)` for
`x ∈ (finiteExpansionSet p)ᶜ`: `Real.log (approxPotential p x) = v_p(T_p^2 x) * Real.log p =
a_3(x) * Real.log p`. -/
theorem log_approxPotential_eq {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) :
    Real.log (approxPotential p x) =
        (((schneiderMap p)^[2] x : ℤ_[p]).valuation : ℝ) * Real.log p ∧
      Real.log (approxPotential p x) = (iterDigitA p 2 x : ℝ) * Real.log p :=
  ⟨log_approxPotential_eq_valuation hx, log_approxPotential hx⟩
/-- Cylinder constancy of `Real.log (approxPotential p ·)`: for every word
`w : List (SchneiderSymbol p)` of length `3`, `Real.log (approxPotential p ·)` is constant on
`wordCylinder w \ finiteExpansionSet p`. -/
theorem log_approxPotential_eq_on_wordCylinder_three {w : List (SchneiderSymbol p)}
    (hw : w.length = 3) {x y : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ wordCylinder w \ finiteExpansionSet p)
    (hy : y ∈ wordCylinder w \ finiteExpansionSet p) :
    Real.log (approxPotential p x) = Real.log (approxPotential p y) := by
  have hxF : x ∈ (finiteExpansionSet p)ᶜ := hx.2
  have hyF : y ∈ (finiteExpansionSet p)ᶜ := hy.2
  let idx : Fin w.length := ⟨2, by omega⟩
  have hxw := Set.mem_iInter.mp (wordCylinder_eq_iInter w ▸ hx.1) idx
  have hyw := Set.mem_iInter.mp (wordCylinder_eq_iInter w ▸ hy.1) idx
  have ha : iterDigitA p 2 x = iterDigitA p 2 y := by
    rw [iterDigitA_def, iterDigitA_def, hxw.2.1, hyw.2.1]
  rw [log_approxPotential hxF, log_approxPotential hyF, ha]
/-- Topological local constancy of `x ↦ Real.log (approxPotential p x.1)` on
`↥((finiteExpansionSet p)ᶜ)`. -/
theorem isLocallyConstant_log_approxPotential :
    IsLocallyConstant fun x : ↥((finiteExpansionSet p)ᶜ) ↦ Real.log (approxPotential p x.1) := by
  intro s
  have hcont : Continuous fun x : ↥((finiteExpansionSet p)ᶜ) ↦ (codingHomeomorph p).symm x 2 :=
    (continuous_apply 2).comp (codingHomeomorph p).symm.continuous
  have hpre :
      (fun x : ↥((finiteExpansionSet p)ᶜ) ↦ Real.log (approxPotential p x.1)) ⁻¹' s =
        (fun x : ↥((finiteExpansionSet p)ᶜ) ↦ (codingHomeomorph p).symm x 2) ⁻¹'
          ((fun u : SchneiderSymbol p ↦ (u.1.1 : ℝ) * Real.log p) ⁻¹' s) := by
    ext x; simp only [Set.mem_preimage]
    rw [codingHomeomorph_symm_apply_fst, ← log_approxPotential x.2]
  rw [hpre]; exact (isOpen_discrete _).preimage hcont
/-- Telescoping Birkhoff sum identity: for `x ∈ (finiteExpansionSet p)ᶜ` and `n : ℕ`, the $n$-th
Birkhoff sum of $\log \varphi$ equals
`-\log ‖x - convergent p x (n + 1)‖ + \log ‖x - convergent p x 1‖`. -/
theorem birkhoffSum_log_approxPotential {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (n : ℕ) :
    birkhoffSum (schneiderMap p) (fun y ↦ Real.log (approxPotential p y)) n x =
      -Real.log ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x (n + 1) : ℚ_[p])‖ +
        Real.log ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x 1 : ℚ_[p])‖ := by
  have hsum :
      birkhoffSum (schneiderMap p) (fun y ↦ Real.log (approxPotential p y)) n x =
        (∑ k ∈ Finset.range n, (iterDigitA p (2 + k) x : ℝ)) * Real.log p := by
    rw [birkhoffSum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [log_approxPotential (iterate_mem_compl_finiteExpansionSet hx k), ← iterDigitA_add]
  have h1 := neg_log_norm_sub_convergent hx (Nat.le_add_left 1 n)
  have h0 : Real.log ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x 1 : ℚ_[p])‖ =
      -((∑ k ∈ Finset.range 2, (iterDigitA p k x : ℝ)) * Real.log p) := by
    linarith [neg_log_norm_sub_convergent hx (le_rfl : 1 ≤ 1)]
  rw [hsum, h1, h0, show n + 1 + 1 = 2 + n by omega,
    Finset.sum_range_add (fun k ↦ (iterDigitA p k x : ℝ)) 2 n]
  ring
/-- Exact shift identity between Birkhoff sums of `Real.log ∘ approxPotential p` at `x` and
`Real.log ∘ geomPotential p` at `(schneiderMap p)^[2] x` on `(finiteExpansionSet p)ᶜ`. -/
theorem birkhoffSum_log_approxPotential_eq_geomPotential_iterate_two
    {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ∈ (finiteExpansionSet p)ᶜ) (n : ℕ) :
    birkhoffSum (schneiderMap p) (fun y ↦ Real.log (approxPotential p y)) n x =
      birkhoffSum (schneiderMap p) (fun y ↦ Real.log (geomPotential p y)) n
        ((schneiderMap p)^[2] x) := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only
  rw [approxPotential_eq_geomPotential_iterate_two (iterate_mem_compl_finiteExpansionSet hx k),
    ← Function.iterate_add_apply, Nat.add_comm 2 k, Function.iterate_add_apply]
/-- Exact shift identity between Birkhoff averages of `Real.log ∘ approxPotential p` at `x` and
`Real.log ∘ geomPotential p` at `(schneiderMap p)^[2] x` on `(finiteExpansionSet p)ᶜ`. -/
theorem birkhoffAverage_log_approxPotential_eq_geomPotential_iterate_two
    {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ∈ (finiteExpansionSet p)ᶜ) (n : ℕ) :
    birkhoffAverage ℝ (schneiderMap p) (fun y ↦ Real.log (approxPotential p y)) n x =
      birkhoffAverage ℝ (schneiderMap p) (fun y ↦ Real.log (geomPotential p y)) n
        ((schneiderMap p)^[2] x) := by
  rw [birkhoffAverage, birkhoffAverage,
    birkhoffSum_log_approxPotential_eq_geomPotential_iterate_two hx]
section
variable (p)
/-- Predicate asserting that the exponential $p$-adic rational approximation rate
$-n^{-1} \log \|x - p_n(x)/q_n(x)\|_p$ converges to `α` as $n \to \infty$. -/
def HasApproxRate (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (α : ℝ) : Prop :=
  Tendsto
    (fun n : ℕ ↦ -Real.log ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x n : ℚ_[p])‖ / (n : ℝ))
    atTop (𝓝 α)
/-- Definitional unfolding of `HasApproxRate p x α`. -/
lemma hasApproxRate_def (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (α : ℝ) :
    HasApproxRate p x α =
      Tendsto
        (fun n : ℕ ↦ -Real.log ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x n : ℚ_[p])‖ / (n : ℝ))
        atTop (𝓝 α) := rfl
/-- Level set of infinite-expansion points in $p\mathbb{Z}_p \setminus F$ with rational
approximation rate `α`. -/
def approxRateLevelSet (α : ℝ) : Set ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  {x ∈ (finiteExpansionSet p)ᶜ | HasApproxRate p x α}
/-- Definitional unfolding of `approxRateLevelSet p α`. -/
lemma approxRateLevelSet_def (α : ℝ) :
    approxRateLevelSet p α = {x ∈ (finiteExpansionSet p)ᶜ | HasApproxRate p x α} := rfl
/-- Bounded-valuation level set of points in $p\mathbb{Z}_{p,n} \setminus F$ with rational
approximation rate `α`. -/
def boundedApproxRateLevelSet (n : ℕ) (α : ℝ) : Set ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  {x ∈ boundedValSet p n \ finiteExpansionSet p | HasApproxRate p x α}
/-- Definitional unfolding of `boundedApproxRateLevelSet p n α`. -/
lemma boundedApproxRateLevelSet_def (n : ℕ) (α : ℝ) :
    boundedApproxRateLevelSet p n α =
      {x ∈ boundedValSet p n \ finiteExpansionSet p | HasApproxRate p x α} := rfl
end
/-- Membership characterization for `approxRateLevelSet p α`. -/
@[simp, grind =]
theorem mem_approxRateLevelSet_iff {α : ℝ} {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} :
    x ∈ approxRateLevelSet p α ↔ x ∈ (finiteExpansionSet p)ᶜ ∧ HasApproxRate p x α := Iff.rfl
/-- Membership characterization for `boundedApproxRateLevelSet p n α`. -/
@[simp, grind =]
theorem mem_boundedApproxRateLevelSet_iff {n : ℕ} {α : ℝ}
    {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} :
    x ∈ boundedApproxRateLevelSet p n α ↔
      x ∈ boundedValSet p n \ finiteExpansionSet p ∧ HasApproxRate p x α := Iff.rfl
private lemma tendsto_natCast_add_one_div :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
  have hev : (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) =ᶠ[atTop] fun n : ℕ ↦ 1 + (n : ℝ)⁻¹ := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [add_div, div_self hn', one_div]
  rw [tendsto_congr' hev]
  simpa using tendsto_const_nhds.add
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
private lemma tendsto_natCast_div_add_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have heq : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
      fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ))⁻¹ := funext fun _ ↦ (inv_div _ _).symm
  rw [heq]; simpa using tendsto_natCast_add_one_div.inv₀ one_ne_zero
/-- Convergence equivalence for `HasApproxRate`: for `x ∈ (finiteExpansionSet p)ᶜ` and `α : ℝ`,
the rational approximation rate converges to `α` if and only if the Birkhoff averages of
`Real.log ∘ approxPotential p` converge to `α`. -/
theorem hasApproxRate_iff_tendsto_birkhoffAverage {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) {α : ℝ} :
    HasApproxRate p x α ↔
      Tendsto
        (fun n : ℕ ↦
          birkhoffAverage ℝ (schneiderMap p) (fun y ↦ Real.log (approxPotential p y)) n x)
        atTop (𝓝 α) := by
  let u : ℕ → ℝ := fun n ↦ -Real.log ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x n : ℚ_[p])‖
  let c : ℝ := Real.log ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x 1 : ℚ_[p])‖
  have hc0 : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul c
  have hbirk_eq :
      (fun n : ℕ ↦
          birkhoffAverage ℝ (schneiderMap p) (fun y ↦ Real.log (approxPotential p y)) n x)
        =ᶠ[atTop] fun n : ℕ ↦ u (n + 1) / (n : ℝ) + c / (n : ℝ) := by
    filter_upwards [eventually_ne_atTop 0] with n _
    rw [birkhoffAverage, smul_eq_mul, inv_mul_eq_div, birkhoffSum_log_approxPotential hx n,
      add_div]
  rw [hasApproxRate_def, ← tendsto_add_atTop_iff_nat 1, tendsto_congr' hbirk_eq]
  change Tendsto (fun n : ℕ ↦ u (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 α) ↔ _
  constructor
  · intro hu
    have hev1 :
        (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ) * (u (n + 1) / ((n + 1 : ℕ) : ℝ))) =ᶠ[atTop]
          fun n : ℕ ↦ u (n + 1) / (n : ℝ) := by
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hn1 : (n : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      rw [Nat.cast_add, Nat.cast_one]; field_simp [hn0, hn1]
    have hdiv : Tendsto (fun n : ℕ ↦ u (n + 1) / (n : ℝ)) atTop (𝓝 α) := by
      simpa using (tendsto_natCast_add_one_div.mul hu).congr' hev1
    simpa using hdiv.add hc0
  · intro hb
    have hdiv : Tendsto (fun n : ℕ ↦ u (n + 1) / (n : ℝ)) atTop (𝓝 α) := by
      simpa using hb.sub hc0
    have hev2 :
        (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1) * (u (n + 1) / (n : ℝ))) =ᶠ[atTop]
          fun n : ℕ ↦ u (n + 1) / ((n + 1 : ℕ) : ℝ) := by
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hn1 : (n : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      rw [Nat.cast_add, Nat.cast_one]; field_simp [hn0, hn1]
    simpa using (tendsto_natCast_div_add_one.mul hdiv).congr' hev2
/-- Under `HasApproxRate p x α`,
`-limUnder atTop (fun n ↦ Real.log ‖x - convergent p x n‖ / n) = α`. -/
theorem HasApproxRate.neg_limUnder_eq {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} {α : ℝ}
    (h : HasApproxRate p x α) :
    -limUnder atTop
        (fun n : ℕ ↦ Real.log ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x n : ℚ_[p])‖ / (n : ℝ)) =
      α := by
  have hneg : Tendsto
      (fun n : ℕ ↦ Real.log ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x n : ℚ_[p])‖ / (n : ℝ))
      atTop (𝓝 (-α)) :=
    h.neg.congr fun _ ↦ by ring
  rw [hneg.limUnder_eq, neg_neg]
/-- When `x ∈ (finiteExpansionSet p)ᶜ` satisfies `HasApproxRate p x α`, the negated `limUnder`
of `n⁻¹ * Real.log ‖x - convergent p x n‖` coincides with the `limUnder` of the Birkhoff averages
of `Real.log ∘ approxPotential p`. -/
theorem HasApproxRate.neg_limUnder_eq_limUnder_birkhoffAverage
    {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ∈ (finiteExpansionSet p)ᶜ) {α : ℝ}
    (h : HasApproxRate p x α) :
    -limUnder atTop
        (fun n : ℕ ↦ Real.log ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x n : ℚ_[p])‖ / (n : ℝ)) =
      limUnder atTop
        (fun n : ℕ ↦ birkhoffAverage ℝ (schneiderMap p)
          (fun y ↦ Real.log (approxPotential p y)) n x) := by
  rw [h.neg_limUnder_eq, ((hasApproxRate_iff_tendsto_birkhoffAverage hx).mp h).limUnder_eq]
/-- Coincidence of rational approximation rate and Lyapunov exponent: for
`x ∈ (finiteExpansionSet p)ᶜ` and `α : ℝ`, `HasApproxRate p x α ↔ HasLyapunovExp p x α`. -/
theorem hasApproxRate_iff_hasLyapunovExp {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) {α : ℝ} :
    HasApproxRate p x α ↔ HasLyapunovExp p x α := by
  rw [hasApproxRate_iff_tendsto_birkhoffAverage hx, hasLyapunovExp_def]
  have hfun :
      (fun n : ℕ ↦ birkhoffAverage ℝ (schneiderMap p)
        (fun y ↦ Real.log (approxPotential p y)) n x) =
      fun n : ℕ ↦ birkhoffAverage ℝ (schneiderMap p)
        (fun y ↦ Real.log (geomPotential p y)) n ((schneiderMap p)^[2] x) :=
    funext (birkhoffAverage_log_approxPotential_eq_geomPotential_iterate_two hx)
  rw [hfun]; exact tendsto_birkhoffAverage_iterate_iff 2
/-- When `x ∈ (finiteExpansionSet p)ᶜ` has Lyapunov exponent `α`, `lyapunovExp p x` equals
`-lim_{n → ∞} n⁻¹ log ‖x - p_n(x)/q_n(x)‖_p`. -/
theorem HasLyapunovExp.lyapunovExp_eq_neg_limUnder {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) {α : ℝ} (h : HasLyapunovExp p x α) :
    lyapunovExp p x =
      -limUnder atTop
        (fun n : ℕ ↦ Real.log ‖((x : ℤ_[p]) : ℚ_[p]) - (convergent p x n : ℚ_[p])‖ / (n : ℝ)) := by
  rw [h.lyapunovExp_eq, ((hasApproxRate_iff_hasLyapunovExp hx).mpr h).neg_limUnder_eq]
section
variable (p)
/-- Exact equality between the rational-approximation-rate level set `approxRateLevelSet p α` and
the Lyapunov level set `lyapunovLevelSet p α`. -/
theorem approxRateLevelSet_eq_lyapunovLevelSet (α : ℝ) :
    approxRateLevelSet p α = lyapunovLevelSet p α := by
  ext x; rw [mem_approxRateLevelSet_iff, mem_lyapunovLevelSet_iff]
  exact and_congr_right fun hx ↦ hasApproxRate_iff_hasLyapunovExp hx
/-- Exact equality between the bounded-valuation rational-approximation-rate level set
`boundedApproxRateLevelSet p n α` and `boundedLyapunovLevelSet p n α`. -/
theorem boundedApproxRateLevelSet_eq_boundedLyapunovLevelSet (n : ℕ) (α : ℝ) :
    boundedApproxRateLevelSet p n α = boundedLyapunovLevelSet p n α := by
  ext x; rw [mem_boundedApproxRateLevelSet_iff, mem_boundedLyapunovLevelSet_iff]
  exact and_congr_right fun hx ↦ hasApproxRate_iff_hasLyapunovExp hx.2
/-- The Hausdorff dimension of `approxRateLevelSet p α` equals `dimH (lyapunovLevelSet p α)`. -/
theorem dimH_approxRateLevelSet (α : ℝ) :
    dimH (approxRateLevelSet p α) = dimH (lyapunovLevelSet p α) := by
  rw [approxRateLevelSet_eq_lyapunovLevelSet]
/-- Real-valued Hausdorff dimension of `approxRateLevelSet p α` equals `lyapunovSpectrum p α`. -/
theorem toReal_dimH_approxRateLevelSet (α : ℝ) :
    (dimH (approxRateLevelSet p α)).toReal = lyapunovSpectrum p α := by
  rw [approxRateLevelSet_eq_lyapunovLevelSet, lyapunovSpectrum_def]
/-- The Hausdorff dimension of `boundedApproxRateLevelSet p n α` equals
`dimH (boundedLyapunovLevelSet p n α)`. -/
theorem dimH_boundedApproxRateLevelSet (n : ℕ) (α : ℝ) :
    dimH (boundedApproxRateLevelSet p n α) = dimH (boundedLyapunovLevelSet p n α) := by
  rw [boundedApproxRateLevelSet_eq_boundedLyapunovLevelSet]
/-- Real-valued Hausdorff dimension of `boundedApproxRateLevelSet p n α` equals
`boundedLyapunovSpectrum p n α`. -/
theorem toReal_dimH_boundedApproxRateLevelSet (n : ℕ) (α : ℝ) :
    (dimH (boundedApproxRateLevelSet p n α)).toReal = boundedLyapunovSpectrum p n α := by
  rw [boundedApproxRateLevelSet_eq_boundedLyapunovLevelSet, boundedLyapunovSpectrum_def]
end

end ApproximationPotentialsAndSpectra

end Papers.arxiv_2601_05915
