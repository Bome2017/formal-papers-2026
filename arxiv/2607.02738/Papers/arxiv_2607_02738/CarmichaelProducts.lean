module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Wright, "$(a,a)$-Carmichael numbers
   and greatest common divisors of $p-a$", arXiv:2607.02738 (v2),
   https://arxiv.org/abs/2607.02738. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2607_02738.AuxiliaryPrime
public import Papers.arxiv_2607_02738.Defs
public import Papers.arxiv_2607_02738.MainTheorem
public import Papers.arxiv_2607_02738.PrimePools

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Carmichael Products $P n_1 n_2$, Target Threshold $X(z)$, and Log Lookup Table

This module formalizes the Section 8 product construction $n = P n_1 n_2$ from the squarefree
factor families $F_1(z, X_1)$ and $F_2(z, X_2)$ of Thomas Wright, *"$(a,a)$-Carmichael numbers and
greatest common divisors of $p-a$"* (`arXiv:2607.02738v2`), the target threshold $X(z)$ of equation
`(\ref{Xdef})`, the monotonicity and log lookup table comparing $\log^{(k)} X(z)$ with
$\log^{(j)} z$, the auxiliary prime bound for $P$ in terms of $X(z)$, and the explicit
counterexample refuting the step `X(y + 1) - X(y) ≤ y^(y^2) * X(y)` in the proof of Theorem 4
(`aa_carm_with_fixed_GCD_7_final_copy.tex:608`).

## Main declarations

- `Papers.arxiv_2607_02738.not_mem_constructedPrimeSetP_of_eq`,
  `Papers.arxiv_2607_02738.isAACarmichael_mul_of_mem_carmichaelFactorFamily`,
  `Papers.arxiv_2607_02738.shiftedPrimeGcd_mul_of_mem_carmichaelFactorFamily`,
  `Papers.arxiv_2607_02738.injOn_mul_carmichaelFactorFamily`, and
  `Papers.arxiv_2607_02738.card_mul_carmichaelFactorFamily_le_fixedGcdCarmichaelCount`:
  verification that $n = P n_1 n_2$ is a squarefree $(a, a)$-Carmichael number with
  `shiftedPrimeGcd a n = ν`, injectivity of $(n_1, n_2) \mapsto P n_1 n_2$ on $F_1 \times F_2$
  via unique prime factorization, and the counting inequality
  $|F_1(z, X_1)| \cdot |F_2(z, X_2)| \le C_\nu(X, a)$ when $P X_1 X_2 \le X$.
- `Papers.arxiv_2607_02738.targetThresholdXReal` and
  `Papers.arxiv_2607_02738.targetThresholdX`: the threshold function $X(z)$ from `(\ref{Xdef})`
  on real and natural arguments, with `strictMonoOn_targetThresholdXReal`,
  `continuousOn_targetThresholdXReal`, and `tendsto_targetThresholdX_atTop`.
- `Papers.arxiv_2607_02738.log_targetThresholdXReal`,
  `Papers.arxiv_2607_02738.targetThresholdX_log_bounds`,
  `Papers.arxiv_2607_02738.targetThresholdX_lookup_table`, and
  `Papers.arxiv_2607_02738.eventually_constructedPrimeP_le_targetThresholdX_inv_log`:
  the Section 8 logarithm lookup table and iterated-exponential bound on $P$.
- `Papers.arxiv_2607_02738.targetThresholdX_diff_gt_of_three_le`:
  formal refutation of the inequality `X(y + 1) - X(y) ≤ y^(y^2) * X(y)` claimed in the proof
  of Theorem 4 (`\label{ThmX0}`, line 608) for every $A \ge 0$ and integer $y \ge 3$.

## Source correspondence

`aa_carm_with_fixed_GCD_7_final_copy.tex` (`arXiv:2607.02738v2`):
- Section 8 (eq. `(\ref{Xdef})`, lookup table, prime bound, and Theorem 3 proof, lines 550--599):
  `targetThresholdX`, `targetThresholdX_lookup_table`,
  `eventually_constructedPrimeP_le_targetThresholdX_inv_log`,
  `card_mul_carmichaelFactorFamily_le_fixedGcdCarmichaelCount`.
- Section 8 Theorem 4 (`\label{ThmX0}`, line 608): `targetThresholdX_diff_gt_of_three_le`.

## Formalization notes

- Theorem 4 (`\label{ThmX0}`, line 608) claims `X(y + 1) - X(y) ≤ dX(y + 1)/dy ≤ y^(y^2) * X(y)`
  for large `y`. In fact `targetThresholdX_diff_gt_of_three_le` proves
  `(y : ℝ) ^ (y ^ 2) * targetThresholdX A y < targetThresholdX A (y + 1) - targetThresholdX A y`
  for every `A ≥ 0` and `y ≥ 3`. `Papers.arxiv_2607_02738.AsymptoticTheorem` repairs the
  gap across `[X(y), X(y + 1)]` directly by interpolating the multiplicity parameter `t` in Lemma 9.
-/

public section

namespace Papers.arxiv_2607_02738

/-! ### 1. Disjointness of $P$ from $\mathcal{P}_{k_1}, \mathcal{P}_{k_2}$ and Product Properties -/

/-- Any prime `P` satisfying `(P : ℤ) = (baseModulus A z ν a : ℤ) * (k₃ : ℤ) + a` with
`k₃ ≥ 1` and `2 ≤ modulusL₁ A z`, `2 ≤ modulusL₂ A z` is strictly greater than every element of
`constructedPrimeSetP₁ A z ν a` and `constructedPrimeSetP₂ A z ν a`, hence belongs to neither. -/
theorem not_mem_constructedPrimeSetP_of_eq {A : ℝ} {z ν : ℕ} {a : ℤ}
    (hL₁ : 2 ≤ modulusL₁ A z) (hL₂ : 2 ≤ modulusL₂ A z) (hν : 1 ≤ ν)
    (hk₃ : 1 ≤ constructedK₃ A z ν a)
    (hP_eq : (constructedPrimeP A z ν a : ℤ) =
      (baseModulus A z ν a : ℤ) * (constructedK₃ A z ν a : ℤ) + a) :
    (∀ p ∈ constructedPrimeSetP₁ A z ν a, p < constructedPrimeP A z ν a) ∧
      (∀ p ∈ constructedPrimeSetP₂ A z ν a, p < constructedPrimeP A z ν a) ∧
      constructedPrimeP A z ν a ∉ constructedPrimeSetP₁ A z ν a ∧
      constructedPrimeP A z ν a ∉ constructedPrimeSetP₂ A z ν a := by
  set P := constructedPrimeP A z ν a
  set k₁ := constructedK₁ A z ν a
  set k₂ := constructedK₂ A z ν a
  set k₃ := constructedK₃ A z ν a
  set L₁ := modulusL₁ A z
  set L₂ := modulusL₂ A z
  have hk₁ : 1 ≤ k₁ := one_le_constructedK₁ A z ν a
  have hk₂ : 1 ≤ k₂ := one_le_constructedK₂ A z ν a
  have h1 : ∀ p ∈ constructedPrimeSetP₁ A z ν a, p < P := by
    intro p hp
    rw [constructedPrimeSetP₁_def, primePool₁_def] at hp
    obtain ⟨d₁, hd₁, hsub⟩ := sub_eq_of_mem_shiftedPrimePool hp
    have hd₁_dvd : d₁ ∣ L₁ := (mem_fixedOmegaDivisors_iff.mp hd₁).1
    have hd₁_le : d₁ ≤ L₁ := Nat.le_of_dvd (modulusL₁_pos A z) hd₁_dvd
    have hmul_gt1 : 1 < L₂ * k₂ * k₃ := by
      have : 2 ≤ L₂ * k₂ := by nlinarith
      nlinarith
    have hk₁ν_pos : 0 < k₁ * ν := Nat.mul_pos hk₁ hν
    have hlt_nat : d₁ * k₁ * ν < L₁ * L₂ * k₁ * k₂ * ν * k₃ := by
      calc d₁ * k₁ * ν ≤ L₁ * (k₁ * ν) := by nlinarith [mul_assoc d₁ k₁ ν]
        _ = 1 * (L₁ * k₁ * ν) := by ring
        _ < (L₂ * k₂ * k₃) * (L₁ * k₁ * ν) := mul_lt_mul_of_pos_right hmul_gt1 (by positivity)
        _ = L₁ * L₂ * k₁ * k₂ * ν * k₃ := by ring
    have hlt_Z : (p : ℤ) - a < (P : ℤ) - a := by
      rw [hsub, hP_eq, baseModulus_def]
      have hcast : (d₁ : ℤ) * (k₁ : ℤ) * (ν : ℤ) <
          ((L₁ * L₂ * k₁ * k₂ * ν : ℕ) : ℤ) * (k₃ : ℤ) := by
        exact_mod_cast (by simpa [mul_assoc] using hlt_nat)
      linarith
    exact_mod_cast (by linarith : (p : ℤ) < (P : ℤ))
  have h2 : ∀ p ∈ constructedPrimeSetP₂ A z ν a, p < P := by
    intro p hp
    rw [constructedPrimeSetP₂_def, primePool₂_def] at hp
    obtain ⟨d₂, hd₂, hsub⟩ := sub_eq_of_mem_shiftedPrimePool hp
    have hd₂_dvd : d₂ ∣ L₂ := (mem_fixedOmegaDivisors_iff.mp hd₂).1
    have hd₂_le : d₂ ≤ L₂ := Nat.le_of_dvd (modulusL₂_pos A z) hd₂_dvd
    have hmul_gt1 : 1 < L₁ * k₁ * k₃ := by
      have : 2 ≤ L₁ * k₁ := by nlinarith
      nlinarith
    have hk₂ν_pos : 0 < k₂ * ν := Nat.mul_pos hk₂ hν
    have hlt_nat : d₂ * k₂ * ν < L₁ * L₂ * k₁ * k₂ * ν * k₃ := by
      calc d₂ * k₂ * ν ≤ L₂ * (k₂ * ν) := by nlinarith [mul_assoc d₂ k₂ ν]
        _ = 1 * (L₂ * k₂ * ν) := by ring
        _ < (L₁ * k₁ * k₃) * (L₂ * k₂ * ν) := mul_lt_mul_of_pos_right hmul_gt1 (by positivity)
        _ = L₁ * L₂ * k₁ * k₂ * ν * k₃ := by ring
    have hlt_Z : (p : ℤ) - a < (P : ℤ) - a := by
      rw [hsub, hP_eq, baseModulus_def]
      have hcast : (d₂ : ℤ) * (k₂ : ℤ) * (ν : ℤ) <
          ((L₁ * L₂ * k₁ * k₂ * ν : ℕ) : ℤ) * (k₃ : ℤ) := by
        exact_mod_cast (by simpa [mul_assoc] using hlt_nat)
      linarith
    exact_mod_cast (by linarith : (p : ℤ) < (P : ℤ))
  exact ⟨h1, h2, fun hmem ↦ (h1 P hmem).false, fun hmem ↦ (h2 P hmem).false⟩

/-- Any triple `(P, n₁, n₂)` with `n₁ ∈ F₁(z, X₁)`, `n₂ ∈ F₂(z, X₂)`, prime `P = M' + a`
(where `M' = fullModulus A z ν a`), `1 ≤ z`, `1 ≤ ν`, and `2 ≤ L₁, L₂` produces a squarefree
`(a, a)`-Carmichael number `P * n₁ * n₂` with `shiftedPrimeGcd a (P * n₁ * n₂) = ν`. -/
theorem isAACarmichael_mul_of_mem_carmichaelFactorFamily {A X₁ X₂ : ℝ} {z ν : ℕ} {a : ℤ}
    {n₁ n₂ : ℕ}
    (hz : 1 ≤ z) (hL₁ : 2 ≤ modulusL₁ A z) (hL₂ : 2 ≤ modulusL₂ A z) (hν : 1 ≤ ν)
    (hP_prime : (constructedPrimeP A z ν a).Prime) (hk₃ : 1 ≤ constructedK₃ A z ν a)
    (hP_eq : (constructedPrimeP A z ν a : ℤ) =
      (baseModulus A z ν a : ℤ) * (constructedK₃ A z ν a : ℤ) + a)
    (hn₁ : n₁ ∈ carmichaelFactorFamily 1 A z ν a X₁)
    (hn₂ : n₂ ∈ carmichaelFactorFamily 2 A z ν a X₂) :
    Squarefree (constructedPrimeP A z ν a * n₁ * n₂) ∧
      IsAACarmichael a (constructedPrimeP A z ν a * n₁ * n₂) ∧
      shiftedPrimeGcd a (constructedPrimeP A z ν a * n₁ * n₂) = ν := by
  set P := constructedPrimeP A z ν a
  set M' := fullModulus A z ν a
  obtain ⟨hn₁_gt1, _, hsq₁, hmod₁, hpf₁⟩ := mem_carmichaelFactorFamily_iff.mp hn₁
  obtain ⟨hn₂_gt1, _, hsq₂, hmod₂, hpf₂⟩ := mem_carmichaelFactorFamily_iff.mp hn₂
  simp only [ite_true] at hpf₁
  have hne21 : (2 : ℕ) ≠ 1 := by decide
  simp only [hne21, ite_false] at hpf₂
  obtain ⟨_, _, hP_n₁, hP_n₂⟩ := not_mem_constructedPrimeSetP_of_eq hL₁ hL₂ hν hk₃ hP_eq
  have hdisj := disjoint_constructedPrimeSetP₁_P₂ (A := A) (a := a) hz hν
  have hcop₁₂ : Nat.Coprime n₁ n₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    exact Finset.disjoint_left.mp hdisj
      (hpf₁ p hp (hpd.trans (Nat.gcd_dvd_left _ _)))
      (hpf₂ p hp (hpd.trans (Nat.gcd_dvd_right _ _)))
  have hcop_P1 : Nat.Coprime P n₁ := hP_prime.coprime_iff_not_dvd.mpr fun h ↦
    hP_n₁ (hpf₁ P hP_prime h)
  have hcop_P2 : Nat.Coprime P n₂ := hP_prime.coprime_iff_not_dvd.mpr fun h ↦
    hP_n₂ (hpf₂ P hP_prime h)
  have hsq₁₂ : Squarefree (n₁ * n₂) := Nat.squarefree_mul_iff.mpr ⟨hcop₁₂, hsq₁, hsq₂⟩
  have hsq : Squarefree (P * n₁ * n₂) := by
    rw [mul_assoc]
    exact Nat.squarefree_mul_iff.mpr ⟨hcop_P1.mul_right hcop_P2, hP_prime.squarefree, hsq₁₂⟩
  have hn_pos : 0 < P * n₁ * n₂ := by
    have := hP_prime.pos
    positivity
  have hmod_n : (P * n₁ * n₂ : ℤ) ≡ a [ZMOD (M' : ℤ)] := by
    have hP_mod : (P : ℤ) ≡ a [ZMOD (M' : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-1, ?_⟩
      dsimp [M']; rw [hP_eq, fullModulus_def]
      push_cast; ring
    have hn₁_mod : (n₁ : ℤ) ≡ 1 [ZMOD (M' : ℤ)] := Int.natCast_modEq_iff.mpr hmod₁
    have hn₂_mod : (n₂ : ℤ) ≡ 1 [ZMOD (M' : ℤ)] := Int.natCast_modEq_iff.mpr hmod₂
    have hmul := (hP_mod.mul hn₁_mod).mul hn₂_mod
    simpa [mul_assoc] using hmul
  have hM'_dvd_n : (M' : ℤ) ∣ (P * n₁ * n₂ : ℤ) - a := hmod_n.symm.dvd
  have hM'_eq : (M' : ℤ) = (modulusL₁ A z : ℤ) * (modulusL₂ A z : ℤ) *
      (constructedK₁ A z ν a : ℤ) * (constructedK₂ A z ν a : ℤ) * (ν : ℤ) *
      (constructedK₃ A z ν a : ℤ) := by
    dsimp [M']; rw [fullModulus_def, baseModulus_def]; push_cast; ring
  have hkorselt : ∀ p ∈ (P * n₁ * n₂).primeFactors, (p : ℤ) - a ∣ (P * n₁ * n₂ : ℤ) - a := by
    intro p hp
    obtain ⟨hp_prime, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hcases : p ∣ P ∨ p ∣ n₁ ∨ p ∣ n₂ := by
      rcases hp_prime.dvd_mul.mp hpdvd with h1 | hn₂d
      · exact (hp_prime.dvd_mul.mp h1).imp_right Or.inl
      · exact Or.inr (Or.inr hn₂d)
    rcases hcases with hpP | hpn₁ | hpn₂
    · have heq : p = P := (Nat.prime_dvd_prime_iff_eq hp_prime hP_prime).mp hpP
      subst heq
      have hsub : (P : ℤ) - a = (M' : ℤ) := by
        dsimp [M']; rw [hP_eq, fullModulus_def]; push_cast; ring
      exact hsub ▸ hM'_dvd_n
    · have hp_mem := hpf₁ p hp_prime hpn₁
      rw [constructedPrimeSetP₁_def, primePool₁_def] at hp_mem
      have hdvd_L1 := sub_dvd_of_mem_shiftedPrimePool hp_mem
      have hL1_dvd_M' : (modulusL₁ A z : ℤ) * (constructedK₁ A z ν a : ℤ) * (ν : ℤ) ∣
          (M' : ℤ) := by
        rw [hM'_eq]
        refine ⟨(modulusL₂ A z : ℤ) * (constructedK₂ A z ν a : ℤ) * (constructedK₃ A z ν a : ℤ),
          ?_⟩
        ring
      exact hdvd_L1.trans (hL1_dvd_M'.trans hM'_dvd_n)
    · have hp_mem := hpf₂ p hp_prime hpn₂
      rw [constructedPrimeSetP₂_def, primePool₂_def] at hp_mem
      have hdvd_L2 := sub_dvd_of_mem_shiftedPrimePool hp_mem
      have hL2_dvd_M' : (modulusL₂ A z : ℤ) * (constructedK₂ A z ν a : ℤ) * (ν : ℤ) ∣
          (M' : ℤ) := by
        rw [hM'_eq]
        refine ⟨(modulusL₁ A z : ℤ) * (constructedK₁ A z ν a : ℤ) * (constructedK₃ A z ν a : ℤ),
          ?_⟩
        ring
      exact hdvd_L2.trans (hL2_dvd_M'.trans hM'_dvd_n)
  obtain ⟨p₁, hp₁_prime, hp₁_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n₁ ≠ 1)
  obtain ⟨p₂, hp₂_prime, hp₂_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n₂ ≠ 1)
  have hp₁_mem : p₁ ∈ (P * n₁ * n₂).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp₁_prime, hp₁_dvd.trans (dvd_trans (dvd_mul_left _ _)
      (dvd_mul_right _ _)), hn_pos.ne'⟩
  have hp₂_mem : p₂ ∈ (P * n₁ * n₂).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp₂_prime, hp₂_dvd.trans (dvd_mul_left _ _), hn_pos.ne'⟩
  have hp₁₂_ne : p₁ ≠ p₂ := fun heq ↦ Finset.disjoint_left.mp hdisj
    (hpf₁ p₁ hp₁_prime hp₁_dvd) (heq ▸ hpf₂ p₂ hp₂_prime hp₂_dvd)
  have hcard : 2 ≤ (P * n₁ * n₂).primeFactors.card := by
    have hsub : ({p₁, p₂} : Finset ℕ) ⊆ (P * n₁ * n₂).primeFactors := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have h2 : ({p₁, p₂} : Finset ℕ).card = 2 := Finset.card_pair hp₁₂_ne
    exact h2 ▸ Finset.card_le_card hsub
  have hcarm : IsAACarmichael a (P * n₁ * n₂) :=
    isAACarmichael_of_squarefree_two_le_card hsq hcard hkorselt
  have hν_dvd : ∀ p ∈ (P * n₁ * n₂).primeFactors, (ν : ℤ) ∣ (p : ℤ) - a := by
    intro p hp
    obtain ⟨hp_prime, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hcases : p ∣ P ∨ p ∣ n₁ ∨ p ∣ n₂ := by
      rcases hp_prime.dvd_mul.mp hpdvd with h1 | hn₂d
      · exact (hp_prime.dvd_mul.mp h1).imp_right Or.inl
      · exact Or.inr (Or.inr hn₂d)
    rcases hcases with hpP | hpn₁ | hpn₂
    · have heq : p = P := (Nat.prime_dvd_prime_iff_eq hp_prime hP_prime).mp hpP
      subst heq
      have hsub : (P : ℤ) - a = (M' : ℤ) := by
        dsimp [M']; rw [hP_eq, fullModulus_def]; push_cast; ring
      rw [hsub, hM'_eq]
      exact ⟨(modulusL₁ A z : ℤ) * (modulusL₂ A z : ℤ) * (constructedK₁ A z ν a : ℤ) *
        (constructedK₂ A z ν a : ℤ) * (constructedK₃ A z ν a : ℤ), by ring⟩
    · have hp_mem := hpf₁ p hp_prime hpn₁
      rw [constructedPrimeSetP₁_def, primePool₁_def] at hp_mem
      exact dvd_sub_of_mem_shiftedPrimePool hp_mem
    · have hp_mem := hpf₂ p hp_prime hpn₂
      rw [constructedPrimeSetP₂_def, primePool₂_def] at hp_mem
      exact dvd_sub_of_mem_shiftedPrimePool hp_mem
  have hgcd_eq : Int.gcd ((p₁ : ℤ) - a) ((p₂ : ℤ) - a) = ν :=
    gcd_sub_eq_of_mem_constructedPrimeSetP (hpf₁ p₁ hp₁_prime hp₁_dvd) (hpf₂ p₂ hp₂_prime hp₂_dvd)
  have hgcd_all : shiftedPrimeGcd a (P * n₁ * n₂) = ν :=
    shiftedPrimeGcd_eq_of_dvd_of_exists_gcd_eq hν_dvd hp₁_mem hp₂_mem hgcd_eq
  exact ⟨hsq, hcarm, hgcd_all⟩

/-- Injectivity of `(n₁, n₂) ↦ constructedPrimeP A z ν a * n₁ * n₂` on the product
`carmichaelFactorFamily 1 A z ν a X₁ ×ˢ carmichaelFactorFamily 2 A z ν a X₂`. -/
theorem injOn_mul_carmichaelFactorFamily {A X₁ X₂ : ℝ} {z ν : ℕ} {a : ℤ}
    (hz : 1 ≤ z) (hν : 1 ≤ ν) (hP_pos : 0 < constructedPrimeP A z ν a) :
    Set.InjOn (fun x : ℕ × ℕ ↦ constructedPrimeP A z ν a * x.1 * x.2)
      ((carmichaelFactorFamily 1 A z ν a X₁ ×ˢ
        carmichaelFactorFamily 2 A z ν a X₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨n₁, n₂⟩ hn ⟨m₁, m₂⟩ hm heq
  rw [Finset.mem_coe, Finset.mem_product] at hn hm
  have hn₁ := mem_carmichaelFactorFamily_iff.mp hn.1
  have hn₂ := mem_carmichaelFactorFamily_iff.mp hn.2
  have hm₁ := mem_carmichaelFactorFamily_iff.mp hm.1
  have hm₂ := mem_carmichaelFactorFamily_iff.mp hm.2
  have hne21 : (2 : ℕ) ≠ 1 := by decide
  simp only [ite_true] at hn₁ hm₁
  simp only [hne21, ite_false] at hn₂ hm₂
  have hmul_eq : n₁ * n₂ = m₁ * m₂ := by
    have heq' : constructedPrimeP A z ν a * (n₁ * n₂) =
        constructedPrimeP A z ν a * (m₁ * m₂) := by
      simpa [mul_assoc] using heq
    exact Nat.mul_left_cancel hP_pos heq'
  have hdisj := disjoint_constructedPrimeSetP₁_P₂ (A := A) (a := a) hz hν
  have hpf_recover : ∀ {u v : ℕ}, 1 < u → 1 < v →
      (∀ p, p.Prime → p ∣ u → p ∈ constructedPrimeSetP₁ A z ν a) →
      (∀ p, p.Prime → p ∣ v → p ∈ constructedPrimeSetP₂ A z ν a) →
      u.primeFactors = (u * v).primeFactors ∩ constructedPrimeSetP₁ A z ν a := by
    intro u v hu hv hpu hpv
    ext p
    rw [Finset.mem_inter, Nat.mem_primeFactors, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpu_dvd, hu0⟩
      exact ⟨⟨hp, hpu_dvd.trans (dvd_mul_right u v), Nat.mul_ne_zero hu0 (by omega)⟩,
        hpu p hp hpu_dvd⟩
    · rintro ⟨⟨hp, hpuv_dvd, _⟩, hpP₁⟩
      refine ⟨hp, ?_, by omega⟩
      rcases hp.dvd_mul.mp hpuv_dvd with h | h
      · exact h
      · exact absurd (hpv p hp h) (Finset.disjoint_left.mp hdisj hpP₁)
  have hpf₁_eq : n₁.primeFactors = m₁.primeFactors := by
    rw [hpf_recover hn₁.1 hn₂.1 hn₁.2.2.2.2 hn₂.2.2.2.2,
      hpf_recover hm₁.1 hm₂.1 hm₁.2.2.2.2 hm₂.2.2.2.2, hmul_eq]
  have hn₁_eq_m₁ : n₁ = m₁ := by
    rw [← Nat.prod_primeFactors_of_squarefree hn₁.2.2.1,
      ← Nat.prod_primeFactors_of_squarefree hm₁.2.2.1, hpf₁_eq]
  subst hn₁_eq_m₁
  have hn₂_eq_m₂ : n₂ = m₂ := Nat.mul_left_cancel (by omega : 0 < n₁) hmul_eq
  exact Prod.ext rfl hn₂_eq_m₂

/-- Product-counting lower bound: when `(P : ℝ) * X₁ * X₂ ≤ X` and the construction hypotheses
hold, `|F₁(z, X₁)| * |F₂(z, X₂)| ≤ fixedGcdCarmichaelCount ν X a`. -/
theorem card_mul_carmichaelFactorFamily_le_fixedGcdCarmichaelCount {A X X₁ X₂ : ℝ} {z ν : ℕ}
    {a : ℤ}
    (hz : 1 ≤ z) (hL₁ : 2 ≤ modulusL₁ A z) (hL₂ : 2 ≤ modulusL₂ A z) (hν : 1 ≤ ν)
    (hP_prime : (constructedPrimeP A z ν a).Prime) (hk₃ : 1 ≤ constructedK₃ A z ν a)
    (hP_eq : (constructedPrimeP A z ν a : ℤ) =
      (baseModulus A z ν a : ℤ) * (constructedK₃ A z ν a : ℤ) + a)
    (hbound : (constructedPrimeP A z ν a : ℝ) * X₁ * X₂ ≤ X) :
    (carmichaelFactorFamily 1 A z ν a X₁).card * (carmichaelFactorFamily 2 A z ν a X₂).card ≤
      fixedGcdCarmichaelCount ν X a := by
  classical
  set P := constructedPrimeP A z ν a
  let S := (carmichaelFactorFamily 1 A z ν a X₁ ×ˢ carmichaelFactorFamily 2 A z ν a X₂).image
    fun x : ℕ × ℕ ↦ P * x.1 * x.2
  have hinj := injOn_mul_carmichaelFactorFamily (A := A) (X₁ := X₁) (X₂ := X₂) hz hν hP_prime.pos
  have hS_card : S.card =
      (carmichaelFactorFamily 1 A z ν a X₁).card * (carmichaelFactorFamily 2 A z ν a X₂).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product]
  rw [← hS_card]
  refine card_le_fixedGcdCarmichaelCount fun n hn ↦ ?_
  obtain ⟨⟨n₁, n₂⟩, hx, rfl⟩ := Finset.mem_image.mp hn
  rw [Finset.mem_product] at hx
  have hn₁ := mem_carmichaelFactorFamily_iff.mp hx.1
  have hn₂ := mem_carmichaelFactorFamily_iff.mp hx.2
  obtain ⟨_, hcarm, hgcd⟩ := isAACarmichael_mul_of_mem_carmichaelFactorFamily
    hz hL₁ hL₂ hν hP_prime hk₃ hP_eq hx.1 hx.2
  have hle_X : ((P * n₁ * n₂ : ℕ) : ℝ) ≤ X := by
    push_cast
    have hP0 : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
    have hn₁0 : (0 : ℝ) ≤ (n₁ : ℝ) := Nat.cast_nonneg n₁
    calc (P : ℝ) * (n₁ : ℝ) * (n₂ : ℝ)
        ≤ (P : ℝ) * X₁ * (n₂ : ℝ) := by gcongr; exact hn₁.2.1
      _ ≤ (P : ℝ) * X₁ * X₂ := by
          refine mul_le_mul_of_nonneg_left hn₂.2.1 ?_
          exact mul_nonneg hP0 (hn₁0.trans hn₁.2.1)
      _ ≤ X := hbound
  exact ⟨hle_X, hcarm, hgcd⟩

/-! ### 2. Target Threshold $X(z)$, Monotonicity, Log Table, and Theorem 4 Refutation -/

/-- The real-valued target threshold function
`z ^ (2 * z ^ (z + 1) * (log z + 2 * A * log (log z) / log z)) *`
`exp (2 * z ^ (log z) * ((log z) ^ 2 + 2 * A * log (log z)))`. -/
noncomputable def targetThresholdXReal (A z : ℝ) : ℝ :=
  z ^ (2 * z ^ (z + 1) * (Real.log z + 2 * A * Real.log (Real.log z) / Real.log z)) *
    Real.exp (2 * z ^ (Real.log z) * ((Real.log z) ^ 2 + 2 * A * Real.log (Real.log z)))

/-- Unfolded definition of `targetThresholdXReal`. -/
theorem targetThresholdXReal_def (A z : ℝ) :
    targetThresholdXReal A z =
      z ^ (2 * z ^ (z + 1) * (Real.log z + 2 * A * Real.log (Real.log z) / Real.log z)) *
        Real.exp (2 * z ^ (Real.log z) * ((Real.log z) ^ 2 + 2 * A * Real.log (Real.log z))) :=
  by rfl

/-- The target threshold `targetThresholdXReal A (z : ℝ)` evaluated on natural numbers `z : ℕ`. -/
noncomputable def targetThresholdX (A : ℝ) (z : ℕ) : ℝ :=
  targetThresholdXReal A (z : ℝ)

/-- Unfolded definition of `targetThresholdX`. -/
@[simp, grind =]
theorem targetThresholdX_eq_real (A : ℝ) (z : ℕ) :
    targetThresholdX A z = targetThresholdXReal A (z : ℝ) := by rfl

private lemma one_lt_log_real_of_three_le {z : ℝ} (hz : 3 ≤ z) : 1 < Real.log z := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  exact Real.exp_one_lt_d9.trans_le (by linarith)

/-- `0 < targetThresholdXReal A z` for all `z > 0`. -/
theorem targetThresholdXReal_pos {A z : ℝ} (hz : 0 < z) : 0 < targetThresholdXReal A z := by
  rw [targetThresholdXReal_def]
  exact mul_pos (Real.rpow_pos_of_pos hz _) (Real.exp_pos _)

/-- Exact logarithm formula for `targetThresholdXReal A z` when `3 ≤ z`. -/
theorem log_targetThresholdXReal {A z : ℝ} (hz : 3 ≤ z) :
    Real.log (targetThresholdXReal A z) =
      2 * z ^ (z + 1) * ((Real.log z) ^ 2 + 2 * A * Real.log (Real.log z)) +
        2 * z ^ (Real.log z) * ((Real.log z) ^ 2 + 2 * A * Real.log (Real.log z)) := by
  have hz_pos : 0 < z := by linarith
  have hlog1 : 1 < Real.log z := one_lt_log_real_of_three_le hz
  have hlog_ne : Real.log z ≠ 0 := (zero_lt_one.trans hlog1).ne'
  rw [targetThresholdXReal_def, Real.log_mul (Real.rpow_pos_of_pos hz_pos _).ne'
    (Real.exp_pos _).ne', Real.log_rpow hz_pos, Real.log_exp]
  have hsimp : (Real.log z + 2 * A * Real.log (Real.log z) / Real.log z) * Real.log z =
      (Real.log z) ^ 2 + 2 * A * Real.log (Real.log z) := by
    field_simp [hlog_ne]
  rw [mul_assoc, hsimp]

/-- `targetThresholdXReal A` is strictly increasing on `Set.Ici 3` whenever `0 ≤ A`. -/
theorem strictMonoOn_targetThresholdXReal {A : ℝ} (hA : 0 ≤ A) :
    StrictMonoOn (targetThresholdXReal A) (Set.Ici 3) := by
  intro x hx y hy hxy
  have hx3 : 3 ≤ x := hx
  have hy3 : 3 ≤ y := hy
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hlog_x : 1 < Real.log x := one_lt_log_real_of_three_le hx3
  have hlog_y : 1 < Real.log y := one_lt_log_real_of_three_le hy3
  have hlog_lt : Real.log x < Real.log y := Real.log_lt_log hx_pos hxy
  have hllog_x : 0 < Real.log (Real.log x) := Real.log_pos hlog_x
  have hllog_lt : Real.log (Real.log x) < Real.log (Real.log y) :=
    Real.log_lt_log (zero_lt_one.trans hlog_x) hlog_lt
  have hS_pos : 0 < (Real.log x) ^ 2 + 2 * A * Real.log (Real.log x) := by positivity
  have hS_lt : (Real.log x) ^ 2 + 2 * A * Real.log (Real.log x) <
      (Real.log y) ^ 2 + 2 * A * Real.log (Real.log y) := by
    have hsq : (Real.log x) ^ 2 < (Real.log y) ^ 2 := by nlinarith
    nlinarith
  have hpow1_lt : x ^ (x + 1) < y ^ (y + 1) := by
    have h1 : x ^ (x + 1) < y ^ (x + 1) := Real.rpow_lt_rpow hx_pos.le hxy (by linarith)
    have h2 : y ^ (x + 1) < y ^ (y + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
    exact h1.trans h2
  have hpow2_lt : x ^ (Real.log x) < y ^ (Real.log y) := by
    have h1 : x ^ (Real.log x) < y ^ (Real.log x) :=
      Real.rpow_lt_rpow hx_pos.le hxy (zero_lt_one.trans hlog_x)
    have h2 : y ^ (Real.log x) < y ^ (Real.log y) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) hlog_lt
    exact h1.trans h2
  rw [← Real.log_lt_log_iff (targetThresholdXReal_pos hx_pos) (targetThresholdXReal_pos hy_pos),
    log_targetThresholdXReal hx3, log_targetThresholdXReal hy3]
  have hterm1 : 2 * x ^ (x + 1) * ((Real.log x) ^ 2 + 2 * A * Real.log (Real.log x)) <
      2 * y ^ (y + 1) * ((Real.log y) ^ 2 + 2 * A * Real.log (Real.log y)) :=
    mul_lt_mul' (by linarith) hS_lt hS_pos.le (by positivity)
  have hterm2 : 2 * x ^ (Real.log x) * ((Real.log x) ^ 2 + 2 * A * Real.log (Real.log x)) <
      2 * y ^ (Real.log y) * ((Real.log y) ^ 2 + 2 * A * Real.log (Real.log y)) :=
    mul_lt_mul' (by linarith) hS_lt hS_pos.le (by positivity)
  exact add_lt_add hterm1 hterm2

/-- `targetThresholdXReal A` is continuous on `Set.Ici 3`. -/
theorem continuousOn_targetThresholdXReal (A : ℝ) :
    ContinuousOn (targetThresholdXReal A) (Set.Ici 3) := by
  intro z hz
  have hz3 : 3 ≤ z := hz
  have hz_ne : z ≠ 0 := by linarith
  have hlog_gt1 : 1 < Real.log z := one_lt_log_real_of_three_le hz3
  have hlog_ne : Real.log z ≠ 0 := (zero_lt_one.trans hlog_gt1).ne'
  refine ContinuousAt.continuousWithinAt ?_
  change ContinuousAt (fun t : ℝ ↦
    t ^ (2 * t ^ (t + 1) * (Real.log t + 2 * A * Real.log (Real.log t) / Real.log t)) *
      Real.exp (2 * t ^ (Real.log t) * ((Real.log t) ^ 2 + 2 * A * Real.log (Real.log t)))) z
  have hlog_cont : ContinuousAt Real.log z := Real.continuousAt_log hz_ne
  have hllog_cont : ContinuousAt (fun t : ℝ ↦ Real.log (Real.log t)) z :=
    (Real.continuousAt_log hlog_ne).comp hlog_cont
  have hp1 : ContinuousAt (fun t : ℝ ↦ t ^ (t + 1)) z :=
    continuousAt_id.rpow (continuousAt_id.add continuousAt_const) (Or.inl hz_ne)
  have hp2 : ContinuousAt (fun t : ℝ ↦ t ^ (Real.log t)) z :=
    continuousAt_id.rpow hlog_cont (Or.inl hz_ne)
  have hexp_fn : ContinuousAt (fun t : ℝ ↦
      2 * t ^ (t + 1) * (Real.log t + 2 * A * Real.log (Real.log t) / Real.log t)) z :=
    (continuousAt_const.mul hp1).mul
      (hlog_cont.add ((continuousAt_const.mul hllog_cont).div hlog_cont hlog_ne))
  have hf1 : ContinuousAt (fun t : ℝ ↦
      t ^ (2 * t ^ (t + 1) * (Real.log t + 2 * A * Real.log (Real.log t) / Real.log t))) z :=
    continuousAt_id.rpow hexp_fn (Or.inl hz_ne)
  have hf2 : ContinuousAt (fun t : ℝ ↦
      Real.exp (2 * t ^ (Real.log t) * ((Real.log t) ^ 2 + 2 * A * Real.log (Real.log t)))) z :=
    Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul hp2).mul
      ((hlog_cont.pow 2).add (continuousAt_const.mul hllog_cont)))
  exact hf1.mul hf2

/-- `targetThresholdXReal A z → ∞` as `z → ∞` whenever `0 ≤ A`. -/
theorem tendsto_targetThresholdXReal_atTop {A : ℝ} (hA : 0 ≤ A) :
    Filter.Tendsto (targetThresholdXReal A) Filter.atTop Filter.atTop := by
  have hlog_ge : ∀ z : ℝ, 3 ≤ z → z ≤ Real.log (targetThresholdXReal A z) := by
    intro z hz3
    have hlog1 : 1 < Real.log z := one_lt_log_real_of_three_le hz3
    have hll0 : 0 ≤ Real.log (Real.log z) := Real.log_nonneg hlog1.le
    have hS1 : 1 ≤ (Real.log z) ^ 2 + 2 * A * Real.log (Real.log z) := by
      have : 0 ≤ 2 * A * Real.log (Real.log z) := by positivity
      nlinarith
    have hz1 : 1 ≤ z := by linarith
    have hz_pow : z ≤ z ^ (z + 1) :=
      (Real.rpow_one z).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith))
    have ht1 : z ≤ 2 * z ^ (z + 1) * ((Real.log z) ^ 2 + 2 * A * Real.log (Real.log z)) := by
      nlinarith [show (0 : ℝ) < z ^ (z + 1) by positivity]
    have ht2 : 0 ≤ 2 * z ^ (Real.log z) * ((Real.log z) ^ 2 + 2 * A * Real.log (Real.log z)) := by
      positivity
    rw [log_targetThresholdXReal hz3]; linarith
  have hexp_le : ∀ᶠ z : ℝ in Filter.atTop, Real.exp z ≤ targetThresholdXReal A z := by
    filter_upwards [Filter.eventually_ge_atTop 3] with z hz3
    rw [← Real.exp_log (targetThresholdXReal_pos (by linarith))]
    exact Real.exp_le_exp.mpr (hlog_ge z hz3)
  exact Filter.tendsto_atTop_mono' Filter.atTop hexp_le Real.tendsto_exp_atTop

/-- `targetThresholdX A z → ∞` as `z → ∞` along `ℕ` whenever `0 ≤ A`. -/
theorem tendsto_targetThresholdX_atTop {A : ℝ} (hA : 0 ≤ A) :
    Filter.Tendsto (targetThresholdX A) Filter.atTop Filter.atTop :=
  (tendsto_targetThresholdXReal_atTop hA).comp tendsto_natCast_atTop_atTop

/-- Two-sided bounds on `Real.log (targetThresholdX A z)` for any `δ > 0`. -/
theorem targetThresholdX_log_bounds {A : ℝ} (hA : 0 ≤ A) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z : ℕ in Filter.atTop,
      2 * (z : ℝ) ^ (z + 1) * ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) ≤
          Real.log (targetThresholdX A z) ∧
        Real.log (targetThresholdX A z) ≤
          2 * (z : ℝ) ^ (z + 1) *
            ((Real.log (z : ℝ)) ^ 2 + (2 * A + δ) * Real.log (Real.log (z : ℝ))) := by
  have ht_llog : Filter.Tendsto (fun z : ℕ ↦ Real.log (Real.log (z : ℝ)))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hratio : Filter.Tendsto (fun z : ℕ ↦
      (z : ℝ) ^ (Real.log (z : ℝ)) *
          ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) /
        ((z : ℝ) ^ (z + 1) * Real.log (Real.log (z : ℝ)))) Filter.atTop (nhds 0) := by
    have hev : ∀ᶠ z : ℕ in Filter.atTop,
        ‖(z : ℝ) ^ (Real.log (z : ℝ)) *
            ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) /
          ((z : ℝ) ^ (z + 1) * Real.log (Real.log (z : ℝ)))‖ ≤
          (1 + 2 * A) * (Real.log (z : ℝ)) ^ 2 / (z : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 3,
        ht_llog.eventually (Filter.eventually_ge_atTop 1)] with z hz3 hll
      have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
      have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
      have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_real_of_three_le hz3R
      have hlog_le_z : Real.log (z : ℝ) ≤ (z : ℝ) :=
        (Real.log_le_sub_one_of_pos hz_pos).trans (by linarith)
      have hpow_le : (z : ℝ) ^ (Real.log (z : ℝ)) ≤ (z : ℝ) ^ z := by
        rw [← Real.rpow_natCast (z : ℝ) z]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ z)) hlog_le_z
      have hnum_le : ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) ≤
          (1 + 2 * A) * (Real.log (z : ℝ)) ^ 2 := by
        have hll_le : Real.log (Real.log (z : ℝ)) ≤ (Real.log (z : ℝ)) ^ 2 := by
          have h1 : Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ) :=
            (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlog1)).trans (by linarith)
          nlinarith
        have hsq_pos : 0 ≤ (Real.log (z : ℝ)) ^ 2 := by positivity
        nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (z : ℝ) ^ (Real.log (z : ℝ)) *
              ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) /
            ((z : ℝ) ^ (z + 1) * Real.log (Real.log (z : ℝ)))
          ≤ (z : ℝ) ^ z * ((1 + 2 * A) * (Real.log (z : ℝ)) ^ 2) /
              ((z : ℝ) ^ (z + 1) * 1) := by
            refine div_le_div₀ (by positivity) (mul_le_mul hpow_le hnum_le (by positivity)
              (by positivity)) (by positivity) ?_
            exact mul_le_mul_of_nonneg_left hll (by positivity)
        _ = (1 + 2 * A) * (Real.log (z : ℝ)) ^ 2 / (z : ℝ) := by
            rw [pow_succ, mul_one]
            have hzz : (z : ℝ) ^ z ≠ 0 := by positivity
            exact mul_div_mul_left _ _ hzz
    have hsm : Filter.Tendsto (fun z : ℕ ↦ (1 + 2 * A) * (Real.log (z : ℝ)) ^ 2 / (z : ℝ))
        Filter.atTop (nhds 0) := by
      have h : Filter.Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) / (Real.log x) ^ (2 : ℝ))
          Filter.atTop Filter.atTop := by
        refine ((tendsto_exp_mul_div_rpow_atTop 2 1 one_pos).comp Real.tendsto_log_atTop).congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        simp only [Function.comp_apply, Real.rpow_def_of_pos hx, mul_one, one_mul]
      have hm := (h.inv_tendsto_atTop.comp tendsto_natCast_atTop_atTop).const_mul (1 + 2 * A)
      rw [mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with z _
      simp only [Function.comp_apply, Pi.inv_apply, inv_div, Real.rpow_one, Real.rpow_two]
      ring
    exact squeeze_zero_norm' hev hsm
  filter_upwards [hratio.eventually (Iic_mem_nhds hδ),
    ht_llog.eventually (Filter.eventually_gt_atTop 0),
    Filter.eventually_ge_atTop 3] with z hrat hll hz3
  have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_real_of_three_le hz3R
  rw [targetThresholdX_eq_real, log_targetThresholdXReal hz3R,
    show ((z : ℝ) + 1 : ℝ) = ((z + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  constructor
  · have hnn : 0 ≤ 2 * (z : ℝ) ^ Real.log (z : ℝ) *
        ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) := by positivity
    linarith
  · rw [div_le_iff₀ (by positivity)] at hrat
    have hmul : 2 * (z : ℝ) ^ (Real.log (z : ℝ)) *
          ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) ≤
        2 * (z : ℝ) ^ (z + 1) * (δ * Real.log (Real.log (z : ℝ))) := by
      linarith
    linarith

/-- Asymptotic logarithm comparisons for `X := targetThresholdX A z`: assuming `0 ≤ A`,
1. `(log X / (2 * z^(z+1)) - (log z)^2) / log (log z) → 2 * A`,
2. `∃ C, eventually |log (log X) - z * log z| ≤ C * log z`,
3. `log (log (log X)) / log z → 1`,
4. `log (log (log (log X))) / log (log z) → 1`,
5. `iterLogRatio X / (log (log z) / log z) → 1`. -/
theorem targetThresholdX_lookup_table {A : ℝ} (hA : 0 ≤ A) :
    Filter.Tendsto (fun z : ℕ ↦
      (Real.log (targetThresholdX A z) / (2 * (z : ℝ) ^ (z + 1)) - (Real.log (z : ℝ)) ^ 2) /
        Real.log (Real.log (z : ℝ))) Filter.atTop (nhds (2 * A)) ∧
    (∃ C : ℝ, ∀ᶠ z : ℕ in Filter.atTop,
      |Real.log (Real.log (targetThresholdX A z)) - (z : ℝ) * Real.log (z : ℝ)| ≤
        C * Real.log (z : ℝ)) ∧
    Filter.Tendsto (fun z : ℕ ↦
      Real.log (Real.log (Real.log (targetThresholdX A z))) / Real.log (z : ℝ))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun z : ℕ ↦
      Real.log (Real.log (Real.log (Real.log (targetThresholdX A z)))) /
        Real.log (Real.log (z : ℝ))) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun z : ℕ ↦
      iterLogRatio (targetThresholdX A z) / (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)))
      Filter.atTop (nhds 1) := by
  have ht_llog : Filter.Tendsto (fun z : ℕ ↦ Real.log (Real.log (z : ℝ)))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun z : ℕ ↦
      (Real.log (targetThresholdX A z) / (2 * (z : ℝ) ^ (z + 1)) - (Real.log (z : ℝ)) ^ 2) /
        Real.log (Real.log (z : ℝ))) Filter.atTop (nhds (2 * A)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((targetThresholdX_log_bounds hA (by positivity : 0 < ε / 2)).and
        ((ht_llog.eventually (Filter.eventually_gt_atTop 0)).and
          (Filter.eventually_ge_atTop 3)))
    refine ⟨N, fun z hz ↦ ?_⟩
    obtain ⟨⟨hlo, hhi⟩, hll_pos, hz3⟩ := hN z hz
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have h2z_pos : (0 : ℝ) < 2 * (z : ℝ) ^ (z + 1) := by positivity
    rw [Real.dist_eq, abs_lt]
    have hlo' : 2 * A ≤
        (Real.log (targetThresholdX A z) / (2 * (z : ℝ) ^ (z + 1)) - (Real.log (z : ℝ)) ^ 2) /
          Real.log (Real.log (z : ℝ)) := by
      have hdiv : (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) ≤
          Real.log (targetThresholdX A z) / (2 * (z : ℝ) ^ (z + 1)) :=
        (le_div_iff₀ h2z_pos).mpr (by linarith)
      exact (le_div_iff₀ hll_pos).mpr (by linarith)
    have hhi' :
        (Real.log (targetThresholdX A z) / (2 * (z : ℝ) ^ (z + 1)) - (Real.log (z : ℝ)) ^ 2) /
          Real.log (Real.log (z : ℝ)) ≤ 2 * A + ε / 2 := by
      have hdiv : Real.log (targetThresholdX A z) / (2 * (z : ℝ) ^ (z + 1)) ≤
          (Real.log (z : ℝ)) ^ 2 + (2 * A + ε / 2) * Real.log (Real.log (z : ℝ)) :=
        (div_le_iff₀ h2z_pos).mpr (by linarith)
      exact (div_le_iff₀ hll_pos).mpr (by linarith)
    constructor <;> linarith
  have h_err_bounds : ∀ᶠ z : ℕ in Filter.atTop,
      (z : ℝ) * Real.log (z : ℝ) ≤ Real.log (Real.log (targetThresholdX A z)) ∧
        Real.log (Real.log (targetThresholdX A z)) ≤
          (z : ℝ) * Real.log (z : ℝ) + 4 * Real.log (z : ℝ) := by
    filter_upwards [targetThresholdX_log_bounds hA (by norm_num : (0 : ℝ) < 1),
      Filter.eventually_ge_atTop (max 3 (Nat.ceil (2 + 4 * (2 * A + 1))))] with z hXb hzbig
    have hz3 : 3 ≤ z := (le_max_left _ _).trans hzbig
    have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_real_of_three_le hz3R
    have hll_nn : 0 ≤ Real.log (Real.log (z : ℝ)) := (Real.log_pos hlog1).le
    have hz_bigR : 2 + 4 * (2 * A + 1) ≤ (z : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hzbig)
    have hlog_le_z : Real.log (z : ℝ) ≤ (z : ℝ) :=
      (Real.log_le_sub_one_of_pos hz_pos).trans (by linarith)
    have hlo : (z : ℝ) ^ z ≤ Real.log (targetThresholdX A z) := by
      have hS1 : 1 ≤ (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) := by
        have : 0 ≤ 2 * A * Real.log (Real.log (z : ℝ)) := mul_nonneg (by positivity) hll_nn
        nlinarith
      have hz_pow : (z : ℝ) ^ z ≤ 2 * (z : ℝ) ^ (z + 1) := by
        rw [pow_succ]
        nlinarith [show (0 : ℝ) < (z : ℝ) ^ z by positivity,
          show (1 : ℝ) ≤ (z : ℝ) by exact_mod_cast (by omega : 1 ≤ z)]
      have hmul := mul_le_mul hz_pow hS1 zero_le_one (by positivity)
      linarith [hXb.1]
    have hhi : Real.log (targetThresholdX A z) ≤ (z : ℝ) ^ (z + 4) := by
      have hll_le : Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ) :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlog1)).trans (by linarith)
      have hS_ub : (Real.log (z : ℝ)) ^ 2 + (2 * A + 1) * Real.log (Real.log (z : ℝ)) ≤
          (z : ℝ) ^ 3 / 2 := by
        have h1 : (Real.log (z : ℝ)) ^ 2 ≤ (z : ℝ) ^ 2 := by nlinarith
        have h2 : (2 * A + 1) * Real.log (Real.log (z : ℝ)) ≤ (2 * A + 1) * (z : ℝ) :=
          mul_le_mul_of_nonneg_left (hll_le.trans hlog_le_z) (by positivity)
        have h3 : (2 * A + 1) * (z : ℝ) ≤ (z : ℝ) ^ 2 / 4 := by nlinarith
        have hz23 : 3 * (z : ℝ) ^ 2 ≤ (z : ℝ) ^ 3 := by nlinarith
        nlinarith
      calc Real.log (targetThresholdX A z)
          ≤ 2 * (z : ℝ) ^ (z + 1) * ((z : ℝ) ^ 3 / 2) :=
            hXb.2.trans (mul_le_mul_of_nonneg_left hS_ub (by positivity))
        _ = (z : ℝ) ^ (z + 4) := by rw [show z + 4 = (z + 1) + 3 by ring, pow_add]; ring
    have hll_lo : (z : ℝ) * Real.log (z : ℝ) ≤ Real.log (Real.log (targetThresholdX A z)) := by
      have h1 := Real.log_le_log (by positivity) hlo
      rwa [Real.log_pow] at h1
    have hll_hi : Real.log (Real.log (targetThresholdX A z)) ≤
        (z : ℝ) * Real.log (z : ℝ) + 4 * Real.log (z : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast lt_of_lt_of_le (by positivity) hlo) hhi
      rw [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at h1
      linarith
    exact ⟨hll_lo, hll_hi⟩
  have h2 : ∃ C : ℝ, ∀ᶠ z : ℕ in Filter.atTop,
      |Real.log (Real.log (targetThresholdX A z)) - (z : ℝ) * Real.log (z : ℝ)| ≤
        C * Real.log (z : ℝ) := by
    refine ⟨4, ?_⟩
    filter_upwards [h_err_bounds, Filter.eventually_ge_atTop 3] with z ⟨hlo, hhi⟩ hz3
    have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
    have hlog0 : 0 ≤ Real.log (z : ℝ) :=
      (one_lt_log_real_of_three_le hz3R).le.trans' zero_le_one
    rw [abs_le]; constructor <;> linarith
  have h_log3_err : ∀ᶠ z : ℕ in Filter.atTop,
      Real.log (z : ℝ) + Real.log (Real.log (z : ℝ)) ≤
          Real.log (Real.log (Real.log (targetThresholdX A z))) ∧
        Real.log (Real.log (Real.log (targetThresholdX A z))) ≤
          Real.log (z : ℝ) + Real.log 2 + Real.log (Real.log (z : ℝ)) := by
    filter_upwards [h_err_bounds, Filter.eventually_ge_atTop 4] with z ⟨hlo, hhi⟩ hz4
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 3 ≤ z)
    have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_real_of_three_le hz3R
    have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans hlog1
    have hprod_pos : 0 < (z : ℝ) * Real.log (z : ℝ) := by positivity
    have hl := Real.log_le_log hprod_pos hlo
    rw [Real.log_mul hz_pos.ne' hlog_pos.ne'] at hl
    have hz4_le : (z : ℝ) + 4 ≤ 2 * (z : ℝ) := by
      have : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz4
      linarith
    have hhi_mul : Real.log (Real.log (targetThresholdX A z)) ≤
        (2 * (z : ℝ)) * Real.log (z : ℝ) := by
      calc Real.log (Real.log (targetThresholdX A z))
          ≤ ((z : ℝ) + 4) * Real.log (z : ℝ) := by linarith
        _ ≤ (2 * (z : ℝ)) * Real.log (z : ℝ) := by gcongr
    have hr := Real.log_le_log (hprod_pos.trans_le hlo) hhi_mul
    rw [Real.log_mul (by positivity) hlog_pos.ne', Real.log_mul two_ne_zero hz_pos.ne'] at hr
    exact ⟨hl, by linarith⟩
  have hllog_over_log : Filter.Tendsto
      (fun z : ℕ ↦ Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun y : ℝ ↦ Real.log y / y) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog2_over_log : Filter.Tendsto
      (fun z : ℕ ↦ Real.log 2 / Real.log (z : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h3 : Filter.Tendsto (fun z : ℕ ↦
      Real.log (Real.log (Real.log (targetThresholdX A z))) / Real.log (z : ℝ))
      Filter.atTop (nhds 1) := by
    have hlo_t : Filter.Tendsto (fun z : ℕ ↦
        (Real.log (z : ℝ) + Real.log (Real.log (z : ℝ))) / Real.log (z : ℝ))
        Filter.atTop (nhds 1) := by
      have ha := (tendsto_const_nhds (x := (1 : ℝ))).add hllog_over_log; rw [add_zero] at ha
      refine ha.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 3] with z hz3
      have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
      have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_real_of_three_le hz3R
      rw [add_div, div_self (zero_lt_one.trans hlog1).ne']
    have hhi_t : Filter.Tendsto (fun z : ℕ ↦
        (Real.log (z : ℝ) + Real.log 2 + Real.log (Real.log (z : ℝ))) / Real.log (z : ℝ))
        Filter.atTop (nhds 1) := by
      have ha :=
        ((tendsto_const_nhds (x := (1 : ℝ))).add hlog2_over_log).add hllog_over_log
      rw [add_zero, add_zero] at ha
      refine ha.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 3] with z hz3
      have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
      have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_real_of_three_le hz3R
      rw [add_div, add_div, div_self (zero_lt_one.trans hlog1).ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
    · filter_upwards [h_log3_err, Filter.eventually_ge_atTop 3] with z hz hz3
      have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
      have hlog_pos := zero_lt_one.trans (one_lt_log_real_of_three_le hz3R)
      exact div_le_div_of_nonneg_right hz.1 hlog_pos.le
    · filter_upwards [h_log3_err, Filter.eventually_ge_atTop 3] with z hz hz3
      have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
      have hlog_pos := zero_lt_one.trans (one_lt_log_real_of_three_le hz3R)
      exact div_le_div_of_nonneg_right hz.2 hlog_pos.le
  have h4 : Filter.Tendsto (fun z : ℕ ↦
      Real.log (Real.log (Real.log (Real.log (targetThresholdX A z)))) /
        Real.log (Real.log (z : ℝ))) Filter.atTop (nhds 1) := by
    have hlo_t : Filter.Tendsto (fun z : ℕ ↦
        Real.log (Real.log (z : ℝ)) / Real.log (Real.log (z : ℝ))) Filter.atTop (nhds 1) := by
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [ht_llog.eventually (Filter.eventually_gt_atTop 0)] with z hll
      exact (div_self hll.ne').symm
    have hhi_t : Filter.Tendsto (fun z : ℕ ↦
        Real.log (2 * Real.log (z : ℝ)) / Real.log (Real.log (z : ℝ))) Filter.atTop (nhds 1) := by
      have h2 := (tendsto_const_nhds (x := Real.log 2)).div_atTop ht_llog
      have ha := h2.add (tendsto_const_nhds (x := (1 : ℝ))); rw [zero_add] at ha
      refine ha.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 3,
        ht_llog.eventually (Filter.eventually_gt_atTop 0)] with z hz3 hll
      have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
      have hlog_pos := zero_lt_one.trans (one_lt_log_real_of_three_le hz3R)
      rw [Real.log_mul two_ne_zero hlog_pos.ne', add_div, div_self hll.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
    · filter_upwards [h_log3_err, ht_llog.eventually (Filter.eventually_gt_atTop 0),
        Filter.eventually_ge_atTop 3] with z hz hll hz3
      have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
      have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_real_of_three_le hz3R
      have hle : Real.log (z : ℝ) ≤ Real.log (Real.log (Real.log (targetThresholdX A z))) := by
        linarith [hz.1]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (zero_lt_one.trans hlog1) hle) hll.le
    · filter_upwards [h_log3_err, ht_llog.eventually (Filter.eventually_gt_atTop 0),
        Filter.eventually_ge_atTop 3] with z hz hll hz3
      have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
      have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_real_of_three_le hz3R
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hll_le : Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (zero_lt_one.trans hlog1)
      have hle : Real.log (Real.log (Real.log (targetThresholdX A z))) ≤ 2 * Real.log (z : ℝ) := by
        linarith [hz.2]
      have h3_pos : 0 < Real.log (Real.log (Real.log (targetThresholdX A z))) := by
        linarith [hz.1]
      exact div_le_div_of_nonneg_right (Real.log_le_log h3_pos hle) hll.le
  have h5 : Filter.Tendsto (fun z : ℕ ↦
      iterLogRatio (targetThresholdX A z) / (Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)))
      Filter.atTop (nhds 1) := by
    have hdiv := h4.div h3 one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3,
      ht_llog.eventually (Filter.eventually_gt_atTop 0)] with z hz3 hll
    have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
    have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_real_of_three_le hz3R
    simp only [Pi.div_apply, iterLogRatio_def]
    field_simp [hll.ne', (zero_lt_one.trans hlog1).ne']
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma primeP_log_step4 {X : ℝ} {z : ℕ} {C ε' ε : ℝ}
    (hε' : 0 < ε') (hε'ε : ε' ≤ ε) (hz3 : 3 ≤ z)
    (hX_pos : 0 < X) (hlogX_gt1 : 1 < Real.log X)
    (hlog2X_ge : (z : ℝ) * Real.log (z : ℝ) ≤ Real.log (Real.log X))
    (hlog3X_ge : Real.log (z : ℝ) ≤ Real.log (Real.log (Real.log X)))
    (hllog_err : |Real.log (Real.log X) - (z : ℝ) * Real.log (z : ℝ)| ≤ C * Real.log (z : ℝ))
    (hC_le : C ≤ (z : ℝ))
    (h18e : (18 : ℝ) * (Real.log (z : ℝ)) ^ 2 ≤ ε' * (z : ℝ) * Real.log (z : ℝ)) :
    X ^ ((Real.log (Real.log X)) ^ (2 * Real.log (Real.log (Real.log X))) / Real.log X) ≤
      X ^ (1 / (Real.log X) ^ (1 - ε)) := by
  have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_real_of_three_le hz3R
  have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans hlog1
  have hlogX_pos : 0 < Real.log X := zero_lt_one.trans hlogX_gt1
  have hX_ge1 : (1 : ℝ) ≤ X := by
    have h := Real.exp_le_exp.mpr hlogX_pos.le
    rwa [Real.exp_zero, Real.exp_log hX_pos] at h
  refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
  have hpow_le_rpow : (Real.log (Real.log X)) ^ (2 * Real.log (Real.log (Real.log X))) ≤
      (Real.log X) ^ ε' := by
    have hll_pos : 0 < Real.log (Real.log X) := by nlinarith
    have h1 : (Real.log (Real.log X)) ^ (2 * Real.log (Real.log (Real.log X))) =
        Real.exp (2 * (Real.log (Real.log (Real.log X))) ^ 2) := by
      rw [Real.rpow_def_of_pos hll_pos]; congr 1; ring
    have h2 : (Real.log X) ^ ε' = Real.exp (ε' * Real.log (Real.log X)) := by
      rw [Real.rpow_def_of_pos hlogX_pos, mul_comm]
    rw [h1, h2, Real.exp_le_exp]
    have hll_le_sq : Real.log (Real.log X) ≤ 2 * (z : ℝ) ^ 2 := by
      have hlog_le_z : Real.log (z : ℝ) ≤ (z : ℝ) :=
        (Real.log_le_sub_one_of_pos hz_pos).trans (by linarith)
      have hdiff_le : Real.log (Real.log X) - (z : ℝ) * Real.log (z : ℝ) ≤
          C * Real.log (z : ℝ) := (abs_le.mp hllog_err).2
      have hCz : C * Real.log (z : ℝ) ≤ (z : ℝ) * Real.log (z : ℝ) :=
        mul_le_mul_of_nonneg_right hC_le hlog_pos.le
      have h2z : 2 * ((z : ℝ) * Real.log (z : ℝ)) ≤ 2 * (z : ℝ) ^ 2 := by nlinarith
      linarith
    have hlll_pos : 0 < Real.log (Real.log (Real.log X)) := by linarith
    have hlog3_le : Real.log (Real.log (Real.log X)) ≤ 3 * Real.log (z : ℝ) := by
      have hl := Real.log_le_log hll_pos hll_le_sq
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow, Nat.cast_ofNat] at hl
      have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
      linarith
    have hsq_le : 2 * (Real.log (Real.log (Real.log X))) ^ 2 ≤
        18 * (Real.log (z : ℝ)) ^ 2 := by
      have h3 : (Real.log (Real.log (Real.log X))) ^ 2 ≤ (3 * Real.log (z : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlll_pos.le hlog3_le 2
      linarith
    have hε_le : ε' * ((z : ℝ) * Real.log (z : ℝ)) ≤ ε' * Real.log (Real.log X) :=
      mul_le_mul_of_nonneg_left hlog2X_ge hε'.le
    linarith
  have hdiv_le : (Real.log (Real.log X)) ^ (2 * Real.log (Real.log (Real.log X))) / Real.log X ≤
      1 / (Real.log X) ^ (1 - ε') := by
    have h_eq : (Real.log X) ^ ε' / Real.log X = 1 / (Real.log X) ^ (1 - ε') := by
      rw [div_eq_div_iff hlogX_pos.ne' (Real.rpow_pos_of_pos hlogX_pos _).ne', one_mul,
        ← Real.rpow_add hlogX_pos, show ε' + (1 - ε') = 1 by ring, Real.rpow_one]
    exact (div_le_div_of_nonneg_right hpow_le_rpow hlogX_pos.le).trans_eq h_eq
  have hden_le : (Real.log X) ^ (1 - ε) ≤ (Real.log X) ^ (1 - ε') :=
    Real.rpow_le_rpow_of_exponent_le hlogX_gt1.le (by linarith)
  exact hdiv_le.trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlogX_pos _) hden_le)

/-- Asymptotic comparison of `constructedPrimeP A z ν a` against `X := targetThresholdX A z`:
under `2 ≤ A`, `HeathBrownWeakBoundAt A l₀`, `1 ≤ ν`, `a ≠ 0`, `Nat.Coprime a.natAbs ν`, and
`0 < ε`, eventually `(constructedPrimeP A z ν a : ℝ) ≤ exp(2 * z^(log z) * (log^2 z + 2A log
log z))`, bounded sequentially by `exp((log log X)^(2 log log log X))`,
`X^((log log X)^(2 log log log X) / log X)`, and `X^(1 / (log X)^(1 - ε))`. -/
theorem eventually_constructedPrimeP_le_targetThresholdX_inv_log {A : ℝ} {l₀ ν : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν)
    (ha : a ≠ 0) (haν : Nat.Coprime a.natAbs ν) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let X := targetThresholdX A z
      (constructedPrimeP A z ν a : ℝ) ≤
          Real.exp (2 * (z : ℝ) ^ (Real.log (z : ℝ)) *
            ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) ∧
        Real.exp (2 * (z : ℝ) ^ (Real.log (z : ℝ)) *
            ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) ≤
          Real.exp ((Real.log (Real.log X)) ^ (2 * Real.log (Real.log (Real.log X)))) ∧
        Real.exp ((Real.log (Real.log X)) ^ (2 * Real.log (Real.log (Real.log X)))) =
          X ^ ((Real.log (Real.log X)) ^ (2 * Real.log (Real.log (Real.log X))) / Real.log X) ∧
        X ^ ((Real.log (Real.log X)) ^ (2 * Real.log (Real.log (Real.log X))) / Real.log X) ≤
          X ^ (1 / (Real.log X) ^ (1 - ε)) := by
  have ht_llog : Filter.Tendsto (fun z : ℕ ↦ Real.log (Real.log (z : ℝ)))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have h1_ratio : ∀ᶠ z : ℕ in Filter.atTop,
      (3 : ℝ) * (z : ℝ) ^ (-(2 * Real.log (Real.log (z : ℝ)))) ≤ 2 := by
    have hev : ∀ᶠ z : ℕ in Filter.atTop,
        (z : ℝ) ^ (2 * Real.log (Real.log (z : ℝ))) ≥ 3 / 2 := by
      filter_upwards [Filter.eventually_ge_atTop 3,
        ht_llog.eventually (Filter.eventually_ge_atTop 1)] with z hz3 hll
      have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
      calc (3 / 2 : ℝ) ≤ (z : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
        _ ≤ (z : ℝ) ^ (2 * Real.log (Real.log (z : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    filter_upwards [hev, Filter.eventually_ge_atTop 3] with z hz _
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    rw [Real.rpow_neg hz_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hz_pos _)]
    linarith
  have h2_poly : ∀ᶠ z : ℕ in Filter.atTop,
      2 * ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) ≤
        (z : ℝ) ^ (Real.log (z : ℝ)) := by
    have hsm : Filter.Tendsto (fun z : ℕ ↦
        2 * ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) /
          (z : ℝ) ^ (Real.log (z : ℝ))) Filter.atTop (nhds 0) := by
      have hev : ∀ᶠ z : ℕ in Filter.atTop,
          ‖2 * ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) /
            (z : ℝ) ^ (Real.log (z : ℝ))‖ ≤
            2 * (1 + 2 * A) * (Real.log (z : ℝ)) ^ 2 / (z : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 3,
          ht_llog.eventually (Filter.eventually_ge_atTop 0)] with z hz3 _
        have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
        have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
        have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_real_of_three_le hz3R
        have hz_le : (z : ℝ) ≤ (z : ℝ) ^ (Real.log (z : ℝ)) :=
          (Real.rpow_one (z : ℝ)).symm.le.trans
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ z)) hlog1.le)
        have hll_le : Real.log (Real.log (z : ℝ)) ≤ (Real.log (z : ℝ)) ^ 2 := by
          have h1 : Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ) :=
            (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlog1)).trans (by linarith)
          nlinarith
        have hnum_le : 2 * ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) ≤
            2 * (1 + 2 * A) * (Real.log (z : ℝ)) ^ 2 := by nlinarith
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact div_le_div₀ (by positivity) hnum_le hz_pos hz_le
      have ht_log_div : Filter.Tendsto (fun z : ℕ ↦
          2 * (1 + 2 * A) * (Real.log (z : ℝ)) ^ 2 / (z : ℝ)) Filter.atTop (nhds 0) := by
        have h : Filter.Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) / (Real.log x) ^ (2 : ℝ))
            Filter.atTop Filter.atTop := by
          refine ((tendsto_exp_mul_div_rpow_atTop 2 1 one_pos).comp
            Real.tendsto_log_atTop).congr' ?_
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
          simp only [Function.comp_apply, Real.rpow_def_of_pos hx, mul_one, one_mul]
        have hm := (h.inv_tendsto_atTop.comp tendsto_natCast_atTop_atTop).const_mul
          (2 * (1 + 2 * A))
        rw [mul_zero] at hm
        refine hm.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with z _
        simp only [Function.comp_apply, Pi.inv_apply, inv_div, Real.rpow_one, Real.rpow_two]
        ring
      exact squeeze_zero_norm' hev ht_log_div
    filter_upwards [hsm.eventually (Iic_mem_nhds one_pos),
      Filter.eventually_ge_atTop 3] with z hz _
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    rwa [div_le_one (Real.rpow_pos_of_pos hz_pos _)] at hz
  set ε' : ℝ := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have h18_exp : ∀ᶠ z : ℕ in Filter.atTop,
      (18 : ℝ) * (Real.log (z : ℝ)) ^ 2 ≤ ε' * (z : ℝ) * Real.log (z : ℝ) := by
    have hsm : Filter.Tendsto (fun z : ℕ ↦ 18 * Real.log (z : ℝ) / (z : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hm := (h1.comp tendsto_natCast_atTop_atTop).const_mul 18
      rw [mul_zero] at hm
      exact hm.congr' (by filter_upwards with z; simp only [Function.comp_apply]; ring)
    filter_upwards [hsm.eventually (Iic_mem_nhds hε'),
      Filter.eventually_ge_atTop 3] with z hz hz3
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
    have hlog_pos := zero_lt_one.trans (one_lt_log_real_of_three_le hz3R)
    rw [div_le_iff₀ hz_pos] at hz
    nlinarith
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨C, hC_spec⟩ := (targetThresholdX_lookup_table hA0).2.1
  filter_upwards [eventually_constructedPrimeP_spec hA hHB hν ha haν (by norm_num : (0 : ℝ) < 1),
    targetThresholdX_log_bounds hA0 (by norm_num : (0 : ℝ) < 1),
    h1_ratio, h2_poly, h18_exp, hC_spec,
    Filter.eventually_ge_atTop (max 16 (Nat.ceil (max C 0) + 1))]
    with z hP hXb hratio hpoly h18e hllog_err hzbig
  obtain ⟨_, _, _, _, _, _, hP_le⟩ := hP
  let X := targetThresholdX A z
  have hz3 : 3 ≤ z := by have : 16 ≤ z := (le_max_left _ _).trans hzbig; omega
  have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_real_of_three_le hz3R
  have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans hlog1
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := Real.log_pos hlog1
  have hX_pos : 0 < X := by
    dsimp [X]; rw [targetThresholdX_eq_real]; exact targetThresholdXReal_pos hz_pos
  have hlogX_gt1 : 1 < Real.log X := by
    have h1 : 1 ≤ (z : ℝ) ^ (z + 1) := by exact_mod_cast one_le_pow₀ hz1
    have h2 : 1 < (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) := by
      have : 0 ≤ 2 * A * Real.log (Real.log (z : ℝ)) := by positivity
      nlinarith
    have h3 : (2 : ℝ) < 2 * (z : ℝ) ^ (z + 1) *
        ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) := by nlinarith
    have hX_lb := hXb.1
    change 2 * (z : ℝ) ^ (z + 1) *
        ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) ≤ Real.log X at hX_lb
    linarith
  have hstep1 : (constructedPrimeP A z ν a : ℝ) ≤
      Real.exp (2 * (z : ℝ) ^ (Real.log (z : ℝ)) *
        ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) := by
    refine hP_le.trans (Real.exp_le_exp.mpr ?_)
    have hsplit : (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) =
        (z : ℝ) ^ (Real.log (z : ℝ)) * (z : ℝ) ^ (-(2 * Real.log (Real.log (z : ℝ)))) := by
      rw [sub_eq_add_neg, Real.rpow_add hz_pos]
    rw [hsplit]
    have h32 : (2 + 1 : ℝ) * (z : ℝ) ^ (-(2 * Real.log (Real.log (z : ℝ)))) ≤ 2 := by linarith
    have hS0 : 0 ≤ (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) := by positivity
    calc (2 + 1) * ((z : ℝ) ^ Real.log (z : ℝ) *
              (z : ℝ) ^ (-(2 * Real.log (Real.log (z : ℝ))))) *
            ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))
        = ((2 + 1) * (z : ℝ) ^ (-(2 * Real.log (Real.log (z : ℝ))))) *
            ((z : ℝ) ^ Real.log (z : ℝ) *
              ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) := by ring
      _ ≤ 2 * ((z : ℝ) ^ Real.log (z : ℝ) *
              ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) := by
          gcongr
      _ = 2 * (z : ℝ) ^ Real.log (z : ℝ) *
            ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) := by ring
  have hzz_le_logX : (z : ℝ) ^ z ≤ Real.log X := by
    have hS1 : 1 ≤ (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) := by
      have : 0 ≤ 2 * A * Real.log (Real.log (z : ℝ)) := by positivity
      nlinarith
    have hpow : (z : ℝ) ^ z ≤ 2 * (z : ℝ) ^ (z + 1) := by
      rw [pow_succ]; nlinarith [show (0 : ℝ) < (z : ℝ) ^ z by positivity]
    have hmul := mul_le_mul hpow hS1 zero_le_one (by positivity)
    have hX_lb := hXb.1
    change 2 * (z : ℝ) ^ (z + 1) *
        ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) ≤ Real.log X at hX_lb
    linarith
  have hlog2X_ge : (z : ℝ) * Real.log (z : ℝ) ≤ Real.log (Real.log X) := by
    have h := Real.log_le_log (by positivity) hzz_le_logX
    rwa [Real.log_pow] at h
  have hlog3X_ge : Real.log (z : ℝ) ≤ Real.log (Real.log (Real.log X)) := by
    have h1 := Real.log_le_log (by positivity) hlog2X_ge
    rw [Real.log_mul hz_pos.ne' hlog_pos.ne'] at h1
    linarith
  have hstep2 : Real.exp (2 * (z : ℝ) ^ (Real.log (z : ℝ)) *
        ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) ≤
      Real.exp ((Real.log (Real.log X)) ^ (2 * Real.log (Real.log (Real.log X)))) := by
    refine Real.exp_le_exp.mpr ?_
    have hpow2 : (z : ℝ) ^ (2 * Real.log (z : ℝ)) =
        (z : ℝ) ^ (Real.log (z : ℝ)) * (z : ℝ) ^ (Real.log (z : ℝ)) := by
      rw [← Real.rpow_add hz_pos]; congr 1; ring
    have h1 : 2 * (z : ℝ) ^ (Real.log (z : ℝ)) *
          ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) ≤
        (z : ℝ) ^ (2 * Real.log (z : ℝ)) := by
      rw [hpow2]
      calc 2 * (z : ℝ) ^ Real.log (z : ℝ) *
              ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))
          = (z : ℝ) ^ Real.log (z : ℝ) *
              (2 * ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) := by ring
        _ ≤ (z : ℝ) ^ Real.log (z : ℝ) * (z : ℝ) ^ Real.log (z : ℝ) := by gcongr
    have h2 : (z : ℝ) ^ (2 * Real.log (z : ℝ)) ≤
        (Real.log (Real.log X)) ^ (2 * Real.log (Real.log (Real.log X))) := by
      calc (z : ℝ) ^ (2 * Real.log (z : ℝ))
          ≤ (Real.log (Real.log X)) ^ (2 * Real.log (z : ℝ)) :=
            Real.rpow_le_rpow hz_pos.le (by nlinarith) (by positivity)
        _ ≤ (Real.log (Real.log X)) ^ (2 * Real.log (Real.log (Real.log X))) :=
            Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
    exact h1.trans h2
  have hstep3 : Real.exp ((Real.log (Real.log X)) ^ (2 * Real.log (Real.log (Real.log X)))) =
      X ^ ((Real.log (Real.log X)) ^ (2 * Real.log (Real.log (Real.log X))) / Real.log X) := by
    rw [Real.rpow_def_of_pos hX_pos, mul_div_cancel₀ _ (zero_lt_one.trans hlogX_gt1).ne']
  have hC_le : C ≤ (z : ℝ) := by
    have hceil : (Nat.ceil (max C 0) : ℝ) + 1 ≤ (z : ℝ) := by
      exact_mod_cast (le_max_right 16 _).trans hzbig
    linarith [Nat.le_ceil (max C 0), le_max_left C 0]
  have hstep4 :
      X ^ ((Real.log (Real.log X)) ^ (2 * Real.log (Real.log (Real.log X))) / Real.log X) ≤
        X ^ (1 / (Real.log X) ^ (1 - ε)) :=
    primeP_log_step4 hε' (min_le_left ε (1 / 2)) hz3 hX_pos hlogX_gt1 hlog2X_ge hlog3X_ge
      hllog_err hC_le h18e
  exact ⟨hstep1, hstep2, hstep3, hstep4⟩

/-- Both `modulusL₁ A z` and `modulusL₂ A z` are eventually at least `2`. -/
theorem eventually_two_le_modulusL {A : ℝ} {l₀ : ℕ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) :
    ∀ᶠ z : ℕ in Filter.atTop, 2 ≤ modulusL₁ A z ∧ 2 ≤ modulusL₂ A z := by
  filter_upwards [eventually_card_primeSetQ_eq hA hHB,
    eventually_subsetTargetCard_bounds (by norm_num : (0 : ℝ) < 1 / 2),
    Filter.eventually_ge_atTop 3] with z hQc hW _
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hcard1 : 0 < (primeSetQ₁ A z).card := by
    have : (0 : ℝ) < ((primeSetQ₁ A z).card : ℝ) := by
      rw [hQc.1]; exact lt_of_lt_of_le (Real.rpow_pos_of_pos hz_pos _) hW.1
    exact_mod_cast this
  have hcard2 : 0 < (primeSetQ₂ A z).card := by
    have : (0 : ℝ) < ((primeSetQ₂ A z).card : ℝ) := by
      rw [hQc.2]; exact lt_of_lt_of_le (Real.rpow_pos_of_pos hz_pos _) hW.1
    exact_mod_cast this
  obtain ⟨q₁, hq₁⟩ := Finset.card_pos.mp hcard1
  obtain ⟨q₂, hq₂⟩ := Finset.card_pos.mp hcard2
  have hq₁_p : q₁.Prime := prime_of_mem_smoothPrimeSet (primeSetQ₁_subset A z hq₁)
  have hq₂_p : q₂.Prime := prime_of_mem_smoothPrimeSet (primeSetQ₂_subset A z hq₂)
  have hq₁_dvd : q₁ ∣ modulusL₁ A z := by rw [modulusL₁_def]; exact Finset.dvd_prod_of_mem _ hq₁
  have hq₂_dvd : q₂ ∣ modulusL₂ A z := by rw [modulusL₂_def]; exact Finset.dvd_prod_of_mem _ hq₂
  exact ⟨hq₁_p.two_le.trans (Nat.le_of_dvd (modulusL₁_pos A z) hq₁_dvd),
    hq₂_p.two_le.trans (Nat.le_of_dvd (modulusL₂_pos A z) hq₂_dvd)⟩

/-- Super-exponential step growth of `targetThresholdX`: for every `A ≥ 0` and every integer
`y ≥ 3`, `(y : ℝ) ^ (y ^ 2) * targetThresholdX A y < targetThresholdX A (y + 1) - targetThresholdX
A y`. -/
theorem targetThresholdX_diff_gt_of_three_le {A : ℝ} (hA : 0 ≤ A) {y : ℕ} (hy : 3 ≤ y) :
    (y : ℝ) ^ (y ^ 2) * targetThresholdX A y <
      targetThresholdX A (y + 1) - targetThresholdX A y := by
  have hy3 : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
  have hy1_pos : (0 : ℝ) < ((y + 1 : ℕ) : ℝ) := by positivity
  have hy_lt : (y : ℝ) < ((y + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hlog_y : 1 < Real.log (y : ℝ) := one_lt_log_real_of_three_le hy3
  have hlog_y1 : 1 < Real.log ((y + 1 : ℕ) : ℝ) :=
    one_lt_log_real_of_three_le (by push_cast; linarith)
  have hll_y : 0 < Real.log (Real.log (y : ℝ)) := Real.log_pos hlog_y
  set Sy : ℝ := (Real.log (y : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (y : ℝ))
  set Sy1 : ℝ :=
    (Real.log ((y + 1 : ℕ) : ℝ)) ^ 2 + 2 * A * Real.log (Real.log ((y + 1 : ℕ) : ℝ))
  have hSy1_ge : 1 < Sy := by
    have : 0 ≤ 2 * A * Real.log (Real.log (y : ℝ)) := by positivity
    dsimp [Sy]; nlinarith
  have hSy_le : Sy ≤ Sy1 := by
    have hlog_le : Real.log (y : ℝ) ≤ Real.log ((y + 1 : ℕ) : ℝ) :=
      Real.log_le_log hy_pos hy_lt.le
    have hsq : (Real.log (y : ℝ)) ^ 2 ≤ (Real.log ((y + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
    have hll_le : Real.log (Real.log (y : ℝ)) ≤ Real.log (Real.log ((y + 1 : ℕ) : ℝ)) :=
      Real.log_le_log (zero_lt_one.trans hlog_y) hlog_le
    have h2A : 2 * A * Real.log (Real.log (y : ℝ)) ≤
        2 * A * Real.log (Real.log ((y + 1 : ℕ) : ℝ)) := by gcongr
    dsimp [Sy, Sy1]; linarith
  have hterm2_le : 2 * (y : ℝ) ^ (Real.log (y : ℝ)) * Sy ≤
      2 * ((y + 1 : ℕ) : ℝ) ^ (Real.log ((y + 1 : ℕ) : ℝ)) * Sy1 := by
    have hp : (y : ℝ) ^ (Real.log (y : ℝ)) ≤
        ((y + 1 : ℕ) : ℝ) ^ (Real.log ((y + 1 : ℕ) : ℝ)) := by
      calc (y : ℝ) ^ (Real.log (y : ℝ))
          ≤ ((y + 1 : ℕ) : ℝ) ^ (Real.log (y : ℝ)) :=
            Real.rpow_le_rpow hy_pos.le hy_lt.le (zero_lt_one.trans hlog_y).le
        _ ≤ ((y + 1 : ℕ) : ℝ) ^ (Real.log ((y + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith)
              (Real.log_le_log hy_pos hy_lt.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) hSy_le
      (by linarith) (by positivity)
  have hpow_ge3 : 3 * (y : ℝ) ^ (y + 1) ≤ ((y + 1 : ℕ) : ℝ) ^ ((y : ℝ) + 2) := by
    have h1 : (y : ℝ) ^ (y + 2) ≤ ((y + 1 : ℕ) : ℝ) ^ ((y : ℝ) + 2) := by
      calc (y : ℝ) ^ (y + 2)
          = (y : ℝ) ^ ((y : ℝ) + 2) := by
            rw [← Real.rpow_natCast (y : ℝ) (y + 2)]; push_cast; rfl
        _ ≤ ((y + 1 : ℕ) : ℝ) ^ ((y : ℝ) + 2) :=
            Real.rpow_le_rpow hy_pos.le hy_lt.le (by positivity)
    have h2 : 3 * (y : ℝ) ^ (y + 1) ≤ (y : ℝ) ^ (y + 2) := by
      have hpow : (y : ℝ) ^ (y + 2) = (y : ℝ) ^ (y + 1) * (y : ℝ) := by
        rw [show y + 2 = (y + 1) + 1 by ring, pow_succ]
      have : 0 ≤ (y : ℝ) ^ (y + 1) := by positivity
      nlinarith
    exact h2.trans h1
  have hlog_diff_ge : 4 * (y : ℝ) ^ 4 ≤
      Real.log (targetThresholdX A (y + 1)) - Real.log (targetThresholdX A y) := by
    rw [targetThresholdX_eq_real, targetThresholdX_eq_real, log_targetThresholdXReal hy3,
      log_targetThresholdXReal (by push_cast; linarith)]
    have hcast1 : ((y + 1 : ℕ) : ℝ) + 1 = (y : ℝ) + 2 := by push_cast; ring
    have hcasty : (y : ℝ) ^ ((y : ℝ) + 1) = (y : ℝ) ^ (y + 1) := by
      rw [← Real.rpow_natCast (y : ℝ) (y + 1)]; push_cast; rfl
    rw [hcast1, hcasty]
    have hpow4 : (y : ℝ) ^ 4 ≤ (y : ℝ) ^ (y + 1) := by
      exact_mod_cast (Nat.pow_le_pow_right (by omega : 1 ≤ y) (by omega : 4 ≤ y + 1))
    have hterm1_ge : 4 * (y : ℝ) ^ (y + 1) ≤
        2 * ((y + 1 : ℕ) : ℝ) ^ ((y : ℝ) + 2) * Sy1 - 2 * (y : ℝ) ^ (y + 1) * Sy := by
      have hmid : 2 * (3 * (y : ℝ) ^ (y + 1)) * Sy ≤
          2 * ((y + 1 : ℕ) : ℝ) ^ ((y : ℝ) + 2) * Sy1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_ge3 (by norm_num)) hSy_le
          (by linarith) (by positivity)
      have hpos_pow : 0 ≤ (y : ℝ) ^ (y + 1) := by positivity
      nlinarith
    linarith
  have hlog_lhs_lt : Real.log ((y : ℝ) ^ (y ^ 2) + 1) < 4 * (y : ℝ) ^ 4 := by
    have hlog_le : Real.log ((y : ℝ) ^ (y ^ 2) + 1) ≤ 1 + (y : ℝ) ^ 2 * (y : ℝ) := by
      have hy_pow_ge1 : (1 : ℝ) ≤ (y : ℝ) ^ (y ^ 2) := by
        exact_mod_cast one_le_pow₀ (by omega : 1 ≤ y)
      have h1 : Real.log ((y : ℝ) ^ (y ^ 2) + 1) ≤ Real.log (2 * (y : ℝ) ^ (y ^ 2)) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow, Nat.cast_pow] at h1
      have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
      have hlog_le_y : Real.log (y : ℝ) ≤ (y : ℝ) :=
        (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
      nlinarith [show (0 : ℝ) ≤ (y : ℝ) ^ 2 by positivity]
    have hy2 : (y : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith
    have hy34 : (y : ℝ) ^ 2 * (y : ℝ) ≤ (y : ℝ) ^ 4 := by nlinarith
    have hy4_big : 1 < (y : ℝ) ^ 4 := by nlinarith
    linarith
  have hXy_pos : 0 < targetThresholdX A y := by
    rw [targetThresholdX_eq_real]; exact targetThresholdXReal_pos hy_pos
  have hXy1_pos : 0 < targetThresholdX A (y + 1) := by
    rw [targetThresholdX_eq_real]; exact targetThresholdXReal_pos hy1_pos
  have hX_lt : ((y : ℝ) ^ (y ^ 2) + 1) * targetThresholdX A y < targetThresholdX A (y + 1) := by
    rw [← Real.log_lt_log_iff (mul_pos (by positivity) hXy_pos) hXy1_pos,
      Real.log_mul (by positivity) hXy_pos.ne']
    linarith
  linarith

end Papers.arxiv_2607_02738

end
