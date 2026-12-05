module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghana Bhat, Enrico Carlini,
   Shreedevi K. Masuti, Ronnie Sebastian, "Waring rank of certain complete intersection forms",
   arXiv:2610.18346 (v1), https://arxiv.org/abs/2610.18346. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18346.BinaryBinomialWaringRank
public import Papers.arxiv_2610_18346.BinaryFormProductsRank

import PaperLib.RingTheory.Regular.Permutability
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Waring Rank of Multivariate Complete-Intersection Binomial Forms

Section 4.3 of Bhat–Carlini–Masuti–Sebastian (`arXiv:2610.18346v1`): apolar annihilators of
multivariate complete-intersection binomial forms (`\label{Thm:BinomialAnnihilator}`), disjoint-tail
monomial decomposition (`\label{EQ:SumofPerp}`), and Waring rank of complete-intersection
binomials (`\label{Thm:BinomialRank}`).

## Main declarations

* `Papers.«arxiv-2610.18346».multivariateBinomial`,
  `Papers.«arxiv-2610.18346».binomialQuotient`,
  `Papers.«arxiv-2610.18346».binomialMinRatio`,
  `Papers.«arxiv-2610.18346».binomialA0`, `Papers.«arxiv-2610.18346».binomialA1`,
  `Papers.«arxiv-2610.18346».binomialQuasiMonomialGen`,
  `Papers.«arxiv-2610.18346».not_mem_apolarAnnihilator_unrescaled_binomial_witness`,
  `Papers.«arxiv-2610.18346».apolarAnnihilator_multivariateBinomial`.
* `Papers.«arxiv-2610.18346».extendWithTailMonomial`,
  `Papers.«arxiv-2610.18346».apolarAnnihilator_mul_tailMonomial`,
  `Papers.«arxiv-2610.18346».fullBinomialForm`,
  `Papers.«arxiv-2610.18346».binomialRankTrueLambda`,
  `Papers.«arxiv-2610.18346».binomialRankTailMin`,
  `Papers.«arxiv-2610.18346».waringRank_binomial_completeIntersection`,
  `Papers.«arxiv-2610.18346».waringRank_binomial_completeIntersection_of_squarefree`,
  `Papers.«arxiv-2610.18346».waringRank_binomial_completeIntersection_all`.

## Source correspondence

* `main.tex` (`arXiv:2610.18346v1`), Section 4.3:
  * `\label{Thm:BinomialAnnihilator}` (lines 488–498): `multivariateBinomial`,
    `binomialQuotient`, `binomialMinRatio`, `binomialQuasiMonomialGen`,
    `apolarAnnihilator_multivariateBinomial`.
  * `\label{EQ:SumofPerp}` & `\label{Thm:BinomialRank}` (lines 368–370, 504–533):
    `extendWithTailMonomial`, `apolarAnnihilator_mul_tailMonomial`, `fullBinomialForm`,
    `binomialRankTrueLambda`, `binomialRankTailMin`,
    `waringRank_binomial_completeIntersection`,
    `waringRank_binomial_completeIntersection_of_squarefree`,
    `waringRank_binomial_completeIntersection_all`.
-/

@[expose] public section

namespace Papers.arxiv_2610_18346

open Finset MvPolynomial RingTheory.Sequence

attribute [local instance] MvPolynomial.gradedAlgebra

section MultivariateBinomialAnnihilator

/-- The multivariate binomial form
`x_0^{a_0} ⋯ x_k^{a_k} (x_0^{b_0} - x_1^{b_1} ⋯ x_k^{b_k})` in `R[x_0, ..., x_k]`. -/
noncomputable def multivariateBinomial {k : ℕ} (R : Type*) [CommRing R]
    (a b : Fin (k + 1) → ℕ) : MvPolynomial (Fin (k + 1)) R :=
  (∏ i : Fin (k + 1), X i ^ a i) * (X 0 ^ b 0 - ∏ i : Fin k, X i.succ ^ b i.succ)

/-- Definitional expansion of `multivariateBinomial`. -/
theorem multivariateBinomial_def {k : ℕ} (R : Type*) [CommRing R] (a b : Fin (k + 1) → ℕ) :
    multivariateBinomial R a b =
      (∏ i : Fin (k + 1), X i ^ a i) * (X 0 ^ b 0 - ∏ i : Fin k, X i.succ ^ b i.succ) := rfl

/-- The quotient `q = ⌊(a_0 + 1) / b_0⌋`. -/
def binomialQuotient {k : ℕ} (a b : Fin (k + 1) → ℕ) : ℕ :=
  (a 0 + 1) / b 0

/-- The minimum ratio `m = min { ⌊a_i / b_i⌋ | 1 ≤ i ≤ k }` for `k ≥ 2`. -/
def binomialMinRatio {k : ℕ} (hk : 2 ≤ k) (a b : Fin (k + 1) → ℕ) : ℕ :=
  Finset.univ.inf' (@Finset.univ_nonempty (Fin k) _ ⟨⟨0, by omega⟩⟩)
    fun i : Fin k ↦ a i.succ / b i.succ

/-- Definitional expansion of `binomialMinRatio`. -/
theorem binomialMinRatio_def {k : ℕ} (hk : 2 ≤ k) (a b : Fin (k + 1) → ℕ) :
    binomialMinRatio hk a b =
      Finset.univ.inf' (@Finset.univ_nonempty (Fin k) _ ⟨⟨0, by omega⟩⟩)
        fun i : Fin k ↦ a i.succ / b i.succ := rfl

/-- The leading falling-factorial weight
`A_0 = (a_0 + b_0)^{\underline{b_0}} = (a_0 + b_0)! / a_0!`. -/
def binomialA0 {k : ℕ} (a b : Fin (k + 1) → ℕ) : ℕ :=
  (a 0 + b 0).descFactorial (b 0)

/-- Definitional expansion of `binomialA0`. -/
theorem binomialA0_def {k : ℕ} (a b : Fin (k + 1) → ℕ) :
    binomialA0 a b = (a 0 + b 0).descFactorial (b 0) := rfl

/-- The tail falling-factorial product
`A_1 = ∏_{i=1}^k (a_i + b_i)^{\underline{b_i}} = ∏_{i=1}^k (a_i + b_i)! / a_i!`. -/
def binomialA1 {k : ℕ} (a b : Fin (k + 1) → ℕ) : ℕ :=
  ∏ i : Fin k, (a i.succ + b i.succ).descFactorial (b i.succ)

/-- Definitional expansion of `binomialA1`. -/
theorem binomialA1_def {k : ℕ} (a b : Fin (k + 1) → ℕ) :
    binomialA1 a b = ∏ i : Fin k, (a i.succ + b i.succ).descFactorial (b i.succ) := rfl

/-- The rescaled quasi-monomial generator `X_0^{a_0 + 1} + G` in `K[X_0, ..., X_k]`, where the
sum runs from `j = 0` to `m + 1` with scaling `(A_0 / A_1)^j`. -/
noncomputable def binomialQuasiMonomialGen {k : ℕ} (hk : 2 ≤ k) (K : Type*) [Field K]
    (a b : Fin (k + 1) → ℕ) : MvPolynomial (Fin (k + 1)) K :=
  ∑ j ∈ Finset.range (binomialMinRatio hk a b + 1 + 1),
    C (((binomialA0 a b : K) / (binomialA1 a b : K)) ^ j) *
      X 0 ^ (a 0 + 1 - j * b 0) * (∏ i : Fin k, X i.succ ^ b i.succ) ^ j

/-- Definitional expansion of `binomialQuasiMonomialGen`. -/
theorem binomialQuasiMonomialGen_def {k : ℕ} (hk : 2 ≤ k) (K : Type*) [Field K]
    (a b : Fin (k + 1) → ℕ) :
    binomialQuasiMonomialGen hk K a b =
      ∑ j ∈ Finset.range (binomialMinRatio hk a b + 1 + 1),
        C (((binomialA0 a b : K) / (binomialA1 a b : K)) ^ j) *
          X 0 ^ (a 0 + 1 - j * b 0) * (∏ i : Fin k, X i.succ ^ b i.succ) ^ j := rfl

/-- Exponent vector `(e_0, e_1, ..., e_k)` in `Fin (k + 1) →₀ ℕ`. -/
noncomputable def mvExp {k : ℕ} (e0 : ℕ) (etail : Fin k → ℕ) : Fin (k + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons e0 etail)

/-- Evaluation of `mvExp` at index `0`. -/
@[simp] lemma mvExp_zero {k : ℕ} (e0 : ℕ) (etail : Fin k → ℕ) :
    mvExp e0 etail 0 = e0 := rfl

/-- Evaluation of `mvExp` at index `i.succ`. -/
@[simp] lemma mvExp_succ {k : ℕ} (e0 : ℕ) (etail : Fin k → ℕ) (i : Fin k) :
    mvExp e0 etail i.succ = etail i := rfl

/-- Expansion of `monomial (mvExp e0 etail) c` as a product of powers of variables. -/
lemma monomial_mvExp {k : ℕ} {R : Type*} [CommRing R] (e0 : ℕ) (etail : Fin k → ℕ)
    (c : R) :
    monomial (mvExp e0 etail) c = C c * X 0 ^ e0 * ∏ i : Fin k, X i.succ ^ etail i := by
  rw [monomial_eq, Finsupp.prod_fintype (mvExp e0 etail) _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_succ]
  simp [mvExp, mul_assoc]

/-- Action of a differential monomial `∂^{mvExp u0 utail}` on `x^{mvExp v0 vtail}`. -/
lemma diffOp_monomial_mvExp {k : ℕ} {K : Type*} [Field K]
    (u0 v0 : ℕ) (utail vtail : Fin k → ℕ) :
    diffOp (monomial (mvExp u0 utail) (1 : K)) (monomial (mvExp v0 vtail) (1 : K)) =
      if u0 ≤ v0 ∧ ∀ i : Fin k, utail i ≤ vtail i then
        ((v0.descFactorial u0 * ∏ i : Fin k, (vtail i).descFactorial (utail i) : ℕ) : K) •
          monomial (mvExp (v0 - u0) fun i ↦ vtail i - utail i) 1
      else 0 := by
  by_cases hcond : u0 ≤ v0 ∧ ∀ i : Fin k, utail i ≤ vtail i
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), diffOp_monomial, one_smul,
      LinearMap.smul_apply, hasseDeriv_monomial, mul_one]
    have hsub : mvExp v0 vtail - mvExp u0 utail = mvExp (v0 - u0) fun i ↦ vtail i - utail i :=
      Finsupp.ext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
    have hprod_ch : (mvExp u0 utail).prod (fun i m ↦ (mvExp v0 vtail i).choose m) =
        v0.choose u0 * ∏ i : Fin k, (vtail i).choose (utail i) := by
      rw [Finsupp.prod_fintype (mvExp u0 utail) _ (fun _ ↦ Nat.choose_zero_right _),
        Fin.prod_univ_succ]
      rfl
    have hmf : multiFactorial (mvExp u0 utail) =
        u0.factorial * ∏ i : Fin k, (utail i).factorial := by
      rw [multiFactorial_def,
        Finsupp.prod_fintype (mvExp u0 utail) _ (fun _ ↦ Nat.factorial_zero),
        Fin.prod_univ_succ]
      rfl
    rw [hsub, hprod_ch, hmf, ← Nat.cast_smul_eq_nsmul K, smul_monomial, smul_monomial,
      smul_eq_mul, smul_eq_mul, mul_one, ← Nat.cast_mul]
    congr 2
    calc (u0.factorial * ∏ i : Fin k, (utail i).factorial) *
            (v0.choose u0 * ∏ i : Fin k, (vtail i).choose (utail i))
        = (u0.factorial * v0.choose u0) *
            ∏ i : Fin k, ((utail i).factorial * (vtail i).choose (utail i)) := by
          rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      _ = v0.descFactorial u0 * ∏ i : Fin k, (vtail i).descFactorial (utail i) := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
          congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), diffOp_monomial, one_smul,
      LinearMap.smul_apply, hasseDeriv_monomial, mul_one]
    have hzero : (mvExp u0 utail).prod (fun i m ↦ (mvExp v0 vtail i).choose m) = 0 := by
      rw [Finsupp.prod_fintype (mvExp u0 utail) _ (fun _ ↦ Nat.choose_zero_right _),
        Fin.prod_univ_succ]
      rcases not_and_or.mp hcond with h0 | htail
      · simp only [mvExp_zero]
        rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
      · push Not at htail
        obtain ⟨i₀, hi₀⟩ := htail
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (Nat.choose_eq_zero_of_lt hi₀), mul_zero]
    rw [hzero, Nat.cast_zero, monomial_zero, smul_zero]

/-- Two-monomial expansion of `multivariateBinomial`. -/
lemma multivariateBinomial_eq_sub_monomial {k : ℕ} {R : Type*} [CommRing R]
    (a b : Fin (k + 1) → ℕ) :
    multivariateBinomial R a b =
      monomial (mvExp (a 0 + b 0) fun i ↦ a i.succ) 1 -
        monomial (mvExp (a 0) fun i ↦ a i.succ + b i.succ) 1 := by
  rw [multivariateBinomial_def, monomial_mvExp, monomial_mvExp, Fin.prod_univ_succ, mul_sub]
  simp only [map_one, one_mul, pow_add, mul_assoc, ← Finset.prod_mul_distrib]
  ring

/-- Homogeneity of `multivariateBinomial` when `b 0 = ∑ i, b i.succ`. -/
lemma isHomogeneous_multivariateBinomial {k : ℕ} {R : Type*} [CommRing R]
    {a b : Fin (k + 1) → ℕ} (hb0 : b 0 = ∑ i : Fin k, b i.succ) :
    (multivariateBinomial R a b).IsHomogeneous (∑ i : Fin (k + 1), a i + b 0) := by
  rw [multivariateBinomial_def]
  have hprod_a : (∏ i : Fin (k + 1), (X i : MvPolynomial (Fin (k + 1)) R) ^ a i).IsHomogeneous
      (∑ i : Fin (k + 1), a i) :=
    IsHomogeneous.prod Finset.univ _ a fun i _ ↦ isHomogeneous_X_pow i (a i)
  have hprod_b : (∏ i : Fin k, (X i.succ : MvPolynomial (Fin (k + 1)) R) ^ b i.succ).IsHomogeneous
      (b 0) :=
    hb0 ▸ IsHomogeneous.prod Finset.univ _ (fun i : Fin k ↦ b i.succ)
      fun i _ ↦ isHomogeneous_X_pow i.succ (b i.succ)
  exact hprod_a.mul ((isHomogeneous_X_pow 0 (b 0)).sub hprod_b)

private lemma multivariateBinomial_ne_zero {k : ℕ} {K : Type*} [Field K]
    {a b : Fin (k + 1) → ℕ} (hb0 : 1 ≤ b 0) :
    multivariateBinomial K a b ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin (k + 1)) K ↦
    p.coeff (mvExp (a 0 + b 0) fun i ↦ a i.succ)) h0
  rw [multivariateBinomial_eq_sub_monomial, coeff_sub, coeff_monomial, coeff_monomial,
    AddMonoidAlgebra.coeff_zero] at hc
  have hne : (mvExp (a 0) fun i ↦ a i.succ + b i.succ) ≠ mvExp (a 0 + b 0) fun i ↦ a i.succ := by
    intro heq
    have h0' := congrArg (· 0) heq
    simp only [mvExp_zero] at h0'; omega
  simp only [↓reduceIte, hne, sub_zero] at hc
  exact one_ne_zero hc

/-- **Erratum witness for `\label{Thm:BinomialAnnihilator}` (lines 491–496)**:
for `k = 2`, `a = ![2, 0, 1]`, `b = ![2, 1, 1]` (`q = 1`, `a_1 = 0 < q b_1`, `m = 0`), neither the
literal unrescaled upper-limit-`m` generator `X_0^3` nor the unrescaled upper-limit-`(m+1)`
generator `X_0^3 + X_0 X_1 X_2` lies in `apolarAnnihilator F`, whereas the rescaled generator
`X_0^3 + 6 X_0 X_1 X_2` (`A_0 / A_1 = 12 / 2 = 6`) does. -/
theorem not_mem_apolarAnnihilator_unrescaled_binomial_witness :
    let F := multivariateBinomial ℂ (![2, 0, 1] : Fin 3 → ℕ) (![2, 1, 1] : Fin 3 → ℕ)
    (X 0 ^ 3 : MvPolynomial (Fin 3) ℂ) ∉ apolarAnnihilator F ∧
      (X 0 ^ 3 + X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ) ∉ apolarAnnihilator F ∧
      (X 0 ^ 3 + 6 * X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ) ∈ apolarAnnihilator F := by
  let F := multivariateBinomial ℂ (![2, 0, 1] : Fin 3 → ℕ) (![2, 1, 1] : Fin 3 → ℕ)
  have hF_eq : F = monomial (mvExp 4 ![0, 1]) 1 - monomial (mvExp 2 ![1, 2]) 1 := by
    have ha1 : (fun i : Fin 2 ↦ (![2, 0, 1] : Fin 3 → ℕ) i.succ) = ![0, 1] := by
      ext i; fin_cases i <;> rfl
    have ha2 : (fun i : Fin 2 ↦ (![2, 0, 1] : Fin 3 → ℕ) i.succ +
        (![2, 1, 1] : Fin 3 → ℕ) i.succ) = ![1, 2] := by
      ext i; fin_cases i <;> rfl
    dsimp only [F]
    rw [multivariateBinomial_eq_sub_monomial, ha1, ha2]; rfl
  have hX0_3 : (X 0 : MvPolynomial (Fin 3) ℂ) ^ 3 = monomial (mvExp 3 ![0, 0]) 1 := by
    rw [monomial_mvExp]; simp [Fin.prod_univ_two]
  have hX012 : (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ) = monomial (mvExp 1 ![1, 1]) 1 := by
    rw [monomial_mvExp]; simp [Fin.prod_univ_two, mul_assoc]
  have hd1 : diffOp ((X 0 : MvPolynomial (Fin 3) ℂ) ^ 3) F =
      monomial (mvExp 1 ![0, 1]) 24 := by
    rw [hX0_3, hF_eq, map_sub, diffOp_monomial_mvExp, diffOp_monomial_mvExp]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, fun i ↦ by fin_cases i <;> decide⟩ h),
      ite_eq_right_iff.mpr (by omega), sub_zero, smul_monomial, smul_eq_mul, mul_one]
    have hcoeff :
        (((4 : ℕ).descFactorial 3 * ∏ i : Fin 2, (![0, 1] i).descFactorial (![0, 0] i) : ℕ) : ℂ) =
          24 := by
      norm_num [Nat.descFactorial, Fin.prod_univ_two]
    rw [hcoeff]
    refine congrArg (fun e ↦ monomial e (24 : ℂ)) ?_
    ext j; fin_cases j <;> rfl
  have hd2 : diffOp ((X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ)) F =
      - monomial (mvExp 1 ![0, 1]) 4 := by
    rw [hX012, hF_eq, map_sub, diffOp_monomial_mvExp, diffOp_monomial_mvExp]
    rw [ite_eq_right_iff.mpr (fun (h : 1 ≤ 4 ∧ ∀ i : Fin 2, ![1, 1] i ≤ ![0, 1] i) ↦ by
          have := h.2 0; simp at this),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, fun i ↦ by fin_cases i <;> decide⟩ h),
      zero_sub, smul_monomial, smul_eq_mul, mul_one]
    have hcoeff :
        (((2 : ℕ).descFactorial 1 * ∏ i : Fin 2, (![1, 2] i).descFactorial (![1, 1] i) : ℕ) : ℂ) =
          4 := by
      norm_num [Nat.descFactorial, Fin.prod_univ_two]
    rw [hcoeff]
    refine congrArg (fun e ↦ - monomial e (4 : ℂ)) ?_
    ext j; fin_cases j <;> rfl
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, ?_⟩
  · rw [mem_apolarAnnihilator_iff, hd1] at h1
    have hc := congrArg (fun p : MvPolynomial (Fin 3) ℂ ↦ p.coeff (mvExp 1 ![0, 1])) h1
    simp at hc
  · rw [mem_apolarAnnihilator_iff, map_add, LinearMap.add_apply, hd1, hd2,
      ← map_neg, ← map_add] at h2
    have hc := congrArg (fun p : MvPolynomial (Fin 3) ℂ ↦ p.coeff (mvExp 1 ![0, 1])) h2
    simp only [coeff_monomial, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at hc
    norm_num at hc
  · rw [mem_apolarAnnihilator_iff]
    have h3 : (X 0 ^ 3 + 6 * X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℂ) =
        X 0 ^ 3 + (6 : ℂ) • (X 0 * X 1 * X 2) := by
      simp only [smul_eq_C_mul, map_ofNat]; ring
    rw [h3, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hd1, hd2,
      ← map_neg, ← map_smul, ← map_add,
      show (24 : ℂ) + (6 : ℂ) • -(4 : ℂ) = 0 by norm_num, monomial_zero]

private lemma binomialMinRatio_lt_binomialQuotient {k : ℕ} (hk : 2 ≤ k)
    {a b : Fin (k + 1) → ℕ} (hb_pos : ∀ i : Fin k, 1 ≤ b i.succ)
    (hex_lt : ∃ i : Fin k, a i.succ < binomialQuotient a b * b i.succ) :
    binomialMinRatio hk a b < binomialQuotient a b := by
  obtain ⟨i₀, hi₀⟩ := hex_lt
  have hle : binomialMinRatio hk a b ≤ a i₀.succ / b i₀.succ := by
    rw [binomialMinRatio]
    exact Finset.inf'_le (f := fun i : Fin k ↦ a i.succ / b i.succ) (Finset.mem_univ i₀)
  have hdiv : a i₀.succ / b i₀.succ < binomialQuotient a b :=
    (Nat.div_lt_iff_lt_mul (hb_pos i₀)).mpr hi₀
  omega

private lemma binomialMinRatio_mul_le {k : ℕ} (hk : 2 ≤ k)
    {a b : Fin (k + 1) → ℕ} (i : Fin k) :
    binomialMinRatio hk a b * b i.succ ≤ a i.succ := by
  have hle : binomialMinRatio hk a b ≤ a i.succ / b i.succ := by
    rw [binomialMinRatio]
    exact Finset.inf'_le (f := fun j : Fin k ↦ a j.succ / b j.succ) (Finset.mem_univ i)
  exact (Nat.mul_le_mul_right _ hle).trans (Nat.div_mul_le_self _ _)

private lemma exists_binomialMinRatio_eq {k : ℕ} (hk : 2 ≤ k)
    (a b : Fin (k + 1) → ℕ) :
    ∃ i₀ : Fin k, a i₀.succ / b i₀.succ = binomialMinRatio hk a b := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin k ↦ a i.succ / b i.succ)
  rw [binomialMinRatio]; exact ⟨i₀, hi₀.symm⟩

private lemma binomialA0_pos {k : ℕ} (a b : Fin (k + 1) → ℕ) : 0 < binomialA0 a b :=
  Nat.descFactorial_pos.mpr (Nat.le_add_left _ _)

private lemma binomialA1_pos {k : ℕ} (a b : Fin (k + 1) → ℕ) : 0 < binomialA1 a b :=
  Finset.prod_pos fun _ _ ↦ Nat.descFactorial_pos.mpr (Nat.le_add_left _ _)

private lemma binomial_factorial_step {k : ℕ} {a b : Fin (k + 1) → ℕ} {p0 q0 : ℕ}
    {ptail qtail : Fin k → ℕ}
    (hp0 : p0 ≤ a 0 + b 0) (hq0 : q0 ≤ a 0)
    (heq0 : a 0 + b 0 - p0 = a 0 - q0)
    (hptail : ∀ i : Fin k, ptail i ≤ a i.succ)
    (hqtail : ∀ i : Fin k, qtail i ≤ a i.succ + b i.succ)
    (heqtail : ∀ i : Fin k, a i.succ - ptail i = a i.succ + b i.succ - qtail i) :
    binomialA1 a b *
        ((a 0 + b 0).descFactorial p0 * ∏ i : Fin k, (a i.succ).descFactorial (ptail i)) =
      binomialA0 a b *
        ((a 0).descFactorial q0 * ∏ i : Fin k, (a i.succ + b i.succ).descFactorial (qtail i)) := by
  have hd0 : (a 0 + b 0).descFactorial p0 * (a 0 - q0).factorial = (a 0 + b 0).factorial := by
    rw [← heq0, Nat.descFactorial_eq_factorial_mul_choose, mul_comm p0.factorial,
      Nat.choose_mul_factorial_mul_factorial hp0]
  have hq0d : (a 0).descFactorial q0 * (a 0 - q0).factorial = (a 0).factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm q0.factorial,
      Nat.choose_mul_factorial_mul_factorial hq0]
  have hdtail : ∀ i : Fin k,
      (a i.succ).descFactorial (ptail i) * (a i.succ - ptail i).factorial = (a i.succ).factorial :=
    fun i ↦ by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (ptail i).factorial,
        Nat.choose_mul_factorial_mul_factorial (hptail i)]
  have hqtaild : ∀ i : Fin k,
      (a i.succ + b i.succ).descFactorial (qtail i) * (a i.succ - ptail i).factorial =
        (a i.succ + b i.succ).factorial := fun i ↦ by
      rw [heqtail i, Nat.descFactorial_eq_factorial_mul_choose, mul_comm (qtail i).factorial,
        Nat.choose_mul_factorial_mul_factorial (hqtail i)]
  have hfac_pos : 0 < (a 0 - q0).factorial * ∏ i : Fin k, (a i.succ - ptail i).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hfac_pos
  have hA0 : binomialA0 a b * (a 0).factorial = (a 0 + b 0).factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (b 0) (a 0))
    rw [add_tsub_cancel_right] at hc
    rw [binomialA0, Nat.descFactorial_eq_factorial_mul_choose]
    linarith
  have hA1 : binomialA1 a b * ∏ i : Fin k, (a i.succ).factorial =
      ∏ i : Fin k, (a i.succ + b i.succ).factorial := by
    rw [binomialA1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (b i.succ) (a i.succ))
    rw [add_tsub_cancel_right] at hc
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    linarith
  calc binomialA1 a b *
          ((a 0 + b 0).descFactorial p0 * ∏ i : Fin k, (a i.succ).descFactorial (ptail i)) *
          ((a 0 - q0).factorial * ∏ i : Fin k, (a i.succ - ptail i).factorial)
      = binomialA1 a b * ((a 0 + b 0).descFactorial p0 * (a 0 - q0).factorial) *
          ((∏ i : Fin k, (a i.succ).descFactorial (ptail i)) *
            ∏ i : Fin k, (a i.succ - ptail i).factorial) := by ring
    _ = binomialA1 a b * ((a 0 + b 0).descFactorial p0 * (a 0 - q0).factorial) *
          ∏ i : Fin k, ((a i.succ).descFactorial (ptail i) * (a i.succ - ptail i).factorial) := by
          rw [← Finset.prod_mul_distrib]
    _ = binomialA1 a b * (a 0 + b 0).factorial * ∏ i : Fin k, (a i.succ).factorial := by
          rw [hd0]; simp_rw [hdtail]
    _ = (binomialA1 a b * ∏ i : Fin k, (a i.succ).factorial) *
          (binomialA0 a b * (a 0).factorial) := by
          rw [hA0]; ring
    _ = binomialA0 a b * (a 0).factorial * ∏ i : Fin k, (a i.succ + b i.succ).factorial := by
          rw [hA1]; ring
    _ = binomialA0 a b * ((a 0).descFactorial q0 * (a 0 - q0).factorial) *
          ∏ i : Fin k, ((a i.succ + b i.succ).descFactorial (qtail i) *
            (a i.succ - ptail i).factorial) := by
          rw [hq0d]; simp_rw [hqtaild]
    _ = binomialA0 a b *
          ((a 0).descFactorial q0 * ∏ i : Fin k, (a i.succ + b i.succ).descFactorial (qtail i)) *
          ((a 0 - q0).factorial * ∏ i : Fin k, (a i.succ - ptail i).factorial) := by
          rw [Finset.prod_mul_distrib]; ring

private lemma two_le_b0 {k : ℕ} (hk : 2 ≤ k) {b : Fin (k + 1) → ℕ}
    (hb_pos : ∀ i : Fin k, 1 ≤ b i.succ) (hb0 : b 0 = ∑ i : Fin k, b i.succ) :
    2 ≤ b 0 := by
  calc 2 ≤ k := hk
    _ = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, b i.succ := Finset.sum_le_sum fun i _ ↦ hb_pos i
    _ = b 0 := hb0.symm

private lemma binomialQuasiMonomialGen_mem_apolarAnnihilator {k : ℕ} (hk : 2 ≤ k)
    {K : Type*} [Field K] [CharZero K] {a b : Fin (k + 1) → ℕ}
    (hb_pos : ∀ i : Fin k, 1 ≤ b i.succ) (hb0 : b 0 = ∑ i : Fin k, b i.succ)
    (hex_lt : ∃ i : Fin k, a i.succ < binomialQuotient a b * b i.succ) :
    binomialQuasiMonomialGen hk K a b ∈ apolarAnnihilator (multivariateBinomial K a b) := by
  let m := binomialMinRatio hk a b
  have hm_lt : m < binomialQuotient a b := binomialMinRatio_lt_binomialQuotient hk hb_pos hex_lt
  have hb0_ge : 2 ≤ b 0 := two_le_b0 hk hb_pos hb0
  have hm1_b0 : (m + 1) * b 0 ≤ a 0 + 1 :=
    (Nat.mul_le_mul_right _ (by omega : m + 1 ≤ binomialQuotient a b)).trans
      (Nat.div_mul_le_self _ _)
  let A0 : K := binomialA0 a b
  let A1 : K := binomialA1 a b
  have hA0_ne : A0 ≠ 0 := Nat.cast_ne_zero.mpr (binomialA0_pos a b).ne'
  have hA1_ne : A1 ≠ 0 := Nat.cast_ne_zero.mpr (binomialA1_pos a b).ne'
  rw [mem_apolarAnnihilator_iff, binomialQuasiMonomialGen, multivariateBinomial_eq_sub_monomial,
    map_sum, LinearMap.sum_apply]
  let M : ℕ → MvPolynomial (Fin (k + 1)) K :=
    fun j ↦ monomial (mvExp (a 0 + 1 - j * b 0) fun i ↦ j * b i.succ) 1
  have hterm_eq : ∀ j : ℕ,
      C (((binomialA0 a b : K) / (binomialA1 a b : K)) ^ j) * X 0 ^ (a 0 + 1 - j * b 0) *
        (∏ i : Fin k, X i.succ ^ b i.succ) ^ j = ((A0 / A1) ^ j) • M j := fun j ↦ by
    dsimp only [M, A0, A1]
    rw [monomial_mvExp, ← Finset.prod_pow, smul_eq_C_mul]
    simp only [map_one, one_mul, ← pow_mul, mul_comm (b _), mul_assoc]
  simp_rw [hterm_eq, map_smul, LinearMap.smul_apply]
  let T : ℕ → MvPolynomial (Fin (k + 1)) K := fun j ↦
    ((A0 / A1) ^ j * (((a 0 + b 0).descFactorial (a 0 + 1 - j * b 0) *
      ∏ i : Fin k, (a i.succ).descFactorial (j * b i.succ) : ℕ) : K)) •
      monomial (mvExp ((j + 1) * b 0 - 1) fun i ↦ a i.succ - j * b i.succ) 1
  have hdiff_step : ∀ j ∈ Finset.range (m + 1 + 1),
      ((A0 / A1) ^ j) • diffOp (M j)
        (monomial (mvExp (a 0 + b 0) fun i ↦ a i.succ) 1 -
          monomial (mvExp (a 0) fun i ↦ a i.succ + b i.succ) 1) =
        (if j = m + 1 then 0 else T j) - (if j = 0 then 0 else T (j - 1)) := by
    intro j hj; rw [Finset.mem_range] at hj
    have hj_b0 : j * b 0 ≤ a 0 + 1 := (Nat.mul_le_mul_right _ (by omega)).trans hm1_b0
    dsimp only [M]
    rw [map_sub, diffOp_monomial_mvExp, diffOp_monomial_mvExp]
    have hfirst : ((A0 / A1) ^ j) •
        (if a 0 + 1 - j * b 0 ≤ a 0 + b 0 ∧ ∀ i : Fin k, j * b i.succ ≤ a i.succ then
          (((a 0 + b 0).descFactorial (a 0 + 1 - j * b 0) *
            ∏ i : Fin k, (a i.succ).descFactorial (j * b i.succ) : ℕ) : K) •
            monomial (mvExp (a 0 + b 0 - (a 0 + 1 - j * b 0))
              fun i ↦ a i.succ - j * b i.succ) 1
        else 0) = if j = m + 1 then 0 else T j := by
      by_cases hjm : j = m + 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjm h), ite_eq_right_iff.mpr, smul_zero]
        rintro ⟨_, hall⟩
        obtain ⟨i₀, hi₀⟩ := exists_binomialMinRatio_eq hk a b
        have hlt_i0 : a i₀.succ < (m + 1) * b i₀.succ :=
          (Nat.div_lt_iff_lt_mul (hb_pos i₀)).mp (by omega)
        have hle_i0 := hall i₀; rw [hjm] at hle_i0; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjm), ite_eq_left_iff.mpr]
        · dsimp only [T]
          rw [smul_smul, show a 0 + b 0 - (a 0 + 1 - j * b 0) = (j + 1) * b 0 - 1 by
            rw [Nat.add_mul, one_mul]; omega]
        · intro hnot; exact absurd ⟨by omega, fun i ↦
            (Nat.mul_le_mul_right _ (by omega : j ≤ m)).trans (binomialMinRatio_mul_le hk i)⟩ hnot
    have hsecond : ((A0 / A1) ^ j) •
        (if a 0 + 1 - j * b 0 ≤ a 0 ∧ ∀ i : Fin k, j * b i.succ ≤ a i.succ + b i.succ then
          (((a 0).descFactorial (a 0 + 1 - j * b 0) *
            ∏ i : Fin k, (a i.succ + b i.succ).descFactorial (j * b i.succ) : ℕ) : K) •
            monomial (mvExp (a 0 - (a 0 + 1 - j * b 0))
              fun i ↦ a i.succ + b i.succ - j * b i.succ) 1
        else 0) = if j = 0 then 0 else T (j - 1) := by
      by_cases hj0 : j = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj0 h), ite_eq_right_iff.mpr, smul_zero]
        rintro ⟨h0, _⟩; rw [hj0] at h0; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]
        have hjb0_ge : 2 ≤ j * b 0 :=
          (by omega : 2 ≤ 1 * b 0).trans (Nat.mul_le_mul_right _ (by omega))
        have hcond2 : a 0 + 1 - j * b 0 ≤ a 0 ∧
            ∀ i : Fin k, j * b i.succ ≤ a i.succ + b i.succ := by
          refine ⟨by omega, fun i ↦ ?_⟩
          have h1 : j * b i.succ = (j - 1) * b i.succ + b i.succ := by
            have : j = (j - 1) + 1 := by omega
            conv_lhs => rw [this, Nat.add_mul, one_mul]
          have h2 : (j - 1) * b i.succ ≤ a i.succ :=
            (Nat.mul_le_mul_right _ (by omega : j - 1 ≤ m)).trans (binomialMinRatio_mul_le hk i)
          omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond2 h)]
        dsimp only [T]
        have hj1 : j - 1 + 1 = j := by omega
        have hexp0 : a 0 - (a 0 + 1 - j * b 0) = (j - 1 + 1) * b 0 - 1 := by
          rw [hj1]; omega
        have hexptail : (fun i : Fin k ↦ a i.succ + b i.succ - j * b i.succ) =
            (fun i : Fin k ↦ a i.succ - (j - 1) * b i.succ) := by
          ext i
          have h1 : j * b i.succ = (j - 1) * b i.succ + b i.succ := by
            have : j = (j - 1) + 1 := by omega
            conv_lhs => rw [this, Nat.add_mul, one_mul]
          omega
        rw [smul_smul, hexp0, hexptail]
        congr 1
        have hstep_nat := binomial_factorial_step (a := a) (b := b)
          (p0 := a 0 + 1 - (j - 1) * b 0) (q0 := a 0 + 1 - j * b 0)
          (by omega) hcond2.1 (by
            have h1 : j * b 0 = (j - 1) * b 0 + b 0 := by
              have : j = (j - 1) + 1 := by omega
              conv_lhs => rw [this, Nat.add_mul, one_mul]
            omega)
          (fun i ↦ (Nat.mul_le_mul_right _ (by omega : j - 1 ≤ m)).trans
            (binomialMinRatio_mul_le hk i))
          hcond2.2 (fun i ↦ by
            have h1 : j * b i.succ = (j - 1) * b i.succ + b i.succ := by
              have : j = (j - 1) + 1 := by omega
              conv_lhs => rw [this, Nat.add_mul, one_mul]
            omega)
        have hstep_K : A1 * (((a 0 + b 0).descFactorial (a 0 + 1 - (j - 1) * b 0) *
            ∏ i : Fin k, (a i.succ).descFactorial ((j - 1) * b i.succ) : ℕ) : K) =
            A0 * (((a 0).descFactorial (a 0 + 1 - j * b 0) *
              ∏ i : Fin k, (a i.succ + b i.succ).descFactorial (j * b i.succ) : ℕ) : K) := by
          dsimp only [A0, A1]; exact mod_cast hstep_nat
        have hpow_j : (A0 / A1) ^ j = (A0 / A1) ^ (j - 1) * (A0 / A1) := by
          conv_lhs => rw [← hj1, pow_succ]
        rw [hpow_j]
        field_simp [hA1_ne]
        exact hstep_K.symm
    rw [smul_sub, hfirst, hsecond]
  calc ∑ j ∈ Finset.range (m + 1 + 1),
        ((A0 / A1) ^ j) • diffOp (M j)
          (monomial (mvExp (a 0 + b 0) fun i ↦ a i.succ) 1 -
            monomial (mvExp (a 0) fun i ↦ a i.succ + b i.succ) 1)
      = ∑ j ∈ Finset.range (m + 1 + 1),
          ((if j = m + 1 then 0 else T j) - (if j = 0 then 0 else T (j - 1))) :=
        Finset.sum_congr rfl hdiff_step
    _ = 0 := by
        rw [Finset.sum_sub_distrib]
        conv_lhs => enter [1]; rw [Finset.sum_range_succ]
        conv_lhs => enter [2]; rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero, Nat.add_sub_cancel]
        have h1 : ∑ x ∈ Finset.range (m + 1), (if x = m + 1 then 0 else T x) =
            ∑ x ∈ Finset.range (m + 1), T x :=
          Finset.sum_congr rfl fun x hx ↦ ite_eq_right_iff.mpr fun heq ↦ by
            rw [Finset.mem_range] at hx; omega
        have h2 : ∑ x ∈ Finset.range (m + 1), (if x + 1 = 0 then 0 else T x) =
            ∑ x ∈ Finset.range (m + 1), T x :=
          Finset.sum_congr rfl fun _ _ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero _)
        rw [h1, h2, sub_self]

private lemma exists_reduced_mod_binomialIdeal {k : ℕ} (hk : 2 ≤ k)
    {K : Type*} [Field K] {a b : Fin (k + 1) → ℕ}
    (hb_pos : ∀ i : Fin k, 1 ≤ b i.succ) (hb0 : b 0 = ∑ i : Fin k, b i.succ)
    (hex_lt : ∃ i : Fin k, a i.succ < binomialQuotient a b * b i.succ)
    (p : MvPolynomial (Fin (k + 1)) K) :
    ∃ r : MvPolynomial (Fin (k + 1)) K,
      p - r ∈ Ideal.ofList (List.ofFn (Fin.cons (binomialQuasiMonomialGen hk K a b)
        fun i : Fin k ↦ X i.succ ^ (a i.succ + b i.succ + 1))) ∧
      ∀ e ∈ r.support, e 0 ≤ a 0 ∧ ∀ i : Fin k, e i.succ ≤ a i.succ + b i.succ := by
  let I := Ideal.ofList (List.ofFn (Fin.cons (binomialQuasiMonomialGen hk K a b)
    fun i : Fin k ↦ X i.succ ^ (a i.succ + b i.succ + 1)))
  let G : MvPolynomial (Fin (k + 1)) K :=
    ∑ j ∈ Finset.Icc 1 (binomialMinRatio hk a b + 1),
      C (((binomialA0 a b : K) / (binomialA1 a b : K)) ^ j) *
        X 0 ^ (a 0 + 1 - j * b 0) * (∏ i : Fin k, X i.succ ^ b i.succ) ^ j
  have hgen_eq : binomialQuasiMonomialGen hk K a b = X 0 ^ (a 0 + 1) + G := by
    rw [binomialQuasiMonomialGen, Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ _ + 1 + 1)]
    simp [G, Finset.Ico_add_one_right_eq_Icc]
  have hb0_ge : 2 ≤ b 0 := two_le_b0 hk hb_pos hb0
  have hG_deg0 : ∀ d ∈ G.support, d 0 ≤ a 0 + 1 - b 0 := by
    intro d hd
    obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp (support_sum hd)
    rw [Finset.mem_Icc] at hj
    have hmon_eq : C (((binomialA0 a b : K) / (binomialA1 a b : K)) ^ j) *
        X 0 ^ (a 0 + 1 - j * b 0) * (∏ i : Fin k, X i.succ ^ b i.succ) ^ j =
        monomial (mvExp (a 0 + 1 - j * b 0) fun i ↦ j * b i.succ)
          (((binomialA0 a b : K) / (binomialA1 a b : K)) ^ j) := by
      rw [monomial_mvExp, ← Finset.prod_pow]; simp only [← pow_mul, mul_comm (b _), mul_assoc]
    rw [hmon_eq] at hdj
    rcases Finset.mem_singleton.mp (support_monomial_subset hdj) with rfl
    simp only [mvExp_zero]
    have hjb : 1 * b 0 ≤ j * b 0 := Nat.mul_le_mul_right _ hj.1
    omega
  have hmon : ∀ (n0 : ℕ) (e : Fin (k + 1) →₀ ℕ) (c : K), e 0 = n0 →
      ∃ r : MvPolynomial (Fin (k + 1)) K,
        monomial e c - r ∈ I ∧
        ∀ d ∈ r.support, d 0 ≤ a 0 ∧ ∀ i : Fin k, d i.succ ≤ a i.succ + b i.succ := by
    intro n0; induction n0 using Nat.strong_induction_on with
    | ind n0 ih =>
      intro e c he0
      by_cases hex_hi : ∃ i : Fin k, a i.succ + b i.succ + 1 ≤ e i.succ
      · obtain ⟨i₀, hi₀⟩ := hex_hi
        refine ⟨0, ?_, by simp⟩
        rw [sub_zero]
        have hmul : monomial e c =
            monomial (e - Finsupp.single i₀.succ (a i₀.succ + b i₀.succ + 1)) c *
              X i₀.succ ^ (a i₀.succ + b i₀.succ + 1) := by
          rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one,
            tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi₀)]
        rw [hmul]
        refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
        simp only [Set.mem_ofPred_eq, List.mem_ofFn, Fin.exists_fin_succ]
        exact Or.inr ⟨i₀, rfl⟩
      · push Not at hex_hi
        by_cases hn0 : n0 ≤ a 0
        · refine ⟨monomial e c, by simp, fun d hd ↦ ?_⟩
          rcases Finset.mem_singleton.mp (support_monomial_subset hd) with rfl
          exact ⟨by omega, fun i ↦ by have := hex_hi i; omega⟩
        · let e' : Fin (k + 1) →₀ ℕ := e - Finsupp.single 0 (a 0 + 1)
          have he_le : Finsupp.single (0 : Fin (k + 1)) (a 0 + 1) ≤ e :=
            Finsupp.single_le_iff.mpr (by omega)
          let q := - (monomial e' c * G)
          have he_split : monomial e c = monomial e' c * X 0 ^ (a 0 + 1) := by
            rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one,
              tsub_add_cancel_of_le he_le]
          have hstep : monomial e c - q =
              monomial e' c * binomialQuasiMonomialGen hk K a b := by
            dsimp only [q]
            rw [hgen_eq, mul_add, sub_neg_eq_add, he_split]
          have hstep_mem : monomial e c - q ∈ I := by
            rw [hstep]
            refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
            simp only [Set.mem_ofPred_eq, List.mem_ofFn, Fin.exists_fin_succ]
            exact Or.inl rfl
          have hq_supp : ∀ d ∈ q.support, d 0 < n0 := fun d hd ↦ by
            have hd' : d ∈ (monomial e' c * G).support := by simpa [q] using hd
            obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd')
            rcases Finset.mem_singleton.mp (support_monomial_subset hd₁) with rfl
            have hd₂_le := hG_deg0 d₂ hd₂
            simp only [Finsupp.add_apply, e', Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          let rRaw : (Fin (k + 1) →₀ ℕ) → MvPolynomial (Fin (k + 1)) K := fun d ↦
            if h : d 0 < n0 then (ih (d 0) h d (q.coeff d) rfl).choose else 0
          have hrRaw_supp : ∀ d, ∀ u ∈ (rRaw d).support,
              u 0 ≤ a 0 ∧ ∀ i : Fin k, u i.succ ≤ a i.succ + b i.succ := fun d ↦ by
            dsimp only [rRaw]; split_ifs with h
            · exact (ih (d 0) h d (q.coeff d) rfl).choose_spec.2
            · simp
          refine ⟨∑ d ∈ q.support, rRaw d, ?_, fun u hu ↦ ?_⟩
          · have hq_eq : q - ∑ d ∈ q.support, rRaw d =
                ∑ d ∈ q.support, (monomial d (q.coeff d) - rRaw d) := by
              conv_lhs => enter [1]; rw [q.as_sum]
              rw [Finset.sum_sub_distrib]
            have hsum_mem : q - ∑ d ∈ q.support, rRaw d ∈ I := by
              rw [hq_eq]
              refine I.sum_mem fun d hd ↦ ?_
              have hlt := hq_supp d hd
              simp only [rRaw, hlt, ↓reduceDIte]
              exact (ih (d 0) hlt d (q.coeff d) rfl).choose_spec.1
            exact (show monomial e c - ∑ d ∈ q.support, rRaw d =
              (monomial e c - q) + (q - ∑ d ∈ q.support, rRaw d) by ring) ▸
              I.add_mem hstep_mem hsum_mem
          · obtain ⟨d, _, hud⟩ := Finset.mem_biUnion.mp (support_sum hu)
            exact hrRaw_supp d u hud
  choose rFn hrFn_mem hrFn_supp using fun e : Fin (k + 1) →₀ ℕ ↦ hmon (e 0) e (p.coeff e) rfl
  refine ⟨∑ e ∈ p.support, rFn e, ?_, fun d hd ↦ ?_⟩
  · have hp_eq : p - ∑ e ∈ p.support, rFn e =
        ∑ e ∈ p.support, (monomial e (p.coeff e) - rFn e) := by
      conv_lhs => enter [1]; rw [p.as_sum]
      rw [Finset.sum_sub_distrib]
    exact hp_eq ▸ I.sum_mem fun e _ ↦ hrFn_mem e
  · obtain ⟨e, -, hde⟩ := Finset.mem_biUnion.mp (support_sum hd)
    exact hrFn_supp e d hde

/-- **Apolar annihilator of multivariate complete-intersection binomials
(`\label{Thm:BinomialAnnihilator}`)**:
over a characteristic-zero field `K`, for `k ≥ 2`, `b_i ≥ 1` (`1 ≤ i ≤ k`), `b_0 = ∑_{i=1}^k b_i`,
and `∃ i, a_i < ⌊(a_0 + 1) / b_0⌋ b_i`,
`apolarAnnihilator (multivariateBinomial K a b)` is generated by
`[binomialQuasiMonomialGen hk K a b, X_1^{a_1 + b_1 + 1}, ..., X_k^{a_k + b_k + 1}]`. -/
theorem apolarAnnihilator_multivariateBinomial {k : ℕ} (hk : 2 ≤ k)
    {K : Type*} [Field K] [CharZero K] {a b : Fin (k + 1) → ℕ}
    (hb_pos : ∀ i : Fin k, 1 ≤ b i.succ) (hb0 : b 0 = ∑ i : Fin k, b i.succ)
    (hex_lt : ∃ i : Fin k, a i.succ < binomialQuotient a b * b i.succ) :
    apolarAnnihilator (multivariateBinomial K a b) =
      Ideal.ofList (List.ofFn (Fin.cons (binomialQuasiMonomialGen hk K a b)
        fun i : Fin k ↦ X i.succ ^ (a i.succ + b i.succ + 1))) := by
  let I := Ideal.ofList (List.ofFn (Fin.cons (binomialQuasiMonomialGen hk K a b)
    fun i : Fin k ↦ X i.succ ^ (a i.succ + b i.succ + 1)))
  have hI_le : I ≤ apolarAnnihilator (multivariateBinomial K a b) := by
    refine Ideal.span_le.mpr ?_
    rintro g hg
    simp only [Set.mem_ofPred_eq, List.mem_ofFn, Fin.exists_fin_succ] at hg
    rcases hg with rfl | ⟨i, rfl⟩
    · exact binomialQuasiMonomialGen_mem_apolarAnnihilator hk hb_pos hb0 hex_lt
    · have hX_eq : ((X i.succ : MvPolynomial (Fin (k + 1)) K) ^ (a i.succ + b i.succ + 1)) =
          monomial (mvExp 0 (Pi.single i (a i.succ + b i.succ + 1))) 1 := by
        rw [X_pow_eq_monomial]
        refine congrArg (fun e ↦ monomial e (1 : K)) ?_
        ext j
        refine Fin.cases (by simp) (fun i' ↦ ?_) j
        simp only [Finsupp.single_apply, mvExp_succ, Pi.single_apply, Fin.succ_inj]
        split_ifs with h1 h2 <;> simp_all
      simp only [Fin.cons_succ, SetLike.mem_coe, mem_apolarAnnihilator_iff,
        multivariateBinomial_eq_sub_monomial, map_sub]
      rw [hX_eq, diffOp_monomial_mvExp, diffOp_monomial_mvExp]
      have hneg1 : ¬ (0 ≤ a 0 + b 0 ∧
          ∀ i_1 : Fin k, (Pi.single i (a i.succ + b i.succ + 1) : Fin k → ℕ) i_1 ≤ a i_1.succ) :=
        fun h ↦ by have := h.2 i; simp at this
      have hneg2 : ¬ (0 ≤ a 0 ∧
          ∀ i_1 : Fin k,
            (Pi.single i (a i.succ + b i.succ + 1) : Fin k → ℕ) i_1 ≤ a i_1.succ + b i_1.succ) :=
        fun h ↦ by have := h.2 i; simp at this
      simp only [hneg1, hneg2, ↓reduceIte, sub_zero]
  refine le_antisymm (fun p hp ↦ ?_) hI_le
  obtain ⟨r, hpr, hr_supp⟩ := exists_reduced_mod_binomialIdeal hk hb_pos hb0 hex_lt p
  have hr_ann : r ∈ apolarAnnihilator (multivariateBinomial K a b) :=
    (show r = p - (p - r) by ring) ▸ sub_mem hp (hI_le hpr)
  suffices hr0 : r = 0 by simpa [hr0] using hpr
  by_contra hr_ne
  obtain ⟨eStar, heStar_supp, heStar_max⟩ :=
    Finset.exists_max_image r.support (fun e ↦ e 0) (support_nonempty.mpr hr_ne)
  obtain ⟨he0, hetail⟩ := hr_supp eStar heStar_supp
  have hb0_ge : 2 ≤ b 0 := two_le_b0 hk hb_pos hb0
  let β : Fin (k + 1) →₀ ℕ :=
    mvExp (a 0 - eStar 0) fun i : Fin k ↦ a i.succ + b i.succ - eStar i.succ
  have hdiff0 : (diffOp r (multivariateBinomial K a b)).coeff β = 0 := by
    rw [mem_apolarAnnihilator_iff.mp hr_ann]; rfl
  conv_lhs at hdiff0 => rw [r.as_sum, map_sum, LinearMap.sum_apply, coeff_sum]
  rw [Finset.sum_eq_single eStar] at hdiff0
  · rw [multivariateBinomial_eq_sub_monomial, diffOp_monomial, LinearMap.smul_apply,
      ← Nat.cast_smul_eq_nsmul K, LinearMap.smul_apply, coeff_smul, coeff_smul,
      smul_eq_mul, smul_eq_mul, hasseDeriv_coeff, coeff_sub] at hdiff0
    have hne_first : β + eStar ≠ mvExp (a 0 + b 0) fun i ↦ a i.succ := fun heq ↦ by
      have h0 := congrArg (· 0) heq
      simp only [Finsupp.add_apply, β, mvExp_zero] at h0; omega
    have heq_second : β + eStar = mvExp (a 0) fun i ↦ a i.succ + b i.succ := by
      ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp only [Finsupp.add_apply, β, mvExp_zero]; omega
      · simp only [Finsupp.add_apply, β, mvExp_succ]; have := hetail i; omega
    rw [coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_first.symm),
      coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd heq_second.symm h), zero_sub,
      mul_neg_one] at hdiff0
    ring_nf at hdiff0
    have hch_ne : ((eStar.prod fun j m ↦ (β j + m).choose m : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ Nat.choose_pos (Nat.le_add_left _ _)).ne'
    have hmf_ne : ((multiFactorial eStar : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (multiFactorial_ne_zero eStar)
    exact neg_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (mem_support_iff.mp heStar_supp) hmf_ne) hch_ne) hdiff0
  · intro e he he_ne
    rw [multivariateBinomial_eq_sub_monomial, diffOp_monomial, LinearMap.smul_apply,
      ← Nat.cast_smul_eq_nsmul K, LinearMap.smul_apply, coeff_smul, coeff_smul,
      smul_eq_mul, smul_eq_mul, hasseDeriv_coeff, coeff_sub]
    have hmax_le := heStar_max e he
    have hne1 : β + e ≠ mvExp (a 0 + b 0) fun i ↦ a i.succ := fun heq ↦ by
      have h0 := congrArg (· 0) heq
      simp only [Finsupp.add_apply, β, mvExp_zero] at h0; omega
    have hne2 : β + e ≠ mvExp (a 0) fun i ↦ a i.succ + b i.succ := fun heq ↦ by
      apply he_ne; ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · have h0 := congrArg (· 0) heq
        simp only [Finsupp.add_apply, β, mvExp_zero] at h0; omega
      · have hi := congrArg (· i.succ) heq
        simp only [Finsupp.add_apply, β, mvExp_succ] at hi; have := hetail i; omega
    rw [coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hne1.symm),
      coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hne2.symm), sub_zero,
      mul_zero, mul_zero, mul_zero]
  · exact fun h ↦ (h heStar_supp).elim

end MultivariateBinomialAnnihilator

section BinomialRankAndExamples

/-- Extension of `F₁ ∈ R[x_0, ..., x_k]` by a tail monomial `x_{k+1}^{a_{k+1}} ⋯ x_n^{a_n}`
in `r = n - k` disjoint variables (`Equation (4.1)`). -/
noncomputable def extendWithTailMonomial {k r : ℕ} (R : Type*) [CommRing R]
    (F₁ : MvPolynomial (Fin (k + 1)) R) (aTail : Fin r → ℕ) :
    MvPolynomial (Fin ((k + 1) + r)) R :=
  disjointProdFin F₁ (∏ j : Fin r, X j ^ aTail j)

/-- Definitional expansion of `extendWithTailMonomial`. -/
theorem extendWithTailMonomial_def {k r : ℕ} (R : Type*) [CommRing R]
    (F₁ : MvPolynomial (Fin (k + 1)) R) (aTail : Fin r → ℕ) :
    extendWithTailMonomial R F₁ aTail =
      disjointProdFin F₁ (∏ j : Fin r, X j ^ aTail j) := rfl

/-- Apolar annihilator of `extendWithTailMonomial K F₁ aTail` (`\label{EQ:SumofPerp}`). -/
theorem apolarAnnihilator_mul_tailMonomial {k r : ℕ} {K : Type*} [Field K] [CharZero K]
    (F₁ : MvPolynomial (Fin (k + 1)) K) (aTail : Fin r → ℕ) :
    apolarAnnihilator (extendWithTailMonomial K F₁ aTail) =
      (apolarAnnihilator F₁).map (rename (finSumFinEquiv ∘ Sum.inl)) ⊔
        (Ideal.ofList (List.ofFn fun j : Fin r ↦
          (X j : MvPolynomial (Fin r) K) ^ (aTail j + 1))).map
          (rename (finSumFinEquiv ∘ Sum.inr)) := by
  rw [extendWithTailMonomial, apolarAnnihilator_disjointProdFin, apolarAnnihilator_prod_X_pow]

/-- The full binomial form `F = F₁ · x_{k+1}^{a_{k+1}} ⋯ x_n^{a_n}` in `R[x_0, ..., x_n]`
(`n = k + r`). -/
noncomputable def fullBinomialForm {k r : ℕ} (R : Type*) [CommRing R]
    (a b : Fin (k + 1) → ℕ) (aTail : Fin r → ℕ) : MvPolynomial (Fin ((k + 1) + r)) R :=
  extendWithTailMonomial R (multivariateBinomial R a b) aTail

/-- Definitional expansion of `fullBinomialForm`. -/
theorem fullBinomialForm_def {k r : ℕ} (R : Type*) [CommRing R]
    (a b : Fin (k + 1) → ℕ) (aTail : Fin r → ℕ) :
    fullBinomialForm R a b aTail =
      extendWithTailMonomial R (multivariateBinomial R a b) aTail := rfl

/-- The true minimum generator degree
`λ = min ({a_0 + 1} ∪ {a_i + b_i + 1 | 1 ≤ i ≤ k} ∪ {a_j + 1 | k + 1 ≤ j ≤ n})`. -/
def binomialRankTrueLambda {k r : ℕ} (a b : Fin (k + 1) → ℕ) (aTail : Fin r → ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty
    (Fin.append (Fin.cons (a 0 + 1) fun i : Fin k ↦ a i.succ + b i.succ + 1)
      fun j : Fin r ↦ aTail j + 1)

/-- The minimum degree among the `k + r` tail monomial generators
`min ({a_i + b_i + 1 | 1 ≤ i ≤ k} ∪ {a_j + 1 | k + 1 ≤ j ≤ n})` for `k ≥ 2`. -/
def binomialRankTailMin {k r : ℕ} (hk : 2 ≤ k) (a b : Fin (k + 1) → ℕ) (aTail : Fin r → ℕ) : ℕ :=
  Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (Fin.append (fun i : Fin k ↦ a i.succ + b i.succ + 1)
      fun j : Fin r ↦ aTail j + 1)

private lemma isRegular_and_ideal_sort_bin {K : Type*} [Field K] {n : ℕ}
    {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K} {d : Fin (n + 1) → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f)) :
    IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn (f ∘ Tuple.sort d)) ∧
      Ideal.ofList (List.ofFn f) = Ideal.ofList (List.ofFn (f ∘ Tuple.sort d)) := by
  let σ := Tuple.sort d
  have hperm : (List.ofFn f).Perm (List.ofFn (f ∘ σ)) := by
    have hfin : (List.finRange (n + 1)).Perm ((List.finRange (n + 1)).map σ) :=
      (List.perm_ext_iff_of_nodup (List.nodup_finRange _)
        ((List.nodup_finRange _).map σ.injective)).mpr fun i ↦ by
          simp only [List.mem_finRange, List.mem_map, true_and, true_iff]
          exact ⟨σ.symm i, σ.apply_symm_apply i⟩
    rw [List.ofFn_eq_map, List.ofFn_eq_map]
    simpa [List.map_map, Function.comp_def] using hfin.map f
  have hpos := pos_deg_of_isRegular_mvPolynomial (K := K) hreg hf
  exact ⟨hreg.of_perm_of_gradedRing (homogeneousSubmodule (Fin (n + 1)) K) hperm fun r hr ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d i, (hpos i).2, hf i⟩,
    Ideal.ofList_eq_of_perm hperm⟩

private lemma not_squarefree_rename_inl_equiv {k r : ℕ} {K : Type*} [Field K]
    {g : MvPolynomial (Fin (k + 1)) K} (hnsq : ¬ Squarefree g) :
    ¬ Squarefree (rename (finSumFinEquiv ∘ Sum.inl : Fin (k + 1) → Fin ((k + 1) + r)) g) := by
  intro hsq_emb
  let embL : Fin (k + 1) → Fin ((k + 1) + r) := finSumFinEquiv ∘ Sum.inl
  let π := aeval (R := K) fun s : Fin ((k + 1) + r) ↦
    Sum.elim X (fun _ : Fin r ↦ (0 : MvPolynomial (Fin (k + 1)) K)) (finSumFinEquiv.symm s)
  have hπ_back : ∀ q : MvPolynomial (Fin (k + 1)) K, π (rename embL q) = q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [π]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | mul_X x s hx =>
      rw [map_mul, map_mul, hx, rename_X]
      simp [π, embL]
  apply hnsq; intro q ⟨v, hv⟩
  have hq' : rename embL g = rename embL q * rename embL q * rename embL v := by
    rw [hv, map_mul, map_mul]
  have hunit : IsUnit (π (rename embL q)) :=
    (hsq_emb (rename embL q) ⟨rename embL v, hq'⟩).map π.toRingHom
  rwa [hπ_back] at hunit

private lemma not_squarefree_X_pow_ge_two {σ K : Type*} [Field K] (v : σ) {d : ℕ} (hd : 2 ≤ d) :
    ¬ Squarefree ((X v : MvPolynomial σ K) ^ d) := by
  intro hsq
  have hpow : (X v : MvPolynomial σ K) ^ d = X v * X v * X v ^ (d - 2) := by
    calc (X v : MvPolynomial σ K) ^ d = X v ^ (1 + 1 + (d - 2)) := by congr 1; omega
      _ = X v * X v * X v ^ (d - 2) := by rw [pow_add, pow_add, pow_one]
  have hunit : IsUnit (X v : MvPolynomial σ K) := hsq (X v) ⟨X v ^ (d - 2), hpow⟩
  have heval := hunit.map (eval fun _ : σ ↦ (0 : K))
  simp at heval

private lemma squarefree_C_of_squarefree {R : Type*} [CommRing R] [IsDomain R] (r : ℕ)
    {g : R} (hsq : Squarefree g) :
    Squarefree (C g : MvPolynomial (Fin r) R) := by
  have hg_ne : g ≠ 0 := hsq.ne_zero
  intro q ⟨v, hv⟩
  have hCg_ne : (C g : MvPolynomial (Fin r) R) ≠ 0 := C_ne_zero.mpr hg_ne
  have hq_ne : q ≠ 0 := fun h0 ↦ hCg_ne (by simp [hv, h0])
  have hv_ne : v ≠ 0 := fun h0 ↦ hCg_ne (by simp [hv, h0])
  have htot := congrArg totalDegree hv
  rw [totalDegree_C, totalDegree_mul_of_isDomain (mul_ne_zero hq_ne hq_ne) hv_ne,
    totalDegree_mul_of_isDomain hq_ne hq_ne] at htot
  have hqt0 : q.totalDegree = 0 := by omega
  have hvt0 : v.totalDegree = 0 := by omega
  have hqc := totalDegree_eq_zero_iff_eq_C.mp hqt0
  have hvc := totalDegree_eq_zero_iff_eq_C.mp hvt0
  have hc0 : g = q.coeff 0 * q.coeff 0 * v.coeff 0 := by
    have h0 := congrArg (fun p : MvPolynomial (Fin r) R ↦ p.coeff 0) hv
    rw [hqc, hvc, ← map_mul, ← map_mul, coeff_C, coeff_C, ite_eq_left rfl, ite_eq_left rfl] at h0
    exact h0
  rw [hqc]
  exact (hsq (q.coeff 0) ⟨v.coeff 0, hc0⟩).map C

private lemma squarefree_rename_inl_equiv {k r : ℕ} {K : Type*} [Field K]
    {g : MvPolynomial (Fin (k + 1)) K} (hsq : Squarefree g) :
    Squarefree (rename (finSumFinEquiv ∘ Sum.inl : Fin (k + 1) → Fin ((k + 1) + r)) g) := by
  let ψ :
      MvPolynomial (Fin ((k + 1) + r)) K ≃+* MvPolynomial (Fin r) (MvPolynomial (Fin (k + 1)) K) :=
    (((MvPolynomial.renameEquiv K finSumFinEquiv).symm.trans
      (MvPolynomial.renameEquiv K (Equiv.sumComm (Fin (k + 1)) (Fin r)))).trans
      (MvPolynomial.sumAlgEquiv K (Fin r) (Fin (k + 1)))).toRingEquiv
  have hψ_emb : ψ (rename (finSumFinEquiv ∘ Sum.inl) g) = C g := by
    have h1 : ((MvPolynomial.renameEquiv K finSumFinEquiv).symm.trans
        (MvPolynomial.renameEquiv K (Equiv.sumComm (Fin (k + 1)) (Fin r))))
        (rename (finSumFinEquiv ∘ Sum.inl) g) = rename Sum.inr g := by
      change rename (Equiv.sumComm (Fin (k + 1)) (Fin r))
        (rename finSumFinEquiv.symm (rename (finSumFinEquiv ∘ Sum.inl) g)) = rename Sum.inr g
      rw [rename_rename, rename_rename]
      congr 1; ext x; simp
    change (MvPolynomial.sumAlgEquiv K (Fin r) (Fin (k + 1)))
      (((MvPolynomial.renameEquiv K finSumFinEquiv).symm.trans
        (MvPolynomial.renameEquiv K (Equiv.sumComm (Fin (k + 1)) (Fin r))))
        (rename (finSumFinEquiv ∘ Sum.inl) g)) = C g
    rw [h1]
    exact AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr K (Fin r) (Fin (k + 1))) g
  intro q ⟨v, hv⟩
  have hψ_eq : C g = ψ q * ψ q * ψ v := by
    rw [← hψ_emb, hv, map_mul, map_mul]
  have hunit : IsUnit (ψ.symm (ψ q)) := (squarefree_C_of_squarefree r hsq (ψ q) ⟨ψ v, hψ_eq⟩).map
    ψ.symm.toRingHom
  simpa using hunit

private lemma binomial_completeIntersection_setup {k r : ℕ} (hk : 2 ≤ k)
    {K : Type*} [Field K] [CharZero K]
    {a b : Fin (k + 1) → ℕ} {aTail : Fin r → ℕ}
    (hb_pos : ∀ i : Fin k, 1 ≤ b i.succ) (hb0 : b 0 = ∑ i : Fin k, b i.succ)
    (hex_lt : ∃ i : Fin k, a i.succ < binomialQuotient a b * b i.succ)
    (haTail_pos : ∀ j : Fin r, 1 ≤ aTail j) :
    let eVar : Fin ((k + 1) + r) ≃ Fin ((k + r) + 1) := finCongr (Nat.add_right_comm k 1 r)
    ∃ (f' : Fin ((k + r) + 1) → MvPolynomial (Fin ((k + r) + 1)) K)
      (degs' : Fin ((k + r) + 1) → ℕ),
      (rename eVar (fullBinomialForm K a b aTail)).IsHomogeneous
        ((∑ i : Fin (k + 1), a i + b 0) + ∑ j : Fin r, aTail j) ∧
      (∀ u, (f' u).IsHomogeneous (degs' u)) ∧
      IsRegular (MvPolynomial (Fin ((k + r) + 1)) K) (List.ofFn f') ∧
      apolarAnnihilator (rename eVar (fullBinomialForm K a b aTail)) =
        Ideal.ofList (List.ofFn f') ∧
      f' 0 = rename (eVar ∘ (finSumFinEquiv ∘ Sum.inl)) (binomialQuasiMonomialGen hk K a b) ∧
      degs' 0 = a 0 + 1 ∧
      (∀ u : Fin (k + r), ¬ Squarefree (f' u.succ)) ∧
      (∏ u : Fin ((k + r) + 1), degs' u =
        (a 0 + 1) * (∏ i : Fin k, (a i.succ + b i.succ + 1)) * ∏ j : Fin r, (aTail j + 1)) ∧
      (Finset.univ.inf' Finset.univ_nonempty degs' = binomialRankTrueLambda a b aTail) ∧
      (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun u : Fin (k + r) ↦ degs' u.succ) =
        binomialRankTailMin hk a b aTail) := by
  let eVar : Fin ((k + 1) + r) ≃ Fin ((k + r) + 1) := finCongr (Nat.add_right_comm k 1 r)
  have hF_hom : (fullBinomialForm K a b aTail).IsHomogeneous
      ((∑ i : Fin (k + 1), a i + b 0) + ∑ j : Fin r, aTail j) :=
    isHomogeneous_disjointProdFin (isHomogeneous_multivariateBinomial hb0)
      (IsHomogeneous.prod Finset.univ _ aTail fun j _ ↦ isHomogeneous_X_pow j (aTail j))
  let m := binomialMinRatio hk a b
  have hm_lt := binomialMinRatio_lt_binomialQuotient hk hb_pos hex_lt
  have hb0_ge : 2 ≤ b 0 := two_le_b0 hk hb_pos hb0
  have hm1_b0 : (m + 1) * b 0 ≤ a 0 + 1 :=
    (Nat.mul_le_mul_right _ (by omega : m + 1 ≤ binomialQuotient a b)).trans
      (Nat.div_mul_le_self _ _)
  let G : MvPolynomial (Fin (k + 1)) K :=
    ∑ j ∈ Finset.Icc 1 (m + 1),
      C (((binomialA0 a b : K) / (binomialA1 a b : K)) ^ j) *
        X 0 ^ (a 0 + 1 - j * b 0) * (∏ i : Fin k, X i.succ ^ b i.succ) ^ j
  have hgen_eq : binomialQuasiMonomialGen hk K a b = X 0 ^ (a 0 + 1) + G := by
    rw [binomialQuasiMonomialGen, Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ _ + 1 + 1)]
    simp [G, m, Finset.Ico_add_one_right_eq_Icc]
  have hG_hom : G.IsHomogeneous (a 0 + 1) := by
    refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hjb : j * b 0 ≤ a 0 + 1 := (Nat.mul_le_mul_right _ hj.2).trans hm1_b0
    have hprod_b :
        ((∏ i : Fin k, (X i.succ : MvPolynomial (Fin (k + 1)) K) ^ b i.succ) ^ j).IsHomogeneous
          (j * b 0) := by
      have h1 : (∏ i : Fin k, (X i.succ : MvPolynomial (Fin (k + 1)) K) ^ b i.succ).IsHomogeneous
          (b 0) := hb0 ▸ IsHomogeneous.prod Finset.univ
            (fun i : Fin k ↦ (X i.succ : MvPolynomial (Fin (k + 1)) K) ^ b i.succ)
            (fun i : Fin k ↦ b i.succ) fun i _ ↦ isHomogeneous_X_pow i.succ (b i.succ)
      simpa [Nat.mul_comm] using h1.pow j
    convert ((isHomogeneous_X_pow 0 (a 0 + 1 - j * b 0)).C_mul _).mul hprod_b using 1
    omega
  have hG_deg0 : G.degreeOf 0 < a 0 + 1 := by
    rw [degreeOf_lt_iff (by omega)]
    intro d hd
    obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp (support_sum hd)
    rw [Finset.mem_Icc] at hj
    have hmon_eq : C (((binomialA0 a b : K) / (binomialA1 a b : K)) ^ j) *
        X 0 ^ (a 0 + 1 - j * b 0) * (∏ i : Fin k, X i.succ ^ b i.succ) ^ j =
        monomial (mvExp (a 0 + 1 - j * b 0) fun i ↦ j * b i.succ)
          (((binomialA0 a b : K) / (binomialA1 a b : K)) ^ j) := by
      rw [monomial_mvExp, ← Finset.prod_pow]; simp only [← pow_mul, mul_comm (b _), mul_assoc]
    rw [hmon_eq] at hdj
    rcases Finset.mem_singleton.mp (support_monomial_subset hdj) with rfl
    simp only [mvExp_zero]
    have hjb : 1 * b 0 ≤ j * b 0 := Nat.mul_le_mul_right _ hj.1
    omega
  have hreg1 := hgen_eq ▸ isRegular_quasiMonomial (K := K) (n := k) (a := Fin.cons (a 0 + 1)
    fun i : Fin k ↦ a i.succ + b i.succ + 1) hG_hom hG_deg0
    fun j : Fin k ↦ by simp
  let embL : Fin (k + 1) → Fin ((k + 1) + r) := finSumFinEquiv ∘ Sum.inl
  let embR : Fin r → Fin ((k + 1) + r) := finSumFinEquiv ∘ Sum.inr
  let f1 : Fin (k + 1) → MvPolynomial (Fin (k + 1)) K :=
    Fin.cons (binomialQuasiMonomialGen hk K a b)
      fun i : Fin k ↦ X i.succ ^ (a i.succ + b i.succ + 1)
  let degs : Fin ((k + 1) + r) → ℕ :=
    Fin.append (Fin.cons (a 0 + 1) fun i : Fin k ↦ a i.succ + b i.succ + 1)
      fun j : Fin r ↦ aTail j + 1
  let f : Fin ((k + 1) + r) → MvPolynomial (Fin ((k + 1) + r)) K :=
    Fin.append (fun i : Fin (k + 1) ↦ rename embL (f1 i))
      (fun j : Fin r ↦ (X (embR j) : MvPolynomial (Fin ((k + 1) + r)) K) ^ (aTail j + 1))
  have hf_hom : ∀ u, (f u).IsHomogeneous (degs u) := fun u ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
    · simp only [f, degs, Fin.append_left]
      let degs1 : Fin (k + 1) → ℕ :=
        Fin.cons (a 0 + 1) fun i : Fin k ↦ a i.succ + b i.succ + 1
      have hi : (f1 i).IsHomogeneous (degs1 i) := by
        refine Fin.cases (motive := fun i ↦ (f1 i).IsHomogeneous (degs1 i))
          ?_ (fun i' ↦ isHomogeneous_X_pow i'.succ _) i
        simpa [f1, degs1, hgen_eq] using (isHomogeneous_X_pow 0 (a 0 + 1)).add hG_hom
      intro s hs; by_contra hd; apply hs
      rw [coeff_rename_eq_zero]; intro m' hm'; subst hm'
      rw [coeff_rename_mapDomain embL (finSumFinEquiv.injective.comp Sum.inl_injective)] at hs
      have h1 := hi hs; simp only [Finsupp.weight_apply, smul_eq_mul] at hd h1
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)] at hd
      exact False.elim (hd h1)
    · simp only [f, degs, Fin.append_right]
      exact isHomogeneous_X_pow (embR j) (aTail j + 1)
  have hofFn_f : List.ofFn f =
      (List.ofFn f1).map (rename embL) ++
        (List.ofFn fun j : Fin r ↦
          (X j : MvPolynomial (Fin r) K) ^ (aTail j + 1)).map (rename embR) := by
    rw [List.ofFn_add]
    simp [f, List.map_ofFn, Function.comp_def, embR]
  have hreg_f : IsRegular (MvPolynomial (Fin ((k + 1) + r)) K) (List.ofFn f) := by
    rw [hofFn_f]
    let rsSum : List (MvPolynomial (Fin (k + 1) ⊕ Fin r) K) :=
      (List.ofFn f1).map (rename Sum.inl) ++
        (List.ofFn fun j : Fin r ↦ (X j : MvPolynomial (Fin r) K) ^ (aTail j + 1)).map
          (rename Sum.inr)
    have hmap : rsSum.map (rename finSumFinEquiv) =
        (List.ofFn f1).map (rename embL) ++
          (List.ofFn fun j : Fin r ↦
            (X j : MvPolynomial (Fin r) K) ^ (aTail j + 1)).map (rename embR) := by
      simp [rsSum, embL, embR, rename_rename, Function.comp_def]
    rw [← hmap]
    refine ((renameEquiv K finSumFinEquiv).toAddEquiv.isRegular_congr ?_).mp
      (isRegular_append_disjoint hreg1
        (isRegular_list_X_pow (K := K) (fun j : Fin r ↦ aTail j + 1) fun j ↦ by omega))
    exact List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun p _ x ↦ map_mul (rename finSumFinEquiv) p x)
  have hFperp : apolarAnnihilator (fullBinomialForm K a b aTail) = Ideal.ofList (List.ofFn f) := by
    rw [fullBinomialForm, apolarAnnihilator_mul_tailMonomial,
      apolarAnnihilator_multivariateBinomial hk hb_pos hb0 hex_lt, hofFn_f, Ideal.ofList_append]
    congr 1
    · rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]; congr 1; ext x; simp [f1, embL]; tauto
    · rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]; congr 1; ext x; simp [embR]
  let F' : MvPolynomial (Fin ((k + r) + 1)) K := rename eVar (fullBinomialForm K a b aTail)
  let f' : Fin ((k + r) + 1) → MvPolynomial (Fin ((k + r) + 1)) K :=
    fun u ↦ rename eVar (f (eVar.symm u))
  let degs' : Fin ((k + r) + 1) → ℕ := fun u ↦ degs (eVar.symm u)
  have hrename_hom : ∀ {p : MvPolynomial (Fin ((k + 1) + r)) K} {d : ℕ},
      p.IsHomogeneous d → (rename eVar p).IsHomogeneous d := by
    intro p d hp s hs; by_contra hd; apply hs
    rw [coeff_rename_eq_zero]; intro m' hm'; subst hm'
    rw [coeff_rename_mapDomain eVar eVar.injective] at hs
    have h1 := hp hs; simp only [Finsupp.weight_apply, smul_eq_mul] at hd h1
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)] at hd
    exact False.elim (hd h1)
  have hF'_hom : F'.IsHomogeneous ((∑ i : Fin (k + 1), a i + b 0) + ∑ j : Fin r, aTail j) :=
    hrename_hom hF_hom
  have hf'_hom : ∀ u : Fin ((k + r) + 1), (f' u).IsHomogeneous (degs' u) :=
    fun u ↦ hrename_hom (hf_hom (eVar.symm u))
  have hreg_map : IsRegular (MvPolynomial (Fin ((k + r) + 1)) K)
      ((List.ofFn f).map (rename eVar)) := by
    refine ((renameEquiv K eVar).toAddEquiv.isRegular_congr ?_).mp hreg_f
    exact List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun p _ x ↦ map_mul (rename eVar) p x)
  have hperm_map : ((List.ofFn f).map (rename eVar)).Perm (List.ofFn f') := by
    have hfin : ((List.finRange ((k + 1) + r)).map eVar).Perm (List.finRange ((k + r) + 1)) :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map eVar.injective)
        (List.nodup_finRange _)).mpr fun u ↦ by
          simp only [List.mem_map, List.mem_finRange, true_and]
          exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨eVar.symm u, eVar.apply_symm_apply u⟩⟩
    rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
    simpa [f', List.map_map, Function.comp_def] using
      hfin.map (fun u ↦ rename eVar (f (eVar.symm u)))
  have hpos_map : ∀ r ∈ (List.ofFn f).map (rename eVar), ∃ d > 0, r.IsHomogeneous d := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨degs i, ?_, hrename_hom (hf_hom i)⟩
    refine Fin.addCases (fun i1 ↦ Fin.cases ?_ (fun i2 ↦ ?_) i1) (fun j ↦ ?_) i <;> simp [degs]
  have hreg_f' : IsRegular (MvPolynomial (Fin ((k + r) + 1)) K) (List.ofFn f') :=
    hreg_map.of_perm_of_gradedRing (homogeneousSubmodule (Fin ((k + r) + 1)) K) hperm_map hpos_map
  have hdiff_ren : ∀ (q G : MvPolynomial (Fin ((k + 1) + r)) K),
      diffOp (rename eVar q) (rename eVar G) = rename eVar (diffOp q G) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => intro G; simp
    | add a b ha hb => intro G; simp [ha, hb]
    | mul_X a i ha =>
      intro G
      rw [map_mul, rename_X, diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe,
        pderiv_rename eVar.injective, ha, diffOp_mul, mul_apply_eq_comp, diffOp_X,
        Derivation.coeFn_coe]
  have hF'_perp : apolarAnnihilator F' = Ideal.ofList (List.ofFn f') := by
    have hann_ren : apolarAnnihilator F' =
        (apolarAnnihilator (fullBinomialForm K a b aTail)).map (rename eVar) := by
      ext p; constructor
      · intro hp
        have hp' : rename eVar.symm p ∈ apolarAnnihilator (fullBinomialForm K a b aTail) := by
          rw [mem_apolarAnnihilator_iff] at hp ⊢
          apply (rename_injective eVar eVar.injective)
          have h1 := hdiff_ren (rename eVar.symm p) (fullBinomialForm K a b aTail)
          simp only [rename_rename, Equiv.self_comp_symm, rename_id, AlgHom.id_apply] at h1
          dsimp only [F'] at hp
          rw [← h1, hp, map_zero]
        have hmem := Ideal.mem_map_of_mem (rename (R := K) eVar) hp'
        rwa [rename_rename, Equiv.self_comp_symm, rename_id] at hmem
      · intro hp
        obtain ⟨q, hq, rfl⟩ := (Ideal.mem_map_iff_of_surjective (rename eVar)
          (rename_surjective eVar eVar.surjective)).mp hp
        rw [mem_apolarAnnihilator_iff] at hq ⊢
        rw [hdiff_ren, hq, map_zero]
    rw [hann_ren, hFperp, Ideal.ofList, Ideal.ofList, Ideal.map_span]
    congr 1; ext x; constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := (Set.mem_image _ _ _).mp hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      exact List.mem_ofFn.mpr ⟨eVar i, by simp [f']⟩
    · intro hx
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨f (eVar.symm u), List.mem_ofFn.mpr ⟨eVar.symm u, rfl⟩, rfl⟩
  have heVar0 : eVar.symm 0 = 0 := rfl
  have hf'0 : f' 0 = rename (eVar ∘ embL) (binomialQuasiMonomialGen hk K a b) := by
    dsimp only [f']
    rw [heVar0]
    change rename eVar (rename embL (binomialQuasiMonomialGen hk K a b)) = _
    rw [rename_rename]
  have hdegs'0 : degs' 0 = a 0 + 1 := by
    dsimp only [degs']
    rw [heVar0]; rfl
  have htail_nsq : ∀ u : Fin (k + r), ¬ Squarefree (f' u.succ) := by
    intro u
    have hne0 : eVar.symm u.succ ≠ 0 := fun h0 ↦ by
      have := congrArg eVar h0
      simp only [Equiv.apply_symm_apply, ← heVar0] at this
      exact Fin.succ_ne_zero u this
    have hnsq_orig : ¬ Squarefree (f (eVar.symm u.succ)) := by
      exact Fin.addCases (motive := fun x ↦ x ≠ 0 → ¬ Squarefree (f x))
        (fun i hi ↦ by
          refine Fin.cases (fun h0 ↦ (h0 rfl).elim) (fun i' _ ↦ ?_) i hi
          simp only [f, Fin.append_left, f1, Fin.cons_succ, map_pow, rename_X]
          have hb := hb_pos i'
          exact not_squarefree_X_pow_ge_two _ (by omega))
        (fun j _ ↦ by
          simp only [f, Fin.append_right]
          have hj := haTail_pos j
          exact not_squarefree_X_pow_ge_two _ (by omega))
        (eVar.symm u.succ) hne0
    intro hsq
    apply hnsq_orig
    intro q ⟨v, hv⟩
    have hq' : f' u.succ = rename eVar q * rename eVar q * rename eVar v := by
      dsimp only [f']; rw [hv, map_mul, map_mul]
    have hunit : IsUnit (rename eVar.symm (rename eVar q)) :=
      (hsq (rename eVar q) ⟨rename eVar v, hq'⟩).map (rename eVar.symm).toRingHom
    rwa [rename_rename, Equiv.symm_comp_self, rename_id] at hunit
  have hprod_eq : ∏ u : Fin ((k + r) + 1), degs' u =
      (a 0 + 1) * (∏ i : Fin k, (a i.succ + b i.succ + 1)) * ∏ j : Fin r, (aTail j + 1) := by
    rw [Equiv.prod_comp eVar.symm degs, Fin.prod_univ_add, Fin.prod_univ_succ]
    simp only [degs, Fin.append_left, Fin.append_right, Fin.cons_zero, Fin.cons_succ]
  have hlam_eq :
      Finset.univ.inf' Finset.univ_nonempty degs' = binomialRankTrueLambda a b aTail := by
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun v _ ↦ ?_
      have hle := Finset.inf'_le degs' (Finset.mem_univ (eVar v))
      dsimp only [degs'] at hle
      rwa [Equiv.symm_apply_apply] at hle
    · refine Finset.le_inf' _ _ fun u _ ↦ ?_
      exact Finset.inf'_le _ (Finset.mem_univ (eVar.symm u))
  have htail_min_eq : Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun u : Fin (k + r) ↦ degs' u.succ) = binomialRankTailMin hk a b aTail := by
    let eTail : Fin (k + r) ≃ Fin k ⊕ Fin r := finSumFinEquiv.symm
    have hdeg_tail : ∀ u : Fin (k + r),
        degs' u.succ = (Fin.append (fun i : Fin k ↦ a i.succ + b i.succ + 1)
          fun j : Fin r ↦ aTail j + 1) (finSumFinEquiv (eTail u)) := fun u ↦ by
      have hsymm_eq : eVar.symm u.succ =
          Sum.elim (fun i : Fin k ↦ Fin.castAdd r i.succ) (fun j : Fin r ↦ Fin.natAdd (k + 1) j)
            (eTail u) := by
        rcases h : eTail u with i | j
        · have hu : u = finSumFinEquiv (Sum.inl i) :=
            eTail.injective (by simp [eTail, h])
          ext; simp [hu, eVar, finSumFinEquiv]
        · have hu : u = finSumFinEquiv (Sum.inr j) :=
            eTail.injective (by simp [eTail, h])
          ext; simp [hu, eVar, finSumFinEquiv]; omega
      rcases h : eTail u with i | j <;>
        simp [degs', degs, hsymm_eq, h, Fin.append_left, Fin.append_right]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun v _ ↦ ?_
      have hv_eq := hdeg_tail (eTail.symm (finSumFinEquiv.symm v))
      simp only [Equiv.apply_symm_apply] at hv_eq
      rw [← hv_eq]
      exact Finset.inf'_le _ (Finset.mem_univ _)
    · refine Finset.le_inf' _ _ fun u _ ↦ ?_
      rw [hdeg_tail u]
      exact Finset.inf'_le _ (Finset.mem_univ _)
  exact ⟨f', degs', hF'_hom, hf'_hom, hreg_f', hF'_perp, hf'0, hdegs'0, htail_nsq,
    hprod_eq, hlam_eq, htail_min_eq⟩

/-- **Waring rank of complete-intersection binomials, non-squarefree branch
(`\label{Thm:BinomialRank}`)**:
over an algebraically closed field `K` of characteristic zero, for `2 ≤ k`, `b_i ≥ 1`
(`1 ≤ i ≤ k`), `b_0 = ∑_{i=1}^k b_i`, `∃ i, a_i < ⌊(a_0 + 1)/b_0⌋ b_i`, `aTail j ≥ 1`, and
`¬ Squarefree (binomialQuasiMonomialGen hk K a b)` (which holds in particular whenever
`2 ≤ a 0 + 1 - (binomialMinRatio hk a b + 1) * b 0`),
`waringRank (fullBinomialForm K a b aTail) d` equals
`((a 0 + 1) * (∏ i : Fin k, (a i.succ + b i.succ + 1)) * ∏ j : Fin r, (aTail j + 1)) /`
`binomialRankTrueLambda a b aTail`. -/
theorem waringRank_binomial_completeIntersection {k r : ℕ} (hk : 2 ≤ k)
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {a b : Fin (k + 1) → ℕ} {aTail : Fin r → ℕ}
    (hb_pos : ∀ i : Fin k, 1 ≤ b i.succ) (hb0 : b 0 = ∑ i : Fin k, b i.succ)
    (hex_lt : ∃ i : Fin k, a i.succ < binomialQuotient a b * b i.succ)
    (haTail_pos : ∀ j : Fin r, 1 ≤ aTail j)
    (hnsq : ¬ Squarefree (binomialQuasiMonomialGen hk K a b)) :
    waringRank (fullBinomialForm K a b aTail)
        ((∑ i : Fin (k + 1), a i + b 0) + ∑ j : Fin r, aTail j) =
      ((a 0 + 1) * (∏ i : Fin k, (a i.succ + b i.succ + 1)) * ∏ j : Fin r, (aTail j + 1)) /
        binomialRankTrueLambda a b aTail := by
  let eVar : Fin ((k + 1) + r) ≃ Fin ((k + r) + 1) := finCongr (Nat.add_right_comm k 1 r)
  obtain ⟨f', degs', hF'_hom, hf'_hom, hreg_f', hF'_perp, hf'0, _, htail_nsq,
    hprod_eq, hlam_eq, _⟩ :=
    binomial_completeIntersection_setup hk (K := K) hb_pos hb0 hex_lt haTail_pos
  have hall_nsq' : ∀ u : Fin ((k + r) + 1), ¬ Squarefree (f' u) := by
    refine Fin.cases ?_ htail_nsq
    rw [hf'0]
    intro hsq
    have hsq_inl : Squarefree
        (rename (finSumFinEquiv ∘ Sum.inl : Fin (k + 1) → Fin ((k + 1) + r))
          (binomialQuasiMonomialGen hk K a b)) := by
      intro q ⟨v, hv⟩
      have hq' : rename (eVar ∘ finSumFinEquiv ∘ Sum.inl) (binomialQuasiMonomialGen hk K a b) =
          rename eVar q * rename eVar q * rename eVar v := by
        have hv' := congrArg (rename eVar) hv
        rwa [rename_rename, map_mul, map_mul] at hv'
      have hunit : IsUnit (rename eVar.symm (rename eVar q)) :=
        (hsq (rename eVar q) ⟨rename eVar v, hq'⟩).map (rename eVar.symm).toRingHom
      rwa [rename_rename, Equiv.symm_comp_self, rename_id] at hunit
    exact not_squarefree_rename_inl_equiv hnsq hsq_inl
  obtain ⟨hreg_sort, hideal_sort⟩ := isRegular_and_ideal_sort_bin hf'_hom hreg_f'
  let σ := Tuple.sort degs'
  have hmono_sort : Monotone (degs' ∘ σ) := Tuple.monotone_sort degs'
  have hmin_eq : (degs' ∘ σ) 0 = binomialRankTrueLambda a b aTail := by
    rw [← hlam_eq]
    refine le_antisymm ?_ (Finset.inf'_le degs' (Finset.mem_univ (σ 0)))
    refine Finset.le_inf' _ _ fun u _ ↦ ?_
    simpa [Function.comp_apply] using hmono_sort (Fin.zero_le (σ.symm u))
  obtain ⟨-, hrk⟩ := waringRank_eq_prod_div_of_completeIntersection hF'_hom
    (fun u ↦ hf'_hom (σ u)) hmono_sort hreg_sort (hF'_perp.trans hideal_sort) (k := 0)
    (hall_nsq' (σ 0)) (isReduced_proj_prefixHomogIdeal_zero (fun u ↦ hf'_hom (σ u)) hreg_sort)
  simp only [Function.comp_apply] at hmin_eq
  rw [← waringRank_rename_equiv eVar, hrk, Equiv.prod_comp σ degs', hprod_eq, hmin_eq]

/-- **Waring rank of complete-intersection binomials, squarefree branch
(`\label{Thm:BinomialRank}` via `\label{Thm:MainRank}`)**:
when `Squarefree (binomialQuasiMonomialGen hk K a b)` holds (which can occur when
`a_0 + 1 - (m + 1)b_0 ≤ 1`), `X_0^{a_0+1} + G` is the unique reduced generator of `F^⊥`, so
`waringRank (fullBinomialForm K a b aTail) d` equals
`((a 0 + 1) * (∏ i : Fin k, (a i.succ + b i.succ + 1)) * ∏ j : Fin r, (aTail j + 1)) /`
`binomialRankTailMin hk a b aTail`. -/
theorem waringRank_binomial_completeIntersection_of_squarefree {k r : ℕ} (hk : 2 ≤ k)
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {a b : Fin (k + 1) → ℕ} {aTail : Fin r → ℕ}
    (hb_pos : ∀ i : Fin k, 1 ≤ b i.succ) (hb0 : b 0 = ∑ i : Fin k, b i.succ)
    (hex_lt : ∃ i : Fin k, a i.succ < binomialQuotient a b * b i.succ)
    (haTail_pos : ∀ j : Fin r, 1 ≤ aTail j)
    (hsq : Squarefree (binomialQuasiMonomialGen hk K a b)) :
    waringRank (fullBinomialForm K a b aTail)
        ((∑ i : Fin (k + 1), a i + b 0) + ∑ j : Fin r, aTail j) =
      ((a 0 + 1) * (∏ i : Fin k, (a i.succ + b i.succ + 1)) * ∏ j : Fin r, (aTail j + 1)) /
        binomialRankTailMin hk a b aTail := by
  have : NeZero (k + r) := ⟨by omega⟩
  let eVar : Fin ((k + 1) + r) ≃ Fin ((k + r) + 1) := finCongr (Nat.add_right_comm k 1 r)
  obtain ⟨f', degs', hF'_hom, hf'_hom, hreg_f', hF'_perp, hf'0, hdegs'0, htail_nsq,
    hprod_eq, _, htail_min_eq⟩ :=
    binomial_completeIntersection_setup hk (K := K) hb_pos hb0 hex_lt haTail_pos
  have hsq0 : Squarefree (f' 0) := by
    rw [hf'0]
    have hsq_inl := squarefree_rename_inl_equiv (r := r) hsq
    intro q ⟨v, hv⟩
    have hq' : rename (finSumFinEquiv ∘ Sum.inl : Fin (k + 1) → Fin ((k + 1) + r))
        (binomialQuasiMonomialGen hk K a b) =
        rename eVar.symm q * rename eVar.symm q * rename eVar.symm v := by
      have h1 := congrArg (rename eVar.symm) hv
      rw [rename_rename, map_mul, map_mul] at h1
      have hcomp : eVar.symm ∘ eVar ∘ finSumFinEquiv ∘ Sum.inl =
          (finSumFinEquiv ∘ Sum.inl : Fin (k + 1) → Fin ((k + 1) + r)) := by
        ext x; simp
      rwa [hcomp] at h1
    have hunit : IsUnit (rename eVar (rename eVar.symm q)) :=
      (hsq_inl (rename eVar.symm q) ⟨rename eVar.symm v, hq'⟩).map (rename eVar).toRingHom
    rwa [rename_rename, Equiv.self_comp_symm, rename_id] at hunit
  let degsTail : Fin (k + r) → ℕ := fun u ↦ degs' u.succ
  let τ : Fin (k + r) ≃ Fin (k + r) := Tuple.sort degsTail
  have hmono_tail : Monotone (degsTail ∘ τ) := Tuple.monotone_sort degsTail
  have htail0_min : degsTail (τ 0) = binomialRankTailMin hk a b aTail := by
    rw [← htail_min_eq]
    refine le_antisymm ?_ (Finset.inf'_le degsTail (Finset.mem_univ (τ 0)))
    refine Finset.le_inf' _ _ fun u _ ↦ ?_
    simpa [Function.comp_apply] using hmono_tail (Fin.zero_le (τ.symm u))
  by_cases hle0 : degs' 0 ≤ degsTail (τ 0)
  · let σ₁ : Fin ((k + r) + 1) ≃ Fin ((k + r) + 1) :=
      { toFun := Fin.cases 0 (fun u ↦ (τ u).succ)
        invFun := Fin.cases 0 (fun u ↦ (τ.symm u).succ)
        left_inv := Fin.cases rfl (fun u ↦ by simp)
        right_inv := Fin.cases rfl (fun u ↦ by simp) }
    have hperm₁ : (List.ofFn f').Perm (List.ofFn (f' ∘ σ₁)) := by
      have hfin : (List.finRange ((k + r) + 1)).Perm ((List.finRange ((k + r) + 1)).map σ₁) :=
        (List.perm_ext_iff_of_nodup (List.nodup_finRange _)
          ((List.nodup_finRange _).map σ₁.injective)).mpr fun i ↦ by
            simp only [List.mem_finRange, List.mem_map, true_and, true_iff]
            exact ⟨σ₁.symm i, σ₁.apply_symm_apply i⟩
      rw [List.ofFn_eq_map, List.ofFn_eq_map]
      simpa [List.map_map, Function.comp_def] using hfin.map f'
    have hpos' := pos_deg_of_isRegular_mvPolynomial hreg_f' hf'_hom
    have hreg₁ : IsRegular (MvPolynomial (Fin ((k + r) + 1)) K) (List.ofFn (f' ∘ σ₁)) :=
      hreg_f'.of_perm_of_gradedRing (homogeneousSubmodule (Fin ((k + r) + 1)) K) hperm₁
        fun r hr ↦ by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨degs' i, (hpos' i).2, hf'_hom i⟩
    have hideal₁ : Ideal.ofList (List.ofFn f') = Ideal.ofList (List.ofFn (f' ∘ σ₁)) :=
      Ideal.ofList_eq_of_perm hperm₁
    have hmono₁ : Monotone (degs' ∘ σ₁) := fun i j ↦ by
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · refine Fin.cases (fun _ ↦ le_rfl) (fun j' _ ↦ ?_) j
        simp only [Function.comp_apply, σ₁]
        exact hle0.trans (hmono_tail (Fin.zero_le j'))
      · refine Fin.cases (fun h0 ↦ (Nat.not_succ_le_zero i'.1 h0).elim) (fun j' hle ↦ ?_) j
        simp only [Function.comp_apply, σ₁]
        exact hmono_tail (Fin.succ_le_succ_iff.mp hle)
    obtain ⟨-, hrk⟩ := waringRank_eq_prod_div_of_completeIntersection hF'_hom
      (fun u ↦ hf'_hom (σ₁ u)) hmono₁ hreg₁ (hF'_perp.trans hideal₁) (k := ⟨1, by omega⟩)
      (by
        have h1_eq : (⟨1, by omega⟩ : Fin ((k + r) + 1)) = (0 : Fin (k + r)).succ := rfl
        rw [h1_eq]; exact htail_nsq (τ 0))
      (isReduced_proj_prefixHomogIdeal_one_of_squarefree (by omega)
        (fun u ↦ hf'_hom (σ₁ u)) hreg₁ hsq0)
    have h1_deg : degs' (σ₁ ⟨1, by omega⟩) = binomialRankTailMin hk a b aTail := by
      have h1_eq : (⟨1, by omega⟩ : Fin ((k + r) + 1)) = (0 : Fin (k + r)).succ := rfl
      rw [h1_eq]; exact htail0_min
    rw [← waringRank_rename_equiv eVar, hrk, Equiv.prod_comp σ₁ degs', hprod_eq, h1_deg]
  · obtain ⟨hreg_sort, hideal_sort⟩ := isRegular_and_ideal_sort_bin hf'_hom hreg_f'
    let σ := Tuple.sort degs'
    have hmono_sort : Monotone (degs' ∘ σ) := Tuple.monotone_sort degs'
    have hmin_eq : degs' (σ 0) = binomialRankTailMin hk a b aTail := by
      rw [← htail0_min]
      refine le_antisymm ?_ ?_
      · simpa [Function.comp_apply] using hmono_sort (Fin.zero_le (σ.symm (τ 0).succ))
      · rcases Fin.eq_zero_or_eq_succ (σ 0) with h0 | ⟨u, hu⟩
        · have hle_all : (degs' ∘ σ) 0 ≤ degs' (τ 0).succ := by
            simpa [Function.comp_apply] using
              hmono_sort (Fin.zero_le (σ.symm (τ 0).succ))
          simp only [Function.comp_apply, h0] at hle_all
          exact (hle0 hle_all).elim
        · simp only [hu]
          rw [htail0_min, ← htail_min_eq]
          exact Finset.inf'_le degsTail (Finset.mem_univ u)
    have hσ0_ne : σ 0 ≠ 0 := fun h0 ↦ by
      have : degs' (σ 0) = degs' 0 := by simp [h0]
      omega
    obtain ⟨u₀, hu₀⟩ := Fin.eq_succ_of_ne_zero hσ0_ne
    obtain ⟨-, hrk⟩ := waringRank_eq_prod_div_of_completeIntersection hF'_hom
      (fun u ↦ hf'_hom (σ u)) hmono_sort hreg_sort (hF'_perp.trans hideal_sort) (k := 0)
      (by simp only [hu₀]; exact htail_nsq u₀)
      (isReduced_proj_prefixHomogIdeal_zero (fun u ↦ hf'_hom (σ u)) hreg_sort)
    rw [← waringRank_rename_equiv eVar, hrk, Equiv.prod_comp σ degs', hprod_eq, hmin_eq]

/-- **Complete Waring rank formula for complete-intersection binomials
(`\label{Thm:BinomialRank}`)**:
combines the non-squarefree branch (`binomialRankTrueLambda`) and squarefree branch
(`binomialRankTailMin`) for all `k ≥ 2`, `r ≥ 0` over any algebraically closed field `K` of
characteristic zero. -/
theorem waringRank_binomial_completeIntersection_all {k r : ℕ} (hk : 2 ≤ k)
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {a b : Fin (k + 1) → ℕ} {aTail : Fin r → ℕ}
    (hb_pos : ∀ i : Fin k, 1 ≤ b i.succ) (hb0 : b 0 = ∑ i : Fin k, b i.succ)
    (hex_lt : ∃ i : Fin k, a i.succ < binomialQuotient a b * b i.succ)
    (haTail_pos : ∀ j : Fin r, 1 ≤ aTail j) :
    waringRank (fullBinomialForm K a b aTail)
        ((∑ i : Fin (k + 1), a i + b 0) + ∑ j : Fin r, aTail j) =
      @ite _ (¬ Squarefree (binomialQuasiMonomialGen hk K a b)) (Classical.dec _)
        (((a 0 + 1) * (∏ i : Fin k, (a i.succ + b i.succ + 1)) * ∏ j : Fin r, (aTail j + 1)) /
          binomialRankTrueLambda a b aTail)
        (((a 0 + 1) * (∏ i : Fin k, (a i.succ + b i.succ + 1)) * ∏ j : Fin r, (aTail j + 1)) /
          binomialRankTailMin hk a b aTail) := by
  by_cases hsq : Squarefree (binomialQuasiMonomialGen hk K a b)
  · split_ifs
    exact waringRank_binomial_completeIntersection_of_squarefree hk hb_pos hb0 hex_lt haTail_pos hsq
  · split_ifs
    exact waringRank_binomial_completeIntersection hk hb_pos hb0 hex_lt haTail_pos hsq

end BinomialRankAndExamples

end Papers.arxiv_2610_18346
