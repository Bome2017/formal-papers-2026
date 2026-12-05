module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyin Wang, "Primitive inhomogeneous
   approximation for fixed non-singular frequencies", arXiv:2606.04371,
   https://arxiv.org/abs/2606.04371. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2606_04371.PackingAndSMBC
public import Papers.arxiv_2606_04371.WeylEquidistribution

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial

/-!
# Primitive Discrepancy Estimates Along Good Scales

This module formalizes the primitive discrepancy theorem along good scales for Xueyin Wang's
paper *"Primitive inhomogeneous approximation for fixed non-singular frequencies"*
(`arXiv:2606.04371`, `arXiv math.DS (2026)`).

## Main declarations

- **Primorial and Möbius sieve identities**: `primorialUpTo`, `primorialUpTo_pos`,
  `squarefree_primorialUpTo`, `prime_dvd_primorialUpTo_iff`, `sum_moebius_dvd_primorialUpTo`,
  `sum_moebius_div_pow_primorialUpTo`.
- **Sieved and primitive orbit counts**: `sievedCount`, `primCount`,
  `sievedCount_eq_sum_moebius_divCount`, `tendsto_sievedCount_div`,
  `tendsto_sievedCount_div_of_mem_nonSingularFreq`.
- **Large-prime tail estimates**: `largePrimeTailCount`, `primCount_le_sievedCount`,
  `sievedCount_sub_primCount_le_largePrimeTailCount`, `largePrimeTailCount_div_le`,
  `tendsto_primeCounting_div_atTop`, `largePrimeTailCount_div_le_of_two_le`,
  `limsup_largePrimeTailCount_div_le`.
- **Primitive discrepancy theorem**: `tendsto_primCount_div`,
  `tendsto_primCount_div_of_mem_nonSingularFreq`, `tendsto_primCount_unitCube_div`,
  `tendsto_card_filter_primitiveSet_div`.

## Source correspondence

- Section 3 (Primitive discrepancy estimates): `primorialUpTo` (`P_R`), `sievedCount` (`S_R(A, N)`),
  `primCount` (`P_b(A, N)`), `largePrimeTailCount` (`T_R(N)`),
  `sievedCount_eq_sum_moebius_divCount`, `tendsto_sievedCount_div`,
  `limsup_largePrimeTailCount_div_le`, and `tendsto_primCount_div`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_04371

open Filter MeasureTheory

/-! ### Primorial `P_R` and Möbius sieve identities -/

section PrimorialAndMoebius

/-- The primorial `P_R = ∏_{p ≤ R, p prime} p`. -/
def primorialUpTo (R : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesBelow (R + 1), p

/-- Unfolding lemma for `primorialUpTo`. -/
lemma primorialUpTo_def (R : ℕ) :
    primorialUpTo R = ∏ p ∈ Nat.primesBelow (R + 1), p :=
  rfl

/-- `primorialUpTo R` is always strictly positive. -/
lemma primorialUpTo_pos (R : ℕ) : 0 < primorialUpTo R :=
  primorial_pos R

/-- `primorialUpTo R` is always nonzero. -/
lemma primorialUpTo_ne_zero (R : ℕ) : primorialUpTo R ≠ 0 :=
  (primorialUpTo_pos R).ne'

/-- `primorialUpTo R` is squarefree. -/
theorem squarefree_primorialUpTo (R : ℕ) : Squarefree (primorialUpTo R) :=
  squarefree_primorial R

/-- A prime `p` divides `primorialUpTo R` if and only if `p ≤ R`. -/
theorem prime_dvd_primorialUpTo_iff {p R : ℕ} (hp : Nat.Prime p) :
    p ∣ primorialUpTo R ↔ p ≤ R :=
  hp.dvd_primorial_iff

/-- The prime factors of `primorialUpTo R` are precisely the primes `p ≤ R`. -/
theorem primeFactors_primorialUpTo (R : ℕ) :
    (primorialUpTo R).primeFactors = Nat.primesBelow (R + 1) :=
  primeFactors_primorial R

/-- For `1 ≤ n`, the joint greatest common divisor `gcdVec n m` is at least `1`. -/
lemma one_le_gcdVec {d n : ℕ} (hn : 1 ≤ n) (m : Fin d → ℤ) : 1 ≤ gcdVec n m :=
  Nat.gcd_pos_of_pos_left _ hn

private lemma divisors_filter_dvd_eq_divisors_gcd {g P : ℕ} (hP : P ≠ 0) :
    P.divisors.filter (· ∣ g) = (Nat.gcd g P).divisors := by
  ext r
  have hgcd0 : Nat.gcd g P ≠ 0 := fun h ↦ hP (Nat.gcd_eq_zero_iff.mp h).2
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  tauto

/-- Möbius indicator identity for coprimality with any nonzero `P : ℕ`:
`∑_{r ∣ P, r ∣ g} μ(r) = 1` if `Nat.Coprime g P`, and `0` otherwise. -/
theorem sum_moebius_dvd_eq_ite_coprime (g : ℕ) {P : ℕ} (hP : P ≠ 0) :
    (∑ r ∈ P.divisors, if r ∣ g then (ArithmeticFunction.moebius r : ℤ) else 0) =
      if Nat.Coprime g P then 1 else 0 := by
  rw [← Finset.sum_filter, divisors_filter_dvd_eq_divisors_gcd hP]
  have hzeta :
      ∑ r ∈ (Nat.gcd g P).divisors, ArithmeticFunction.moebius r =
        (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ))
          (Nat.gcd g P) :=
    ArithmeticFunction.coe_mul_zeta_apply.symm
  rw [hzeta, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

/-- Möbius indicator identity for coprimality with `primorialUpTo R`. -/
theorem sum_moebius_dvd_primorialUpTo (g R : ℕ) :
    (∑ r ∈ (primorialUpTo R).divisors,
        if r ∣ g then (ArithmeticFunction.moebius r : ℤ) else 0) =
      if Nat.Coprime g (primorialUpTo R) then 1 else 0 :=
  sum_moebius_dvd_eq_ite_coprime g (primorialUpTo_ne_zero R)

/-- Euler-product identity for the Möbius sum over divisors of `primorialUpTo R`:
`∑_{r ∣ P_R} μ(r) / r ^ (d + 1) = ∏_{p ≤ R} (1 - 1 / p ^ (d + 1))`. -/
theorem sum_moebius_div_pow_primorialUpTo (d R : ℕ) :
    ∑ r ∈ (primorialUpTo R).divisors,
        (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ (d + 1) =
      ∏ p ∈ Nat.primesBelow (R + 1), (1 - (1 : ℝ) / (p : ℝ) ^ (d + 1)) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun n ↦ if n = 0 then 0 else (1 : ℝ) / (n : ℝ) ^ (d + 1), by simp⟩
  have hf_apply : ∀ {n : ℕ}, n ≠ 0 → f n = (1 : ℝ) / (n : ℝ) ^ (d + 1) := fun {n} hn ↦ by
    simp [f, hn]
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], fun {m n} _ ↦ ?_⟩
    by_cases hm : m = 0
    · simp [f, hm]
    by_cases hn : n = 0
    · simp [f, hn]
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    rw [hf_apply hmn, hf_apply hm, hf_apply hn]
    push_cast
    rw [mul_pow]
    ring
  have hprod := hf.prodPrimeFactors_one_sub f (primorialUpTo_ne_zero R)
  rw [primeFactors_primorialUpTo R] at hprod
  symm
  calc
    ∏ p ∈ Nat.primesBelow (R + 1), (1 - (1 : ℝ) / (p : ℝ) ^ (d + 1))
      = ∏ p ∈ Nat.primesBelow (R + 1), (1 - f p) := by
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          rw [hf_apply (Nat.prime_of_mem_primesBelow hp).ne_zero]
    _ = ∑ r ∈ (primorialUpTo R).divisors, (ArithmeticFunction.moebius r : ℝ) * f r := hprod
    _ = ∑ r ∈ (primorialUpTo R).divisors,
          (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ (d + 1) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [hf_apply (Nat.pos_of_mem_divisors hr).ne', mul_one_div]

end PrimorialAndMoebius

/-! ### Sieved counts, primitive counts, and inclusion-exclusion -/

section SievedAndPrimitiveCount

/-- The `R`-sieved orbit count
`S_R(A, N) = #{ 1 ≤ n ≤ N : {n α} ∈ A, gcd(G_b(n), P_R) = 1 }`. -/
def sievedCount {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (R : ℕ)
    (A : Set (Fin d → ℝ)) (N : ℕ) : ℕ :=
  {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ fractVec ((n : ℝ) • α) ∈ A ∧
    Nat.Coprime (gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i)) (primorialUpTo R)}.ncard

/-- Unfolding lemma for `sievedCount`. -/
lemma sievedCount_def {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (R : ℕ)
    (A : Set (Fin d → ℝ)) (N : ℕ) :
    sievedCount α b R A N =
      {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ fractVec ((n : ℝ) • α) ∈ A ∧
        Nat.Coprime (gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i)) (primorialUpTo R)}.ncard :=
  rfl

/-- `Finset.filter` cardinality characterization of `sievedCount`. -/
lemma sievedCount_eq_card_filter {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (R : ℕ)
    (A : Set (Fin d → ℝ)) (N : ℕ)
    [DecidablePred fun n : ℕ ↦ fractVec ((n : ℝ) • α) ∈ A ∧
      Nat.Coprime (gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i)) (primorialUpTo R)] :
    sievedCount α b R A N =
      ((Finset.Icc 1 N).filter fun n : ℕ ↦
        fractVec ((n : ℝ) • α) ∈ A ∧
          Nat.Coprime (gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i)) (primorialUpTo R)).card := by
  rw [sievedCount_def]
  have hset :
      {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ fractVec ((n : ℝ) • α) ∈ A ∧
          Nat.Coprime (gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i)) (primorialUpTo R)} =
        (((Finset.Icc 1 N).filter fun n : ℕ ↦
          fractVec ((n : ℝ) • α) ∈ A ∧
            Nat.Coprime (gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i))
              (primorialUpTo R) : Finset ℕ) : Set ℕ) := by
    ext n
    simp [Finset.mem_Icc, and_assoc]
  rw [hset, Set.ncard_coe_finset]

/-- The primitive orbit count
`P_b(A, N) = #{ 1 ≤ n ≤ N : n ∈ 𝒫_b, {n α} ∈ A }`. -/
def primCount {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ)
    (A : Set (Fin d → ℝ)) (N : ℕ) : ℕ :=
  {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ n ∈ primitiveSet α b ∧ fractVec ((n : ℝ) • α) ∈ A}.ncard

/-- Unfolding lemma for `primCount`. -/
lemma primCount_def {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ)
    (A : Set (Fin d → ℝ)) (N : ℕ) :
    primCount α b A N =
      {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ n ∈ primitiveSet α b ∧ fractVec ((n : ℝ) • α) ∈ A}.ncard :=
  rfl

/-- `Finset.filter` cardinality characterization of `primCount`. -/
lemma primCount_eq_card_filter {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ)
    (A : Set (Fin d → ℝ)) (N : ℕ)
    [DecidablePred fun n : ℕ ↦ n ∈ primitiveSet α b ∧ fractVec ((n : ℝ) • α) ∈ A] :
    primCount α b A N =
      ((Finset.Icc 1 N).filter fun n : ℕ ↦
        n ∈ primitiveSet α b ∧ fractVec ((n : ℝ) • α) ∈ A).card := by
  rw [primCount_def]
  have hset :
      {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ n ∈ primitiveSet α b ∧ fractVec ((n : ℝ) • α) ∈ A} =
        (((Finset.Icc 1 N).filter fun n : ℕ ↦
          n ∈ primitiveSet α b ∧ fractVec ((n : ℝ) • α) ∈ A : Finset ℕ) : Set ℕ) := by
    ext n
    simp [Finset.mem_Icc, and_assoc]
  rw [hset, Set.ncard_coe_finset]

/-- On `unitCube d`, `primCount` counts all primitive indices `1 ≤ n ≤ N` in `primitiveSet α b`. -/
lemma primCount_unitCube_eq_ncard {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (N : ℕ) :
    primCount α b (unitCube d) N =
      {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ n ∈ primitiveSet α b}.ncard := by
  rw [primCount_def]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, fractVec_mem_unitCube, and_true]

/-- `Finset.filter` characterization of `primCount α b (unitCube d) N`. -/
lemma primCount_unitCube_eq_card_filter {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (N : ℕ)
    [DecidablePred fun n : ℕ ↦ n ∈ primitiveSet α b] :
    primCount α b (unitCube d) N =
      ((Finset.Icc 1 N).filter fun n : ℕ ↦ n ∈ primitiveSet α b).card := by
  rw [primCount_unitCube_eq_ncard]
  have hset :
      {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ n ∈ primitiveSet α b} =
        (((Finset.Icc 1 N).filter fun n : ℕ ↦ n ∈ primitiveSet α b : Finset ℕ) : Set ℕ) := by
    ext n
    simp [Finset.mem_Icc, and_assoc]
  rw [hset, Set.ncard_coe_finset]

/-- Exact Möbius inclusion-exclusion formula:
`S_R(A, N) = ∑_{r ∣ P_R} μ(r) * D_r(A, N)`. -/
theorem sievedCount_eq_sum_moebius_divCount {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ)
    (R : ℕ) (A : Set (Fin d → ℝ)) (N : ℕ) :
    (sievedCount α b R A N : ℝ) =
      ∑ r ∈ (primorialUpTo R).divisors,
        (ArithmeticFunction.moebius r : ℝ) * (divCount α b r A N : ℝ) := by
  classical
  let g : ℕ → ℕ := fun n ↦ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i)
  let base : Finset ℕ := (Finset.Icc 1 N).filter fun n : ℕ ↦ fractVec ((n : ℝ) • α) ∈ A
  have hs_int :
      (sievedCount α b R A N : ℤ) =
        ∑ r ∈ (primorialUpTo R).divisors,
          ArithmeticFunction.moebius r * (divCount α b r A N : ℤ) := by
    rw [sievedCount_eq_card_filter, ← Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
    change (∑ n ∈ base, ((if Nat.Coprime (g n) (primorialUpTo R) then 1 else 0 : ℕ) : ℤ)) = _
    have hstep1 :
        (∑ n ∈ base, ((if Nat.Coprime (g n) (primorialUpTo R) then 1 else 0 : ℕ) : ℤ)) =
          ∑ n ∈ base, ∑ r ∈ (primorialUpTo R).divisors,
            if r ∣ g n then ArithmeticFunction.moebius r else 0 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [sum_moebius_dvd_primorialUpTo (g n) R]
      split_ifs <;> simp
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hinner :
        (∑ n ∈ base, if r ∣ g n then ArithmeticFunction.moebius r else 0) =
          ArithmeticFunction.moebius r * ∑ n ∈ base, if r ∣ g n then (1 : ℤ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> simp
    rw [hinner]
    congr 1
    rw [divCount_eq_card_filter]
    have hfilter_eq :
        (Finset.Icc 1 N).filter (fun n : ℕ ↦ r ∣ g n ∧ fractVec ((n : ℝ) • α) ∈ A) =
          base.filter (fun n : ℕ ↦ r ∣ g n) := by
      ext n
      simp only [base, Finset.mem_filter, Finset.mem_Icc]
      tauto
    rw [hfilter_eq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> simp
  exact_mod_cast hs_int

/-- Asymptotic convergence of the `R`-sieved count `S_R(A, N) / N` as `N → ∞`. -/
theorem tendsto_sievedCount_div {d : ℕ} {α : Fin d → ℝ}
    (hα : UnitAddTorus.IsNonResonantModZ α) (b : Fin d → ℤ) (R : ℕ)
    {A : Set (Fin d → ℝ)} (hA : IsJordanMeasurable A) :
    Filter.Tendsto (fun N : ℕ ↦ (sievedCount α b R A N : ℝ) / (N : ℝ))
      Filter.atTop
      (nhds (volume.real A *
        ∏ p ∈ Nat.primesBelow (R + 1), (1 - (1 : ℝ) / (p : ℝ) ^ (d + 1)))) := by
  have hcongr :
      (fun N : ℕ ↦ (sievedCount α b R A N : ℝ) / (N : ℝ)) =
        fun N : ℕ ↦
          ∑ r ∈ (primorialUpTo R).divisors,
            (ArithmeticFunction.moebius r : ℝ) * ((divCount α b r A N : ℝ) / (N : ℝ)) := by
    ext N
    rw [sievedCount_eq_sum_moebius_divCount, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_div_assoc]
  rw [hcongr]
  have hsum_lim :
      ∑ r ∈ (primorialUpTo R).divisors,
          (ArithmeticFunction.moebius r : ℝ) * (volume.real A / (r : ℝ) ^ (d + 1)) =
        volume.real A *
          ∏ p ∈ Nat.primesBelow (R + 1), (1 - (1 : ℝ) / (p : ℝ) ^ (d + 1)) := by
    rw [← sum_moebius_div_pow_primorialUpTo d R, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [← hsum_lim]
  refine tendsto_finsetSum (primorialUpTo R).divisors fun r hr ↦ ?_
  have hr1 : 1 ≤ r := Nat.pos_of_mem_divisors hr
  exact tendsto_const_nhds.mul (tendsto_divCount_div hα b hr1 hA)

/-- Specialization of `tendsto_sievedCount_div` to non-singular frequencies
`α ∈ NonSingularFreq d`. -/
theorem tendsto_sievedCount_div_of_mem_nonSingularFreq {d : ℕ} {α : Fin d → ℝ}
    (hα : α ∈ NonSingularFreq d) (b : Fin d → ℤ) (R : ℕ)
    {A : Set (Fin d → ℝ)} (hA : IsJordanMeasurable A) :
    Filter.Tendsto (fun N : ℕ ↦ (sievedCount α b R A N : ℝ) / (N : ℝ))
      Filter.atTop
      (nhds (volume.real A *
        ∏ p ∈ Nat.primesBelow (R + 1), (1 - (1 : ℝ) / (p : ℝ) ^ (d + 1)))) :=
  tendsto_sievedCount_div (isNonResonantModZ_of_mem_nonSingularFreq hα) b R hA

end SievedAndPrimitiveCount

/-! ### Large-prime tail count `T_R(N)`, packing bound, and `p`-series tail -/

section LargePrimeTail

/-- The large-prime tail count `T_R(N)`: number of `1 ≤ n ≤ N` for which some prime `p > R`
divides `gcd(n, ⌊n α_1⌋ - b_1, …, ⌊n α_d⌋ - b_d)`. -/
def largePrimeTailCount {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (R N : ℕ) : ℕ :=
  {n : ℕ | 1 ≤ n ∧ n ≤ N ∧
    ∃ p : ℕ, Nat.Prime p ∧ R < p ∧
      p ∣ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i)}.ncard

/-- Unfolding lemma for `largePrimeTailCount`. -/
lemma largePrimeTailCount_def {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (R N : ℕ) :
    largePrimeTailCount α b R N =
      {n : ℕ | 1 ≤ n ∧ n ≤ N ∧
        ∃ p : ℕ, Nat.Prime p ∧ R < p ∧
          p ∣ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i)}.ncard :=
  rfl

/-- `Finset.filter` cardinality characterization of `largePrimeTailCount`. -/
lemma largePrimeTailCount_eq_card_filter {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (R N : ℕ)
    [DecidablePred fun n : ℕ ↦ ∃ p : ℕ, Nat.Prime p ∧ R < p ∧
      p ∣ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i)] :
    largePrimeTailCount α b R N =
      ((Finset.Icc 1 N).filter fun n : ℕ ↦
        ∃ p : ℕ, Nat.Prime p ∧ R < p ∧
          p ∣ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i)).card := by
  rw [largePrimeTailCount_def]
  have hset :
      {n : ℕ | 1 ≤ n ∧ n ≤ N ∧
          ∃ p : ℕ, Nat.Prime p ∧ R < p ∧
            p ∣ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i)} =
        (((Finset.Icc 1 N).filter fun n : ℕ ↦
          ∃ p : ℕ, Nat.Prime p ∧ R < p ∧
            p ∣ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i) : Finset ℕ) : Set ℕ) := by
    ext n
    simp [Finset.mem_Icc, and_assoc]
  rw [hset, Set.ncard_coe_finset]

/-- Coordinatewise divisibility characterization of `largePrimeTailCount`. -/
theorem largePrimeTailCount_eq_ncard_coord {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ)
    (R N : ℕ) :
    largePrimeTailCount α b R N =
      {n : ℕ | 1 ≤ n ∧ n ≤ N ∧
        ∃ p : ℕ, Nat.Prime p ∧ R < p ∧ p ∣ n ∧
          ∀ i : Fin d, (p : ℤ) ∣ ⌊(n : ℝ) * α i⌋ - b i}.ncard := by
  rw [largePrimeTailCount_def]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, intCast_dvd_gcdVec_iff]

/-- Every primitive index is counted by the `R`-sieved count: `P_b(A, N) ≤ S_R(A, N)`. -/
theorem primCount_le_sievedCount {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (R : ℕ)
    (A : Set (Fin d → ℝ)) (N : ℕ) :
    primCount α b A N ≤ sievedCount α b R A N := by
  classical
  rw [primCount_eq_card_filter, sievedCount_eq_card_filter]
  refine Finset.card_le_card fun n hn ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  obtain ⟨⟨hn1, hnN⟩, hnP, hnA⟩ := hn
  have hgcd : gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i) = 1 := (mem_primitiveSet_iff.mp hnP).2
  refine ⟨⟨hn1, hnN⟩, hnA, ?_⟩
  rw [hgcd]
  exact Nat.coprime_one_left _

/-- The difference `S_R(A, N) - P_b(A, N)` is bounded above by the large-prime tail `T_R(N)`. -/
theorem sievedCount_sub_primCount_le_largePrimeTailCount {d : ℕ} (α : Fin d → ℝ)
    (b : Fin d → ℤ) (R : ℕ) (A : Set (Fin d → ℝ)) (N : ℕ) :
    sievedCount α b R A N - primCount α b A N ≤ largePrimeTailCount α b R N := by
  classical
  let sSet : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦
    fractVec ((n : ℝ) • α) ∈ A ∧
      Nat.Coprime (gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i)) (primorialUpTo R)
  let pSet : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦
    n ∈ primitiveSet α b ∧ fractVec ((n : ℝ) • α) ∈ A
  let tSet : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦
    ∃ p : ℕ, Nat.Prime p ∧ R < p ∧ p ∣ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i)
  have hsub_ps : pSet ⊆ sSet := fun n hn ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    obtain ⟨⟨hn1, hnN⟩, hnP, hnA⟩ := hn
    have hgcd : gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i) = 1 := (mem_primitiveSet_iff.mp hnP).2
    exact ⟨⟨hn1, hnN⟩, hnA, hgcd ▸ Nat.coprime_one_left _⟩
  have hsub_diff : sSet \ pSet ⊆ tSet := fun n hn ↦ by
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnN⟩, hnA, hcop⟩, hnot⟩ := hn
    have hne1 : gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i) ≠ 1 := fun h1 ↦
      hnot ⟨⟨hn1, hnN⟩, mem_primitiveSet_iff.mpr ⟨hn1, h1⟩, hnA⟩
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hgt : R < p := by
      by_contra hle
      have hpR : p ∣ primorialUpTo R := (prime_dvd_primorialUpTo_iff hp).mpr (Nat.le_of_not_lt hle)
      have hdiv1 : p ∣ 1 := by
        simpa only [hcop.gcd_eq_one] using Nat.dvd_gcd hpdvd hpR
      exact hp.not_dvd_one hdiv1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnN⟩, ⟨p, hp, hgt, hpdvd⟩⟩
  rw [sievedCount_eq_card_filter, primCount_eq_card_filter, largePrimeTailCount_eq_card_filter]
  change sSet.card - pSet.card ≤ tSet.card
  rw [← Finset.card_sdiff_of_subset hsub_ps]
  exact Finset.card_le_card hsub_diff

/-- Real-valued inequalities `0 ≤ S_R(A, N) - P_b(A, N) ≤ T_R(N)`. -/
theorem sievedCount_sub_primCount_real_bounds {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ)
    (R : ℕ) (A : Set (Fin d → ℝ)) (N : ℕ) :
    0 ≤ (sievedCount α b R A N : ℝ) - (primCount α b A N : ℝ) ∧
      (sievedCount α b R A N : ℝ) - (primCount α b A N : ℝ) ≤
        (largePrimeTailCount α b R N : ℝ) := by
  have hle : primCount α b A N ≤ sievedCount α b R A N :=
    primCount_le_sievedCount α b R A N
  have hsub : sievedCount α b R A N - primCount α b A N ≤ largePrimeTailCount α b R N :=
    sievedCount_sub_primCount_le_largePrimeTailCount α b R A N
  refine ⟨?_, ?_⟩
  · have hleR : (primCount α b A N : ℝ) ≤ (sievedCount α b R A N : ℝ) := by
      exact_mod_cast hle
    linarith
  · have hsubR : ((sievedCount α b R A N - primCount α b A N : ℕ) : ℝ) ≤
        (largePrimeTailCount α b R N : ℝ) := by
      exact_mod_cast hsub
    rwa [Nat.cast_sub hle] at hsubR

/-- Packing bound for a single prime `p` along a good scale sequence `N`:
`D_p([0, 1)^d, N_j) ≤ packingConst d c₀ * (1 + (1 / p ^ d) * N_j)`. -/
theorem card_filter_dvd_gcdVec_unitCube_le {d : ℕ} (hd : 1 ≤ d) {α : Fin d → ℝ}
    {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (j : ℕ)
    (b : Fin d → ℤ) {p : ℕ} (hp : Nat.Prime p) :
    (divCount α b p (unitCube d) (N j) : ℝ) ≤
      packingConst d c₀ * (1 + (1 / (p : ℝ) ^ d) * (N j : ℝ)) := by
  classical
  let x : Fin d → ℝ := fun i ↦ ((b i % (p : ℤ) : ℤ) : ℝ) / (p : ℝ)
  let Q : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Set.Ico (x i) (x i + 1 / (p : ℝ))
  have hpb_sub : pullbackSet p b (unitCube d) ⊆ Q := by
    intro y hy
    have hsub := (mem_pullbackSet_iff.mp hy).1
    rw [mem_subCube_iff] at hsub
    intro i _
    have hi := hsub i
    refine ⟨hi.1, ?_⟩
    simpa [x, add_div] using hi.2
  have hncard_le :
      divCount α b p (unitCube d) (N j) ≤
        ((Finset.Icc 1 (N j / p)).filter fun ℓ : ℕ ↦ fractVec ((ℓ : ℝ) • α) ∈ Q).card := by
    rw [divCount_eq_ncard_pullbackSet α b hp.one_le (unitCube d) (N j)]
    let fSet : Finset ℕ := (Finset.Icc 1 (N j / p)).filter fun ℓ : ℕ ↦ fractVec ((ℓ : ℝ) • α) ∈ Q
    have hsub :
        {ℓ : ℕ | 1 ≤ ℓ ∧ ℓ ≤ N j / p ∧ fractVec ((ℓ : ℝ) • α) ∈ pullbackSet p b (unitCube d)} ⊆
          (fSet : Set ℕ) := by
      intro ℓ hℓ
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hℓ.1, hℓ.2.1⟩, hpb_sub hℓ.2.2⟩
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub fSet.finite_toSet
  have hle_cast :
      (divCount α b p (unitCube d) (N j) : ℝ) ≤
        (((Finset.Icc 1 (N j / p)).filter fun ℓ : ℕ ↦
          fractVec ((ℓ : ℝ) • α) ∈ Q).card : ℝ) := by
    exact_mod_cast hncard_le
  have hpack := card_filter_fractVec_mem_pi_Ico_le_of_le hd hG j (Nat.div_le_self (N j) p)
    x (by positivity : 0 ≤ (1 : ℝ) / (p : ℝ))
  simpa only [Q, one_div_pow] using hle_cast.trans hpack

/-- Upper bound for `largePrimeTailCount` by summing `divCount α b p (unitCube d) M` over
primes `R < p ≤ M`. -/
theorem largePrimeTailCount_le_sum_divCount {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ)
    (R M : ℕ) :
    largePrimeTailCount α b R M ≤
      ∑ p ∈ (Nat.primesBelow (M + 1)).filter (R < ·), divCount α b p (unitCube d) M := by
  classical
  let tailSet : Finset ℕ := (Finset.Icc 1 M).filter fun n : ℕ ↦
    ∃ p : ℕ, Nat.Prime p ∧ R < p ∧ p ∣ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i)
  let divSet : ℕ → Finset ℕ := fun p ↦ (Finset.Icc 1 M).filter fun n : ℕ ↦
    p ∣ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i) ∧ fractVec ((n : ℝ) • α) ∈ unitCube d
  have hsub : tailSet ⊆ ((Nat.primesBelow (M + 1)).filter (R < ·)).biUnion divSet := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnM⟩, p, hp, hpR, hpdvd⟩ := hn
    have hpn : p ∣ n := hpdvd.trans (gcdVec_dvd_left n _)
    have hpM : p ≤ M := (Nat.le_of_dvd (by omega) hpn).trans hnM
    rw [Finset.mem_biUnion]
    refine ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hpM, hp⟩, hpR⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnM⟩, hpdvd, fractVec_mem_unitCube _⟩
  rw [largePrimeTailCount_eq_card_filter]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [divCount_eq_card_filter]

/-- Packing + prime-counting bound for `T_R(N_j) / N_j` along a good scale sequence (`1 ≤ d`). -/
theorem largePrimeTailCount_div_le {d : ℕ} (hd : 1 ≤ d) {α : Fin d → ℝ} {c₀ : ℝ}
    {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ) (R j : ℕ) :
    (largePrimeTailCount α b R (N j) : ℝ) / (N j : ℝ) ≤
      packingConst d c₀ *
        ((Nat.primeCounting (N j) : ℝ) / (N j : ℝ) +
          ∑ p ∈ (Nat.primesBelow (N j + 1)).filter (R < ·), (1 : ℝ) / (p : ℝ) ^ d) := by
  let P : Finset ℕ := (Nat.primesBelow (N j + 1)).filter (R < ·)
  have hNpos : (0 : ℝ) < (N j : ℝ) := hG.pos_natCast j
  have htail_le :
      (largePrimeTailCount α b R (N j) : ℝ) ≤
        ∑ p ∈ P, packingConst d c₀ * (1 + (1 / (p : ℝ) ^ d) * (N j : ℝ)) := by
    have hnat : (largePrimeTailCount α b R (N j) : ℝ) ≤
        ∑ p ∈ P, (divCount α b p (unitCube d) (N j) : ℝ) := by
      exact_mod_cast largePrimeTailCount_le_sum_divCount α b R (N j)
    refine hnat.trans (Finset.sum_le_sum fun p hp ↦ ?_)
    have hprime : Nat.Prime p := Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1
    exact card_filter_dvd_gcdVec_unitCube_le hd hG j b hprime
  have hsum_eq :
      (∑ p ∈ P, packingConst d c₀ * (1 + (1 / (p : ℝ) ^ d) * (N j : ℝ))) / (N j : ℝ) =
        packingConst d c₀ *
          ((P.card : ℝ) / (N j : ℝ) + ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ d) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul]
    field_simp [hNpos.ne']
  have hcard_le : (P.card : ℝ) ≤ (Nat.primeCounting (N j) : ℝ) := by
    have hle : P.card ≤ Nat.primeCounting (N j) := by
      calc
        P.card ≤ (Nat.primesBelow (N j + 1)).card := Finset.card_filter_le _ _
        _ = Nat.primeCounting (N j) := by
          rw [← Nat.primesLE, Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast hle
  calc
    (largePrimeTailCount α b R (N j) : ℝ) / (N j : ℝ)
      ≤ (∑ p ∈ P, packingConst d c₀ * (1 + (1 / (p : ℝ) ^ d) * (N j : ℝ))) / (N j : ℝ) :=
        div_le_div_of_nonneg_right htail_le hNpos.le
    _ = packingConst d c₀ *
          ((P.card : ℝ) / (N j : ℝ) + ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ d) := hsum_eq
    _ ≤ packingConst d c₀ *
          ((Nat.primeCounting (N j) : ℝ) / (N j : ℝ) +
            ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ d) := by
        refine mul_le_mul_of_nonneg_left
          (add_le_add (div_le_div_of_nonneg_right hcard_le hNpos.le) le_rfl)
          (packingConst_pos d c₀).le

/-- Asymptotic prime-counting density bound `π(M) / M → 0` as `M → ∞`. -/
theorem tendsto_primeCounting_div_atTop :
    Filter.Tendsto (fun M : ℕ ↦ (Nat.primeCounting M : ℝ) / (M : ℝ))
      Filter.atTop (nhds 0) := by
  have hev := tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le one_pos)
  have hlog : Filter.Tendsto (fun M : ℕ ↦ (Real.log 4 + 1) / Real.log (M : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
  · exact Filter.Eventually.of_forall fun _ ↦ by positivity
  · filter_upwards [hev, Filter.eventually_ge_atTop 2] with M hM hM2
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    rw [Nat.floor_natCast] at hM
    calc
      (Nat.primeCounting M : ℝ) / (M : ℝ)
        ≤ ((Real.log 4 + 1) * (M : ℝ) / Real.log (M : ℝ)) / (M : ℝ) :=
          div_le_div_of_nonneg_right hM hMpos.le
      _ = (Real.log 4 + 1) / Real.log (M : ℝ) := by
          field_simp [hMpos.ne']

private lemma sum_Ioc_one_div_pow_le {d R M : ℕ} (hd : 2 ≤ d) (hR : 1 ≤ R) :
    ∑ m ∈ Finset.Ioc R (max R M), (1 : ℝ) / (m : ℝ) ^ d ≤ 1 / (R : ℝ) ^ (d - 1) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hd_split : d = 2 + (d - 2) := by omega
  have hd_sub_split : d - 1 = 1 + (d - 2) := by omega
  have hterm : ∀ m ∈ Finset.Ioc R (max R M),
      (1 : ℝ) / (m : ℝ) ^ d ≤ ((m : ℝ) ^ 2)⁻¹ * ((R : ℝ) ^ (d - 2))⁻¹ := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    have hmR : (R : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1.le
    have hpow_le : (R : ℝ) ^ (d - 2) ≤ (m : ℝ) ^ (d - 2) :=
      pow_le_pow_left₀ hRpos.le hmR (d - 2)
    have hpow_pos : (0 : ℝ) < (R : ℝ) ^ (d - 2) := pow_pos hRpos (d - 2)
    have hinv_le : ((m : ℝ) ^ (d - 2))⁻¹ ≤ ((R : ℝ) ^ (d - 2))⁻¹ :=
      (inv_le_inv₀ (pow_pos (hRpos.trans_le hmR) (d - 2)) hpow_pos).mpr hpow_le
    calc
      (1 : ℝ) / (m : ℝ) ^ d = ((m : ℝ) ^ 2)⁻¹ * ((m : ℝ) ^ (d - 2))⁻¹ := by
        conv_lhs => rw [hd_split, pow_add, one_div, mul_inv]
      _ ≤ ((m : ℝ) ^ 2)⁻¹ * ((R : ℝ) ^ (d - 2))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
  have hsum_sq :
      ∑ m ∈ Finset.Ioc R (max R M), ((m : ℝ) ^ 2)⁻¹ ≤ (R : ℝ)⁻¹ := by
    have htele := sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega : R ≠ 0) (le_max_left R M)
    have hnn : 0 ≤ ((max R M : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  calc
    ∑ m ∈ Finset.Ioc R (max R M), (1 : ℝ) / (m : ℝ) ^ d
      ≤ ∑ m ∈ Finset.Ioc R (max R M), ((m : ℝ) ^ 2)⁻¹ * ((R : ℝ) ^ (d - 2))⁻¹ :=
        Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.Ioc R (max R M), ((m : ℝ) ^ 2)⁻¹) * ((R : ℝ) ^ (d - 2))⁻¹ := by
        rw [← Finset.sum_mul]
    _ ≤ (R : ℝ)⁻¹ * ((R : ℝ) ^ (d - 2))⁻¹ :=
        mul_le_mul_of_nonneg_right hsum_sq (by positivity)
    _ = 1 / (R : ℝ) ^ (d - 1) := by
        conv_rhs => rw [hd_sub_split, pow_add, pow_one, one_div, mul_inv]

/-- Explicit `O(R ^ (1 - d))` bound for the finite tail sum over primes `R < p ≤ M` (`2 ≤ d`,
`1 ≤ R`). -/
theorem sum_primesBelow_filter_gt_one_div_pow_le {d R M : ℕ} (hd : 2 ≤ d) (hR : 1 ≤ R) :
    ∑ p ∈ (Nat.primesBelow (M + 1)).filter (R < ·), (1 : ℝ) / (p : ℝ) ^ d ≤
      1 / (R : ℝ) ^ (d - 1) := by
  have hsub : (Nat.primesBelow (M + 1)).filter (R < ·) ⊆ Finset.Ioc R (max R M) := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primesBelow] at hp
    rw [Finset.mem_Ioc]
    exact ⟨hp.2, le_trans (Nat.lt_succ_iff.mp hp.1.1) (le_max_right R M)⟩
  have hle :
      ∑ p ∈ (Nat.primesBelow (M + 1)).filter (R < ·), (1 : ℝ) / (p : ℝ) ^ d ≤
        ∑ m ∈ Finset.Ioc R (max R M), (1 : ℝ) / (m : ℝ) ^ d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  exact hle.trans (sum_Ioc_one_div_pow_le hd hR)

/-- Explicit `O(R ^ (1 - d))` bound for the full tail series `∑_{m > R} m ^ (-d)` (`2 ≤ d`,
`1 ≤ R`). -/
theorem tsum_ite_gt_one_div_pow_le {d R : ℕ} (hd : 2 ≤ d) (hR : 1 ≤ R) :
    ∑' m : ℕ, (if R < m then (1 : ℝ) / (m : ℝ) ^ d else 0) ≤ 1 / (R : ℝ) ^ (d - 1) := by
  have hsumm : Summable fun m : ℕ ↦ if R < m then (1 : ℝ) / (m : ℝ) ^ d else 0 := by
    refine (Real.summable_one_div_nat_pow.mpr (by omega : 1 < d)).of_nonneg_of_le
      (fun m ↦ by split_ifs <;> positivity)
      (fun m ↦ by
        split_ifs
        · exact le_rfl
        · positivity)
  refine hsumm.tsum_le_of_sum_le fun s ↦ ?_
  let M : ℕ := s.sup id
  have hsub : s.filter (R < ·) ⊆ Finset.Ioc R (max R M) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rw [Finset.mem_Ioc]
    exact ⟨hm.2, (Finset.le_sup (f := id) hm.1).trans (le_max_right R M)⟩
  have hsum_eq :
      (∑ m ∈ s, if R < m then (1 : ℝ) / (m : ℝ) ^ d else 0) =
        ∑ m ∈ s.filter (R < ·), (1 : ℝ) / (m : ℝ) ^ d := by
    rw [Finset.sum_filter]
  rw [hsum_eq]
  have hle :
      ∑ m ∈ s.filter (R < ·), (1 : ℝ) / (m : ℝ) ^ d ≤
        ∑ m ∈ Finset.Ioc R (max R M), (1 : ℝ) / (m : ℝ) ^ d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  exact hle.trans (sum_Ioc_one_div_pow_le hd hR)

private lemma one_div_pow_sub_one_eq_rpow {d R : ℕ} (hd : 2 ≤ d) :
    (1 : ℝ) / (R : ℝ) ^ (d - 1) = (R : ℝ) ^ (1 - (d : ℝ)) := by
  have hcast : (1 : ℝ) - (d : ℝ) = -(((d - 1 : ℕ) : ℝ)) := by
    have hle : 1 ≤ d := by omega
    rw [Nat.cast_sub hle, Nat.cast_one]
    ring
  rw [hcast, Real.rpow_neg (Nat.cast_nonneg R), Real.rpow_natCast, one_div]

/-- Combined large-prime tail bound (`2 ≤ d`, `1 ≤ R`):
`T_R(N_j) / N_j ≤ packingConst d c₀ * (π(N_j) / N_j + R ^ (1 - d))`. -/
theorem largePrimeTailCount_div_le_of_two_le {d R : ℕ} (hd : 2 ≤ d) (hR : 1 ≤ R)
    {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N)
    (b : Fin d → ℤ) (j : ℕ) :
    (largePrimeTailCount α b R (N j) : ℝ) / (N j : ℝ) ≤
      packingConst d c₀ *
        ((Nat.primeCounting (N j) : ℝ) / (N j : ℝ) + (R : ℝ) ^ (1 - (d : ℝ))) := by
  have h1 := largePrimeTailCount_div_le (by omega : 1 ≤ d) hG b R j
  have h2 := sum_primesBelow_filter_gt_one_div_pow_le (M := N j) hd hR
  rw [one_div_pow_sub_one_eq_rpow hd] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add_right h2 _) (packingConst_pos d c₀).le)

/-- `limsup` bound for the large-prime tail (`2 ≤ d`, `1 ≤ R`):
`limsup_{j → ∞} T_R(N_j) / N_j ≤ packingConst d c₀ * R ^ (1 - d)`. -/
theorem limsup_largePrimeTailCount_div_le {d R : ℕ} (hd : 2 ≤ d) (hR : 1 ≤ R)
    {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N)
    (b : Fin d → ℤ) :
    Filter.limsup (fun j : ℕ ↦ (largePrimeTailCount α b R (N j) : ℝ) / (N j : ℝ))
      Filter.atTop ≤ packingConst d c₀ * (R : ℝ) ^ (1 - (d : ℝ)) := by
  let u : ℕ → ℝ := fun j ↦ (largePrimeTailCount α b R (N j) : ℝ) / (N j : ℝ)
  have hu_nonneg : ∀ j : ℕ, 0 ≤ u j := fun j ↦ by positivity
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall hu_nonneg)⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    hbdd_below.isCoboundedUnder_le
  have hpi : Filter.Tendsto (fun j : ℕ ↦ (Nat.primeCounting (N j) : ℝ) / (N j : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_primeCounting_div_atTop.comp hG.tendsto
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hev : ∀ᶠ j : ℕ in Filter.atTop,
      u j ≤ packingConst d c₀ * (R : ℝ) ^ (1 - (d : ℝ)) + ε / 2 := by
    filter_upwards [hpi.eventually
      (gt_mem_nhds (div_pos (half_pos hε) (packingConst_pos d c₀)))] with j hj
    have hle := largePrimeTailCount_div_le_of_two_le hd hR hG b j
    have hmul : packingConst d c₀ * ((Nat.primeCounting (N j) : ℝ) / (N j : ℝ)) < ε / 2 := by
      calc
        packingConst d c₀ * ((Nat.primeCounting (N j) : ℝ) / (N j : ℝ))
          < packingConst d c₀ * ((ε / 2) / packingConst d c₀) :=
            mul_lt_mul_of_pos_left hj (packingConst_pos d c₀)
        _ = ε / 2 := by field_simp [(packingConst_pos d c₀).ne']
    nlinarith [hle, hmul]
  have hlim_le : Filter.limsup u Filter.atTop ≤
      packingConst d c₀ * (R : ℝ) ^ (1 - (d : ℝ)) + ε / 2 :=
    Filter.limsup_le_of_le hcobdd hev
  linarith

end LargePrimeTail

/-! ### Main discrepancy theorem along good scales -/

section MainDiscrepancyTheorem

private lemma tendsto_one_div_natCast_pow_sub_one {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto (fun R : ℕ ↦ (1 : ℝ) / (R : ℝ) ^ (d - 1)) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun R : ℕ ↦ (R : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · exact Filter.Eventually.of_forall fun _ ↦ by positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with R hR
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hpow : (R : ℝ) ≤ (R : ℝ) ^ (d - 1) := by
      simpa only [pow_one] using pow_right_mono₀ hR1 (by omega : 1 ≤ d - 1)
    rw [one_div]
    exact inv_anti₀ (by positivity) hpow

/-- **Primitive discrepancy theorem along good scales**: for `2 ≤ d`, any frequency `α`
non-resonant modulo `ℤ^d` admitting a good scale sequence `N`, any `b : Fin d → ℤ`, and any
Jordan measurable set `A ⊆ [0, 1)^d`,
`P_b(A, N_j) / N_j → δ_d * volume.real A` as `j → ∞`. -/
theorem tendsto_primCount_div {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hres : UnitAddTorus.IsNonResonantModZ α) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    {A : Set (Fin d → ℝ)} (hA : IsJordanMeasurable A) :
    Filter.Tendsto (fun j : ℕ ↦ (primCount α b A (N j) : ℝ) / (N j : ℝ))
      Filter.atTop (nhds (deltaConst d * volume.real A)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := packingConst d c₀
  have hCpos : 0 < C := packingConst_pos d c₀
  let E : ℕ → ℝ := fun R ↦ ∏ p ∈ Nat.primesBelow (R + 1), (1 - (1 : ℝ) / (p : ℝ) ^ (d + 1))
  have hE_lim : Filter.Tendsto (fun R : ℕ ↦ volume.real A * E R)
      Filter.atTop (nhds (deltaConst d * volume.real A)) := by
    rw [mul_comm (deltaConst d) (volume.real A)]
    exact tendsto_const_nhds.mul (tendsto_prod_primes_le_deltaConst (by omega : 1 ≤ d))
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hE_lim (ε / 4) (by linarith)
  have htail_lim : Filter.Tendsto (fun R : ℕ ↦ C * ((1 : ℝ) / (R : ℝ) ^ (d - 1)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_one_div_natCast_pow_sub_one hd)
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 4) (by linarith)
  let R : ℕ := max (max R₁ R₂) 1
  have hR_one : 1 ≤ R := le_max_right _ _
  have hE_close : |volume.real A * E R - deltaConst d * volume.real A| < ε / 4 := by
    simpa only [Real.dist_eq] using hR₁ R ((le_max_left R₁ R₂).trans (le_max_left _ 1))
  have hR_tail : C * ((1 : ℝ) / (R : ℝ) ^ (d - 1)) < ε / 4 := by
    have hdist := hR₂ R ((le_max_right R₁ R₂).trans (le_max_left _ 1))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCpos.le (by positivity))] at hdist
    exact hdist
  have hS_lim : Filter.Tendsto (fun j : ℕ ↦ (sievedCount α b R A (N j) : ℝ) / (N j : ℝ))
      Filter.atTop (nhds (volume.real A * E R)) :=
    (tendsto_sievedCount_div hres b R hA).comp hG.tendsto
  obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp hS_lim (ε / 4) (by linarith)
  have hpi_lim : Filter.Tendsto
      (fun j : ℕ ↦ C * ((Nat.primeCounting (N j) : ℝ) / (N j : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul (tendsto_primeCounting_div_atTop.comp hG.tendsto)
  obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp hpi_lim (ε / 4) (by linarith)
  refine ⟨max J₁ J₂, fun j hj ↦ ?_⟩
  have hj1 : J₁ ≤ j := (le_max_left J₁ J₂).trans hj
  have hj2 : J₂ ≤ j := (le_max_right J₁ J₂).trans hj
  have hS_close : |(sievedCount α b R A (N j) : ℝ) / (N j : ℝ) - volume.real A * E R| < ε / 4 := by
    simpa only [Real.dist_eq] using hJ₁ j hj1
  have hpi_close : C * ((Nat.primeCounting (N j) : ℝ) / (N j : ℝ)) < ε / 4 := by
    have hdist := hJ₂ j hj2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCpos.le (by positivity))] at hdist
    exact hdist
  have hNpos : (0 : ℝ) < (N j : ℝ) := hG.pos_natCast j
  obtain ⟨hdiff_nonneg, hdiff_le⟩ := sievedCount_sub_primCount_real_bounds α b R A (N j)
  have hdiff_div_nonneg : 0 ≤ (sievedCount α b R A (N j) : ℝ) / (N j : ℝ) -
      (primCount α b A (N j) : ℝ) / (N j : ℝ) := by
    rw [← sub_div]
    exact div_nonneg hdiff_nonneg hNpos.le
  have hdiff_div_le : (sievedCount α b R A (N j) : ℝ) / (N j : ℝ) -
      (primCount α b A (N j) : ℝ) / (N j : ℝ) ≤
        (largePrimeTailCount α b R (N j) : ℝ) / (N j : ℝ) := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hdiff_le hNpos.le
  have htail_j := largePrimeTailCount_div_le_of_two_le hd hR_one hG b j
  rw [← one_div_pow_sub_one_eq_rpow hd] at htail_j
  have htail_bound : (largePrimeTailCount α b R (N j) : ℝ) / (N j : ℝ) < ε / 2 := by
    calc
      (largePrimeTailCount α b R (N j) : ℝ) / (N j : ℝ)
        ≤ C * ((Nat.primeCounting (N j) : ℝ) / (N j : ℝ)) +
            C * ((1 : ℝ) / (R : ℝ) ^ (d - 1)) := by
          simpa only [C, mul_add] using htail_j
      _ < ε / 4 + ε / 4 := add_lt_add hpi_close hR_tail
      _ = ε / 2 := by ring
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at hE_close hS_close
  constructor <;> linarith

/-- Specialization of `tendsto_primCount_div` to non-singular frequencies `α ∈ NonSingularFreq d`.
-/
theorem tendsto_primCount_div_of_mem_nonSingularFreq {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hα : α ∈ NonSingularFreq d) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    {A : Set (Fin d → ℝ)} (hA : IsJordanMeasurable A) :
    Filter.Tendsto (fun j : ℕ ↦ (primCount α b A (N j) : ℝ) / (N j : ℝ))
      Filter.atTop (nhds (deltaConst d * volume.real A)) :=
  tendsto_primCount_div hd (isNonResonantModZ_of_mem_nonSingularFreq hα) hG b hA

/-- Specialization of `tendsto_primCount_div` to `A = unitCube d` (`[0, 1)^d`), showing
`P_b([0, 1)^d, N_j) / N_j → δ_d`. -/
theorem tendsto_primCount_unitCube_div {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hres : UnitAddTorus.IsNonResonantModZ α) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ) :
    Filter.Tendsto (fun j : ℕ ↦ (primCount α b (unitCube d) (N j) : ℝ) / (N j : ℝ))
      Filter.atTop (nhds (deltaConst d)) := by
  simpa only [volume_real_unitCube, mul_one] using
    tendsto_primCount_div hd hres hG b (isJordanMeasurable_unitCube d)

/-- Specialization of `tendsto_primCount_unitCube_div` to `α ∈ NonSingularFreq d`. -/
theorem tendsto_primCount_unitCube_div_of_mem_nonSingularFreq {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hα : α ∈ NonSingularFreq d) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ) :
    Filter.Tendsto (fun j : ℕ ↦ (primCount α b (unitCube d) (N j) : ℝ) / (N j : ℝ))
      Filter.atTop (nhds (deltaConst d)) :=
  tendsto_primCount_unitCube_div hd (isNonResonantModZ_of_mem_nonSingularFreq hα) hG b

/-- Asymptotic density of primitive orbit indices `#{1 ≤ n ≤ N_j : n ∈ 𝒫_b} / N_j → δ_d`
expressed via `Finset.filter`. -/
theorem tendsto_card_filter_primitiveSet_div {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hres : UnitAddTorus.IsNonResonantModZ α) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    [DecidablePred fun n ↦ n ∈ primitiveSet α b] :
    Filter.Tendsto
      (fun j : ℕ ↦
        (((Finset.Icc 1 (N j)).filter fun n ↦ n ∈ primitiveSet α b).card : ℝ) / (N j : ℝ))
      Filter.atTop (nhds (deltaConst d)) := by
  simpa only [← primCount_unitCube_eq_card_filter] using
    tendsto_primCount_unitCube_div hd hres hG b

/-- Asymptotic density of primitive orbit indices `#{1 ≤ n ≤ N_j : n ∈ 𝒫_b} / N_j → δ_d`
expressed via `Set.ncard`. -/
theorem tendsto_ncard_primitiveSet_div {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hres : UnitAddTorus.IsNonResonantModZ α) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ) :
    Filter.Tendsto
      (fun j : ℕ ↦
        ({n : ℕ | 1 ≤ n ∧ n ≤ N j ∧ n ∈ primitiveSet α b}.ncard : ℝ) / (N j : ℝ))
      Filter.atTop (nhds (deltaConst d)) := by
  simpa only [← primCount_unitCube_eq_ncard] using
    tendsto_primCount_unitCube_div hd hres hG b

end MainDiscrepancyTheorem

end Papers.arxiv_2606_04371
