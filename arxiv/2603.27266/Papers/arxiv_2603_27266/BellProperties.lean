module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Singh Mehta, "A note on the multiple
   zeta functions and their variants at identical arguments", arXiv:2603.27266,
   https://arxiv.org/abs/2603.27266, DOI: https://doi.org/10.1007/s44007-026-00253-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BellPartition
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2603_27266.BellPolynomials

import PaperLib.Combinatorics.Enumerative.Stirling
import Mathlib.Algebra.MvPolynomial.Eval
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Bell Polynomial Algebraic Properties, Partition Expansions, and Stirling Evaluations

This module establishes the algebraic, partition-multinomial, and Stirling properties of
`expPartialBellPoly` and `expCompleteBellPoly` used throughout Sections 2–4 of Pawan Singh Mehta,
*A note on the multiple zeta functions and their variants at identical arguments*
(`arXiv:2603.27266`):
* binomial convolution in summed variables (`expCompleteBellPoly_add`, `expPartialBellPoly_add`)
  and homogeneity (`expPartialBellPoly_smul`, `expPartialBellPoly_pow_mul`,
  `expCompleteBellPoly_pow_mul`);
* Bell's multinomial partition expansions over `Combinatorics.bellPartitions` and
  `Combinatorics.weightPartitions` (`expPartialBellPoly_eq_sum_bellPartitions`,
  `expCompleteBellPoly_eq_sum_weightPartitions`) and factorial-cancellation formulas over
  commutative $\mathbb{Q}$-algebras (`inv_factorial_mul_expCompleteBellPoly_*`);
* unsigned Stirling-number and rising-Pochhammer evaluations
  (`expPartialBellPoly_factorial_sub_one_eq_stirlingFirst`,
  `expCompleteBellPoly_smul_factorial_sub_one`) together with concrete witnesses.

## Main declarations

- `Papers.arxiv_2603_27266.expCompleteBellPoly_add`,
  `Papers.arxiv_2603_27266.expPartialBellPoly_add`,
  `Papers.arxiv_2603_27266.expPartialBellPoly_smul`,
  `Papers.arxiv_2603_27266.expPartialBellPoly_pow_mul`,
  `Papers.arxiv_2603_27266.expCompleteBellPoly_pow_mul`: binomial convolution and homogeneity.
- `Papers.arxiv_2603_27266.expPartialBellPoly_eq_sum_bellPartitions`,
  `Papers.arxiv_2603_27266.expCompleteBellPoly_eq_sum_weightPartitions`,
  `Papers.arxiv_2603_27266.inv_factorial_mul_expCompleteBellPoly_eq_sum_weightPartitions`,
  `Papers.arxiv_2603_27266.inv_factorial_mul_expCompleteBellPoly_factorial_sub_one_mul`,
  `Papers.arxiv_2603_27266.signed_inv_factorial_mul_expCompleteBellPoly_factorial_sub_one_mul`:
  multinomial partition expansions and factorial-cancellation formulas.
- `Papers.arxiv_2603_27266.expPartialBellPoly_factorial_sub_one_eq_stirlingFirst`,
  `Papers.arxiv_2603_27266.expCompleteBellPoly_smul_factorial_sub_one`,
  `Papers.arxiv_2603_27266.exists_expBell_witness`: Stirling and Pochhammer evaluations and
  non-vacuity witnesses.

## Source correspondence

Corresponds to `Overleaf_MZF_identical_agrgument.tex`:
- Theorem `\label{them-Bell}` (lines 302–307) and `\label{eq-c-bell}` (lines 319–322):
  `expPartialBellPoly_smul`, `expPartialBellPoly_pow_mul`,
  `expPartialBellPoly_eq_sum_bellPartitions`, `expCompleteBellPoly_eq_sum_weightPartitions`.
- Weight homogeneity `\label{hom-prop}` (line 325) and variable addition `\label{eq-sum-variable}`
  (line 334): `expCompleteBellPoly_pow_mul`, `expCompleteBellPoly_add`.
- Factorial cancellations for Sections 3–4 (lines 374–384, 408–414):
  `inv_factorial_mul_expCompleteBellPoly_factorial_sub_one_mul`,
  `signed_inv_factorial_mul_expCompleteBellPoly_factorial_sub_one_mul`.
- Stirling and rising-Pochhammer identities in Section 4 (lines 590–605):
  `expPartialBellPoly_factorial_sub_one_eq_stirlingFirst`,
  `expCompleteBellPoly_smul_factorial_sub_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset PaperLib
open scoped PowerSeries

namespace Papers.arxiv_2603_27266

/-! ### 1. Binomial Convolution and Homogeneity over Commutative Semirings -/

section AdditiveAndHomogeneity

variable {R : Type*} [CommSemiring R]

private lemma subst_exp_add {A : Type*} [CommRing A] [Algebra ℚ A] {g₁ g₂ : A⟦X⟧}
    (hg₁ : PowerSeries.constantCoeff g₁ = 0) (hg₂ : PowerSeries.constantCoeff g₂ = 0) :
    (PowerSeries.exp A).subst (g₁ + g₂) =
      (PowerSeries.exp A).subst g₁ * (PowerSeries.exp A).subst g₂ := by
  have h12 : PowerSeries.constantCoeff (g₁ + g₂) = 0 := by simp [hg₁, hg₂]
  have hc₁ : PowerSeries.constantCoeff ((PowerSeries.exp A).subst g₁) = 1 :=
    PowerSeries.constantCoeff_subst_exp hg₁
  have hc₂ : PowerSeries.constantCoeff ((PowerSeries.exp A).subst g₂) = 1 :=
    PowerSeries.constantCoeff_subst_exp hg₂
  have hc₁₂ : PowerSeries.constantCoeff ((PowerSeries.exp A).subst (g₁ + g₂)) = 1 :=
    PowerSeries.constantCoeff_subst_exp h12
  have hc_mul : PowerSeries.constantCoeff
      ((PowerSeries.exp A).subst g₁ * (PowerSeries.exp A).subst g₂) = 1 := by
    rw [map_mul, hc₁, hc₂, mul_one]
  refine (PowerSeries.logOf_inj hc₁₂ hc_mul).mp ?_
  rw [PowerSeries.logOf_subst_exp h12, PowerSeries.logOf_mul hc₁ hc₂,
    PowerSeries.logOf_subst_exp hg₁, PowerSeries.logOf_subst_exp hg₂]

private lemma choose_mul_inv_fac_prod {n j : ℕ} (hj : j ≤ n) :
    (n.factorial : ℚ) * ((1 / (j.factorial : ℚ)) * (1 / ((n - j).factorial : ℚ))) =
      (n.choose j : ℚ) := by
  have hj_ne : (j.factorial : ℚ) ≠ 0 := by positivity
  have hnj_ne : ((n - j).factorial : ℚ) ≠ 0 := by positivity
  have hch : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  field_simp [hj_ne, hnj_ne]
  linarith

private lemma expCompleteBellPoly_add_mv (n : ℕ) :
    expCompleteBellPoly n
        (fun m ↦ (MvPolynomial.X (false, m) : MvPolynomial (Bool × ℕ) ℕ) +
          MvPolynomial.X (true, m)) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : MvPolynomial (Bool × ℕ) ℕ) *
        expCompleteBellPoly j (fun m ↦ MvPolynomial.X (false, m)) *
        expCompleteBellPoly (n - j) (fun m ↦ MvPolynomial.X (true, m)) := by
  let φ : MvPolynomial (Bool × ℕ) ℕ →+* MvPolynomial (Bool × ℕ) ℚ :=
    MvPolynomial.map (algebraMap ℕ ℚ)
  refine MvPolynomial.map_injective (algebraMap ℕ ℚ) Nat.cast_injective ?_
  change φ _ = φ _
  simp only [φ, map_expCompleteBellPoly, map_add, MvPolynomial.map_X, map_sum, map_mul,
    map_natCast]
  let A := MvPolynomial (Bool × ℕ) ℚ
  let G : (Bool → ℕ → A) := fun b m ↦ MvPolynomial.X (b, m)
  let s : Bool → A⟦X⟧ := fun b ↦
    PowerSeries.mk fun m ↦ if m = 0 then 0 else algebraMap ℚ A (1 / (m.factorial : ℚ)) * G b m
  have hs0 : ∀ b, PowerSeries.constantCoeff (s b) = 0 := fun b ↦ by simp [s]
  have hs_sum :
      (PowerSeries.mk fun m ↦ if m = 0 then 0 else
        algebraMap ℚ A (1 / (m.factorial : ℚ)) * (G false m + G true m)) =
      s false + s true := by
    ext (_ | m) <;> simp [s, mul_add]
  have hsubst := subst_exp_add (hs0 false) (hs0 true)
  rw [← hs_sum, subst_exp_mk_inv_factorial, subst_exp_mk_inv_factorial,
    subst_exp_mk_inv_factorial] at hsubst
  have hcoeff := congrArg (PowerSeries.coeff n) hsubst
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hmul_n := congrArg (fun z : A ↦ (n.factorial : A) * z) hcoeff
  rw [← mul_assoc, ← map_natCast (algebraMap ℚ A), ← map_mul,
    mul_one_div_cancel (by positivity : (n.factorial : ℚ) ≠ 0), map_one, one_mul,
    Finset.mul_sum] at hmul_n
  refine hmul_n.trans (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  calc
    (n.factorial : A) *
        (algebraMap ℚ A (1 / (j.factorial : ℚ)) * expCompleteBellPoly j (G false) *
          (algebraMap ℚ A (1 / ((n - j).factorial : ℚ)) * expCompleteBellPoly (n - j) (G true)))
        = algebraMap ℚ A ((n.factorial : ℚ) *
            ((1 / (j.factorial : ℚ)) * (1 / ((n - j).factorial : ℚ)))) *
            expCompleteBellPoly j (G false) * expCompleteBellPoly (n - j) (G true) := by
          rw [map_mul, map_mul, map_natCast]; ring
    _ = (n.choose j : A) * expCompleteBellPoly j (G false) *
          expCompleteBellPoly (n - j) (G true) := by
          rw [choose_mul_inv_fac_prod hj_le, map_natCast]

/-- Binomial convolution identity in summed variables over any commutative semiring $R$:
$Y_n(x_1 + y_1, \dots, x_n + y_n) = \sum_{j = 0}^{n} \binom{n}{j} Y_j(x) Y_{n - j}(y)$. -/
theorem expCompleteBellPoly_add (n : ℕ) (x y : ℕ → R) :
    expCompleteBellPoly n (fun m ↦ x m + y m) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * expCompleteBellPoly j x * expCompleteBellPoly (n - j) y := by
  let ev : MvPolynomial (Bool × ℕ) ℕ →+* R :=
    MvPolynomial.eval₂Hom (Nat.castRingHom R) fun p ↦ if p.1 then y p.2 else x p.2
  have h := congrArg ev (expCompleteBellPoly_add_mv n)
  simp only [map_expCompleteBellPoly, map_sum, map_mul, map_natCast, map_add] at h
  simpa [ev] using h

private lemma expPartialBellPoly_add_mv (n k : ℕ) :
    expPartialBellPoly n k
        (fun m ↦ (MvPolynomial.X (false, m) : MvPolynomial (Bool × ℕ) ℕ) +
          MvPolynomial.X (true, m)) =
      ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1),
        (n.choose j : MvPolynomial (Bool × ℕ) ℕ) *
          expPartialBellPoly j l (fun m ↦ MvPolynomial.X (false, m)) *
          expPartialBellPoly (n - j) (k - l) (fun m ↦ MvPolynomial.X (true, m)) := by
  let φ : MvPolynomial (Bool × ℕ) ℕ →+* MvPolynomial (Bool × ℕ) ℚ :=
    MvPolynomial.map (algebraMap ℕ ℚ)
  refine MvPolynomial.map_injective (algebraMap ℕ ℚ) Nat.cast_injective ?_
  change φ _ = φ _
  simp only [φ, map_expPartialBellPoly, map_add, MvPolynomial.map_X, map_sum, map_mul,
    map_natCast]
  let A := MvPolynomial (Bool × ℕ) ℚ
  let G : (Bool → ℕ → A) := fun b m ↦ MvPolynomial.X (b, m)
  let g : Bool → A⟦X⟧ := fun b ↦
    PowerSeries.mk fun m ↦ if m = 0 then 0 else algebraMap ℚ A (1 / (m.factorial : ℚ)) * G b m
  have hg0 : ∀ b, PowerSeries.constantCoeff (g b) = 0 := fun b ↦ by simp [g]
  have hpow :
      (g false + g true) ^ k =
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : A) • (g false ^ l * g true ^ (k - l)) := by
    rw [add_pow]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Algebra.smul_def]; simp [mul_comm]
  have hcoeff := congrArg (PowerSeries.coeff n) hpow
  have hgs_sum : PowerSeries.constantCoeff (g false + g true) = 0 := by simp [hg0]
  have hgl : ∀ m, 1 ≤ m → m ≤ n →
      (m.factorial : A) * PowerSeries.coeff m (g false + g true) = G false m + G true m := by
    intro m hm1 _
    simp only [g, PowerSeries.coeff_mk, map_add, show m ≠ 0 by omega, ↓reduceIte, ← mul_add,
      ← mul_assoc, ← map_natCast (algebraMap ℚ A), ← map_mul,
      mul_one_div_cancel (by positivity : (m.factorial : ℚ) ≠ 0), map_one, one_mul]
  have hgb : ∀ b m, 1 ≤ m → m ≤ n →
      (m.factorial : A) * PowerSeries.coeff m (g b) = G b m := by
    intro b m hm1 _
    simp only [g, PowerSeries.coeff_mk, show m ≠ 0 by omega, ↓reduceIte, ← mul_assoc,
      ← map_natCast (algebraMap ℚ A), ← map_mul,
      mul_one_div_cancel (by positivity : (m.factorial : ℚ) ≠ 0), map_one, one_mul]
  rw [coeff_pow_eq_factorial_div_mul_expPartialBellPoly hgs_sum n k,
    expPartialBellPoly_congr hgl] at hcoeff
  simp only [map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_eq_mul] at hcoeff
  have hmul_div := congrArg (fun z : A ↦
    algebraMap ℚ A ((n.factorial : ℚ) / (k.factorial : ℚ)) * z) hcoeff
  have hnk_cancel :
      algebraMap ℚ A ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        (algebraMap ℚ A ((k.factorial : ℚ) / (n.factorial : ℚ)) *
          expPartialBellPoly n k (fun m ↦ G false m + G true m)) =
        expPartialBellPoly n k (fun m ↦ G false m + G true m) := by
    rw [← mul_assoc, ← map_mul]
    have h1 : ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        ((k.factorial : ℚ) / (n.factorial : ℚ)) = 1 := by
      have hn_ne : (n.factorial : ℚ) ≠ 0 := by positivity
      have hk_ne : (k.factorial : ℚ) ≠ 0 := by positivity
      field_simp [hn_ne, hk_ne]
    rw [h1, map_one, one_mul]
  rw [hnk_cancel, Finset.mul_sum] at hmul_div
  simp_rw [Finset.mul_sum] at hmul_div
  rw [hmul_div, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hl_le : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hch_n : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj_le
  have hch_k : (k.choose l : ℚ) * (l.factorial : ℚ) * ((k - l).factorial : ℚ) =
      (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl_le
  have hrat :
      ((n.factorial : ℚ) / (k.factorial : ℚ)) *
          ((k.choose l : ℚ) * (((l.factorial : ℚ) / (j.factorial : ℚ)) *
            (((k - l).factorial : ℚ) / ((n - j).factorial : ℚ)))) =
        (n.choose j : ℚ) := by
    have hk_ne : (k.factorial : ℚ) ≠ 0 := by positivity
    have hj_ne : (j.factorial : ℚ) ≠ 0 := by positivity
    have hnj_ne : ((n - j).factorial : ℚ) ≠ 0 := by positivity
    field_simp [hk_ne, hj_ne, hnj_ne]
    nlinarith
  have hrat_A := congrArg (algebraMap ℚ A) hrat
  simp only [map_natCast, map_mul] at hrat_A
  rw [coeff_pow_eq_factorial_div_mul_expPartialBellPoly (hg0 false) j l,
    coeff_pow_eq_factorial_div_mul_expPartialBellPoly (hg0 true) (n - j) (k - l),
    expPartialBellPoly_congr (fun m hm1 hm2 ↦ hgb false m hm1 (by omega)),
    expPartialBellPoly_congr (fun m hm1 hm2 ↦ hgb true m hm1 (by omega))]
  calc
    algebraMap ℚ A ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        ((k.choose l : A) *
          ((algebraMap ℚ A ((l.factorial : ℚ) / (j.factorial : ℚ)) *
              expPartialBellPoly j l (G false)) *
            (algebraMap ℚ A (((k - l).factorial : ℚ) / ((n - j).factorial : ℚ)) *
              expPartialBellPoly (n - j) (k - l) (G true))))
        = (algebraMap ℚ A ((n.factorial : ℚ) / (k.factorial : ℚ)) *
            ((k.choose l : A) * (algebraMap ℚ A ((l.factorial : ℚ) / (j.factorial : ℚ)) *
              algebraMap ℚ A (((k - l).factorial : ℚ) / ((n - j).factorial : ℚ))))) *
            (expPartialBellPoly j l (G false) *
              expPartialBellPoly (n - j) (k - l) (G true)) := by ring
    _ = (n.choose j : A) * expPartialBellPoly j l (G false) *
          expPartialBellPoly (n - j) (k - l) (G true) := by rw [hrat_A]; ring

/-- Binomial convolution identity for `expPartialBellPoly` in summed variables over any
commutative semiring $R$:
$B_{n, k}(x + y) =
\sum_{j = 0}^{n} \sum_{l = 0}^{k} \binom{n}{j} B_{j, l}(x) B_{n - j, k - l}(y)$. -/
theorem expPartialBellPoly_add (n k : ℕ) (x y : ℕ → R) :
    expPartialBellPoly n k (fun m ↦ x m + y m) =
      ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1),
        (n.choose j : R) * expPartialBellPoly j l x * expPartialBellPoly (n - j) (k - l) y := by
  let ev : MvPolynomial (Bool × ℕ) ℕ →+* R :=
    MvPolynomial.eval₂Hom (Nat.castRingHom R) fun p ↦ if p.1 then y p.2 else x p.2
  have h := congrArg ev (expPartialBellPoly_add_mv n k)
  simp only [map_expPartialBellPoly, map_sum, map_mul, map_natCast, map_add] at h
  simpa [ev] using h

/-- Homogeneity of `expPartialBellPoly` in the variable sequence:
$B_{n, k}(c x) = c^k B_{n, k}(x)$. -/
theorem expPartialBellPoly_smul (n k : ℕ) (c : R) (x : ℕ → R) :
    expPartialBellPoly n k (fun m ↦ c * x m) = c ^ k * expPartialBellPoly n k x := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [expPartialBellPoly_succ_succ, expPartialBellPoly_succ_succ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ih, pow_succ']; ring

/-- Weight homogeneity of `expPartialBellPoly`:
$B_{n, k}(r^m x_m) = r^n B_{n, k}(x)$. -/
theorem expPartialBellPoly_pow_mul (n k : ℕ) (r : R) (x : ℕ → R) :
    expPartialBellPoly n k (fun m ↦ r ^ m * x m) = r ^ n * expPartialBellPoly n k x := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [expPartialBellPoly_succ_succ, expPartialBellPoly_succ_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨_, hj2⟩
      have hpow : r ^ j * r ^ (n + 1 - j) = r ^ (n + 1) := by
        rw [← pow_add, Nat.add_sub_of_le hj2]
      rw [ih]
      calc
        (n.choose (j - 1) : R) * (r ^ j * x j) *
            (r ^ (n + 1 - j) * expPartialBellPoly (n + 1 - j) k x)
            = (r ^ j * r ^ (n + 1 - j)) *
                ((n.choose (j - 1) : R) * x j * expPartialBellPoly (n + 1 - j) k x) := by ring
        _ = r ^ (n + 1) *
              ((n.choose (j - 1) : R) * x j * expPartialBellPoly (n + 1 - j) k x) := by
            rw [hpow]

/-- Weight homogeneity of `expCompleteBellPoly`:
$Y_n(r^m x_m) = r^n Y_n(x)$. -/
theorem expCompleteBellPoly_pow_mul (n : ℕ) (r : R) (x : ℕ → R) :
    expCompleteBellPoly n (fun m ↦ r ^ m * x m) = r ^ n * expCompleteBellPoly n x := by
  rw [expCompleteBellPoly_def, expCompleteBellPoly_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ expPartialBellPoly_pow_mul n k r x

end AdditiveAndHomogeneity

/-! ### 2. Multinomial Partition Expansions and Factorial Cancellations -/

section PartitionExpansions

variable {R : Type*} [CommSemiring R]

private lemma sum_le_of_mem_weightPartitions {n : ℕ} {c : Fin n → ℕ}
    (hc : c ∈ Combinatorics.weightPartitions n) : ∑ i : Fin n, c i ≤ n :=
  calc
    ∑ i : Fin n, c i ≤ ∑ i : Fin n, (i.1 + 1) * c i :=
      Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_left (c i) (Nat.succ_pos i.1)
    _ = n := Combinatorics.mem_weightPartitions_iff.mp hc

private lemma expPartialBellPoly_eq_sum_bellPartitions_mv (n k : ℕ) :
    expPartialBellPoly n k (fun m ↦ (MvPolynomial.X m : MvPolynomial ℕ ℕ)) =
      ∑ c ∈ Combinatorics.bellPartitions n k,
        (Combinatorics.bellPartCoeff n c : MvPolynomial ℕ ℕ) *
          ∏ i : Fin n, (MvPolynomial.X (i.1 + 1) : MvPolynomial ℕ ℕ) ^ c i := by
  let φ : MvPolynomial ℕ ℕ →+* MvPolynomial ℕ ℚ := MvPolynomial.map (algebraMap ℕ ℚ)
  refine MvPolynomial.map_injective (algebraMap ℕ ℚ) Nat.cast_injective ?_
  change φ _ = φ _
  simp only [φ, map_expPartialBellPoly, MvPolynomial.map_X, map_sum, map_mul, map_natCast,
    map_prod, map_pow]
  let A := MvPolynomial ℕ ℚ
  let Xv : ℕ → A := MvPolynomial.X
  rw [expPartialBellPoly_eq_factorial_div_mul_ordBellPoly n k Xv,
    Combinatorics.ordBellPoly_eq_sum_bellPartitions, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hcw : c ∈ Combinatorics.weightPartitions n :=
    Combinatorics.mem_weightPartitions_iff.mpr (Combinatorics.mem_bellPartitions_iff.mp hc).1
  have hck : ∑ i : Fin n, c i = k := (Combinatorics.mem_bellPartitions_iff.mp hc).2
  have hprod_simp :
      ∏ i : Fin n, (algebraMap ℚ A (1 / ((i.1 + 1).factorial : ℚ)) * Xv (i.1 + 1)) ^ c i =
        algebraMap ℚ A (1 / ∏ i : Fin n, ((i.1 + 1).factorial : ℚ) ^ c i) *
          ∏ i : Fin n, Xv (i.1 + 1) ^ c i := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, one_div, inv_pow,
      Finset.prod_inv_distrib]
  rw [hprod_simp]
  have hmul_c := Combinatorics.bellPartCoeff_mul_prod hcw
  have hmult_c : (∏ i : Fin n, (c i).factorial) * Nat.multinomial Finset.univ c = k.factorial := by
    rw [← hck]
    exact Nat.multinomial_spec Finset.univ c
  have hrat :
      ((n.factorial : ℚ) / (k.factorial : ℚ)) * ((Nat.multinomial Finset.univ c : ℚ) *
          (1 / ∏ i : Fin n, ((i.1 + 1).factorial : ℚ) ^ c i)) =
        (Combinatorics.bellPartCoeff n c : ℚ) := by
    have hk_ne : (k.factorial : ℚ) ≠ 0 := by positivity
    have hp_ne : (∏ i : Fin n, ((i.1 + 1).factorial : ℚ) ^ c i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
    have hmul_q : (Combinatorics.bellPartCoeff n c : ℚ) *
        (∏ i : Fin n, ((i.1 + 1).factorial : ℚ) ^ c i * ((c i).factorial : ℚ)) =
        (n.factorial : ℚ) := by
      exact_mod_cast hmul_c
    have hmult_q : (∏ i : Fin n, ((c i).factorial : ℚ)) *
        (Nat.multinomial Finset.univ c : ℚ) = (k.factorial : ℚ) := by
      exact_mod_cast hmult_c
    rw [Finset.prod_mul_distrib] at hmul_q
    field_simp [hk_ne, hp_ne]
    calc
      (n.factorial : ℚ) * (Nat.multinomial Finset.univ c : ℚ)
          = (Combinatorics.bellPartCoeff n c : ℚ) *
              ((∏ i : Fin n, ((i.1 + 1).factorial : ℚ) ^ c i) *
                (∏ i : Fin n, ((c i).factorial : ℚ))) * (Nat.multinomial Finset.univ c : ℚ) := by
            rw [hmul_q]
      _ = (Combinatorics.bellPartCoeff n c : ℚ) *
            (∏ i : Fin n, ((i.1 + 1).factorial : ℚ) ^ c i) *
            ((∏ i : Fin n, ((c i).factorial : ℚ)) * (Nat.multinomial Finset.univ c : ℚ)) := by
            ring
      _ = (k.factorial : ℚ) * (∏ i : Fin n, ((i.1 + 1).factorial : ℚ) ^ c i) *
            (Combinatorics.bellPartCoeff n c : ℚ) := by rw [hmult_q]; ring
  have hrat_A := congrArg (algebraMap ℚ A) hrat
  simp only [map_natCast, map_mul] at hrat_A
  calc
    algebraMap ℚ A ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        ((Nat.multinomial Finset.univ c : A) *
          (algebraMap ℚ A (1 / ∏ i : Fin n, ((i.1 + 1).factorial : ℚ) ^ c i) *
            ∏ i : Fin n, Xv (i.1 + 1) ^ c i))
        = (algebraMap ℚ A ((n.factorial : ℚ) / (k.factorial : ℚ)) *
            ((Nat.multinomial Finset.univ c : A) *
              algebraMap ℚ A (1 / ∏ i : Fin n, ((i.1 + 1).factorial : ℚ) ^ c i))) *
            ∏ i : Fin n, Xv (i.1 + 1) ^ c i := by ring
    _ = (Combinatorics.bellPartCoeff n c : A) * ∏ i : Fin n, Xv (i.1 + 1) ^ c i := by rw [hrat_A]

/-- Bell's multinomial partition formula for exponential partial Bell polynomials over any
commutative semiring $R$:
$B_{n, k}(x) =
\sum_{\substack{\sum (i + 1) c_i = n \\ \sum c_i = k}}
\frac{n!}{\prod_i (i + 1)!^{c_i} c_i!} \prod_{i} x_{i + 1}^{c_i}$. -/
theorem expPartialBellPoly_eq_sum_bellPartitions (n k : ℕ) (x : ℕ → R) :
    expPartialBellPoly n k x =
      ∑ c ∈ Combinatorics.bellPartitions n k,
        (Combinatorics.bellPartCoeff n c : R) * ∏ i : Fin n, x (i.1 + 1) ^ c i := by
  let ev : MvPolynomial ℕ ℕ →+* R := MvPolynomial.eval₂Hom (Nat.castRingHom R) x
  have h := congrArg ev (expPartialBellPoly_eq_sum_bellPartitions_mv n k)
  simp only [map_expPartialBellPoly, map_sum, map_mul, map_natCast, map_prod, map_pow] at h
  simpa [ev] using h

private lemma bellPartitions_eq_filter (n k : ℕ) :
    Combinatorics.bellPartitions n k =
      (Combinatorics.weightPartitions n).filter fun c ↦ ∑ i : Fin n, c i = k := by
  ext c
  simp [Combinatorics.mem_bellPartitions_iff, Combinatorics.mem_weightPartitions_iff]

/-- Bell's multinomial partition formula for exponential complete Bell polynomials over any
commutative semiring $R$:
$Y_n(x) =
\sum_{\sum (i + 1) c_i = n}
\frac{n!}{\prod_i (i + 1)!^{c_i} c_i!} \prod_{i} x_{i + 1}^{c_i}$. -/
theorem expCompleteBellPoly_eq_sum_weightPartitions (n : ℕ) (x : ℕ → R) :
    expCompleteBellPoly n x =
      ∑ c ∈ Combinatorics.weightPartitions n,
        (Combinatorics.bellPartCoeff n c : R) * ∏ i : Fin n, x (i.1 + 1) ^ c i := by
  rw [expCompleteBellPoly_def]
  simp_rw [expPartialBellPoly_eq_sum_bellPartitions, bellPartitions_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hle := sum_le_of_mem_weightPartitions hc
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))]

end PartitionExpansions

section RationalAlgebraPartitions

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Divided multinomial partition expansion of $\frac{1}{n!} Y_n(x)$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem inv_factorial_mul_expCompleteBellPoly_eq_sum_weightPartitions (n : ℕ) (x : ℕ → R) :
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * expCompleteBellPoly n x =
      ∑ c ∈ Combinatorics.weightPartitions n,
        algebraMap ℚ R
            (1 / ∏ i : Fin n, ((i.1 + 1).factorial : ℚ) ^ c i * ((c i).factorial : ℚ)) *
          ∏ i : Fin n, x (i.1 + 1) ^ c i := by
  rw [expCompleteBellPoly_eq_sum_weightPartitions, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 2
  have hmul : (Combinatorics.bellPartCoeff n c : ℚ) *
      ∏ i : Fin n, ((i.1 + 1).factorial : ℚ) ^ c i * ((c i).factorial : ℚ) = (n.factorial : ℚ) :=
    by exact_mod_cast Combinatorics.bellPartCoeff_mul_prod hc
  have hn_ne : (n.factorial : ℚ) ≠ 0 := by positivity
  have hp_ne : (∏ i : Fin n, ((i.1 + 1).factorial : ℚ) ^ c i * ((c i).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  field_simp [hn_ne, hp_ne]
  exact hmul

/-- Cancellation of factorials when evaluating $\frac{1}{n!} Y_n(0!\, b_1, 1!\, b_2, \dots)$:
equals $\sum_{\sum (i + 1) c_i = n} \prod_i \frac{b_{i + 1}^{c_i}}{(i + 1)^{c_i} c_i!}$. -/
theorem inv_factorial_mul_expCompleteBellPoly_factorial_sub_one_mul (n : ℕ) (b : ℕ → R) :
    algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        expCompleteBellPoly n (fun m ↦ ((m - 1).factorial : R) * b m) =
      ∑ c ∈ Combinatorics.weightPartitions n,
        algebraMap ℚ R (1 / ∏ i : Fin n, ((i.1 + 1 : ℚ) ^ c i * ((c i).factorial : ℚ))) *
          ∏ i : Fin n, b (i.1 + 1) ^ c i := by
  rw [inv_factorial_mul_expCompleteBellPoly_eq_sum_weightPartitions]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Nat.add_sub_cancel]
  have hprod :
      ∏ i : Fin n, ((i.1.factorial : R) * b (i.1 + 1)) ^ c i =
        algebraMap ℚ R (∏ i : Fin n, (i.1.factorial : ℚ) ^ c i) *
          ∏ i : Fin n, b (i.1 + 1) ^ c i := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow, map_natCast]
  rw [hprod, ← mul_assoc, ← map_mul]
  congr 2
  have hfac_eq :
      ∏ i : Fin n, ((i.1 + 1).factorial : ℚ) ^ c i * ((c i).factorial : ℚ) =
        (∏ i : Fin n, (i.1.factorial : ℚ) ^ c i) *
          ∏ i : Fin n, ((i.1 + 1 : ℚ) ^ c i * ((c i).factorial : ℚ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.factorial_succ]
    push_cast
    rw [mul_pow]
    ring
  have hp_ne : (∏ i : Fin n, (i.1.factorial : ℚ) ^ c i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  have hden_ne : (∏ i : Fin n, ((i.1 + 1 : ℚ) ^ c i * ((c i).factorial : ℚ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  rw [hfac_eq]
  field_simp [hp_ne, hden_ne]

/-- Signed partition expansion for alternating Newton recurrences:
$\frac{(-1)^n}{n!} Y_n(-0!\, b_1, -1!\, b_2, \dots) =
\sum_{\sum (i + 1) c_i = n}
\frac{(-1)^{n + \sum c_i}}{\prod_i (i + 1)^{c_i} c_i!} \prod_i b_{i + 1}^{c_i}$. -/
theorem signed_inv_factorial_mul_expCompleteBellPoly_factorial_sub_one_mul (n : ℕ) (b : ℕ → R) :
    (-1 : R) ^ n * (algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        expCompleteBellPoly n (fun m ↦ -(((m - 1).factorial : R) * b m))) =
      ∑ c ∈ Combinatorics.weightPartitions n,
        (-1 : R) ^ (n + ∑ i : Fin n, c i) *
          algebraMap ℚ R (1 / ∏ i : Fin n, ((i.1 + 1 : ℚ) ^ c i * ((c i).factorial : ℚ))) *
          ∏ i : Fin n, b (i.1 + 1) ^ c i := by
  have hneg :
      (fun m ↦ -(((m - 1).factorial : R) * b m)) =
        fun m ↦ ((m - 1).factorial : R) * (-b m) := funext fun _ ↦ by ring
  rw [hneg, inv_factorial_mul_expCompleteBellPoly_factorial_sub_one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hprod : ∏ i : Fin n, (-b (i.1 + 1)) ^ c i =
      (-1 : R) ^ (∑ i : Fin n, c i) * ∏ i : Fin n, b (i.1 + 1) ^ c i := by
    calc
      ∏ i : Fin n, (-b (i.1 + 1)) ^ c i
          = ∏ i : Fin n, ((-1 : R) * b (i.1 + 1)) ^ c i :=
            Finset.prod_congr rfl fun i _ ↦ by rw [neg_one_mul]
      _ = (∏ i : Fin n, (-1 : R) ^ c i) * ∏ i : Fin n, b (i.1 + 1) ^ c i := by
            simp_rw [mul_pow, Finset.prod_mul_distrib]
      _ = (-1 : R) ^ (∑ i : Fin n, c i) * ∏ i : Fin n, b (i.1 + 1) ^ c i := by
            rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod, pow_add]
  ring

end RationalAlgebraPartitions

/-! ### 3. Stirling Evaluations, Rising Pochhammer Factorization, and Witnesses -/

section StirlingAndPochhammer

private lemma factorial_inv_log_series_pow (k : ℕ) :
    (PowerSeries.mk fun m : ℕ ↦ if m = 0 then (0 : ℚ) else (m : ℚ)⁻¹) ^ k =
      (k.factorial : ℚ) •
        PowerSeries.mk fun n ↦ (Nat.stirlingFirst n k : ℚ) / (n.factorial : ℚ) := by
  let L : ℚ⟦X⟧ := PowerSeries.mk fun m ↦ if m = 0 then 0 else (m : ℚ)⁻¹
  let S : ℕ → ℚ⟦X⟧ := fun l ↦
    PowerSeries.mk fun n ↦ (Nat.stirlingFirst n l : ℚ) / (n.factorial : ℚ)
  have hL_deriv : ((1 : ℚ⟦X⟧) - PowerSeries.X) * d⁄dX L = 1 := by
    have hdL : d⁄dX L = PowerSeries.mk fun _ ↦ (1 : ℚ) := by
      ext n
      rw [PowerSeries.coeff_derivative]
      simp only [L, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      push_cast
      exact inv_mul_cancel₀ (Nat.cast_add_one_ne_zero (R := ℚ) n)
    rw [hdL]
    ext (_ | n) <;> simp [sub_mul, PowerSeries.coeff_succ_X_mul]
  have hS_deriv : ∀ l, ((1 : ℚ⟦X⟧) - PowerSeries.X) * d⁄dX (S (l + 1)) = S l := by
    intro l
    ext n
    cases n with
    | zero =>
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero,
        PowerSeries.coeff_derivative, S, PowerSeries.coeff_mk, zero_add, Nat.cast_one,
        Nat.factorial_one, div_one, Nat.factorial_zero]
      cases l <;> simp [Nat.stirlingFirst_eq_zero_of_lt, Nat.stirlingFirst_self]
    | succ n =>
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, S, PowerSeries.coeff_mk]
      rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Nat.stirlingFirst_succ_succ (n + 1) l,
        Nat.factorial_succ (n + 1)]
      push_cast
      have hn : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
      field_simp [hn]
      ring
  change L ^ k = (k.factorial : ℚ) • S k
  induction k with
  | zero =>
    ext n
    cases n <;> simp [S]
  | succ k ih =>
    have hmul :
        ((1 : ℚ⟦X⟧) - PowerSeries.X) * d⁄dX (L ^ (k + 1)) =
          ((1 : ℚ⟦X⟧) - PowerSeries.X) *
            d⁄dX (((k + 1).factorial : ℚ) • S (k + 1)) := by
      calc
        ((1 : ℚ⟦X⟧) - PowerSeries.X) * d⁄dX (L ^ (k + 1))
            = (k + 1 : ℚ) • (L ^ k * (((1 : ℚ⟦X⟧) - PowerSeries.X) * d⁄dX L)) := by
              rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, PowerSeries.smul_eq_C_mul,
                ← map_natCast (PowerSeries.C (R := ℚ)) (k + 1)]
              push_cast
              ring
        _ = (k + 1 : ℚ) • ((k.factorial : ℚ) • S k) := by rw [hL_deriv, mul_one, ih]
        _ = ((k + 1).factorial : ℚ) • S k := by
              rw [smul_smul, Nat.factorial_succ]
              push_cast
              ring
        _ = ((1 : ℚ⟦X⟧) - PowerSeries.X) *
              d⁄dX (((k + 1).factorial : ℚ) • S (k + 1)) := by
              rw [Derivation.map_smul, mul_smul_comm, hS_deriv k]
    have hderiv : d⁄dX (L ^ (k + 1)) = d⁄dX (((k + 1).factorial : ℚ) • S (k + 1)) := by
      have h1 : d⁄dX L * ((1 : ℚ⟦X⟧) - PowerSeries.X) = 1 := by
        rw [mul_comm]; exact hL_deriv
      calc
        d⁄dX (L ^ (k + 1))
            = d⁄dX L * (((1 : ℚ⟦X⟧) - PowerSeries.X) * d⁄dX (L ^ (k + 1))) := by
              rw [← mul_assoc, h1, one_mul]
        _ = d⁄dX L * (((1 : ℚ⟦X⟧) - PowerSeries.X) *
              d⁄dX (((k + 1).factorial : ℚ) • S (k + 1))) := by
              rw [hmul]
        _ = d⁄dX (((k + 1).factorial : ℚ) • S (k + 1)) := by
              rw [← mul_assoc, h1, one_mul]
    refine PowerSeries.derivative.ext hderiv ?_
    simp [map_pow, L, S]

/-- Stirling evaluation of `expPartialBellPoly` over any semiring $R$:
$B_{n, k}(0!, 1!, \dots, (n - 1)!) = \genfrac{[}{]}{0pt}{}{n}{k}$. -/
theorem expPartialBellPoly_factorial_sub_one_eq_stirlingFirst {R : Type*} [Semiring R]
    (n k : ℕ) :
    expPartialBellPoly n k (fun m ↦ ((m - 1).factorial : R)) = (Nat.stirlingFirst n k : R) := by
  suffices hnat :
      expPartialBellPoly n k (fun m ↦ (m - 1).factorial) = Nat.stirlingFirst n k by
    have h1 := map_expPartialBellPoly (Nat.castRingHom R) n k (fun m ↦ (m - 1).factorial)
    change ((expPartialBellPoly n k (fun m ↦ (m - 1).factorial) : ℕ) : R) =
      expPartialBellPoly n k (fun m ↦ ((m - 1).factorial : R)) at h1
    rw [← h1, hnat]
  suffices hrat :
      (expPartialBellPoly n k (fun m ↦ ((m - 1).factorial : ℚ))) = (Nat.stirlingFirst n k : ℚ) by
    have h1 := map_expPartialBellPoly (Nat.castRingHom ℚ) n k (fun m ↦ (m - 1).factorial)
    change ((expPartialBellPoly n k (fun m ↦ (m - 1).factorial) : ℕ) : ℚ) =
      expPartialBellPoly n k (fun m ↦ ((m - 1).factorial : ℚ)) at h1
    exact Nat.cast_injective (h1.trans hrat)
  let L : ℚ⟦X⟧ := PowerSeries.mk fun m ↦ if m = 0 then 0 else (m : ℚ)⁻¹
  have hL0 : PowerSeries.constantCoeff L = 0 := by simp [L]
  have hx : ∀ m, 1 ≤ m → m ≤ n →
      (m.factorial : ℚ) * PowerSeries.coeff m L = ((m - 1).factorial : ℚ) := fun m hm1 _ ↦ by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
    simp only [L, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    have hm_ne : ((m' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hm_ne]
  have hpow := coeff_pow_eq_factorial_div_mul_expPartialBellPoly hL0 n k
  rw [expPartialBellPoly_congr hx, factorial_inv_log_series_pow k, PowerSeries.coeff_smul,
    PowerSeries.coeff_mk, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] at hpow
  have hk_ne : (k.factorial : ℚ) ≠ 0 := by positivity
  have hn_ne : (n.factorial : ℚ) ≠ 0 := by positivity
  calc
    expPartialBellPoly n k (fun m ↦ ((m - 1).factorial : ℚ))
        = ((n.factorial : ℚ) / (k.factorial : ℚ)) *
            (((k.factorial : ℚ) / (n.factorial : ℚ)) *
              expPartialBellPoly n k (fun m ↦ ((m - 1).factorial : ℚ))) := by
          field_simp [hn_ne, hk_ne]
    _ = ((n.factorial : ℚ) / (k.factorial : ℚ)) *
          ((k.factorial : ℚ) * ((Nat.stirlingFirst n k : ℚ) / (n.factorial : ℚ))) := by
          rw [← hpow]
    _ = (Nat.stirlingFirst n k : ℚ) := by field_simp [hn_ne, hk_ne]

/-- Rising Pochhammer factorization of exponential complete Bell polynomials over any commutative
semiring $R$:
$Y_r(0!\, c, 1!\, c, \dots, (r - 1)!\, c) = \prod_{j = 0}^{r - 1} (c + j)$. -/
theorem expCompleteBellPoly_smul_factorial_sub_one {R : Type*} [CommSemiring R] (r : ℕ) (c : R) :
    expCompleteBellPoly r (fun m ↦ c * ((m - 1).factorial : R)) =
      ∏ j ∈ Finset.range r, (c + (j : R)) := by
  have hpoch : (ascPochhammer R r).eval c = ∏ j ∈ Finset.range r, (c + (j : R)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, ih, Finset.prod_range_succ]
  rw [← hpoch, ascPochhammer_eq_sum_stirlingFirst, Polynomial.eval_finsetSum,
    expCompleteBellPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul,
    expPartialBellPoly_smul, expPartialBellPoly_factorial_sub_one_eq_stirlingFirst, mul_comm]

/-- Non-vacuity and concrete separation witnesses over `ℤ` and `ℚ`: exhibits partial Bell values
(`B_{3, 2}(2, 3, 5) = 18`), complete Bell values (`Y_3(2, 3, 5) = 31`), Stirling recovery
(`B_{4, 2}(0!, 1!, 2!, 3!) = 11`), and rising Pochhammer evaluation
(`Y_3(1/2, 1!/2, 2!/2) = 15/8`). -/
theorem exists_expBell_witness :
    Nontrivial ℚ ∧
      expPartialBellPoly 3 2 (fun m : ℕ ↦ if m = 1 then (2 : ℤ) else if m = 2 then 3 else 5) =
        18 ∧
      expCompleteBellPoly 3 (fun m : ℕ ↦ if m = 1 then (2 : ℤ) else if m = 2 then 3 else 5) =
        31 ∧
      expPartialBellPoly 4 2 (fun m ↦ ((m - 1).factorial : ℤ)) = 11 ∧
      expCompleteBellPoly 3 (fun m ↦ (1 / 2 : ℚ) * ((m - 1).factorial : ℚ)) = 15 / 8 := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [expPartialBellPoly_three_two]; norm_num
  · rw [expCompleteBellPoly_three]; norm_num
  · rw [expPartialBellPoly_factorial_sub_one_eq_stirlingFirst]; decide
  · rw [expCompleteBellPoly_smul_factorial_sub_one]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, add_zero,
      Nat.cast_one, Nat.cast_ofNat]
    norm_num

end StirlingAndPochhammer

end Papers.arxiv_2603_27266
