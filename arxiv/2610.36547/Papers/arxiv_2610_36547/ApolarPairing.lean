module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shota Maehara, "On an exponent-preserving
   duality for Coxeter multiarrangements of type $B_2$", arXiv:2610.36547,
   https://arxiv.org/abs/2610.36547. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36547.SigmaDuality

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The Two-Dimensional Apolar Pairing and Orthogonal Complement Formula

Formalizes the apolar bilinear pairing `B_n(f, g) = g(∂_y, -∂_x)(f)` on degree-`n` homogeneous
polynomials in `K[x, y]`, its non-degeneracy when `ringChar K = 0` or `2 ≤ ringChar K` with
`n < ringChar K`, and the orthogonal complement identity
`(α^m S_{n-m})^⊥ = α^{n-m+1} S_{m-1}` for `1 ≤ m ≤ n` and `α ≠ 0` (`arXiv:2610.36547`,
Section 3).

## Main declarations

* `Papers.arxiv_2610_36547.apolarDiffOp`:
  differential-operator `K`-algebra homomorphism `g ↦ g(∂_y, -∂_x)` on `MvPolynomial (Fin 2) K`.
* `Papers.arxiv_2610_36547.apolarPairing`,
  `Papers.arxiv_2610_36547.apolarPairing_apply`,
  `Papers.arxiv_2610_36547.C_apolarPairing_eq`:
  the apolar bilinear pairing `B_n : S_n × S_n → K` and degree-zero operator identity.
* `Papers.arxiv_2610_36547.nondegenerate_apolarPairing`:
  non-degeneracy of `apolarPairing K n` when `ringChar K = 0` or
  `2 ≤ ringChar K ∧ n < ringChar K`.
* `Papers.arxiv_2610_36547.leftOrthogonal_apolarPairing_eq`:
  `(α^m S_{n-m})^⊥ = α^{n-m+1} S_{m-1}` under `apolarPairing K n` for `1 ≤ m ≤ n` and `α ≠ 0`.

## Source correspondence

- `300_section3.tex`: Lemma `lemma:key`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36547

open scoped Papers.arxiv_2610_36547
open HyperplaneArrangement
open Module (Dual)
open MvPolynomial (C X pderiv homogeneousSubmodule)

/-! ### 1. Differential operator algebra homomorphism and apolar pairing `B_n` -/

private lemma commute_pderiv_neg_pderiv (K : Type*) [CommRing K] :
    Commute ((pderiv (R := K) (1 : Fin 2)).toLinearMap)
      (-((pderiv (R := K) (0 : Fin 2)).toLinearMap)) := by
  apply LinearMap.ext
  intro f
  change pderiv (R := K) 1 (-pderiv (R := K) 0 f) = -(pderiv (R := K) 0 (pderiv (R := K) 1 f))
  rw [map_neg, MvPolynomial.pderiv_comm]

private noncomputable def apolarMonoidHom (K : Type*) [CommRing K] :
    Multiplicative (Fin 2 →₀ ℕ) →* Module.End K (MvPolynomial (Fin 2) K) where
  toFun μ :=
    ((pderiv (R := K) (1 : Fin 2)).toLinearMap ^ μ.toAdd 0) *
      ((-((pderiv (R := K) (0 : Fin 2)).toLinearMap)) ^ μ.toAdd 1)
  map_one' := by simp
  map_mul' μ ν := by
    have hcomm := commute_pderiv_neg_pderiv K
    have hswap : ((-((pderiv (R := K) (0 : Fin 2)).toLinearMap)) ^ μ.toAdd 1) *
        ((pderiv (R := K) (1 : Fin 2)).toLinearMap ^ ν.toAdd 0) =
        ((pderiv (R := K) (1 : Fin 2)).toLinearMap ^ ν.toAdd 0) *
          ((-((pderiv (R := K) (0 : Fin 2)).toLinearMap)) ^ μ.toAdd 1) :=
      ((hcomm.symm.pow_left (μ.toAdd 1)).pow_right (ν.toAdd 0)).eq
    simp only [toAdd_mul, Finsupp.add_apply, pow_add]
    calc
      (pderiv (R := K) (1 : Fin 2)).toLinearMap ^ μ.toAdd 0 *
          (pderiv (R := K) (1 : Fin 2)).toLinearMap ^ ν.toAdd 0 *
          ((-((pderiv (R := K) (0 : Fin 2)).toLinearMap)) ^ μ.toAdd 1 *
            (-((pderiv (R := K) (0 : Fin 2)).toLinearMap)) ^ ν.toAdd 1)
        = (pderiv (R := K) (1 : Fin 2)).toLinearMap ^ μ.toAdd 0 *
            (((pderiv (R := K) (1 : Fin 2)).toLinearMap ^ ν.toAdd 0 *
              (-((pderiv (R := K) (0 : Fin 2)).toLinearMap)) ^ μ.toAdd 1) *
              (-((pderiv (R := K) (0 : Fin 2)).toLinearMap)) ^ ν.toAdd 1) := by
          simp only [mul_assoc]
      _ = _ := by
          rw [← hswap]
          simp only [mul_assoc]

/-- The differential-operator `K`-algebra homomorphism `g ↦ g(∂_y, -∂_x)` on `K[x, y]`. -/
noncomputable def apolarDiffOp (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K →ₐ[K] Module.End K (MvPolynomial (Fin 2) K) :=
  AddMonoidAlgebra.lift K (Module.End K (MvPolynomial (Fin 2) K)) (Fin 2 →₀ ℕ)
    (apolarMonoidHom K)

theorem apolarDiffOp_C {K : Type*} [CommRing K] (a : K)
    (f : MvPolynomial (Fin 2) K) :
    apolarDiffOp K (C a) f = a • f := by
  change (apolarDiffOp K (algebraMap K (MvPolynomial (Fin 2) K) a)) f = a • f
  rw [AlgHom.commutes]
  rfl

@[simp] theorem apolarDiffOp_X_zero {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    apolarDiffOp K (X 0) f = pderiv 1 f := by
  rw [apolarDiffOp]
  change (AddMonoidAlgebra.lift K (Module.End K (MvPolynomial (Fin 2) K)) (Fin 2 →₀ ℕ)
    (apolarMonoidHom K)
    (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 2) 1) (1 : K))) f = _
  rw [AddMonoidAlgebra.lift_single]
  simp [apolarMonoidHom]

@[simp] theorem apolarDiffOp_X_one {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    apolarDiffOp K (X 1) f = -pderiv 0 f := by
  rw [apolarDiffOp]
  change (AddMonoidAlgebra.lift K (Module.End K (MvPolynomial (Fin 2) K)) (Fin 2 →₀ ℕ)
    (apolarMonoidHom K)
    (AddMonoidAlgebra.single (Finsupp.single (1 : Fin 2) 1) (1 : K))) f = _
  rw [AddMonoidAlgebra.lift_single]
  simp [apolarMonoidHom]

/-- The apolar bilinear pairing `B_n(f, g) = g(∂_y, -∂_x)(f)` on `S_n × S_n`. -/
noncomputable def apolarPairing (K : Type*) [Field K] (n : ℕ) :
    LinearMap.BilinForm K (homogeneousSubmodule (Fin 2) K n) :=
  LinearMap.mk₂ K (fun f g ↦ (apolarDiffOp K g.1 f.1).coeff 0)
    (fun f₁ f₂ g ↦ by simp [map_add])
    (fun c f g ↦ by simp [map_smul])
    (fun f g₁ g₂ ↦ by simp [map_add])
    (fun c f g ↦ by simp [map_smul])

@[simp, grind =] theorem apolarPairing_apply {K : Type*} [Field K] (n : ℕ)
    (f g : homogeneousSubmodule (Fin 2) K n) :
    apolarPairing K n f g = (apolarDiffOp K g.1 f.1).coeff 0 := by
  rw [apolarPairing]
  rfl

private lemma pderiv_one_pow_isHomogeneous {K : Type*} [CommRing K]
    {f : MvPolynomial (Fin 2) K} {m : ℕ} (hf : f.IsHomogeneous m) :
    ∀ a : ℕ, (((pderiv (R := K) (1 : Fin 2)).toLinearMap ^ a) f).IsHomogeneous (m - a)
  | 0 => by simpa using hf
  | a + 1 => by
    rw [pow_succ', mul_apply_eq_comp]
    simpa [Nat.sub_sub] using
      MvPolynomial.IsHomogeneous.pderiv (pderiv_one_pow_isHomogeneous hf a)

private lemma neg_pderiv_zero_pow_isHomogeneous {K : Type*} [CommRing K]
    {f : MvPolynomial (Fin 2) K} {m : ℕ} (hf : f.IsHomogeneous m) :
    ∀ b : ℕ, (((-((pderiv (R := K) (0 : Fin 2)).toLinearMap)) ^ b) f).IsHomogeneous (m - b)
  | 0 => by simpa using hf
  | b + 1 => by
    rw [pow_succ', mul_apply_eq_comp]
    change (-pderiv (R := K) 0 (((-((pderiv (R := K) 0).toLinearMap)) ^ b) f)).IsHomogeneous _
    simpa [Nat.sub_sub] using
      (MvPolynomial.IsHomogeneous.pderiv (neg_pderiv_zero_pow_isHomogeneous hf b)).neg

private lemma apolarDiffOp_isHomogeneous {K : Type*} [CommRing K]
    {g f : MvPolynomial (Fin 2) K} {k m : ℕ} (hg : g.IsHomogeneous k)
    (hf : f.IsHomogeneous m) :
    (apolarDiffOp K g f).IsHomogeneous (m - k) := by
  rw [g.as_sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine MvPolynomial.IsHomogeneous.sum g.support _ (m - k) fun d hd ↦ ?_
  have hdeg : d 0 + d 1 = k := by
    have h1 := hg (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h1
    simpa using h1
  have hprod : d.prod (fun i e ↦ (X i : MvPolynomial (Fin 2) K) ^ e) = X 0 ^ d 0 * X 1 ^ d 1 := by
    rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two]
  have hX0 : apolarDiffOp K (X 0) = (pderiv (R := K) (1 : Fin 2)).toLinearMap :=
    LinearMap.ext apolarDiffOp_X_zero
  have hX1 : apolarDiffOp K (X 1) = -((pderiv (R := K) (0 : Fin 2)).toLinearMap) :=
    LinearMap.ext apolarDiffOp_X_one
  rw [MvPolynomial.monomial_eq, hprod, map_mul, map_mul, map_pow, map_pow, hX0, hX1,
    mul_apply_eq_comp, apolarDiffOp_C, MvPolynomial.smul_eq_C_mul, mul_apply_eq_comp]
  have hhom_iter :
      (((pderiv (R := K) (1 : Fin 2)).toLinearMap ^ d 0)
        (((-((pderiv (R := K) (0 : Fin 2)).toLinearMap)) ^ d 1) f)).IsHomogeneous (m - k) := by
    rw [show m - k = (m - d 1) - d 0 by omega]
    exact pderiv_one_pow_isHomogeneous (neg_pderiv_zero_pow_isHomogeneous hf (d 1)) (d 0)
  exact hhom_iter.C_mul (g.coeff d)

/-- For homogeneous degree-`n` polynomials `f, g ∈ S_n`, `apolarDiffOp K g.1 f.1` is homogeneous
of degree `0`, hence equals `C (apolarPairing K n f g)`. -/
theorem C_apolarPairing_eq (K : Type*) [Field K] (n : ℕ)
    (f g : homogeneousSubmodule (Fin 2) K n) :
    C (apolarPairing K n f g) = apolarDiffOp K g.1 f.1 := by
  rw [apolarPairing_apply]
  have hhom : (apolarDiffOp K g.1 f.1).IsHomogeneous 0 := by
    simpa [Nat.sub_self] using apolarDiffOp_isHomogeneous
      ((MvPolynomial.mem_homogeneousSubmodule n _).mp g.2)
      ((MvPolynomial.mem_homogeneousSubmodule n _).mp f.2)
  by_cases h0 : apolarDiffOp K g.1 f.1 = 0
  · simp [h0]
  · exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hhom.totalDegree h0)).symm

/-! ### 2. Non-degeneracy of `B_n` -/

section NondegeneracyHelpers
variable {K : Type*} [Field K]

private lemma pderiv_zero_pow (i : ℕ) :
    ∀ k : ℕ, ((pderiv (R := K) (0 : Fin 2)).toLinearMap ^ k)
        (X 0 ^ i : MvPolynomial (Fin 2) K) =
      if k ≤ i then (Nat.descFactorial i k : K) • X 0 ^ (i - k) else 0
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', mul_apply_eq_comp, pderiv_zero_pow i k]
    by_cases hki : k ≤ i
    · simp only [hki, ↓reduceIte]
      by_cases hksi : k + 1 ≤ i
      · simp only [hksi, ↓reduceIte]
        change pderiv (R := K) 0 ((Nat.descFactorial i k : K) • X 0 ^ (i - k)) = _
        rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow,
          MvPolynomial.pderiv_X_self, mul_one, ← map_natCast C (i - k)]
        simp only [MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← MvPolynomial.C_mul]
        rw [← Nat.cast_mul, mul_comm (Nat.descFactorial i k), ← Nat.descFactorial_succ, Nat.sub_sub]
      · have heq : i - k = 0 := by omega
        simp only [hksi, ↓reduceIte, heq, pow_zero]
        change pderiv (R := K) 0 ((Nat.descFactorial i k : K) • (1 : MvPolynomial (Fin 2) K)) = 0
        rw [MvPolynomial.smul_eq_C_mul, mul_one, MvPolynomial.pderiv_C]
    · have hksi : ¬ k + 1 ≤ i := by omega
      simp only [hki, hksi, ↓reduceIte, map_zero]

private lemma pderiv_one_pow (m : ℕ) :
    ∀ k : ℕ, ((pderiv (R := K) (1 : Fin 2)).toLinearMap ^ k)
        (X 1 ^ m : MvPolynomial (Fin 2) K) =
      if k ≤ m then (Nat.descFactorial m k : K) • X 1 ^ (m - k) else 0
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', mul_apply_eq_comp, pderiv_one_pow m k]
    by_cases hkm : k ≤ m
    · simp only [hkm, ↓reduceIte]
      by_cases hksm : k + 1 ≤ m
      · simp only [hksm, ↓reduceIte]
        change pderiv (R := K) 1 ((Nat.descFactorial m k : K) • X 1 ^ (m - k)) = _
        rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow,
          MvPolynomial.pderiv_X_self, mul_one, ← map_natCast C (m - k)]
        simp only [MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← MvPolynomial.C_mul]
        rw [← Nat.cast_mul, mul_comm (Nat.descFactorial m k), ← Nat.descFactorial_succ, Nat.sub_sub]
      · have heq : m - k = 0 := by omega
        simp only [hksm, ↓reduceIte, heq, pow_zero]
        change pderiv (R := K) 1 ((Nat.descFactorial m k : K) • (1 : MvPolynomial (Fin 2) K)) = 0
        rw [MvPolynomial.smul_eq_C_mul, mul_one, MvPolynomial.pderiv_C]
    · have hksm : ¬ k + 1 ≤ m := by omega
      simp only [hkm, hksm, ↓reduceIte, map_zero]

private lemma pderiv_zero_comm_X_one (p : MvPolynomial (Fin 2) K) :
    ∀ k : ℕ, ((pderiv (R := K) (0 : Fin 2)).toLinearMap ^ k) (p * X 1) =
      ((pderiv (R := K) (0 : Fin 2)).toLinearMap ^ k) p * X 1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', mul_apply_eq_comp, pderiv_zero_comm_X_one p k]
    change pderiv (R := K) 0 _ =
      (pderiv (R := K) 0 (((pderiv (R := K) 0).toLinearMap ^ k) p)) * X 1
    rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (by decide), smul_zero, zero_add,
      smul_eq_mul, mul_comm]

private lemma pderiv_zero_comm_X_one_pow (p : MvPolynomial (Fin 2) K) (k : ℕ) :
    ∀ m : ℕ, ((pderiv (R := K) (0 : Fin 2)).toLinearMap ^ k) (p * X 1 ^ m) =
      ((pderiv (R := K) (0 : Fin 2)).toLinearMap ^ k) p * X 1 ^ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, ← mul_assoc, pderiv_zero_comm_X_one, pderiv_zero_comm_X_one_pow p k m,
      mul_assoc]

private lemma pderiv_one_comm_X_zero (p : MvPolynomial (Fin 2) K) :
    ∀ k : ℕ, ((pderiv (R := K) (1 : Fin 2)).toLinearMap ^ k) (X 0 * p) =
      X 0 * ((pderiv (R := K) (1 : Fin 2)).toLinearMap ^ k) p
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', mul_apply_eq_comp, pderiv_one_comm_X_zero p k]
    change pderiv (R := K) 1 _ =
      X 0 * (pderiv (R := K) 1 (((pderiv (R := K) 1).toLinearMap ^ k) p))
    rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (by decide), smul_zero, add_zero,
      smul_eq_mul]

private lemma pderiv_one_comm_X_zero_pow (p : MvPolynomial (Fin 2) K) (k : ℕ) :
    ∀ i : ℕ, ((pderiv (R := K) (1 : Fin 2)).toLinearMap ^ k) (X 0 ^ i * p) =
      X 0 ^ i * ((pderiv (R := K) (1 : Fin 2)).toLinearMap ^ k) p
  | 0 => by simp
  | i + 1 => by
    rw [pow_succ', mul_assoc, pderiv_one_comm_X_zero, pderiv_one_comm_X_zero_pow p k i,
      ← mul_assoc]

private lemma apolarDiffOp_monomial_pair {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    apolarDiffOp K (X 0 ^ (n - j) * X 1 ^ j) (X 0 ^ i * X 1 ^ (n - i)) =
      if i = j then
        ((-1 : K) ^ j * (Nat.factorial j * Nat.factorial (n - j) : ℕ)) •
          (1 : MvPolynomial (Fin 2) K)
      else 0 := by
  have hX0 : apolarDiffOp K (X 0) = (pderiv (R := K) (1 : Fin 2)).toLinearMap :=
    LinearMap.ext apolarDiffOp_X_zero
  have hX1 : apolarDiffOp K (X 1) = -((pderiv (R := K) (0 : Fin 2)).toLinearMap) :=
    LinearMap.ext apolarDiffOp_X_one
  have hop : apolarDiffOp K (X 0 ^ (n - j) * X 1 ^ j) =
      ((pderiv (R := K) (1 : Fin 2)).toLinearMap ^ (n - j)) *
        ((-((pderiv (R := K) (0 : Fin 2)).toLinearMap)) ^ j) := by
    rw [map_mul, map_pow, map_pow, hX0, hX1]
  rw [hop, mul_apply_eq_comp]
  have hneg : (-((pderiv (R := K) (0 : Fin 2)).toLinearMap)) ^ j =
      (-1 : K) ^ j • ((pderiv (R := K) (0 : Fin 2)).toLinearMap ^ j) := by
    rw [← neg_one_smul K ((pderiv (R := K) (0 : Fin 2)).toLinearMap), smul_pow]
  rw [hneg, LinearMap.smul_apply, pderiv_zero_comm_X_one_pow, pderiv_zero_pow]
  by_cases hji : j ≤ i
  · simp only [hji, ↓reduceIte, smul_mul_assoc, map_smul, pderiv_one_comm_X_zero_pow,
      pderiv_one_pow]
    by_cases hnj : n - j ≤ n - i
    · have hij : i = j := by omega
      subst hij
      simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one,
        Nat.descFactorial_self, MvPolynomial.smul_eq_C_mul]
      simp only [one_mul, ← map_mul, Nat.cast_mul]
    · have hij : i ≠ j := by omega
      simp only [hnj, hij, ↓reduceIte, mul_zero, smul_zero]
  · have hij : i ≠ j := by omega
    simp only [hji, hij, ↓reduceIte, zero_mul, smul_zero, map_zero]

end NondegeneracyHelpers

private lemma factorial_mul_factorial_ne_zero (K : Type*) [Field K] {n j : ℕ} (hj : j ≤ n)
    (hp : ringChar K = 0 ∨ (2 ≤ ringChar K ∧ n < ringChar K)) :
    ((Nat.factorial j * Nat.factorial (n - j) : ℕ) : K) ≠ 0 := by
  have : CharP K (ringChar K) := ringChar.charP K
  rcases hp with hp0 | ⟨hp2, hnp⟩
  · rw [ne_eq, CharP.cast_eq_zero_iff K (ringChar K), hp0, zero_dvd_iff]
    exact mul_ne_zero (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero _)
  · have hprime : Nat.Prime (ringChar K) :=
      (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right (by omega)
    rw [ne_eq, CharP.cast_eq_zero_iff K (ringChar K), hprime.dvd_mul, not_or]
    exact ⟨fun hdvd ↦ absurd (Nat.Prime.dvd_factorial hprime |>.mp hdvd) (by omega),
      fun hdvd ↦ absurd (Nat.Prime.dvd_factorial hprime |>.mp hdvd) (by omega)⟩

private lemma coeff_X_zero_pow_mul_X_one_pow {K : Type*} [CommRing K] (a b : ℕ)
    (μ : Fin 2 →₀ ℕ) :
    ((X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) K)).coeff μ =
      if Finsupp.single 0 a + Finsupp.single 1 b = μ then 1 else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial, eq_comm]

/-- Non-degeneracy of the apolar pairing `B_n`: `apolarPairing K n` is non-degenerate whenever
`ringChar K = 0` or `2 ≤ ringChar K ∧ n < ringChar K`. -/
theorem nondegenerate_apolarPairing (K : Type*) [Field K] (n : ℕ)
    (hp : ringChar K = 0 ∨ (2 ≤ ringChar K ∧ n < ringChar K)) :
    (apolarPairing K n).Nondegenerate := by
  let v : Fin (n + 1) → homogeneousSubmodule (Fin 2) K n := fun i ↦
    ⟨X 0 ^ (i : ℕ) * X 1 ^ (n - (i : ℕ)), (MvPolynomial.mem_homogeneousSubmodule n _).mpr (by
      have h1 := (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).pow (i : ℕ)
      have h2 := (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).pow (n - (i : ℕ))
      simpa [show (i : ℕ) + (n - (i : ℕ)) = n by omega] using h1.mul h2)⟩
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨p, hp_mem⟩ _
    have hp_hom := (MvPolynomial.mem_homogeneousSubmodule n _).mp hp_mem
    have hp_sum : (⟨p, hp_mem⟩ : homogeneousSubmodule (Fin 2) K n) =
        ∑ i : Fin (n + 1), (p.coeff (Finsupp.single 0 (i : ℕ) +
          Finsupp.single 1 (n - (i : ℕ)))) • v i := by
      ext μ
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, MvPolynomial.coeff_sum]
      by_cases hμ : μ ∈ p.support
      · have hdeg : μ 0 + μ 1 = n := by
          have h1 := hp_hom (MvPolynomial.mem_support_iff.mp hμ)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h1
          simpa using h1
        let i₀ : Fin (n + 1) := ⟨μ 0, by omega⟩
        have hμ_eq : Finsupp.single 0 (i₀ : ℕ) + Finsupp.single 1 (n - (i₀ : ℕ)) = μ := by
          ext k; fin_cases k <;> simp [i₀, show n - μ 0 = μ 1 by omega]
        rw [Finset.sum_eq_single i₀]
        · simp only [v, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_zero_pow_mul_X_one_pow,
            hμ_eq, ↓reduceIte, mul_one]
        · intro j _ hji
          have hne : Finsupp.single (0 : Fin 2) (j : ℕ) + Finsupp.single 1 (n - (j : ℕ)) ≠ μ := by
            intro heq
            have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
            simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue,
              ↓reduceIte] at h0
            exact hji (Fin.ext (by simpa using h0))
          simp only [v, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_zero_pow_mul_X_one_pow,
            hne, ↓reduceIte, mul_zero]
        · intro hni; exact (hni (Finset.mem_univ i₀)).elim
      · rw [MvPolynomial.notMem_support_iff.mp hμ]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases heq : Finsupp.single (0 : Fin 2) (j : ℕ) + Finsupp.single 1 (n - (j : ℕ)) = μ
        · rw [heq, MvPolynomial.notMem_support_iff.mp hμ]
          simp
        · simp only [v, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_zero_pow_mul_X_one_pow,
            heq, ↓reduceIte, mul_zero]
    rw [hp_sum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hpair : ∀ i j : Fin (n + 1),
      apolarPairing K n (v i) (v ⟨n - (j : ℕ), by omega⟩) =
        if i = j then
          (-1 : K) ^ (j : ℕ) * (Nat.factorial (j : ℕ) * Nat.factorial (n - (j : ℕ)) : ℕ)
        else 0 := by
    intro i j
    rw [apolarPairing_apply]
    dsimp only [v]
    rw [show n - (n - (j : ℕ)) = (j : ℕ) by omega,
      apolarDiffOp_monomial_pair (by omega : (i : ℕ) ≤ n) (by omega : (j : ℕ) ≤ n)]
    by_cases hij : i = j
    · subst hij
      simp
    · have hij_val : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      simp [hij, hij_val]
  refine ⟨fun f hf ↦ ?_, fun g hg ↦ ?_⟩
  · have hf_span : f ∈ Submodule.span K (Set.range v) := hspan ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hf_span
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := hf (v ⟨n - (j : ℕ), by omega⟩)
    simp only [map_sum, LinearMap.map_smul, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, smul_eq_mul] at hj
    have hsum : ∑ i : Fin (n + 1), c i * apolarPairing K n (v i) (v ⟨n - (j : ℕ), by omega⟩) =
        c j * ((-1 : K) ^ (j : ℕ) *
          (Nat.factorial (j : ℕ) * Nat.factorial (n - (j : ℕ)) : ℕ)) := by
      rw [Finset.sum_eq_single j]
      · simp [hpair]
      · intro i _ hij
        simp [hpair, hij]
      · intro hni; exact (hni (Finset.mem_univ j)).elim
    rw [hsum] at hj
    have hne0 : (-1 : K) ^ (j : ℕ) *
        (Nat.factorial (j : ℕ) * Nat.factorial (n - (j : ℕ)) : ℕ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (factorial_mul_factorial_ne_zero K (by omega : (j : ℕ) ≤ n) hp)
    rw [(mul_eq_zero.mp hj).resolve_right hne0, zero_smul]
  · have hg_span : g ∈ Submodule.span K (Set.range v) := hspan ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hg_span
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := hg (v ⟨n - (i : ℕ), by omega⟩)
    simp only [map_sum, LinearMap.map_smul, smul_eq_mul] at hi
    have hsum : ∑ j : Fin (n + 1), c j *
        apolarPairing K n (v ⟨n - (i : ℕ), by omega⟩) (v j) =
        c i * ((-1 : K) ^ (n - (i : ℕ)) *
          (Nat.factorial (n - (i : ℕ)) * Nat.factorial (n - (n - (i : ℕ))) : ℕ)) := by
      rw [Finset.sum_eq_single i]
      · have hp'' := hpair ⟨n - (i : ℕ), by omega⟩ ⟨n - (i : ℕ), by omega⟩
        simp only [↓reduceIte] at hp''
        have hv_eq : (⟨n - (n - (i : ℕ)), by omega⟩ : Fin (n + 1)) = i :=
          Fin.ext (by dsimp; omega)
        rw [hv_eq] at hp''
        rw [hp'']
      · intro j _ hij
        have hne : (⟨n - (i : ℕ), by omega⟩ : Fin (n + 1)) ≠ ⟨n - (j : ℕ), by omega⟩ := by
          intro heq
          have h1 := congrArg Fin.val heq
          dsimp at h1
          exact hij (Fin.ext (by omega))
        have hp'' := hpair ⟨n - (i : ℕ), by omega⟩ ⟨n - (j : ℕ), by omega⟩
        simp only [hne, ↓reduceIte] at hp''
        have hv_eq : (⟨n - (n - (j : ℕ)), by omega⟩ : Fin (n + 1)) = j :=
          Fin.ext (by dsimp; omega)
        rw [hv_eq] at hp''
        rw [hp'', mul_zero]
      · intro hni; exact (hni (Finset.mem_univ i)).elim
    rw [hsum] at hi
    have hne0 : (-1 : K) ^ (n - (i : ℕ)) *
        (Nat.factorial (n - (i : ℕ)) * Nat.factorial (n - (n - (i : ℕ))) : ℕ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (factorial_mul_factorial_ne_zero K (by omega : n - (i : ℕ) ≤ n) hp)
    rw [(mul_eq_zero.mp hi).resolve_right hne0, zero_smul]

/-! ### 3. Orthogonal complement `(α^m S_{n-m})^⊥ = α^{n-m+1} S_{m-1}` -/

section OrthogonalHelpers
variable {K : Type*} [Field K]

private noncomputable def apolarDeriv (α : Dual K (Fin 2 → K)) :
    Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  (C (α (Pi.single 0 1)) : MvPolynomial (Fin 2) K) • pderiv (R := K) (1 : Fin 2) -
    (C (α (Pi.single 1 1)) : MvPolynomial (Fin 2) K) • pderiv (R := K) (0 : Fin 2)

private lemma apolarDeriv_apply (α : Dual K (Fin 2 → K)) (f : MvPolynomial (Fin 2) K) :
    apolarDeriv α f =
      C (α (Pi.single 0 1)) * pderiv (R := K) 1 f -
        C (α (Pi.single 1 1)) * pderiv (R := K) 0 f := by
  rfl

private lemma apolarDeriv_eq_apolarDiffOp (α : Dual K (Fin 2 → K))
    (f : MvPolynomial (Fin 2) K) :
    apolarDeriv α f = apolarDiffOp K (linearPoly α) f := by
  rw [linearPoly_def, Fin.sum_univ_two, map_add, map_mul, map_mul, LinearMap.add_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, apolarDiffOp_X_zero, apolarDiffOp_X_one,
    apolarDiffOp_C, apolarDiffOp_C, apolarDeriv_apply]
  simp only [MvPolynomial.smul_eq_C_mul]
  ring

private lemma apolarDeriv_pow_eq_apolarDiffOp (α : Dual K (Fin 2 → K)) (m : ℕ)
    (f : MvPolynomial (Fin 2) K) :
    ((apolarDeriv α).toLinearMap ^ m) f = apolarDiffOp K (linearPoly α ^ m) f := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', map_mul, mul_apply_eq_comp]
    exact apolarDeriv_eq_apolarDiffOp α _

private lemma apolarDeriv_linearPoly_self (α : Dual K (Fin 2 → K)) :
    apolarDeriv α (linearPoly α) = 0 := by
  rw [apolarDeriv_apply, pderiv_linearPoly, pderiv_linearPoly]
  ring

private lemma apolarDeriv_isHomogeneous {α : Dual K (Fin 2 → K)} {f : MvPolynomial (Fin 2) K}
    {d : ℕ} (hf : f.IsHomogeneous d) : (apolarDeriv α f).IsHomogeneous (d - 1) := by
  rw [apolarDeriv_apply]
  exact ((MvPolynomial.IsHomogeneous.pderiv hf).C_mul _).sub
    ((MvPolynomial.IsHomogeneous.pderiv hf).C_mul _)

private lemma apolarDeriv_pow_isHomogeneous {α : Dual K (Fin 2 → K)}
    {f : MvPolynomial (Fin 2) K} {n : ℕ} (hf : f.IsHomogeneous n) :
    ∀ m : ℕ, (((apolarDeriv α).toLinearMap ^ m) f).IsHomogeneous (n - m)
  | 0 => by simpa using hf
  | m + 1 => by
    rw [pow_succ', mul_apply_eq_comp]
    simpa [Nat.sub_sub] using apolarDeriv_isHomogeneous (apolarDeriv_pow_isHomogeneous hf m)

private lemma apolarPairing_mul_pow {n m : ℕ} (hmn : m ≤ n) (α : Dual K (Fin 2 → K))
    (f : homogeneousSubmodule (Fin 2) K n) (h : homogeneousSubmodule (Fin 2) K (n - m)) :
    apolarPairing K n f ⟨linearPoly α ^ m * h.1,
      (MvPolynomial.mem_homogeneousSubmodule n _).mpr (by
        simpa [show m + (n - m) = n by omega] using
          ((isHomogeneous_linearPoly α).pow m).mul
            ((MvPolynomial.mem_homogeneousSubmodule (n - m) _).mp h.2))⟩ =
      apolarPairing K (n - m) ⟨((apolarDeriv α).toLinearMap ^ m) f.1,
        (MvPolynomial.mem_homogeneousSubmodule (n - m) _).mpr
          (apolarDeriv_pow_isHomogeneous
            ((MvPolynomial.mem_homogeneousSubmodule n _).mp f.2) m)⟩ h := by
  simp only [apolarPairing_apply]
  rw [mul_comm (linearPoly α ^ m), map_mul, mul_apply_eq_comp, ← apolarDeriv_pow_eq_apolarDiffOp]

private lemma apolarDeriv_pow_mul_self_pow (α : Dual K (Fin 2 → K))
    (p : MvPolynomial (Fin 2) K) :
    ∀ m r : ℕ, ((apolarDeriv α).toLinearMap ^ m) (linearPoly α ^ r * p) =
      linearPoly α ^ r * ((apolarDeriv α).toLinearMap ^ m) p
  | 0, _ => by simp
  | m + 1, r => by
    rw [pow_succ', mul_apply_eq_comp, apolarDeriv_pow_mul_self_pow α p m r]
    change apolarDeriv α (linearPoly α ^ r * ((apolarDeriv α).toLinearMap ^ m) p) = _
    rw [Derivation.leibniz, Derivation.leibniz_pow, apolarDeriv_linearPoly_self]
    simp only [mul_zero, smul_zero, add_zero, smul_eq_mul]
    rw [mul_apply_eq_comp]
    rfl

end OrthogonalHelpers

/-- Orthogonality identity `(α^m S_{n-m})^⊥ = α^{n-m+1} S_{m-1}` under `apolarPairing K n` for
`1 ≤ m ≤ n` and `α ≠ 0`, whenever `ringChar K = 0` or `2 ≤ ringChar K ∧ n < ringChar K`. -/
theorem leftOrthogonal_apolarPairing_eq (K : Type*) [Field K] (n m : ℕ)
    (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hp : ringChar K = 0 ∨ (2 ≤ ringChar K ∧ n < ringChar K))
    (α : Dual K (Fin 2 → K)) (hα : α ≠ 0) :
    leftOrthogonal (apolarPairing K n) (homogMulIdealSubmodule K (Fin 2) α m n) =
      homogMulIdealSubmodule K (Fin 2) α (n - m + 1) n := by
  have hle : homogMulIdealSubmodule K (Fin 2) α (n - m + 1) n ≤
      leftOrthogonal (apolarPairing K n) (homogMulIdealSubmodule K (Fin 2) α m n) := by
    intro f hf
    rw [mem_leftOrthogonal_iff]
    intro g hg
    obtain ⟨q, hq⟩ := (mem_homogMulIdealSubmodule_iff α (by omega : n - m + 1 ≤ n) f).mp hf
    have hdvd_g : linearPoly α ^ m ∣ (g : MvPolynomial (Fin 2) K) :=
      (mem_homogMulIdealSubmodule_iff α hmn g).mp hg
    obtain ⟨h, hh_mem, hg_eq⟩ := (dvd_homog_iff_exists_homog_mul
      (by simpa using (isHomogeneous_linearPoly α).pow m)
      ((MvPolynomial.mem_homogeneousSubmodule n _).mp g.2) hmn).mp hdvd_g
    let hSub : homogeneousSubmodule (Fin 2) K (n - m) := ⟨h, hh_mem⟩
    have hg_sub : g = ⟨linearPoly α ^ m * hSub.1,
        (MvPolynomial.mem_homogeneousSubmodule n _).mpr (by
          simpa [show m + (n - m) = n by omega] using
            ((isHomogeneous_linearPoly α).pow m).mul
              ((MvPolynomial.mem_homogeneousSubmodule (n - m) _).mp hh_mem))⟩ :=
      Subtype.ext hg_eq
    rw [hg_sub, apolarPairing_mul_pow hmn α f hSub]
    have hderiv0 : ((apolarDeriv (K := K) α).toLinearMap ^ m) f.1 = 0 := by
      rw [hq, apolarDeriv_pow_mul_self_pow]
      set r := ((apolarDeriv (K := K) α).toLinearMap ^ m) q
      by_contra hne
      have hr_ne : r ≠ 0 := right_ne_zero_of_mul hne
      have hhom_lhs : (linearPoly α ^ (n - m + 1) * r).IsHomogeneous (n - m) := by
        rw [← apolarDeriv_pow_mul_self_pow, ← hq]
        exact apolarDeriv_pow_isHomogeneous
          ((MvPolynomial.mem_homogeneousSubmodule n _).mp f.2) m
      have hdeg1 : (linearPoly α ^ (n - m + 1) * r).totalDegree = n - m :=
        hhom_lhs.totalDegree hne
      have hpow_ne : linearPoly α ^ (n - m + 1) ≠ 0 :=
        pow_ne_zero _ (mt linearPoly_eq_zero_iff.mp hα)
      have hhom_pow : (linearPoly α ^ (n - m + 1)).IsHomogeneous (n - m + 1) := by
        simpa using (isHomogeneous_linearPoly α).pow (n - m + 1)
      have hdeg_pow : (linearPoly α ^ (n - m + 1)).totalDegree = n - m + 1 :=
        hhom_pow.totalDegree hpow_ne
      have hdeg2 : (linearPoly α ^ (n - m + 1) * r).totalDegree =
          (n - m + 1) + r.totalDegree := by
        rw [MvPolynomial.totalDegree_mul_of_isDomain hpow_ne hr_ne, hdeg_pow]
      omega
    have hzero_sub : (⟨((apolarDeriv (K := K) α).toLinearMap ^ m) f.1,
        (MvPolynomial.mem_homogeneousSubmodule (n - m) _).mpr
          (apolarDeriv_pow_isHomogeneous
            ((MvPolynomial.mem_homogeneousSubmodule n _).mp f.2) m)⟩ :
        homogeneousSubmodule (Fin 2) K (n - m)) = 0 := Subtype.ext hderiv0
    rw [hzero_sub, map_zero, LinearMap.zero_apply]
  have hfin1 : Module.finrank K
      (leftOrthogonal (apolarPairing K n) (homogMulIdealSubmodule K (Fin 2) α m n)) = m := by
    rw [← (perpendicularComplementEquiv (nondegenerate_apolarPairing K n hp)
        (homogMulIdealSubmodule K (Fin 2) α m n)).finrank_eq,
      Subspace.dual_finrank_eq,
      finrank_quot_homogMulIdealSubmodule K 2 (by omega) hα hmn]
    have h21 : (2 - 1 : ℕ) = 1 := rfl
    rw [h21]
    simp only [Nat.choose_one_right]
    omega
  have hfin2 : Module.finrank K (homogMulIdealSubmodule K (Fin 2) α (n - m + 1) n) = m := by
    have hadd := Submodule.finrank_quotient_add_finrank
      (homogMulIdealSubmodule K (Fin 2) α (n - m + 1) n)
    rw [finrank_homogeneousSubmodule K 2 n (by omega),
      finrank_quot_homogMulIdealSubmodule K 2 (by omega) hα (by omega : n - m + 1 ≤ n)] at hadd
    have h21 : (2 - 1 : ℕ) = 1 := rfl
    rw [h21] at hadd
    simp only [Nat.choose_one_right] at hadd
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin1, hfin2])).symm

end Papers.arxiv_2610_36547
