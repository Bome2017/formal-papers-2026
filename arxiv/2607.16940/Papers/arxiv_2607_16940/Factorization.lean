module

/- Source paper attribution (adapted work):
   Adapted from: Karl Dilcher, Seon-Hong Kim, Kenneth B. Stolarsky,
   "Properties of two Chebyshev-like polynomial sequences", arXiv:2607.16940v1,
   https://arxiv.org/abs/2607.16940v1. Copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_16940.Chebyshev
public import Papers.arxiv_2607_16940.Companion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factorization Results for Even and Odd Parts of `p_n(z)` and `q_n(z)`

Formalization of Section 7 of Karl Dilcher, Seon-Hong Kim, and Kenneth B. Stolarsky,
*"Properties of two Chebyshev-like polynomial sequences"* (`arXiv:2607.16940v1`), studying the even
and odd coefficient parts `p_n^e(z)`, `p_n^o(z)`, `q_n^e(z)`, `q_n^o(z)` of the Chebyshev-like
polynomials `p_n(z)` and `q_n(z)`. We establish the linear relation `q_{n+1}^o(z) = 2 z p_n^e(z)`,
the homogenized and square-root Chebyshev `T_{n+1}`–`U_n` factorizations of `p_n^e(z)`, the
canonical factorization `p_n^e(z) = r_n(z) s_n(z)` into even integer polynomials of prescribed
degrees, concrete small-`n` factorizations, and rational irreducibility vs. splitting witnesses.

## Main declarations

* Even and odd parts (Section 7):
  `Papers.arxiv_2607_16940.pPolyEven`, `Papers.arxiv_2607_16940.pPolyEven_def`,
  `Papers.arxiv_2607_16940.coeff_pPolyEven`, `Papers.arxiv_2607_16940.pPolyOdd`,
  `Papers.arxiv_2607_16940.pPolyOdd_def`, `Papers.arxiv_2607_16940.coeff_pPolyOdd`,
  `Papers.arxiv_2607_16940.qPolyEven`, `Papers.arxiv_2607_16940.qPolyEven_def`,
  `Papers.arxiv_2607_16940.coeff_qPolyEven`, `Papers.arxiv_2607_16940.qPolyOdd`,
  `Papers.arxiv_2607_16940.qPolyOdd_def`, `Papers.arxiv_2607_16940.coeff_qPolyOdd`,
  `Papers.arxiv_2607_16940.pPolyEven_zero`, `Papers.arxiv_2607_16940.pPolyOdd_zero`,
  `Papers.arxiv_2607_16940.qPolyEven_zero`, `Papers.arxiv_2607_16940.qPolyOdd_zero`,
  `Papers.arxiv_2607_16940.pPolyEven_map`, `Papers.arxiv_2607_16940.pPolyOdd_map`,
  `Papers.arxiv_2607_16940.qPolyEven_map`, `Papers.arxiv_2607_16940.qPolyOdd_map`,
  `Papers.arxiv_2607_16940.isEven_pPolyEven`, `Papers.arxiv_2607_16940.isOdd_pPolyOdd`,
  `Papers.arxiv_2607_16940.isEven_qPolyEven`, `Papers.arxiv_2607_16940.isOdd_qPolyOdd`,
  `Papers.arxiv_2607_16940.pPolyEven_add_pPolyOdd`,
  `Papers.arxiv_2607_16940.qPolyEven_add_qPolyOdd`,
  `Papers.arxiv_2607_16940.two_mul_pPolyEven`, `Papers.arxiv_2607_16940.two_mul_pPolyOdd`,
  `Papers.arxiv_2607_16940.two_mul_qPolyEven`, `Papers.arxiv_2607_16940.two_mul_qPolyOdd`,
  `Papers.arxiv_2607_16940.pPolyEven_eq_half_mul`,
  `Papers.arxiv_2607_16940.pPolyOdd_eq_half_mul`,
  `Papers.arxiv_2607_16940.qPolyEven_eq_half_mul`,
  `Papers.arxiv_2607_16940.qPolyOdd_eq_half_mul`, `Papers.arxiv_2607_16940.eval_pPolyEven`,
  `Papers.arxiv_2607_16940.eval_pPolyOdd`, `Papers.arxiv_2607_16940.eval_qPolyEven`,
  `Papers.arxiv_2607_16940.eval_qPolyOdd`, `Papers.arxiv_2607_16940.natDegree_pPolyEven_le`,
  `Papers.arxiv_2607_16940.natDegree_pPolyEven`, `Papers.arxiv_2607_16940.natDegree_qPolyEven_le`,
  `Papers.arxiv_2607_16940.natDegree_qPolyEven`.
* Odd-part companion relation (Lemma 7.1, equation (7.1)):
  `Papers.arxiv_2607_16940.qPolyOdd_succ_eq`, `Papers.arxiv_2607_16940.eval_qPolyOdd_succ`,
  `Papers.arxiv_2607_16940.natDegree_qPolyOdd_succ`.
* Chebyshev factorization of `p_n^e(z)` (Proposition 7.2, equation (7.2)):
  `Papers.arxiv_2607_16940.evenRecipLift_U_two_mul_add_one`,
  `Papers.arxiv_2607_16940.four_mul_pPolyEven_eq_evenRecipLift_U`,
  `Papers.arxiv_2607_16940.two_mul_pPolyEven_eq_evenRecipLift_mul`,
  `Papers.arxiv_2607_16940.eval_pPolyEven_eq_eval_U_of_sq_eq`,
  `Papers.arxiv_2607_16940.eval_pPolyEven_of_sq_eq`,
  `Papers.arxiv_2607_16940.eval_pPolyEven_complex`,
  `Papers.arxiv_2607_16940.eval_pPolyEven_real`,
  `Papers.arxiv_2607_16940.eval_pPolyEven_real_rpow`,
  `Papers.arxiv_2607_16940.eval_pPolyEven_sqrt_sharpness_at_pm_one`.
* Canonical integer factorization into even polynomials (Corollary 7.3):
  `Papers.arxiv_2607_16940.pPolyEvenFactorLeft`,
  `Papers.arxiv_2607_16940.pPolyEvenFactorLeft_def`,
  `Papers.arxiv_2607_16940.pPolyEvenFactorRight`,
  `Papers.arxiv_2607_16940.pPolyEvenFactorRight_def`,
  `Papers.arxiv_2607_16940.pPolyEvenFactorLeft_of_even`,
  `Papers.arxiv_2607_16940.pPolyEvenFactorLeft_of_odd`,
  `Papers.arxiv_2607_16940.pPolyEvenFactorRight_of_even`,
  `Papers.arxiv_2607_16940.pPolyEvenFactorRight_of_odd`,
  `Papers.arxiv_2607_16940.two_mul_pPolyEvenFactorRight_of_odd`,
  `Papers.arxiv_2607_16940.pPolyEvenFactorLeft_map`,
  `Papers.arxiv_2607_16940.pPolyEvenFactorRight_map`,
  `Papers.arxiv_2607_16940.isEven_pPolyEvenFactorLeft`,
  `Papers.arxiv_2607_16940.isEven_pPolyEvenFactorRight`,
  `Papers.arxiv_2607_16940.pPolyEven_eq_factorLeft_mul_factorRight`,
  `Papers.arxiv_2607_16940.qPolyOdd_succ_eq_factorLeft_mul_factorRight`,
  `Papers.arxiv_2607_16940.natDegree_pPolyEvenFactorLeft`,
  `Papers.arxiv_2607_16940.natDegree_pPolyEvenFactorRight`,
  `Papers.arxiv_2607_16940.natDegree_pPolyEvenFactorLeft_of_even`,
  `Papers.arxiv_2607_16940.natDegree_pPolyEvenFactorRight_of_even`,
  `Papers.arxiv_2607_16940.natDegree_pPolyEvenFactorLeft_of_odd`,
  `Papers.arxiv_2607_16940.natDegree_pPolyEvenFactorRight_of_odd`,
  `Papers.arxiv_2607_16940.pPolyEven_int_factorization_spec`,
  `Papers.arxiv_2607_16940.exists_even_int_factors_pPolyEven`,
  `Papers.arxiv_2607_16940.two_le_natDegree_pPolyEvenFactors`,
  `Papers.arxiv_2607_16940.natDegree_pPolyEvenFactorRight_one`.
* Concrete factorizations and rational irreducibility/splitting witnesses (`n = 1, 2, 3, 4, 5`):
  `Papers.arxiv_2607_16940.pPolyEven_one` through `Papers.arxiv_2607_16940.pPolyEven_four`,
  `Papers.arxiv_2607_16940.pPolyOdd_one`, `Papers.arxiv_2607_16940.pPolyOdd_two`,
  `Papers.arxiv_2607_16940.qPolyOdd_one` through `Papers.arxiv_2607_16940.qPolyOdd_three`,
  `Papers.arxiv_2607_16940.pPolyEvenFactorLeft_one` through
  `Papers.arxiv_2607_16940.pPolyEvenFactorLeft_five`,
  `Papers.arxiv_2607_16940.pPolyEvenFactorRight_one` through
  `Papers.arxiv_2607_16940.pPolyEvenFactorRight_four`,
  `Papers.arxiv_2607_16940.irreducible_pPolyEvenFactorLeft_two_rat`,
  `Papers.arxiv_2607_16940.irreducible_pPolyEvenFactorRight_two_rat`,
  `Papers.arxiv_2607_16940.not_irreducible_pPolyEvenFactorLeft_five_rat`.

## Source correspondence

* `chebyshev-like8.tex` (Section 7):
  * Definitions of `p_n^e(z)`, `p_n^o(z)`, `q_n^e(z)`, `q_n^o(z)`.
  * Lemma 7.1 (equation (7.1)).
  * Proposition 7.2 (equation (7.2)).
  * Corollary 7.3 and closing irreducibility/splitting remarks.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2607_16940

open Polynomial

/-! ### Private Algebraic and Analytic Helpers -/
section Helpers

private lemma evenPart_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (p : R[X]) :
    p.evenPart.map f = (p.map f).evenPart := by
  ext k
  rw [coeff_map, coeff_evenPart, coeff_evenPart, coeff_map]
  split_ifs <;> simp

private lemma oddPart_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (p : R[X]) :
    p.oddPart.map f = (p.map f).oddPart := by
  ext k
  rw [coeff_map, coeff_oddPart, coeff_oddPart, coeff_map]
  split_ifs <;> simp

private lemma natDegree_evenPart_le {R : Type*} [Semiring R] (p : R[X]) :
    p.evenPart.natDegree ≤ p.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_evenPart]
  split_ifs with h
  · exact coeff_eq_zero_of_natDegree_lt hk
  · rfl

private lemma one_sub_sq_ne_zero {K : Type*} [Field K] {z : K} (hz1 : z ≠ 1) (hzn1 : z ≠ -1) :
    1 - z ^ 2 ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp (by linear_combination h : (1 - z) * (1 + z) = 0) with h1 | h2
  · exact hz1 (sub_eq_zero.mp h1).symm
  · exact hzn1 (eq_neg_iff_add_eq_zero.mpr (by linear_combination h2))

private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  rw [Complex.sqrt]
  exact Complex.cpow_ofNat_inv_pow z 2

private lemma complex_sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro h0
  have hsq := congrArg (· ^ 2) h0
  rw [complex_sqrt_sq, zero_pow two_ne_zero] at hsq
  exact hz hsq

private lemma eq_zero_of_eval_inv_succ_two {P : ℝ[X]}
    (h : ∀ k : ℕ, P.eval (((k + 2 : ℕ) : ℝ)⁻¹) = 0) : P = 0 := by
  by_contra hP
  let f : ℕ → ℝ := fun k ↦ (((k + 2 : ℕ) : ℝ)⁻¹)
  have hf : Function.Injective f := by
    intro a b hab
    have heq : ((a + 2 : ℕ) : ℝ) = ((b + 2 : ℕ) : ℝ) := inv_injective hab
    exact_mod_cast Nat.add_right_cancel (Nat.cast_injective heq)
  let S : Finset ℝ := (Finset.range (P.natDegree + 1)).image f
  have hcard : S.card = P.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_range]
  have hsub : S.val ≤ P.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    exact (Polynomial.mem_roots hP).mpr (h k)
  have hle : S.card ≤ P.natDegree :=
    (Multiset.card_le_card hsub).trans (Polynomial.card_roots' P)
  omega

private lemma real_sqrt_pow_eq_rpow {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    Real.sqrt x ^ m = x ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_eq_div]

end Helpers

/-! ### Even and Odd Parts `p_n^e`, `p_n^o`, `q_n^e`, `q_n^o` -/
section EvenAndOddParts

/-- The even-degree part `p_n^e(z)` of `p_n(z)` over a commutative ring `R`, defined
characteristic-freely via `Polynomial.evenPart` and equal to `(p_n(z) + p_n(-z)) / 2` whenever `2`
is invertible. -/
noncomputable def pPolyEven (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  (pPoly R n).evenPart

/-- Definitional expansion of `Papers.arxiv_2607_16940.pPolyEven`. -/
theorem pPolyEven_def (R : Type*) [CommRing R] (n : ℕ) :
    pPolyEven R n = (pPoly R n).evenPart := rfl

/-- The odd-degree part `p_n^o(z)` of `p_n(z)` over a commutative ring `R`, defined
characteristic-freely via `Polynomial.oddPart` and equal to `(p_n(z) - p_n(-z)) / 2` whenever `2`
is invertible. -/
noncomputable def pPolyOdd (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  (pPoly R n).oddPart

/-- Definitional expansion of `Papers.arxiv_2607_16940.pPolyOdd`. -/
theorem pPolyOdd_def (R : Type*) [CommRing R] (n : ℕ) :
    pPolyOdd R n = (pPoly R n).oddPart := rfl

/-- The even-degree part `q_n^e(z)` of `q_n(z)` over a commutative ring `R`, defined
characteristic-freely via `Polynomial.evenPart` and equal to `(q_n(z) + q_n(-z)) / 2` whenever `2`
is invertible. -/
noncomputable def qPolyEven (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  (qPoly R n).evenPart

/-- Definitional expansion of `Papers.arxiv_2607_16940.qPolyEven`. -/
theorem qPolyEven_def (R : Type*) [CommRing R] (n : ℕ) :
    qPolyEven R n = (qPoly R n).evenPart := rfl

/-- The odd-degree part `q_n^o(z)` of `q_n(z)` over a commutative ring `R`, defined
characteristic-freely via `Polynomial.oddPart` and equal to `(q_n(z) - q_n(-z)) / 2` whenever `2`
is invertible. -/
noncomputable def qPolyOdd (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  (qPoly R n).oddPart

/-- Definitional expansion of `Papers.arxiv_2607_16940.qPolyOdd`. -/
theorem qPolyOdd_def (R : Type*) [CommRing R] (n : ℕ) :
    qPolyOdd R n = (qPoly R n).oddPart := rfl

@[simp, grind =]
theorem coeff_pPolyEven (R : Type*) [CommRing R] (n k : ℕ) :
    (pPolyEven R n).coeff k = if Even k then (pPoly R n).coeff k else 0 := by
  rw [pPolyEven_def, coeff_evenPart]

@[simp, grind =]
theorem coeff_pPolyOdd (R : Type*) [CommRing R] (n k : ℕ) :
    (pPolyOdd R n).coeff k = if Odd k then (pPoly R n).coeff k else 0 := by
  rw [pPolyOdd_def, coeff_oddPart]

@[simp, grind =]
theorem coeff_qPolyEven (R : Type*) [CommRing R] (n k : ℕ) :
    (qPolyEven R n).coeff k = if Even k then (qPoly R n).coeff k else 0 := by
  rw [qPolyEven_def, coeff_evenPart]

@[simp, grind =]
theorem coeff_qPolyOdd (R : Type*) [CommRing R] (n k : ℕ) :
    (qPolyOdd R n).coeff k = if Odd k then (qPoly R n).coeff k else 0 := by
  rw [qPolyOdd_def, coeff_oddPart]

@[simp, grind =]
theorem pPolyEven_zero (R : Type*) [CommRing R] : pPolyEven R 0 = 1 := by
  rw [pPolyEven_def, pPoly_zero, isEven_one.evenPart_eq]

@[simp, grind =]
theorem pPolyOdd_zero (R : Type*) [CommRing R] : pPolyOdd R 0 = 0 := by
  rw [pPolyOdd_def, pPoly_zero, isEven_one.oddPart_eq_zero]

@[simp, grind =]
theorem qPolyEven_zero (R : Type*) [CommRing R] : qPolyEven R 0 = 1 := by
  rw [qPolyEven_def, qPoly_zero, isEven_one.evenPart_eq]

@[simp, grind =]
theorem qPolyOdd_zero (R : Type*) [CommRing R] : qPolyOdd R 0 = 0 := by
  rw [qPolyOdd_def, qPoly_zero, isEven_one.oddPart_eq_zero]

/-- `pPolyEven` commutes with coefficient mapping along any commutative ring homomorphism. -/
theorem pPolyEven_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (pPolyEven R n).map f = pPolyEven S n := by
  rw [pPolyEven_def, pPolyEven_def, evenPart_map, pPoly_map]

/-- `pPolyOdd` commutes with coefficient mapping along any commutative ring homomorphism. -/
theorem pPolyOdd_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (pPolyOdd R n).map f = pPolyOdd S n := by
  rw [pPolyOdd_def, pPolyOdd_def, oddPart_map, pPoly_map]

/-- `qPolyEven` commutes with coefficient mapping along any commutative ring homomorphism. -/
theorem qPolyEven_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (qPolyEven R n).map f = qPolyEven S n := by
  rw [qPolyEven_def, qPolyEven_def, evenPart_map, qPoly_map]

/-- `qPolyOdd` commutes with coefficient mapping along any commutative ring homomorphism. -/
theorem qPolyOdd_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (qPolyOdd R n).map f = qPolyOdd S n := by
  rw [qPolyOdd_def, qPolyOdd_def, oddPart_map, qPoly_map]

/-- `pPolyEven R n` is an even polynomial over any commutative ring `R`. -/
theorem isEven_pPolyEven (R : Type*) [CommRing R] (n : ℕ) : (pPolyEven R n).IsEven := by
  rw [pPolyEven_def]
  exact isEven_evenPart (pPoly R n)

/-- `pPolyOdd R n` is an odd polynomial over any commutative ring `R`. -/
theorem isOdd_pPolyOdd (R : Type*) [CommRing R] (n : ℕ) : (pPolyOdd R n).IsOdd := by
  rw [pPolyOdd_def]
  exact isOdd_oddPart (pPoly R n)

/-- `qPolyEven R n` is an even polynomial over any commutative ring `R`. -/
theorem isEven_qPolyEven (R : Type*) [CommRing R] (n : ℕ) : (qPolyEven R n).IsEven := by
  rw [qPolyEven_def]
  exact isEven_evenPart (qPoly R n)

/-- `qPolyOdd R n` is an odd polynomial over any commutative ring `R`. -/
theorem isOdd_qPolyOdd (R : Type*) [CommRing R] (n : ℕ) : (qPolyOdd R n).IsOdd := by
  rw [qPolyOdd_def]
  exact isOdd_oddPart (qPoly R n)

/-- Additive parity decomposition `p_n^e(z) + p_n^o(z) = p_n(z)` over any commutative ring `R`. -/
theorem pPolyEven_add_pPolyOdd (R : Type*) [CommRing R] (n : ℕ) :
    pPolyEven R n + pPolyOdd R n = pPoly R n := by
  rw [pPolyEven_def, pPolyOdd_def, evenPart_add_oddPart]

/-- Additive parity decomposition `q_n^e(z) + q_n^o(z) = q_n(z)` over any commutative ring `R`. -/
theorem qPolyEven_add_qPolyOdd (R : Type*) [CommRing R] (n : ℕ) :
    qPolyEven R n + qPolyOdd R n = qPoly R n := by
  rw [qPolyEven_def, qPolyOdd_def, evenPart_add_oddPart]

/-- Division-free symmetrization identity `2 p_n^e(X) = p_n(X) + p_n(-X)` over any commutative
ring `R`. -/
theorem two_mul_pPolyEven (R : Type*) [CommRing R] (n : ℕ) :
    2 * pPolyEven R n = pPoly R n + (pPoly R n).comp (-X) := by
  rw [pPolyEven_def, two_mul, ← two_nsmul, Polynomial.two_nsmul_evenPart]

/-- Division-free antisymmetrization identity `2 p_n^o(X) = p_n(X) - p_n(-X)` over any commutative
ring `R`. -/
theorem two_mul_pPolyOdd (R : Type*) [CommRing R] (n : ℕ) :
    2 * pPolyOdd R n = pPoly R n - (pPoly R n).comp (-X) := by
  rw [pPolyOdd_def, two_mul, ← two_nsmul, Polynomial.two_nsmul_oddPart]

/-- Division-free symmetrization identity `2 q_n^e(X) = q_n(X) + q_n(-X)` over any commutative
ring `R`. -/
theorem two_mul_qPolyEven (R : Type*) [CommRing R] (n : ℕ) :
    2 * qPolyEven R n = qPoly R n + (qPoly R n).comp (-X) := by
  rw [qPolyEven_def, two_mul, ← two_nsmul, Polynomial.two_nsmul_evenPart]

/-- Division-free antisymmetrization identity `2 q_n^o(X) = q_n(X) - q_n(-X)` over any commutative
ring `R`. -/
theorem two_mul_qPolyOdd (R : Type*) [CommRing R] (n : ℕ) :
    2 * qPolyOdd R n = qPoly R n - (qPoly R n).comp (-X) := by
  rw [qPolyOdd_def, two_mul, ← two_nsmul, Polynomial.two_nsmul_oddPart]

/-- Field polynomial formula `p_n^e(X) = 2⁻¹ (p_n(X) + p_n(-X))` when `2 ≠ 0` in `K`. -/
theorem pPolyEven_eq_half_mul {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    pPolyEven K n = Polynomial.C (2 : K)⁻¹ * (pPoly K n + (pPoly K n).comp (-X)) := by
  rw [← two_mul_pPolyEven, ← mul_assoc, ← C_ofNat, ← C_mul,
    inv_mul_cancel₀ (NeZero.ne (2 : K)), C_1, one_mul]

/-- Field polynomial formula `p_n^o(X) = 2⁻¹ (p_n(X) - p_n(-X))` when `2 ≠ 0` in `K`. -/
theorem pPolyOdd_eq_half_mul {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    pPolyOdd K n = Polynomial.C (2 : K)⁻¹ * (pPoly K n - (pPoly K n).comp (-X)) := by
  rw [← two_mul_pPolyOdd, ← mul_assoc, ← C_ofNat, ← C_mul,
    inv_mul_cancel₀ (NeZero.ne (2 : K)), C_1, one_mul]

/-- Field polynomial formula `q_n^e(X) = 2⁻¹ (q_n(X) + q_n(-X))` when `2 ≠ 0` in `K`. -/
theorem qPolyEven_eq_half_mul {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    qPolyEven K n = Polynomial.C (2 : K)⁻¹ * (qPoly K n + (qPoly K n).comp (-X)) := by
  rw [← two_mul_qPolyEven, ← mul_assoc, ← C_ofNat, ← C_mul,
    inv_mul_cancel₀ (NeZero.ne (2 : K)), C_1, one_mul]

/-- Field polynomial formula `q_n^o(X) = 2⁻¹ (q_n(X) - q_n(-X))` when `2 ≠ 0` in `K`. -/
theorem qPolyOdd_eq_half_mul {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) :
    qPolyOdd K n = Polynomial.C (2 : K)⁻¹ * (qPoly K n - (qPoly K n).comp (-X)) := by
  rw [← two_mul_qPolyOdd, ← mul_assoc, ← C_ofNat, ← C_mul,
    inv_mul_cancel₀ (NeZero.ne (2 : K)), C_1, one_mul]

/-- Evaluation formula `p_n^e(z) = (p_n(z) + p_n(-z)) / 2` over any field `K` with `2 ≠ 0`. -/
theorem eval_pPolyEven {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) (z : K) :
    (pPolyEven K n).eval z = ((pPoly K n).eval z + (pPoly K n).eval (-z)) / 2 := by
  rw [pPolyEven_eq_half_mul, eval_mul, eval_C, eval_add, eval_comp, eval_neg, eval_X,
    inv_mul_eq_div]

/-- Evaluation formula `p_n^o(z) = (p_n(z) - p_n(-z)) / 2` over any field `K` with `2 ≠ 0`. -/
theorem eval_pPolyOdd {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) (z : K) :
    (pPolyOdd K n).eval z = ((pPoly K n).eval z - (pPoly K n).eval (-z)) / 2 := by
  rw [pPolyOdd_eq_half_mul, eval_mul, eval_C, eval_sub, eval_comp, eval_neg, eval_X,
    inv_mul_eq_div]

/-- Evaluation formula `q_n^e(z) = (q_n(z) + q_n(-z)) / 2` over any field `K` with `2 ≠ 0`. -/
theorem eval_qPolyEven {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) (z : K) :
    (qPolyEven K n).eval z = ((qPoly K n).eval z + (qPoly K n).eval (-z)) / 2 := by
  rw [qPolyEven_eq_half_mul, eval_mul, eval_C, eval_add, eval_comp, eval_neg, eval_X,
    inv_mul_eq_div]

/-- Evaluation formula `q_n^o(z) = (q_n(z) - q_n(-z)) / 2` over any field `K` with `2 ≠ 0`. -/
theorem eval_qPolyOdd {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) (z : K) :
    (qPolyOdd K n).eval z = ((qPoly K n).eval z - (qPoly K n).eval (-z)) / 2 := by
  rw [qPolyOdd_eq_half_mul, eval_mul, eval_C, eval_sub, eval_comp, eval_neg, eval_X,
    inv_mul_eq_div]

/-- Degree upper bound `(pPolyEven R n).natDegree ≤ 2 * n` over any commutative ring `R`. -/
theorem natDegree_pPolyEven_le (R : Type*) [CommRing R] (n : ℕ) :
    (pPolyEven R n).natDegree ≤ 2 * n := by
  rw [pPolyEven_def]
  exact (natDegree_evenPart_le _).trans (natDegree_pPoly_le R n)

/-- Exact degree `(pPolyEven R n).natDegree = 2 * n` over any characteristic-zero commutative
ring `R`. -/
theorem natDegree_pPolyEven (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    (pPolyEven R n).natDegree = 2 * n := by
  refine le_antisymm (natDegree_pPolyEven_le R n) (le_natDegree_of_ne_zero ?_)
  rw [coeff_pPolyEven, ite_eq_left (even_two_mul n), coeff_two_mul_pPoly]
  exact Nat.cast_ne_zero.mpr (Nat.div_pos (by nlinarith) (by decide)).ne'

/-- Degree upper bound `(qPolyEven R n).natDegree ≤ 2 * n` over any commutative ring `R`. -/
theorem natDegree_qPolyEven_le (R : Type*) [CommRing R] (n : ℕ) :
    (qPolyEven R n).natDegree ≤ 2 * n := by
  rw [qPolyEven_def]
  exact (natDegree_evenPart_le _).trans (natDegree_qPoly_le R n)

/-- Exact degree `(qPolyEven R n).natDegree = 2 * n` over any characteristic-zero commutative
ring `R`. -/
theorem natDegree_qPolyEven (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    (qPolyEven R n).natDegree = 2 * n := by
  refine le_antisymm (natDegree_qPolyEven_le R n) (le_natDegree_of_ne_zero ?_)
  rw [coeff_qPolyEven, ite_eq_left (even_two_mul n), coeff_two_mul_qPoly, ← Nat.cast_add_one]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)

end EvenAndOddParts

/-! ### Relation `q_{n+1}^o(z) = 2 z p_n^e(z)` -/
section OddCompanionRelation

/-- Polynomial identity `q_{n+1}^o(X) = 2 X p_n^e(X)` valid for all `n : ℕ` over any commutative
ring `R`. -/
theorem qPolyOdd_succ_eq (R : Type*) [CommRing R] (n : ℕ) :
    qPolyOdd R (n + 1) = 2 * X * pPolyEven R n := by
  have hint : qPolyOdd ℤ (n + 1) = 2 * X * pPolyEven ℤ n := by
    have hq := qPoly_succ_add_two_mul_X_mul_pPoly ℤ n
    have hq_neg := congrArg (fun p : ℤ[X] ↦ p.comp (-X)) hq
    simp only [add_comp, mul_comp, ofNat_comp, X_comp, C_comp, pow_comp, one_comp] at hq_neg
    have hp := four_mul_X_mul_pPoly_add_comp_neg ℤ n
    have hqo := two_mul_qPolyOdd ℤ (n + 1)
    have hpe := two_mul_pPolyEven ℤ n
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, show (X + 1 : ℤ[X]) = 1 + X by rw [add_comm]] at hq
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, show (-X + 1 : ℤ[X]) = 1 - X by ring] at hq_neg
    have hmul : (2 : ℤ[X]) * qPolyOdd ℤ (n + 1) = (2 : ℤ[X]) * (2 * X * pPolyEven ℤ n) := by
      linear_combination hqo + hq - hq_neg - hp - 2 * X * hpe
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0) hmul
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hint
  simpa [qPolyOdd_map, pPolyEven_map] using hmap

/-- Pointwise evaluation identity `q_{n+1}^o(z) = 2 z p_n^e(z)` valid for all `n : ℕ` and `z : R`
over any commutative ring `R`. -/
theorem eval_qPolyOdd_succ (R : Type*) [CommRing R] (n : ℕ) (z : R) :
    (qPolyOdd R (n + 1)).eval z = 2 * z * (pPolyEven R n).eval z := by
  rw [qPolyOdd_succ_eq, eval_mul, eval_mul, eval_ofNat, eval_X]

/-- Exact degree `(qPolyOdd R (n + 1)).natDegree = 2 * n + 1` over any characteristic-zero
commutative ring `R`. -/
theorem natDegree_qPolyOdd_succ (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    (qPolyOdd R (n + 1)).natDegree = 2 * n + 1 := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · rw [qPolyOdd_succ_eq, mul_assoc, ← C_ofNat]
    have hmul_le : (X * pPolyEven R n).natDegree ≤ 1 + 2 * n :=
      natDegree_mul_le.trans (Nat.add_le_add natDegree_X_le (natDegree_pPolyEven_le R n))
    exact (natDegree_C_mul_le _ _).trans (hmul_le.trans (by omega))
  · rw [qPolyOdd_succ_eq, mul_assoc, coeff_ofNat_mul, coeff_X_mul, coeff_pPolyEven,
      ite_eq_left (even_two_mul n), coeff_two_mul_pPoly]
    have hmul : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd
    have hcast : (2 : R) * (((n + 1) * (n + 2) / 2 : ℕ) : R) = (((n + 1) * (n + 2) : ℕ) : R) := by
      exact_mod_cast hmul
    rw [hcast]
    exact Nat.cast_ne_zero.mpr (by positivity)

end OddCompanionRelation

/-! ### Chebyshev Homogenization and Square-Root Factorizations of `p_n^e(z)` -/
section ChebyshevFactorization

/-- Homogenized odd-index Chebyshev doubling formula over any commutative ring `R`:
`evenRecipLift (2n + 1) (U R (2n + 1)) =
  2 * evenRecipLift (n + 1) (T R (n + 1)) * evenRecipLift n (U R n)`. -/
theorem evenRecipLift_U_two_mul_add_one (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.evenRecipLift (2 * n + 1) (Polynomial.Chebyshev.U R (2 * n + 1)) =
      2 * Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T R (n + 1)) *
        Polynomial.evenRecipLift n (Polynomial.Chebyshev.U R n) := by
  have hreal :
      Polynomial.evenRecipLift (2 * n + 1) (Polynomial.Chebyshev.U ℝ (2 * n + 1)) =
        2 * Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T ℝ (n + 1)) *
          Polynomial.evenRecipLift n (Polynomial.Chebyshev.U ℝ n) := by
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_inv_succ_two fun k ↦ ?_
    set z : ℝ := (((k + 2 : ℕ) : ℝ)⁻¹)
    have hz_pos : 0 < z := by positivity
    have hz_lt : z < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < k + 2))
    have h1z : 0 < 1 - z ^ 2 := by nlinarith
    set s : ℝ := Real.sqrt (1 - z ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1z
    have hs_sq : s ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1z.le
    have hU2n1 := Polynomial.Chebyshev.pow_mul_eval_inv_U_eq_eval_evenRecipLift (K := ℝ)
      (2 * n + 1) hs_pos.ne' hs_sq
    have hTn1 := Polynomial.Chebyshev.pow_mul_eval_inv_T_eq_eval_evenRecipLift (K := ℝ)
      (n + 1) hs_pos.ne' hs_sq
    have hUn := Polynomial.Chebyshev.pow_mul_eval_inv_U_eq_eval_evenRecipLift (K := ℝ)
      n hs_pos.ne' hs_sq
    push_cast at hU2n1 hTn1 hUn
    have hdoub := Polynomial.Chebyshev.U_two_mul_add_one ℝ (n : ℤ)
    simp only [eval_sub, eval_mul, eval_ofNat]
    rw [← hU2n1, ← hTn1, ← hUn, hdoub, eval_mul, eval_mul, eval_ofNat,
      show 2 * n + 1 = (n + 1) + n by omega, pow_add]
    ring
  have hint :
      Polynomial.evenRecipLift (2 * n + 1) (Polynomial.Chebyshev.U ℤ (2 * n + 1)) =
        2 * Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T ℤ (n + 1)) *
          Polynomial.evenRecipLift n (Polynomial.Chebyshev.U ℤ n) := by
    refine Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective ?_
    simpa [Polynomial.evenRecipLift_map, Polynomial.Chebyshev.map_T,
      Polynomial.Chebyshev.map_U] using hreal
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hint
  simpa [Polynomial.evenRecipLift_map, Polynomial.Chebyshev.map_T,
    Polynomial.Chebyshev.map_U] using hmap

/-- Division-free polynomial relation `4 p_n^e(X) = (n + 2) * evenRecipLift (2n + 1) (U_{2n+1})`
over any commutative ring `R`. -/
theorem four_mul_pPolyEven_eq_evenRecipLift_U (R : Type*) [CommRing R] (n : ℕ) :
    4 * pPolyEven R n =
      Polynomial.C ((n + 2 : ℕ) : R) *
        Polynomial.evenRecipLift (2 * n + 1) (Polynomial.Chebyshev.U R (2 * n + 1)) := by
  calc 4 * pPolyEven R n
      = 2 * (2 * pPolyEven R n) := by ring
    _ = 2 * (pPoly R n + (pPoly R n).comp (-X)) := by rw [two_mul_pPolyEven]
    _ = Polynomial.C ((n + 2 : ℕ) : R) *
          Polynomial.evenRecipLift (2 * n + 1) (Polynomial.Chebyshev.U R (2 * n + 1)) :=
        two_mul_pPoly_add_comp_neg_eq_evenRecipLift R n

/-- Division-free polynomial factorization over any commutative ring `R`:
`2 p_n^e(X) = (n + 2) * evenRecipLift (n + 1) (T R (n + 1)) * evenRecipLift n (U R n)`. -/
theorem two_mul_pPolyEven_eq_evenRecipLift_mul (R : Type*) [CommRing R] (n : ℕ) :
    2 * pPolyEven R n =
      Polynomial.C ((n + 2 : ℕ) : R) *
        Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T R (n + 1)) *
        Polynomial.evenRecipLift n (Polynomial.Chebyshev.U R n) := by
  have hint :
      2 * pPolyEven ℤ n =
        Polynomial.C ((n + 2 : ℕ) : ℤ) *
          Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T ℤ (n + 1)) *
          Polynomial.evenRecipLift n (Polynomial.Chebyshev.U ℤ n) := by
    have h4 := four_mul_pPolyEven_eq_evenRecipLift_U ℤ n
    rw [evenRecipLift_U_two_mul_add_one] at h4
    have hmul :
        (2 : ℤ[X]) * (2 * pPolyEven ℤ n) =
          (2 : ℤ[X]) * (Polynomial.C ((n + 2 : ℕ) : ℤ) *
            Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T ℤ (n + 1)) *
            Polynomial.evenRecipLift n (Polynomial.Chebyshev.U ℤ n)) := by
      linear_combination h4
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0) hmul
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hint
  simpa [pPolyEven_map, Polynomial.evenRecipLift_map, Polynomial.Chebyshev.map_T,
    Polynomial.Chebyshev.map_U, Polynomial.C_ofNat] using hmap

/-- Single-polynomial Chebyshev `U_{2n+1}` evaluation formula
`p_n^e(z) = ((n + 2) / 4) * s^{2n+1} * U_{2n+1}(1 / s)`
over any field `K` with `2 ≠ 0` whenever `s ≠ 0` and `s ^ 2 = 1 - z ^ 2`. -/
theorem eval_pPolyEven_eq_eval_U_of_sq_eq {K : Type*} [Field K] [NeZero (2 : K)] {z s : K}
    (hs0 : s ≠ 0) (hs : s ^ 2 = 1 - z ^ 2) (n : ℕ) :
    (pPolyEven K n).eval z =
      ((n + 2 : K) / 4) *
        (s ^ (2 * n + 1) * (Polynomial.Chebyshev.U K (2 * n + 1)).eval (1 / s)) := by
  have hpol := congrArg (Polynomial.eval z) (four_mul_pPolyEven_eq_evenRecipLift_U K n)
  have hlift := Polynomial.Chebyshev.pow_mul_eval_inv_U_eq_eval_evenRecipLift (2 * n + 1) hs0 hs
  push_cast at hlift
  simp only [eval_mul, eval_ofNat, eval_C, Nat.cast_add, Nat.cast_ofNat] at hpol
  rw [← hlift] at hpol
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero (NeZero.ne (2 : K)) (NeZero.ne (2 : K))
  apply mul_left_cancel₀ h4
  rw [hpol]
  field_simp [h4]

/-- General field Chebyshev `T_{n+1}`–`U_n` factorization
`p_n^e(z) = ((n + 2) / 2) * (s^{n+1} T_{n+1}(1 / s)) * (s^n U_n(1 / s))`
over any field `K` with `2 ≠ 0` whenever `s ≠ 0` and `s ^ 2 = 1 - z ^ 2`. -/
theorem eval_pPolyEven_of_sq_eq {K : Type*} [Field K] [NeZero (2 : K)] {z s : K}
    (hs0 : s ≠ 0) (hs : s ^ 2 = 1 - z ^ 2) (n : ℕ) :
    (pPolyEven K n).eval z =
      ((n + 2 : K) / 2) *
        (s ^ (n + 1) * (Polynomial.Chebyshev.T K (n + 1)).eval (1 / s)) *
        (s ^ n * (Polynomial.Chebyshev.U K n).eval (1 / s)) := by
  have hpol := congrArg (Polynomial.eval z) (two_mul_pPolyEven_eq_evenRecipLift_mul K n)
  have hT := Polynomial.Chebyshev.pow_mul_eval_inv_T_eq_eval_evenRecipLift (n + 1) hs0 hs
  have hU := Polynomial.Chebyshev.pow_mul_eval_inv_U_eq_eval_evenRecipLift n hs0 hs
  push_cast at hT hU
  simp only [eval_mul, eval_ofNat, eval_C, Nat.cast_add, Nat.cast_ofNat] at hpol
  rw [← hT, ← hU] at hpol
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  apply mul_left_cancel₀ h2
  rw [hpol]
  field_simp [h2]

/-- Complex square-root factorization of `p_n^e(z)` into homogenized Chebyshev `T_{n+1}` and `U_n`
factors for all `n : ℕ` and all `z : ℂ` with `z ≠ 1` and `z ≠ -1`. -/
theorem eval_pPolyEven_complex {z : ℂ} (hz1 : z ≠ 1) (hzn1 : z ≠ -1) (n : ℕ) :
    (pPolyEven ℂ n).eval z =
      ((n + 2 : ℂ) / 2) *
        (Complex.sqrt (1 - z ^ 2) ^ (n + 1) *
          (Polynomial.Chebyshev.T ℂ (n + 1)).eval (1 / Complex.sqrt (1 - z ^ 2))) *
        (Complex.sqrt (1 - z ^ 2) ^ n *
          (Polynomial.Chebyshev.U ℂ n).eval (1 / Complex.sqrt (1 - z ^ 2))) :=
  eval_pPolyEven_of_sq_eq (complex_sqrt_ne_zero (one_sub_sq_ne_zero hz1 hzn1))
    (complex_sqrt_sq (1 - z ^ 2)) n

/-- Real square-root factorization of `p_n^e(z)` into homogenized Chebyshev `T_{n+1}` and `U_n`
factors for all `n : ℕ` and all `z : ℝ` with `|z| < 1`. -/
theorem eval_pPolyEven_real {z : ℝ} (hz : |z| < 1) (n : ℕ) :
    (pPolyEven ℝ n).eval z =
      ((n + 2 : ℝ) / 2) *
        (Real.sqrt (1 - z ^ 2) ^ (n + 1) *
          (Polynomial.Chebyshev.T ℝ (n + 1)).eval (1 / Real.sqrt (1 - z ^ 2))) *
        (Real.sqrt (1 - z ^ 2) ^ n *
          (Polynomial.Chebyshev.U ℝ n).eval (1 / Real.sqrt (1 - z ^ 2))) := by
  have hpos : 0 < 1 - z ^ 2 := by
    have hsq : z ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg z]
    linarith
  exact eval_pPolyEven_of_sq_eq (Real.sqrt_pos.mpr hpos).ne' (Real.sq_sqrt hpos.le) n

/-- Real fractional-power (`Real.rpow`) factorization
`p_n^e(z) = ((n + 2) / 2) * ((1 - z^2)^{(n+1)/2} T_{n+1}(1 / √(1 - z^2))) *
  ((1 - z^2)^{n/2} U_n(1 / √(1 - z^2)))`
valid for all `n : ℕ` and all `z : ℝ` with `|z| < 1`. -/
theorem eval_pPolyEven_real_rpow {z : ℝ} (hz : |z| < 1) (n : ℕ) :
    (pPolyEven ℝ n).eval z =
      ((n + 2 : ℝ) / 2) *
        ((1 - z ^ 2) ^ (((n + 1 : ℕ) : ℝ) / 2) *
          (Polynomial.Chebyshev.T ℝ (n + 1)).eval (1 / Real.sqrt (1 - z ^ 2))) *
        ((1 - z ^ 2) ^ ((n : ℝ) / 2) *
          (Polynomial.Chebyshev.U ℝ n).eval (1 / Real.sqrt (1 - z ^ 2))) := by
  have hnonneg : 0 ≤ 1 - z ^ 2 := by
    have hsq : z ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg z]
    linarith
  rw [eval_pPolyEven_real hz n, real_sqrt_pow_eq_rpow hnonneg (n + 1),
    real_sqrt_pow_eq_rpow hnonneg n]

/-- Sharpness of `z ≠ ±1` (and `|z| < 1`) in `eval_pPolyEven_complex` and `eval_pPolyEven_real`
for every `n : ℕ`: at both `z = 1` and `z = -1`, `√(1 - z^2) = 0` annihilates the `T_{n+1}` factor
on the right-hand side whereas `p_n^e(±1) = ((n + 2) / 2) * 2^{2n} ≠ 0`. -/
theorem eval_pPolyEven_sqrt_sharpness_at_pm_one (n : ℕ) :
    (pPolyEven ℂ n).eval 1 ≠
        ((n + 2 : ℂ) / 2) *
          (Complex.sqrt (1 - (1 : ℂ) ^ 2) ^ (n + 1) *
            (Polynomial.Chebyshev.T ℂ (n + 1)).eval (1 / Complex.sqrt (1 - (1 : ℂ) ^ 2))) *
          (Complex.sqrt (1 - (1 : ℂ) ^ 2) ^ n *
            (Polynomial.Chebyshev.U ℂ n).eval (1 / Complex.sqrt (1 - (1 : ℂ) ^ 2))) ∧
      (pPolyEven ℂ n).eval (-1) ≠
        ((n + 2 : ℂ) / 2) *
          (Complex.sqrt (1 - (-1 : ℂ) ^ 2) ^ (n + 1) *
            (Polynomial.Chebyshev.T ℂ (n + 1)).eval (1 / Complex.sqrt (1 - (-1 : ℂ) ^ 2))) *
          (Complex.sqrt (1 - (-1 : ℂ) ^ 2) ^ n *
            (Polynomial.Chebyshev.U ℂ n).eval (1 / Complex.sqrt (1 - (-1 : ℂ) ^ 2))) ∧
      (pPolyEven ℝ n).eval 1 ≠
        ((n + 2 : ℝ) / 2) *
          (Real.sqrt (1 - (1 : ℝ) ^ 2) ^ (n + 1) *
            (Polynomial.Chebyshev.T ℝ (n + 1)).eval (1 / Real.sqrt (1 - (1 : ℝ) ^ 2))) *
          (Real.sqrt (1 - (1 : ℝ) ^ 2) ^ n *
            (Polynomial.Chebyshev.U ℝ n).eval (1 / Real.sqrt (1 - (1 : ℝ) ^ 2))) ∧
      (pPolyEven ℝ n).eval (-1) ≠
        ((n + 2 : ℝ) / 2) *
          (Real.sqrt (1 - (-1 : ℝ) ^ 2) ^ (n + 1) *
            (Polynomial.Chebyshev.T ℝ (n + 1)).eval (1 / Real.sqrt (1 - (-1 : ℝ) ^ 2))) *
          (Real.sqrt (1 - (-1 : ℝ) ^ 2) ^ n *
            (Polynomial.Chebyshev.U ℝ n).eval (1 / Real.sqrt (1 - (-1 : ℝ) ^ 2))) := by
  have hc_pos : (pPolyEven ℂ n).eval 1 ≠ 0 := by
    rw [eval_pPolyEven, eval_one_pPoly, eval_neg_one_pPoly,
      show ((n + 1 : ℂ) * 2 ^ (2 * n) + 2 ^ (2 * n)) / 2 =
        ((n + 2 : ℕ) : ℂ) * (2 : ℂ) ^ (2 * n) / 2 by push_cast; ring]
    exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (pow_ne_zero _ two_ne_zero)) two_ne_zero
  have hr_pos : (pPolyEven ℝ n).eval 1 ≠ 0 := by
    rw [eval_pPolyEven, eval_one_pPoly, eval_neg_one_pPoly]
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [one_pow, sub_self, Complex.sqrt_zero, zero_pow (Nat.succ_ne_zero n), zero_mul, mul_zero,
      zero_mul]
    exact hc_pos
  · rw [(isEven_pPolyEven ℂ n).eval_neg 1, show (1 - (-1 : ℂ) ^ 2) = 0 by norm_num,
      Complex.sqrt_zero, zero_pow (Nat.succ_ne_zero n), zero_mul, mul_zero, zero_mul]
    exact hc_pos
  · rw [one_pow, sub_self, Real.sqrt_zero, zero_pow (Nat.succ_ne_zero n), zero_mul, mul_zero,
      zero_mul]
    exact hr_pos
  · rw [(isEven_pPolyEven ℝ n).eval_neg 1, show (1 - (-1 : ℝ) ^ 2) = 0 by norm_num,
      Real.sqrt_zero, zero_pow (Nat.succ_ne_zero n), zero_mul, mul_zero, zero_mul]
    exact hr_pos

end ChebyshevFactorization

/-! ### Canonical Factorization `p_n^e(z) = r_n(z) s_n(z)` into Even Integer Polynomials -/
section IntegerEvenFactorization

/-- Canonical left factor `r_n(X)` in the factorization `p_n^e(X) = r_n(X) s_n(X)` over any
commutative ring `R`: equals `((n + 2) / 2) * evenRecipLift (n + 1) (T R (n + 1))` when `n` is
even, and `(n + 2) * evenRecipLift (n + 1) (T R (n + 1))` when `n` is odd. -/
noncomputable def pPolyEvenFactorLeft (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  if Even n then
    Polynomial.C (((n + 2) / 2 : ℕ) : R) *
      Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T R (n + 1))
  else
    Polynomial.C ((n + 2 : ℕ) : R) *
      Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T R (n + 1))

/-- Definitional expansion of `Papers.arxiv_2607_16940.pPolyEvenFactorLeft`. -/
theorem pPolyEvenFactorLeft_def (R : Type*) [CommRing R] (n : ℕ) :
    pPolyEvenFactorLeft R n =
      if Even n then
        Polynomial.C (((n + 2) / 2 : ℕ) : R) *
          Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T R (n + 1))
      else
        Polynomial.C ((n + 2 : ℕ) : R) *
          Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T R (n + 1)) := rfl

/-- Canonical right factor `s_n(X)` in the factorization `p_n^e(X) = r_n(X) s_n(X)` over any
commutative ring `R`: equals `evenRecipLift n (U R n)` when `n` is even, and the halved odd-index
homogenization `evenRecipLift n (T R (n / 2 + 1 : ℕ) * U R (n / 2 : ℕ))` when `n` is odd. -/
noncomputable def pPolyEvenFactorRight (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  if Even n then
    Polynomial.evenRecipLift n (Polynomial.Chebyshev.U R n)
  else
    Polynomial.evenRecipLift n
      (Polynomial.Chebyshev.T R (n / 2 + 1 : ℕ) * Polynomial.Chebyshev.U R (n / 2 : ℕ))

/-- Definitional expansion of `Papers.arxiv_2607_16940.pPolyEvenFactorRight`. -/
theorem pPolyEvenFactorRight_def (R : Type*) [CommRing R] (n : ℕ) :
    pPolyEvenFactorRight R n =
      if Even n then
        Polynomial.evenRecipLift n (Polynomial.Chebyshev.U R n)
      else
        Polynomial.evenRecipLift n
          (Polynomial.Chebyshev.T R (n / 2 + 1 : ℕ) * Polynomial.Chebyshev.U R (n / 2 : ℕ)) := rfl

/-- Explicit formula for `pPolyEvenFactorLeft R n` when `Even n`. -/
theorem pPolyEvenFactorLeft_of_even (R : Type*) [CommRing R] {n : ℕ} (hn : Even n) :
    pPolyEvenFactorLeft R n =
      Polynomial.C (((n + 2) / 2 : ℕ) : R) *
        Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T R (n + 1)) := by
  rw [pPolyEvenFactorLeft_def, ite_eq_left hn]

/-- Explicit formula for `pPolyEvenFactorLeft R n` when `Odd n`. -/
theorem pPolyEvenFactorLeft_of_odd (R : Type*) [CommRing R] {n : ℕ} (hn : Odd n) :
    pPolyEvenFactorLeft R n =
      Polynomial.C ((n + 2 : ℕ) : R) *
        Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T R (n + 1)) := by
  rw [pPolyEvenFactorLeft_def, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]

/-- Explicit formula for `pPolyEvenFactorRight R n` when `Even n`. -/
theorem pPolyEvenFactorRight_of_even (R : Type*) [CommRing R] {n : ℕ} (hn : Even n) :
    pPolyEvenFactorRight R n =
      Polynomial.evenRecipLift n (Polynomial.Chebyshev.U R n) := by
  rw [pPolyEvenFactorRight_def, ite_eq_left hn]

/-- Explicit formula for `pPolyEvenFactorRight R n` when `Odd n`. -/
theorem pPolyEvenFactorRight_of_odd (R : Type*) [CommRing R] {n : ℕ} (hn : Odd n) :
    pPolyEvenFactorRight R n =
      Polynomial.evenRecipLift n
        (Polynomial.Chebyshev.T R (n / 2 + 1 : ℕ) * Polynomial.Chebyshev.U R (n / 2 : ℕ)) := by
  rw [pPolyEvenFactorRight_def, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]

/-- For odd `n`, `2 * pPolyEvenFactorRight R n = evenRecipLift n (U R n)` over any commutative
ring `R`. -/
theorem two_mul_pPolyEvenFactorRight_of_odd (R : Type*) [CommRing R] {n : ℕ} (hn : Odd n) :
    2 * pPolyEvenFactorRight R n =
      Polynomial.evenRecipLift n (Polynomial.Chebyshev.U R n) := by
  rw [pPolyEvenFactorRight_of_odd R hn]
  have hsmul :
      2 * Polynomial.evenRecipLift n
          (Polynomial.Chebyshev.T R (n / 2 + 1 : ℕ) * Polynomial.Chebyshev.U R (n / 2 : ℕ)) =
        Polynomial.evenRecipLift n
          (2 * Polynomial.Chebyshev.T R (n / 2 + 1 : ℕ) *
            Polynomial.Chebyshev.U R (n / 2 : ℕ)) := by
    rw [← C_ofNat, ← smul_eq_C_mul, ← Polynomial.evenRecipLift_smul, smul_eq_C_mul, C_ofNat,
      mul_assoc]
  rw [hsmul]
  congr 1
  obtain ⟨q, rfl⟩ := hn
  rw [show (2 * q + 1) / 2 = q by omega]
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    (Polynomial.Chebyshev.U_two_mul_add_one R (q : ℤ)).symm

/-- `pPolyEvenFactorLeft` commutes with coefficient mapping along any commutative ring
homomorphism. -/
theorem pPolyEvenFactorLeft_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (pPolyEvenFactorLeft R n).map f = pPolyEvenFactorLeft S n := by
  rw [pPolyEvenFactorLeft_def, pPolyEvenFactorLeft_def]
  split_ifs <;> simp [Polynomial.evenRecipLift_map, Polynomial.Chebyshev.map_T, map_ofNat]

/-- `pPolyEvenFactorRight` commutes with coefficient mapping along any commutative ring
homomorphism. -/
theorem pPolyEvenFactorRight_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (pPolyEvenFactorRight R n).map f = pPolyEvenFactorRight S n := by
  rw [pPolyEvenFactorRight_def, pPolyEvenFactorRight_def]
  split_ifs <;>
    simp [Polynomial.evenRecipLift_map, Polynomial.Chebyshev.map_T, Polynomial.Chebyshev.map_U]

/-- `pPolyEvenFactorLeft R n` is an even polynomial over any commutative ring `R`. -/
theorem isEven_pPolyEvenFactorLeft (R : Type*) [CommRing R] (n : ℕ) :
    (pPolyEvenFactorLeft R n).IsEven := by
  rw [pPolyEvenFactorLeft_def]
  split_ifs <;> exact (isEven_C _).mul (Polynomial.evenRecipLift_isEven _ _)

/-- `pPolyEvenFactorRight R n` is an even polynomial over any commutative ring `R`. -/
theorem isEven_pPolyEvenFactorRight (R : Type*) [CommRing R] (n : ℕ) :
    (pPolyEvenFactorRight R n).IsEven := by
  rw [pPolyEvenFactorRight_def]
  split_ifs <;> exact Polynomial.evenRecipLift_isEven _ _

/-- Exact polynomial factorization `p_n^e(X) = r_n(X) s_n(X)` valid for all `n : ℕ` over any
commutative ring `R`. -/
theorem pPolyEven_eq_factorLeft_mul_factorRight (R : Type*) [CommRing R] (n : ℕ) :
    pPolyEven R n = pPolyEvenFactorLeft R n * pPolyEvenFactorRight R n := by
  have hint : pPolyEven ℤ n = pPolyEvenFactorLeft ℤ n * pPolyEvenFactorRight ℤ n := by
    have h2 := two_mul_pPolyEven_eq_evenRecipLift_mul ℤ n
    have hmul :
        (2 : ℤ[X]) * pPolyEven ℤ n =
          (2 : ℤ[X]) * (pPolyEvenFactorLeft ℤ n * pPolyEvenFactorRight ℤ n) := by
      rcases Nat.even_or_odd n with hn | hn
      · rw [pPolyEvenFactorLeft_of_even ℤ hn, pPolyEvenFactorRight_of_even ℤ hn]
        have hdiv : 2 * ((n + 2) / 2) = n + 2 :=
          Nat.mul_div_cancel' (hn.add even_two).two_dvd
        have hC : (2 : ℤ[X]) * Polynomial.C (((n + 2) / 2 : ℕ) : ℤ) =
            Polynomial.C ((n + 2 : ℕ) : ℤ) := by
          rw [← C_ofNat, ← C_mul]
          congr 1
          exact_mod_cast hdiv
        calc (2 : ℤ[X]) * pPolyEven ℤ n
            = Polynomial.C ((n + 2 : ℕ) : ℤ) *
                Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T ℤ (n + 1)) *
                Polynomial.evenRecipLift n (Polynomial.Chebyshev.U ℤ n) := h2
          _ = ((2 : ℤ[X]) * Polynomial.C (((n + 2) / 2 : ℕ) : ℤ)) *
                Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T ℤ (n + 1)) *
                Polynomial.evenRecipLift n (Polynomial.Chebyshev.U ℤ n) := by rw [hC]
          _ = (2 : ℤ[X]) *
                (Polynomial.C (((n + 2) / 2 : ℕ) : ℤ) *
                  Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T ℤ (n + 1)) *
                  Polynomial.evenRecipLift n (Polynomial.Chebyshev.U ℤ n)) := by ring
      · rw [pPolyEvenFactorLeft_of_odd ℤ hn,
          show (2 : ℤ[X]) * (Polynomial.C ((n + 2 : ℕ) : ℤ) *
              Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T ℤ (n + 1)) *
              pPolyEvenFactorRight ℤ n) =
            Polynomial.C ((n + 2 : ℕ) : ℤ) *
              Polynomial.evenRecipLift (n + 1) (Polynomial.Chebyshev.T ℤ (n + 1)) *
              (2 * pPolyEvenFactorRight ℤ n) by ring,
          two_mul_pPolyEvenFactorRight_of_odd ℤ hn]
        exact h2
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0) hmul
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hint
  simpa [pPolyEven_map, pPolyEvenFactorLeft_map, pPolyEvenFactorRight_map] using hmap

/-- Induced factorization `q_{n+1}^o(X) = 2 X r_n(X) s_n(X)` of the odd part of the companion
polynomial `q_{n+1}(X)` valid for all `n : ℕ` over any commutative ring `R`. -/
theorem qPolyOdd_succ_eq_factorLeft_mul_factorRight (R : Type*) [CommRing R] (n : ℕ) :
    qPolyOdd R (n + 1) = 2 * X * pPolyEvenFactorLeft R n * pPolyEvenFactorRight R n := by
  rw [qPolyOdd_succ_eq, pPolyEven_eq_factorLeft_mul_factorRight]
  ring

/-- Exact natural degree of `pPolyEvenFactorLeft R n` over any characteristic-zero commutative
ring `R`: `n` when `Even n`, and `n + 1` when `Odd n`. -/
theorem natDegree_pPolyEvenFactorLeft (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    (pPolyEvenFactorLeft R n).natDegree = if Even n then n else n + 1 := by
  rw [← pPolyEvenFactorLeft_map (Int.castRingHom R) n,
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have hT := Polynomial.Chebyshev.natDegree_evenRecipLift_T_int (n + 1)
  push_cast at hT
  rcases Nat.even_or_odd n with hn | hn
  · have hn1 : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr hn.add_one
    have hc : (((n + 2) / 2 : ℕ) : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.div_pos (by omega) (by decide)).ne'
    rw [pPolyEvenFactorLeft_of_even ℤ hn, ite_eq_left hn, natDegree_C_mul hc, hT,
      ite_eq_right hn1]
  · have hn_not : ¬ Even n := Nat.not_even_iff_odd.mpr hn
    have hn1 : Even (n + 1) := hn.add_odd odd_one
    have hc : ((n + 2 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [pPolyEvenFactorLeft_of_odd ℤ hn, ite_eq_right hn_not, natDegree_C_mul hc, hT,
      ite_eq_left hn1]

/-- Exact natural degree of `pPolyEvenFactorRight R n` over any characteristic-zero commutative
ring `R`: `n` when `Even n`, and `n - 1` when `Odd n`. -/
theorem natDegree_pPolyEvenFactorRight (R : Type*) [CommRing R] [CharZero R] (n : ℕ) :
    (pPolyEvenFactorRight R n).natDegree = if Even n then n else n - 1 := by
  rw [← pPolyEvenFactorRight_map (Int.castRingHom R) n,
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  rcases Nat.even_or_odd n with hn | hn
  · rw [pPolyEvenFactorRight_of_even ℤ hn, ite_eq_left hn,
      Polynomial.Chebyshev.natDegree_evenRecipLift_U_int, ite_eq_left hn]
  · have hn_not : ¬ Even n := Nat.not_even_iff_odd.mpr hn
    have hdeg2 : (2 * pPolyEvenFactorRight ℤ n).natDegree =
        (pPolyEvenFactorRight ℤ n).natDegree := by
      rw [← C_ofNat]
      exact natDegree_C_mul (by norm_num : (2 : ℤ) ≠ 0)
    rw [ite_eq_right hn_not, ← hdeg2, two_mul_pPolyEvenFactorRight_of_odd ℤ hn,
      Polynomial.Chebyshev.natDegree_evenRecipLift_U_int, ite_eq_right hn_not]

/-- When `Even n`, `(pPolyEvenFactorLeft R n).natDegree = n` over any characteristic-zero
commutative ring `R`. -/
theorem natDegree_pPolyEvenFactorLeft_of_even (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (hn : Even n) : (pPolyEvenFactorLeft R n).natDegree = n := by
  rw [natDegree_pPolyEvenFactorLeft, ite_eq_left hn]

/-- When `Even n`, `(pPolyEvenFactorRight R n).natDegree = n` over any characteristic-zero
commutative ring `R`. -/
theorem natDegree_pPolyEvenFactorRight_of_even (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (hn : Even n) : (pPolyEvenFactorRight R n).natDegree = n := by
  rw [natDegree_pPolyEvenFactorRight, ite_eq_left hn]

/-- When `Odd n`, `(pPolyEvenFactorLeft R n).natDegree = n + 1` over any characteristic-zero
commutative ring `R`. -/
theorem natDegree_pPolyEvenFactorLeft_of_odd (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (hn : Odd n) : (pPolyEvenFactorLeft R n).natDegree = n + 1 := by
  rw [natDegree_pPolyEvenFactorLeft, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]

/-- When `Odd n`, `(pPolyEvenFactorRight R n).natDegree = n - 1` over any characteristic-zero
commutative ring `R`. -/
theorem natDegree_pPolyEvenFactorRight_of_odd (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (hn : Odd n) : (pPolyEvenFactorRight R n).natDegree = n - 1 := by
  rw [natDegree_pPolyEvenFactorRight, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]

/-- Full integer factorization specification for `pPolyEven ℤ n` witnessed by
`pPolyEvenFactorLeft ℤ n` and `pPolyEvenFactorRight ℤ n` for every `n : ℕ`: both factors lie in
`ℤ[X]`, both are even polynomials, both have degree `n` when `n` is even, and they have degrees
`n + 1` and `n - 1` when `n` is odd. -/
theorem pPolyEven_int_factorization_spec (n : ℕ) :
    pPolyEven ℤ n = pPolyEvenFactorLeft ℤ n * pPolyEvenFactorRight ℤ n ∧
      (pPolyEvenFactorLeft ℤ n).IsEven ∧
      (pPolyEvenFactorRight ℤ n).IsEven ∧
      (Even n →
        (pPolyEvenFactorLeft ℤ n).natDegree = n ∧
          (pPolyEvenFactorRight ℤ n).natDegree = n) ∧
      (Odd n →
        (pPolyEvenFactorLeft ℤ n).natDegree = n + 1 ∧
          (pPolyEvenFactorRight ℤ n).natDegree = n - 1) :=
  ⟨pPolyEven_eq_factorLeft_mul_factorRight ℤ n,
    isEven_pPolyEvenFactorLeft ℤ n,
    isEven_pPolyEvenFactorRight ℤ n,
    fun he ↦ ⟨natDegree_pPolyEvenFactorLeft_of_even ℤ he,
      natDegree_pPolyEvenFactorRight_of_even ℤ he⟩,
    fun ho ↦ ⟨natDegree_pPolyEvenFactorLeft_of_odd ℤ ho,
      natDegree_pPolyEvenFactorRight_of_odd ℤ ho⟩⟩

/-- Existential integer factorization of `p_n^e(z)` for every `n : ℕ`: there exist even integer
polynomials `r, s ∈ ℤ[X]` with `p_n^e = r * s`, `deg r = deg s = n` when `n` is even, and
`deg r = n + 1`, `deg s = n - 1` when `n` is odd. -/
theorem exists_even_int_factors_pPolyEven (n : ℕ) :
    ∃ r s : ℤ[X],
      pPolyEven ℤ n = r * s ∧
        r.IsEven ∧
        s.IsEven ∧
        (Even n → r.natDegree = n ∧ s.natDegree = n) ∧
        (Odd n → r.natDegree = n + 1 ∧ s.natDegree = n - 1) :=
  ⟨pPolyEvenFactorLeft ℤ n, pPolyEvenFactorRight ℤ n, pPolyEven_int_factorization_spec n⟩

/-- Non-triviality of both canonical factors for all `2 ≤ n` over any characteristic-zero
commutative ring `R`: both `pPolyEvenFactorLeft R n` and `pPolyEvenFactorRight R n` have degree at
least `2`. -/
theorem two_le_natDegree_pPolyEvenFactors (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (hn : 2 ≤ n) :
    2 ≤ (pPolyEvenFactorLeft R n).natDegree ∧ 2 ≤ (pPolyEvenFactorRight R n).natDegree := by
  rcases Nat.even_or_odd n with he | ho
  · rw [natDegree_pPolyEvenFactorLeft_of_even R he, natDegree_pPolyEvenFactorRight_of_even R he]
    exact ⟨hn, hn⟩
  · rw [natDegree_pPolyEvenFactorLeft_of_odd R ho, natDegree_pPolyEvenFactorRight_of_odd R ho]
    obtain ⟨k, rfl⟩ := ho
    omega

/-- Sharpness of `2 ≤ n` in `two_le_natDegree_pPolyEvenFactors`: at `n = 1`, the right factor
`pPolyEvenFactorRight R 1` has degree `0`. -/
theorem natDegree_pPolyEvenFactorRight_one (R : Type*) [CommRing R] [CharZero R] :
    (pPolyEvenFactorRight R 1).natDegree = 0 :=
  natDegree_pPolyEvenFactorRight_of_odd R odd_one

end IntegerEvenFactorization

/-! ### Concrete Small-`n` Factorizations and Rational Irreducibility vs. Splitting -/
section ConcreteExamples

private lemma chebyshev_T_three (R : Type*) [CommRing R] :
    Polynomial.Chebyshev.T R 3 = 4 * X ^ 3 - 3 * X := by
  have h := Polynomial.Chebyshev.T_add_two R 1
  norm_num at h
  rw [h, Polynomial.Chebyshev.T_two]
  ring

private lemma chebyshev_T_four (R : Type*) [CommRing R] :
    Polynomial.Chebyshev.T R 4 = 8 * X ^ 4 - 8 * X ^ 2 + 1 := by
  have h := Polynomial.Chebyshev.T_add_two R 2
  norm_num at h
  rw [h, chebyshev_T_three, Polynomial.Chebyshev.T_two]
  ring

private lemma chebyshev_T_five (R : Type*) [CommRing R] :
    Polynomial.Chebyshev.T R 5 = 16 * X ^ 5 - 20 * X ^ 3 + 5 * X := by
  have h := Polynomial.Chebyshev.T_add_two R 3
  norm_num at h
  rw [h, chebyshev_T_four, chebyshev_T_three]
  ring

private lemma chebyshev_T_six (R : Type*) [CommRing R] :
    Polynomial.Chebyshev.T R 6 = 32 * X ^ 6 - 48 * X ^ 4 + 18 * X ^ 2 - 1 := by
  have h := Polynomial.Chebyshev.T_add_two R 4
  norm_num at h
  rw [h, chebyshev_T_five, chebyshev_T_four]
  ring

private lemma chebyshev_U_four (R : Type*) [CommRing R] :
    Polynomial.Chebyshev.U R 4 = 16 * X ^ 4 - 12 * X ^ 2 + 1 := by
  have h3 := Polynomial.Chebyshev.U_add_two R 1
  have h4 := Polynomial.Chebyshev.U_add_two R 2
  norm_num at h3 h4
  rw [h4, h3, Polynomial.Chebyshev.U_two]
  ring

private lemma pPolyEven_eq_of_two_mul_int {R : Type*} [CommRing R] (n : ℕ) (q : ℤ[X])
    (hq : 2 * q = pPoly ℤ n + (pPoly ℤ n).comp (-X)) :
    pPolyEven R n = q.map (Int.castRingHom R) := by
  have hint : pPolyEven ℤ n = q :=
    mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0) ((two_mul_pPolyEven ℤ n).trans hq.symm)
  rw [← pPolyEven_map (Int.castRingHom R) n, hint]

private lemma pPolyOdd_eq_of_two_mul_int {R : Type*} [CommRing R] (n : ℕ) (q : ℤ[X])
    (hq : 2 * q = pPoly ℤ n - (pPoly ℤ n).comp (-X)) :
    pPolyOdd R n = q.map (Int.castRingHom R) := by
  have hint : pPolyOdd ℤ n = q :=
    mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0) ((two_mul_pPolyOdd ℤ n).trans hq.symm)
  rw [← pPolyOdd_map (Int.castRingHom R) n, hint]

/-- Explicit expansion `p_1^e(X) = 3 X^2 + 3` over any commutative ring `R`. -/
theorem pPolyEven_one (R : Type*) [CommRing R] : pPolyEven R 1 = 3 * X ^ 2 + 3 := by
  rw [pPolyEven_eq_of_two_mul_int (R := R) 1 (3 * X ^ 2 + 3)
    (by rw [pPoly_one]; simp only [add_comp, mul_comp, ofNat_comp, pow_comp, X_comp]; ring)]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat]

/-- Explicit expansion `p_1^o(X) = 2 X` over any commutative ring `R`. -/
theorem pPolyOdd_one (R : Type*) [CommRing R] : pPolyOdd R 1 = 2 * X := by
  rw [pPolyOdd_eq_of_two_mul_int (R := R) 1 (2 * X)
    (by rw [pPoly_one]; simp only [add_comp, mul_comp, ofNat_comp, pow_comp, X_comp]; ring)]
  simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_ofNat]

/-- Explicit expansion `p_2^e(X) = 6 X^4 + 20 X^2 + 6` over any commutative ring `R`. -/
theorem pPolyEven_two (R : Type*) [CommRing R] :
    pPolyEven R 2 = 6 * X ^ 4 + 20 * X ^ 2 + 6 := by
  rw [pPolyEven_eq_of_two_mul_int (R := R) 2 (6 * X ^ 4 + 20 * X ^ 2 + 6)
    (by rw [pPoly_two]; simp only [add_comp, mul_comp, ofNat_comp, pow_comp, X_comp]; ring)]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat]

/-- Explicit expansion `p_2^o(X) = 8 X^3 + 8 X` over any commutative ring `R`. -/
theorem pPolyOdd_two (R : Type*) [CommRing R] :
    pPolyOdd R 2 = 8 * X ^ 3 + 8 * X := by
  rw [pPolyOdd_eq_of_two_mul_int (R := R) 2 (8 * X ^ 3 + 8 * X)
    (by rw [pPoly_two]; simp only [add_comp, mul_comp, ofNat_comp, pow_comp, X_comp]; ring)]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat]

/-- Explicit expansion `p_3^e(X) = 10 X^6 + 70 X^4 + 70 X^2 + 10` over any commutative ring `R`. -/
theorem pPolyEven_three (R : Type*) [CommRing R] :
    pPolyEven R 3 = 10 * X ^ 6 + 70 * X ^ 4 + 70 * X ^ 2 + 10 := by
  rw [pPolyEven_eq_of_two_mul_int (R := R) 3
    (10 * X ^ 6 + 70 * X ^ 4 + 70 * X ^ 2 + 10)
    (by rw [pPoly_three]; simp only [add_comp, mul_comp, ofNat_comp, pow_comp, X_comp]; ring)]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat]

/-- Explicit expansion `p_4^e(X) = 15 X^8 + 180 X^6 + 378 X^4 + 180 X^2 + 15` over any commutative
ring `R`. -/
theorem pPolyEven_four (R : Type*) [CommRing R] :
    pPolyEven R 4 = 15 * X ^ 8 + 180 * X ^ 6 + 378 * X ^ 4 + 180 * X ^ 2 + 15 := by
  rw [pPolyEven_eq_of_two_mul_int (R := R) 4
    (15 * X ^ 8 + 180 * X ^ 6 + 378 * X ^ 4 + 180 * X ^ 2 + 15)
    (by rw [pPoly_four]; simp only [add_comp, mul_comp, ofNat_comp, pow_comp, X_comp]; ring)]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat]

/-- Explicit expansion `q_1^o(X) = 2 X` over any commutative ring `R`. -/
theorem qPolyOdd_one (R : Type*) [CommRing R] : qPolyOdd R 1 = 2 * X := by
  rw [qPolyOdd_succ_eq R 0, pPolyEven_zero, mul_one]

/-- Explicit expansion `q_2^o(X) = 6 X^3 + 6 X` over any commutative ring `R`. -/
theorem qPolyOdd_two (R : Type*) [CommRing R] : qPolyOdd R 2 = 6 * X ^ 3 + 6 * X := by
  rw [qPolyOdd_succ_eq R 1, pPolyEven_one]
  ring

/-- Explicit expansion `q_3^o(X) = 12 X^5 + 40 X^3 + 12 X` over any commutative ring `R`. -/
theorem qPolyOdd_three (R : Type*) [CommRing R] :
    qPolyOdd R 3 = 12 * X ^ 5 + 40 * X ^ 3 + 12 * X := by
  rw [qPolyOdd_succ_eq R 2, pPolyEven_two]
  ring

/-- Canonical left factor at `n = 1`: `r_1(X) = 3 X^2 + 3`. -/
theorem pPolyEvenFactorLeft_one (R : Type*) [CommRing R] :
    pPolyEvenFactorLeft R 1 = 3 * X ^ 2 + 3 := by
  rw [pPolyEvenFactorLeft_of_odd R odd_one, Polynomial.evenRecipLift_def,
    show (((1 : ℕ) : ℤ) + 1) = 2 by rfl, Polynomial.Chebyshev.T_two,
    show (1 + 1) / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceAdd, Nat.reduceSub, coeff_sub, coeff_ofNat_mul, coeff_X_pow, coeff_one,
    ↓reduceIte, Nat.reduceEqDiff, mul_one, mul_zero, sub_zero, zero_sub, Nat.cast_ofNat,
    map_ofNat, map_neg, map_one, pow_zero, pow_one]
  ring

/-- Canonical right factor at `n = 1`: `s_1(X) = 1`. -/
theorem pPolyEvenFactorRight_one (R : Type*) [CommRing R] :
    pPolyEvenFactorRight R 1 = 1 := by
  rw [pPolyEvenFactorRight_of_odd R odd_one, Polynomial.evenRecipLift_def]
  simp

/-- Canonical left factor at `n = 2`: `r_2(X) = 6 X^2 + 2 = 2 (3 X^2 + 1)`. -/
theorem pPolyEvenFactorLeft_two (R : Type*) [CommRing R] :
    pPolyEvenFactorLeft R 2 = 6 * X ^ 2 + 2 := by
  rw [pPolyEvenFactorLeft_of_even R even_two, Polynomial.evenRecipLift_def,
    show (((2 : ℕ) : ℤ) + 1) = 3 by rfl, chebyshev_T_three,
    show (2 + 1) / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceSub, coeff_sub, coeff_ofNat_mul,
    coeff_X_pow, coeff_X, ↓reduceIte, Nat.reduceEqDiff, mul_one, mul_zero, sub_zero, zero_sub,
    Nat.cast_ofNat, map_ofNat, map_neg, pow_zero, pow_one]
  ring

/-- Canonical right factor at `n = 2`: `s_2(X) = X^2 + 3`. -/
theorem pPolyEvenFactorRight_two (R : Type*) [CommRing R] :
    pPolyEvenFactorRight R 2 = X ^ 2 + 3 := by
  rw [pPolyEvenFactorRight_of_even R even_two, Polynomial.evenRecipLift_def,
    show ((2 : ℕ) : ℤ) = 2 by rfl, Polynomial.Chebyshev.U_two,
    show 2 / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceSub, coeff_sub, coeff_ofNat_mul, coeff_X_pow, coeff_one, ↓reduceIte,
    Nat.reduceEqDiff, mul_one, mul_zero, sub_zero, zero_sub, map_ofNat, map_neg, map_one,
    pow_zero, pow_one]
  ring

/-- Canonical left factor at `n = 3`: `r_3(X) = 5 X^4 + 30 X^2 + 5`. -/
theorem pPolyEvenFactorLeft_three (R : Type*) [CommRing R] :
    pPolyEvenFactorLeft R 3 = 5 * X ^ 4 + 30 * X ^ 2 + 5 := by
  have hodd : Odd 3 := by decide
  rw [pPolyEvenFactorLeft_of_odd R hodd, Polynomial.evenRecipLift_def,
    show (((3 : ℕ) : ℤ) + 1) = 4 by rfl, chebyshev_T_four,
    show (3 + 1) / 2 + 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, coeff_add, coeff_sub, coeff_ofNat_mul,
    coeff_X_pow, coeff_one, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, mul_one, mul_zero,
    add_zero, sub_zero, zero_sub, zero_add, Nat.cast_ofNat, map_ofNat, map_neg, map_one,
    pow_zero, pow_one]
  ring

/-- Canonical right factor at `n = 3`: `s_3(X) = 2 X^2 + 2`. -/
theorem pPolyEvenFactorRight_three (R : Type*) [CommRing R] :
    pPolyEvenFactorRight R 3 = 2 * X ^ 2 + 2 := by
  have hodd : Odd 3 := by decide
  rw [pPolyEvenFactorRight_of_odd R hodd, Polynomial.evenRecipLift_def]
  have hprod :
      Polynomial.Chebyshev.T R (3 / 2 + 1 : ℕ) * Polynomial.Chebyshev.U R (3 / 2 : ℕ) =
        4 * X ^ 3 - 2 * X := by
    rw [show ((3 / 2 + 1 : ℕ) : ℤ) = 2 by rfl, show ((3 / 2 : ℕ) : ℤ) = 1 by rfl,
      Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.U_one]
    ring
  rw [hprod, show 3 / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceSub, coeff_sub, coeff_ofNat_mul, coeff_X_pow, coeff_X, ↓reduceIte,
    Nat.reduceEqDiff, mul_one, mul_zero, sub_zero, zero_sub, map_ofNat, map_neg, pow_zero,
    pow_one]
  ring

/-- Canonical left factor at `n = 4`: `r_4(X) = 15 X^4 + 30 X^2 + 3`. -/
theorem pPolyEvenFactorLeft_four (R : Type*) [CommRing R] :
    pPolyEvenFactorLeft R 4 = 15 * X ^ 4 + 30 * X ^ 2 + 3 := by
  have heven : Even 4 := by decide
  rw [pPolyEvenFactorLeft_of_even R heven, Polynomial.evenRecipLift_def,
    show (((4 : ℕ) : ℤ) + 1) = 5 by rfl, chebyshev_T_five,
    show (4 + 1) / 2 + 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul, Nat.reduceSub, coeff_add, coeff_sub,
    coeff_ofNat_mul, coeff_X_pow, coeff_X, ↓reduceIte, Nat.reduceEqDiff, mul_one, mul_zero,
    add_zero, sub_zero, zero_sub, zero_add, Nat.cast_ofNat, map_ofNat, map_neg, pow_zero,
    pow_one]
  ring

/-- Canonical right factor at `n = 4`: `s_4(X) = X^4 + 10 X^2 + 5`. -/
theorem pPolyEvenFactorRight_four (R : Type*) [CommRing R] :
    pPolyEvenFactorRight R 4 = X ^ 4 + 10 * X ^ 2 + 5 := by
  have heven : Even 4 := by decide
  rw [pPolyEvenFactorRight_of_even R heven, Polynomial.evenRecipLift_def,
    show ((4 : ℕ) : ℤ) = 4 by rfl, chebyshev_U_four,
    show 4 / 2 + 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.reduceMul, Nat.reduceSub, coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow,
    coeff_one, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, mul_one, mul_zero, add_zero,
    sub_zero, zero_sub, zero_add, map_ofNat, map_neg, map_one, pow_zero, pow_one]
  ring

/-- Further splitting of the canonical left factor at `n = 5` induced by the even factorization
`T_6(X) = (2 X^2 - 1)(16 X^4 - 16 X^2 + 1)`:
`r_5(X) = 7 (X^2 + 1) (X^4 + 14 X^2 + 1)` over any commutative ring `R`. -/
theorem pPolyEvenFactorLeft_five (R : Type*) [CommRing R] :
    pPolyEvenFactorLeft R 5 = 7 * (X ^ 2 + 1) * (X ^ 4 + 14 * X ^ 2 + 1) := by
  have hodd : Odd 5 := by decide
  rw [pPolyEvenFactorLeft_of_odd R hodd, Polynomial.evenRecipLift_def,
    show (((5 : ℕ) : ℤ) + 1) = 6 by rfl, chebyshev_T_six,
    show (5 + 1) / 2 + 1 = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, coeff_add, coeff_sub, coeff_ofNat_mul,
    coeff_X_pow, coeff_one, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, mul_one, mul_zero,
    add_zero, sub_zero, zero_sub, zero_add, Nat.cast_ofNat, map_ofNat, map_neg, map_one,
    pow_zero, pow_one]
  ring

private lemma irreducible_of_natDegree_eq_two_of_eval_ne_zero {p : ℚ[X]} (hd : p.natDegree = 2)
    (hroot : ∀ q : ℚ, p.eval q ≠ 0) : Irreducible p := by
  have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hd; omega
  refine ⟨Polynomial.not_isUnit_of_natDegree_pos p (by omega), fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hp0)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hp0)
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hd]
  rcases h : a.natDegree with _ | _ | k
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero h]
    exact isUnit_C.mpr (IsUnit.mk0 _ (fun hc0 ↦ ha0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h,
      hc0, map_zero])))
  · exfalso
    have ha_eq := Polynomial.eq_X_add_C_of_natDegree_le_one h.le
    have hc1 : a.coeff 1 ≠ 0 := by
      intro hc1
      rw [hc1, map_zero, zero_mul, zero_add] at ha_eq
      rw [ha_eq, natDegree_C] at h
      omega
    set r : ℚ := -a.coeff 0 / a.coeff 1
    have har : a.eval r = 0 := by
      conv_lhs => rw [ha_eq]
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C, mul_div_cancel₀ _ hc1, neg_add_cancel]
    have hev : p.eval r = 0 := by
      rw [hab, eval_mul, har, zero_mul]
    exact hroot r hev
  · right
    have hb_deg : b.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg]
    exact isUnit_C.mpr (IsUnit.mk0 _ (fun hc0 ↦ hb0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg, hc0, map_zero])))

/-- Rational irreducibility witness: `pPolyEvenFactorLeft ℚ 2 = 6 X^2 + 2` is irreducible in
`ℚ[X]`. -/
theorem irreducible_pPolyEvenFactorLeft_two_rat :
    Irreducible (pPolyEvenFactorLeft ℚ 2) := by
  refine irreducible_of_natDegree_eq_two_of_eval_ne_zero
    (natDegree_pPolyEvenFactorLeft_of_even ℚ even_two) fun q ↦ ?_
  rw [pPolyEvenFactorLeft_two]
  simp only [eval_add, eval_mul, eval_ofNat, eval_pow, eval_X]
  positivity

/-- Rational irreducibility witness: `pPolyEvenFactorRight ℚ 2 = X^2 + 3` is irreducible in
`ℚ[X]`. -/
theorem irreducible_pPolyEvenFactorRight_two_rat :
    Irreducible (pPolyEvenFactorRight ℚ 2) := by
  refine irreducible_of_natDegree_eq_two_of_eval_ne_zero
    (natDegree_pPolyEvenFactorRight_of_even ℚ even_two) fun q ↦ ?_
  rw [pPolyEvenFactorRight_two]
  simp only [eval_add, eval_pow, eval_X, eval_ofNat]
  positivity

/-- Rational reducibility witness: `pPolyEvenFactorLeft ℚ 5` splits in `ℚ[X]` as the product of
non-unit even polynomials `7 (X^2 + 1)` and `X^4 + 14 X^2 + 1`. -/
theorem not_irreducible_pPolyEvenFactorLeft_five_rat :
    ¬ Irreducible (pPolyEvenFactorLeft ℚ 5) := by
  intro hirr
  have hfac := pPolyEvenFactorLeft_five ℚ
  have hu := hirr.isUnit_or_isUnit hfac
  have hdeg1 : (7 * (X ^ 2 + 1) : ℚ[X]).natDegree = 2 := by
    rw [← C_ofNat, natDegree_C_mul (by norm_num : (7 : ℚ) ≠ 0)]
    compute_degree!
  have hdeg2 : (X ^ 4 + 14 * X ^ 2 + 1 : ℚ[X]).natDegree = 4 := by
    compute_degree!
  rcases hu with h1 | h2
  · exact Polynomial.not_isUnit_of_natDegree_pos _ (by omega) h1
  · exact Polynomial.not_isUnit_of_natDegree_pos _ (by omega) h2

end ConcreteExamples

end Papers.arxiv_2607_16940
