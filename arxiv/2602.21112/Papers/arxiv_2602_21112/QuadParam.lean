module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philemon Urbain Mballa, "Potential Relation
   Between the Riemann Zeta Function and the Polynomial Function $F$ of the Generalized
   Erdős--Straus Conjecture, Subject to its Analytic Continuation", arXiv:2602.21112,
   https://arxiv.org/abs/2602.21112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.EgyptianFraction.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Quadratic Parametrization for Three-Term Egyptian Fractions

This module formalizes the core quadratic parametrization $F_{x,t}^{(k)}(u)$, its Viète quadratic
polynomial, the general field decomposition identity, and the discrete Section 1 constructions of
Philemon Urbain Mballa's preprint `arXiv:2602.21112` under standard Lean axioms.

## Main declarations

- `quadParam`, `quadRootMinus`, `quadRootPlus`, `quadPoly`: the quadratic parameter
  $F_{x,t}^{(k)}(u) = t^2(kx - u)^2 - 2uxt$, root formulas $t(kx - u) \mp m$, and associated
  monic quadratic polynomial $V^2 - 2t(kx - u)V + 2uxt$ over any `[CommRing R]`.
- `quadRoot_add`, `quadRoot_mul`, `quadRoot_symm`, `quadRoot_eq_iff`,
  `quadParam_eq_zero_iff_roots_eq`, `quadPoly_discrim`, `quadPoly_factor`, `quadPoly_eval_minus`,
  `quadPoly_eval_plus`, `quadPoly_roots_eq`: Viète relations, symmetry around $t(kx - u)$,
  double-root criterion, discriminant $4 F_{x,t}^{(k)}(u)$, and root multiset factorization.
- `quadRootMinus_ne_zero_of_quadParam`, `quadRootPlus_ne_zero_of_quadParam`,
  `field_decomp_of_quadParam`: general decomposition $k/u = 1/x + 1/y + 1/z$ in any field
  `F` with `[NeZero (2 : F)]`.
- `HasIntQuadRep`, `quadRoot_pos_of_quadParam`, `egyptian_formula_of_quadParam`,
  `hasThreeTermEgyptianRep_of_quadParam`, `hasThreeTermEgyptianRep_of_intQuadRep`,
  `hasIntQuadRep_iff_exists_even_ratio`: discrete Egyptian fraction parametrization, exact
  divisibility characterization $(2(kx - n)) \mid (y + z)$, and conditional bridges to
  `Nat.ErdosStrausConjecture`, `Nat.SierpinskiConjecture`, and `Nat.SchinzelEgyptianConjecture`.
- `admissibleDomain`, `mem_admissibleDomain_iff`, `mem_admissibleDomain_iff_real`,
  `quadParam_strictAntiOn_admissibleDomain`, `quadParam_nonneg_of_mem_admissibleDomain`,
  `finite_admissibleDomain`, `exists_min_quadParam_admissibleDomain`,
  `eq_max_of_mem_admissibleDomain_of_quadParam_eq_zero`: the admissible domain
  $\mathcal{D}_{x,t}^{(k)}$ together with strict decrease, positivity, finiteness, minimum
  attainment, and zero-at-maximum theorems.
- `quadParam_five_two_ne_sq`, `hasThreeTermEgyptianRep_five_two_and_not_hasIntQuadRep`,
  `quadParam_four_one_four_six_neg_roots`: explicit Section 1 boundary counterexamples.

## Source correspondence

- `main.tex`, Section 1 (Introduction) and Section 5 (Link with the
  quadratic equation):
  - Quadratic function $F_{x,t}^{(k)}(u)$, roots $y, z$, and polynomial $V^2 - 2t(kx - u)V + 2uxt$:
    `quadParam`, `quadRootMinus`, `quadRootPlus`, `quadPoly`, and Viète/polynomial lemmas.
  - Discrete equivalence claim for $k/n = 1/x + 1/y + 1/z$: `HasIntQuadRep`,
    `hasThreeTermEgyptianRep_of_intQuadRep`, `hasIntQuadRep_iff_exists_even_ratio`, and
    `hasThreeTermEgyptianRep_five_two_and_not_hasIntQuadRep`.
  - Admissible domain $\mathcal{D}_{x,t}^{(k)}$ and its three local properties (strict decrease,
    positivity, convergence/minimum attainment): `admissibleDomain` and its property theorems.

## Formalization Notes

- Section 1 states an unconditional equivalence between $k/n = 1/x + 1/y + 1/z$ and
  $F_{x,t}^{(k)}(n) = m^2$ (`main.tex`, Section 1); `hasIntQuadRep_iff_exists_even_ratio` shows
  that integer quadratic representability additionally requires $(2(kx - n)) \mid (y + z)$, and
  `hasThreeTermEgyptianRep_five_two_and_not_hasIntQuadRep` exhibits $(k, n) = (5, 2)$ as a
  counterexample to the converse.
- `quadParam_four_one_four_six_neg_roots` confirms that omitting $n < kx$ allows negative roots
  ($y = -12, z = -4$) even when $F_{x,t}^{(k)}(n) = m^2$.
-/

@[expose] public section

namespace Papers.arxiv_2602_21112

/-! ### Core quadratic parametrization over any commutative ring -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The quadratic parameter $F_{x,t}^{(k)}(u) = t^2 (k x - u)^2 - 2 u x t$ over a commutative
ring `R`. -/
def quadParam (k : ℕ) (x t u : R) : R :=
  t ^ 2 * ((k : R) * x - u) ^ 2 - 2 * u * x * t

/-- Definitional equality for `quadParam`. -/
theorem quadParam_def (k : ℕ) (x t u : R) :
    quadParam k x t u = t ^ 2 * ((k : R) * x - u) ^ 2 - 2 * u * x * t :=
  rfl

/-- Ring homomorphisms commute with `quadParam`. -/
theorem map_quadParam {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) (x t u : R) :
    f (quadParam k x t u) = quadParam k (f x) (f t) (f u) := by
  simp only [quadParam_def, map_sub, map_mul, map_pow, map_natCast, map_ofNat]

/-- The smaller root formula $y = t (k x - u) - m$ associated with `quadParam k x t u = m ^ 2`. -/
def quadRootMinus (k : ℕ) (x t u m : R) : R :=
  t * ((k : R) * x - u) - m

/-- Definitional equality for `quadRootMinus`. -/
theorem quadRootMinus_def (k : ℕ) (x t u m : R) :
    quadRootMinus k x t u m = t * ((k : R) * x - u) - m :=
  rfl

/-- The larger root formula $z = t (k x - u) + m$ associated with `quadParam k x t u = m ^ 2`. -/
def quadRootPlus (k : ℕ) (x t u m : R) : R :=
  t * ((k : R) * x - u) + m

/-- Definitional equality for `quadRootPlus`. -/
theorem quadRootPlus_def (k : ℕ) (x t u m : R) :
    quadRootPlus k x t u m = t * ((k : R) * x - u) + m :=
  rfl

/-- The monic quadratic polynomial $V^2 - 2 t (k x - u) V + 2 u x t$ whose roots are
`quadRootMinus k x t u m` and `quadRootPlus k x t u m` whenever `quadParam k x t u = m ^ 2`. -/
noncomputable def quadPoly (k : ℕ) (x t u : R) : Polynomial R :=
  Polynomial.X ^ 2 - Polynomial.C (2 * t * ((k : R) * x - u)) * Polynomial.X +
    Polynomial.C (2 * u * x * t)

/-- Definitional equality for `quadPoly`. -/
theorem quadPoly_def (k : ℕ) (x t u : R) :
    quadPoly k x t u =
      Polynomial.X ^ 2 - Polynomial.C (2 * t * ((k : R) * x - u)) * Polynomial.X +
        Polynomial.C (2 * u * x * t) :=
  rfl

/-- Viète sum relation: `quadRootMinus k x t u m + quadRootPlus k x t u m = 2 * t * (k * x - u)`. -/
theorem quadRoot_add (k : ℕ) (x t u m : R) :
    quadRootMinus k x t u m + quadRootPlus k x t u m = 2 * t * ((k : R) * x - u) := by
  simp only [quadRootMinus_def, quadRootPlus_def]
  ring

/-- Viète product relation: when `quadParam k x t u = m ^ 2`, the product of `quadRootMinus` and
`quadRootPlus` equals `2 * u * x * t`. -/
theorem quadRoot_mul {k : ℕ} {x t u m : R} (hm : quadParam k x t u = m ^ 2) :
    quadRootMinus k x t u m * quadRootPlus k x t u m = 2 * u * x * t := by
  rw [quadRootMinus_def, quadRootPlus_def]
  rw [quadParam_def] at hm
  linear_combination hm

/-- Symmetry of the two roots around the midpoint `t * (k * x - u)`. -/
theorem quadRoot_symm (k : ℕ) (x t u m : R) :
    quadRootMinus k x t u m - t * ((k : R) * x - u) =
        -(quadRootPlus k x t u m - t * ((k : R) * x - u)) ∧
      quadRootMinus k x t u m + quadRootPlus k x t u m = 2 * t * ((k : R) * x - u) := by
  refine ⟨?_, quadRoot_add k x t u m⟩
  simp only [quadRootMinus_def, quadRootPlus_def]
  ring

/-- Over a characteristic-zero ring with no zero divisors, the two roots coincide if and only if
`m = 0`. -/
theorem quadRoot_eq_iff [CharZero R] [NoZeroDivisors R] (k : ℕ) (x t u m : R) :
    quadRootMinus k x t u m = quadRootPlus k x t u m ↔ m = 0 := by
  rw [quadRootMinus_def, quadRootPlus_def]
  have h2 : (2 : R) ≠ 0 := by norm_num
  constructor
  · intro h
    have hmul : 2 * m = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hmul).resolve_left h2
  · intro h
    simp [h]

/-- Over a characteristic-zero integral domain, when `quadParam k x t u = m ^ 2`, vanishing of
`quadParam` is equivalent to equality of the two roots. -/
theorem quadParam_eq_zero_iff_roots_eq [IsDomain R] [CharZero R]
    {k : ℕ} {x t u m : R} (hm : quadParam k x t u = m ^ 2) :
    quadParam k x t u = 0 ↔ quadRootMinus k x t u m = quadRootPlus k x t u m := by
  rw [hm, sq_eq_zero_iff, quadRoot_eq_iff]

/-- The discriminant of `quadPoly k x t u` equals `4 * quadParam k x t u`. -/
theorem quadPoly_discrim (k : ℕ) (x t u : R) :
    discrim (1 : R) (-2 * t * ((k : R) * x - u)) (2 * u * x * t) = 4 * quadParam k x t u := by
  simp only [discrim, quadParam_def]
  ring

/-- Factorization of `quadPoly k x t u` into linear factors whenever `quadParam k x t u = m ^ 2`. -/
theorem quadPoly_factor {k : ℕ} {x t u m : R} (hm : quadParam k x t u = m ^ 2) :
    quadPoly k x t u =
      (Polynomial.X - Polynomial.C (quadRootMinus k x t u m)) *
        (Polynomial.X - Polynomial.C (quadRootPlus k x t u m)) := by
  have hadd := quadRoot_add k x t u m
  have hmul := quadRoot_mul hm
  rw [quadPoly_def]
  have hfactor :
      (Polynomial.X - Polynomial.C (quadRootMinus k x t u m)) *
          (Polynomial.X - Polynomial.C (quadRootPlus k x t u m)) =
        Polynomial.X ^ 2 -
          Polynomial.C (quadRootMinus k x t u m + quadRootPlus k x t u m) * Polynomial.X +
          Polynomial.C (quadRootMinus k x t u m * quadRootPlus k x t u m) := by
    simp only [map_add, map_mul]
    ring
  rw [hfactor, hadd, hmul]

/-- `quadRootMinus k x t u m` is a root of `quadPoly k x t u` whenever
`quadParam k x t u = m ^ 2`. -/
theorem quadPoly_eval_minus {k : ℕ} {x t u m : R} (hm : quadParam k x t u = m ^ 2) :
    (quadPoly k x t u).eval (quadRootMinus k x t u m) = 0 := by
  rw [quadPoly_factor hm]
  simp

/-- `quadRootPlus k x t u m` is a root of `quadPoly k x t u` whenever
`quadParam k x t u = m ^ 2`. -/
theorem quadPoly_eval_plus {k : ℕ} {x t u m : R} (hm : quadParam k x t u = m ^ 2) :
    (quadPoly k x t u).eval (quadRootPlus k x t u m) = 0 := by
  rw [quadPoly_factor hm]
  simp

/-- Over an integral domain, the root multiset of `quadPoly k x t u` is
`{quadRootMinus k x t u m, quadRootPlus k x t u m}` whenever `quadParam k x t u = m ^ 2`. -/
theorem quadPoly_roots_eq [IsDomain R] {k : ℕ} {x t u m : R} (hm : quadParam k x t u = m ^ 2) :
    (quadPoly k x t u).roots = {quadRootMinus k x t u m, quadRootPlus k x t u m} := by
  have hne :
      (Polynomial.X - Polynomial.C (quadRootMinus k x t u m)) *
          (Polynomial.X - Polynomial.C (quadRootPlus k x t u m)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  rw [quadPoly_factor hm, Polynomial.roots_mul hne,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

end CommRing

/-! ### General field decomposition lemma -/

section Field

variable {F : Type*} [Field F] [NeZero (2 : F)]

/-- In a field of characteristic not `2`, if `u`, `x`, and `t` are nonzero and
`quadParam k x t u = m ^ 2`, then `quadRootMinus k x t u m` is nonzero. -/
theorem quadRootMinus_ne_zero_of_quadParam {k : ℕ} {x t u m : F}
    (hu : u ≠ 0) (hx : x ≠ 0) (ht : t ≠ 0) (hm : quadParam k x t u = m ^ 2) :
    quadRootMinus k x t u m ≠ 0 := by
  have hmul := quadRoot_mul hm
  have hprod : 2 * u * x * t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (NeZero.ne (2 : F)) hu) hx) ht
  intro h0
  rw [h0, zero_mul] at hmul
  exact hprod hmul.symm

/-- In a field of characteristic not `2`, if `u`, `x`, and `t` are nonzero and
`quadParam k x t u = m ^ 2`, then `quadRootPlus k x t u m` is nonzero. -/
theorem quadRootPlus_ne_zero_of_quadParam {k : ℕ} {x t u m : F}
    (hu : u ≠ 0) (hx : x ≠ 0) (ht : t ≠ 0) (hm : quadParam k x t u = m ^ 2) :
    quadRootPlus k x t u m ≠ 0 := by
  have hmul := quadRoot_mul hm
  have hprod : 2 * u * x * t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (NeZero.ne (2 : F)) hu) hx) ht
  intro h0
  rw [h0, mul_zero] at hmul
  exact hprod hmul.symm

/-- General field decomposition lemma: in any field `F` with `2 ≠ 0`, whenever `u, x, t ≠ 0` and
`quadParam k x t u = m ^ 2`, the roots `y = quadRootMinus k x t u m` and
`z = quadRootPlus k x t u m` are nonzero and satisfy `(k : F) / u = 1 / x + 1 / y + 1 / z`. -/
theorem field_decomp_of_quadParam {k : ℕ} {x t u m : F}
    (hu : u ≠ 0) (hx : x ≠ 0) (ht : t ≠ 0) (hm : quadParam k x t u = m ^ 2) :
    quadRootMinus k x t u m ≠ 0 ∧ quadRootPlus k x t u m ≠ 0 ∧
      (k : F) / u =
        1 / x + 1 / quadRootMinus k x t u m + 1 / quadRootPlus k x t u m := by
  have hy := quadRootMinus_ne_zero_of_quadParam hu hx ht hm
  have hz := quadRootPlus_ne_zero_of_quadParam hu hx ht hm
  refine ⟨hy, hz, ?_⟩
  have hadd := quadRoot_add k x t u m
  have hmul := quadRoot_mul hm
  field_simp
  linear_combination ((k : F) * x - u) * hmul - u * x * hadd

end Field

/-! ### Discrete Egyptian fraction parametrization and conjecture bridges -/

/-- A pair `(k, n)` admits an **integer quadratic parametrization** if there exist positive integers
`x, t > 0` with `n < k * x` and `m : ℕ` such that `quadParam k (x : ℤ) t n = (m : ℤ) ^ 2`. -/
def HasIntQuadRep (k n : ℕ) : Prop :=
  ∃ x t m : ℕ, 0 < x ∧ 0 < t ∧ n < k * x ∧ quadParam k (x : ℤ) (t : ℤ) (n : ℤ) = (m : ℤ) ^ 2

/-- Definitional equality for `HasIntQuadRep`. -/
theorem hasIntQuadRep_def (k n : ℕ) :
    HasIntQuadRep k n =
      (∃ x t m : ℕ, 0 < x ∧ 0 < t ∧ n < k * x ∧
        quadParam k (x : ℤ) (t : ℤ) (n : ℤ) = (m : ℤ) ^ 2) :=
  rfl

/-- Unfolding equivalence for `HasIntQuadRep`. -/
theorem hasIntQuadRep_iff {k n : ℕ} :
    HasIntQuadRep k n ↔
      ∃ x t m : ℕ, 0 < x ∧ 0 < t ∧ n < k * x ∧
        quadParam k (x : ℤ) (t : ℤ) (n : ℤ) = (m : ℤ) ^ 2 :=
  Iff.rfl

/-- When `0 < n, x, t`, `n < k * x`, and `quadParam k (x : ℤ) t n = (m : ℤ) ^ 2`, both roots
`quadRootMinus k (x : ℤ) t n m` and `quadRootPlus k (x : ℤ) t n m` are strictly positive. -/
theorem quadRoot_pos_of_quadParam {k n x t m : ℕ}
    (hn : 0 < n) (hx : 0 < x) (ht : 0 < t) (hnkx : n < k * x)
    (hm : quadParam k (x : ℤ) t n = (m : ℤ) ^ 2) :
    0 < quadRootMinus k (x : ℤ) t n m ∧ 0 < quadRootPlus k (x : ℤ) t n m := by
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  have hxZ : (0 : ℤ) < x := by exact_mod_cast hx
  have htZ : (0 : ℤ) < t := by exact_mod_cast ht
  have hnkxZ : (n : ℤ) < (k : ℤ) * x := by exact_mod_cast hnkx
  have hm_nonneg : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have hmid_pos : 0 < (t : ℤ) * ((k : ℤ) * x - n) := mul_pos htZ (by omega)
  have hsq_lt : (m : ℤ) ^ 2 < ((t : ℤ) * ((k : ℤ) * x - n)) ^ 2 := by
    have hprod_pos : 0 < 2 * (n : ℤ) * x * t := by positivity
    rw [← hm, quadParam_def]
    linear_combination hprod_pos
  have hm_lt : (m : ℤ) < (t : ℤ) * ((k : ℤ) * x - n) := by nlinarith
  rw [quadRootMinus_def, quadRootPlus_def]
  exact ⟨by omega, by omega⟩

/-- Explicit rational-fraction decomposition produced by a positive integer solution to
`quadParam k (x : ℤ) t n = (m : ℤ) ^ 2` with `n < k * x`. -/
theorem egyptian_formula_of_quadParam {k n x t m : ℕ}
    (hn : 0 < n) (hx : 0 < x) (ht : 0 < t) (hnkx : n < k * x)
    (hm : quadParam k (x : ℤ) t n = (m : ℤ) ^ 2) :
    0 < quadRootMinus k (x : ℤ) t n m ∧ 0 < quadRootPlus k (x : ℤ) t n m ∧
      (k : ℚ) / n =
        1 / x + 1 / ((quadRootMinus k (x : ℤ) t n m : ℤ) : ℚ) +
          1 / ((quadRootPlus k (x : ℤ) t n m : ℤ) : ℚ) := by
  have hpos := quadRoot_pos_of_quadParam hn hx ht hnkx hm
  refine ⟨hpos.1, hpos.2, ?_⟩
  have hmQ : quadParam k (x : ℚ) t n = (m : ℚ) ^ 2 := by
    rw [quadParam_def] at hm ⊢
    exact_mod_cast hm
  have hdecomp := field_decomp_of_quadParam
    (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr hx.ne')
    (Nat.cast_ne_zero.mpr ht.ne') hmQ
  have hyQ :
      ((quadRootMinus k (x : ℤ) t n m : ℤ) : ℚ) = quadRootMinus k (x : ℚ) t n m := by
    simp only [quadRootMinus_def]
    push_cast
    rfl
  have hzQ :
      ((quadRootPlus k (x : ℤ) t n m : ℤ) : ℚ) = quadRootPlus k (x : ℚ) t n m := by
    simp only [quadRootPlus_def]
    push_cast
    rfl
  simpa only [hyQ, hzQ] using hdecomp.2.2

/-- Soundness for explicit parameters: any positive integer solution `(x, t, m)` with `n < k * x`
and `quadParam k (x : ℤ) t n = (m : ℤ) ^ 2` yields a three-term Egyptian fraction representation of
`k / n`. -/
theorem hasThreeTermEgyptianRep_of_quadParam {k n x t m : ℕ}
    (hn : 0 < n) (hx : 0 < x) (ht : 0 < t) (hnkx : n < k * x)
    (hm : quadParam k (x : ℤ) t n = (m : ℤ) ^ 2) : PaperLib.Nat.HasThreeTermEgyptianRep k n := by
  obtain ⟨hy_pos, hz_pos, hrat⟩ := egyptian_formula_of_quadParam hn hx ht hnkx hm
  let y : ℕ := (quadRootMinus k (x : ℤ) t n m).toNat
  let z : ℕ := (quadRootPlus k (x : ℤ) t n m).toNat
  have hyZ : (y : ℤ) = quadRootMinus k (x : ℤ) t n m := Int.toNat_of_nonneg hy_pos.le
  have hzZ : (z : ℤ) = quadRootPlus k (x : ℤ) t n m := Int.toNat_of_nonneg hz_pos.le
  have hy_nat : 0 < y := by omega
  have hz_nat : 0 < z := by omega
  refine PaperLib.Nat.hasThreeTermEgyptianRep_of_rat x y z hn hx hy_nat hz_nat ?_
  have hyQ : (y : ℚ) = ((quadRootMinus k (x : ℤ) t n m : ℤ) : ℚ) := by
    rw [← hyZ, Int.cast_natCast]
  have hzQ : (z : ℚ) = ((quadRootPlus k (x : ℤ) t n m : ℤ) : ℚ) := by
    rw [← hzZ, Int.cast_natCast]
  rw [hyQ, hzQ]
  exact hrat

/-- Soundness theorem: any integer quadratic representation `HasIntQuadRep k n` with `0 < n` yields
`PaperLib.Nat.HasThreeTermEgyptianRep k n`. -/
theorem hasThreeTermEgyptianRep_of_intQuadRep {k n : ℕ} (hn : 0 < n)
    (h : HasIntQuadRep k n) : PaperLib.Nat.HasThreeTermEgyptianRep k n := by
  rcases h with ⟨x, t, m, hx, ht, hnkx, hm⟩
  exact hasThreeTermEgyptianRep_of_quadParam hn hx ht hnkx hm

/-- The positivity constraint `n < k * x` follows automatically from any positive cleared Egyptian
equation `k * x * y * z = n * (y * z + x * z + x * y)`. -/
theorem lt_mul_of_egyptian_eq {k n x y z : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : k * x * y * z = n * (y * z + x * z + x * y)) : n < k * x := by
  have hyz : 0 < y * z := Nat.mul_pos hy hz
  have hlt : n * (y * z) < (k * x) * (y * z) := by
    have hrem : 0 < n * x * z + n * x * y := by positivity
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Exact characterization of `HasIntQuadRep k n` for `0 < n`: a pair `(k, n)` admits an integer
quadratic representation if and only if there exist positive `x, y, z` representing `k / n` such
that `2 * (k * x - n)` divides `y + z`. -/
theorem hasIntQuadRep_iff_exists_even_ratio {k n : ℕ} (hn : 0 < n) :
    HasIntQuadRep k n ↔
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        k * x * y * z = n * (y * z + x * z + x * y) ∧ (2 * (k * x - n)) ∣ (y + z) := by
  constructor
  · rintro ⟨x, t, m, hx, ht, hnkx, hm⟩
    obtain ⟨hy_pos, hz_pos, hrat⟩ := egyptian_formula_of_quadParam hn hx ht hnkx hm
    let y : ℕ := (quadRootMinus k (x : ℤ) t n m).toNat
    let z : ℕ := (quadRootPlus k (x : ℤ) t n m).toNat
    have hyZ : (y : ℤ) = quadRootMinus k (x : ℤ) t n m := Int.toNat_of_nonneg hy_pos.le
    have hzZ : (z : ℤ) = quadRootPlus k (x : ℤ) t n m := Int.toNat_of_nonneg hz_pos.le
    have hy_nat : 0 < y := by omega
    have hz_nat : 0 < z := by omega
    have heq_nat : k * x * y * z = n * (y * z + x * z + x * y) := by
      have hyQ : (y : ℚ) = ((quadRootMinus k (x : ℤ) t n m : ℤ) : ℚ) := by
        rw [← hyZ, Int.cast_natCast]
      have hzQ : (z : ℚ) = ((quadRootPlus k (x : ℤ) t n m : ℤ) : ℚ) := by
        rw [← hzZ, Int.cast_natCast]
      have hrat' : (k : ℚ) / n = 1 / x + 1 / y + 1 / z := by rwa [hyQ, hzQ]
      have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hxQ : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
      have hyQ0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy_nat.ne'
      have hzQ0 : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz_nat.ne'
      field_simp at hrat'
      exact_mod_cast (by linear_combination hrat' :
        (k : ℚ) * x * y * z = n * (y * z + x * z + x * y))
    refine ⟨x, y, z, hx, hy_nat, hz_nat, heq_nat, ⟨t, ?_⟩⟩
    have hsumZ : (y : ℤ) + z = 2 * (t : ℤ) * ((k : ℤ) * x - n) := by
      rw [hyZ, hzZ]
      exact quadRoot_add k (x : ℤ) t n m
    zify [hnkx.le]
    linear_combination hsumZ
  · rintro ⟨x, y, z, hx, hy, hz, heq, ⟨t, ht_eq⟩⟩
    have hnkx : n < k * x := lt_mul_of_egyptian_eq hn hx hy hz heq
    have ht_pos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · omega
      · exact ht
    have hsumZ : (y : ℤ) + z = 2 * (t : ℤ) * ((k : ℤ) * x - n) := by
      have hcast : ((y + z : ℕ) : ℤ) = ((2 * (k * x - n) * t : ℕ) : ℤ) := by
        exact_mod_cast ht_eq
      zify [hnkx.le] at hcast
      linear_combination hcast
    have heqZ : (k : ℤ) * x * y * z = n * (y * z + x * z + x * y) := by
      exact_mod_cast heq
    have hprod_factor :
        ((k : ℤ) * x - n) * ((y : ℤ) * z - 2 * n * x * t) = 0 := by
      linear_combination heqZ + (n : ℤ) * x * hsumZ
    have hkx_ne : (k : ℤ) * x - n ≠ 0 := by
      have hnkxZ : (n : ℤ) < (k : ℤ) * x := by exact_mod_cast hnkx
      omega
    have hprodZ : (y : ℤ) * z = 2 * (n : ℤ) * x * t := by
      have h0 := (mul_eq_zero.mp hprod_factor).resolve_left hkx_ne
      omega
    let d : ℤ := (y : ℤ) - (t : ℤ) * ((k : ℤ) * x - n)
    refine ⟨x, t, d.natAbs, hx, ht_pos, hnkx, ?_⟩
    have hd_sq : ((d.natAbs : ℤ) ^ 2) = d ^ 2 := Int.natAbs_sq d
    rw [hd_sq, quadParam_def]
    dsimp only [d]
    linear_combination -(y : ℤ) * hsumZ + hprodZ

/-- Conditional bridge to the Erdős–Straus conjecture: if every `n ≥ 2` admits an integer
quadratic representation for `k = 4`, then `Nat.ErdosStrausConjecture` holds. -/
theorem erdosStrausConjecture_of_forall_hasIntQuadRep
    (h : ∀ n : ℕ, 2 ≤ n → HasIntQuadRep 4 n) : PaperLib.Nat.ErdosStrausConjecture := by
  rw [PaperLib.Nat.erdosStrausConjecture_iff_hasThreeTermEgyptianRep]
  intro n hn
  exact hasThreeTermEgyptianRep_of_intQuadRep (by omega) (h n hn)

/-- Prime-denominator conditional bridge to `PaperLib.Nat.ErdosStrausConjecture`: if every prime
`p` admits an integer quadratic representation for `k = 4`, then
`PaperLib.Nat.ErdosStrausConjecture` holds. -/
theorem erdosStrausConjecture_of_forall_prime_hasIntQuadRep
    (h : ∀ p : ℕ, p.Prime → HasIntQuadRep 4 p) : PaperLib.Nat.ErdosStrausConjecture := by
  rw [PaperLib.Nat.erdosStrausConjecture_iff_prime_hasThreeTermEgyptianRep]
  intro p hp
  exact hasThreeTermEgyptianRep_of_intQuadRep hp.pos (h p hp)

/-- Threshold bridge to `PaperLib.Nat.SierpinskiConjecture`: if `5 / n` admits a three-term
Egyptian representation for `2 ≤ n < N₀` and `HasIntQuadRep 5 n` holds for all `n ≥ N₀`, then
`PaperLib.Nat.SierpinskiConjecture` holds (an explicit threshold `N₀` or exception guard is
necessary since `¬ HasIntQuadRep 5 2`). -/
theorem sierpinskiConjecture_of_threshold_hasIntQuadRep {N₀ : ℕ}
    (hsmall : ∀ n : ℕ, 2 ≤ n → n < N₀ → PaperLib.Nat.HasThreeTermEgyptianRep 5 n)
    (hlarge : ∀ n : ℕ, N₀ ≤ n → HasIntQuadRep 5 n) : PaperLib.Nat.SierpinskiConjecture := by
  rw [PaperLib.Nat.sierpinskiConjecture_iff]
  intro n hn
  rcases lt_or_ge n N₀ with hlt | hge
  · exact hsmall n hn hlt
  · exact hasThreeTermEgyptianRep_of_intQuadRep (by omega) (hlarge n hge)

/-- Conditional bridge to `PaperLib.Nat.SchinzelEgyptianConjecture`: if for every `k ≥ 4` there is
a threshold `N₀` above which `HasIntQuadRep k n` holds, then
`PaperLib.Nat.SchinzelEgyptianConjecture` holds. -/
theorem schinzelEgyptianConjecture_of_forall_hasIntQuadRep
    (h : ∀ k : ℕ, 4 ≤ k → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → HasIntQuadRep k n) :
    PaperLib.Nat.SchinzelEgyptianConjecture := by
  rw [PaperLib.Nat.schinzelEgyptianConjecture_iff]
  intro k hk
  obtain ⟨N₀, hN₀⟩ := h k hk
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  exact hasThreeTermEgyptianRep_of_intQuadRep (by omega) (hN₀ n (le_trans (le_max_left _ _) hn))

/-! ### Admissible domain and its local monotonicity, positivity, and convergence properties -/

/-- The admissible domain $\mathcal{D}_{x,t}^{(k)}$ of natural numbers `n ≥ N₁ ≥ 2` satisfying
`n < k * x` and `2 * n * x ≤ t * (k * x - n) ^ 2`. -/
def admissibleDomain (k N₁ x t : ℕ) : Set ℕ :=
  {n | 2 ≤ N₁ ∧ N₁ ≤ n ∧ n < k * x ∧ 2 * n * x ≤ t * (k * x - n) ^ 2}

/-- Definitional equality for `admissibleDomain`. -/
theorem admissibleDomain_def (k N₁ x t : ℕ) :
    admissibleDomain k N₁ x t =
      {n | 2 ≤ N₁ ∧ N₁ ≤ n ∧ n < k * x ∧ 2 * n * x ≤ t * (k * x - n) ^ 2} :=
  rfl

/-- Membership characterization for `admissibleDomain`. -/
@[simp, grind =]
theorem mem_admissibleDomain_iff {k N₁ x t n : ℕ} :
    n ∈ admissibleDomain k N₁ x t ↔
      2 ≤ N₁ ∧ N₁ ≤ n ∧ n < k * x ∧ 2 * n * x ≤ t * (k * x - n) ^ 2 :=
  Iff.rfl

/-- Equivalence between the cleared natural-number inequality and the real inequality
$2 n x / (k x - n)^2 \le t$ whenever `n < k * x`. -/
theorem nat_mul_le_iff_real_div_le {k x t n : ℕ} (hn : n < k * x) :
    2 * n * x ≤ t * (k * x - n) ^ 2 ↔
      2 * (n : ℝ) * x / ((k : ℝ) * x - n) ^ 2 ≤ t := by
  have hposR : (0 : ℝ) < ((k : ℝ) * x - n) ^ 2 := by
    have hsub : (0 : ℝ) < (k : ℝ) * x - n := by
      have h : (n : ℝ) < (k : ℝ) * x := by exact_mod_cast hn
      linarith
    exact sq_pos_of_pos hsub
  rw [div_le_iff₀ hposR]
  have hsub_cast : (((k * x - n : ℕ) : ℝ)) = (k : ℝ) * x - n := by
    rw [Nat.cast_sub hn.le, Nat.cast_mul]
  constructor
  · intro h
    have hR : 2 * (n : ℝ) * x ≤ (t : ℝ) * ((k * x - n : ℕ) : ℝ) ^ 2 := by exact_mod_cast h
    rw [hsub_cast] at hR
    linarith [mul_comm (t : ℝ) (((k : ℝ) * x - n) ^ 2)]
  · intro h
    have hR : 2 * (n : ℝ) * x ≤ (t : ℝ) * ((k * x - n : ℕ) : ℝ) ^ 2 := by
      rw [hsub_cast]
      linarith [mul_comm (((k : ℝ) * x - n) ^ 2) (t : ℝ)]
    exact_mod_cast hR

/-- Real-division characterization of `admissibleDomain`. -/
theorem mem_admissibleDomain_iff_real {k N₁ x t n : ℕ} :
    n ∈ admissibleDomain k N₁ x t ↔
      2 ≤ N₁ ∧ N₁ ≤ n ∧ n < k * x ∧ 2 * (n : ℝ) * x / ((k : ℝ) * x - n) ^ 2 ≤ t := by
  rw [mem_admissibleDomain_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hn ↦ ?_
  exact nat_mul_le_iff_real_div_le hn

/-- Strict decrease on `admissibleDomain`: for fixed `0 < x` and `0 < t`, the integer function
`n ↦ quadParam k (x : ℤ) t n` is strictly antitone on `admissibleDomain k N₁ x t`. -/
theorem quadParam_strictAntiOn_admissibleDomain {k N₁ x t : ℕ} (hx : 0 < x) (ht : 0 < t) :
    StrictAntiOn (fun n : ℕ ↦ quadParam k (x : ℤ) t n) (admissibleDomain k N₁ x t) := by
  intro n₂ hn₂ n₁ hn₁ hlt
  rw [mem_admissibleDomain_iff] at hn₁ hn₂
  have h1 : (n₁ : ℤ) < (k : ℤ) * x := by exact_mod_cast hn₁.2.2.1
  have h2 : (n₂ : ℤ) < (k : ℤ) * x := by exact_mod_cast hn₂.2.2.1
  have hltZ : (n₂ : ℤ) < n₁ := by exact_mod_cast hlt
  have hxZ : (0 : ℤ) < x := by exact_mod_cast hx
  have htZ : (0 : ℤ) < t := by exact_mod_cast ht
  have hdiff :
      quadParam k (x : ℤ) t n₂ - quadParam k (x : ℤ) t n₁ =
        ((n₁ : ℤ) - n₂) * t * (t * (2 * (k : ℤ) * x - n₁ - n₂) + 2 * x) := by
    simp only [quadParam_def]
    ring
  have hpos :
      0 < ((n₁ : ℤ) - n₂) * t * (t * (2 * (k : ℤ) * x - n₁ - n₂) + 2 * x) := by
    have hsum : 0 < 2 * (k : ℤ) * x - n₁ - n₂ := by linarith [h1, h2]
    have hterm : 0 < t * (2 * (k : ℤ) * x - n₁ - n₂) + 2 * x := by nlinarith
    exact mul_pos (mul_pos (by omega) htZ) hterm
  linarith

/-- Positivity on `admissibleDomain`: for every `n ∈ admissibleDomain k N₁ x t`,
`0 ≤ quadParam k (x : ℤ) t n`. -/
theorem quadParam_nonneg_of_mem_admissibleDomain {k N₁ x t n : ℕ}
    (hn : n ∈ admissibleDomain k N₁ x t) : 0 ≤ quadParam k (x : ℤ) t n := by
  rw [mem_admissibleDomain_iff] at hn
  have hnkx : n < k * x := hn.2.2.1
  have hineq : 2 * n * x ≤ t * (k * x - n) ^ 2 := hn.2.2.2
  have hineqZ : 2 * (n : ℤ) * x ≤ (t : ℤ) * ((k : ℤ) * x - n) ^ 2 := by
    have h := (Int.ofNat_le.mpr hineq)
    zify [hnkx.le] at h
    exact h
  have htZ : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  rw [quadParam_def]
  nlinarith

/-- Finiteness of `admissibleDomain k N₁ x t` (as a subset of `{n | n < k * x}`). -/
theorem finite_admissibleDomain (k N₁ x t : ℕ) : (admissibleDomain k N₁ x t).Finite := by
  refine (Set.finite_Iio (k * x)).subset fun n hn ↦ ?_
  exact (mem_admissibleDomain_iff.mp hn).2.2.1

/-- Minimum attainment on a nonempty admissible domain: when `admissibleDomain k N₁ x t` is
nonempty, it possesses a greatest element `n₀`, and `quadParam k (x : ℤ) t` attains its minimum
value on the domain at `n₀`. -/
theorem exists_min_quadParam_admissibleDomain {k N₁ x t : ℕ}
    (hD : (admissibleDomain k N₁ x t).Nonempty) :
    ∃ n₀ ∈ admissibleDomain k N₁ x t,
      (∀ n ∈ admissibleDomain k N₁ x t, n ≤ n₀) ∧
        ∀ n ∈ admissibleDomain k N₁ x t,
          quadParam k (x : ℤ) t n₀ ≤ quadParam k (x : ℤ) t n := by
  classical
  have hfin := finite_admissibleDomain k N₁ x t
  let S : Finset ℕ := hfin.toFinset
  have hS : S.Nonempty := hD.imp fun n hn ↦ hfin.mem_toFinset.mpr hn
  let n₀ : ℕ := S.max' hS
  have hn₀ : n₀ ∈ admissibleDomain k N₁ x t := hfin.mem_toFinset.mp (S.max'_mem hS)
  have hn₀_mem := mem_admissibleDomain_iff.mp hn₀
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exfalso
      have : n₀ < 0 := by simpa using hn₀_mem.2.2.1
      omega
    · exact hx
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exfalso
      have h0 : 2 * n₀ * x ≤ 0 := by simpa using hn₀_mem.2.2.2
      have hpos : 0 < 2 * n₀ * x := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hx
      omega
    · exact ht
  refine ⟨n₀, hn₀, fun n hn ↦ S.le_max' n (hfin.mem_toFinset.mpr hn), fun n hn ↦ ?_⟩
  have hle : n ≤ n₀ := S.le_max' n (hfin.mem_toFinset.mpr hn)
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (quadParam_strictAntiOn_admissibleDomain hx ht hn hn₀ hlt).le

/-- Zero-at-maximum characterization: if `0 < x`, `0 < t`, `n₀ ∈ admissibleDomain k N₁ x t`, and
`quadParam k (x : ℤ) t n₀ = 0`, then `n₀` is the greatest element of `admissibleDomain k N₁ x t`. -/
theorem eq_max_of_mem_admissibleDomain_of_quadParam_eq_zero {k N₁ x t n₀ : ℕ}
    (hx : 0 < x) (ht : 0 < t) (hn₀ : n₀ ∈ admissibleDomain k N₁ x t)
    (hzero : quadParam k (x : ℤ) t n₀ = 0) :
    ∀ n ∈ admissibleDomain k N₁ x t, n ≤ n₀ := by
  intro n hn
  by_contra hnot
  have hlt : n₀ < n := Nat.lt_of_not_le hnot
  have hltF := quadParam_strictAntiOn_admissibleDomain hx ht hn₀ hn hlt
  have hnonneg := quadParam_nonneg_of_mem_admissibleDomain hn
  linarith

/-- Non-vacuity witness for `admissibleDomain`: for `(k, N₁, x, t) = (4, 2, 2, 1)`, the domain
contains `2, 3, 4` with maximum `4`, where `quadParam 4 (2 : ℤ) 1 4 = 0`. -/
theorem admissibleDomain_four_two_two_one_witness :
    2 ∈ admissibleDomain 4 2 2 1 ∧ 4 ∈ admissibleDomain 4 2 2 1 ∧
      quadParam 4 (2 : ℤ) 1 4 = 0 ∧
        (∀ n ∈ admissibleDomain 4 2 2 1, n ≤ 4) ∧ HasIntQuadRep 4 4 := by
  have h2 : 2 ∈ admissibleDomain 4 2 2 1 := by
    rw [mem_admissibleDomain_iff]
    omega
  have h4 : 4 ∈ admissibleDomain 4 2 2 1 := by
    rw [mem_admissibleDomain_iff]
    omega
  have hzero : quadParam 4 (2 : ℤ) 1 4 = 0 := by norm_num [quadParam_def]
  have hmax := eq_max_of_mem_admissibleDomain_of_quadParam_eq_zero (by omega) (by omega) h4 hzero
  refine ⟨h2, h4, hzero, hmax, 2, 1, 0, by omega, by omega, by omega, ?_⟩
  simpa using hzero

/-! ### Section 1 boundary counterexamples -/

/-- Stronger impossibility at `(k, n) = (5, 2)`: for all `x, t > 0` and `m : ℕ`,
`quadParam 5 (x : ℤ) t 2 ≠ (m : ℤ) ^ 2` because `quadParam 5 (x : ℤ) t 2` always lies strictly
between `(t * (5 * x - 2) - 1) ^ 2` and `(t * (5 * x - 2)) ^ 2`. -/
theorem quadParam_five_two_ne_sq (x t m : ℕ) (hx : 0 < x) (ht : 0 < t) :
    quadParam 5 (x : ℤ) t 2 ≠ (m : ℤ) ^ 2 := by
  intro hm
  let A : ℤ := (t : ℤ) * (5 * (x : ℤ) - 2)
  have hxZ : (1 : ℤ) ≤ x := by exact_mod_cast hx
  have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hA : 3 ≤ A := by
    dsimp only [A]
    nlinarith
  have hlt : quadParam 5 (x : ℤ) t 2 < A ^ 2 := by
    simp only [quadParam_def, Nat.cast_ofNat]
    dsimp only [A]
    nlinarith
  have hgt : (A - 1) ^ 2 < quadParam 5 (x : ℤ) t 2 := by
    simp only [quadParam_def, Nat.cast_ofNat]
    have hdiff :
        (t : ℤ) ^ 2 * (5 * (x : ℤ) - 2) ^ 2 - 2 * 2 * x * t - (A - 1) ^ 2 =
          (6 * (x : ℤ) - 4) * t - 1 := by
      dsimp only [A]
      ring
    have hpos : 0 < (6 * (x : ℤ) - 4) * t - 1 := by nlinarith
    linarith
  have hm_nonneg : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  rw [hm] at hlt hgt
  have hm_lt : (m : ℤ) < A := by nlinarith
  have hm_le : (m : ℤ) ≤ A - 1 := by omega
  have hsq_le : (m : ℤ) ^ 2 ≤ (A - 1) ^ 2 := by nlinarith
  omega

/-- Counterexample to the converse of integer quadratic representability in Section 1:
`5 / 2 = 1 / 1 + 1 / 1 + 1 / 2` witnesses `Nat.HasThreeTermEgyptianRep 5 2`, whereas
`¬ HasIntQuadRep 5 2`. -/
theorem hasThreeTermEgyptianRep_five_two_and_not_hasIntQuadRep :
    PaperLib.Nat.HasThreeTermEgyptianRep 5 2 ∧ ¬ HasIntQuadRep 5 2 := by
  refine ⟨PaperLib.Nat.hasThreeTermEgyptianRep_of_eq 1 1 2 (by omega) (by omega) (by omega)
    (by omega) (by norm_num), ?_⟩
  rintro ⟨x, t, m, hx, ht, _, hm⟩
  exact quadParam_five_two_ne_sq x t m hx ht hm

/-- Necessity of `n < k * x` for positive roots: at `(k, n, x, t, m) = (4, 6, 1, 4, 4)` we have
`quadParam 4 (1 : ℤ) 4 6 = (4 : ℤ) ^ 2`, yet both `quadRootMinus` and `quadRootPlus` are strictly
negative. -/
theorem quadParam_four_one_four_six_neg_roots :
    quadParam 4 (1 : ℤ) 4 6 = (4 : ℤ) ^ 2 ∧
      quadRootMinus 4 (1 : ℤ) 4 6 4 < 0 ∧ quadRootPlus 4 (1 : ℤ) 4 6 4 < 0 := by
  refine ⟨by norm_num [quadParam_def], by norm_num [quadRootMinus_def],
    by norm_num [quadRootPlus_def]⟩

end Papers.arxiv_2602_21112
