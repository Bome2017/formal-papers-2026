module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddie Illingworth, Raphael Steiner,
   "Disproof of the dominating Hadwiger conjecture", arXiv:2609.35361,
   https://arxiv.org/abs/2609.35361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Generated
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The Tits Automorphism and Bivariate Root Counting over `𝔽_{2^{2h+1}}`

This module formalizes the field-theoretic and bivariate polynomial infrastructure underlying the
Suzuki--Tits graph construction over `𝔽_q` with `q = 2^{2h + 1}` (`h : ℕ`):

1. **The Tits automorphism**: `titsAutomorphism h : GaloisField 2 (2 * h + 1) ≃+* ...` given by
   `x ↦ x ^ 2 ^ (h + 1)` with inverse `x ↦ x ^ 2 ^ h`, squaring to Frobenius `x ↦ x ^ 2`,
   bijectivity of `x ↦ x ^ (σ - 1)` and `x ↦ x ^ (σ + 1)`, and the non-existence of solutions to
   `σ(a) + a + 1 = 0` in `𝔽_q`.
2. **The bivariate Tits operator**: `titsStar h` sending `P(X₀, X₁) = ∑ c_{ij} X₀^i X₁^j` to
   `P*(X₀, X₁) = ∑ σ(c_{ij}) X₀^{2j} X₁^i`, satisfying `(P*)* = P^2`, `deg P* ≤ 2 deg P`, and
   `P*(s, σ(s)) = σ(P(s, σ(s)))`.
3. **Breuillard--Green--Tao root counting**: for every non-zero bivariate polynomial
   `F ∈ 𝔽_q[X₀, X₁]` of total degree at most `d`, there are at most `2d^2` elements `t ∈ 𝔽_q`
   with `F(t, σ(t)) = 0`.
4. **Bivariate UFD factorization**: extracting the greatest common divisor `H` of two bivariate
   polynomials `E, Δ ∈ K[X₀, X₁]` (`Δ ≠ 0`) to obtain `E = H * M`, `Δ = H * N` with `N ≠ 0` and
   `M, N` relatively prime.

## Main declarations

- `Papers.arxiv_2609_35361.titsPow`, `Papers.arxiv_2609_35361.titsAutomorphism`: the Tits
  exponent `2 ^ (h + 1)` and ring automorphism on `GaloisField 2 (2 * h + 1)`.
- `Papers.arxiv_2609_35361.pow_titsSubOne_titsAddOne`,
  `Papers.arxiv_2609_35361.pow_titsAddOne_titsSubOne`,
  `Papers.arxiv_2609_35361.pow_titsSubOne_bijective`,
  `Papers.arxiv_2609_35361.pow_titsAddOne_bijective`,
  `Papers.arxiv_2609_35361.pow_titsSubOne_inj`,
  `Papers.arxiv_2609_35361.pow_titsAddOne_inj`,
  `Papers.arxiv_2609_35361.pow_titsSubOne_eq_one_iff`: mutual inverse power identities,
  bijectivity, and injectivity for `σ - 1` and `σ + 1`.
- `Papers.arxiv_2609_35361.titsAutomorphism_add_self_add_one_ne_zero`: `σ(a) + a + 1 ≠ 0` for
  all `a : GaloisField 2 (2 * h + 1)`.
- `Papers.arxiv_2609_35361.titsStar`, `Papers.arxiv_2609_35361.titsStar_titsStar`,
  `Papers.arxiv_2609_35361.totalDegree_titsStar_le`,
  `Papers.arxiv_2609_35361.eval_titsStar_pair`: the bivariate Tits endomorphism on
  `MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))` and its core identities.
- `Papers.arxiv_2609_35361.not_dvd_titsStar_of_irreducible`,
  `Papers.arxiv_2609_35361.isRelPrime_titsStar_of_irreducible`,
  `Papers.arxiv_2609_35361.natCard_roots_tits_pair_le`,
  `Papers.arxiv_2609_35361.card_roots_tits_pair_le`: the `2d^2` root bound on `(t, σ(t))`.
- `Papers.arxiv_2609_35361.exists_gcd_factorization_mvPolynomial`: bivariate GCD extraction.

## Source correspondence

- `main.tex`, Appendix A:
  - `\label{lem:poly}`: `natCard_roots_tits_pair_le`, `card_roots_tits_pair_le`.
  - `\label{lem:suzukitits}` (preliminaries and Case 2 of part (g)): `titsAutomorphism`,
    `pow_titsSubOne_titsAddOne`, `pow_titsAddOne_titsSubOne`, `pow_titsSubOne_bijective`,
    `pow_titsAddOne_bijective`, `pow_titsSubOne_eq_one_iff`,
    `titsAutomorphism_add_self_add_one_ne_zero`, `titsStar`,
    `exists_gcd_factorization_mvPolynomial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35361

/-! ### 1. The Tits exponent and automorphism on `𝔽_{2^{2h+1}}` -/

/-- The Tits exponent `σ = 2 ^ (h + 1)` associated with `GaloisField 2 (2 * h + 1)`. -/
@[expose] def titsPow (h : ℕ) : ℕ := 2 ^ (h + 1)

/-- Definitional unfolding of `titsPow`. -/
theorem titsPow_def (h : ℕ) : titsPow h = 2 ^ (h + 1) := rfl

/-- The Tits exponent `2 ^ (h + 1)` is at least `2`. -/
theorem two_le_titsPow (h : ℕ) : 2 ≤ titsPow h := by
  rw [titsPow_def]
  exact Nat.le_self_pow (Nat.succ_ne_zero h) 2

/-- The Tits exponent `2 ^ (h + 1)` is strictly positive. -/
theorem titsPow_pos (h : ℕ) : 0 < titsPow h :=
  lt_of_lt_of_le two_pos (two_le_titsPow h)

/-- Arithmetic identity `(σ - 1)(σ + 1) = 2(q - 1) + 1` for `σ = 2 ^ (h + 1)` and
`q = 2 ^ (2 * h + 1)`. -/
theorem titsPow_sub_one_mul_add_one (h : ℕ) :
    (titsPow h - 1) * (titsPow h + 1) = 2 * (2 ^ (2 * h + 1) - 1) + 1 := by
  have hle : 1 ≤ titsPow h := le_trans (by decide) (two_le_titsPow h)
  have hq : 1 ≤ 2 ^ (2 * h + 1) := Nat.one_le_two_pow
  have hsq : titsPow h * titsPow h = 2 * 2 ^ (2 * h + 1) := by
    rw [titsPow_def, ← pow_add, ← pow_succ']
    congr 1
    omega
  zify [hle, hq]
  have hsqZ : (titsPow h : ℤ) * (titsPow h : ℤ) = 2 * (2 ^ (2 * h + 1) : ℤ) := by
    exact_mod_cast hsq
  linear_combination hsqZ

noncomputable section

private lemma pow_card_galoisField (h : ℕ) (x : GaloisField 2 (2 * h + 1)) :
    x ^ 2 ^ (2 * h + 1) = x := by
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 (2 * h + 1)) = 2 ^ (2 * h + 1) :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 (2 * h + 1) (by omega))
  rw [← hcard]
  exact FiniteField.pow_card x

/-- The Tits automorphism `σ : x ↦ x ^ 2 ^ (h + 1)` on `GaloisField 2 (2 * h + 1)`, with inverse
`x ↦ x ^ 2 ^ h`. -/
@[expose] def titsAutomorphism (h : ℕ) :
    GaloisField 2 (2 * h + 1) ≃+* GaloisField 2 (2 * h + 1) where
  toFun x := x ^ 2 ^ (h + 1)
  invFun x := x ^ 2 ^ h
  left_inv x := by
    dsimp only
    rw [← pow_mul, ← pow_add, show h + 1 + h = 2 * h + 1 by omega]
    exact pow_card_galoisField h x
  right_inv x := by
    dsimp only
    rw [← pow_mul, ← pow_add, show h + (h + 1) = 2 * h + 1 by omega]
    exact pow_card_galoisField h x
  map_mul' x y := by exact mul_pow x y (2 ^ (h + 1))
  map_add' x y := by exact add_pow_char_pow x y 2 (h + 1)

/-- Definitional formula for `titsAutomorphism`. -/
theorem titsAutomorphism_def (h : ℕ) :
    (titsAutomorphism h : GaloisField 2 (2 * h + 1) → GaloisField 2 (2 * h + 1)) =
      fun x ↦ x ^ 2 ^ (h + 1) :=
  rfl

/-- Application formula for `titsAutomorphism`. -/
theorem titsAutomorphism_apply (h : ℕ) (x : GaloisField 2 (2 * h + 1)) :
    titsAutomorphism h x = x ^ 2 ^ (h + 1) :=
  rfl

/-- Application formula for the inverse of `titsAutomorphism`. -/
theorem titsAutomorphism_symm_apply (h : ℕ) (x : GaloisField 2 (2 * h + 1)) :
    (titsAutomorphism h).symm x = x ^ 2 ^ h :=
  rfl

/-- Applying `titsAutomorphism h` twice yields the Frobenius map `x ↦ x ^ 2`. -/
@[simp]
theorem titsAutomorphism_titsAutomorphism (h : ℕ) (x : GaloisField 2 (2 * h + 1)) :
    titsAutomorphism h (titsAutomorphism h x) = x ^ 2 :=
  TauCeti.Suzuki.pow_two_pow_succ_pow_two_pow_succ h x

/-- Squaring the inverse Tits automorphism recovers `titsAutomorphism h`. -/
@[simp]
theorem titsAutomorphism_symm_sq (h : ℕ) (x : GaloisField 2 (2 * h + 1)) :
    (titsAutomorphism h).symm x ^ 2 = titsAutomorphism h x := by
  rw [titsAutomorphism_symm_apply, titsAutomorphism_apply, ← pow_mul, ← pow_succ]

/-- Applying the inverse Tits automorphism to `x ^ 2` recovers `titsAutomorphism h x`. -/
theorem sq_titsAutomorphism_symm (h : ℕ) (x : GaloisField 2 (2 * h + 1)) :
    (titsAutomorphism h).symm (x ^ 2) = titsAutomorphism h x := by
  rw [map_pow, titsAutomorphism_symm_sq]

/-- `titsAutomorphism h` is injective. -/
theorem titsAutomorphism_injective (h : ℕ) :
    Function.Injective (titsAutomorphism h) :=
  (titsAutomorphism h).injective

/-- `titsAutomorphism h` is bijective. -/
theorem titsAutomorphism_bijective (h : ℕ) :
    Function.Bijective (titsAutomorphism h) :=
  (titsAutomorphism h).bijective

/-- Additivity of raising to the Tits power `2 ^ (h + 1)` in characteristic `2`. -/
theorem add_pow_titsPow (h : ℕ) (x y : GaloisField 2 (2 * h + 1)) :
    (x + y) ^ 2 ^ (h + 1) = x ^ 2 ^ (h + 1) + y ^ 2 ^ (h + 1) :=
  add_pow_char_pow x y 2 (h + 1)

/-- Raising to `2 ^ (h + 1) - 1` followed by `2 ^ (h + 1) + 1` is the identity on
`GaloisField 2 (2 * h + 1)`. -/
theorem pow_titsSubOne_titsAddOne (h : ℕ) (x : GaloisField 2 (2 * h + 1)) :
    (x ^ (2 ^ (h + 1) - 1)) ^ (2 ^ (h + 1) + 1) = x := by
  rw [← pow_mul, ← titsPow_def, titsPow_sub_one_mul_add_one]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [pow_add, mul_comm 2 (2 ^ (2 * h + 1) - 1), pow_mul, pow_one]
    have hq_sub : x ^ (2 ^ (2 * h + 1) - 1) = 1 := by
      have hmul : x ^ (2 ^ (2 * h + 1) - 1) * x = x := by
        rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, pow_card_galoisField]
      exact mul_right_cancel₀ hx (by simpa using hmul)
    rw [hq_sub, one_pow, one_mul]

/-- Raising to `2 ^ (h + 1) + 1` followed by `2 ^ (h + 1) - 1` is the identity on
`GaloisField 2 (2 * h + 1)`. -/
theorem pow_titsAddOne_titsSubOne (h : ℕ) (x : GaloisField 2 (2 * h + 1)) :
    (x ^ (2 ^ (h + 1) + 1)) ^ (2 ^ (h + 1) - 1) = x := by
  rw [← pow_mul, mul_comm (2 ^ (h + 1) + 1) (2 ^ (h + 1) - 1), pow_mul]
  exact pow_titsSubOne_titsAddOne h x

/-- The map `x ↦ x ^ (2 ^ (h + 1) - 1)` is a bijection on `GaloisField 2 (2 * h + 1)`. -/
theorem pow_titsSubOne_bijective (h : ℕ) :
    Function.Bijective (fun x : GaloisField 2 (2 * h + 1) ↦ x ^ (2 ^ (h + 1) - 1)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun x ↦ x ^ (2 ^ (h + 1) + 1), pow_titsSubOne_titsAddOne h, pow_titsAddOne_titsSubOne h⟩

/-- The map `x ↦ x ^ (2 ^ (h + 1) + 1)` is a bijection on `GaloisField 2 (2 * h + 1)`. -/
theorem pow_titsAddOne_bijective (h : ℕ) :
    Function.Bijective (fun x : GaloisField 2 (2 * h + 1) ↦ x ^ (2 ^ (h + 1) + 1)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun x ↦ x ^ (2 ^ (h + 1) - 1), pow_titsAddOne_titsSubOne h, pow_titsSubOne_titsAddOne h⟩

/-- Injectivity of `x ↦ x ^ (2 ^ (h + 1) - 1)` on `GaloisField 2 (2 * h + 1)`. -/
theorem pow_titsSubOne_inj (h : ℕ) {x y : GaloisField 2 (2 * h + 1)} :
    x ^ (2 ^ (h + 1) - 1) = y ^ (2 ^ (h + 1) - 1) ↔ x = y :=
  (pow_titsSubOne_bijective h).injective.eq_iff

/-- Injectivity of `x ↦ x ^ (2 ^ (h + 1) + 1)` on `GaloisField 2 (2 * h + 1)`. -/
theorem pow_titsAddOne_inj (h : ℕ) {x y : GaloisField 2 (2 * h + 1)} :
    x ^ (2 ^ (h + 1) + 1) = y ^ (2 ^ (h + 1) + 1) ↔ x = y :=
  (pow_titsAddOne_bijective h).injective.eq_iff

/-- In `GaloisField 2 (2 * h + 1)`, `x ^ (2 ^ (h + 1) - 1) = 1` if and only if `x = 1`. -/
theorem pow_titsSubOne_eq_one_iff (h : ℕ) {x : GaloisField 2 (2 * h + 1)} :
    x ^ (2 ^ (h + 1) - 1) = 1 ↔ x = 1 := by
  simpa using pow_titsSubOne_inj h (x := x) (y := 1)

/-- For every `a : GaloisField 2 (2 * h + 1)`, `titsAutomorphism h a + a + 1 ≠ 0`. -/
theorem titsAutomorphism_add_self_add_one_ne_zero (h : ℕ)
    (a : GaloisField 2 (2 * h + 1)) :
    titsAutomorphism h a + a + 1 ≠ 0 := by
  intro ha
  have hσa : titsAutomorphism h a = a + 1 := by
    rw [← CharTwo.add_eq_zero, ← add_assoc]
    exact ha
  have ha_sq : a ^ 2 = a := by
    calc
      a ^ 2 = titsAutomorphism h (titsAutomorphism h a) :=
        (titsAutomorphism_titsAutomorphism h a).symm
      _ = titsAutomorphism h (a + 1) := by rw [hσa]
      _ = titsAutomorphism h a + 1 := by simp
      _ = (a + 1) + 1 := by rw [hσa]
      _ = a := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have ha01 : a = 0 ∨ a = 1 := by
    have hmul : a * (a + 1) = 0 := by
      calc
        a * (a + 1) = a ^ 2 + a := by ring
        _ = a + a := by rw [ha_sq]
        _ = 0 := CharTwo.add_self_eq_zero a
    rcases mul_eq_zero.mp hmul with rfl | ha1
    · exact Or.inl rfl
    · exact Or.inr (CharTwo.add_eq_zero.mp ha1)
  rcases ha01 with rfl | rfl
  · simp at ha
  · simp [CharTwo.add_self_eq_zero] at ha

/-! ### 2. The bivariate Tits polynomial operator `titsStar` -/

/-- The bivariate Tits ring endomorphism `P ↦ P*` on
`MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))`, sending
`∑ c_{ij} X₀^i X₁^j ↦ ∑ σ(c_{ij}) X₀^{2j} X₁^i`. -/
@[expose] def titsStar (h : ℕ) :
    MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1)) →+*
      MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1)) :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp (titsAutomorphism h).toRingHom)
    ![MvPolynomial.X 1, MvPolynomial.X 0 ^ 2]

/-- Definitional unfolding of `titsStar`. -/
theorem titsStar_def (h : ℕ) :
    titsStar h =
      MvPolynomial.eval₂Hom
        (MvPolynomial.C.comp (titsAutomorphism h).toRingHom)
        ![MvPolynomial.X 1, MvPolynomial.X 0 ^ 2] :=
  rfl

/-- Action of `titsStar` on constant polynomials. -/
@[simp]
theorem titsStar_C (h : ℕ) (c : GaloisField 2 (2 * h + 1)) :
    titsStar h (MvPolynomial.C c) = MvPolynomial.C (titsAutomorphism h c) := by
  simp [titsStar_def]

/-- Action of `titsStar` on the first coordinate variable `X 0`. -/
@[simp]
theorem titsStar_X_zero (h : ℕ) :
    titsStar h (MvPolynomial.X 0) = MvPolynomial.X 1 := by
  simp [titsStar_def]

/-- Action of `titsStar` on the second coordinate variable `X 1`. -/
@[simp]
theorem titsStar_X_one (h : ℕ) :
    titsStar h (MvPolynomial.X 1) = MvPolynomial.X 0 ^ 2 := by
  simp [titsStar_def]

/-- Explicit monomial expansion of `titsStar h P`. -/
theorem titsStar_eq_sum (h : ℕ)
    (P : MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))) :
    titsStar h P = ∑ s ∈ P.support,
      MvPolynomial.C (titsAutomorphism h (P.coeff s)) *
        MvPolynomial.X 0 ^ (2 * s 1) * MvPolynomial.X 1 ^ s 0 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [map_mul, map_pow, titsStar_C, titsStar_X_zero, titsStar_X_one, ← pow_mul]
  ring

/-- Applying `titsStar h` twice squares the polynomial: `(P*)* = P^2`. -/
@[simp]
theorem titsStar_titsStar (h : ℕ)
    (P : MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))) :
    titsStar h (titsStar h P) = P ^ 2 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [titsStar_C, titsStar_C, titsAutomorphism_titsAutomorphism, MvPolynomial.C_pow]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, CharTwo.add_sq]
  | mul_X p i hp =>
    fin_cases i
    · simp [hp]; ring
    · simp [hp]; ring

/-- `titsStar h` is injective on `MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))`. -/
theorem titsStar_injective (h : ℕ) :
    Function.Injective (titsStar h) := by
  intro P Q hPQ
  have hsq : P ^ 2 = Q ^ 2 := by
    rw [← titsStar_titsStar h P, ← titsStar_titsStar h Q, hPQ]
  have hsub : (P + Q) ^ 2 = 0 := by
    rw [CharTwo.add_sq, hsq, CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsub)

/-- `titsStar h P = 0` if and only if `P = 0`. -/
@[simp]
theorem titsStar_eq_zero_iff (h : ℕ)
    {P : MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))} :
    titsStar h P = 0 ↔ P = 0 :=
  (titsStar_injective h).eq_iff' (map_zero (titsStar h))

/-- `titsStar h P` is a unit if and only if `P` is a unit. -/
theorem isUnit_titsStar_iff (h : ℕ)
    {P : MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))} :
    IsUnit (titsStar h P) ↔ IsUnit P := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu.map (titsStar h)⟩
  have hsq : IsUnit (P ^ 2) := by
    rw [← titsStar_titsStar h P]
    exact hu.map (titsStar h)
  exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp hsq

/-- Total degree bound `(titsStar h P).totalDegree ≤ 2 * P.totalDegree`. -/
theorem totalDegree_titsStar_le (h : ℕ)
    (P : MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))) :
    (titsStar h P).totalDegree ≤ 2 * P.totalDegree := by
  classical
  rw [titsStar_eq_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have htot : s 0 + s 1 ≤ P.totalDegree := by
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using MvPolynomial.le_totalDegree hs
  calc
    (MvPolynomial.C (titsAutomorphism h (P.coeff s)) *
        (MvPolynomial.X (0 : Fin 2) :
          MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))) ^ (2 * s 1) *
        (MvPolynomial.X (1 : Fin 2) :
          MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))) ^ s 0).totalDegree
      ≤ (MvPolynomial.C (titsAutomorphism h (P.coeff s)) *
          (MvPolynomial.X (0 : Fin 2) :
            MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))) ^ (2 * s 1)).totalDegree +
          ((MvPolynomial.X (1 : Fin 2) :
            MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))) ^ s 0).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ ((MvPolynomial.C (titsAutomorphism h (P.coeff s))).totalDegree +
          ((MvPolynomial.X (0 : Fin 2) :
            MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))) ^ (2 * s 1)).totalDegree) +
          (s 0 * (MvPolynomial.X (1 : Fin 2) :
            MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))).totalDegree) :=
        Nat.add_le_add (MvPolynomial.totalDegree_mul _ _) (MvPolynomial.totalDegree_pow _ _)
    _ ≤ (0 + (2 * s 1) * (MvPolynomial.X (0 : Fin 2) :
          MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))).totalDegree) + s 0 * 1 := by
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
        exact Nat.add_le_add_right
          (Nat.add_le_add_left (MvPolynomial.totalDegree_pow _ _) 0) _
    _ = 2 * s 1 + s 0 := by
        rw [MvPolynomial.totalDegree_X]; ring
    _ ≤ 2 * P.totalDegree := by omega

/-- Evaluation of `titsStar h P` at an arbitrary point `(x, y)`. -/
theorem eval_titsStar (h : ℕ)
    (P : MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1)))
    (x y : GaloisField 2 (2 * h + 1)) :
    MvPolynomial.eval ![x, y] (titsStar h P) =
      MvPolynomial.eval₂ (titsAutomorphism h).toRingHom ![y, x ^ 2] P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

/-- Evaluation of `titsStar h P` at `(s, σ(s))` satisfies
`P*(s, σ(s)) = σ(P(s, σ(s)))`. -/
@[simp]
theorem eval_titsStar_pair (h : ℕ)
    (P : MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1)))
    (s : GaloisField 2 (2 * h + 1)) :
    MvPolynomial.eval ![s, titsAutomorphism h s] (titsStar h P) =
      titsAutomorphism h (MvPolynomial.eval ![s, titsAutomorphism h s] P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

/-- Evaluation of `titsStar h P` at `(0, 0)` satisfies `P*(0, 0) = σ(P(0, 0))`. -/
@[simp]
theorem eval_titsStar_zero (h : ℕ)
    (P : MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))) :
    MvPolynomial.eval ![0, 0] (titsStar h P) =
      titsAutomorphism h (MvPolynomial.eval ![0, 0] P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

/-! ### 3. Breuillard--Green--Tao root counting on `(t, σ(t))` curves -/

/-- No irreducible bivariate polynomial `P` over `GaloisField 2 (2 * h + 1)` divides
`titsStar h P`. -/
theorem not_dvd_titsStar_of_irreducible (h : ℕ)
    {P : MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))}
    (hP : _root_.Irreducible P) :
    ¬ (P ∣ titsStar h P) := by
  rintro ⟨Q, hQ⟩
  have hmul : P * P = P * (Q * titsStar h Q) := by
    calc
      P * P = P ^ 2 := (sq P).symm
      _ = titsStar h (titsStar h P) := (titsStar_titsStar h P).symm
      _ = titsStar h (P * Q) := by rw [hQ]
      _ = titsStar h P * titsStar h Q := map_mul _ _ _
      _ = (P * Q) * titsStar h Q := by rw [hQ]
      _ = P * (Q * titsStar h Q) := mul_assoc _ _ _
  have hP_eq : P = Q * titsStar h Q := mul_left_cancel₀ hP.ne_zero hmul
  have huQ : IsUnit Q := by
    rcases hP.isUnit_or_isUnit hP_eq with hQ_unit | hStar_unit
    · exact hQ_unit
    · exact (isUnit_titsStar_iff h).mp hStar_unit
  exact hP.not_isUnit (hP_eq ▸ huQ.mul ((isUnit_titsStar_iff h).mpr huQ))

/-- Every irreducible bivariate polynomial `P` over `GaloisField 2 (2 * h + 1)` is relatively
prime to `titsStar h P`. -/
theorem isRelPrime_titsStar_of_irreducible (h : ℕ)
    {P : MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))}
    (hP : _root_.Irreducible P) :
    _root_.IsRelPrime P (titsStar h P) :=
  hP.dvd_or_isRelPrime.resolve_left (not_dvd_titsStar_of_irreducible h hP)

private lemma natCard_roots_tits_pair_le_of_irreducible (h : ℕ)
    {P : MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))}
    (hP : _root_.Irreducible P) :
    Nat.card {t : GaloisField 2 (2 * h + 1) //
      MvPolynomial.eval ![t, titsAutomorphism h t] P = 0} ≤
      2 * P.totalDegree ^ 2 := by
  let Fq := GaloisField 2 (2 * h + 1)
  have hrel : _root_.IsRelPrime P (titsStar h P) :=
    isRelPrime_titsStar_of_irreducible h hP
  have hfin : Finite {x : Fin 2 → Fq //
      MvPolynomial.aeval x P = 0 ∧ MvPolynomial.aeval x (titsStar h P) = 0} :=
    (MvPolynomial.IsRelPrime.finite_commonAffineZeros Fq hrel).to_subtype
  let incl : {t : Fq // MvPolynomial.eval ![t, titsAutomorphism h t] P = 0} →
      {x : Fin 2 → Fq //
        MvPolynomial.aeval x P = 0 ∧ MvPolynomial.aeval x (titsStar h P) = 0} :=
    fun ⟨t, ht⟩ ↦ ⟨![t, titsAutomorphism h t], by
      change MvPolynomial.eval ![t, titsAutomorphism h t] P = 0 ∧
        MvPolynomial.eval ![t, titsAutomorphism h t] (titsStar h P) = 0
      rw [eval_titsStar_pair, ht, map_zero]
      exact ⟨rfl, rfl⟩⟩
  have hincl : Function.Injective incl := fun _ _ hxy ↦
    Subtype.ext (congrFun (congrArg Subtype.val hxy) 0)
  have hbez := MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le Fq hrel
  have hdeg := totalDegree_titsStar_le h P
  calc
    Nat.card {t : Fq // MvPolynomial.eval ![t, titsAutomorphism h t] P = 0}
      ≤ Nat.card {x : Fin 2 → Fq //
          MvPolynomial.aeval x P = 0 ∧ MvPolynomial.aeval x (titsStar h P) = 0} :=
        Nat.card_le_card_of_injective incl hincl
    _ ≤ P.totalDegree * (titsStar h P).totalDegree := hbez
    _ ≤ P.totalDegree * (2 * P.totalDegree) := Nat.mul_le_mul_left P.totalDegree hdeg
    _ = 2 * P.totalDegree ^ 2 := by ring

/-- **Breuillard--Green--Tao root counting lemma (`Nat.card` form).** If `F ∈ 𝔽_q[X₀, X₁]`
(`q = 2 ^ (2 * h + 1)`) is non-zero of total degree at most `d`, then `F(t, σ(t)) = 0` has at most
`2 * d ^ 2` solutions `t ∈ 𝔽_q`. -/
theorem natCard_roots_tits_pair_le (h : ℕ)
    {F : MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))} (hF : F ≠ 0)
    {d : ℕ} (hd : F.totalDegree ≤ d) :
    Nat.card {t : GaloisField 2 (2 * h + 1) //
      MvPolynomial.eval ![t, titsAutomorphism h t] F = 0} ≤
      2 * d ^ 2 := by
  let Fq := GaloisField 2 (2 * h + 1)
  have hcore : ∀ G : MvPolynomial (Fin 2) Fq, G ≠ 0 →
      Nat.card {t : Fq // MvPolynomial.eval ![t, titsAutomorphism h t] G = 0} ≤
        2 * G.totalDegree ^ 2 := by
    intro G
    induction G using WfDvdMonoid.induction_on_irreducible with
    | zero => intro h0; exact (h0 rfl).elim
    | unit u hu =>
      intro _
      have hempty : IsEmpty {t : Fq // MvPolynomial.eval ![t, titsAutomorphism h t] u = 0} :=
        ⟨fun ⟨t, ht⟩ ↦
          (hu.map (MvPolynomial.eval ![t, titsAutomorphism h t])).ne_zero ht⟩
      simp
    | mul G P hG0 hP ih =>
      intro _
      classical
      let S_PG := {t : Fq // MvPolynomial.eval ![t, titsAutomorphism h t] (P * G) = 0}
      let S_P := {t : Fq // MvPolynomial.eval ![t, titsAutomorphism h t] P = 0}
      let S_G := {t : Fq // MvPolynomial.eval ![t, titsAutomorphism h t] G = 0}
      let split : S_PG → S_P ⊕ S_G := fun ⟨t, ht⟩ ↦
        if hPt : MvPolynomial.eval ![t, titsAutomorphism h t] P = 0 then
          Sum.inl ⟨t, hPt⟩
        else
          Sum.inr ⟨t, (mul_eq_zero.mp (by simpa [map_mul] using ht)).resolve_left hPt⟩
      have hval : ∀ x : S_PG, Sum.elim (Subtype.val : S_P → Fq) Subtype.val (split x) = x.1 := by
        rintro ⟨t, ht⟩
        dsimp only [split]
        split_ifs <;> rfl
      have hsplit_inj : Function.Injective split := fun x₁ x₂ h12 ↦
        Subtype.ext (by rw [← hval x₁, h12, hval x₂])
      have hcard_le : Nat.card S_PG ≤ Nat.card S_P + Nat.card S_G := by
        rw [← Nat.card_sum]
        exact Nat.card_le_card_of_injective split hsplit_inj
      have hdeg_mul : (P * G).totalDegree = P.totalDegree + G.totalDegree :=
        MvPolynomial.totalDegree_mul_of_isDomain hP.ne_zero hG0
      have hbound_P := natCard_roots_tits_pair_le_of_irreducible h hP
      have hbound_G := ih hG0
      rw [hdeg_mul]
      calc
        Nat.card S_PG ≤ Nat.card S_P + Nat.card S_G := hcard_le
        _ ≤ 2 * P.totalDegree ^ 2 + 2 * G.totalDegree ^ 2 := Nat.add_le_add hbound_P hbound_G
        _ ≤ 2 * (P.totalDegree + G.totalDegree) ^ 2 := by
          have hnonneg : 0 ≤ 4 * P.totalDegree * G.totalDegree := Nat.zero_le _
          linarith
  exact (hcore F hF).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd 2))

/-- **Breuillard--Green--Tao root counting lemma (`Finset.card` form).** If `F ∈ 𝔽_q[X₀, X₁]`
(`q = 2 ^ (2 * h + 1)`) is non-zero of total degree at most `d`, then the set of `t ∈ 𝔽_q` with
`F(t, σ(t)) = 0` has cardinality at most `2 * d ^ 2`. -/
theorem card_roots_tits_pair_le (h : ℕ)
    {F : MvPolynomial (Fin 2) (GaloisField 2 (2 * h + 1))} (hF : F ≠ 0)
    {d : ℕ} (hd : F.totalDegree ≤ d)
    [Fintype (GaloisField 2 (2 * h + 1))]
    [DecidablePred fun t : GaloisField 2 (2 * h + 1) ↦
      MvPolynomial.eval ![t, titsAutomorphism h t] F = 0] :
    (Finset.univ.filter fun t : GaloisField 2 (2 * h + 1) ↦
      MvPolynomial.eval ![t, titsAutomorphism h t] F = 0).card ≤
      2 * d ^ 2 := by
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
  exact natCard_roots_tits_pair_le h hF hd

/-! ### 4. Bivariate UFD GCD factorization -/

/-- Over any field `K`, given bivariate polynomials `E, Δ ∈ K[X₀, X₁]` with `Δ ≠ 0`, there exist
`H, M, N ∈ K[X₀, X₁]` such that `E = H * M`, `Δ = H * N`, `N ≠ 0`, and `M, N` are relatively
prime. -/
theorem exists_gcd_factorization_mvPolynomial {K : Type*} [Field K]
    (E Δ : MvPolynomial (Fin 2) K) (hΔ : Δ ≠ 0) :
    ∃ H M N : MvPolynomial (Fin 2) K,
      E = H * M ∧ Δ = H * N ∧ N ≠ 0 ∧ _root_.IsRelPrime M N := by
  classical
  let _ : GCDMonoid (MvPolynomial (Fin 2) K) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 2) K)
  obtain ⟨M, N, hE, hΔ_eq, hgcd_unit⟩ := extract_gcd E Δ
  have hN : N ≠ 0 := right_ne_zero_of_mul (hΔ_eq ▸ hΔ)
  have hMN : _root_.IsRelPrime M N := fun d hdM hdN ↦
    isUnit_of_dvd_unit (GCDMonoid.dvd_gcd hdM hdN) hgcd_unit
  exact ⟨GCDMonoid.gcd E Δ, M, N, hE, hΔ_eq, hN, hMN⟩

/-! ### 5. Concrete non-vacuity checks at `h = 1` -/

/-- Non-vacuity check at `h = 1` (`𝔽_8`): the Tits power is `4`, `σ(a) + a + 1 ≠ 0` holds for all
`a : GaloisField 2 3`, and `titsAutomorphism 1` is not the identity. -/
theorem nonvacuity_titsAutomorphism_h1 :
    titsPow 1 = 4 ∧
      (∀ a : GaloisField 2 (2 * 1 + 1), titsAutomorphism 1 a + a + 1 ≠ 0) ∧
      ∃ a : GaloisField 2 (2 * 1 + 1), titsAutomorphism 1 a ≠ a := by
  refine ⟨rfl, titsAutomorphism_add_self_add_one_ne_zero 1, ?_⟩
  obtain ⟨κ, hκ⟩ := (TauCeti.Suzuki.exists_pow_two_pow_succ_ne_sq_iff 1).mpr Nat.one_ne_zero
  refine ⟨(κ : GaloisField 2 (2 * 1 + 1)), fun hid ↦ hκ ?_⟩
  have h1 : (κ : GaloisField 2 (2 * 1 + 1)) ^ 2 ^ (1 + 1) = (κ : _) := by
    simpa [titsAutomorphism_apply] using hid
  have h2 : (κ : GaloisField 2 (2 * 1 + 1)) ^ 2 = (κ : _) := by
    calc
      (κ : GaloisField 2 (2 * 1 + 1)) ^ 2
        = ((κ : GaloisField 2 (2 * 1 + 1)) ^ 2 ^ (1 + 1)) ^ 2 ^ (1 + 1) :=
          (TauCeti.Suzuki.pow_two_pow_succ_pow_two_pow_succ 1 (κ : _)).symm
      _ = (κ : _) := by rw [h1, h1]
  exact h1.trans h2.symm

/-- Non-vacuity check at `h = 1` (`𝔽_8`): `F = X₀ + 1` is non-zero of total degree at most `1`,
has a unique root along `(t, σ(t))`, and satisfies the `2 * 1 ^ 2` root bound. -/
theorem nonvacuity_tits_pair_linear_h1 :
    let F : MvPolynomial (Fin 2) (GaloisField 2 (2 * 1 + 1)) := MvPolynomial.X 0 + 1
    F ≠ 0 ∧ F.totalDegree ≤ 1 ∧
      Nat.card {t : GaloisField 2 (2 * 1 + 1) //
        MvPolynomial.eval ![t, titsAutomorphism 1 t] F = 0} = 1 ∧
      ∃ (_ : Fintype (GaloisField 2 (2 * 1 + 1)))
        (_ : DecidableEq (GaloisField 2 (2 * 1 + 1))),
        (Finset.univ.filter fun t : GaloisField 2 (2 * 1 + 1) ↦
          MvPolynomial.eval ![t, titsAutomorphism 1 t] F = 0).card ≤ 2 * 1 ^ 2 := by
  intro F
  have hF0 : F ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![0, 0]) h0
    simp [F] at hev
  have hdeg : F.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    simp
  have hcard : Nat.card {t : GaloisField 2 (2 * 1 + 1) //
      MvPolynomial.eval ![t, titsAutomorphism 1 t] F = 0} = 1 := by
    let e : {t : GaloisField 2 (2 * 1 + 1) //
        MvPolynomial.eval ![t, titsAutomorphism 1 t] F = 0} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨1, by simp [F, CharTwo.add_self_eq_zero]⟩
        left_inv := fun ⟨t, ht⟩ ↦ Subtype.ext (by
          simp only [F, map_add, MvPolynomial.eval_X, Matrix.cons_val_zero, map_one] at ht
          rw [CharTwo.add_eq_zero] at ht
          exact ht.symm)
        right_inv := fun () ↦ rfl }
    rw [Nat.card_congr e, Nat.card_unique]
  let instFin : Fintype (GaloisField 2 (2 * 1 + 1)) := Fintype.ofFinite _
  let instDec : DecidableEq (GaloisField 2 (2 * 1 + 1)) := Classical.decEq _
  exact ⟨hF0, hdeg, hcard, instFin, instDec, card_roots_tits_pair_le 1 hF0 hdeg⟩

/-- Non-vacuity check at `h = 1` (`𝔽_8`) for `exists_gcd_factorization_mvPolynomial` on a
reducible bivariate pair sharing the factor `X₀ + 1`. -/
theorem nonvacuity_gcd_factorization_h1 :
    let Fq := GaloisField 2 (2 * 1 + 1)
    let E : MvPolynomial (Fin 2) Fq :=
      (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2)
    let Δ : MvPolynomial (Fin 2) Fq :=
      (MvPolynomial.X 0 + 1) * (MvPolynomial.X 0 + MvPolynomial.X 1)
    Δ ≠ 0 ∧ ∃ H M N : MvPolynomial (Fin 2) Fq,
      E = H * M ∧ Δ = H * N ∧ N ≠ 0 ∧ _root_.IsRelPrime M N := by
  intro Fq E Δ
  have hΔ : Δ ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![0, 1]) h0
    simp [Δ] at hev
  exact ⟨hΔ, exists_gcd_factorization_mvPolynomial E Δ hΔ⟩

end

end Papers.arxiv_2609_35361
