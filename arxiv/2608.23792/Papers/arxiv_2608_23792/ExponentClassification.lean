module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "Collapsing Fifty
   Dilogarithm Arguments to Five Terms over $\mathbb{Q}\bigl(u,\sqrt{4-3u^{2}}\bigr)$",
   arXiv:2608.23792 (v1), https://arxiv.org/abs/2608.23792. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# Classification of Admissible Exponents for Shifted Profile Polynomials

This module formalizes the classification of admissible exponent triples `(a, b, c)` with
`0 ≤ a, b, c ≤ 4` and `2 ≤ a + b + c ≤ 8` governing when `P(u) - P(x)` for
`P(t) = t ^ a * (1 - t) ^ b * (1 + t) ^ c` splits over `ℚ(u)` into irreducible factors of degree at
most two, and when it generates a quadratic extension of `ℚ(u)` via at least one irreducible
quadratic factor. All proofs are carried out in Lean with standard axioms via the
`(u, x) ↦ (-u, -x)` sign involution, explicit factorizations over `RatFunc ℚ`, and Gauss's lemma
descent through `ℚ[X]` and `ℤ` to finite fields `ZMod p` for `p ∈ {3, 5, 7}`.

## Main declarations

- `Papers.arxiv_2608_23792.profilePoly`, `Papers.arxiv_2608_23792.shiftedProfileDiff`:
  the profile polynomial `X ^ a * (1 - X) ^ b * (1 + X) ^ c` and shifted difference `P(u) - P(X)`.
- `Papers.arxiv_2608_23792.SplitsIntoAtMostQuadratics`,
  `Papers.arxiv_2608_23792.GeneratesQuadraticField`: literal degree-`≤ 2` splitting and genuine
  quadratic-field generation over `RatFunc ℚ`.
- `Papers.arxiv_2608_23792.admissibleExponents`, `Papers.arxiv_2608_23792.splittingTriples24`,
  `Papers.arxiv_2608_23792.quadraticFieldTriples18`: the `101` admissible triples and the `24`
  and `18` surviving subsets.
- `Papers.arxiv_2608_23792.card_filter_generatesQuadraticField`,
  `Papers.arxiv_2608_23792.card_filter_splitsIntoAtMostQuadratics`,
  `Papers.arxiv_2608_23792.generatesQuadraticField_degree_counts`,
  `Papers.arxiv_2608_23792.generatesQuadraticField_deg_six_iff`: classification counts and
  uniqueness of `(2, 2, 2)` in degree `6`.
- `Papers.arxiv_2608_23792.deg_four_monic_quad_constant_trace`,
  `Papers.arxiv_2608_23792.deg_three_monic_quad_discriminant_class`,
  `Papers.arxiv_2608_23792.irreducible_four_sub_three_X_sq`: lower-degree structural degeneracy.

## Source correspondence

- Subsection 5.4 (lines 664–703 of `arXiv:2608.23792`): `GeneratesQuadraticField` (lines 669–670),
  `Proposition ` (lines 672–679), `\eqref{eq:factor}`, and the quartic/cubic
  degeneracy bullets (lines 681–693).

## Formalization notes

- Statement note on `Proposition ` (lines 672–679 of `arXiv:2608.23792v1`): lines
  669–670 require every irreducible factor of `P(u) - P(x)` over `ℚ(u)` to have degree at most two
  *with at least one of degree two*, whereas the proposition sentence omits the second clause while
  retaining `2 ≤ a + b + c`. All `6` degree-`2` triples split into two linear factors (witnessed by
  `(2, 0, 0)` in `splitsIntoAtMostQuadratics_two_zero_zero`), giving `24` literal degree-`≤ 2`
  triples and `18` quadratic-field triples.
- Note on lines 689–692 of `arXiv:2608.23792v1`: `0` (not `6`) cubic cases have discriminant
  linear in `u`, and they form three distinct affine-mod-squares classes with counts `(3, 6, 1)`
  (see `CubicDiscriminants.lean`, `deg_three_quadDiscriminant_not_linear`).
-/

public section

namespace Papers.arxiv_2608_23792

open scoped Polynomial nonZeroDivisors

/-! ### 1. Profile polynomials, shifted differences, and admissible exponents -/

/-- The univariate profile polynomial `P(X) = X ^ a * (1 - X) ^ b * (1 + X) ^ c` over `R`. -/
noncomputable def profilePoly (a b c : ℕ) (R : Type*) [CommRing R] : R[X] :=
  Polynomial.X ^ a * (1 - Polynomial.X) ^ b * (1 + Polynomial.X) ^ c

theorem profilePoly_def (a b c : ℕ) (R : Type*) [CommRing R] :
    profilePoly a b c R = Polynomial.X ^ a * (1 - Polynomial.X) ^ b * (1 + Polynomial.X) ^ c := by
  rfl

@[simp, grind =]
theorem map_profilePoly (a b c : ℕ) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (profilePoly a b c R).map φ = profilePoly a b c S := by simp [profilePoly]

private noncomputable def monicProfile (a b c : ℕ) (R : Type*) [CommRing R] : R[X] :=
  Polynomial.X ^ a * (Polynomial.X - 1) ^ b * (Polynomial.X + 1) ^ c

private lemma neg_one_pow_mul_profilePoly (a b c : ℕ) (R : Type*) [CommRing R] :
    (-1 : R[X]) ^ b * profilePoly a b c R = monicProfile a b c R := by
  have h1 : (-1 : R[X]) * (1 - Polynomial.X) = Polynomial.X - 1 := by ring
  calc
    (-1 : R[X]) ^ b * profilePoly a b c R
      = Polynomial.X ^ a * ((-1 : R[X]) * (1 - Polynomial.X)) ^ b *
          (Polynomial.X + 1) ^ c := by rw [profilePoly, mul_pow]; ring
    _ = monicProfile a b c R := by rw [h1, monicProfile]

private lemma profilePoly_eq_C_mul_monicProfile (a b c : ℕ) (R : Type*) [CommRing R] :
    profilePoly a b c R = Polynomial.C ((-1 : R) ^ b) * monicProfile a b c R := by
  rw [← neg_one_pow_mul_profilePoly, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]; simp

private lemma monic_monicProfile (a b c : ℕ) (R : Type*) [CommRing R] :
    (monicProfile a b c R).Monic := by
  have hm1 : (Polynomial.X - 1 : R[X]).Monic := by simpa using Polynomial.monic_X_sub_C (1 : R)
  have hm2 : (Polynomial.X + 1 : R[X]).Monic := by simpa using Polynomial.monic_X_add_C (1 : R)
  exact ((Polynomial.monic_X_pow a).mul (hm1.pow b)).mul (hm2.pow c)

private lemma natDegree_monicProfile (a b c : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (monicProfile a b c R).natDegree = a + b + c := by
  have hm1 : (Polynomial.X - 1 : R[X]).Monic := by simpa using Polynomial.monic_X_sub_C (1 : R)
  have hm2 : (Polynomial.X + 1 : R[X]).Monic := by simpa using Polynomial.monic_X_add_C (1 : R)
  have hd1 : (Polynomial.X - 1 : R[X]).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_sub_C (1 : R)
  have hd2 : (Polynomial.X + 1 : R[X]).natDegree = 1 := by simp
  rw [monicProfile, ((Polynomial.monic_X_pow a).mul (hm1.pow b)).natDegree_mul (hm2.pow c),
    (Polynomial.monic_X_pow a).natDegree_mul (hm1.pow b), Polynomial.natDegree_X_pow,
    hm1.natDegree_pow, hm2.natDegree_pow, hd1, hd2, mul_one, mul_one]

/-- Over any nontrivial commutative ring `R`, `profilePoly a b c R` has degree `a + b + c`. -/
theorem natDegree_profilePoly (a b c : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (profilePoly a b c R).natDegree = a + b + c := by
  rw [profilePoly_eq_C_mul_monicProfile]
  refine le_antisymm ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_monicProfile a b c R).le)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [Polynomial.coeff_C_mul, ← natDegree_monicProfile a b c R,
    (monic_monicProfile a b c R).coeff_natDegree, mul_one]
  exact (IsUnit.pow b isUnit_one.neg).ne_zero

/-- Over any commutative ring `R`, `profilePoly a b c R` has leading coefficient `(-1) ^ b`. -/
theorem leadingCoeff_profilePoly (a b c : ℕ) (R : Type*) [CommRing R] :
    (profilePoly a b c R).leadingCoeff = (-1) ^ b := by
  nontriviality R
  rw [profilePoly_eq_C_mul_monicProfile,
    Polynomial.leadingCoeff_mul_monic (monic_monicProfile a b c R), Polynomial.leadingCoeff_C]

/-- The shifted profile difference `P(u) - P(X)` in `(RatFunc ℚ)[X]` with `u = RatFunc.X`. -/
noncomputable def shiftedProfileDiff (a b c : ℕ) : (RatFunc ℚ)[X] :=
  Polynomial.C (Polynomial.aeval (RatFunc.X : RatFunc ℚ) (profilePoly a b c ℚ)) -
    profilePoly a b c (RatFunc ℚ)

theorem shiftedProfileDiff_def (a b c : ℕ) :
    shiftedProfileDiff a b c =
      Polynomial.C (Polynomial.aeval (RatFunc.X : RatFunc ℚ) (profilePoly a b c ℚ)) -
        profilePoly a b c (RatFunc ℚ) := by rfl

/-- For all `a, b, c : ℕ`, `shiftedProfileDiff a b c` has degree `a + b + c` in `(RatFunc ℚ)[X]`. -/
theorem natDegree_shiftedProfileDiff (a b c : ℕ) :
    (shiftedProfileDiff a b c).natDegree = a + b + c := by
  rw [shiftedProfileDiff, sub_eq_add_neg, add_comm, Polynomial.natDegree_add_C,
    Polynomial.natDegree_neg, natDegree_profilePoly]

/-- For `1 ≤ a + b + c`, `shiftedProfileDiff a b c` has leading coefficient `-((-1) ^ b)`. -/
theorem leadingCoeff_shiftedProfileDiff {a b c : ℕ} (h : 1 ≤ a + b + c) :
    (shiftedProfileDiff a b c).leadingCoeff = -((-1 : RatFunc ℚ) ^ b) := by
  rw [Polynomial.leadingCoeff, natDegree_shiftedProfileDiff, shiftedProfileDiff,
    Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero (by omega), zero_sub,
    ← natDegree_profilePoly a b c (RatFunc ℚ), ← Polynomial.leadingCoeff, leadingCoeff_profilePoly]

/-- Every irreducible divisor of `shiftedProfileDiff a b c` in `(RatFunc ℚ)[X]` has degree `≤ 2`. -/
def SplitsIntoAtMostQuadratics (a b c : ℕ) : Prop :=
  ∀ q : (RatFunc ℚ)[X], Irreducible q → q ∣ shiftedProfileDiff a b c → q.natDegree ≤ 2

@[grind =]
theorem splitsIntoAtMostQuadratics_iff {a b c : ℕ} :
    SplitsIntoAtMostQuadratics a b c ↔
      ∀ q : (RatFunc ℚ)[X], Irreducible q → q ∣ shiftedProfileDiff a b c → q.natDegree ≤ 2 := by
  rfl

/-- `shiftedProfileDiff a b c` splits into irreducible factors of degree at most `2` over
`RatFunc ℚ`, with at least one irreducible factor of degree `2`. -/
def GeneratesQuadraticField (a b c : ℕ) : Prop :=
  SplitsIntoAtMostQuadratics a b c ∧
    ∃ q : (RatFunc ℚ)[X], Irreducible q ∧ q ∣ shiftedProfileDiff a b c ∧ q.natDegree = 2

@[grind =]
theorem generatesQuadraticField_iff {a b c : ℕ} :
    GeneratesQuadraticField a b c ↔
      SplitsIntoAtMostQuadratics a b c ∧
        ∃ q : (RatFunc ℚ)[X], Irreducible q ∧ q ∣ shiftedProfileDiff a b c ∧ q.natDegree = 2 := by
  rfl

/-- Classical decidability of `SplitsIntoAtMostQuadratics` for finite-set filtering. -/
noncomputable instance instDecidableSplitsIntoAtMostQuadratics (a b c : ℕ) :
    Decidable (SplitsIntoAtMostQuadratics a b c) := Classical.dec _

/-- Classical decidability of `GeneratesQuadraticField` for finite-set filtering. -/
noncomputable instance instDecidableGeneratesQuadraticField (a b c : ℕ) :
    Decidable (GeneratesQuadraticField a b c) := Classical.dec _

/-- The `101` admissible exponent triples `(a, (b, c))` with `0 ≤ a, b, c ≤ 4` and
`2 ≤ a + b + c ≤ 8`. -/
def admissibleExponents : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Iic 4 ×ˢ (Finset.Iic 4 ×ˢ Finset.Iic 4)).filter
    (fun t ↦ 2 ≤ t.1 + t.2.1 + t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ 8)

@[simp, grind =]
theorem mem_admissibleExponents_iff {t : ℕ × ℕ × ℕ} :
    t ∈ admissibleExponents ↔
      t.1 ≤ 4 ∧ t.2.1 ≤ 4 ∧ t.2.2 ≤ 4 ∧ 2 ≤ t.1 + t.2.1 + t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ 8 := by
  simp only [admissibleExponents, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]; tauto

/-- There are `101` admissible exponent triples in `0 ≤ a, b, c ≤ 4`, `2 ≤ a + b + c ≤ 8`. -/
theorem card_admissibleExponents : admissibleExponents.card = 101 := by decide

/-! ### 2. Sign involution `(u, x) ↦ (-u, -x)` swapping `b` and `c` -/

private noncomputable def negURingHom : ℚ[X] →+* ℚ[X] :=
  Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)

private lemma negURingHom_involutive (p : ℚ[X]) : negURingHom (negURingHom p) = p := by
  have hcomp : negURingHom.comp negURingHom = RingHom.id ℚ[X] :=
    Polynomial.ringHom_ext' (by ext q; simp [negURingHom]) (by simp [negURingHom])
  exact RingHom.congr_fun hcomp p

private noncomputable def negRatFuncHom : RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.liftRingHom ((algebraMap ℚ[X] (RatFunc ℚ)).comp negURingHom)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      ((RatFunc.algebraMap_injective ℚ).comp
        (Function.Involutive.injective negURingHom_involutive)))

private lemma negRatFuncHom_algebraMap (p : ℚ[X]) :
    negRatFuncHom (algebraMap ℚ[X] (RatFunc ℚ) p) =
      algebraMap ℚ[X] (RatFunc ℚ) (negURingHom p) := by simp [negRatFuncHom]

private lemma negRatFuncHom_X : negRatFuncHom RatFunc.X = -RatFunc.X := by
  rw [← RatFunc.algebraMap_X, negRatFuncHom_algebraMap]; simp [negURingHom, RatFunc.algebraMap_X]

private lemma negRatFuncHom_involutive (f : RatFunc ℚ) : negRatFuncHom (negRatFuncHom f) = f := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  rw [map_div₀, map_div₀, negRatFuncHom_algebraMap, negRatFuncHom_algebraMap,
    negRatFuncHom_algebraMap, negRatFuncHom_algebraMap, negURingHom_involutive,
    negURingHom_involutive, RatFunc.num_div_denom]

private noncomputable def negBivarHom : (RatFunc ℚ)[X] →+* (RatFunc ℚ)[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp negRatFuncHom) (-Polynomial.X)

private lemma negBivarHom_comp_self : negBivarHom.comp negBivarHom = RingHom.id (RatFunc ℚ)[X] :=
  Polynomial.ringHom_ext' (by ext r; simp [negBivarHom, negRatFuncHom_involutive])
    (by simp [negBivarHom])

private noncomputable def negBivarEquiv : (RatFunc ℚ)[X] ≃+* (RatFunc ℚ)[X] :=
  RingEquiv.ofRingHom negBivarHom negBivarHom negBivarHom_comp_self negBivarHom_comp_self

private lemma natDegree_negBivarEquiv (q : (RatFunc ℚ)[X]) :
    (negBivarEquiv q).natDegree = q.natDegree := by
  have hle : ∀ p : (RatFunc ℚ)[X], (negBivarHom p).natDegree ≤ p.natDegree := fun p ↦ by
    change (Polynomial.eval₂ (Polynomial.C.comp negRatFuncHom) (-Polynomial.X) p).natDegree ≤ _
    rw [Polynomial.eval₂_eq_sum_range]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [RingHom.comp_apply, Polynomial.natDegree_C, zero_add]
    exact Polynomial.natDegree_pow_le.trans (by simp [hi])
  have hinv : negBivarHom (negBivarHom q) = q := RingHom.congr_fun negBivarHom_comp_self q
  exact le_antisymm (hle q) (by simpa [negBivarEquiv, hinv] using hle (negBivarHom q))

private lemma negBivarEquiv_shiftedProfileDiff (a b c : ℕ) :
    negBivarEquiv (shiftedProfileDiff a b c) = (-1) ^ a * shiftedProfileDiff a c b := by
  have hu (b' c' : ℕ) : Polynomial.aeval (RatFunc.X : RatFunc ℚ) (profilePoly a b' c' ℚ) =
      (RatFunc.X : RatFunc ℚ) ^ a * (1 - RatFunc.X) ^ b' * (1 + RatFunc.X) ^ c' := by
    simp [profilePoly]
  have hnegU : negRatFuncHom (Polynomial.aeval (RatFunc.X : RatFunc ℚ) (profilePoly a b c ℚ)) =
      (-1 : RatFunc ℚ) ^ a * Polynomial.aeval (RatFunc.X : RatFunc ℚ) (profilePoly a c b ℚ) := by
    rw [hu b c, hu c b]
    simp only [map_mul, map_pow, map_sub, map_add, map_one, negRatFuncHom_X]
    have hpow : (-RatFunc.X : RatFunc ℚ) ^ a = (-1 : RatFunc ℚ) ^ a * RatFunc.X ^ a := by
      rw [← mul_pow]; ring_nf
    rw [hpow]; ring
  have hBX : negBivarHom Polynomial.X = -Polynomial.X := by simp [negBivarHom]
  have hnegX : negBivarHom (profilePoly a b c (RatFunc ℚ)) =
      (-1 : (RatFunc ℚ)[X]) ^ a * profilePoly a c b (RatFunc ℚ) := by
    simp only [profilePoly, map_mul, map_pow, map_sub, map_add, map_one, hBX]
    have hpow : (-Polynomial.X : (RatFunc ℚ)[X]) ^ a =
        (-1 : (RatFunc ℚ)[X]) ^ a * Polynomial.X ^ a := by rw [← mul_pow]; ring_nf
    rw [hpow]; ring
  change negBivarHom (shiftedProfileDiff a b c) = (-1) ^ a * shiftedProfileDiff a c b
  have hC : negBivarHom (Polynomial.C
      (Polynomial.aeval (RatFunc.X : RatFunc ℚ) (profilePoly a b c ℚ))) =
      Polynomial.C (negRatFuncHom
        (Polynomial.aeval (RatFunc.X : RatFunc ℚ) (profilePoly a b c ℚ))) := by simp [negBivarHom]
  rw [shiftedProfileDiff, map_sub, hC, hnegU, hnegX, shiftedProfileDiff,
    map_mul, map_pow, map_neg, map_one]; ring

private lemma splitsIntoAtMostQuadratics_swap_imp {a b c : ℕ}
    (h : SplitsIntoAtMostQuadratics a b c) : SplitsIntoAtMostQuadratics a c b := by
  intro q hq hdvd
  have hq' := (MulEquiv.irreducible_iff negBivarEquiv.toMulEquiv).mpr hq
  have hdvd1 := map_dvd negBivarEquiv (dvd_mul_of_dvd_right hdvd ((-1) ^ a))
  have hinv : negBivarEquiv (negBivarEquiv (shiftedProfileDiff a b c)) = shiftedProfileDiff a b c :=
    RingHom.congr_fun negBivarHom_comp_self _
  rw [← negBivarEquiv_shiftedProfileDiff, hinv] at hdvd1
  simpa [natDegree_negBivarEquiv] using h (negBivarEquiv q) hq' hdvd1

/-- Swapping `b` and `c` via `(u, x) ↦ (-u, -x)` preserves `SplitsIntoAtMostQuadratics`. -/
theorem splitsIntoAtMostQuadratics_swap (a b c : ℕ) :
    SplitsIntoAtMostQuadratics a b c ↔ SplitsIntoAtMostQuadratics a c b :=
  ⟨splitsIntoAtMostQuadratics_swap_imp, splitsIntoAtMostQuadratics_swap_imp⟩

private lemma generatesQuadraticField_swap_imp {a b c : ℕ}
    (h : GeneratesQuadraticField a b c) : GeneratesQuadraticField a c b := by
  rcases h with ⟨hs, q, hqi, hqd, hqdeg⟩
  refine ⟨splitsIntoAtMostQuadratics_swap_imp hs, negBivarEquiv q,
    (MulEquiv.irreducible_iff negBivarEquiv.toMulEquiv).mpr hqi, ?_, ?_⟩
  · have hd : negBivarEquiv q ∣ (-1) ^ a * shiftedProfileDiff a c b := by
      rw [← negBivarEquiv_shiftedProfileDiff]; exact map_dvd negBivarEquiv hqd
    exact (IsUnit.pow a isUnit_one.neg).dvd_mul_left.mp hd
  · rw [natDegree_negBivarEquiv, hqdeg]

/-- Swapping `b` and `c` via `(u, x) ↦ (-u, -x)` preserves `GeneratesQuadraticField`. -/
theorem generatesQuadraticField_swap (a b c : ℕ) :
    GeneratesQuadraticField a b c ↔ GeneratesQuadraticField a c b :=
  ⟨generatesQuadraticField_swap_imp, generatesQuadraticField_swap_imp⟩

/-! ### 3. Quadratic irreducibility and factorization toolkit over `RatFunc ℚ` -/

/-- The discriminant `b ^ 2 - 4 * c` of a quadratic polynomial `X ^ 2 + b * X + c` over
`RatFunc ℚ`. -/
noncomputable def quadDiscriminant (q : (RatFunc ℚ)[X]) : RatFunc ℚ := q.coeff 1 ^ 2 - 4 * q.coeff 0

theorem quadDiscriminant_def (q : (RatFunc ℚ)[X]) :
    quadDiscriminant q = q.coeff 1 ^ 2 - 4 * q.coeff 0 := by rfl

@[simp, grind =]
theorem quadDiscriminant_X_sq_add (b c : RatFunc ℚ) :
    quadDiscriminant (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) =
      b ^ 2 - 4 * c := by simp [quadDiscriminant]

private lemma natDegree_pos_of_not_isUnit {K : Type*} [Field K] {g : K[X]}
    (hg0 : g ≠ 0) (hgu : ¬ IsUnit g) : 1 ≤ g.natDegree := by
  by_contra! h0
  have heq := Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp h0)
  rw [heq] at hg0 hgu
  exact hgu (Polynomial.isUnit_C.mpr (Polynomial.C_ne_zero.mp hg0).isUnit)

private lemma not_exists_sq_eq_of_leadingCoeff_neg {Δ : ℚ[X]} (hΔ : Δ.leadingCoeff < 0) :
    ¬ ∃ f : RatFunc ℚ, f ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) Δ := by
  rintro ⟨f, hf⟩
  have hd0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hd_map : algebraMap ℚ[X] (RatFunc ℚ) f.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr hd0
  rw [← RatFunc.num_div_denom f, div_pow, div_eq_iff (pow_ne_zero 2 hd_map),
    ← map_pow, ← map_pow, ← map_mul] at hf
  have hlc := congr_arg Polynomial.leadingCoeff (RatFunc.algebraMap_injective ℚ hf)
  rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow] at hlc
  linarith [sq_nonneg f.num.leadingCoeff,
    mul_neg_of_neg_of_pos hΔ (sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hd0))]

private lemma quad_natDegree_and_leadingCoeff {K : Type*} [Field K] {a b c : K} (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).natDegree = 2 ∧
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).leadingCoeff = a := by
  set Q : K[X] := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hc2 : Q.coeff 2 = a := by simp [Q]
  have hd : Q.natDegree = 2 := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_) (hc2 ▸ ha)
    rcases n with _ | _ | _ | n <;> first | omega | simp [Q]
  exact ⟨hd, by rw [Polynomial.leadingCoeff, hd, hc2]⟩

private noncomputable def ratFuncQuad (b₁ b₀ c₂ c₁ c₀ : ℚ) : (RatFunc ℚ)[X] :=
  Polynomial.X ^ 2 +
    Polynomial.C ((b₁ : RatFunc ℚ) * RatFunc.X + (b₀ : RatFunc ℚ)) * Polynomial.X +
    Polynomial.C ((c₂ : RatFunc ℚ) * RatFunc.X ^ 2 + (c₁ : RatFunc ℚ) * RatFunc.X +
      (c₀ : RatFunc ℚ))

private lemma irreducible_quad_ratfunc (b₁ b₀ c₂ c₁ c₀ : ℚ) (hΔ : b₁ ^ 2 - 4 * c₂ < 0) :
    (ratFuncQuad b₁ b₀ c₂ c₁ c₀).Monic ∧ (ratFuncQuad b₁ b₀ c₂ c₁ c₀).natDegree = 2 ∧
      Irreducible (ratFuncQuad b₁ b₀ c₂ c₁ c₀) := by
  unfold ratFuncQuad
  set B : RatFunc ℚ := (b₁ : RatFunc ℚ) * RatFunc.X + (b₀ : RatFunc ℚ)
  set A : RatFunc ℚ := (c₂ : RatFunc ℚ) * RatFunc.X ^ 2 + (c₁ : RatFunc ℚ) * RatFunc.X +
    (c₀ : RatFunc ℚ)
  obtain ⟨hd, hlc1⟩ := quad_natDegree_and_leadingCoeff (a := (1 : RatFunc ℚ)) (b := B) (c := A)
    one_ne_zero
  simp only [map_one, one_mul] at hd hlc1
  refine ⟨hlc1, hd, Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hd]; decide) fun r hr ↦ ?_⟩
  let Δ : ℚ[X] := Polynomial.C (b₁ ^ 2 - 4 * c₂) * Polynomial.X ^ 2 +
    Polynomial.C (2 * b₁ * b₀ - 4 * c₁) * Polynomial.X + Polynomial.C (b₀ ^ 2 - 4 * c₀)
  have hlc : Δ.leadingCoeff < 0 := (quad_natDegree_and_leadingCoeff (ne_of_lt hΔ)).2.symm ▸ hΔ
  apply not_exists_sq_eq_of_leadingCoeff_neg hlc
  refine ⟨2 * r + B, ?_⟩
  have hev : r ^ 2 + B * r + A = 0 := by
    simpa [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using hr
  have hC (q : ℚ) : algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C q) = (q : RatFunc ℚ) := by simp
  have hmapΔ : algebraMap ℚ[X] (RatFunc ℚ) Δ = B ^ 2 - 4 * A := by
    simp only [Δ, map_add, map_sub, map_mul, map_pow, RatFunc.algebraMap_X, hC, B, A]; ring
  calc
    (2 * r + B) ^ 2 = 4 * (r ^ 2 + B * r + A) + (B ^ 2 - 4 * A) := by ring
    _ = algebraMap ℚ[X] (RatFunc ℚ) Δ := by rw [hev, mul_zero, zero_add, hmapΔ]

private lemma eq_of_monic_irreducible_dvd_monic {K : Type*} [Field K] {q Q : K[X]}
    (hqm : q.Monic) (hQm : Q.Monic) (hQd : Q.natDegree = 2)
    (hdvd : q ∣ Q) (hqd : q.natDegree = 2) : q = Q := by
  rcases hdvd with ⟨r, hr⟩
  have hrm : r.Monic := Polynomial.Monic.of_mul_monic_left hqm (hr ▸ hQm)
  have hrd : r.natDegree = 0 := by have := hr ▸ hqm.natDegree_mul hrm; omega
  rw [hr, Polynomial.eq_one_of_monic_natDegree_zero hrm hrd, mul_one]

private lemma natDegree_eq_one_of_irreducible_dvd_X_sub_C {K : Type*} [Field K] {q : K[X]} {r : K}
    (hqi : Irreducible q) (hdvd : q ∣ Polynomial.X - Polynomial.C r) : q.natDegree = 1 := by
  have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_sub_C_ne_zero r)
  rw [Polynomial.natDegree_X_sub_C] at hle
  have hpos := natDegree_pos_of_not_isUnit hqi.ne_zero hqi.not_isUnit; omega

private lemma dvd_C_mul_iff_of_ne_zero {K : Type*} [Field K] {q P : K[X]} {s : K} (hs : s ≠ 0) :
    q ∣ Polynomial.C s * P ↔ q ∣ P := (Polynomial.isUnit_C.mpr hs.isUnit).dvd_mul_left

private lemma irred_dvd_mul_X_sub_C {K : Type*} [Field K] {q P : K[X]} {r : K}
    (hqi : Irreducible q) (hdvd : q ∣ P * (Polynomial.X - Polynomial.C r)) :
    q ∣ P ∨ q.natDegree = 1 :=
  (UniqueFactorizationMonoid.irreducible_iff_prime.mp hqi).dvd_or_dvd hdvd |>.imp_right
    (natDegree_eq_one_of_irreducible_dvd_X_sub_C hqi)

/-! ### 4. Explicit factorizations for all `24` degree-`≤ 2` splitting triples -/

private lemma shiftedProfileDiff_expand (a b c : ℕ) :
    shiftedProfileDiff a b c =
      (Polynomial.C (RatFunc.X : RatFunc ℚ)) ^ a *
        (1 - Polynomial.C (RatFunc.X : RatFunc ℚ)) ^ b *
        (1 + Polynomial.C (RatFunc.X : RatFunc ℚ)) ^ c -
      Polynomial.X ^ a * (1 - Polynomial.X) ^ b * (1 + Polynomial.X) ^ c := by
  simp [shiftedProfileDiff, profilePoly]

private lemma deg2_linear_split {a b c : ℕ} {s r₁ r₂ : RatFunc ℚ} (hs : s ≠ 0)
    (hfac : shiftedProfileDiff a b c =
      Polynomial.C s * (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) :
    SplitsIntoAtMostQuadratics a b c ∧ ¬ GeneratesQuadraticField a b c := by
  have hall : ∀ q : (RatFunc ℚ)[X], Irreducible q → q ∣ shiftedProfileDiff a b c →
      q.natDegree = 1 := fun q hqi hdvd ↦ by
    rw [hfac] at hdvd
    rcases irred_dvd_mul_X_sub_C hqi hdvd with hd1 | hdeg1
    · exact natDegree_eq_one_of_irreducible_dvd_X_sub_C hqi ((dvd_C_mul_iff_of_ne_zero hs).mp hd1)
    · exact hdeg1
  refine ⟨fun q hqi hdvd ↦ (hall q hqi hdvd).le.trans (by decide),
    fun ⟨_, q, hqi, hdvd, hdeg⟩ ↦ ?_⟩
  have := hall q hqi hdvd; omega

/-- The degree-`2` triple `(2, 0, 0)` splits into two linear factors `-(X - u) * (X + u)` over
`RatFunc ℚ`, so every irreducible factor has degree at most `2` while no irreducible quadratic
factor exists. -/
theorem splitsIntoAtMostQuadratics_two_zero_zero :
    SplitsIntoAtMostQuadratics 2 0 0 ∧ ¬ GeneratesQuadraticField 2 0 0 := by
  refine deg2_linear_split (s := -1) (r₁ := RatFunc.X) (r₂ := -RatFunc.X) (by norm_num) ?_
  rw [shiftedProfileDiff_expand]; simp only [map_neg, map_one]; ring

/-- Every admissible triple of total degree `2` splits into linear factors over `RatFunc ℚ`,
satisfying `SplitsIntoAtMostQuadratics` while failing `GeneratesQuadraticField`. -/
theorem splitsIntoAtMostQuadratics_of_deg_two {a b c : ℕ} (hdeg : a + b + c = 2) :
    SplitsIntoAtMostQuadratics a b c ∧ ¬ GeneratesQuadraticField a b c := by
  have h002 : SplitsIntoAtMostQuadratics 0 0 2 ∧ ¬ GeneratesQuadraticField 0 0 2 := by
    refine deg2_linear_split (s := -1) (r₁ := RatFunc.X) (r₂ := -2 - RatFunc.X) (by norm_num) ?_
    rw [shiftedProfileDiff_expand]; simp only [map_sub, map_neg, map_one, map_ofNat]; ring
  have h101 : SplitsIntoAtMostQuadratics 1 0 1 ∧ ¬ GeneratesQuadraticField 1 0 1 := by
    refine deg2_linear_split (s := -1) (r₁ := RatFunc.X) (r₂ := -1 - RatFunc.X) (by norm_num) ?_
    rw [shiftedProfileDiff_expand]; simp only [map_sub, map_neg, map_one]; ring
  have h011 : SplitsIntoAtMostQuadratics 0 1 1 ∧ ¬ GeneratesQuadraticField 0 1 1 := by
    refine deg2_linear_split (s := 1) (r₁ := RatFunc.X) (r₂ := -RatFunc.X) (by norm_num) ?_
    rw [shiftedProfileDiff_expand]; simp only [map_neg, map_one]; ring
  rcases (by omega : (a = 2 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 2) ∨
      (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 1)) with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · exact splitsIntoAtMostQuadratics_two_zero_zero
  · rw [splitsIntoAtMostQuadratics_swap, generatesQuadraticField_swap]; exact h002
  · exact h002
  · rw [splitsIntoAtMostQuadratics_swap, generatesQuadraticField_swap]; exact h101
  · exact h101
  · exact h011

private lemma gen_and_unique_of_hor {a b c : ℕ} {Q : (RatFunc ℚ)[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = 2) (hQi : Irreducible Q)
    (hQdvd : Q ∣ shiftedProfileDiff a b c)
    (hor : ∀ q : (RatFunc ℚ)[X], Irreducible q → q ∣ shiftedProfileDiff a b c →
      q.natDegree = 1 ∨ q ∣ Q) :
    GeneratesQuadraticField a b c ∧
      ∀ q : (RatFunc ℚ)[X], q.Monic → Irreducible q → q ∣ shiftedProfileDiff a b c →
        q.natDegree = 2 → q = Q :=
  ⟨⟨fun q hqi hdvd ↦ (hor q hqi hdvd).elim (fun h1 ↦ by omega)
      (fun hQ ↦ (Polynomial.natDegree_le_of_dvd hQ hQm.ne_zero).trans hQd.le),
    ⟨Q, hQi, hQdvd, hQd⟩⟩,
   fun q hqm hqi hdvd hqd ↦ (hor q hqi hdvd).elim (fun h1 ↦ by omega)
      (fun hQ ↦ eq_of_monic_irreducible_dvd_monic hqm hQm hQd hQ hqd)⟩

private noncomputable def cubicQuadFactor (b₀ c₁ c₀ : ℚ) : (RatFunc ℚ)[X] :=
  ratFuncQuad 1 b₀ 1 c₁ c₀

private noncomputable def quarticQuadFactor (c₀ q₁ q₀ : ℚ) : (RatFunc ℚ)[X] :=
  ratFuncQuad 0 (-c₀) 1 q₁ q₀

private def cubicDiscClass (q : (RatFunc ℚ)[X]) : Prop :=
  (∃ β : ℚ, quadDiscriminant q = -3 * ((RatFunc.X : RatFunc ℚ) + (β : RatFunc ℚ)) ^ 2) ∨
  (∃ s α β : ℚ, s ≠ 0 ∧ α ≠ 0 ∧
    quadDiscriminant q = (s : RatFunc ℚ) ^ 2 *
      (4 * ((α : RatFunc ℚ) * RatFunc.X + (β : RatFunc ℚ)) -
        3 * ((α : RatFunc ℚ) * RatFunc.X + (β : RatFunc ℚ)) ^ 2)) ∨
  quadDiscriminant q = 4 - 3 * (RatFunc.X : RatFunc ℚ) ^ 2

private lemma cubic_pack {a b c : ℕ} (s b₀ c₁ c₀ : ℚ) (hs : s ≠ 0)
    (hfac : shiftedProfileDiff a b c = Polynomial.C (s : RatFunc ℚ) *
      (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) * cubicQuadFactor b₀ c₁ c₀)
    (hcls : cubicDiscClass (cubicQuadFactor b₀ c₁ c₀)) :
    GeneratesQuadraticField a b c ∧ ∃! q : (RatFunc ℚ)[X], q.Monic ∧ Irreducible q ∧
      q ∣ shiftedProfileDiff a b c ∧ q.natDegree = 2 ∧ cubicDiscClass q := by
  obtain ⟨hQm, hQd, hQi⟩ := irreducible_quad_ratfunc 1 b₀ 1 c₁ c₀ (by norm_num)
  have hQdvd : cubicQuadFactor b₀ c₁ c₀ ∣ shiftedProfileDiff a b c := hfac ▸ dvd_mul_left _ _
  obtain ⟨hg, hun⟩ := gen_and_unique_of_hor hQm hQd hQi hQdvd fun q hqi hdvd ↦ by
    rw [hfac] at hdvd
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hqi).dvd_or_dvd hdvd |>.imp_left
      fun h1 ↦ natDegree_eq_one_of_irreducible_dvd_X_sub_C hqi
        ((dvd_C_mul_iff_of_ne_zero (Rat.cast_ne_zero.mpr hs)).mp h1)
  exact ⟨hg, cubicQuadFactor b₀ c₁ c₀, ⟨hQm, hQi, hQdvd, hQd, hcls⟩,
    fun q hq ↦ hun q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1⟩

private lemma deg4_quad_split {a b c : ℕ} (s c₀ q₁ q₀ : ℚ) (hs : s ≠ 0)
    (hc₀ : c₀ ∈ ({0, 1, -1, 2, -2} : Finset ℚ))
    (hfac : shiftedProfileDiff a b c = Polynomial.C (s : RatFunc ℚ) *
      (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) *
      (Polynomial.X - Polynomial.C ((c₀ : RatFunc ℚ) - RatFunc.X)) *
      quarticQuadFactor c₀ q₁ q₀) :
    GeneratesQuadraticField a b c ∧
      ∀ q : (RatFunc ℚ)[X], q.Monic → Irreducible q → q ∣ shiftedProfileDiff a b c →
        q.natDegree = 2 → ∃ c' ∈ ({0, 1, -1, 2, -2} : Finset ℚ), q.coeff 1 = -(c' : RatFunc ℚ) := by
  obtain ⟨hQm, hQd, hQi⟩ := irreducible_quad_ratfunc 0 (-c₀) 1 q₁ q₀ (by norm_num)
  have hQdvd : quarticQuadFactor c₀ q₁ q₀ ∣ shiftedProfileDiff a b c := hfac ▸ dvd_mul_left _ _
  obtain ⟨hg, hun⟩ := gen_and_unique_of_hor hQm hQd hQi hQdvd fun q hqi hdvd ↦ by
    rw [hfac] at hdvd
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hqi).dvd_or_dvd hdvd |>.imp_left
      fun h12 ↦ (irred_dvd_mul_X_sub_C hqi h12).elim (fun h1 ↦
        natDegree_eq_one_of_irreducible_dvd_X_sub_C hqi
          ((dvd_C_mul_iff_of_ne_zero (Rat.cast_ne_zero.mpr hs)).mp h1)) id
  have hcoeff : (quarticQuadFactor c₀ q₁ q₀).coeff 1 = -(c₀ : RatFunc ℚ) := by
    rw [quarticQuadFactor, ratFuncQuad]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_one, Polynomial.coeff_C_of_ne_zero one_ne_zero, mul_one, add_zero]; simp
  exact ⟨hg, fun q hqm hqi hdvd hqd ↦ ⟨c₀, hc₀, hun q hqm hqi hdvd hqd ▸ hcoeff⟩⟩

private def cubicTriples10 : Finset (ℕ × ℕ × ℕ) :=
  {(3, (0, 0)), (0, (3, 0)), (0, (0, 3)), (2, (1, 0)), (2, (0, 1)),
   (1, (2, 0)), (1, (0, 2)), (0, (2, 1)), (0, (1, 2)), (1, (1, 1))}

private def quarticTriples7 : Finset (ℕ × ℕ × ℕ) :=
  {(4, (0, 0)), (0, (4, 0)), (0, (0, 4)), (2, (2, 0)), (2, (0, 2)), (0, (2, 2)), (2, (1, 1))}

private lemma cubic_mem_props {a b c : ℕ} (hm : (a, (b, c)) ∈ cubicTriples10) :
    GeneratesQuadraticField a b c ∧
      ∃! q : (RatFunc ℚ)[X], q.Monic ∧ Irreducible q ∧ q ∣ shiftedProfileDiff a b c ∧
        q.natDegree = 2 ∧ cubicDiscClass q := by
  have hd (b₀ c₁ c₀ : ℚ) : quadDiscriminant (cubicQuadFactor b₀ c₁ c₀) =
      ((RatFunc.X : RatFunc ℚ) + (b₀ : RatFunc ℚ)) ^ 2 -
        4 * ((RatFunc.X : RatFunc ℚ) ^ 2 + (c₁ : RatFunc ℚ) * RatFunc.X + (c₀ : RatFunc ℚ)) := by
    rw [cubicQuadFactor, ratFuncQuad, quadDiscriminant_X_sq_add]; push_cast; ring
  have hmxd {b₀ c₁ c₀ s α β : ℚ} (hs : s ≠ 0) (hα : α ≠ 0)
      (he : quadDiscriminant (cubicQuadFactor b₀ c₁ c₀) = (s : RatFunc ℚ) ^ 2 *
        (4 * ((α : RatFunc ℚ) * RatFunc.X + (β : RatFunc ℚ)) -
          3 * ((α : RatFunc ℚ) * RatFunc.X + (β : RatFunc ℚ)) ^ 2)) :
      cubicDiscClass (cubicQuadFactor b₀ c₁ c₀) := Or.inr (Or.inl ⟨s, α, β, hs, hα, he⟩)
  simp only [cubicTriples10, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine cubic_pack (-1) 0 0 0 (by norm_num) ?_ (Or.inl ⟨0, by rw [hd]; push_cast; ring⟩)
    rw [shiftedProfileDiff_expand, cubicQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_mul, map_pow, map_neg, map_zero, map_one]; ring
  · refine cubic_pack 1 (-3) (-3) 3 (by norm_num) ?_ (Or.inl ⟨-1, by rw [hd]; push_cast; ring⟩)
    rw [shiftedProfileDiff_expand, cubicQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_mul, map_pow, map_neg, map_one, map_ofNat]; ring
  · refine cubic_pack (-1) 3 3 3 (by norm_num) ?_ (Or.inl ⟨1, by rw [hd]; push_cast; ring⟩)
    rw [shiftedProfileDiff_expand, cubicQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_mul, map_pow, map_neg, map_one, map_ofNat]; ring
  · refine cubic_pack 1 (-1) (-1) 0 (by norm_num) ?_
      (hmxd (s := 1) (α := -1) (β := 1) (by norm_num) (by norm_num) (by rw [hd]; push_cast; ring))
    rw [shiftedProfileDiff_expand, cubicQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_mul, map_pow, map_neg, map_zero, map_one]; ring
  · refine cubic_pack (-1) 1 1 0 (by norm_num) ?_
      (hmxd (s := 1) (α := 1) (β := 1) (by norm_num) (by norm_num) (by rw [hd]; push_cast; ring))
    rw [shiftedProfileDiff_expand, cubicQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_mul, map_pow, map_neg, map_zero, map_one]; ring
  · refine cubic_pack (-1) (-2) (-2) 1 (by norm_num) ?_
      (hmxd (s := 1) (α := 1) (β := 0) (by norm_num) (by norm_num) (by rw [hd]; push_cast; ring))
    rw [shiftedProfileDiff_expand, cubicQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_mul, map_pow, map_neg, map_one, map_ofNat]; ring
  · refine cubic_pack (-1) 2 2 1 (by norm_num) ?_
      (hmxd (s := 1) (α := -1) (β := 0) (by norm_num) (by norm_num) (by rw [hd]; push_cast; ring))
    rw [shiftedProfileDiff_expand, cubicQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_mul, map_pow, map_neg, map_one, map_ofNat]; ring
  · refine cubic_pack (-1) (-1) (-1) (-1) (by norm_num) ?_ (hmxd (s := 2)
      (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) (by rw [hd]; push_cast; ring))
    rw [shiftedProfileDiff_expand, cubicQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_mul, map_pow, map_neg, map_one]; ring
  · refine cubic_pack 1 1 1 (-1) (by norm_num) ?_ (hmxd (s := 2)
      (α := -1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) (by rw [hd]; push_cast; ring))
    rw [shiftedProfileDiff_expand, cubicQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_mul, map_pow, map_neg, map_one]; ring
  · refine cubic_pack 1 0 0 (-1) (by norm_num) ?_
      (Or.inr (Or.inr (by rw [hd]; push_cast; ring)))
    rw [shiftedProfileDiff_expand, cubicQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_mul, map_pow, map_neg, map_zero, map_one]; ring

private lemma quartic_mem_props {a b c : ℕ} (hm : (a, (b, c)) ∈ quarticTriples7) :
    GeneratesQuadraticField a b c ∧
    ∀ q : (RatFunc ℚ)[X], q.Monic → Irreducible q → q ∣ shiftedProfileDiff a b c →
      q.natDegree = 2 → ∃ c₀ ∈ ({0, 1, -1, 2, -2} : Finset ℚ), q.coeff 1 = -(c₀ : RatFunc ℚ) := by
  simp only [quarticTriples7, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine deg4_quad_split (-1) 0 0 0 (by norm_num) (by simp) ?_
    rw [shiftedProfileDiff_expand, quarticQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_zero, map_one]; ring
  · refine deg4_quad_split (-1) 2 (-2) 2 (by norm_num) (by simp) ?_
    rw [shiftedProfileDiff_expand, quarticQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_zero, map_one, map_ofNat]; ring
  · refine deg4_quad_split (-1) (-2) 2 2 (by norm_num) (by simp) ?_
    rw [shiftedProfileDiff_expand, quarticQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_zero, map_one, map_ofNat]; ring
  · refine deg4_quad_split (-1) 1 (-1) 0 (by norm_num) (by simp) ?_
    rw [shiftedProfileDiff_expand, quarticQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_zero, map_one]; ring
  · refine deg4_quad_split (-1) (-1) 1 0 (by norm_num) (by simp) ?_
    rw [shiftedProfileDiff_expand, quarticQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_zero, map_one]; ring
  · refine deg4_quad_split (-1) 0 0 (-2) (by norm_num) (by simp) ?_
    rw [shiftedProfileDiff_expand, quarticQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_zero, map_one, map_ofNat]; ring
  · refine deg4_quad_split 1 0 0 (-1) (by norm_num) (by simp) ?_
    rw [shiftedProfileDiff_expand, quarticQuadFactor, ratFuncQuad]; push_cast
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_zero, map_one]; ring

/-- The positive-sign quadratic factor `X ^ 2 + u * X + (u ^ 2 - 1)` of
`shiftedProfileDiff 2 2 2`. -/
noncomputable def sexticQuadPlus : (RatFunc ℚ)[X] :=
  Polynomial.X ^ 2 + Polynomial.C (RatFunc.X : RatFunc ℚ) * Polynomial.X +
    Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ 2 - 1)

/-- The negative-sign quadratic factor `X ^ 2 - u * X + (u ^ 2 - 1)` of
`shiftedProfileDiff 2 2 2`. -/
noncomputable def sexticQuadMinus : (RatFunc ℚ)[X] :=
  Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : RatFunc ℚ) * Polynomial.X +
    Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ 2 - 1)

/-- Explicit factorization of `shiftedProfileDiff 2 2 2` into two linear factors and the two
quadratic factors `sexticQuadPlus` and `sexticQuadMinus`. -/
theorem shiftedProfileDiff_two_two_two :
    shiftedProfileDiff 2 2 2 =
      -(Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) *
        (Polynomial.X + Polynomial.C (RatFunc.X : RatFunc ℚ)) *
        sexticQuadPlus * sexticQuadMinus := by
  rw [shiftedProfileDiff_expand, sexticQuadPlus, sexticQuadMinus]
  simp only [map_sub, map_pow, map_one]; ring

private lemma sexticQuadPlus_props :
    sexticQuadPlus.Monic ∧ sexticQuadPlus.natDegree = 2 ∧ Irreducible sexticQuadPlus := by
  have heq : ratFuncQuad 1 0 1 0 (-1) = sexticQuadPlus := by
    rw [ratFuncQuad, sexticQuadPlus]; push_cast
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_zero, map_one]; ring
  exact heq ▸ irreducible_quad_ratfunc 1 0 1 0 (-1) (by norm_num)

private lemma sexticQuadMinus_props :
    sexticQuadMinus.Monic ∧ sexticQuadMinus.natDegree = 2 ∧ Irreducible sexticQuadMinus := by
  have heq : ratFuncQuad (-1) 0 1 0 (-1) = sexticQuadMinus := by
    rw [ratFuncQuad, sexticQuadMinus, Rat.cast_neg, Rat.cast_one, Rat.cast_zero, neg_one_mul,
      add_zero, one_mul, zero_mul, add_zero, map_neg, neg_mul, sub_eq_add_neg, add_comm,
      ← sub_eq_add_neg, Polynomial.C_sub]
    ring
  exact heq ▸ irreducible_quad_ratfunc (-1) 0 1 0 (-1) (by norm_num)

/-- `sexticQuadPlus` is irreducible over `RatFunc ℚ`. -/
theorem irreducible_sexticQuadPlus : Irreducible sexticQuadPlus := sexticQuadPlus_props.2.2

/-- `sexticQuadMinus` is irreducible over `RatFunc ℚ`. -/
theorem irreducible_sexticQuadMinus : Irreducible sexticQuadMinus := sexticQuadMinus_props.2.2

/-- Both `sexticQuadPlus` and `sexticQuadMinus` have discriminant `4 - 3 * u ^ 2`. -/
theorem quadDiscriminant_sexticQuad :
    quadDiscriminant sexticQuadPlus = 4 - 3 * (RatFunc.X : RatFunc ℚ) ^ 2 ∧
      quadDiscriminant sexticQuadMinus = 4 - 3 * (RatFunc.X : RatFunc ℚ) ^ 2 := by
  refine ⟨by rw [sexticQuadPlus, quadDiscriminant_X_sq_add]; ring, ?_⟩
  have hm : sexticQuadMinus = Polynomial.X ^ 2 +
      Polynomial.C (-(RatFunc.X : RatFunc ℚ)) * Polynomial.X +
      Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ 2 - 1) := by
    rw [sexticQuadMinus, map_neg]; ring
  rw [hm, quadDiscriminant_X_sq_add]; ring

private lemma irred_dvd_two_two_two_cases {q : (RatFunc ℚ)[X]} (hqi : Irreducible q)
    (hdvd : q ∣ shiftedProfileDiff 2 2 2) :
    q.natDegree = 1 ∨ q ∣ sexticQuadPlus ∨ q ∣ sexticQuadMinus := by
  have hfac : shiftedProfileDiff 2 2 2 =
      Polynomial.C (-1 : RatFunc ℚ) * (Polynomial.X - Polynomial.C (RatFunc.X : RatFunc ℚ)) *
        (Polynomial.X - Polynomial.C (-(RatFunc.X : RatFunc ℚ))) *
        sexticQuadPlus * sexticQuadMinus := by rw [shiftedProfileDiff_two_two_two]; simp
  rw [hfac] at hdvd
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hqi
  rcases hp.dvd_or_dvd hdvd with h123 | hM
  · rcases hp.dvd_or_dvd h123 with h12 | hP
    · rcases irred_dvd_mul_X_sub_C hqi h12 with h1 | hd1
      · exact Or.inl (natDegree_eq_one_of_irreducible_dvd_X_sub_C hqi
          ((dvd_C_mul_iff_of_ne_zero (by norm_num)).mp h1))
      · exact Or.inl hd1
    · exact Or.inr (Or.inl hP)
  · exact Or.inr (Or.inr hM)

/-- The monic irreducible quadratic divisors of `shiftedProfileDiff 2 2 2` in `(RatFunc ℚ)[X]` are
precisely `sexticQuadPlus` and `sexticQuadMinus`. -/
theorem monic_irreducible_quad_dvd_two_two_two_iff {q : (RatFunc ℚ)[X]}
    (hqm : q.Monic) (hqi : Irreducible q) :
    q ∣ shiftedProfileDiff 2 2 2 ∧ q.natDegree = 2 ↔
      q = sexticQuadPlus ∨ q = sexticQuadMinus := by
  rcases sexticQuadPlus_props with ⟨hPm, hPd, _⟩
  rcases sexticQuadMinus_props with ⟨hMm, hMd, _⟩
  refine ⟨fun ⟨hdvd, hqd⟩ ↦ ?_, ?_⟩
  · rcases irred_dvd_two_two_two_cases hqi hdvd with hd1 | hP | hM
    · omega
    · exact Or.inl (eq_of_monic_irreducible_dvd_monic hqm hPm hPd hP hqd)
    · exact Or.inr (eq_of_monic_irreducible_dvd_monic hqm hMm hMd hM hqd)
  · rintro (rfl | rfl)
    · exact ⟨shiftedProfileDiff_two_two_two ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _, hPd⟩
    · exact ⟨shiftedProfileDiff_two_two_two ▸ dvd_mul_left _ _, hMd⟩

/-- The sextic triple `(2, 2, 2)` generates a quadratic extension over `RatFunc ℚ`. -/
theorem generatesQuadraticField_two_two_two : GeneratesQuadraticField 2 2 2 := by
  rcases sexticQuadPlus_props with ⟨hPm, hPd, hPi⟩
  rcases sexticQuadMinus_props with ⟨hMm, hMd, _⟩
  refine ⟨fun q hqi hdvd ↦ ?_, sexticQuadPlus, hPi,
    shiftedProfileDiff_two_two_two ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _, hPd⟩
  rcases irred_dvd_two_two_two_cases hqi hdvd with hd1 | hP | hM
  · omega
  · exact (Polynomial.natDegree_le_of_dvd hP hPm.ne_zero).trans hPd.le
  · exact (Polynomial.natDegree_le_of_dvd hM hMm.ne_zero).trans hMd.le

/-! ### 5. Gauss's lemma descent and squarefree Frobenius certificates for the `77` rejections -/

private def MonicDegLeTwoProd {R : Type*} [CommRing R] (f : R[X]) : Prop :=
  ∃ L : List R[X], (∀ g ∈ L, g.Monic ∧ g.natDegree ≤ 2) ∧ L.prod = f

private lemma monicDegLeTwoProd_of_field {K : Type*} [Field K] {f : K[X]} (hf : f.Monic)
    (hsplit : ∀ q : K[X], Irreducible q → q ∣ f → q.natDegree ≤ 2) :
    MonicDegLeTwoProd f := by
  suffices ∀ n (p : K[X]), p.natDegree = n → p.Monic →
      (∀ q : K[X], Irreducible q → q ∣ p → q.natDegree ≤ 2) → MonicDegLeTwoProd p from
    this f.natDegree f rfl hf hsplit
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hpn hpm hps
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨[], by simp, (Polynomial.eq_one_of_monic_natDegree_zero hpm hpn).symm⟩
    · have hnu : ¬ IsUnit p := fun hu ↦ hn0 (hpn ▸ Polynomial.natDegree_eq_zero_of_isUnit hu)
      obtain ⟨q, hqi, hqdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hpm.ne_zero
      let q₀ : K[X] := q * Polynomial.C q.leadingCoeff⁻¹
      have hq₀m : q₀.Monic := Polynomial.monic_mul_leadingCoeff_inv hqi.ne_zero
      have hassoc : Associated q q₀ :=
        ⟨Units.map Polynomial.C.toMonoidHom (Units.mk0 q.leadingCoeff⁻¹
          (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hqi.ne_zero))), by simp [q₀]⟩
      have hq₀i : Irreducible q₀ := hassoc.irreducible hqi
      have hq₀deg : q₀.natDegree = q.natDegree := by
        simp [q₀, Polynomial.natDegree_mul_C,
          inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hqi.ne_zero)]
      have hq₀pos := natDegree_pos_of_not_isUnit hq₀m.ne_zero hq₀i.not_isUnit
      rcases hassoc.symm.dvd.trans hqdvd with ⟨r, hr⟩
      have hrm : r.Monic := Polynomial.Monic.of_mul_monic_left hq₀m (hr ▸ hpm)
      have hrlt : r.natDegree < n := by have := hr ▸ hq₀m.natDegree_mul hrm; omega
      obtain ⟨L, hLm, hLp⟩ := ih r.natDegree hrlt r rfl hrm fun w hwi hwd ↦
        hps w hwi (hwd.trans ⟨q₀, by rw [hr, mul_comm]⟩)
      refine ⟨q₀ :: L, fun g hg ↦ ?_, by rw [List.prod_cons, hLp, ← hr]⟩
      rcases List.mem_cons.mp hg with rfl | hgl
      · exact ⟨hq₀m, hq₀deg ▸ hps q hqi hqdvd⟩
      · exact hLm g hgl

private lemma map_list_prod {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (L : List R[X]) : (L.map (Polynomial.map φ)).prod = L.prod.map φ := by
  induction L <;> simp [*, Polynomial.map_mul]

private lemma monicDegLeTwoProd_of_fractionRing {R : Type*} [CommRing R]
    [IsIntegrallyClosed R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {f : R[X]} (hf : f.Monic) (hK : MonicDegLeTwoProd (f.map (algebraMap R K))) :
    MonicDegLeTwoProd f := by
  rcases hK with ⟨L, hLm, hLp⟩
  have hinj := IsFractionRing.injective R K
  have hlift_elem : ∀ g ∈ L, ∃ g' : R[X],
      g'.Monic ∧ g'.natDegree ≤ 2 ∧ g'.map (algebraMap R K) = g := fun g hgL ↦ by
    rcases hLm g hgL with ⟨hgm, hgd⟩
    obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hf (hLp ▸ List.dvd_prod hgL)
    rw [hgm.leadingCoeff, Polynomial.C_1, mul_one] at hg'
    exact ⟨g', hinj (by rw [← Polynomial.leadingCoeff_map_of_injective hinj g', hg',
      hgm.leadingCoeff, map_one]),
      by rwa [← Polynomial.natDegree_map_eq_of_injective hinj g', hg'], hg'⟩
  have hlift_list : ∀ M : List K[X],
      (∀ g ∈ M, ∃ g' : R[X], g'.Monic ∧ g'.natDegree ≤ 2 ∧ g'.map (algebraMap R K) = g) →
      ∃ M' : List R[X], (∀ g' ∈ M', g'.Monic ∧ g'.natDegree ≤ 2) ∧
        M'.map (Polynomial.map (algebraMap R K)) = M := by
    intro M
    induction M with
    | nil => intro _; exact ⟨[], by simp, rfl⟩
    | cons g gs ih =>
      intro hM
      obtain ⟨g', hg'm, hg'd, hg'eq⟩ := hM g List.mem_cons_self
      obtain ⟨gs', hgs'm, hgs'eq⟩ := ih fun x hx ↦ hM x (List.mem_cons_of_mem g hx)
      refine ⟨g' :: gs', fun x hx ↦ ?_, by simp [hg'eq, hgs'eq]⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact ⟨hg'm, hg'd⟩
      · exact hgs'm x hxs
  obtain ⟨L', hL'm, hL'eq⟩ := hlift_list L hlift_elem
  exact ⟨L', hL'm, Polynomial.map_injective _ hinj (by rw [← map_list_prod, hL'eq, hLp])⟩

private lemma MonicDegLeTwoProd.map {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {f : R[X]} (hf : MonicDegLeTwoProd f) : MonicDegLeTwoProd (f.map φ) := by
  rcases hf with ⟨L, hLm, hLp⟩
  refine ⟨L.map (Polynomial.map φ), fun g' hg' ↦ ?_, by rw [map_list_prod, hLp]⟩
  rcases List.mem_map.mp hg' with ⟨g, hgL, rfl⟩
  exact ⟨(hLm g hgL).1.map φ, ((hLm g hgL).1.natDegree_map φ).trans_le (hLm g hgL).2⟩

private noncomputable def monicShiftedDiff (a b c : ℕ) {R : Type*} [CommRing R] (u : R) : R[X] :=
  monicProfile a b c R - Polynomial.C ((monicProfile a b c R).eval u)

private lemma map_monicShiftedDiff (a b c : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (u : R) :
    (monicShiftedDiff a b c u).map φ = monicShiftedDiff a b c (φ u) := by
  simp [monicShiftedDiff, monicProfile]

private lemma natDegree_monicShiftedDiff {a b c : ℕ} (h : 1 ≤ a + b + c) {R : Type*} [CommRing R]
    [Nontrivial R] (u : R) : (monicShiftedDiff a b c u).natDegree = a + b + c := by
  rw [monicShiftedDiff, sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt,
    natDegree_monicProfile]
  rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, natDegree_monicProfile]; exact h

private lemma monic_monicShiftedDiff {a b c : ℕ} (h : 1 ≤ a + b + c) {R : Type*} [CommRing R]
    (u : R) : (monicShiftedDiff a b c u).Monic := by
  nontriviality R
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_monicShiftedDiff h, monicShiftedDiff,
    Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero (by omega), sub_zero,
    ← natDegree_monicProfile a b c R, (monic_monicProfile a b c R).coeff_natDegree]

private lemma monicDegLeTwoProd_zmod_of_splits {a b c : ℕ} (hpos : 1 ≤ a + b + c)
    (hs : SplitsIntoAtMostQuadratics a b c) (p : ℕ) [Fact p.Prime] (u₀ : ℕ) :
    MonicDegLeTwoProd (monicShiftedDiff a b c (u₀ : ZMod p)) := by
  have hrf : monicShiftedDiff a b c (RatFunc.X : RatFunc ℚ) =
      -((-1 : (RatFunc ℚ)[X]) ^ b * shiftedProfileDiff a b c) := by
    have hev : (monicProfile a b c (RatFunc ℚ)).eval (RatFunc.X : RatFunc ℚ) =
        (-1 : RatFunc ℚ) ^ b * Polynomial.aeval (RatFunc.X : RatFunc ℚ) (profilePoly a b c ℚ) := by
      have h1 := congr_arg (Polynomial.eval (RatFunc.X : RatFunc ℚ))
        (neg_one_pow_mul_profilePoly a b c (RatFunc ℚ))
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
        Polynomial.eval_one] at h1
      rw [← h1]; congr 1; simp [profilePoly]
    rw [monicShiftedDiff, hev, shiftedProfileDiff, mul_sub, neg_one_pow_mul_profilePoly,
      map_mul, map_pow, map_neg, map_one]; ring
  have h1 : MonicDegLeTwoProd (monicShiftedDiff a b c (RatFunc.X : RatFunc ℚ)) := by
    refine monicDegLeTwoProd_of_field (monic_monicShiftedDiff hpos _) fun q hqi hqd ↦ ?_
    rw [hrf, ← neg_mul] at hqd
    exact hs q hqi ((IsUnit.pow b isUnit_one.neg).neg.dvd_mul_left.mp hqd)
  have h2 : MonicDegLeTwoProd (monicShiftedDiff a b c (Polynomial.X : ℚ[X])) := by
    apply monicDegLeTwoProd_of_fractionRing (K := RatFunc ℚ) (monic_monicShiftedDiff hpos _)
    rwa [map_monicShiftedDiff, RatFunc.algebraMap_X]
  have h3 : MonicDegLeTwoProd (monicShiftedDiff a b c ((u₀ : ℤ) : ℚ)) := by
    simpa [map_monicShiftedDiff] using h2.map (Polynomial.evalRingHom ((u₀ : ℤ) : ℚ))
  have h4 : MonicDegLeTwoProd (monicShiftedDiff a b c (u₀ : ℤ)) := by
    apply monicDegLeTwoProd_of_fractionRing (K := ℚ) (monic_monicShiftedDiff hpos _)
    simpa [map_monicShiftedDiff] using h3
  simpa [map_monicShiftedDiff] using h4.map (Int.castRingHom (ZMod p))

private lemma irreducible_dvd_X_pow_sq_sub_X {p : ℕ} [Fact p.Prime] {q : (ZMod p)[X]}
    (hq : Irreducible q) (hd : q.natDegree ≤ 2) :
    q ∣ Polynomial.X ^ (p ^ 2) - Polynomial.X := by
  have : Fact (Irreducible q) := ⟨hq⟩
  let pb := AdjoinRoot.powerBasis hq.ne_zero
  have : Finite (AdjoinRoot q) := Finite.of_equiv _ pb.basis.equivFun.toEquiv.symm
  cases nonempty_fintype (AdjoinRoot q)
  have hcard : Fintype.card (AdjoinRoot q) = p ^ q.natDegree := by
    rw [← FiniteField.pow_finrank_eq_card p (AdjoinRoot q), pb.finrank, AdjoinRoot.powerBasis_dim]
  have hpos := natDegree_pos_of_not_isUnit hq.ne_zero hq.not_isUnit
  let r : AdjoinRoot q := AdjoinRoot.root q
  have hr_pow : r ^ (p ^ 2) = r := by
    have hfc := FiniteField.pow_card r; rw [hcard] at hfc
    rcases (by omega : q.natDegree = 1 ∨ q.natDegree = 2) with hd1 | hd2
    · rw [hd1, pow_one] at hfc; rw [sq, pow_mul, hfc, hfc]
    · rwa [hd2] at hfc
  rw [← AdjoinRoot.mk_eq_zero]
  change (AdjoinRoot.mk q) (Polynomial.X ^ (p ^ 2) - Polynomial.X) = 0
  simp [r, hr_pow]

private lemma irred_natDegree_le_two_of_prod {K : Type*} [Field K] {f : K[X]}
    (hprod : MonicDegLeTwoProd f) {q : K[X]} (hq : Irreducible q) (hdvd : q ∣ f) :
    q.natDegree ≤ 2 := by
  rcases hprod with ⟨L, hLm, rfl⟩
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  induction L with
  | nil => exact False.elim (hq.not_isUnit (isUnit_of_dvd_one hdvd))
  | cons g gs ih =>
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_or_dvd hdvd with hg | hgs
    · have hgm := hLm g List.mem_cons_self
      exact (Polynomial.natDegree_le_of_dvd hg hgm.1.ne_zero).trans hgm.2
    · exact ih (fun x hx ↦ hLm x (List.mem_cons_of_mem g hx)) hgs

private lemma dvd_of_isCoprime_derivative {K : Type*} [Field K] {f T : K[X]}
    (hf : f ≠ 0) (hcop : IsCoprime f f.derivative)
    (hirr : ∀ q : K[X], Irreducible q → q ∣ f → q ∣ T) : f ∣ T := by
  suffices ∀ n (g : K[X]), g.natDegree = n → g ≠ 0 → IsCoprime g g.derivative →
      (∀ q : K[X], Irreducible q → q ∣ g → q ∣ T) → g ∣ T from
    this f.natDegree f rfl hf hcop hirr
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro g hgn hg0 hgcop hgirr
    by_cases hgu : IsUnit g
    · exact hgu.dvd
    · obtain ⟨q, hqi, r, hgr⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
      have hr0 : r ≠ 0 := fun h0 ↦ hg0 (by rw [hgr, h0, mul_zero])
      have hqpos := natDegree_pos_of_not_isUnit hqi.ne_zero hqi.not_isUnit
      have hrlt : r.natDegree < n := by
        rw [← hgn, hgr, Polynomial.natDegree_mul hqi.ne_zero hr0]; omega
      rcases hgcop with ⟨U, V, hUV⟩
      have hderiv : g.derivative = q.derivative * r + q * r.derivative := by
        rw [hgr, Polynomial.derivative_mul]
      have hq_ndvd_r : ¬ q ∣ r := by
        rintro ⟨h, rfl⟩
        have hqd1 : q ∣ 1 := by
          rw [← hUV, hderiv, hgr, Polynomial.derivative_mul]
          exact ⟨U * (q * h) + V * (q.derivative * h + (q.derivative * h + q * h.derivative)),
            by ring⟩
        exact hqi.not_isUnit (isUnit_of_dvd_one hqd1)
      have hrcop : IsCoprime r r.derivative :=
        ⟨U * q + V * q.derivative, V * q, by rw [← hUV, hderiv, hgr]; ring⟩
      have hr_dvd : r ∣ T := ih r.natDegree hrlt r rfl hr0 hrcop fun w hwi hwd ↦
        hgirr w hwi (hwd.trans ⟨q, by rw [hgr, mul_comm]⟩)
      rw [hgr]
      exact (hqi.coprime_iff_not_dvd.mpr hq_ndvd_r).mul_dvd (hgirr q hqi ⟨r, hgr⟩) hr_dvd

private noncomputable def ofNatCoeffs (p : ℕ) : List ℕ → (ZMod p)[X]
  | [] => 0
  | c :: cs => Polynomial.C (c : ZMod p) + Polynomial.X * ofNatCoeffs p cs

private lemma ofNatCoeffs_eq_zero_or_natDegree_lt (p : ℕ) :
    ∀ (cs : List ℕ) (d : ℕ), cs.length ≤ d →
      ofNatCoeffs p cs = 0 ∨ (ofNatCoeffs p cs).natDegree < d
  | [], _, _ => Or.inl rfl
  | _ :: _, 0, h => by simp at h
  | c :: cs, d + 1, h => by
    simp only [List.length_cons, Nat.succ_le_succ_iff] at h
    rcases ofNatCoeffs_eq_zero_or_natDegree_lt p cs d h with h0 | hlt
    · rw [ofNatCoeffs, h0, mul_zero, add_zero]
      exact Or.inr ((Polynomial.natDegree_C (c : ZMod p)).symm ▸ Nat.zero_lt_succ d)
    · refine Or.inr ((Polynomial.natDegree_add_le _ _).trans_lt ?_)
      rw [Polynomial.natDegree_C]
      refine max_lt (Nat.zero_lt_succ d) (Polynomial.natDegree_mul_le.trans_lt ?_)
      have hx := Polynomial.natDegree_X_le (R := ZMod p); omega

private lemma ofNatCoeffs_eq_zero_imp (p : ℕ) :
    ∀ {cs : List ℕ}, ofNatCoeffs p cs = 0 → ∀ c ∈ cs, (c : ZMod p) = 0
  | [], _, _, h => by simp at h
  | c :: cs, h0, x, hx => by
    have hc0 : (c : ZMod p) = 0 := by
      simpa [ofNatCoeffs] using congr_arg (fun q : (ZMod p)[X] ↦ q.coeff 0) h0
    have hcs0 : ofNatCoeffs p cs = 0 := by
      ext n; simpa [ofNatCoeffs] using congr_arg (fun q : (ZMod p)[X] ↦ q.coeff (n + 1)) h0
    exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hc0) (ofNatCoeffs_eq_zero_imp p hcs0 x)

private def addMod (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], bs => bs.map (· % p)
  | as, [] => as.map (· % p)
  | a :: as, b :: bs => ((a + b) % p) :: addMod p as bs

private lemma ofNatCoeffs_map_mod (p : ℕ) :
    ∀ (cs : List ℕ), ofNatCoeffs p (cs.map (· % p)) = ofNatCoeffs p cs
  | [] => rfl
  | c :: cs => by simp [ofNatCoeffs, ZMod.natCast_mod, ofNatCoeffs_map_mod p cs]

private lemma ofNatCoeffs_addMod (p : ℕ) :
    ∀ (as bs : List ℕ), ofNatCoeffs p (addMod p as bs) = ofNatCoeffs p as + ofNatCoeffs p bs
  | [], bs => by simp [addMod, ofNatCoeffs, ofNatCoeffs_map_mod]
  | _ :: _, [] => by simp [addMod, ofNatCoeffs, ofNatCoeffs_map_mod]
  | a :: as, b :: bs => by
    simp only [addMod, ofNatCoeffs, ofNatCoeffs_addMod p as bs, ZMod.natCast_mod, Nat.cast_add,
      map_add]; ring

private def scaleMod (p k : ℕ) (as : List ℕ) : List ℕ := as.map (fun a ↦ (k * a) % p)

private lemma ofNatCoeffs_scaleMod (p k : ℕ) :
    ∀ (as : List ℕ), ofNatCoeffs p (scaleMod p k as) = Polynomial.C (k : ZMod p) * ofNatCoeffs p as
  | [] => by simp [scaleMod, ofNatCoeffs]
  | a :: as => by
    rw [scaleMod, List.map_cons, ofNatCoeffs]
    change Polynomial.C (((k * a) % p : ℕ) : ZMod p) +
        Polynomial.X * ofNatCoeffs p (scaleMod p k as) =
      Polynomial.C (k : ZMod p) * (Polynomial.C (a : ZMod p) + Polynomial.X * ofNatCoeffs p as)
    rw [ofNatCoeffs_scaleMod p k as, ZMod.natCast_mod, Nat.cast_mul, map_mul]; ring

private def mulNat (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, bs => addMod p (scaleMod p a bs) (0 :: mulNat p as bs)

private lemma ofNatCoeffs_mulNat (p : ℕ) :
    ∀ (as bs : List ℕ), ofNatCoeffs p (mulNat p as bs) = ofNatCoeffs p as * ofNatCoeffs p bs
  | [], _ => by simp [mulNat, ofNatCoeffs]
  | a :: as, bs => by
    simp only [mulNat, ofNatCoeffs_addMod, ofNatCoeffs_scaleMod, ofNatCoeffs, Nat.cast_zero,
      map_zero, zero_add, ofNatCoeffs_mulNat p as bs]; ring

private def powNat (p : ℕ) (as : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => mulNat p as (powNat p as n)

private lemma ofNatCoeffs_powNat (p : ℕ) (as : List ℕ) :
    ∀ n : ℕ, ofNatCoeffs p (powNat p as n) = (ofNatCoeffs p as) ^ n
  | 0 => by simp [powNat, ofNatCoeffs]
  | n + 1 => by rw [powNat, ofNatCoeffs_mulNat, ofNatCoeffs_powNat p as n, pow_succ']

private def evalCoeffs (p : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, u => (c + u * evalCoeffs p cs u) % p

private lemma eval_ofNatCoeffs (p : ℕ) :
    ∀ (cs : List ℕ) (u : ℕ), (ofNatCoeffs p cs).eval (u : ZMod p) = (evalCoeffs p cs u : ZMod p)
  | [], _ => by simp [ofNatCoeffs, evalCoeffs]
  | c :: cs, u => by simp [ofNatCoeffs, evalCoeffs, ZMod.natCast_mod, eval_ofNatCoeffs p cs u]

private def derivNat (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | _ :: cs => addMod p cs (0 :: derivNat p cs)

private lemma ofNatCoeffs_derivNat (p : ℕ) :
    ∀ cs : List ℕ, ofNatCoeffs p (derivNat p cs) = (ofNatCoeffs p cs).derivative
  | [] => by simp [derivNat, ofNatCoeffs]
  | c :: cs => by
    rw [derivNat, ofNatCoeffs_addMod, ofNatCoeffs, ofNatCoeffs, ofNatCoeffs_derivNat p cs,
      map_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul]; simp

private def negMod (p : ℕ) (xs : List ℕ) : List ℕ := xs.map (fun x ↦ (p - x % p) % p)

private lemma ofNatCoeffs_negMod {p : ℕ} (hp : 1 ≤ p) :
    ∀ xs : List ℕ, ofNatCoeffs p (negMod p xs) = -ofNatCoeffs p xs
  | [] => by simp [negMod, ofNatCoeffs]
  | x :: xs => by
    have hneg : (((p - x % p) % p : ℕ) : ZMod p) = -(x : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt x hp)),
        ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
    rw [negMod, List.map_cons, ofNatCoeffs]
    change Polynomial.C (((p - x % p) % p : ℕ) : ZMod p) +
        Polynomial.X * ofNatCoeffs p (negMod p xs) = _
    rw [hneg, ofNatCoeffs_negMod hp xs, ofNatCoeffs, map_neg]; ring

private def polyEqMod (p : ℕ) (xs ys : List ℕ) : Bool :=
  (addMod p xs (negMod p ys)).all (fun z ↦ z % p == 0)

private lemma ofNatCoeffs_eq_of_polyEqMod {p : ℕ} (hp : 1 ≤ p) {xs ys : List ℕ}
    (heq : polyEqMod p xs ys = true) : ofNatCoeffs p xs = ofNatCoeffs p ys := by
  have hall0 : ∀ zs : List ℕ, zs.all (fun z ↦ z % p == 0) = true → ofNatCoeffs p zs = 0 := by
    intro zs; induction zs with
    | nil => intro _; rfl
    | cons z zs ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq]; rintro ⟨hz, hzs⟩
      simp [ofNatCoeffs, (ZMod.natCast_eq_zero_iff z p).mpr (Nat.dvd_of_mod_eq_zero hz), ih hzs]
  have hdiff := hall0 _ heq
  rw [ofNatCoeffs_addMod, ofNatCoeffs_negMod hp] at hdiff
  exact add_neg_eq_zero.mp hdiff

private def xPowSubX (p : ℕ) : List ℕ :=
  0 :: (p - 1) :: (List.replicate (p * p - 2) 0 ++ [1])

private lemma ofNatCoeffs_xPowSubX {p : ℕ} (hp : 2 ≤ p) :
    ofNatCoeffs p (xPowSubX p) = Polynomial.X ^ (p ^ 2) - Polynomial.X := by
  have hrep : ∀ k : ℕ, ofNatCoeffs p (List.replicate k 0 ++ [1]) = Polynomial.X ^ k := by
    intro k; induction k with
    | zero => simp [ofNatCoeffs]
    | succ k ih => simp [List.replicate_succ, ofNatCoeffs, ih, pow_succ']
  have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
  have hp2 : 4 ≤ p * p := Nat.mul_le_mul hp hp
  have hexp : Polynomial.X * (Polynomial.X * (Polynomial.X : (ZMod p)[X]) ^ (p * p - 2)) =
      Polynomial.X ^ (p ^ 2) := by rw [← pow_succ', ← pow_succ', sq]; congr 1; omega
  simp only [xPowSubX, ofNatCoeffs, hrep, hp1, Nat.cast_zero, map_zero, zero_add, map_neg, map_one]
  calc Polynomial.X * (-1 + Polynomial.X * Polynomial.X ^ (p * p - 2))
      = Polynomial.X * (Polynomial.X * Polynomial.X ^ (p * p - 2)) - Polynomial.X := by ring
    _ = Polynomial.X ^ (p ^ 2) - Polynomial.X := by rw [hexp]

private def profCoeffs (a b c p : ℕ) : List ℕ :=
  mulNat p (mulNat p (powNat p [0, 1] a) (powNat p [p - 1, 1] b)) (powNat p [1, 1] c)

private def modObstructionCert (a b c : ℕ) :
    ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ :=
  match a, b, c with
  | 0, 1, 3 => (3, 0, [1], [1, 2], [1, 2, 0, 1, 1, 1], [0, 1, 1, 1])
  | 0, 1, 4 => (5, 0, [1], [3, 0, 2],
      [2, 4, 2, 1, 2, 1, 4, 2, 3, 2, 4, 4, 3, 2, 1, 0, 2, 2, 2, 2, 1], [0, 0, 1, 0, 3])
  | 0, 2, 3 => (3, 0, [2], [1, 2], [0, 0, 0, 2, 1], [0, 2, 0, 0, 1])
  | 0, 2, 4 => (3, 0, [2], [2, 0, 1], [1, 2, 1, 1], [0, 0, 0, 1, 2, 2])
  | 0, 3, 3 => (5, 2, [3, 0, 3, 0, 1], [0, 0, 0, 3, 0, 4],
      [0, 2, 0, 4, 0, 4, 0, 4, 0, 3, 0, 2, 0, 2, 0, 1, 0, 3, 0, 1], [0, 0, 0, 1, 0, 1])
  | 0, 3, 4 => (3, 0, [1], [2, 2], [1, 2, 1], [0, 0, 2, 1, 0, 0, 2])
  | 0, 4, 4 => (7, 2, [2, 0, 2, 0, 5, 0, 3], [0, 0, 0, 3, 0, 5, 0, 4],
      [0, 6, 0, 1, 0, 5, 0, 6, 0, 5, 0, 6, 0, 5, 0, 3, 0, 2, 0, 1, 0, 5,
      0, 3, 0, 3, 0, 5, 0, 4, 0, 4, 0, 4, 0, 6, 0, 3, 0, 4, 0, 1], [0, 3, 0, 6, 0, 4])
  | 1, 0, 3 => (3, 1, [1], [0, 2], [0, 2, 2, 0, 0, 1], [0, 0, 2, 1])
  | 1, 0, 4 => (5, 2, [2], [0, 3, 3],
      [1, 3, 0, 3, 2, 1, 0, 4, 3, 0, 1, 0, 0, 2, 3, 1, 0, 0, 0, 1, 1], [2, 4, 3, 3, 4])
  | 1, 1, 2 => (5, 2, [1, 3], [1, 3, 3],
      [3, 3, 4, 0, 4, 1, 3, 0, 4, 0, 3, 2, 3, 1, 2, 4, 1, 1, 3, 2, 4, 1], [4, 1, 3, 4])
  | 1, 1, 3 => (7, 2, [2, 2, 3, 6], [3, 4, 5, 2, 3],
      [4, 5, 3, 6, 2, 0, 0, 3, 0, 2, 1, 3, 1, 5, 5, 4, 1, 6, 0, 3, 2, 1, 3,
      3, 1, 5, 0, 4, 3, 0, 4, 5, 5, 6, 4, 1, 4, 5, 3, 0, 2, 1, 4, 5, 1], [6, 0, 0, 1])
  | 1, 1, 4 => (5, 2, [3, 2, 0, 3, 4], [3, 0, 1, 0, 0, 1],
      [3, 2, 2, 0, 1, 0, 0, 3, 3, 3, 4, 1, 3, 2, 1, 2, 2, 2, 2, 1], [1, 1, 0, 4, 1, 2])
  | 1, 2, 2 => (7, 2, [0, 3, 5, 4], [1, 5, 2, 6, 2],
      [3, 6, 3, 3, 3, 0, 0, 1, 1, 1, 5, 6, 3, 2, 3, 4, 5, 4, 3, 6, 4, 6, 3,
      3, 1, 5, 3, 1, 2, 1, 1, 0, 5, 3, 1, 5, 5, 2, 4, 4, 3, 0, 2, 0, 1], [5, 6, 6, 1])
  | 1, 2, 3 => (5, 2, [0, 3, 0, 2, 1], [1, 0, 3, 2, 2, 4],
      [3, 0, 0, 4, 3, 1, 1, 2, 1, 4, 2, 3, 2, 4, 4, 1, 2, 3, 4, 1], [2, 1, 2, 2, 4, 4])
  | 1, 2, 4 => (5, 2, [1, 4, 2, 2, 4, 4], [3, 0, 2, 0, 1, 1, 3],
      [1, 1, 3, 3, 0, 0, 3, 3, 4, 3, 2, 2, 0, 0, 4, 2, 0, 3, 1], [2, 0, 3, 2, 1, 2])
  | 1, 3, 3 => (5, 2, [3, 2, 1, 1, 2, 2], [2, 4, 2, 0, 0, 4, 4],
      [0, 3, 4, 4, 2, 4, 3, 4, 1, 4, 0, 4, 0, 0, 1, 0, 3, 0, 1], [0, 1, 4, 0, 3, 1, 3])
  | 1, 3, 4 => (5, 3, [3, 2, 1, 1, 2, 2], [2, 0, 4, 3, 0, 3, 1],
      [2, 1, 0, 4, 3, 0, 0, 2, 2, 4, 0, 0, 0, 0, 1, 4, 4, 1], [3, 0, 3, 1, 2, 0, 0, 3])
  | 2, 0, 3 => (3, 1, [1], [0, 1], [0, 2, 0, 0, 1], [0, 0, 0, 1, 2])
  | 2, 0, 4 => (3, 1, [2], [0, 2, 2], [1, 1, 2, 1], [1, 0, 1, 2, 0, 2])
  | 2, 1, 2 => (5, 2, [4, 2, 2], [4, 1, 1, 3, 2],
      [1, 0, 0, 1, 2, 0, 2, 4, 1, 1, 2, 4, 2, 1, 2, 3, 3, 3, 2, 4, 1], [1, 4, 1, 2, 1])
  | 2, 1, 3 => (5, 2, [3, 1, 0, 2, 3], [1, 3, 2, 1, 2, 2],
      [0, 1, 0, 3, 3, 4, 1, 2, 4, 0, 1, 1, 3, 4, 3, 4, 4, 4, 3, 1], [0, 2, 0, 0, 1])
  | 2, 1, 4 => (5, 3, [3, 3, 1, 0, 4, 2], [3, 1, 0, 2, 1, 4, 4],
      [3, 1, 4, 4, 2, 0, 1, 0, 2, 4, 2, 3, 0, 1, 2, 2, 2, 2, 1], [4, 2, 0, 2, 4, 2, 4])
  | 2, 2, 3 => (5, 2, [3, 2, 4, 0, 1, 3], [3, 0, 2, 1, 0, 0, 1],
      [1, 2, 2, 3, 4, 3, 2, 0, 0, 1, 4, 3, 0, 4, 1, 2, 3, 4, 1], [3, 0, 0, 1, 0, 0, 1])
  | 2, 2, 4 => (5, 2, [1, 1, 3, 2, 3, 2, 4], [2, 2, 3, 4, 0, 1, 4, 2],
      [4, 0, 4, 0, 3, 0, 4, 2, 4, 4, 0, 0, 0, 4, 2, 0, 3, 1], [1, 4, 2, 2, 2, 3, 1])
  | 2, 3, 3 => (7, 2, [2, 0, 2, 0, 3, 0, 2], [0, 3, 0, 5, 0, 2, 0, 5],
      [0, 2, 0, 5, 0, 3, 0, 5, 0, 4, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5, 0, 2,
      0, 3, 0, 5, 0, 1, 0, 0, 0, 4, 0, 4, 0, 3, 0, 6, 0, 3, 0, 1], [0, 5, 0, 3, 0, 1, 0, 2])
  | 3, 0, 1 => (3, 1, [1], [2, 2], [1, 0, 2, 1, 2, 1], [2, 2, 1, 1])
  | 3, 0, 2 => (3, 1, [2], [2, 2], [2, 2, 0, 1, 1], [2, 1, 0, 2, 1])
  | 3, 0, 3 => (5, 1, [3, 0, 4, 3, 4], [4, 1, 2, 3, 0, 1],
      [2, 3, 2, 2, 3, 1, 3, 1, 1, 4, 2, 3, 1, 1, 4, 0, 0, 1, 2, 1], [1, 3, 1, 4, 0, 1])
  | 3, 0, 4 => (3, 1, [2], [1, 1], [1, 2, 1], [1, 1, 1, 2, 0, 0, 1])
  | 3, 1, 1 => (5, 2, [1], [0, 3, 0, 2],
      [3, 2, 1, 4, 1, 3, 2, 0, 4, 1, 2, 2, 1, 3, 1, 4, 1, 0, 1, 0, 1], [2, 2, 4, 4, 1])
  | 3, 1, 2 => (5, 2, [2, 0, 0, 1, 1], [0, 2, 1, 1, 3, 4],
      [1, 4, 1, 2, 1, 4, 1, 1, 4, 4, 4, 0, 2, 1, 2, 3, 3, 2, 4, 1], [2, 2, 2, 0, 2, 2])
  | 3, 1, 3 => (5, 2, [4, 0, 3, 0, 1, 4], [4, 3, 4, 3, 4, 0, 3],
      [3, 0, 2, 0, 2, 2, 1, 1, 3, 2, 1, 1, 1, 3, 4, 4, 4, 3, 1], [3, 4, 2, 3, 3, 4, 4])
  | 3, 1, 4 => (5, 2, [3, 0, 2, 3, 2, 3, 2], [3, 4, 4, 2, 1, 1, 0, 1],
      [1, 3, 2, 0, 1, 0, 3, 0, 2, 3, 0, 0, 1, 2, 2, 2, 2, 1], [3, 3, 1, 1, 4, 3, 4, 1])
  | 3, 2, 2 => (7, 2, [3], [0, 6, 0, 1],
      [3, 0, 0, 5, 6, 2, 0, 1, 3, 1, 1, 1, 4, 1, 0, 6, 0, 0, 6, 2, 5, 3,
      4, 0, 3, 0, 5, 0, 5, 5, 0, 6, 6, 1, 5, 2, 4, 0, 3, 0, 2, 0, 1], [6, 6, 0, 0, 5, 3, 2])
  | 3, 2, 3 => (5, 2, [4, 0, 1, 1, 4, 4], [2, 3, 1, 2, 0, 1, 2],
      [0, 3, 2, 3, 0, 0, 2, 3, 3, 1, 0, 0, 4, 1, 2, 3, 4, 1], [0, 2, 2, 3, 2, 0, 3])
  | 4, 0, 1 => (5, 1, [2], [0, 2, 2],
      [1, 4, 3, 1, 2, 0, 1, 2, 4, 1, 3, 4, 3, 0, 2, 1, 1, 4, 1, 4, 1], [2, 2, 1, 2, 3])
  | 4, 0, 2 => (3, 1, [2], [0, 1, 1], [2, 0, 1, 1], [2, 2, 1, 1, 1, 2])
  | 4, 0, 3 => (3, 1, [1], [0, 2], [0, 0, 1], [0, 2, 2, 0, 0, 0, 2])
  | 4, 0, 4 => (7, 2, [6, 0, 0, 5, 1, 1, 5], [3, 3, 3, 1, 2, 5, 0, 2],
      [3, 0, 4, 2, 2, 6, 1, 2, 2, 0, 0, 3, 0, 2, 0, 6, 0, 6, 6, 0, 4, 2,
      5, 3, 1, 6, 1, 2, 6, 1, 6, 0, 3, 5, 6, 0, 0, 0, 1, 3, 3, 1], [3, 6, 4, 2, 6, 1])
  | 4, 1, 1 => (7, 2, [1, 0, 0, 0, 1], [0, 0, 0, 2, 0, 1],
      [0, 6, 0, 3, 0, 0, 0, 4, 0, 4, 0, 4, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0,
      4, 0, 3, 0, 1, 0, 6, 0, 5, 0, 5, 0, 6, 0, 0, 0, 1, 0, 1, 0, 1], [0, 0, 0, 4, 0, 6])
  | 4, 1, 2 => (5, 2, [1, 0, 0, 1, 1], [4, 0, 2, 1, 3, 2],
      [1, 1, 3, 4, 4, 3, 2, 0, 4, 0, 2, 0, 4, 2, 3, 3, 2, 4, 1], [4, 3, 2, 1, 2, 4, 1])
  | 4, 1, 3 => (5, 2, [2, 0, 0, 4, 3, 4], [3, 3, 2, 3, 4, 2, 2],
      [0, 1, 2, 0, 3, 0, 2, 0, 2, 2, 0, 1, 3, 4, 4, 4, 3, 1], [0, 1, 4, 0, 1, 1, 3, 4])
  | 4, 2, 2 => (5, 2, [1, 0, 0, 0, 1, 0, 4], [0, 2, 0, 3, 0, 2, 0, 2],
      [0, 0, 0, 3, 0, 2, 0, 2, 0, 4, 0, 4, 0, 3, 0, 2, 0, 1], [0, 4, 0, 2, 0, 3])
  | _, _, _ => (3, 0, [], [], [], [])

private def certCheckAt (a b c p u₀ : ℕ) (U V Q R : List ℕ) : Bool :=
  let cs := profCoeffs a b c p
  let fL := addMod p cs [(p - evalCoeffs p cs u₀ % p) % p]
  (2 ≤ a + b + c) &&
    polyEqMod p (addMod p (mulNat p U fL) (mulNat p V (derivNat p fL))) [1] &&
    polyEqMod p (addMod p (mulNat p fL Q) R) (xPowSubX p) &&
    (R.length ≤ a + b + c) && R.any (fun r ↦ r % p != 0)

private lemma not_splits_of_certCheckAt {a b c p u₀ : ℕ} {U V Q R : List ℕ} [Fact p.Prime]
    (hchk : certCheckAt a b c p u₀ U V Q R = true) :
    ¬ SplitsIntoAtMostQuadratics a b c := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : 1 ≤ p := by omega
  unfold certCheckAt at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, bne_iff_ne, ne_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hd2, hbez⟩, hdiv⟩, hrlen⟩, r_wit, hr_mem, hr_mod⟩
  have hd1 : 1 ≤ a + b + c := by omega
  intro hsplits
  set cs := profCoeffs a b c p
  set val := evalCoeffs p cs u₀
  set fL := addMod p cs [(p - val % p) % p]
  have hprof : ofNatCoeffs p cs = monicProfile a b c (ZMod p) := by
    have hp_sub : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp1, ZMod.natCast_self, zero_sub, Nat.cast_one]
    simp only [cs, profCoeffs, ofNatCoeffs_mulNat, ofNatCoeffs_powNat, ofNatCoeffs, hp_sub]
    simp [monicProfile, sub_eq_add_neg, add_comm]
  have hf_eq : ofNatCoeffs p fL = monicShiftedDiff a b c (u₀ : ZMod p) := by
    have hneg_val : (((p - val % p) % p : ℕ) : ZMod p) = -(val : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt val hp1)),
        ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
    have hev : (monicProfile a b c (ZMod p)).eval (u₀ : ZMod p) = (val : ZMod p) := by
      rw [← hprof, eval_ofNatCoeffs]
    simp only [fL, ofNatCoeffs_addMod, hprof, ofNatCoeffs, hneg_val, mul_zero, add_zero,
      map_neg, monicShiftedDiff, hev, sub_eq_add_neg]
  set f := monicShiftedDiff a b c (u₀ : ZMod p)
  have hcop : IsCoprime f f.derivative := by
    have hb := ofNatCoeffs_eq_of_polyEqMod hp1 hbez
    simp only [ofNatCoeffs_addMod, ofNatCoeffs_mulNat, ofNatCoeffs_derivNat, hf_eq] at hb
    exact ⟨ofNatCoeffs p U, ofNatCoeffs p V, by simpa [ofNatCoeffs] using hb⟩
  have hfdvd : f ∣ Polynomial.X ^ (p ^ 2) - Polynomial.X :=
    dvd_of_isCoprime_derivative (monic_monicShiftedDiff hd1 _).ne_zero hcop fun q hqi hqf ↦
      irreducible_dvd_X_pow_sq_sub_X hqi
        (irred_natDegree_le_two_of_prod (monicDegLeTwoProd_zmod_of_splits hd1 hsplits p u₀) hqi hqf)
  have hqr := ofNatCoeffs_eq_of_polyEqMod hp1 hdiv
  simp only [ofNatCoeffs_addMod, ofNatCoeffs_mulNat, hf_eq, ofNatCoeffs_xPowSubX hp2] at hqr
  have hrdvd : f ∣ ofNatCoeffs p R := by
    rw [show ofNatCoeffs p R = (Polynomial.X ^ (p ^ 2) - Polynomial.X) - f * ofNatCoeffs p Q by
      rw [← hqr]; ring]
    exact dvd_sub hfdvd (dvd_mul_right _ _)
  have hr0 : ofNatCoeffs p R = 0 := by
    rcases ofNatCoeffs_eq_zero_or_natDegree_lt p R (a + b + c) hrlen with h0 | hlt
    · exact h0
    · by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hrdvd hne
      rw [natDegree_monicShiftedDiff hd1] at hle; omega
  have hcw : (r_wit : ZMod p) = 0 := ofNatCoeffs_eq_zero_imp p hr0 r_wit hr_mem
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at hcw
  exact hr_mod hcw

/-! ### 6. Complete classification over `admissibleExponents` (`Proposition `) -/

/-- The `18` admissible exponent triples `(a, (b, c))` for which `P(u) - P(X)` generates a
quadratic extension over `RatFunc ℚ`. -/
def quadraticFieldTriples18 : Finset (ℕ × ℕ × ℕ) :=
  {(3, (0, 0)), (0, (3, 0)), (0, (0, 3)), (2, (1, 0)), (2, (0, 1)),
   (1, (2, 0)), (1, (0, 2)), (0, (2, 1)), (0, (1, 2)), (1, (1, 1)),
   (4, (0, 0)), (0, (4, 0)), (0, (0, 4)), (2, (2, 0)), (2, (0, 2)),
   (0, (2, 2)), (2, (1, 1)),
   (2, (2, 2))}

/-- The `24` admissible exponent triples `(a, (b, c))` for which every irreducible factor of
`P(u) - P(X)` over `RatFunc ℚ` has degree at most `2` (comprising `quadraticFieldTriples18` plus
the `6` degree-`2` linear-splitting triples). -/
def splittingTriples24 : Finset (ℕ × ℕ × ℕ) :=
  quadraticFieldTriples18 ∪
    {(2, (0, 0)), (0, (2, 0)), (0, (0, 2)), (1, (1, 0)), (1, (0, 1)), (0, (1, 1))}

/-- `quadraticFieldTriples18` has cardinality `18`. -/
theorem card_quadraticFieldTriples18 : quadraticFieldTriples18.card = 18 := by decide

/-- `splittingTriples24` has cardinality `24`. -/
theorem card_splittingTriples24 : splittingTriples24.card = 24 := by decide

private def isSplittingBool (a b c : ℕ) : Bool :=
  (a + b + c == 2) || (a + b + c == 3) ||
    match a, b, c with
    | 4, 0, 0 | 0, 4, 0 | 0, 0, 4 | 2, 2, 0 | 2, 0, 2 | 0, 2, 2 | 2, 1, 1 | 2, 2, 2 => true
    | _, _, _ => false

private lemma isSplittingBool_eq_false_of_not_mem {a b c : ℕ} (ha : a ≤ 4) (hb : b ≤ 4)
    (hc : c ≤ 4) (hnot : (a, (b, c)) ∉ splittingTriples24) :
    isSplittingBool a b c = false := by
  have hcorr : (List.range 5).all (fun a' ↦ (List.range 5).all (fun b' ↦
      (List.range 5).all (fun c' ↦
        decide ((isSplittingBool a' b' c' = true) ↔
          (a', (b', c')) ∈ splittingTriples24)))) = true := by decide
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hcorr
  have heq := hcorr a (by omega) b (by omega) c (by omega)
  cases hb_val : isSplittingBool a b c
  · rfl
  · exact False.elim (hnot (heq.mp hb_val))

private def allCertsPass : Bool :=
  (List.range 5).all fun a ↦
    (List.range 5).all fun b ↦
      (List.range 5).all fun c ↦
        if (b ≤ c) && (2 ≤ a + b + c) && (a + b + c ≤ 8) && !(isSplittingBool a b c) then
          let cert := modObstructionCert a b c
          (cert.1 == 3 || cert.1 == 5 || cert.1 == 7) &&
            certCheckAt a b c cert.1 cert.2.1 cert.2.2.1 cert.2.2.2.1 cert.2.2.2.2.1
              cert.2.2.2.2.2
        else true

private lemma allCertsPass_true : allCertsPass = true := by decide

private lemma not_splits_of_le_not_mem {a b c : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4)
    (hbc : b ≤ c) (hd2 : 2 ≤ a + b + c) (hd8 : a + b + c ≤ 8)
    (hnot : (a, (b, c)) ∉ splittingTriples24) :
    ¬ SplitsIntoAtMostQuadratics a b c := by
  have hall := allCertsPass_true
  simp only [allCertsPass, List.all_eq_true, List.mem_range] at hall
  have habc := hall a (by omega) b (by omega) c (by omega)
  have hsb := isSplittingBool_eq_false_of_not_mem ha hb hc hnot
  have hcond : ((b ≤ c) && (2 ≤ a + b + c) && (a + b + c ≤ 8) && !(isSplittingBool a b c)) =
      true := by simp [hbc, hd2, hd8, hsb]
  rw [hcond] at habc
  set cert := modObstructionCert a b c
  change ((cert.1 == 3 || cert.1 == 5 || cert.1 == 7) &&
    certCheckAt a b c cert.1 cert.2.1 cert.2.2.1 cert.2.2.2.1 cert.2.2.2.2.1
      cert.2.2.2.2.2) = true at habc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at habc
  rcases habc with ⟨(hp3 | hp5) | hp7, hchk⟩
  · rw [hp3] at hchk; have : Fact (Nat.Prime 3) := ⟨by decide⟩; exact not_splits_of_certCheckAt hchk
  · rw [hp5] at hchk; have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact not_splits_of_certCheckAt hchk
  · rw [hp7] at hchk; have : Fact (Nat.Prime 7) := ⟨by decide⟩; exact not_splits_of_certCheckAt hchk

private lemma generates_of_mem_18 {a b c : ℕ} (hm : (a, (b, c)) ∈ quadraticFieldTriples18) :
    GeneratesQuadraticField a b c := by
  have hpart : quadraticFieldTriples18 = cubicTriples10 ∪ quarticTriples7 ∪ {(2, (2, 2))} := by
    decide
  rw [hpart] at hm
  simp only [Finset.mem_union, Finset.mem_singleton, Prod.mk.injEq] at hm
  rcases hm with (hcub | hquart) | ⟨rfl, rfl, rfl⟩
  · exact (cubic_mem_props hcub).1
  · exact (quartic_mem_props hquart).1
  · exact generatesQuadraticField_two_two_two

private lemma swap_mem_splittingTriples24_iff (a b c : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) :
    (a, (b, c)) ∈ splittingTriples24 ↔ (a, (c, b)) ∈ splittingTriples24 := by
  have hall : (List.range 5).all (fun a' ↦ (List.range 5).all (fun b' ↦ (List.range 5).all fun c' ↦
      decide ((a', (b', c')) ∈ splittingTriples24 ↔
        (a', (c', b')) ∈ splittingTriples24))) = true := by
    decide
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
  exact hall a (by omega) b (by omega) c (by omega)

/-- Among admissible exponent triples `(a, (b, c))`, `SplitsIntoAtMostQuadratics a b c` holds if and
only if `(a, (b, c)) ∈ splittingTriples24`. -/
theorem splitsIntoAtMostQuadratics_iff_mem_splittingTriples24 {a b c : ℕ}
    (hadm : (a, (b, c)) ∈ admissibleExponents) :
    SplitsIntoAtMostQuadratics a b c ↔ (a, (b, c)) ∈ splittingTriples24 := by
  simp only [mem_admissibleExponents_iff] at hadm
  rcases hadm with ⟨ha, hb, hc, hd2, hd8⟩
  refine ⟨fun hs ↦ ?_, fun hm ↦ ?_⟩
  · by_contra hnot
    by_cases hbc : b ≤ c
    · exact not_splits_of_le_not_mem ha hb hc hbc hd2 hd8 hnot hs
    · exact not_splits_of_le_not_mem ha hc hb (by omega) (by omega) (by omega)
        (fun hm ↦ hnot ((swap_mem_splittingTriples24_iff a b c ha hb hc).mpr hm))
        ((splitsIntoAtMostQuadratics_swap a b c).mp hs)
  · simp only [splittingTriples24, Finset.mem_union] at hm
    rcases hm with hm18 | hm6
    · exact (generates_of_mem_18 hm18).1
    · have hd2' : ∀ t ∈ ({(2, (0, 0)), (0, (2, 0)), (0, (0, 2)), (1, (1, 0)), (1, (0, 1)),
          (0, (1, 1))} : Finset (ℕ × ℕ × ℕ)), t.1 + t.2.1 + t.2.2 = 2 := by decide
      exact (splitsIntoAtMostQuadratics_of_deg_two (hd2' (a, (b, c)) hm6)).1

/-- Among admissible exponent triples `(a, (b, c))`, `GeneratesQuadraticField a b c` holds if and
only if `(a, (b, c)) ∈ quadraticFieldTriples18`. -/
theorem generatesQuadraticField_iff_mem_quadraticFieldTriples18 {a b c : ℕ}
    (hadm : (a, (b, c)) ∈ admissibleExponents) :
    GeneratesQuadraticField a b c ↔ (a, (b, c)) ∈ quadraticFieldTriples18 := by
  refine ⟨fun hg ↦ ?_, generates_of_mem_18⟩
  rcases Finset.mem_union.mp ((splitsIntoAtMostQuadratics_iff_mem_splittingTriples24 hadm).mp hg.1)
    with hm18 | hm6
  · exact hm18
  · have hd2' : ∀ t ∈ ({(2, (0, 0)), (0, (2, 0)), (0, (0, 2)), (1, (1, 0)), (1, (0, 1)),
        (0, (1, 1))} : Finset (ℕ × ℕ × ℕ)), t.1 + t.2.1 + t.2.2 = 2 := by decide
    exact False.elim ((splitsIntoAtMostQuadratics_of_deg_two (hd2' (a, (b, c)) hm6)).2 hg)

/-- Among the `101` admissible exponent triples, `24` satisfy the literal condition
`SplitsIntoAtMostQuadratics` (`18` with a quadratic factor plus all `6` degree-`2` triples). -/
theorem card_filter_splitsIntoAtMostQuadratics :
    (admissibleExponents.filter (fun t ↦ SplitsIntoAtMostQuadratics t.1 t.2.1 t.2.2)).card =
      24 := by
  have hsub : splittingTriples24 ⊆ admissibleExponents := by decide
  suffices admissibleExponents.filter (fun t ↦ SplitsIntoAtMostQuadratics t.1 t.2.1 t.2.2) =
      splittingTriples24 by rw [this, card_splittingTriples24]
  ext ⟨a, b, c⟩; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hadm, hs⟩ ↦ (splitsIntoAtMostQuadratics_iff_mem_splittingTriples24 hadm).mp hs,
    fun hm ↦ ⟨hsub hm, (splitsIntoAtMostQuadratics_iff_mem_splittingTriples24 (hsub hm)).mpr hm⟩⟩

/-- Among the `101` admissible exponent triples, `18` satisfy `GeneratesQuadraticField`. -/
theorem card_filter_generatesQuadraticField :
    (admissibleExponents.filter (fun t ↦ GeneratesQuadraticField t.1 t.2.1 t.2.2)).card = 18 := by
  have hsub : quadraticFieldTriples18 ⊆ admissibleExponents := by decide
  suffices admissibleExponents.filter (fun t ↦ GeneratesQuadraticField t.1 t.2.1 t.2.2) =
      quadraticFieldTriples18 by rw [this, card_quadraticFieldTriples18]
  ext ⟨a, b, c⟩; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hadm, hg⟩ ↦ (generatesQuadraticField_iff_mem_quadraticFieldTriples18 hadm).mp hg,
    fun hm ↦ ⟨hsub hm, (generatesQuadraticField_iff_mem_quadraticFieldTriples18 (hsub hm)).mpr hm⟩⟩

/-- Degree-by-degree breakdown of the `18` quadratic-field triples: `0` of degree `2`, `10` of
degree `3`, `7` of degree `4`, `0` of degree `5`, `1` of degree `6`, `0` of degree `7`, and `0` of
degree `8`. -/
theorem generatesQuadraticField_degree_counts :
    (quadraticFieldTriples18.filter (fun t ↦ t.1 + t.2.1 + t.2.2 = 2)).card = 0 ∧
    (quadraticFieldTriples18.filter (fun t ↦ t.1 + t.2.1 + t.2.2 = 3)).card = 10 ∧
    (quadraticFieldTriples18.filter (fun t ↦ t.1 + t.2.1 + t.2.2 = 4)).card = 7 ∧
    (quadraticFieldTriples18.filter (fun t ↦ t.1 + t.2.1 + t.2.2 = 5)).card = 0 ∧
    (quadraticFieldTriples18.filter (fun t ↦ t.1 + t.2.1 + t.2.2 = 6)).card = 1 ∧
    (quadraticFieldTriples18.filter (fun t ↦ t.1 + t.2.1 + t.2.2 = 7)).card = 0 ∧
    (quadraticFieldTriples18.filter (fun t ↦ t.1 + t.2.1 + t.2.2 = 8)).card = 0 := by decide

/-- Among admissible exponent triples of total degree `6`, `(2, 2, 2)` is the unique triple
satisfying `GeneratesQuadraticField`. -/
theorem generatesQuadraticField_deg_six_iff {a b c : ℕ}
    (hadm : (a, (b, c)) ∈ admissibleExponents) (hdeg : a + b + c = 6) :
    GeneratesQuadraticField a b c ↔ a = 2 ∧ b = 2 ∧ c = 2 := by
  rw [generatesQuadraticField_iff_mem_quadraticFieldTriples18 hadm]
  have h6 : ∀ t ∈ quadraticFieldTriples18, t.1 + t.2.1 + t.2.2 = 6 → t = (2, (2, 2)) := by decide
  refine ⟨fun hm ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; decide⟩
  have heq := h6 (a, (b, c)) hm hdeg
  simp only [Prod.mk.injEq] at heq; exact ⟨heq.1, heq.2.1, heq.2.2⟩

/-- Among admissible exponent triples of total degree `6`, `(2, 2, 2)` is also the unique triple
satisfying `SplitsIntoAtMostQuadratics`. -/
theorem splitsIntoAtMostQuadratics_deg_six_iff {a b c : ℕ}
    (hadm : (a, (b, c)) ∈ admissibleExponents) (hdeg : a + b + c = 6) :
    SplitsIntoAtMostQuadratics a b c ↔ a = 2 ∧ b = 2 ∧ c = 2 := by
  rw [splitsIntoAtMostQuadratics_iff_mem_splittingTriples24 hadm]
  have h6 : ∀ t ∈ splittingTriples24, t.1 + t.2.1 + t.2.2 = 6 → t = (2, (2, 2)) := by decide
  refine ⟨fun hm ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; decide⟩
  have heq := h6 (a, (b, c)) hm hdeg
  simp only [Prod.mk.injEq] at heq; exact ⟨heq.1, heq.2.1, heq.2.2⟩

/-! ### 7. Structural degeneracy of the quartic and cubic bands -/

/-- In every admissible quartic case (`a + b + c = 4`) satisfying `GeneratesQuadraticField`, every
monic irreducible quadratic divisor `q` of `shiftedProfileDiff a b c` has constant linear
coefficient `q.coeff 1 = -(c₀ : RatFunc ℚ)` with `c₀ ∈ {0, 1, -1, 2, -2}` (so its two conjugate
roots sum to the constant `c₀`). -/
theorem deg_four_monic_quad_constant_trace {a b c : ℕ}
    (hadm : (a, (b, c)) ∈ admissibleExponents) (hdeg : a + b + c = 4)
    (hgen : GeneratesQuadraticField a b c) {q : (RatFunc ℚ)[X]}
    (hqm : q.Monic) (hqi : Irreducible q) (hqdvd : q ∣ shiftedProfileDiff a b c)
    (hqd : q.natDegree = 2) :
    ∃ c₀ ∈ ({0, 1, -1, 2, -2} : Finset ℚ), q.coeff 1 = -(c₀ : RatFunc ℚ) := by
  have hm18 := (generatesQuadraticField_iff_mem_quadraticFieldTriples18 hadm).mp hgen
  have h4 : ∀ t ∈ quadraticFieldTriples18, t.1 + t.2.1 + t.2.2 = 4 → t ∈ quarticTriples7 := by
    decide
  exact (quartic_mem_props (h4 (a, (b, c)) hm18 hdeg)).2 q hqm hqi hqdvd hqd

/-- The polynomial `4 - 3 * X ^ 2` is irreducible in `ℚ[X]`. -/
theorem irreducible_four_sub_three_X_sq : Irreducible (4 - 3 * Polynomial.X ^ 2 : ℚ[X]) := by
  have hq : (4 - 3 * Polynomial.X ^ 2 : ℚ[X]) = Polynomial.C (-3 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (0 : ℚ) * Polynomial.X + Polynomial.C (4 : ℚ) := by
    simp only [map_neg, map_zero, map_ofNat]; ring
  have hd : (4 - 3 * Polynomial.X ^ 2 : ℚ[X]).natDegree = 2 :=
    hq ▸ (quad_natDegree_and_leadingCoeff (by norm_num : (-3 : ℚ) ≠ 0)).1
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun r hr ↦ ?_
  have hr2 : 3 * r ^ 2 = 4 := by
    have hev : 4 - 3 * r ^ 2 = 0 := by simpa [Polynomial.IsRoot.def] using hr
    linarith
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
  rw [← Rat.num_div_den r, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hden0)] at hr2
  have hint : 3 * r.num ^ 2 = 4 * (r.den : ℤ) ^ 2 := by exact_mod_cast hr2
  have hp3 : Prime (3 : ℤ) := Int.prime_three
  have hdvd_den : (3 : ℤ) ∣ (r.den : ℤ) :=
    (hp3.dvd_or_dvd ⟨r.num ^ 2, hint.symm⟩).elim (fun h ↦ by norm_num at h) hp3.dvd_of_dvd_pow
  rcases hdvd_den with ⟨k, hk⟩
  have hk_eq : r.num ^ 2 = 3 * (4 * k ^ 2) := by rw [hk] at hint; ring_nf at hint ⊢; omega
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨3, Nat.prime_three,
    Int.ofNat_dvd_left.mp (hp3.dvd_of_dvd_pow ⟨4 * k ^ 2, hk_eq⟩),
    Int.ofNat_dvd.mp ⟨k, hk⟩⟩ r.reduced

/-- Complete discriminant classification for the `10` admissible cubic triples (`a + b + c = 3`)
satisfying `GeneratesQuadraticField`: there is a unique monic irreducible quadratic divisor `q` of
`shiftedProfileDiff a b c`, and for `u = RatFunc.X` its discriminant `quadDiscriminant q` belongs to
one of three explicit classes:
1. `-3 * (u + β) ^ 2` (for `(3, 0, 0)`, `(0, 3, 0)`, `(0, 0, 3)`),
2. `s ^ 2 * (4 * (α * u + β) - 3 * (α * u + β) ^ 2)` with `s ≠ 0` and `α ≠ 0` (for the `6` mixed
   two-factor triples `(2, 1, 0)`, `(2, 0, 1)`, `(1, 2, 0)`, `(1, 0, 2)`, `(0, 2, 1)`, `(0, 1, 2)`),
3. `4 - 3 * u ^ 2` (for `(1, 1, 1)`, matching the sextic `(2, 2, 2)` discriminant). -/
theorem deg_three_monic_quad_discriminant_class {a b c : ℕ}
    (hadm : (a, (b, c)) ∈ admissibleExponents) (hdeg : a + b + c = 3)
    (hgen : GeneratesQuadraticField a b c) :
    ∃! q : (RatFunc ℚ)[X],
      q.Monic ∧ Irreducible q ∧ q ∣ shiftedProfileDiff a b c ∧ q.natDegree = 2 ∧
      ((∃ β : ℚ, quadDiscriminant q = -3 * ((RatFunc.X : RatFunc ℚ) + (β : RatFunc ℚ)) ^ 2) ∨
       (∃ s α β : ℚ, s ≠ 0 ∧ α ≠ 0 ∧
          quadDiscriminant q = (s : RatFunc ℚ) ^ 2 *
            (4 * ((α : RatFunc ℚ) * RatFunc.X + (β : RatFunc ℚ)) -
              3 * ((α : RatFunc ℚ) * RatFunc.X + (β : RatFunc ℚ)) ^ 2)) ∨
       quadDiscriminant q = 4 - 3 * (RatFunc.X : RatFunc ℚ) ^ 2) := by
  have hm18 := (generatesQuadraticField_iff_mem_quadraticFieldTriples18 hadm).mp hgen
  have h3 : ∀ t ∈ quadraticFieldTriples18, t.1 + t.2.1 + t.2.2 = 3 → t ∈ cubicTriples10 := by decide
  exact (cubic_mem_props (h3 (a, (b, c)) hm18 hdeg)).2

end Papers.arxiv_2608_23792
