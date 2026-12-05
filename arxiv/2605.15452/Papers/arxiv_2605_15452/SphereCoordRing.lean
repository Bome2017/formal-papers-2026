module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "Explicitly combing hedgehogs
   over fields of Stufe 4", arXiv:2605.15452 (2026-05-14), https://arxiv.org/abs/2605.15452.
   Original paper copyright (c) 2026 Peter Müller, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.FieldTheory.QuadraticForm.PythagorasLevel
public import PaperLib.RingTheory.UnimodularRow.RowCompletion

/-!
# Coordinate Ring of the Algebraic Two-Sphere and Zannier's Stufe-Two Matrix

For any commutative ring $R$, the coordinate ring of the algebraic unit $2$-sphere over $R$ is the
quotient $R[x, y, z] = R[X, Y, Z] / (X^2 + Y^2 + Z^2 - 1)$, with tautological unimodular row
$(x, y, z)$ satisfying $x^2 + y^2 + z^2 = 1$.

This module establishes the coordinate-ring API, evaluation at algebraic sphere points
$S(A) = \{p \in A^3 \mid p_0^2 + p_1^2 + p_2^2 = 1\}$, injectivity of the scalar embedding
$R \hookrightarrow R[x, y, z]$ and functoriality under ring homomorphisms, equivalence between
$\mathrm{GL}_3$-completability and $\mathrm{SL}_3$-completion of $(x, y, z)$, determinant-unit
rescaling into $\mathrm{SL}_3$, and Zannier's explicit $\mathrm{SL}_3(R[x, y, z])$ matrix
completing $(x, y, z)$ whenever $-1$ is a sum of two squares in $R$ (in particular when
`Ring.stufe R ≤ 2`).

## Main declarations

- `spherePoly`, `spherePoly_def`, `spherePoly_eq`, `map_spherePoly`, `aeval_spherePoly`,
  `eval_spherePoly`, `sphereIdeal`, `sphereIdeal_def`, `mem_sphereIdeal_iff`,
  `spherePoly_mem_sphereIdeal`, `SphereCoordRing`, `sphereQuotMk`, `sphereQuotMk_def`,
  `sphereQuotMk_surjective`, `sphereQuotMk_eq_zero_iff`, `sphereQuotMk_eq_iff_sub_dvd`,
  `sphereQuotMk_spherePoly`, `sphereQuotMk_C`: defining sphere polynomial, ideal, coordinate ring,
  and quotient algebra homomorphism.
- `sphereCoordRow`, `sphereCoordRow_def`, `sphereQuotMk_X`, `sum_sq_sphereCoordRow`,
  `sq_add_sq_add_sq_sphereCoordRow`, `dotProduct_sphereCoordRow_self`,
  `isUnimodular_sphereCoordRow`, `sphereCoordRow_real_eq_sphereTwoRow`: tautological coordinate row
  $(x, y, z)$, unimodularity, and compatibility with `Ring.sphereTwoRow`.
- `AlgebraicSphere`, `algebraicSphere_def`, `mem_algebraicSphere_iff`,
  `mem_algebraicSphere_iff_sum_sq`, `mem_algebraicSphere_iff_dotProduct`,
  `northPole_mem_algebraicSphere`, `sphereEval`, `sphereEval_def`, `sphereEval_sphereQuotMk`,
  `sphereEval_sphereCoordRow`, `sphereEval_algebraMap`, `algebraMap_sphereCoordRing_injective`,
  `instNontrivialSphereCoordRing`, `sphereCoordMap`, `sphereCoordMap_def`,
  `sphereCoordMap_sphereQuotMk`, `sphereCoordMap_sphereCoordRow`, `sphereCoordMap_algebraMap`,
  `sphereCoordMap_comp_sphereCoordRow`: sphere points $S(A)$, evaluation homomorphisms, scalar
  injectivity, nontriviality, and functoriality.
- `isCompletableRow_sphereCoordRow_iff_exists_sl`, `exists_sl3_sphereCoordRow_of_ringHom`,
  `scaleRowOne`, `scaleRowOne_def`, `scaleRowOne_apply`, `scaleRowOne_row_zero`,
  `det_scaleRowOne`, `sl3OfUnitDet`, `coe_sl3OfUnitDet`, `sl3OfUnitDet_row_zero`,
  `zannierMatrix`, `zannierMatrix_def`, `zannierMatrix_row_zero`, `det_zannierMatrix`,
  `zannierSL3`, `coe_zannierSL3`, `zannierSL3_row_zero`,
  `exists_sl3_sphereCoordRow_of_stufe_le_two`, `isCompletableRow_sphereCoordRow_of_stufe_le_two`:
  $\mathrm{SL}_3$-completion bridge, unit-determinant rescaling, and Zannier's explicit
  Stufe-$\le 2$ matrix.

## Source correspondence

- `combing.tex` (`arXiv:2605.15452`), Section 1.1 (lines 92–117) and
  Question `\label{que}`:
  - Coordinate ring $R[X, Y, Z] / (X^2 + Y^2 + Z^2 - 1)$ and generators $(x, y, z)$:
    `spherePoly`, `sphereIdeal`, `SphereCoordRing`, `sphereQuotMk`, `sphereCoordRow`.
  - Question `\label{que}` ($\mathrm{SL}_3(R[x, y, z])$ completion of $(x, y, z)$):
    `isCompletableRow_sphereCoordRow_iff_exists_sl`, `exists_sl3_sphereCoordRow_of_ringHom`.
  - Zannier's explicit Stufe-$\le 2$ construction when $a^2 + b^2 = -1$:
    `zannierMatrix`, `det_zannierMatrix`, `zannierSL3`,
    `exists_sl3_sphereCoordRow_of_stufe_le_two`, `isCompletableRow_sphereCoordRow_of_stufe_le_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15452

/-! ### 1. Sphere polynomial, ideal, and coordinate ring -/

section SpherePolyAndQuotient

/-- The defining polynomial $X_0^2 + X_1^2 + X_2^2 - 1 \in R[X_0, X_1, X_2]$ of the algebraic
unit $2$-sphere over a commutative ring $R$. -/
@[expose] noncomputable def spherePoly (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  (∑ j : Fin 3, (MvPolynomial.X j : MvPolynomial (Fin 3) R) ^ 2) - 1

/-- Definitional unfolding of `spherePoly`. -/
theorem spherePoly_def (R : Type*) [CommRing R] :
    spherePoly R = (∑ j : Fin 3, (MvPolynomial.X j : MvPolynomial (Fin 3) R) ^ 2) - 1 := rfl

/-- Expanded three-variable formula $X_0^2 + X_1^2 + X_2^2 - 1$ for `spherePoly R`. -/
theorem spherePoly_eq (R : Type*) [CommRing R] :
    spherePoly R =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 - 1 := by
  rw [spherePoly_def, Fin.sum_univ_three]

/-- Pushing `spherePoly R` forward along a ring homomorphism `f : R →+* S` yields
`spherePoly S`. -/
@[simp]
theorem map_spherePoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    MvPolynomial.map f (spherePoly R) = spherePoly S := by
  rw [spherePoly_def, spherePoly_def, map_sub, map_sum, map_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_pow, MvPolynomial.map_X]

/-- Algebra evaluation of `spherePoly R` at $v : \mathrm{Fin}\,3 \to A$ equals
$v_0^2 + v_1^2 + v_2^2 - 1$. -/
theorem aeval_spherePoly {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (v : Fin 3 → A) :
    MvPolynomial.aeval v (spherePoly R) = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - 1 := by
  rw [spherePoly_eq, map_sub, map_add, map_add, map_pow, map_pow, map_pow, map_one,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

/-- Polynomial evaluation of `spherePoly R` at $v : \mathrm{Fin}\,3 \to R$ equals
$v_0^2 + v_1^2 + v_2^2 - 1$. -/
theorem eval_spherePoly {R : Type*} [CommRing R] (v : Fin 3 → R) :
    MvPolynomial.eval v (spherePoly R) = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - 1 := by
  simpa using aeval_spherePoly (R := R) (A := R) v

/-- The principal ideal $(X_0^2 + X_1^2 + X_2^2 - 1)$ in $R[X_0, X_1, X_2]$. -/
@[expose] noncomputable def sphereIdeal (R : Type*) [CommRing R] : Ideal (MvPolynomial (Fin 3) R) :=
  Ideal.span {spherePoly R}

/-- Definitional unfolding of `sphereIdeal`. -/
theorem sphereIdeal_def (R : Type*) [CommRing R] :
    sphereIdeal R = Ideal.span {spherePoly R} := rfl

/-- Membership in `sphereIdeal R` is divisibility by `spherePoly R`. -/
theorem mem_sphereIdeal_iff {R : Type*} [CommRing R] {p : MvPolynomial (Fin 3) R} :
    p ∈ sphereIdeal R ↔ spherePoly R ∣ p :=
  Ideal.mem_span_singleton

/-- The defining polynomial `spherePoly R` belongs to `sphereIdeal R`. -/
theorem spherePoly_mem_sphereIdeal (R : Type*) [CommRing R] : spherePoly R ∈ sphereIdeal R :=
  mem_sphereIdeal_iff.mpr dvd_rfl

/-- The coordinate ring $R[x, y, z] = R[X_0, X_1, X_2] / (X_0^2 + X_1^2 + X_2^2 - 1)$ of the
algebraic unit $2$-sphere over a commutative ring $R$. -/
abbrev SphereCoordRing (R : Type*) [CommRing R] : Type _ :=
  MvPolynomial (Fin 3) R ⧸ sphereIdeal R

/-- The canonical quotient $R$-algebra homomorphism $R[X_0, X_1, X_2] \to R[x, y, z]$. -/
noncomputable def sphereQuotMk (R : Type*) [CommRing R] :
    MvPolynomial (Fin 3) R →ₐ[R] SphereCoordRing R :=
  Ideal.Quotient.mkₐ R (sphereIdeal R)

/-- Definitional unfolding of `sphereQuotMk`. -/
theorem sphereQuotMk_def (R : Type*) [CommRing R] :
    sphereQuotMk R = Ideal.Quotient.mkₐ R (sphereIdeal R) := by rfl

/-- The quotient homomorphism `sphereQuotMk R` is surjective. -/
theorem sphereQuotMk_surjective (R : Type*) [CommRing R] :
    Function.Surjective (sphereQuotMk R) :=
  Ideal.Quotient.mkₐ_surjective R (sphereIdeal R)

/-- A polynomial maps to $0$ under `sphereQuotMk R` iff it is divisible by
`spherePoly R`. -/
theorem sphereQuotMk_eq_zero_iff {R : Type*} [CommRing R] {p : MvPolynomial (Fin 3) R} :
    sphereQuotMk R p = 0 ↔ spherePoly R ∣ p :=
  Ideal.Quotient.eq_zero_iff_mem.trans mem_sphereIdeal_iff

/-- Two polynomials have equal images in `SphereCoordRing R` iff their difference is divisible
by `spherePoly R`. -/
theorem sphereQuotMk_eq_iff_sub_dvd {R : Type*} [CommRing R] {p q : MvPolynomial (Fin 3) R} :
    sphereQuotMk R p = sphereQuotMk R q ↔ spherePoly R ∣ p - q := by
  rw [← sub_eq_zero, ← map_sub, sphereQuotMk_eq_zero_iff]

/-- The defining polynomial `spherePoly R` vanishes in `SphereCoordRing R`. -/
@[simp, grind =]
theorem sphereQuotMk_spherePoly (R : Type*) [CommRing R] :
    sphereQuotMk R (spherePoly R) = 0 :=
  sphereQuotMk_eq_zero_iff.mpr dvd_rfl

/-- Constant polynomials map under `sphereQuotMk R` via `algebraMap R (SphereCoordRing R)`. -/
@[grind =]
theorem sphereQuotMk_C {R : Type*} [CommRing R] (r : R) :
    sphereQuotMk R (MvPolynomial.C r) = algebraMap R (SphereCoordRing R) r :=
  (sphereQuotMk R).commutes r

end SpherePolyAndQuotient

/-! ### 2. Sphere coordinate row `(x, y, z)` -/

section SphereCoordRow

/-- The tautological length-$3$ coordinate row $(x, y, z) = (\bar{X}_0, \bar{X}_1, \bar{X}_2)$
over `SphereCoordRing R`. -/
noncomputable def sphereCoordRow (R : Type*) [CommRing R] : Fin 3 → SphereCoordRing R :=
  fun j ↦ sphereQuotMk R (MvPolynomial.X j)

/-- Definitional unfolding of `sphereCoordRow`. -/
theorem sphereCoordRow_def (R : Type*) [CommRing R] :
    sphereCoordRow R = fun j ↦ sphereQuotMk R (MvPolynomial.X j) := by rfl

/-- The quotient class of the $j$-th variable `MvPolynomial.X j` is `sphereCoordRow R j`. -/
@[simp, grind =]
theorem sphereQuotMk_X (R : Type*) [CommRing R] (j : Fin 3) :
    sphereQuotMk R (MvPolynomial.X j) = sphereCoordRow R j := by rfl

/-- Sum-of-squares relation $\sum_{j=0}^2 x_j^2 = 1$ in `SphereCoordRing R`. -/
theorem sum_sq_sphereCoordRow (R : Type*) [CommRing R] :
    ∑ j : Fin 3, sphereCoordRow R j ^ 2 = 1 := by
  have h := sphereQuotMk_spherePoly R
  rw [spherePoly_def, map_sub, map_sum, map_one, sub_eq_zero] at h
  simpa [map_pow, sphereQuotMk_X] using h

/-- Coordinate sum-of-squares relation $x^2 + y^2 + z^2 = 1$ in `SphereCoordRing R`. -/
theorem sq_add_sq_add_sq_sphereCoordRow (R : Type*) [CommRing R] :
    sphereCoordRow R 0 ^ 2 + sphereCoordRow R 1 ^ 2 + sphereCoordRow R 2 ^ 2 = 1 := by
  have h := sum_sq_sphereCoordRow R
  rw [Fin.sum_univ_three] at h
  exact h

/-- Self dot product of `sphereCoordRow R` equals $1$. -/
@[simp, grind =]
theorem dotProduct_sphereCoordRow_self (R : Type*) [CommRing R] :
    sphereCoordRow R ⬝ᵥ sphereCoordRow R = 1 := by
  simpa [dotProduct, sq] using sum_sq_sphereCoordRow R

/-- The tautological coordinate row `sphereCoordRow R` is unimodular over
`SphereCoordRing R`. -/
theorem isUnimodular_sphereCoordRow (R : Type*) [CommRing R] :
    Module.IsUnimodular (SphereCoordRing R) (sphereCoordRow R) :=
  Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr
    ⟨sphereCoordRow R, dotProduct_sphereCoordRow_self R⟩

/-- Compatibility with `Ring.sphereTwoRow`: over $\mathbb{R}$, `sphereCoordRow ℝ` coincides
with `Ring.sphereTwoRow`. -/
theorem sphereCoordRow_real_eq_sphereTwoRow : sphereCoordRow ℝ = Ring.sphereTwoRow := by
  ext j
  rw [sphereCoordRow_def, Ring.sphereTwoRow_def]
  rfl

end SphereCoordRow

/-! ### 3. Algebraic sphere points `S(A)`, evaluation, scalar injectivity, and functoriality -/

section SpherePointsAndMaps

/-- The set $S(A) = \{p \in A^3 \mid p_0^2 + p_1^2 + p_2^2 = 1\}$ of algebraic unit-$2$-sphere
points over a commutative semiring $A$. -/
def AlgebraicSphere (A : Type*) [CommSemiring A] : Set (Fin 3 → A) :=
  {p : Fin 3 → A | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1}

/-- Definitional unfolding of `AlgebraicSphere`. -/
theorem algebraicSphere_def (A : Type*) [CommSemiring A] :
    AlgebraicSphere A = {p : Fin 3 → A | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1} := by rfl

/-- Membership in `AlgebraicSphere A` unfolds to $p_0^2 + p_1^2 + p_2^2 = 1$. -/
@[simp, grind =]
theorem mem_algebraicSphere_iff {A : Type*} [CommSemiring A] {p : Fin 3 → A} :
    p ∈ AlgebraicSphere A ↔ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := Iff.rfl

/-- Membership in `AlgebraicSphere A` expressed using $\sum_{j=0}^2 p_j^2 = 1$. -/
theorem mem_algebraicSphere_iff_sum_sq {A : Type*} [CommSemiring A] {p : Fin 3 → A} :
    p ∈ AlgebraicSphere A ↔ ∑ j : Fin 3, p j ^ 2 = 1 := by
  rw [mem_algebraicSphere_iff, Fin.sum_univ_three]

/-- Membership in `AlgebraicSphere A` expressed as $p \cdot p = 1$. -/
theorem mem_algebraicSphere_iff_dotProduct {A : Type*} [CommSemiring A] {p : Fin 3 → A} :
    p ∈ AlgebraicSphere A ↔ p ⬝ᵥ p = 1 := by
  simpa [dotProduct, sq] using mem_algebraicSphere_iff_sum_sq

/-- The basepoint $(1, 0, 0)$ lies in `AlgebraicSphere A` for every commutative semiring
$A$. -/
theorem northPole_mem_algebraicSphere (A : Type*) [CommSemiring A] :
    ![(1 : A), 0, 0] ∈ AlgebraicSphere A := by
  simp

/-- Evaluation $R$-algebra homomorphism `SphereCoordRing R →ₐ[R] A` at an algebraic sphere
point $p \in S(A)$ for an $R$-algebra $A$. -/
noncomputable def sphereEval {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : AlgebraicSphere A) : SphereCoordRing R →ₐ[R] A :=
  Ideal.Quotient.liftₐ (sphereIdeal R) (MvPolynomial.aeval (p : Fin 3 → A)) fun q hq ↦ by
    obtain ⟨r, rfl⟩ := mem_sphereIdeal_iff.mp hq
    rw [map_mul, aeval_spherePoly, mem_algebraicSphere_iff.mp p.2, sub_self, zero_mul]

/-- Definitional unfolding of `sphereEval`. -/
theorem sphereEval_def {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : AlgebraicSphere A) :
    sphereEval p =
      Ideal.Quotient.liftₐ (sphereIdeal R) (MvPolynomial.aeval (p : Fin 3 → A))
        (fun q hq ↦ by
          obtain ⟨r, rfl⟩ := mem_sphereIdeal_iff.mp hq
          rw [map_mul, aeval_spherePoly, mem_algebraicSphere_iff.mp p.2, sub_self, zero_mul]) := by
  rfl

/-- Evaluating `sphereEval p` on a quotient class `sphereQuotMk R q` computes
`MvPolynomial.aeval p q`. -/
@[simp, grind =]
theorem sphereEval_sphereQuotMk {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : AlgebraicSphere A) (q : MvPolynomial (Fin 3) R) :
    sphereEval p (sphereQuotMk R q) = MvPolynomial.aeval (p : Fin 3 → A) q := by rfl

/-- Evaluating `sphereEval p` on `sphereCoordRow R j` yields the $j$-th coordinate
`p j`. -/
@[simp, grind =]
theorem sphereEval_sphereCoordRow {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : AlgebraicSphere A) (j : Fin 3) :
    sphereEval p (sphereCoordRow R j) = (p : Fin 3 → A) j := by
  rw [sphereCoordRow_def, sphereEval_sphereQuotMk, MvPolynomial.aeval_X]

/-- Evaluating `sphereEval p` on a scalar `algebraMap R (SphereCoordRing R) r` returns
`algebraMap R A r`. -/
@[grind =]
theorem sphereEval_algebraMap {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : AlgebraicSphere A) (r : R) :
    sphereEval p (algebraMap R (SphereCoordRing R) r) = algebraMap R A r :=
  (sphereEval p).commutes r

/-- The scalar map $R \to R[x, y, z]$ into `SphereCoordRing R` is injective for every
commutative ring $R$. -/
theorem algebraMap_sphereCoordRing_injective (R : Type*) [CommRing R] :
    Function.Injective (algebraMap R (SphereCoordRing R)) := by
  let p₀ : AlgebraicSphere R := ⟨![(1 : R), 0, 0], northPole_mem_algebraicSphere R⟩
  intro r₁ r₂ h
  have hev := congrArg (sphereEval p₀) h
  simpa using hev

/-- If $R$ is a nontrivial commutative ring, then `SphereCoordRing R` is nontrivial. -/
instance instNontrivialSphereCoordRing (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (SphereCoordRing R) :=
  (algebraMap_sphereCoordRing_injective R).nontrivial

/-- Functoriality of the sphere coordinate ring: a ring homomorphism `f : R →+* S` induces
`sphereCoordMap f : SphereCoordRing R →+* SphereCoordRing S`. -/
noncomputable def sphereCoordMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    SphereCoordRing R →+* SphereCoordRing S :=
  Ideal.Quotient.lift (sphereIdeal R) ((sphereQuotMk S).toRingHom.comp (MvPolynomial.map f))
    fun q hq ↦ by
      obtain ⟨r, rfl⟩ := mem_sphereIdeal_iff.mp hq
      simp

/-- Definitional unfolding of `sphereCoordMap`. -/
theorem sphereCoordMap_def {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    sphereCoordMap f =
      Ideal.Quotient.lift (sphereIdeal R) ((sphereQuotMk S).toRingHom.comp (MvPolynomial.map f))
        (fun q hq ↦ by
          obtain ⟨r, rfl⟩ := mem_sphereIdeal_iff.mp hq
          simp) := by rfl

/-- Action of `sphereCoordMap f` on quotient classes `sphereQuotMk R p`. -/
@[simp, grind =]
theorem sphereCoordMap_sphereQuotMk {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : MvPolynomial (Fin 3) R) :
    sphereCoordMap f (sphereQuotMk R p) = sphereQuotMk S (MvPolynomial.map f p) := by rfl

/-- `sphereCoordMap f` carries `sphereCoordRow R j` to `sphereCoordRow S j`. -/
@[simp, grind =]
theorem sphereCoordMap_sphereCoordRow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (j : Fin 3) :
    sphereCoordMap f (sphereCoordRow R j) = sphereCoordRow S j := by
  rw [sphereCoordRow_def, sphereCoordMap_sphereQuotMk, MvPolynomial.map_X, sphereQuotMk_X]

/-- `sphereCoordMap f` intertwines scalar inclusions `algebraMap`. -/
@[simp, grind =]
theorem sphereCoordMap_algebraMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    sphereCoordMap f (algebraMap R (SphereCoordRing R) r) =
      algebraMap S (SphereCoordRing S) (f r) := by
  rw [← sphereQuotMk_C, sphereCoordMap_sphereQuotMk, MvPolynomial.map_C, sphereQuotMk_C]

/-- Pushing `sphereCoordRow R` forward along `sphereCoordMap f` yields
`sphereCoordRow S`. -/
theorem sphereCoordMap_comp_sphereCoordRow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    sphereCoordMap f ∘ sphereCoordRow R = sphereCoordRow S :=
  funext (sphereCoordMap_sphereCoordRow f)

end SpherePointsAndMaps

/-! ### 4. Matrix completion bridge and Zannier's Stufe-`≤ 2` matrix -/

section QuestionBridge

/-- Over any commutative ring $R$, $\mathrm{GL}_3$-completability of `sphereCoordRow R` is
equivalent to the existence of a matrix in $\mathrm{SL}_3(R[x, y, z])$ with first row
`sphereCoordRow R`. -/
theorem isCompletableRow_sphereCoordRow_iff_exists_sl (R : Type*) [CommRing R] :
    Matrix.IsCompletableRow (sphereCoordRow R) ↔
      ∃ M : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing R),
        (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing R)) 0 = sphereCoordRow R :=
  Matrix.isCompletableRow_iff_exists_sl (n := 3) (by decide)

/-- Functorial pushforward of an $\mathrm{SL}_3$-completion of `sphereCoordRow R` along any
ring homomorphism `f : R →+* S`. -/
theorem exists_sl3_sphereCoordRow_of_ringHom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) :
    (∃ M : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing R),
      (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing R)) 0 = sphereCoordRow R) →
      ∃ M : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing S),
        (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing S)) 0 = sphereCoordRow S := by
  rintro ⟨M, hM⟩
  refine ⟨Matrix.SpecialLinearGroup.map (sphereCoordMap f) M, ?_⟩
  ext j
  change sphereCoordMap f ((M : Matrix (Fin 3) (Fin 3) (SphereCoordRing R)) 0 j) =
    sphereCoordRow S j
  rw [hM, sphereCoordMap_sphereCoordRow]

end QuestionBridge

section UnitDetRescale

/-- Scale row $1$ of a $3 \times 3$ matrix $M$ over a commutative ring $S$ by $c \in S$, leaving
rows $0$ and $2$ unchanged. -/
def scaleRowOne {S : Type*} [CommRing S] (c : S) (M : Matrix (Fin 3) (Fin 3) S) :
    Matrix (Fin 3) (Fin 3) S :=
  Matrix.of fun i j ↦ if i = 1 then c * M 1 j else M i j

/-- Definitional unfolding of `scaleRowOne`. -/
theorem scaleRowOne_def {S : Type*} [CommRing S] (c : S) (M : Matrix (Fin 3) (Fin 3) S) :
    scaleRowOne c M = Matrix.of fun i j ↦ if i = 1 then c * M 1 j else M i j := by rfl

/-- Entry formula for `scaleRowOne`. -/
@[simp, grind =]
theorem scaleRowOne_apply {S : Type*} [CommRing S] (c : S) (M : Matrix (Fin 3) (Fin 3) S)
    (i j : Fin 3) :
    scaleRowOne c M i j = if i = 1 then c * M 1 j else M i j := by rfl

/-- Row $0$ of `scaleRowOne c M` coincides with row $0$ of $M$. -/
@[simp]
theorem scaleRowOne_row_zero {S : Type*} [CommRing S] (c : S) (M : Matrix (Fin 3) (Fin 3) S) :
    scaleRowOne c M 0 = M 0 := by
  ext j
  simp

/-- Scaling row $1$ multiplies the determinant of a $3 \times 3$ matrix by $c$. -/
@[simp]
theorem det_scaleRowOne {S : Type*} [CommRing S] (c : S) (M : Matrix (Fin 3) (Fin 3) S) :
    (scaleRowOne c M).det = c * M.det := by
  have h : scaleRowOne c M = M.updateRow 1 (c • M 1) := by
    ext i j
    by_cases hi : i = 1
    · subst hi; simp [Matrix.updateRow_self]
    · simp [hi, Matrix.updateRow_ne]
  rw [h, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

/-- Promote any $3 \times 3$ matrix $M$ whose determinant is a unit $u \in S^\times$ to
$\mathrm{SL}_3(S)$ by scaling row $1$ by $u^{-1}$, preserving row $0$. -/
def sl3OfUnitDet {S : Type*} [CommRing S] (M : Matrix (Fin 3) (Fin 3) S) (u : Sˣ)
    (hdet : M.det = u) : Matrix.SpecialLinearGroup (Fin 3) S :=
  ⟨scaleRowOne (↑u⁻¹ : S) M, by rw [det_scaleRowOne, hdet, u.inv_mul]⟩

/-- Underlying matrix of `sl3OfUnitDet M u hdet`. -/
@[simp]
theorem coe_sl3OfUnitDet {S : Type*} [CommRing S] (M : Matrix (Fin 3) (Fin 3) S) (u : Sˣ)
    (hdet : M.det = u) :
    (sl3OfUnitDet M u hdet : Matrix (Fin 3) (Fin 3) S) = scaleRowOne (↑u⁻¹ : S) M := by rfl

/-- Row $0$ of `sl3OfUnitDet M u hdet` equals row $0$ of $M$. -/
@[simp]
theorem sl3OfUnitDet_row_zero {S : Type*} [CommRing S] (M : Matrix (Fin 3) (Fin 3) S) (u : Sˣ)
    (hdet : M.det = u) :
    (sl3OfUnitDet M u hdet : Matrix (Fin 3) (Fin 3) S) 0 = M 0 := by
  rw [coe_sl3OfUnitDet, scaleRowOne_row_zero]

end UnitDetRescale

section ZannierMatrix

/-- Zannier's explicit $3 \times 3$ matrix over `SphereCoordRing R` attached to parameters
$a, b \in R$: row $0$ is $(x, y, z)$, row $1$ is $(1, a, b)$, and row $2$ is
$(0, b x + z, -a x - y)$. -/
noncomputable def zannierMatrix {R : Type*} [CommRing R] (a b : R) :
    Matrix (Fin 3) (Fin 3) (SphereCoordRing R) :=
  Matrix.of ![
    sphereCoordRow R,
    ![1, algebraMap R (SphereCoordRing R) a, algebraMap R (SphereCoordRing R) b],
    ![0, algebraMap R (SphereCoordRing R) b * sphereCoordRow R 0 + sphereCoordRow R 2,
      -algebraMap R (SphereCoordRing R) a * sphereCoordRow R 0 - sphereCoordRow R 1]
  ]

/-- Definitional unfolding of `zannierMatrix`. -/
theorem zannierMatrix_def {R : Type*} [CommRing R] (a b : R) :
    zannierMatrix a b =
      Matrix.of ![
        sphereCoordRow R,
        ![1, algebraMap R (SphereCoordRing R) a, algebraMap R (SphereCoordRing R) b],
        ![0, algebraMap R (SphereCoordRing R) b * sphereCoordRow R 0 + sphereCoordRow R 2,
          -algebraMap R (SphereCoordRing R) a * sphereCoordRow R 0 - sphereCoordRow R 1]
      ] := by rfl

/-- Row $0$ of `zannierMatrix a b` equals `sphereCoordRow R`. -/
@[simp]
theorem zannierMatrix_row_zero {R : Type*} [CommRing R] (a b : R) :
    zannierMatrix a b 0 = sphereCoordRow R := by rfl

/-- Entry $(1, 0)$ of `zannierMatrix a b` equals $1$. -/
@[simp]
theorem zannierMatrix_one_zero {R : Type*} [CommRing R] (a b : R) :
    zannierMatrix a b 1 0 = 1 := by rfl

/-- Entry $(1, 1)$ of `zannierMatrix a b` equals `algebraMap R (SphereCoordRing R) a`. -/
@[simp]
theorem zannierMatrix_one_one {R : Type*} [CommRing R] (a b : R) :
    zannierMatrix a b 1 1 = algebraMap R (SphereCoordRing R) a := by rfl

/-- Entry $(1, 2)$ of `zannierMatrix a b` equals `algebraMap R (SphereCoordRing R) b`. -/
@[simp]
theorem zannierMatrix_one_two {R : Type*} [CommRing R] (a b : R) :
    zannierMatrix a b 1 2 = algebraMap R (SphereCoordRing R) b := by rfl

/-- Entry $(2, 0)$ of `zannierMatrix a b` equals $0$. -/
@[simp]
theorem zannierMatrix_two_zero {R : Type*} [CommRing R] (a b : R) :
    zannierMatrix a b 2 0 = 0 := by rfl

/-- Entry $(2, 1)$ of `zannierMatrix a b` equals $b x + z$. -/
@[simp]
theorem zannierMatrix_two_one {R : Type*} [CommRing R] (a b : R) :
    zannierMatrix a b 2 1 =
      algebraMap R (SphereCoordRing R) b * sphereCoordRow R 0 + sphereCoordRow R 2 := by rfl

/-- Entry $(2, 2)$ of `zannierMatrix a b` equals $-a x - y$. -/
@[simp]
theorem zannierMatrix_two_two {R : Type*} [CommRing R] (a b : R) :
    zannierMatrix a b 2 2 =
      -algebraMap R (SphereCoordRing R) a * sphereCoordRow R 0 - sphereCoordRow R 1 := by rfl

/-- Whenever $a^2 + b^2 = -1$ in $R$, Zannier's matrix `zannierMatrix a b` has determinant
equal to $1$. -/
theorem det_zannierMatrix {R : Type*} [CommRing R] {a b : R} (hab : a ^ 2 + b ^ 2 = -1) :
    (zannierMatrix a b).det = 1 := by
  have hab' :
      algebraMap R (SphereCoordRing R) a ^ 2 + algebraMap R (SphereCoordRing R) b ^ 2 = -1 := by
    have h := congrArg (algebraMap R (SphereCoordRing R)) hab
    simpa [map_add, map_pow, map_neg, map_one] using h
  have hxyz := sq_add_sq_add_sq_sphereCoordRow R
  rw [Matrix.det_fin_three]
  simp only [zannierMatrix_row_zero, zannierMatrix_one_zero, zannierMatrix_one_one,
    zannierMatrix_one_two, zannierMatrix_two_zero, zannierMatrix_two_one, zannierMatrix_two_two]
  linear_combination (sphereCoordRow R 0 ^ 2) * (-hab') + hxyz

/-- Zannier's explicit matrix viewed in $\mathrm{SL}_3(R[x, y, z])$ whenever $a^2 + b^2 = -1$
in $R$. -/
noncomputable def zannierSL3 {R : Type*} [CommRing R] {a b : R} (hab : a ^ 2 + b ^ 2 = -1) :
    Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing R) :=
  ⟨zannierMatrix a b, det_zannierMatrix hab⟩

/-- Underlying matrix of `zannierSL3 hab`. -/
@[simp]
theorem coe_zannierSL3 {R : Type*} [CommRing R] {a b : R} (hab : a ^ 2 + b ^ 2 = -1) :
    (zannierSL3 hab : Matrix (Fin 3) (Fin 3) (SphereCoordRing R)) = zannierMatrix a b := by rfl

/-- Row $0$ of `zannierSL3 hab` equals `sphereCoordRow R`. -/
@[simp]
theorem zannierSL3_row_zero {R : Type*} [CommRing R] {a b : R} (hab : a ^ 2 + b ^ 2 = -1) :
    (zannierSL3 hab : Matrix (Fin 3) (Fin 3) (SphereCoordRing R)) 0 = sphereCoordRow R := by rfl

/-- If a commutative ring $R$ has `Ring.stufe R ≤ 2`, then `sphereCoordRow R` occurs as
row $0$ of an explicit matrix in $\mathrm{SL}_3(R[x, y, z])$. -/
theorem exists_sl3_sphereCoordRow_of_stufe_le_two {R : Type*} [CommRing R]
    (hs : Ring.stufe R ≤ 2) :
    ∃ M : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing R),
      (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing R)) 0 = sphereCoordRow R := by
  have hsum : (-1 : R) ∈ Ring.sumSqBounded R 2 :=
    (Ring.stufe_le_nat_iff (m := 2) (by decide)).mp hs
  obtain ⟨a, b, hab⟩ := Ring.mem_sumSqBounded_two_iff.mp hsum
  exact ⟨zannierSL3 hab.symm, zannierSL3_row_zero hab.symm⟩

/-- If a commutative ring $R$ has `Ring.stufe R ≤ 2`, then `sphereCoordRow R` is completable
in $\mathrm{GL}_3(R[x, y, z])$. -/
theorem isCompletableRow_sphereCoordRow_of_stufe_le_two {R : Type*} [CommRing R]
    (hs : Ring.stufe R ≤ 2) :
    Matrix.IsCompletableRow (sphereCoordRow R) :=
  (isCompletableRow_sphereCoordRow_iff_exists_sl R).mpr
    (exists_sl3_sphereCoordRow_of_stufe_le_two hs)

end ZannierMatrix

end Papers.arxiv_2605_15452
