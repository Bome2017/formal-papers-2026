module

public import PaperLib.FieldTheory.Finite.PlanarFunction.DicksonMatrix
public import PaperLib.FieldTheory.Finite.PlanarFunction.Basic

/-!
# Preliminaries on $q$-Linearized Polynomials and Planar Pentanomials over $\mathbb{F}_{q^3}$

This module establishes the finite-field preliminaries and foundational planarity criteria for the
five-parameter family of pentanomials
$$f_{E_0, A, B, C, D}(X) = E_0 X^2 + A X^{q + 1} + B X^{q^2 + 1} + C X^{2 q} + D X^{2 q^2}$$
over a cubic finite field extension $\mathbb{F}_{q^3} / \mathbb{F}_q$ ($q = |F|$), following
Sections 1 and 2 of João Paulo Guardieiro, Adler Marques, Luciane Quoos, and Guilherme Tizziotti,
*"On planar functions over $\mathbb{F}_{q^3}$"* (`arXiv:2605.26263`).

## Main declarations

* `Papers.arxiv_2605_26263.pow_natCard_pow_three_eq_self`,
  `Papers.arxiv_2605_26263.pow_natCard_pow_natCard_sq`,
  `Papers.arxiv_2605_26263.pow_natCard_sq_pow_natCard`,
  `Papers.arxiv_2605_26263.pow_natCard_sq_pow_natCard_sq`,
  `Papers.arxiv_2605_26263.pow_natCard_pow_four`,
  `Papers.arxiv_2605_26263.add_pow_natCard`,
  `Papers.arxiv_2605_26263.add_pow_natCard_pow`,
  `Papers.arxiv_2605_26263.sub_pow_natCard_pow`,
  `Papers.arxiv_2605_26263.algebraMap_pow_natCard`,
  `Papers.arxiv_2605_26263.algebraMap_pow_natCard_pow`,
  `Papers.arxiv_2605_26263.natCast_pow_natCard_pow`: Frobenius power identities for finite
  algebras and cubic finite field extensions $[E : F] = 3$.
* `Papers.arxiv_2605_26263.familyPoly`, `Papers.arxiv_2605_26263.familyPoly_def`,
  `Papers.arxiv_2605_26263.eval_familyPoly`, `Papers.arxiv_2605_26263.familyPoly_map`:
  five-parameter Dembowski–Ostrom pentanomial family over a commutative ring and its base-change
  API.
* `Papers.arxiv_2605_26263.diffPoly`, `Papers.arxiv_2605_26263.diffPoly_def`,
  `Papers.arxiv_2605_26263.eval_diffPoly`, `Papers.arxiv_2605_26263.familyDiffCoeffs`,
  `Papers.arxiv_2605_26263.familyDiffCoeffs_def`,
  `Papers.arxiv_2605_26263.familyDiffCoeffs_zero`,
  `Papers.arxiv_2605_26263.familyDiffCoeffs_one`,
  `Papers.arxiv_2605_26263.familyDiffCoeffs_two`,
  `Papers.arxiv_2605_26263.diffPoly_familyPoly`,
  `Papers.arxiv_2605_26263.diffPoly_familyPoly_eq`: zero-normalized directional difference
  polynomial $F_\varepsilon(X) = f(X + \varepsilon) - f(X) - f(\varepsilon)$ and its explicit
  $q$-linearization on `familyPoly`.
* `Papers.arxiv_2605_26263.trinomialPoly`, `Papers.arxiv_2605_26263.trinomialPoly_def`,
  `Papers.arxiv_2605_26263.eval_trinomialPoly`, `Papers.arxiv_2605_26263.trinomialPoly_map`,
  `Papers.arxiv_2605_26263.trinomialPoly_eq_qLinearizedFin`: cubic $q$-linearized trinomial
  $a X^{q^2} + b X^q + c X$.
* `Papers.arxiv_2605_26263.qLinearizedFin_isPermutation_iff_only_zero_root`,
  `Papers.arxiv_2605_26263.qLinearizedFin_isPermutation_iff_det_dicksonMatrix_ne_zero`:
  root criterion and Dickson matrix determinant criterion for $q$-linearized permutation
  polynomials.
* `Papers.arxiv_2605_26263.det_dicksonMatrix_familyDiffCoeffs_eq`,
  `Papers.arxiv_2605_26263.prop_condition`,
  `Papers.arxiv_2605_26263.prop_condition_of_ne_zero`: explicit symmetric Frobenius cubic
  determinant formula for the Dickson matrix of `familyDiffCoeffs` and the resulting planarity
  characterization over cubic finite field extensions.
* `Papers.arxiv_2605_26263.trinomialPoly_no_nonzero_roots_iff`,
  `Papers.arxiv_2605_26263.trinomialPoly_aeval_ne_zero_iff`: cubic circulant nonvanishing
  criterion for $q$-linearized trinomials over $F$ to have no nonzero roots in $E$.

## Source correspondence

* `arXiv:2605.26263`
  (`Families_of_planar_functions_over_Fq3_V12.tex`):
  * Section 1, Theorem 1.1 (`\cite[Th. 7.9]{finite}`, lines 184–190):
    `Papers.arxiv_2605_26263.qLinearizedFin_isPermutation_iff_only_zero_root`.
  * Section 1, Lemma 1.2 (`\label{LemmaLinearized}`, `\cite[p. 362]{finite}`, lines 199–215):
    `Papers.arxiv_2605_26263.qLinearizedFin_isPermutation_iff_det_dicksonMatrix_ne_zero`.
  * Section 1, difference polynomial $F_\varepsilon(X)$ (lines 217–221):
    `Papers.arxiv_2605_26263.diffPoly`, `Papers.arxiv_2605_26263.diffPoly_def`,
    `Papers.arxiv_2605_26263.eval_diffPoly`.
  * Section 2, equation `\label{eq:generalfamily1}` (lines 228–230):
    `Papers.arxiv_2605_26263.familyPoly`, `Papers.arxiv_2605_26263.familyPoly_def`,
    `Papers.arxiv_2605_26263.eval_familyPoly`, `Papers.arxiv_2605_26263.familyPoly_map`.
  * Section 2, Proposition `\label{Prop:Condition}` (lines 233–264):
    `Papers.arxiv_2605_26263.familyDiffCoeffs`,
    `Papers.arxiv_2605_26263.diffPoly_familyPoly_eq`,
    `Papers.arxiv_2605_26263.det_dicksonMatrix_familyDiffCoeffs_eq`,
    `Papers.arxiv_2605_26263.prop_condition`,
    `Papers.arxiv_2605_26263.prop_condition_of_ne_zero`.
  * Section 2, Lemma `\label{Lemma_L}` (lines 270–286):
    `Papers.arxiv_2605_26263.trinomialPoly`, `Papers.arxiv_2605_26263.trinomialPoly_def`,
    `Papers.arxiv_2605_26263.eval_trinomialPoly`, `Papers.arxiv_2605_26263.trinomialPoly_map`,
    `Papers.arxiv_2605_26263.trinomialPoly_eq_qLinearizedFin`,
    `Papers.arxiv_2605_26263.trinomialPoly_no_nonzero_roots_iff`,
    `Papers.arxiv_2605_26263.trinomialPoly_aeval_ne_zero_iff`.

## Formalization Notes

See `README.md#formalization-notes` for a note on the cube-root assumption in the proof of
Theorem 3.2.
-/

@[expose] public section

namespace Polynomial
export PaperLib.Polynomial (IsPlanar qLinearizedFin)
end Polynomial

namespace FiniteField
export PaperLib.FiniteField (dicksonMatrix)
end FiniteField

namespace Papers.arxiv_2605_26263

open Polynomial
open PaperLib.Polynomial (qLinearizedFin qLinearizedFin_fin_three)

/-! ### 1. Frobenius Power Identities in Finite Algebras and Cubic Extensions -/

section CubicFrobenius

/-- Over a finite field $F$ of cardinality $q = |F|$, raising a sum in any commutative $F$-algebra
$E$ to the $q$-th power distributes over addition: $(x + y)^q = x^q + y^q$. -/
theorem add_pow_natCard {F E : Type*} [Field F] [Finite F] [CommRing E] [Algebra F E]
    (x y : E) :
    (x + y) ^ Nat.card F = x ^ Nat.card F + y ^ Nat.card F := by
  let _ := Fintype.ofFinite F
  simpa only [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
    map_add (FiniteField.frobeniusAlgHom F E) x y

/-- Over a finite field $F$ of cardinality $q = |F|$, raising a sum in any commutative $F$-algebra
$E$ to the $q^k$-th power distributes over addition: $(x + y)^{q^k} = x^{q^k} + y^{q^k}$. -/
theorem add_pow_natCard_pow {F E : Type*} [Field F] [Finite F] [CommRing E] [Algebra F E]
    (k : ℕ) (x y : E) :
    (x + y) ^ (Nat.card F ^ k) = x ^ (Nat.card F ^ k) + y ^ (Nat.card F ^ k) := by
  let _ := Fintype.ofFinite F
  simpa only [TauCeti.FiniteField.frobeniusAlgHom_pow_apply] using
    map_add ((FiniteField.frobeniusAlgHom F E) ^ k) x y

/-- Over a finite field $F$ of cardinality $q = |F|$, raising a difference in any commutative
$F$-algebra $E$ to the $q^k$-th power distributes over subtraction:
$(x - y)^{q^k} = x^{q^k} - y^{q^k}$. -/
theorem sub_pow_natCard_pow {F E : Type*} [Field F] [Finite F] [CommRing E] [Algebra F E]
    (k : ℕ) (x y : E) :
    (x - y) ^ (Nat.card F ^ k) = x ^ (Nat.card F ^ k) - y ^ (Nat.card F ^ k) := by
  let _ := Fintype.ofFinite F
  simpa only [TauCeti.FiniteField.frobeniusAlgHom_pow_apply] using
    map_sub ((FiniteField.frobeniusAlgHom F E) ^ k) x y

/-- Every element coming from the finite base field $F$ via `algebraMap F E` is fixed by the
$|F|$-th power map. -/
theorem algebraMap_pow_natCard {F E : Type*} [Field F] [Finite F] [Semiring E] [Algebra F E]
    (a : F) :
    algebraMap F E a ^ Nat.card F = algebraMap F E a := by
  let _ := Fintype.ofFinite F
  rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

/-- Every element coming from the finite base field $F$ via `algebraMap F E` is fixed by every
iterated Frobenius power $(\cdot)^{|F|^k}$. -/
theorem algebraMap_pow_natCard_pow {F E : Type*} [Field F] [Finite F] [Semiring E] [Algebra F E]
    (k : ℕ) (a : F) :
    algebraMap F E a ^ (Nat.card F ^ k) = algebraMap F E a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, algebraMap_pow_natCard]

/-- Every natural number cast into an $F$-algebra $E$ over a finite field $F$ is fixed by every
iterated Frobenius power $(\cdot)^{|F|^k}$. -/
theorem natCast_pow_natCard_pow {F E : Type*} [Field F] [Finite F] [Semiring E] [Algebra F E]
    (k n : ℕ) :
    (n : E) ^ (Nat.card F ^ k) = n := by
  rw [← map_natCast (algebraMap F E) n, algebraMap_pow_natCard_pow]

variable {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]

/-- In a degree-$3$ extension $E / F$ of finite fields with $q = |F|$, every $\varepsilon \in E$
satisfies $\varepsilon^{q^3} = \varepsilon$. -/
theorem pow_natCard_pow_three_eq_self (hdeg : Module.finrank F E = 3) (ε : E) :
    ε ^ (Nat.card F ^ 3) = ε := by
  let _ := Fintype.ofFinite E
  have hcard : Nat.card E = Nat.card F ^ 3 := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hdeg]
  rw [← hcard, Nat.card_eq_fintype_card, FiniteField.pow_card]

/-- In a degree-$3$ extension $E / F$ of finite fields with $q = |F|$, every $\varepsilon \in E$
satisfies $(\varepsilon^q)^{q^2} = \varepsilon$. -/
theorem pow_natCard_pow_natCard_sq (hdeg : Module.finrank F E = 3) (ε : E) :
    (ε ^ Nat.card F) ^ (Nat.card F ^ 2) = ε := by
  rw [← pow_mul, ← pow_succ', pow_natCard_pow_three_eq_self hdeg]

/-- In a degree-$3$ extension $E / F$ of finite fields with $q = |F|$, every $\varepsilon \in E$
satisfies $(\varepsilon^{q^2})^q = \varepsilon$. -/
theorem pow_natCard_sq_pow_natCard (hdeg : Module.finrank F E = 3) (ε : E) :
    (ε ^ (Nat.card F ^ 2)) ^ Nat.card F = ε := by
  rw [← pow_mul, ← pow_succ, pow_natCard_pow_three_eq_self hdeg]

/-- In a degree-$3$ extension $E / F$ of finite fields with $q = |F|$, every $\varepsilon \in E$
satisfies $(\varepsilon^{q^2})^{q^2} = \varepsilon^q$. -/
theorem pow_natCard_sq_pow_natCard_sq (hdeg : Module.finrank F E = 3) (ε : E) :
    (ε ^ (Nat.card F ^ 2)) ^ (Nat.card F ^ 2) = ε ^ Nat.card F := by
  calc
    (ε ^ (Nat.card F ^ 2)) ^ (Nat.card F ^ 2)
      = ((ε ^ (Nat.card F ^ 2)) ^ Nat.card F) ^ Nat.card F := by rw [pow_two, pow_mul]
    _ = ε ^ Nat.card F := by rw [pow_natCard_sq_pow_natCard hdeg]

/-- In a degree-$3$ extension $E / F$ of finite fields with $q = |F|$, every $\varepsilon \in E$
satisfies $\varepsilon^{q^4} = \varepsilon^q$. -/
theorem pow_natCard_pow_four (hdeg : Module.finrank F E = 3) (ε : E) :
    ε ^ (Nat.card F ^ 4) = ε ^ Nat.card F := by
  rw [pow_succ, pow_mul, pow_natCard_pow_three_eq_self hdeg]

end CubicFrobenius

/-! ### 2. The Pentanomial Family, Difference Polynomials, and Trinomials -/

section Polynomials

/-- The five-parameter Dembowski–Ostrom pentanomial family
$f_{E_0, A, B, C, D}(X) = E_0 X^2 + A X^{q + 1} + B X^{q^2 + 1} + C X^{2 q} + D X^{2 q^2}$
over a commutative ring $R$. -/
noncomputable def familyPoly {R : Type*} [CommRing R] (q : ℕ) (E₀ A B C D : R) : R[X] :=
  Polynomial.C E₀ * X ^ 2 + Polynomial.C A * X ^ (q + 1) + Polynomial.C B * X ^ (q ^ 2 + 1) +
    Polynomial.C C * X ^ (2 * q) + Polynomial.C D * X ^ (2 * q ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2605_26263.familyPoly`. -/
theorem familyPoly_def {R : Type*} [CommRing R] (q : ℕ) (E₀ A B C D : R) :
    familyPoly q E₀ A B C D =
      Polynomial.C E₀ * X ^ 2 + Polynomial.C A * X ^ (q + 1) +
        Polynomial.C B * X ^ (q ^ 2 + 1) + Polynomial.C C * X ^ (2 * q) +
        Polynomial.C D * X ^ (2 * q ^ 2) :=
  rfl

/-- Evaluation of `Papers.arxiv_2605_26263.familyPoly` at $x \in R$. -/
@[simp, grind =]
theorem eval_familyPoly {R : Type*} [CommRing R] (q : ℕ) (E₀ A B C D x : R) :
    (familyPoly q E₀ A B C D).eval x =
      E₀ * x ^ 2 + A * x ^ (q + 1) + B * x ^ (q ^ 2 + 1) + C * x ^ (2 * q) +
        D * x ^ (2 * q ^ 2) := by
  simp [familyPoly_def]

/-- Mapping coefficients of `Papers.arxiv_2605_26263.familyPoly` along a ring homomorphism
$\varphi$ commutes with `familyPoly`. -/
theorem familyPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : ℕ)
    (E₀ A B C D : R) :
    (familyPoly q E₀ A B C D).map φ =
      familyPoly q (φ E₀) (φ A) (φ B) (φ C) (φ D) := by
  simp [familyPoly_def]

/-- The zero-normalized directional difference polynomial
$F_\varepsilon(X) = f(X + \varepsilon) - f(X) - f(\varepsilon)$ of $f \in R[X]$ at
$\varepsilon \in R$. -/
noncomputable def diffPoly {R : Type*} [CommRing R] (f : R[X]) (ε : R) : R[X] :=
  f.comp (X + Polynomial.C ε) - f - Polynomial.C (f.eval ε)

/-- Definitional unfolding of `Papers.arxiv_2605_26263.diffPoly`. -/
theorem diffPoly_def {R : Type*} [CommRing R] (f : R[X]) (ε : R) :
    diffPoly f ε = f.comp (X + Polynomial.C ε) - f - Polynomial.C (f.eval ε) :=
  rfl

/-- Evaluating `Papers.arxiv_2605_26263.diffPoly f ε` at $x \in R$ yields
$f(x + \varepsilon) - f(x) - f(\varepsilon)$. -/
@[simp, grind =]
theorem eval_diffPoly {R : Type*} [CommRing R] (f : R[X]) (ε x : R) :
    (diffPoly f ε).eval x = f.eval (x + ε) - f.eval x - f.eval ε := by
  simp [diffPoly_def, eval_comp]

/-- The $q$-linearized coefficient triple
`![2 * E₀ * ε + A * ε ^ q + B * ε ^ (q ^ 2), A * ε + 2 * C * ε ^ q, B * ε + 2 * D * ε ^ (q ^ 2)]`
of the zero-normalized difference polynomial of `familyPoly q E₀ A B C D` at $\varepsilon$. -/
noncomputable def familyDiffCoeffs (q : ℕ) {E : Type*} [Semiring E]
    (E₀ A B C D ε : E) : Fin 3 → E :=
  ![2 * E₀ * ε + A * ε ^ q + B * ε ^ (q ^ 2), A * ε + 2 * C * ε ^ q,
    B * ε + 2 * D * ε ^ (q ^ 2)]

/-- Definitional unfolding of `Papers.arxiv_2605_26263.familyDiffCoeffs`. -/
theorem familyDiffCoeffs_def (q : ℕ) {E : Type*} [Semiring E]
    (E₀ A B C D ε : E) :
    familyDiffCoeffs q E₀ A B C D ε =
      ![2 * E₀ * ε + A * ε ^ q + B * ε ^ (q ^ 2), A * ε + 2 * C * ε ^ q,
        B * ε + 2 * D * ε ^ (q ^ 2)] :=
  rfl

/-- Zeroth entry of `Papers.arxiv_2605_26263.familyDiffCoeffs`. -/
@[simp]
theorem familyDiffCoeffs_zero (q : ℕ) {E : Type*} [Semiring E]
    (E₀ A B C D ε : E) :
    familyDiffCoeffs q E₀ A B C D ε 0 = 2 * E₀ * ε + A * ε ^ q + B * ε ^ (q ^ 2) :=
  rfl

/-- First entry of `Papers.arxiv_2605_26263.familyDiffCoeffs`. -/
@[simp]
theorem familyDiffCoeffs_one (q : ℕ) {E : Type*} [Semiring E]
    (E₀ A B C D ε : E) :
    familyDiffCoeffs q E₀ A B C D ε 1 = A * ε + 2 * C * ε ^ q :=
  rfl

/-- Second entry of `Papers.arxiv_2605_26263.familyDiffCoeffs`. -/
@[simp]
theorem familyDiffCoeffs_two (q : ℕ) {E : Type*} [Semiring E]
    (E₀ A B C D ε : E) :
    familyDiffCoeffs q E₀ A B C D ε 2 = B * ε + 2 * D * ε ^ (q ^ 2) :=
  rfl

/-- Over any commutative $F$-algebra $E$ for a finite field $F$ with $q = |F|$, the
zero-normalized difference `diffPoly (familyPoly q E₀ A B C D) ε` equals
`Polynomial.qLinearizedFin q (familyDiffCoeffs q E₀ A B C D ε)`. -/
theorem diffPoly_familyPoly {F E : Type*} [Field F] [Finite F] [CommRing E] [Algebra F E]
    (E₀ A B C D ε : E) :
    diffPoly (familyPoly (Nat.card F) E₀ A B C D) ε =
      qLinearizedFin (Nat.card F) (familyDiffCoeffs (Nat.card F) E₀ A B C D ε) := by
  let q := Nat.card F
  have h2 : (X + Polynomial.C ε : E[X]) ^ 2 - X ^ 2 - Polynomial.C (ε ^ 2) =
      Polynomial.C (2 * ε) * X := by
    simpa using PaperLib.Polynomial.X_add_C_pow_two_mul_sub_X_pow_sub_C (F := F) ε 0
  have hq1 : (X + Polynomial.C ε : E[X]) ^ (q + 1) - X ^ (q + 1) - Polynomial.C (ε ^ (q + 1)) =
      Polynomial.C ε * X ^ q + Polynomial.C (ε ^ q) * X := by
    simpa [q] using PaperLib.Polynomial.X_add_C_pow_add_sub_X_pow_sub_C (F := F) ε 1 0
  have hq21 : (X + Polynomial.C ε : E[X]) ^ (q ^ 2 + 1) - X ^ (q ^ 2 + 1) -
      Polynomial.C (ε ^ (q ^ 2 + 1)) =
      Polynomial.C ε * X ^ (q ^ 2) + Polynomial.C (ε ^ (q ^ 2)) * X := by
    simpa [q] using PaperLib.Polynomial.X_add_C_pow_add_sub_X_pow_sub_C (F := F) ε 2 0
  have h2q : (X + Polynomial.C ε : E[X]) ^ (2 * q) - X ^ (2 * q) -
      Polynomial.C (ε ^ (2 * q)) =
      Polynomial.C (2 * ε ^ q) * X ^ q := by
    simpa [q] using PaperLib.Polynomial.X_add_C_pow_two_mul_sub_X_pow_sub_C (F := F) ε 1
  have h2q2 : (X + Polynomial.C ε : E[X]) ^ (2 * q ^ 2) - X ^ (2 * q ^ 2) -
      Polynomial.C (ε ^ (2 * q ^ 2)) =
      Polynomial.C (2 * ε ^ (q ^ 2)) * X ^ (q ^ 2) := by
    simpa [q] using PaperLib.Polynomial.X_add_C_pow_two_mul_sub_X_pow_sub_C (F := F) ε 2
  rw [diffPoly_def, familyPoly_def, eval_add, eval_add, eval_add, eval_add]
  simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp, eval_mul, eval_C, eval_pow, eval_X,
    map_add, map_mul]
  rw [show Polynomial.C E₀ * (X + Polynomial.C ε) ^ 2 +
        Polynomial.C A * (X + Polynomial.C ε) ^ (q + 1) +
        Polynomial.C B * (X + Polynomial.C ε) ^ (q ^ 2 + 1) +
        Polynomial.C C * (X + Polynomial.C ε) ^ (2 * q) +
        Polynomial.C D * (X + Polynomial.C ε) ^ (2 * q ^ 2) -
        (Polynomial.C E₀ * X ^ 2 + Polynomial.C A * X ^ (q + 1) +
          Polynomial.C B * X ^ (q ^ 2 + 1) + Polynomial.C C * X ^ (2 * q) +
          Polynomial.C D * X ^ (2 * q ^ 2)) -
        (Polynomial.C E₀ * Polynomial.C (ε ^ 2) + Polynomial.C A * Polynomial.C (ε ^ (q + 1)) +
          Polynomial.C B * Polynomial.C (ε ^ (q ^ 2 + 1)) +
          Polynomial.C C * Polynomial.C (ε ^ (2 * q)) +
          Polynomial.C D * Polynomial.C (ε ^ (2 * q ^ 2))) =
      Polynomial.C E₀ * ((X + Polynomial.C ε) ^ 2 - X ^ 2 - Polynomial.C (ε ^ 2)) +
        Polynomial.C A * ((X + Polynomial.C ε) ^ (q + 1) - X ^ (q + 1) -
          Polynomial.C (ε ^ (q + 1))) +
        Polynomial.C B * ((X + Polynomial.C ε) ^ (q ^ 2 + 1) - X ^ (q ^ 2 + 1) -
          Polynomial.C (ε ^ (q ^ 2 + 1))) +
        Polynomial.C C * ((X + Polynomial.C ε) ^ (2 * q) - X ^ (2 * q) -
          Polynomial.C (ε ^ (2 * q))) +
        Polynomial.C D * ((X + Polynomial.C ε) ^ (2 * q ^ 2) - X ^ (2 * q ^ 2) -
          Polynomial.C (ε ^ (2 * q ^ 2))) by ring]
  rw [h2, hq1, hq21, h2q, h2q2, qLinearizedFin_fin_three, familyDiffCoeffs_zero,
    familyDiffCoeffs_one, familyDiffCoeffs_two]
  simp only [map_add, map_mul, map_ofNat]
  ring

/-- Over any commutative $F$-algebra $E$ for a finite field $F$ with $q = |F|$, the
zero-normalized difference of `(familyPoly q E₀ A B C D).map (algebraMap F E)` equals
`Polynomial.qLinearizedFin q` applied to the `familyDiffCoeffs` of the mapped coefficients. -/
theorem diffPoly_familyPoly_eq {F E : Type*} [Field F] [Finite F] [CommRing E] [Algebra F E]
    (E₀ A B C D : F) (ε : E) :
    diffPoly ((familyPoly (Nat.card F) E₀ A B C D).map (algebraMap F E)) ε =
      qLinearizedFin (Nat.card F)
        (familyDiffCoeffs (Nat.card F) (algebraMap F E E₀) (algebraMap F E A)
          (algebraMap F E B) (algebraMap F E C) (algebraMap F E D) ε) := by
  rw [familyPoly_map, diffPoly_familyPoly]

/-- The $q$-linearized trinomial $a X^{q^2} + b X^q + c X \in R[X]$ over a semiring $R$. -/
noncomputable def trinomialPoly {R : Type*} [Semiring R] (q : ℕ) (a b c : R) : R[X] :=
  Polynomial.C a * X ^ (q ^ 2) + Polynomial.C b * X ^ q + Polynomial.C c * X

/-- Definitional unfolding of `Papers.arxiv_2605_26263.trinomialPoly`. -/
theorem trinomialPoly_def {R : Type*} [Semiring R] (q : ℕ) (a b c : R) :
    trinomialPoly q a b c =
      Polynomial.C a * X ^ (q ^ 2) + Polynomial.C b * X ^ q + Polynomial.C c * X :=
  rfl

/-- Evaluation of `Papers.arxiv_2605_26263.trinomialPoly` at $x \in R$. -/
@[simp, grind =]
theorem eval_trinomialPoly {R : Type*} [Semiring R] (q : ℕ) (a b c x : R) :
    (trinomialPoly q a b c).eval x = a * x ^ (q ^ 2) + b * x ^ q + c * x := by
  simp [trinomialPoly_def]

/-- Mapping coefficients of `Papers.arxiv_2605_26263.trinomialPoly` along a semiring
homomorphism $\varphi$ commutes with `trinomialPoly`. -/
theorem trinomialPoly_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (q : ℕ)
    (a b c : R) :
    (trinomialPoly q a b c).map φ = trinomialPoly q (φ a) (φ b) (φ c) := by
  simp [trinomialPoly_def]

/-- Identification of `Papers.arxiv_2605_26263.trinomialPoly` with
`Polynomial.qLinearizedFin q ![c, b, a]`. -/
theorem trinomialPoly_eq_qLinearizedFin {R : Type*} [Semiring R] (q : ℕ) (a b c : R) :
    trinomialPoly q a b c = qLinearizedFin q ![c, b, a] := by
  rw [trinomialPoly_def, qLinearizedFin_fin_three]
  rfl

end Polynomials

/-! ### 3. Linearized Polynomial Permutation Criteria -/

section LinearizedCriteria

/-- Over a finite field extension $E / F$ with $q = |F|$, a $q$-linearized polynomial
`Polynomial.qLinearizedFin q c` is a permutation polynomial of $E$ if and only if $0$ is its only
root in $E$. -/
theorem qLinearizedFin_isPermutation_iff_only_zero_root
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    {n : ℕ} (c : Fin n → E) :
    (Polynomial.qLinearizedFin (Nat.card F) c).IsPermutation ↔
      ∀ x : E, (Polynomial.qLinearizedFin (Nat.card F) c).eval x = 0 → x = 0 :=
  PaperLib.FiniteField.isPermutation_qLinearizedFin_iff_forall_eval_eq_zero c

/-- Over a degree-$n$ finite field extension $E / F$ with $q = |F|$, a $q$-linearized polynomial
`Polynomial.qLinearizedFin q c` is a permutation polynomial of $E$ if and only if its Dickson
matrix `FiniteField.dicksonMatrix q c` has nonzero determinant. -/
theorem qLinearizedFin_isPermutation_iff_det_dicksonMatrix_ne_zero
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    {n : ℕ} (hn : Module.finrank F E = n) (c : Fin n → E) :
    (Polynomial.qLinearizedFin (Nat.card F) c).IsPermutation ↔
      (FiniteField.dicksonMatrix (Nat.card F) c).det ≠ 0 :=
  PaperLib.FiniteField.isPermutation_qLinearizedFin_iff_det_dicksonMatrix_ne_zero hn c

end LinearizedCriteria

/-! ### 4. Planarity Condition and Cubic Trinomial Criterion over $\mathbb{F}_{q^3}$ -/

section CubicPlanarCriteria

/-- Explicit symmetric Frobenius cubic expansion for the determinant of the $3 \times 3$ Dickson
matrix of `familyDiffCoeffs` over a degree-$3$ finite field extension $E / F$ ($q = |F|$). -/
theorem det_dicksonMatrix_familyDiffCoeffs_eq
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (E₀ A B C D : F) (ε : E) :
    let q := Nat.card F
    (FiniteField.dicksonMatrix q (familyDiffCoeffs q (algebraMap F E E₀) (algebraMap F E A)
      (algebraMap F E B) (algebraMap F E C) (algebraMap F E D) ε)).det =
      algebraMap F E (-2 * A ^ 2 * D + 2 * A * B * E₀ - 2 * B ^ 2 * C) *
        (ε ^ 3 + ε ^ (3 * q) + ε ^ (3 * q ^ 2)) +
      algebraMap F E (2 * A ^ 2 * C - 2 * A * B * D - 4 * A * C * D + 4 * A * E₀ ^ 2 +
        2 * B ^ 2 * E₀ - 4 * B * C * E₀ + 4 * B * D ^ 2) *
        (ε ^ (2 + q) + ε ^ (1 + 2 * q ^ 2) + ε ^ (2 * q + q ^ 2)) +
      algebraMap F E (2 * A ^ 2 * E₀ - 2 * A * B * C + 4 * A * C ^ 2 - 4 * A * D * E₀ +
        2 * B ^ 2 * D - 4 * B * C * D + 4 * B * E₀ ^ 2) *
        (ε ^ (2 + q ^ 2) + ε ^ (1 + 2 * q) + ε ^ (q + 2 * q ^ 2)) +
      algebraMap F E (2 * A ^ 3 + 2 * B ^ 3 + 8 * C ^ 3 - 24 * C * D * E₀ +
        8 * D ^ 3 + 8 * E₀ ^ 3) * ε ^ (1 + q + q ^ 2) := by
  intro q
  let e₀ := algebraMap F E E₀
  let a := algebraMap F E A
  let b := algebraMap F E B
  let c := algebraMap F E C
  let d := algebraMap F E D
  let x := ε
  let y := ε ^ q
  let z := ε ^ (q ^ 2)
  let v := familyDiffCoeffs q e₀ a b c d ε
  have hv0 : v 0 = 2 * e₀ * x + a * y + b * z := rfl
  have hv1 : v 1 = a * x + 2 * c * y := rfl
  have hv2 : v 2 = b * x + 2 * d * z := rfl
  have hpow_q : ∀ (t : F), algebraMap F E t ^ q = algebraMap F E t :=
    fun t ↦ algebraMap_pow_natCard t
  have hpow_q2 : ∀ (t : F), algebraMap F E t ^ (q ^ 2) = algebraMap F E t :=
    fun t ↦ algebraMap_pow_natCard_pow 2 t
  have h2q : (2 : E) ^ q = 2 := by simpa [q] using natCast_pow_natCard_pow (F := F) (E := E) 1 2
  have h2q2 : (2 : E) ^ (q ^ 2) = 2 := natCast_pow_natCard_pow (F := F) (E := E) 2 2
  have hyq : y ^ q = z := by rw [← pow_mul, ← pow_two]
  have hzq : z ^ q = x := pow_natCard_sq_pow_natCard hdeg ε
  have hyq2 : y ^ (q ^ 2) = x := pow_natCard_pow_natCard_sq hdeg ε
  have hzq2 : z ^ (q ^ 2) = y := pow_natCard_sq_pow_natCard_sq hdeg ε
  have hv0q : v 0 ^ q = 2 * e₀ * y + a * z + b * x := by
    rw [hv0, add_pow_natCard, add_pow_natCard, mul_pow, mul_pow, mul_pow, mul_pow,
      h2q, hpow_q E₀, hpow_q A, hpow_q B, hyq, hzq]
  have hv1q : v 1 ^ q = a * y + 2 * c * z := by
    rw [hv1, add_pow_natCard, mul_pow, mul_pow, mul_pow, h2q, hpow_q A, hpow_q C, hyq]
  have hv2q : v 2 ^ q = b * y + 2 * d * x := by
    rw [hv2, add_pow_natCard, mul_pow, mul_pow, mul_pow, h2q, hpow_q B, hpow_q D, hzq]
  have hv0q2 : v 0 ^ (q ^ 2) = 2 * e₀ * z + a * x + b * y := by
    rw [hv0, add_pow_natCard_pow, add_pow_natCard_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      h2q2, hpow_q2 E₀, hpow_q2 A, hpow_q2 B, hyq2, hzq2]
  have hv1q2 : v 1 ^ (q ^ 2) = a * z + 2 * c * x := by
    rw [hv1, add_pow_natCard_pow, mul_pow, mul_pow, mul_pow, h2q2, hpow_q2 A, hpow_q2 C, hyq2]
  have hv2q2 : v 2 ^ (q ^ 2) = b * z + 2 * d * y := by
    rw [hv2, add_pow_natCard_pow, mul_pow, mul_pow, mul_pow, h2q2, hpow_q2 B, hpow_q2 D, hzq2]
  have hexp3q : ε ^ (3 * q) = y ^ 3 := by rw [mul_comm 3 q, pow_mul]
  have hexp3q2 : ε ^ (3 * q ^ 2) = z ^ 3 := by rw [mul_comm 3 (q ^ 2), pow_mul]
  have hexp2q : ε ^ (2 + q) = x ^ 2 * y := by rw [pow_add]
  have hexp12q2 : ε ^ (1 + 2 * q ^ 2) = x * z ^ 2 := by
    rw [pow_add, pow_one, mul_comm 2 (q ^ 2), pow_mul]
  have hexp2qq2 : ε ^ (2 * q + q ^ 2) = y ^ 2 * z := by
    rw [pow_add, mul_comm 2 q, pow_mul]
  have hexp2q2 : ε ^ (2 + q ^ 2) = x ^ 2 * z := by rw [pow_add]
  have hexp12q : ε ^ (1 + 2 * q) = x * y ^ 2 := by
    rw [pow_add, pow_one, mul_comm 2 q, pow_mul]
  have hexpqq2 : ε ^ (q + 2 * q ^ 2) = y * z ^ 2 := by
    rw [pow_add, mul_comm 2 (q ^ 2), pow_mul]
  have hexp1qq2 : ε ^ (1 + q + q ^ 2) = x * y * z := by rw [pow_add, pow_add, pow_one]
  change (FiniteField.dicksonMatrix q v).det = _
  rw [PaperLib.FiniteField.dicksonMatrix_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hv0q, hv1q, hv2q, hv0q2, hv1q2, hv2q2, hv0, hv1, hv2]
  rw [hexp3q, hexp3q2, hexp2q, hexp12q2, hexp2qq2, hexp2q2, hexp12q, hexpqq2, hexp1qq2]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  change (2 * e₀ * x + a * y + b * z) * (2 * e₀ * y + a * z + b * x) *
      (2 * e₀ * z + a * x + b * y) -
      (2 * e₀ * x + a * y + b * z) * (a * y + 2 * c * z) * (b * z + 2 * d * y) -
      (a * x + 2 * c * y) * (b * y + 2 * d * x) * (2 * e₀ * z + a * x + b * y) +
      (a * x + 2 * c * y) * (a * y + 2 * c * z) * (a * z + 2 * c * x) +
      (b * x + 2 * d * z) * (b * y + 2 * d * x) * (b * z + 2 * d * y) -
      (b * x + 2 * d * z) * (2 * e₀ * y + a * z + b * x) * (a * z + 2 * c * x) =
    (-2 * a ^ 2 * d + 2 * a * b * e₀ - 2 * b ^ 2 * c) * (x ^ 3 + y ^ 3 + z ^ 3) +
      (2 * a ^ 2 * c - 2 * a * b * d - 4 * a * c * d + 4 * a * e₀ ^ 2 +
        2 * b ^ 2 * e₀ - 4 * b * c * e₀ + 4 * b * d ^ 2) *
        (x ^ 2 * y + x * z ^ 2 + y ^ 2 * z) +
      (2 * a ^ 2 * e₀ - 2 * a * b * c + 4 * a * c ^ 2 - 4 * a * d * e₀ +
        2 * b ^ 2 * d - 4 * b * c * d + 4 * b * e₀ ^ 2) *
        (x ^ 2 * z + x * y ^ 2 + y * z ^ 2) +
      (2 * a ^ 3 + 2 * b ^ 3 + 8 * c ^ 3 - 24 * c * d * e₀ + 8 * d ^ 3 + 8 * e₀ ^ 3) *
        (x * y * z)
  ring

/-- Characterization of planarity for `familyPoly (Nat.card F) E₀ A B C D` over a degree-$3$
finite field extension $E / F$ ($q = |F|$).

This holds unconditionally without assuming $\mathrm{char}(F) \neq 2$ or nonvanishing of the
coefficient tuple $(E_0, A, B, C, D)$: in characteristic $2$ or when all five coefficients vanish,
both sides evaluate to `False`. -/
theorem prop_condition
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (E₀ A B C D : F) :
    ((familyPoly (Nat.card F) E₀ A B C D).map (algebraMap F E)).IsPlanar ↔
      ∀ ε : E, ε ≠ 0 →
        algebraMap F E (-2 * A ^ 2 * D + 2 * A * B * E₀ - 2 * B ^ 2 * C) *
          (ε ^ 3 + ε ^ (3 * Nat.card F) + ε ^ (3 * Nat.card F ^ 2)) +
        algebraMap F E (2 * A ^ 2 * C - 2 * A * B * D - 4 * A * C * D + 4 * A * E₀ ^ 2 +
          2 * B ^ 2 * E₀ - 4 * B * C * E₀ + 4 * B * D ^ 2) *
          (ε ^ (2 + Nat.card F) + ε ^ (1 + 2 * Nat.card F ^ 2) +
            ε ^ (2 * Nat.card F + Nat.card F ^ 2)) +
        algebraMap F E (2 * A ^ 2 * E₀ - 2 * A * B * C + 4 * A * C ^ 2 - 4 * A * D * E₀ +
          2 * B ^ 2 * D - 4 * B * C * D + 4 * B * E₀ ^ 2) *
          (ε ^ (2 + Nat.card F ^ 2) + ε ^ (1 + 2 * Nat.card F) +
            ε ^ (Nat.card F + 2 * Nat.card F ^ 2)) +
        algebraMap F E (2 * A ^ 3 + 2 * B ^ 3 + 8 * C ^ 3 - 24 * C * D * E₀ +
          8 * D ^ 3 + 8 * E₀ ^ 3) * ε ^ (1 + Nat.card F + Nat.card F ^ 2) ≠ 0 := by
  have hdiff : ∀ ε : E, ε ≠ 0 →
      ((familyPoly (Nat.card F) E₀ A B C D).map (algebraMap F E)).comp (X + Polynomial.C ε) -
          (familyPoly (Nat.card F) E₀ A B C D).map (algebraMap F E) -
          Polynomial.C (((familyPoly (Nat.card F) E₀ A B C D).map (algebraMap F E)).eval ε) =
        qLinearizedFin (Nat.card F)
          (familyDiffCoeffs (Nat.card F) (algebraMap F E E₀) (algebraMap F E A)
            (algebraMap F E B) (algebraMap F E C) (algebraMap F E D) ε) :=
    fun ε _ ↦ (diffPoly_def _ ε).symm.trans (diffPoly_familyPoly_eq E₀ A B C D ε)
  rw [PaperLib.FiniteField.isPlanar_iff_det_dicksonMatrix_ne_zero_of_diff_eq hdeg hdiff]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [det_dicksonMatrix_familyDiffCoeffs_eq hdeg]

/-- Over a degree-$3$ finite field extension $E / F$ ($q = |F|$), the $q$-linearized trinomial
`(trinomialPoly q a b c).map (algebraMap F E)` with $a, b, c \in F$ has no nonzero roots in $E$ if
and only if $a^3 + b^3 + c^3 - 3 a b c \neq 0$ in $F$.

This holds unconditionally for every prime power $q = |F|$, including characteristic $2$. -/
theorem trinomialPoly_no_nonzero_roots_iff
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (a b c : F) :
    (∀ ε : E, ε ≠ 0 → ((trinomialPoly (Nat.card F) a b c).map (algebraMap F E)).eval ε ≠ 0) ↔
      a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ≠ 0 := by
  have heval : ∀ ε : E,
      ((trinomialPoly (Nat.card F) a b c).map (algebraMap F E)).eval ε =
        algebraMap F E a * ε ^ (Nat.card F ^ 2) + algebraMap F E b * ε ^ Nat.card F +
          algebraMap F E c * ε := fun ε ↦ by
    rw [trinomialPoly_map, eval_trinomialPoly]
  simp_rw [heval]
  exact PaperLib.FiniteField.forall_eval_qLinearizedFin_fin_three_ne_zero_iff hdeg a b c

/-- `Polynomial.aeval` form of `trinomialPoly_no_nonzero_roots_iff`: over a degree-$3$ finite field
extension $E / F$ ($q = |F|$), `aeval ε (trinomialPoly q a b c) ≠ 0` for all nonzero
$\varepsilon \in E$ if and only if $a^3 + b^3 + c^3 - 3 a b c \neq 0$ in $F$. -/
theorem trinomialPoly_aeval_ne_zero_iff
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (a b c : F) :
    (∀ ε : E, ε ≠ 0 → aeval ε (trinomialPoly (Nat.card F) a b c) ≠ 0) ↔
      a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ≠ 0 := by
  have haeval : ∀ ε : E, aeval ε (trinomialPoly (Nat.card F) a b c) =
      ((trinomialPoly (Nat.card F) a b c).map (algebraMap F E)).eval ε := fun ε ↦ by
    rw [aeval_def, ← eval_map]
  simp_rw [haeval]
  exact trinomialPoly_no_nonzero_roots_iff hdeg a b c

end CubicPlanarCriteria

end Papers.arxiv_2605_26263
