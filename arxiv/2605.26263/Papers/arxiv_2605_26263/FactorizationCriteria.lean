module

public import Papers.arxiv_2605_26263.Preliminaries

/-!
# Matrix Nonvanishing and Trinomial Factorization Criteria for Planar Pentanomials

This module formalizes Propositions 2.3–2.4, Theorem 2.5, and Corollary 2.6 of João Paulo
Guardieiro, Adler Marques, Luciane Quoos, and Guilherme Tizziotti, *"On planar functions over
$\mathbb{F}_{q^3}$"* (`arXiv:2605.26263`):

1. **Special $3 \times 3$ Frobenius matrices (`matrixA`, `matrixB`)**: exact determinant
   factorizations
   $\det(A_\varepsilon) = 4(\varepsilon^{q^2} + \varepsilon^q)(\varepsilon^{q^2} + \varepsilon)
   (\varepsilon^q + \varepsilon)$ and
   $\det(B_\varepsilon) = 2(\varepsilon^{q^2} - \varepsilon^q + \varepsilon)
   (\varepsilon^{q^2} + \varepsilon^q - \varepsilon)(-\varepsilon^{q^2} + \varepsilon^q +
   \varepsilon)$, and nonvanishing for all nonzero $\varepsilon \in \mathbb{F}_{q^3}^*$ in odd
   characteristic (`det_matrixA_eq`, `det_matrixA_ne_zero`, `det_matrixB_eq`,
   `det_matrixB_ne_zero`).
2. **Three-trinomial determinant factorization (`prod_polis`)**: when three root-free
   $q$-linearized trinomials $P_i(X) = a_i X^{q^2} + b_i X^q + c_i X$ over $\mathbb{F}_q$ satisfy
   the symmetric parameter identities `HasSymmetricTrinomialCoeffs` and $(E_0, A, B, C, D) \in
   \mathbb{F}_q^5$ solves the four-equation system `SatisfiesFactorSystem`, the Dickson
   determinant of the difference polynomial factors as
   $\Delta_{F_\varepsilon} = 4 P_1(\varepsilon) P_2(\varepsilon) P_3(\varepsilon)$, guaranteeing
   planarity of `familyPoly q E₀ A B C D` for odd $q$.
3. **Cyclic specialization (`cor1poli`)**: specializing `prod_polis` to a single root-free
   $q$-linearized trinomial $a X^{q^2} + b X^q + c X$ and its cyclic shifts $(b, c, a)$ and
   $(c, a, b)$.

## Main declarations

* `Papers.arxiv_2605_26263.matrixA`, `Papers.arxiv_2605_26263.matrixA_def`,
  `Papers.arxiv_2605_26263.det_matrixA_eq`,
  `Papers.arxiv_2605_26263.det_matrixA_ne_zero_of_two_ne_zero`,
  `Papers.arxiv_2605_26263.det_matrixA_ne_zero`: first $3 \times 3$ Frobenius matrix family
  $A_\varepsilon$, its factored determinant, and odd-characteristic nonvanishing.
* `Papers.arxiv_2605_26263.matrixB`, `Papers.arxiv_2605_26263.matrixB_def`,
  `Papers.arxiv_2605_26263.det_matrixB_eq`,
  `Papers.arxiv_2605_26263.det_matrixB_ne_zero_of_two_ne_zero`,
  `Papers.arxiv_2605_26263.det_matrixB_ne_zero`: second $3 \times 3$ Frobenius matrix family
  $B_\varepsilon$, its factored determinant, and odd-characteristic nonvanishing.
* `Papers.arxiv_2605_26263.factorAlpha`, `Papers.arxiv_2605_26263.factorBeta`,
  `Papers.arxiv_2605_26263.factorGamma`, `Papers.arxiv_2605_26263.factorDelta`,
  `Papers.arxiv_2605_26263.HasSymmetricTrinomialCoeffs`,
  `Papers.arxiv_2605_26263.hasSymmetricTrinomialCoeffs_iff`,
  `Papers.arxiv_2605_26263.SatisfiesFactorSystem`,
  `Papers.arxiv_2605_26263.satisfiesFactorSystem_iff`,
  `Papers.arxiv_2605_26263.det_dicksonMatrix_eq_four_mul_trinomial_prod`,
  `Papers.arxiv_2605_26263.prod_polis`: three-trinomial factorization criterion for planar
  pentanomials over $\mathbb{F}_{q^3}$.
* `Papers.arxiv_2605_26263.cyclicAlpha`, `Papers.arxiv_2605_26263.cyclicBeta`,
  `Papers.arxiv_2605_26263.cyclicGamma`, `Papers.arxiv_2605_26263.cyclicDelta`,
  `Papers.arxiv_2605_26263.cor1poli`: cyclic one-trinomial specialization.

## Source correspondence

* `arXiv:2605.26263`
  (`Families_of_planar_functions_over_Fq3_V12.tex`):
  * Section 2, Proposition 2.3 (lines 291–352):
    `Papers.arxiv_2605_26263.matrixA`, `Papers.arxiv_2605_26263.matrixA_def`,
    `Papers.arxiv_2605_26263.det_matrixA_eq`,
    `Papers.arxiv_2605_26263.det_matrixA_ne_zero_of_two_ne_zero`,
    `Papers.arxiv_2605_26263.det_matrixA_ne_zero`.
  * Section 2, Proposition 2.4 (lines 355–440):
    `Papers.arxiv_2605_26263.matrixB`, `Papers.arxiv_2605_26263.matrixB_def`,
    `Papers.arxiv_2605_26263.det_matrixB_eq`,
    `Papers.arxiv_2605_26263.det_matrixB_ne_zero_of_two_ne_zero`,
    `Papers.arxiv_2605_26263.det_matrixB_ne_zero`.
  * Section 2, Theorem 2.5 and Eq. (2) (lines 449–485):
    `Papers.arxiv_2605_26263.factorAlpha`, `Papers.arxiv_2605_26263.factorBeta`,
    `Papers.arxiv_2605_26263.factorGamma`, `Papers.arxiv_2605_26263.factorDelta`,
    `Papers.arxiv_2605_26263.HasSymmetricTrinomialCoeffs`,
    `Papers.arxiv_2605_26263.SatisfiesFactorSystem`,
    `Papers.arxiv_2605_26263.det_dicksonMatrix_eq_four_mul_trinomial_prod`,
    `Papers.arxiv_2605_26263.prod_polis`.
  * Section 2, Corollary 2.6 (lines 487–511):
    `Papers.arxiv_2605_26263.cyclicAlpha`, `Papers.arxiv_2605_26263.cyclicBeta`,
    `Papers.arxiv_2605_26263.cyclicGamma`, `Papers.arxiv_2605_26263.cyclicDelta`,
    `Papers.arxiv_2605_26263.cor1poli`.
-/

@[expose] public section

namespace Papers.arxiv_2605_26263

open Polynomial
open PaperLib.Polynomial (qLinearizedFin)

/-! ### 1. Odd-Characteristic Nonvanishing Helpers -/

section Helpers

private lemma two_ne_zero_of_odd_natCard (F : Type*) [Field F] [Finite F]
    (hodd : Odd (Nat.card F)) : (2 : F) ≠ 0 := by
  intro h2
  let _ := Fintype.ofFinite F
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  have h2nat : ((2 : ℕ) : F) = 0 := by simpa using h2
  have hp2 : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp h2nat
  have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
  have heven : Even (Nat.card F) := by
    rw [Nat.card_eq_fintype_card, hcard, hpeq]
    exact even_two.pow_of_ne_zero n.ne_zero
  exact (Nat.not_even_iff_odd.mpr hodd) heven

private lemma four_ne_zero_of_two_ne_zero {R : Type*} [Ring R] [NoZeroDivisors R]
    (h2 : (2 : R) ≠ 0) : (4 : R) ≠ 0 := by
  have h4 : (4 : R) = 2 * 2 := by norm_num
  rw [h4]
  exact mul_ne_zero h2 h2

end Helpers

/-! ### 2. First Frobenius Matrix Family `matrixA` -/

section MatrixA

/-- The $3 \times 3$ Frobenius matrix $A_\varepsilon$ associated to $\varepsilon \in E$. -/
noncomputable def matrixA {E : Type*} [Semiring E] (q : ℕ) (ε : E) : Matrix (Fin 3) (Fin 3) E :=
  Matrix.of
    ![![2 * ε + ε ^ q + ε ^ (q ^ 2), (ε + ε ^ (q ^ 2)) ^ q, (ε + ε ^ q) ^ (q ^ 2)],
      ![ε + ε ^ q, (2 * ε + ε ^ q + ε ^ (q ^ 2)) ^ q, (ε + ε ^ (q ^ 2)) ^ (q ^ 2)],
      ![ε + ε ^ (q ^ 2), (ε + ε ^ q) ^ q, (2 * ε + ε ^ q + ε ^ (q ^ 2)) ^ (q ^ 2)]]

/-- Definitional unfolding of `matrixA`. -/
theorem matrixA_def {E : Type*} [Semiring E] (q : ℕ) (ε : E) :
    matrixA q ε = Matrix.of
      ![![2 * ε + ε ^ q + ε ^ (q ^ 2), (ε + ε ^ (q ^ 2)) ^ q, (ε + ε ^ q) ^ (q ^ 2)],
        ![ε + ε ^ q, (2 * ε + ε ^ q + ε ^ (q ^ 2)) ^ q, (ε + ε ^ (q ^ 2)) ^ (q ^ 2)],
        ![ε + ε ^ (q ^ 2), (ε + ε ^ q) ^ q, (2 * ε + ε ^ q + ε ^ (q ^ 2)) ^ (q ^ 2)]] :=
  rfl

/-- Over a degree-$3$ finite field extension $E / F$ ($q = |F|$), the determinant of `matrixA q ε`
factors as
$\det(A_\varepsilon) = 4(\varepsilon^{q^2} + \varepsilon^q)(\varepsilon^{q^2} + \varepsilon)
(\varepsilon^q + \varepsilon)$. -/
theorem det_matrixA_eq
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (ε : E) :
    (matrixA (Nat.card F) ε).det =
      4 * (ε ^ (Nat.card F ^ 2) + ε ^ Nat.card F) * (ε ^ (Nat.card F ^ 2) + ε) *
        (ε ^ Nat.card F + ε) := by
  let q := Nat.card F
  let x := ε
  let y := ε ^ q
  let z := ε ^ (q ^ 2)
  have h2q : (2 : E) ^ q = 2 := by simpa [q] using natCast_pow_natCard_pow (F := F) (E := E) 1 2
  have h2q2 : (2 : E) ^ (q ^ 2) = 2 := natCast_pow_natCard_pow (F := F) (E := E) 2 2
  have hyq : y ^ q = z := by rw [← pow_mul, ← pow_two]
  have hzq : z ^ q = x := pow_natCard_sq_pow_natCard hdeg ε
  have hyq2 : y ^ (q ^ 2) = x := pow_natCard_pow_natCard_sq hdeg ε
  have hzq2 : z ^ (q ^ 2) = y := pow_natCard_sq_pow_natCard_sq hdeg ε
  have e01 : (ε + ε ^ (q ^ 2)) ^ q = x + y := by
    rw [add_pow_natCard, hzq, add_comm]
  have e02 : (ε + ε ^ q) ^ (q ^ 2) = x + z := by
    rw [add_pow_natCard_pow, hyq2, add_comm]
  have e11 : (2 * ε + ε ^ q + ε ^ (q ^ 2)) ^ q = 2 * y + z + x := by
    rw [add_pow_natCard, add_pow_natCard, mul_pow, h2q, hyq, hzq]
  have e12 : (ε + ε ^ (q ^ 2)) ^ (q ^ 2) = y + z := by
    rw [add_pow_natCard_pow]
    change x ^ (q ^ 2) + z ^ (q ^ 2) = y + z
    rw [hzq2, add_comm]
  have e21 : (ε + ε ^ q) ^ q = y + z := by
    rw [add_pow_natCard, hyq]
  have e22 : (2 * ε + ε ^ q + ε ^ (q ^ 2)) ^ (q ^ 2) = 2 * z + x + y := by
    rw [add_pow_natCard_pow, add_pow_natCard_pow, mul_pow, h2q2, hyq2, hzq2]
  change (matrixA q ε).det = 4 * (z + y) * (z + x) * (y + x)
  rw [matrixA_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [e01, e02, e11, e12, e21, e22]
  change (2 * x + y + z) * (2 * y + z + x) * (2 * z + x + y) -
      (2 * x + y + z) * (y + z) * (y + z) -
      (x + y) * (x + y) * (2 * z + x + y) +
      (x + y) * (y + z) * (x + z) +
      (x + z) * (x + y) * (y + z) -
      (x + z) * (2 * y + z + x) * (x + z) =
    4 * (z + y) * (z + x) * (y + x)
  ring

/-- Over a degree-$3$ finite field extension $E / F$ with `(2 : F) ≠ 0`, `det (matrixA q ε) ≠ 0`
for every nonzero $\varepsilon \in E$. -/
theorem det_matrixA_ne_zero_of_two_ne_zero
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (h2 : (2 : F) ≠ 0) {ε : E} (hε : ε ≠ 0) :
    (matrixA (Nat.card F) ε).det ≠ 0 := by
  rw [det_matrixA_eq hdeg]
  have h2E : (2 : E) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr h2
  have h4 : (4 : E) ≠ 0 := four_ne_zero_of_two_ne_zero h2E
  have hroot : ∀ x : E, x ≠ 0 → x ^ (Nat.card F ^ 2) + x ^ Nat.card F ≠ 0 := by
    have hcoeff : (1 : F) ^ 3 + 1 ^ 3 + 0 ^ 3 - 3 * 1 * 1 * 0 ≠ 0 := by
      have hval : (1 : F) ^ 3 + 1 ^ 3 + 0 ^ 3 - 3 * 1 * 1 * 0 = 2 := by ring
      rw [hval]
      exact h2
    have htr := (trinomialPoly_no_nonzero_roots_iff hdeg (1 : F) 1 0).mpr hcoeff
    intro x hx
    simpa [trinomialPoly_map, eval_trinomialPoly] using htr x hx
  have hf1 : ε ^ (Nat.card F ^ 2) + ε ^ Nat.card F ≠ 0 := hroot ε hε
  have hf2 : ε ^ (Nat.card F ^ 2) + ε ≠ 0 := by
    have hy : ε ^ Nat.card F ≠ 0 := pow_ne_zero _ hε
    have hy' := hroot (ε ^ Nat.card F) hy
    rw [pow_natCard_pow_natCard_sq hdeg, ← pow_mul, ← pow_two, add_comm] at hy'
    exact hy'
  have hf3 : ε ^ Nat.card F + ε ≠ 0 := by
    have hz : ε ^ (Nat.card F ^ 2) ≠ 0 := pow_ne_zero _ hε
    have hz' := hroot (ε ^ (Nat.card F ^ 2)) hz
    rw [pow_natCard_sq_pow_natCard_sq hdeg, pow_natCard_sq_pow_natCard hdeg] at hz'
    exact hz'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hf1) hf2) hf3

/-- Over a degree-$3$ finite field extension $E / F$ of odd cardinality $q = |F|$,
`det (matrixA q ε) ≠ 0` for every nonzero $\varepsilon \in E$. -/
theorem det_matrixA_ne_zero
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (hodd : Odd (Nat.card F)) {ε : E} (hε : ε ≠ 0) :
    (matrixA (Nat.card F) ε).det ≠ 0 :=
  det_matrixA_ne_zero_of_two_ne_zero hdeg (two_ne_zero_of_odd_natCard F hodd) hε

end MatrixA

/-! ### 3. Second Frobenius Matrix Family `matrixB` -/

section MatrixB

/-- The $3 \times 3$ Frobenius matrix $B_\varepsilon$ associated to $\varepsilon \in E$. -/
noncomputable def matrixB {E : Type*} [Ring E] (q : ℕ) (ε : E) : Matrix (Fin 3) (Fin 3) E :=
  Matrix.of
    ![![2 * ε - ε ^ q - ε ^ (q ^ 2), (2 * ε ^ (q ^ 2) - ε) ^ q, (2 * ε ^ q - ε) ^ (q ^ 2)],
      ![2 * ε ^ q - ε, (2 * ε - ε ^ q - ε ^ (q ^ 2)) ^ q, (2 * ε ^ (q ^ 2) - ε) ^ (q ^ 2)],
      ![2 * ε ^ (q ^ 2) - ε, (2 * ε ^ q - ε) ^ q, (2 * ε - ε ^ q - ε ^ (q ^ 2)) ^ (q ^ 2)]]

/-- Definitional unfolding of `matrixB`. -/
theorem matrixB_def {E : Type*} [Ring E] (q : ℕ) (ε : E) :
    matrixB q ε = Matrix.of
      ![![2 * ε - ε ^ q - ε ^ (q ^ 2), (2 * ε ^ (q ^ 2) - ε) ^ q, (2 * ε ^ q - ε) ^ (q ^ 2)],
        ![2 * ε ^ q - ε, (2 * ε - ε ^ q - ε ^ (q ^ 2)) ^ q, (2 * ε ^ (q ^ 2) - ε) ^ (q ^ 2)],
        ![2 * ε ^ (q ^ 2) - ε, (2 * ε ^ q - ε) ^ q, (2 * ε - ε ^ q - ε ^ (q ^ 2)) ^ (q ^ 2)]] :=
  rfl

/-- Over a degree-$3$ finite field extension $E / F$ ($q = |F|$), the determinant of `matrixB q ε`
factors as
$\det(B_\varepsilon) = 2(\varepsilon^{q^2} - \varepsilon^q + \varepsilon)
(\varepsilon^{q^2} + \varepsilon^q - \varepsilon)(-\varepsilon^{q^2} + \varepsilon^q +
\varepsilon)$. -/
theorem det_matrixB_eq
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (ε : E) :
    (matrixB (Nat.card F) ε).det =
      2 * (ε ^ (Nat.card F ^ 2) - ε ^ Nat.card F + ε) *
        (ε ^ (Nat.card F ^ 2) + ε ^ Nat.card F - ε) *
        (-ε ^ (Nat.card F ^ 2) + ε ^ Nat.card F + ε) := by
  let q := Nat.card F
  let x := ε
  let y := ε ^ q
  let z := ε ^ (q ^ 2)
  have h2q : (2 : E) ^ q = 2 := by simpa [q] using natCast_pow_natCard_pow (F := F) (E := E) 1 2
  have h2q2 : (2 : E) ^ (q ^ 2) = 2 := natCast_pow_natCard_pow (F := F) (E := E) 2 2
  have hyq : y ^ q = z := by rw [← pow_mul, ← pow_two]
  have hzq : z ^ q = x := pow_natCard_sq_pow_natCard hdeg ε
  have hyq2 : y ^ (q ^ 2) = x := pow_natCard_pow_natCard_sq hdeg ε
  have hzq2 : z ^ (q ^ 2) = y := pow_natCard_sq_pow_natCard_sq hdeg ε
  have sub_q : ∀ a b : E, (a - b) ^ q = a ^ q - b ^ q := fun a b ↦ by
    simpa [q] using sub_pow_natCard_pow (F := F) 1 a b
  have e01 : (2 * ε ^ (q ^ 2) - ε) ^ q = 2 * x - y := by
    rw [sub_q, mul_pow, h2q, hzq]
  have e02 : (2 * ε ^ q - ε) ^ (q ^ 2) = 2 * x - z := by
    rw [sub_pow_natCard_pow, mul_pow, h2q2, hyq2]
  have e11 : (2 * ε - ε ^ q - ε ^ (q ^ 2)) ^ q = 2 * y - z - x := by
    rw [sub_q, sub_q, mul_pow, h2q, hyq, hzq]
  have e12 : (2 * ε ^ (q ^ 2) - ε) ^ (q ^ 2) = 2 * y - z := by
    rw [sub_pow_natCard_pow, mul_pow, h2q2, hzq2]
  have e21 : (2 * ε ^ q - ε) ^ q = 2 * z - y := by
    rw [sub_q, mul_pow, h2q, hyq]
  have e22 : (2 * ε - ε ^ q - ε ^ (q ^ 2)) ^ (q ^ 2) = 2 * z - x - y := by
    rw [sub_pow_natCard_pow, sub_pow_natCard_pow, mul_pow, h2q2, hyq2, hzq2]
  change (matrixB q ε).det = 2 * (z - y + x) * (z + y - x) * (-z + y + x)
  rw [matrixB_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [e01, e02, e11, e12, e21, e22]
  ring

/-- Over a degree-$3$ finite field extension $E / F$ with `(2 : F) ≠ 0`, `det (matrixB q ε) ≠ 0`
for every nonzero $\varepsilon \in E$. -/
theorem det_matrixB_ne_zero_of_two_ne_zero
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (h2 : (2 : F) ≠ 0) {ε : E} (hε : ε ≠ 0) :
    (matrixB (Nat.card F) ε).det ≠ 0 := by
  rw [det_matrixB_eq hdeg]
  have h2E : (2 : E) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr h2
  have hf1 : ε ^ (Nat.card F ^ 2) - ε ^ Nat.card F + ε ≠ 0 := by
    have hcoeff : (1 : F) ^ 3 + (-1) ^ 3 + 1 ^ 3 - 3 * 1 * (-1) * 1 ≠ 0 := by
      have hval : (1 : F) ^ 3 + (-1) ^ 3 + 1 ^ 3 - 3 * 1 * (-1) * 1 = 2 * 2 := by ring
      rw [hval]
      exact mul_ne_zero h2 h2
    have htr := (trinomialPoly_no_nonzero_roots_iff hdeg (1 : F) (-1) 1).mpr hcoeff
    simpa [trinomialPoly_map, eval_trinomialPoly, sub_eq_add_neg] using htr ε hε
  have hf3 : -ε ^ (Nat.card F ^ 2) + ε ^ Nat.card F + ε ≠ 0 := by
    have hpow : (ε ^ (Nat.card F ^ 2) - ε ^ Nat.card F + ε) ^ (Nat.card F ^ 1) ≠ 0 :=
      pow_ne_zero _ hf1
    rw [add_pow_natCard_pow, sub_pow_natCard_pow, pow_one, pow_natCard_sq_pow_natCard hdeg,
      ← pow_mul, ← pow_two] at hpow
    convert hpow using 1
    ring
  have hf2 : ε ^ (Nat.card F ^ 2) + ε ^ Nat.card F - ε ≠ 0 := by
    have hpow : (ε ^ (Nat.card F ^ 2) - ε ^ Nat.card F + ε) ^ (Nat.card F ^ 2) ≠ 0 :=
      pow_ne_zero _ hf1
    rw [add_pow_natCard_pow, sub_pow_natCard_pow, pow_natCard_sq_pow_natCard_sq hdeg,
      pow_natCard_pow_natCard_sq hdeg] at hpow
    convert hpow using 1
    ring
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2E hf1) hf2) hf3

/-- Over a degree-$3$ finite field extension $E / F$ of odd cardinality $q = |F|$,
`det (matrixB q ε) ≠ 0` for every nonzero $\varepsilon \in E$. -/
theorem det_matrixB_ne_zero
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (hodd : Odd (Nat.card F)) {ε : E} (hε : ε ≠ 0) :
    (matrixB (Nat.card F) ε).det ≠ 0 :=
  det_matrixB_ne_zero_of_two_ne_zero hdeg (two_ne_zero_of_odd_natCard F hodd) hε

end MatrixB

/-! ### 4. Three-Trinomial Factorization Criterion and Cyclic Specialization -/

section TrinomialFactorization

/-- Symmetric coefficient product $\alpha = a_1 a_2 a_3$. -/
def factorAlpha {R : Type*} [Semiring R] (a₁ a₂ a₃ : R) : R :=
  a₁ * a₂ * a₃

/-- Definitional unfolding of `factorAlpha`. -/
theorem factorAlpha_def {R : Type*} [Semiring R] (a₁ a₂ a₃ : R) :
    factorAlpha a₁ a₂ a₃ = a₁ * a₂ * a₃ :=
  rfl

/-- Symmetric coefficient sum $\beta = a_1 a_2 b_3 + a_1 b_2 a_3 + b_1 a_2 a_3$. -/
def factorBeta {R : Type*} [Semiring R] (a₁ b₁ a₂ b₂ a₃ b₃ : R) : R :=
  a₁ * a₂ * b₃ + a₁ * b₂ * a₃ + b₁ * a₂ * a₃

/-- Definitional unfolding of `factorBeta`. -/
theorem factorBeta_def {R : Type*} [Semiring R] (a₁ b₁ a₂ b₂ a₃ b₃ : R) :
    factorBeta a₁ b₁ a₂ b₂ a₃ b₃ = a₁ * a₂ * b₃ + a₁ * b₂ * a₃ + b₁ * a₂ * a₃ :=
  rfl

/-- Symmetric coefficient sum $\gamma = a_1 a_2 c_3 + a_1 c_2 a_3 + c_1 a_2 a_3$. -/
def factorGamma {R : Type*} [Semiring R] (a₁ c₁ a₂ c₂ a₃ c₃ : R) : R :=
  a₁ * a₂ * c₃ + a₁ * c₂ * a₃ + c₁ * a₂ * a₃

/-- Definitional unfolding of `factorGamma`. -/
theorem factorGamma_def {R : Type*} [Semiring R] (a₁ c₁ a₂ c₂ a₃ c₃ : R) :
    factorGamma a₁ c₁ a₂ c₂ a₃ c₃ = a₁ * a₂ * c₃ + a₁ * c₂ * a₃ + c₁ * a₂ * a₃ :=
  rfl

/-- Mixed trilinear coefficient sum
$\delta = a_1 b_2 c_3 + a_1 c_2 b_3 + b_1 a_2 c_3 + b_1 c_2 a_3 + c_1 a_2 b_3 + c_1 b_2 a_3$. -/
def factorDelta {R : Type*} [Semiring R] (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : R) : R :=
  a₁ * b₂ * c₃ + a₁ * c₂ * b₃ + b₁ * a₂ * c₃ + b₁ * c₂ * a₃ + c₁ * a₂ * b₃ + c₁ * b₂ * a₃

/-- Definitional unfolding of `factorDelta`. -/
theorem factorDelta_def {R : Type*} [Semiring R] (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : R) :
    factorDelta a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ =
      a₁ * b₂ * c₃ + a₁ * c₂ * b₃ + b₁ * a₂ * c₃ + b₁ * c₂ * a₃ + c₁ * a₂ * b₃ + c₁ * b₂ * a₃ :=
  rfl

/-- The three symmetric coefficient identities relating the triples $(a_i, b_i, c_i)$
($i = 1, 2, 3$) so that the product of three $q$-linearized trinomials is Frobenius-symmetric. -/
def HasSymmetricTrinomialCoeffs {R : Type*} [Semiring R]
    (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : R) : Prop :=
  (a₁ * a₂ * a₃ = b₁ * b₂ * b₃ ∧ a₁ * a₂ * a₃ = c₁ * c₂ * c₃) ∧
  (a₁ * a₂ * b₃ + a₁ * b₂ * a₃ + b₁ * a₂ * a₃ =
     b₁ * b₂ * c₃ + b₁ * c₂ * b₃ + c₁ * b₂ * b₃ ∧
   a₁ * a₂ * b₃ + a₁ * b₂ * a₃ + b₁ * a₂ * a₃ =
     a₁ * c₂ * c₃ + c₁ * c₂ * a₃ + c₁ * a₂ * c₃) ∧
  (a₁ * a₂ * c₃ + a₁ * c₂ * a₃ + c₁ * a₂ * a₃ =
     b₁ * c₂ * c₃ + c₁ * c₂ * b₃ + c₁ * b₂ * c₃ ∧
   a₁ * a₂ * c₃ + a₁ * c₂ * a₃ + c₁ * a₂ * a₃ =
     a₁ * b₂ * b₃ + b₁ * a₂ * b₃ + b₁ * b₂ * a₃)

/-- Equivalence unfolding of `HasSymmetricTrinomialCoeffs`. -/
@[simp, grind =]
theorem hasSymmetricTrinomialCoeffs_iff {R : Type*} [Semiring R]
    (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : R) :
    HasSymmetricTrinomialCoeffs a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ ↔
      (a₁ * a₂ * a₃ = b₁ * b₂ * b₃ ∧ a₁ * a₂ * a₃ = c₁ * c₂ * c₃) ∧
      (a₁ * a₂ * b₃ + a₁ * b₂ * a₃ + b₁ * a₂ * a₃ =
         b₁ * b₂ * c₃ + b₁ * c₂ * b₃ + c₁ * b₂ * b₃ ∧
       a₁ * a₂ * b₃ + a₁ * b₂ * a₃ + b₁ * a₂ * a₃ =
         a₁ * c₂ * c₃ + c₁ * c₂ * a₃ + c₁ * a₂ * c₃) ∧
      (a₁ * a₂ * c₃ + a₁ * c₂ * a₃ + c₁ * a₂ * a₃ =
         b₁ * c₂ * c₃ + c₁ * c₂ * b₃ + c₁ * b₂ * c₃ ∧
       a₁ * a₂ * c₃ + a₁ * c₂ * a₃ + c₁ * a₂ * a₃ =
         a₁ * b₂ * b₃ + b₁ * a₂ * b₃ + b₁ * b₂ * a₃) :=
  Iff.rfl

/-- The four-equation algebraic system matching the Dickson determinant coefficients of
`familyPoly q E₀ A B C D` to $(2\alpha, 2\beta, 2\gamma, 2\delta)$. -/
def SatisfiesFactorSystem {R : Type*} [CommRing R]
    (α β γ δ E₀ A B C D : R) : Prop :=
  -A ^ 2 * D + A * B * E₀ - B ^ 2 * C = 2 * α ∧
  A ^ 2 * C - A * B * D - 2 * A * C * D + 2 * A * E₀ ^ 2 +
    B ^ 2 * E₀ - 2 * B * C * E₀ + 2 * B * D ^ 2 = 2 * β ∧
  A ^ 2 * E₀ - A * B * C + 2 * A * C ^ 2 - 2 * A * D * E₀ +
    B ^ 2 * D - 2 * B * C * D + 2 * B * E₀ ^ 2 = 2 * γ ∧
  A ^ 3 + B ^ 3 + 4 * C ^ 3 - 12 * C * D * E₀ + 4 * D ^ 3 + 4 * E₀ ^ 3 = 2 * δ

/-- Equivalence unfolding of `SatisfiesFactorSystem`. -/
@[simp, grind =]
theorem satisfiesFactorSystem_iff {R : Type*} [CommRing R]
    (α β γ δ E₀ A B C D : R) :
    SatisfiesFactorSystem α β γ δ E₀ A B C D ↔
      -A ^ 2 * D + A * B * E₀ - B ^ 2 * C = 2 * α ∧
      A ^ 2 * C - A * B * D - 2 * A * C * D + 2 * A * E₀ ^ 2 +
        B ^ 2 * E₀ - 2 * B * C * E₀ + 2 * B * D ^ 2 = 2 * β ∧
      A ^ 2 * E₀ - A * B * C + 2 * A * C ^ 2 - 2 * A * D * E₀ +
        B ^ 2 * D - 2 * B * C * D + 2 * B * E₀ ^ 2 = 2 * γ ∧
      A ^ 3 + B ^ 3 + 4 * C ^ 3 - 12 * C * D * E₀ + 4 * D ^ 3 + 4 * E₀ ^ 3 = 2 * δ :=
  Iff.rfl

/-- Under `HasSymmetricTrinomialCoeffs` and `SatisfiesFactorSystem` (with $2\gamma$ in the second
equation and $2\beta$ in the third equation), the determinant of the Dickson matrix of
`familyDiffCoeffs` factors as $4 P_1(\varepsilon) P_2(\varepsilon) P_3(\varepsilon)$. -/
theorem det_dicksonMatrix_eq_four_mul_trinomial_prod
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ E₀ A B C D : F}
    (hsym : HasSymmetricTrinomialCoeffs a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃)
    (hsys : SatisfiesFactorSystem (factorAlpha a₁ a₂ a₃) (factorGamma a₁ c₁ a₂ c₂ a₃ c₃)
      (factorBeta a₁ b₁ a₂ b₂ a₃ b₃) (factorDelta a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃)
      E₀ A B C D) (ε : E) :
    let q := Nat.card F
    (FiniteField.dicksonMatrix q (familyDiffCoeffs q (algebraMap F E E₀) (algebraMap F E A)
      (algebraMap F E B) (algebraMap F E C) (algebraMap F E D) ε)).det =
      4 * ((trinomialPoly q a₁ b₁ c₁).map (algebraMap F E)).eval ε *
        ((trinomialPoly q a₂ b₂ c₂).map (algebraMap F E)).eval ε *
        ((trinomialPoly q a₃ b₃ c₃).map (algebraMap F E)).eval ε := by
  intro q
  rcases hsym with ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩
  rcases hsys with ⟨heq1, heq2, heq3, heq4⟩
  have h1 : -2 * A ^ 2 * D + 2 * A * B * E₀ - 2 * B ^ 2 * C = 4 * factorAlpha a₁ a₂ a₃ := by
    linear_combination 2 * heq1
  have h2 : 2 * A ^ 2 * C - 2 * A * B * D - 4 * A * C * D + 4 * A * E₀ ^ 2 +
      2 * B ^ 2 * E₀ - 4 * B * C * E₀ + 4 * B * D ^ 2 =
      4 * factorGamma a₁ c₁ a₂ c₂ a₃ c₃ := by
    linear_combination 2 * heq2
  have h3 : 2 * A ^ 2 * E₀ - 2 * A * B * C + 4 * A * C ^ 2 - 4 * A * D * E₀ +
      2 * B ^ 2 * D - 4 * B * C * D + 4 * B * E₀ ^ 2 =
      4 * factorBeta a₁ b₁ a₂ b₂ a₃ b₃ := by
    linear_combination 2 * heq3
  have h4 : 2 * A ^ 3 + 2 * B ^ 3 + 8 * C ^ 3 - 24 * C * D * E₀ + 8 * D ^ 3 + 8 * E₀ ^ 3 =
      4 * factorDelta a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ := by
    linear_combination 2 * heq4
  rw [det_dicksonMatrix_familyDiffCoeffs_eq hdeg, h1, h2, h3, h4]
  simp only [trinomialPoly_map, eval_trinomialPoly, map_mul, map_ofNat]
  have ha1' : algebraMap F E (b₁ * b₂ * b₃) = algebraMap F E (a₁ * a₂ * a₃) := by rw [← ha1]
  have ha2' : algebraMap F E (c₁ * c₂ * c₃) = algebraMap F E (a₁ * a₂ * a₃) := by rw [← ha2]
  have hb1' : algebraMap F E (b₁ * b₂ * c₃ + b₁ * c₂ * b₃ + c₁ * b₂ * b₃) =
      algebraMap F E (a₁ * a₂ * b₃ + a₁ * b₂ * a₃ + b₁ * a₂ * a₃) := by rw [← hb1]
  have hb2' : algebraMap F E (a₁ * c₂ * c₃ + c₁ * c₂ * a₃ + c₁ * a₂ * c₃) =
      algebraMap F E (a₁ * a₂ * b₃ + a₁ * b₂ * a₃ + b₁ * a₂ * a₃) := by rw [← hb2]
  have hc1' : algebraMap F E (b₁ * c₂ * c₃ + c₁ * c₂ * b₃ + c₁ * b₂ * c₃) =
      algebraMap F E (a₁ * a₂ * c₃ + a₁ * c₂ * a₃ + c₁ * a₂ * a₃) := by rw [← hc1]
  have hc2' : algebraMap F E (a₁ * b₂ * b₃ + b₁ * a₂ * b₃ + b₁ * b₂ * a₃) =
      algebraMap F E (a₁ * a₂ * c₃ + a₁ * c₂ * a₃ + c₁ * a₂ * a₃) := by rw [← hc2]
  simp only [map_mul, map_add] at ha1' ha2' hb1' hb2' hc1' hc2'
  have hexp3q : ε ^ (3 * q) = (ε ^ q) ^ 3 := by rw [mul_comm 3 q, pow_mul]
  have hexp3q2 : ε ^ (3 * q ^ 2) = (ε ^ (q ^ 2)) ^ 3 := by rw [mul_comm 3 (q ^ 2), pow_mul]
  have hexp2q : ε ^ (2 + q) = ε ^ 2 * ε ^ q := by rw [pow_add]
  have hexp12q2 : ε ^ (1 + 2 * q ^ 2) = ε * (ε ^ (q ^ 2)) ^ 2 := by
    rw [pow_add, pow_one, mul_comm 2 (q ^ 2), pow_mul]
  have hexp2qq2 : ε ^ (2 * q + q ^ 2) = (ε ^ q) ^ 2 * ε ^ (q ^ 2) := by
    rw [pow_add, mul_comm 2 q, pow_mul]
  have hexp2q2 : ε ^ (2 + q ^ 2) = ε ^ 2 * ε ^ (q ^ 2) := by rw [pow_add]
  have hexp12q : ε ^ (1 + 2 * q) = ε * (ε ^ q) ^ 2 := by
    rw [pow_add, pow_one, mul_comm 2 q, pow_mul]
  have hexpqq2 : ε ^ (q + 2 * q ^ 2) = ε ^ q * (ε ^ (q ^ 2)) ^ 2 := by
    rw [pow_add, mul_comm 2 (q ^ 2), pow_mul]
  have hexp1qq2 : ε ^ (1 + q + q ^ 2) = ε * ε ^ q * ε ^ (q ^ 2) := by
    rw [pow_add, pow_add, pow_one]
  rw [hexp3q, hexp3q2, hexp2q, hexp12q2, hexp2qq2, hexp2q2, hexp12q, hexpqq2, hexp1qq2]
  simp only [factorAlpha, factorBeta, factorGamma, factorDelta, map_mul, map_add]
  linear_combination
    -4 * ((ε ^ q) ^ 3 * ha1' + ε ^ 3 * ha2' +
      (ε * (ε ^ q) ^ 2) * hb1' + (ε ^ 2 * ε ^ (q ^ 2)) * hb2' +
      (ε ^ 2 * ε ^ q) * hc1' + ((ε ^ q) ^ 2 * ε ^ (q ^ 2)) * hc2')

/-- **Three-trinomial factorization criterion**: over a degree-$3$ finite field extension $E / F$
of odd cardinality $q = |F|$, if three $q$-linearized trinomials
$P_i(X) = a_i X^{q^2} + b_i X^q + c_i X \in F[X]$ ($i = 1, 2, 3$) have no nonzero roots in $E$,
satisfy `HasSymmetricTrinomialCoeffs`, and $(E_0, A, B, C, D) \in F^5$ solves
`SatisfiesFactorSystem` (with $2\gamma$ in the second equation and $2\beta$ in the third), then
`familyPoly q E₀ A B C D` is planar over $E$. -/
theorem prod_polis
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (hodd : Odd (Nat.card F))
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ E₀ A B C D : F}
    (hP1 : ∀ ε : E, ε ≠ 0 →
      ((trinomialPoly (Nat.card F) a₁ b₁ c₁).map (algebraMap F E)).eval ε ≠ 0)
    (hP2 : ∀ ε : E, ε ≠ 0 →
      ((trinomialPoly (Nat.card F) a₂ b₂ c₂).map (algebraMap F E)).eval ε ≠ 0)
    (hP3 : ∀ ε : E, ε ≠ 0 →
      ((trinomialPoly (Nat.card F) a₃ b₃ c₃).map (algebraMap F E)).eval ε ≠ 0)
    (hsym : HasSymmetricTrinomialCoeffs a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃)
    (hsys : SatisfiesFactorSystem (factorAlpha a₁ a₂ a₃) (factorGamma a₁ c₁ a₂ c₂ a₃ c₃)
      (factorBeta a₁ b₁ a₂ b₂ a₃ b₃) (factorDelta a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃)
      E₀ A B C D) :
    ((familyPoly (Nat.card F) E₀ A B C D).map (algebraMap F E)).IsPlanar := by
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_odd_natCard F hodd
  have h2E : (2 : E) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr h2F
  have h4E : (4 : E) ≠ 0 := four_ne_zero_of_two_ne_zero h2E
  have hdiff : ∀ ε : E, ε ≠ 0 →
      ((familyPoly (Nat.card F) E₀ A B C D).map (algebraMap F E)).comp (X + Polynomial.C ε) -
          (familyPoly (Nat.card F) E₀ A B C D).map (algebraMap F E) -
          Polynomial.C (((familyPoly (Nat.card F) E₀ A B C D).map (algebraMap F E)).eval ε) =
        qLinearizedFin (Nat.card F)
          (familyDiffCoeffs (Nat.card F) (algebraMap F E E₀) (algebraMap F E A)
            (algebraMap F E B) (algebraMap F E C) (algebraMap F E D) ε) :=
    fun ε _ ↦ (diffPoly_def _ ε).symm.trans (diffPoly_familyPoly_eq E₀ A B C D ε)
  rw [PaperLib.FiniteField.isPlanar_iff_det_dicksonMatrix_ne_zero_of_diff_eq hdeg hdiff]
  intro ε hε
  rw [det_dicksonMatrix_eq_four_mul_trinomial_prod hdeg hsym hsys ε]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4E (hP1 ε hε)) (hP2 ε hε)) (hP3 ε hε)

/-- Cyclic product parameter $\alpha = a b c$. -/
def cyclicAlpha {R : Type*} [Semiring R] (a b c : R) : R :=
  a * b * c

/-- Cyclic quadratic parameter $\beta = a^2 b + a c^2 + b^2 c$. -/
def cyclicBeta {R : Type*} [Semiring R] (a b c : R) : R :=
  a ^ 2 * b + a * c ^ 2 + b ^ 2 * c

/-- Cyclic quadratic parameter $\gamma = a^2 c + a b^2 + b c^2$. -/
def cyclicGamma {R : Type*} [Semiring R] (a b c : R) : R :=
  a ^ 2 * c + a * b ^ 2 + b * c ^ 2

/-- Cyclic cubic parameter $\delta = a^3 + b^3 + c^3 + 3 a b c$. -/
def cyclicDelta {R : Type*} [Semiring R] (a b c : R) : R :=
  a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c

/-- **Cyclic one-trinomial specialization**: over a degree-$3$ finite field extension $E / F$ of
odd cardinality $q = |F|$, if $a X^{q^2} + b X^q + c X \in F[X]$ has no nonzero roots in $E$ and
$(E_0, A, B, C, D) \in F^5$ solves `SatisfiesFactorSystem` for
`(cyclicAlpha a b c, cyclicGamma a b c, cyclicBeta a b c, cyclicDelta a b c)`, then
`familyPoly q E₀ A B C D` is planar over $E$. -/
theorem cor1poli
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (hodd : Odd (Nat.card F))
    {a b c E₀ A B C D : F}
    (hP : ∀ ε : E, ε ≠ 0 →
      ((trinomialPoly (Nat.card F) a b c).map (algebraMap F E)).eval ε ≠ 0)
    (hsys : SatisfiesFactorSystem (cyclicAlpha a b c) (cyclicGamma a b c)
      (cyclicBeta a b c) (cyclicDelta a b c) E₀ A B C D) :
    ((familyPoly (Nat.card F) E₀ A B C D).map (algebraMap F E)).IsPlanar := by
  have hdisc : a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ≠ 0 :=
    (trinomialPoly_no_nonzero_roots_iff hdeg a b c).mp hP
  have hP2 : ∀ ε : E, ε ≠ 0 →
      ((trinomialPoly (Nat.card F) b c a).map (algebraMap F E)).eval ε ≠ 0 := by
    rw [trinomialPoly_no_nonzero_roots_iff hdeg]
    convert hdisc using 1
    ring
  have hP3 : ∀ ε : E, ε ≠ 0 →
      ((trinomialPoly (Nat.card F) c a b).map (algebraMap F E)).eval ε ≠ 0 := by
    rw [trinomialPoly_no_nonzero_roots_iff hdeg]
    convert hdisc using 1
    ring
  have hsym : HasSymmetricTrinomialCoeffs a b c b c a c a b := by
    rw [hasSymmetricTrinomialCoeffs_iff]
    refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
  have ha : factorAlpha a b c = cyclicAlpha a b c := rfl
  have hb : factorBeta a b b c c a = cyclicBeta a b c := by
    simp only [factorBeta, cyclicBeta]
    ring
  have hc : factorGamma a c b a c b = cyclicGamma a b c := by
    simp only [factorGamma, cyclicGamma]
    ring
  have hd : factorDelta a b c b c a c a b = cyclicDelta a b c := by
    simp only [factorDelta, cyclicDelta]
    ring
  have hsys' : SatisfiesFactorSystem (factorAlpha a b c) (factorGamma a c b a c b)
      (factorBeta a b b c c a) (factorDelta a b c b c a c a b) E₀ A B C D := by
    rwa [ha, hb, hc, hd]
  exact prod_polis hdeg hodd hP hP2 hP3 hsym hsys'

/-- Counterexample over `ZMod 5` showing that `cyclicBeta` and `cyclicGamma` are distinct in
general: for $(a, b, c) = (1, 2, 0)$, the tuple $(E_0, A, B, C, D) = (2, 0, 2, 0, 3)$ satisfies
`SatisfiesFactorSystem` with $(\alpha, \beta, \gamma, \delta)$ in unswapped order, and therefore
fails `SatisfiesFactorSystem` with $(\alpha, \gamma, \beta, \delta)$. -/
theorem cyclic_beta_ne_gamma_zmod_five :
    SatisfiesFactorSystem (cyclicAlpha (1 : ZMod 5) 2 0) (cyclicBeta (1 : ZMod 5) 2 0)
      (cyclicGamma (1 : ZMod 5) 2 0) (cyclicDelta (1 : ZMod 5) 2 0) 2 0 2 0 3 ∧
    ¬ SatisfiesFactorSystem (cyclicAlpha (1 : ZMod 5) 2 0) (cyclicGamma (1 : ZMod 5) 2 0)
      (cyclicBeta (1 : ZMod 5) 2 0) (cyclicDelta (1 : ZMod 5) 2 0) 2 0 2 0 3 := by
  rw [satisfiesFactorSystem_iff, satisfiesFactorSystem_iff]
  simp only [cyclicAlpha, cyclicBeta, cyclicGamma, cyclicDelta]
  decide

end TrinomialFactorization

end Papers.arxiv_2605_26263
