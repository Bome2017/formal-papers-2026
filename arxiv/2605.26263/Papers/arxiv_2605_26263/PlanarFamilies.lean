module

public import Papers.arxiv_2605_26263.FactorizationCriteria

/-!
# Explicit Families of Planar Trinomials, Quadrinomials, and Pentanomials over $\mathbb{F}_{q^3}$

This module formalizes Section 3 (Theorems 3.1–3.4) of João Paulo Guardieiro, Adler Marques,
Luciane Quoos, and Guilherme Tizziotti, *"On planar functions over $\mathbb{F}_{q^3}$"*
(`arXiv:2605.26263`), together with concrete intended-domain planarity witnesses over
`GaloisField 3 3` and the counterexample in `ZMod 7` noted in `README.md#formalization-notes`:

1. **Planar trinomial family (`isPlanar_trinomial_family`)**: for odd $q$ and $C, D, E_0 \in
   \mathbb{F}_q$ with $C^3 + D^3 + E_0^3 - 3 C D E_0 = 2^{-1}$, the trinomial
   $E_0 X^2 + C X^{2 q} + D X^{2 q^2}$ is planar over $\mathbb{F}_{q^3}$.
2. **Planar quadrinomial (`isPlanar_quadrinomial_family`)**: for every odd prime power $q$, the
   quadrinomial $-X^2 + 2 X^{q^2 + 1} + X^{2 q} - X^{2 q^2}$ is planar over $\mathbb{F}_{q^3}$
   (proved unconditionally for all odd $q$, alongside `isPlanar_quadrinomial_family_of_cube_root`
   formalizing the rescaling construction when $4$ has a cube root in $\mathbb{F}_q$ and
   `no_cube_root_four_zmod_seven` showing that $B^3 = 4$ has no solution in $\mathbb{F}_7$).
3. **Two-parameter planar pentanomial family (`isPlanar_two_param_family_iff`)**: for odd $q$ and
   $D, E_0 \in \mathbb{F}_q$, the polynomial
   $E_0 X^2 + 2(E_0 - D) X^{q + 1} + 2 D X^{q^2 + 1} + (E_0 - D) X^{2 q} + D X^{2 q^2}$ is planar
   over $\mathbb{F}_{q^3}$ if and only if $E_0 (3 D^2 - 3 D E_0 + E_0^2) \neq 0$.
4. **Two explicit planar pentanomials (`isPlanar_first_pentanomial`,
   `isPlanar_second_pentanomial`)**: for odd $q$, both
   $f_{1, -1, -1, 1, 1}(X) = X^2 - X^{q + 1} - X^{q^2 + 1} + X^{2 q} + X^{2 q^2}$ and
   $f_{1, 1, 1, 1/2, 1/2}(X) = X^2 + X^{q + 1} + X^{q^2 + 1} + \frac{1}{2} X^{2 q} +
   \frac{1}{2} X^{2 q^2}$ are planar over $\mathbb{F}_{q^3}$.

## Main declarations

* `Papers.arxiv_2605_26263.isPlanar_trinomial_family`: planarity of
  $E_0 X^2 + C X^{2 q} + D X^{2 q^2}$ when $C^3 + D^3 + E_0^3 - 3 C D E_0 = 2^{-1}$.
* `Papers.arxiv_2605_26263.isPlanar_quadrinomial_family`,
  `Papers.arxiv_2605_26263.isPlanar_quadrinomial_family_of_cube_root`,
  `Papers.arxiv_2605_26263.no_cube_root_four_zmod_seven`: unconditional planarity of
  $-X^2 + 2 X^{q^2 + 1} + X^{2 q} - X^{2 q^2}$ for all odd $q$, conditional cube-root
  construction, and nonexistence of a cube root of $4$ in `ZMod 7`.
* `Papers.arxiv_2605_26263.twoParamOmega`,
  `Papers.arxiv_2605_26263.isPlanar_two_param_family_iff`: exact characterization of planarity
  for the two-parameter pentanomial family.
* `Papers.arxiv_2605_26263.isPlanar_first_pentanomial`,
  `Papers.arxiv_2605_26263.isPlanar_second_pentanomial`: planarity of $f_{1, -1, -1, 1, 1}$
  and $f_{1, 1, 1, 1/2, 1/2}$ over $\mathbb{F}_{q^3}$.

## Source correspondence

* `arXiv:2605.26263`
  (`Families_of_planar_functions_over_Fq3_V12.tex`):
  * Section 3, Theorem `\label{samefactor}` (lines 520–541):
    `Papers.arxiv_2605_26263.isPlanar_trinomial_family`.
  * Section 3, Theorem `\label{teo1}` (lines 546–586):
    `Papers.arxiv_2605_26263.isPlanar_quadrinomial_family`,
    `Papers.arxiv_2605_26263.isPlanar_quadrinomial_family_of_cube_root`,
    `Papers.arxiv_2605_26263.no_cube_root_four_zmod_seven`.
  * Section 3, Theorem `\label{2parametros}` (lines 628–644):
    `Papers.arxiv_2605_26263.twoParamOmega`,
    `Papers.arxiv_2605_26263.isPlanar_two_param_family_iff`.
  * Section 3, Theorem `\label{teo: two pent}` (lines 648–661):
    `Papers.arxiv_2605_26263.isPlanar_first_pentanomial`,
    `Papers.arxiv_2605_26263.isPlanar_second_pentanomial`.

## Formalization Notes

See `README.md#formalization-notes` for a note on the cube-root step in the proof of
Theorem 3.2, illustrated by `no_cube_root_four_zmod_seven`.
-/

@[expose] public section

namespace Papers.arxiv_2605_26263

open Polynomial
open PaperLib.Polynomial (qLinearizedFin)

/-! ### 1. Odd-Characteristic Arithmetic Helper -/

section Helpers

private lemma two_ne_zero_of_odd {F : Type*} [Field F] [Finite F]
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

end Helpers

/-! ### 2. Planar Trinomial Family (`samefactor`) -/

section TrinomialFamily

/-- **Planar trinomial family**: over a degree-$3$ finite field extension $E / F$ of odd
cardinality $q = |F|$, if $C, D, E_0 \in F$ satisfy $C^3 + D^3 + E_0^3 - 3 C D E_0 = 2^{-1}$, then
$f_{E_0, 0, 0, C, D}(X) = E_0 X^2 + C X^{2 q} + D X^{2 q^2}$ is planar over $E$. -/
theorem isPlanar_trinomial_family
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (hodd : Odd (Nat.card F)) {C D E₀ : F}
    (hcond : C ^ 3 + D ^ 3 + E₀ ^ 3 - 3 * C * D * E₀ = (2 : F)⁻¹) :
    ((familyPoly (Nat.card F) E₀ 0 0 C D).map (algebraMap F E)).IsPlanar := by
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_odd hodd
  have hP1 : ∀ ε : E, ε ≠ 0 →
      ((trinomialPoly (Nat.card F) (1 : F) 0 0).map (algebraMap F E)).eval ε ≠ 0 := by
    rw [trinomialPoly_no_nonzero_roots_iff hdeg]
    norm_num
  have hP2 : ∀ ε : E, ε ≠ 0 →
      ((trinomialPoly (Nat.card F) (0 : F) 1 0).map (algebraMap F E)).eval ε ≠ 0 := by
    rw [trinomialPoly_no_nonzero_roots_iff hdeg]
    norm_num
  have hP3 : ∀ ε : E, ε ≠ 0 →
      ((trinomialPoly (Nat.card F) (0 : F) 0 1).map (algebraMap F E)).eval ε ≠ 0 := by
    rw [trinomialPoly_no_nonzero_roots_iff hdeg]
    norm_num
  have hsym : HasSymmetricTrinomialCoeffs (1 : F) 0 0 0 1 0 0 0 1 := by
    rw [hasSymmetricTrinomialCoeffs_iff]
    refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
  have hsys : SatisfiesFactorSystem (factorAlpha (1 : F) 0 0)
      (factorGamma (1 : F) 0 0 0 0 1) (factorBeta (1 : F) 0 0 1 0 0)
      (factorDelta (1 : F) 0 0 0 1 0 0 0 1) E₀ 0 0 C D := by
    rw [satisfiesFactorSystem_iff, factorAlpha_def, factorBeta_def, factorGamma_def,
      factorDelta_def]
    refine ⟨by ring, by ring, by ring, ?_⟩
    have h4 : (0 : F) ^ 3 + 0 ^ 3 + 4 * C ^ 3 - 12 * C * D * E₀ + 4 * D ^ 3 + 4 * E₀ ^ 3 =
        4 * (C ^ 3 + D ^ 3 + E₀ ^ 3 - 3 * C * D * E₀) := by ring
    rw [h4, hcond]
    have hmul : (4 : F) * (2 : F)⁻¹ = 2 * 1 := by
      calc (4 : F) * (2 : F)⁻¹ = 2 * (2 * (2 : F)⁻¹) := by ring
        _ = 2 * 1 := by rw [mul_inv_cancel₀ h2F]
    simpa only [mul_zero, zero_add, add_zero, one_mul, mul_one] using hmul
  exact prod_polis hdeg hodd hP1 hP2 hP3 hsym hsys

end TrinomialFamily

/-! ### 3. Planar Quadrinomial (`teo1`) and Cube-Root Note -/

section QuadrinomialFamily

/-- **Planar quadrinomial**: over a degree-$3$ finite field extension $E / F$ of odd cardinality
$q = |F|$, the quadrinomial
$f_{-1, 0, 2, 1, -1}(X) = -X^2 + 2 X^{q^2 + 1} + X^{2 q} - X^{2 q^2}$ is planar over $E$. -/
theorem isPlanar_quadrinomial_family
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (hodd : Odd (Nat.card F)) :
    ((familyPoly (Nat.card F) (-1) 0 2 1 (-1)).map (algebraMap F E)).IsPlanar := by
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_odd hodd
  have h2E : (2 : E) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr h2F
  have h4E : (4 : E) ≠ 0 := by
    have h4 : (4 : E) = 2 * 2 := by norm_num
    rw [h4]
    exact mul_ne_zero h2E h2E
  rw [prop_condition hdeg (-1) 0 2 1]
  intro ε hε
  let q := Nat.card F
  have hdetB := det_matrixB_ne_zero hdeg hodd hε
  rw [det_matrixB_eq hdeg] at hdetB
  have hexp12q2 : ε ^ (1 + 2 * q ^ 2) = ε * (ε ^ (q ^ 2)) ^ 2 := by
    rw [pow_add, pow_one, mul_comm 2 (q ^ 2), pow_mul]
  have hexp2qq2 : ε ^ (2 * q + q ^ 2) = (ε ^ q) ^ 2 * ε ^ (q ^ 2) := by
    rw [pow_add, mul_comm 2 q, pow_mul]
  have hexp12q : ε ^ (1 + 2 * q) = ε * (ε ^ q) ^ 2 := by
    rw [pow_add, pow_one, mul_comm 2 q, pow_mul]
  have hexpqq2 : ε ^ (q + 2 * q ^ 2) = ε ^ q * (ε ^ (q ^ 2)) ^ 2 := by
    rw [pow_add, mul_comm 2 (q ^ 2), pow_mul]
  have hexp1qq2 : ε ^ (1 + q + q ^ 2) = ε * ε ^ q * ε ^ (q ^ 2) := by
    rw [pow_add, pow_add, pow_one]
  have hfac :
      algebraMap F E (-2 * (0 : F) ^ 2 * (-1) + 2 * 0 * 2 * (-1) - 2 * 2 ^ 2 * 1) *
        (ε ^ 3 + ε ^ (3 * q) + ε ^ (3 * q ^ 2)) +
      algebraMap F E (2 * (0 : F) ^ 2 * 1 - 2 * 0 * 2 * (-1) - 4 * 0 * 1 * (-1) +
        4 * 0 * (-1) ^ 2 + 2 * 2 ^ 2 * (-1) - 4 * 2 * 1 * (-1) + 4 * 2 * (-1) ^ 2) *
        (ε ^ (2 + q) + ε ^ (1 + 2 * q ^ 2) + ε ^ (2 * q + q ^ 2)) +
      algebraMap F E (2 * (0 : F) ^ 2 * (-1) - 2 * 0 * 2 * 1 + 4 * 0 * 1 ^ 2 -
        4 * 0 * (-1) * (-1) + 2 * 2 ^ 2 * (-1) - 4 * 2 * 1 * (-1) + 4 * 2 * (-1) ^ 2) *
        (ε ^ (2 + q ^ 2) + ε ^ (1 + 2 * q) + ε ^ (q + 2 * q ^ 2)) +
      algebraMap F E (2 * (0 : F) ^ 3 + 2 * 2 ^ 3 + 8 * 1 ^ 3 - 24 * 1 * (-1) * (-1) +
        8 * (-1) ^ 3 + 8 * (-1) ^ 3) * ε ^ (1 + q + q ^ 2) =
      4 * (2 * (ε ^ (q ^ 2) - ε ^ q + ε) * (ε ^ (q ^ 2) + ε ^ q - ε) *
        (-ε ^ (q ^ 2) + ε ^ q + ε)) := by
    have c1 : (-2 * (0 : F) ^ 2 * (-1) + 2 * 0 * 2 * (-1) - 2 * 2 ^ 2 * 1 : F) = -8 := by norm_num
    have c2 : (2 * (0 : F) ^ 2 * 1 - 2 * 0 * 2 * (-1) - 4 * 0 * 1 * (-1) +
        4 * 0 * (-1) ^ 2 + 2 * 2 ^ 2 * (-1) - 4 * 2 * 1 * (-1) + 4 * 2 * (-1) ^ 2 : F) = 8 := by
      norm_num
    have c3 : (2 * (0 : F) ^ 2 * (-1) - 2 * 0 * 2 * 1 + 4 * 0 * 1 ^ 2 -
        4 * 0 * (-1) * (-1) + 2 * 2 ^ 2 * (-1) - 4 * 2 * 1 * (-1) + 4 * 2 * (-1) ^ 2 : F) = 8 := by
      norm_num
    have c4 : (2 * (0 : F) ^ 3 + 2 * 2 ^ 3 + 8 * 1 ^ 3 - 24 * 1 * (-1) * (-1) +
        8 * (-1) ^ 3 + 8 * (-1) ^ 3 : F) = -16 := by norm_num
    rw [c1, c2, c3, c4]
    simp only [map_neg, map_ofNat]
    rw [show ε ^ (3 * q) = (ε ^ q) ^ 3 by rw [mul_comm 3 q, pow_mul],
      show ε ^ (3 * q ^ 2) = (ε ^ (q ^ 2)) ^ 3 by rw [mul_comm 3 (q ^ 2), pow_mul],
      show ε ^ (2 + q) = ε ^ 2 * ε ^ q by rw [pow_add],
      show ε ^ (2 + q ^ 2) = ε ^ 2 * ε ^ (q ^ 2) by rw [pow_add],
      hexp12q2, hexp2qq2, hexp12q, hexpqq2, hexp1qq2]
    ring
  rw [hfac]
  exact mul_ne_zero h4E hdetB

/-- Conditional cube-root construction for `isPlanar_quadrinomial_family`: when $4$ admits a cube
root $B \in F$ ($B^3 = 4$), applying `prod_polis` to $(1, -1, 1)$, $(1, 1, -1)$, $(-1, 1, 1)$
yields the planar polynomial $f_{-B / 2, 0, B, 2 / B^2, -B / 2}$, and rescaling by the unit
$B^2 / 2 \in F^\times$ produces $f_{-1, 0, 2, 1, -1}$. -/
theorem isPlanar_quadrinomial_family_of_cube_root
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (hodd : Odd (Nat.card F))
    {B : F} (hB3 : B ^ 3 = 4) :
    ((familyPoly (Nat.card F) (-1) 0 2 1 (-1)).map (algebraMap F E)).IsPlanar := by
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_odd hodd
  have h4F : (4 : F) ≠ 0 := by
    have h4 : (4 : F) = 2 * 2 := by norm_num
    rw [h4]
    exact mul_ne_zero h2F h2F
  have hB0 : B ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 3 ≠ 0)] at hB3
    exact h4F hB3.symm
  have hP1 : ∀ ε : E, ε ≠ 0 →
      ((trinomialPoly (Nat.card F) (1 : F) (-1) 1).map (algebraMap F E)).eval ε ≠ 0 := by
    rw [trinomialPoly_no_nonzero_roots_iff hdeg]
    have hval : (1 : F) ^ 3 + (-1) ^ 3 + 1 ^ 3 - 3 * 1 * (-1) * 1 = 4 := by ring
    rw [hval]
    exact h4F
  have hP2 : ∀ ε : E, ε ≠ 0 →
      ((trinomialPoly (Nat.card F) (1 : F) 1 (-1)).map (algebraMap F E)).eval ε ≠ 0 := by
    rw [trinomialPoly_no_nonzero_roots_iff hdeg]
    have hval : (1 : F) ^ 3 + 1 ^ 3 + (-1) ^ 3 - 3 * 1 * 1 * (-1) = 4 := by ring
    rw [hval]
    exact h4F
  have hP3 : ∀ ε : E, ε ≠ 0 →
      ((trinomialPoly (Nat.card F) (-1 : F) 1 1).map (algebraMap F E)).eval ε ≠ 0 := by
    rw [trinomialPoly_no_nonzero_roots_iff hdeg]
    have hval : (-1 : F) ^ 3 + 1 ^ 3 + 1 ^ 3 - 3 * (-1) * 1 * 1 = 4 := by ring
    rw [hval]
    exact h4F
  have hsym : HasSymmetricTrinomialCoeffs (1 : F) (-1) 1 1 1 (-1) (-1) 1 1 := by
    rw [hasSymmetricTrinomialCoeffs_iff]
    refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
  have ha : factorAlpha (1 : F) 1 (-1) = -1 := by
    rw [factorAlpha_def]
    ring
  have hb : factorBeta (1 : F) (-1) 1 1 (-1) 1 = 1 := by
    rw [factorBeta_def]
    ring
  have hc : factorGamma (1 : F) 1 1 (-1) (-1) 1 = 1 := by
    rw [factorGamma_def]
    ring
  have hd : factorDelta (1 : F) (-1) 1 1 1 (-1) (-1) 1 1 = -2 := by
    rw [factorDelta_def]
    ring
  have hsys : SatisfiesFactorSystem (factorAlpha (1 : F) 1 (-1))
      (factorGamma (1 : F) 1 1 (-1) (-1) 1) (factorBeta (1 : F) (-1) 1 1 (-1) 1)
      (factorDelta (1 : F) (-1) 1 1 1 (-1) (-1) 1 1)
      (-B / 2) 0 B (2 / B ^ 2) (-B / 2) := by
    rw [ha, hb, hc, hd, satisfiesFactorSystem_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [hB0, h2F]
      ring
    · field_simp [hB0, h2F]
      ring
    · field_simp [hB0, h2F]
      ring
    · field_simp [hB0, h2F]
      rw [show B ^ 6 = (B ^ 3) ^ 2 by ring, show B ^ 9 = (B ^ 3) ^ 3 by ring, hB3]
      ring
  have hbase :
      ((familyPoly (Nat.card F) (-B / 2) 0 B (2 / B ^ 2) (-B / 2)).map (algebraMap F E)).IsPlanar :=
    prod_polis hdeg hodd hP1 hP2 hP3 hsym hsys
  have hunit : IsUnit (algebraMap F E (B ^ 2 / 2)) :=
    (IsUnit.mk0 (B ^ 2 / 2) (div_ne_zero (pow_ne_zero 2 hB0) h2F)).map (algebraMap F E)
  have hscaled := hbase.C_mul_of_isUnit hunit
  have heq : Polynomial.C (algebraMap F E (B ^ 2 / 2)) *
      (familyPoly (Nat.card F) (-B / 2) 0 B (2 / B ^ 2) (-B / 2)).map (algebraMap F E) =
      (familyPoly (Nat.card F) (-1) 0 2 1 (-1)).map (algebraMap F E) := by
    rw [← Polynomial.map_C, ← Polynomial.map_mul]
    congr 1
    simp only [familyPoly_def, mul_add, ← mul_assoc, ← Polynomial.C_mul]
    have e1 : B ^ 2 / 2 * (-B / 2) = -1 := by
      field_simp [h2F]
      linear_combination -hB3
    have e2 : B ^ 2 / 2 * (0 : F) = 0 := by ring
    have e3 : B ^ 2 / 2 * B = 2 := by
      field_simp [h2F]
      linear_combination hB3
    have e4 : B ^ 2 / 2 * (2 / B ^ 2) = 1 := by
      field_simp [hB0, h2F]
    rw [e1, e2, e3, e4]
  rwa [heq] at hscaled

/-- Counterexample showing that $B^3 = 4$ has no solution in $\mathbb{F}_7$ (and more generally
when $q \equiv 1 \pmod 3$). -/
theorem no_cube_root_four_zmod_seven (B : ZMod 7) : B ^ 3 ≠ 4 := by
  fin_cases B <;> decide

end QuadrinomialFamily

/-! ### 4. Two-Parameter Planar Pentanomial Family (`2parametros`) -/

section TwoParameterFamily

/-- The quadratic discriminant factor $\omega(D, E_0) = 3 D^2 - 3 D E_0 + E_0^2$. -/
def twoParamOmega {R : Type*} [Ring R] (D E₀ : R) : R :=
  3 * D ^ 2 - 3 * D * E₀ + E₀ ^ 2

/-- Definitional unfolding of `twoParamOmega`. -/
theorem twoParamOmega_def {R : Type*} [Ring R] (D E₀ : R) :
    twoParamOmega D E₀ = 3 * D ^ 2 - 3 * D * E₀ + E₀ ^ 2 :=
  rfl

/-- **Two-parameter planar pentanomial family**: over a degree-$3$ finite field extension $E / F$
of odd cardinality $q = |F|$, for any $D, E_0 \in F$, the pentanomial
$E_0 X^2 + 2(E_0 - D) X^{q + 1} + 2 D X^{q^2 + 1} + (E_0 - D) X^{2 q} + D X^{2 q^2}$ is planar
over $E$ if and only if $E_0 (3 D^2 - 3 D E_0 + E_0^2) \neq 0$. -/
theorem isPlanar_two_param_family_iff
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (hodd : Odd (Nat.card F)) (D E₀ : F) :
    ((familyPoly (Nat.card F) E₀ (2 * (E₀ - D)) (2 * D) (E₀ - D) D).map
      (algebraMap F E)).IsPlanar ↔ E₀ * twoParamOmega D E₀ ≠ 0 := by
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_odd hodd
  have h4F : (4 : F) ≠ 0 := by
    have h4 : (4 : F) = 2 * 2 := by norm_num
    rw [h4]
    exact mul_ne_zero h2F h2F
  constructor
  · intro hplan hzero
    rw [prop_condition hdeg] at hplan
    have h1 := hplan 1 one_ne_zero
    simp only [one_pow, mul_one] at h1
    have h3 : (1 + 1 + 1 : E) = algebraMap F E 3 := by
      rw [← map_one (algebraMap F E), ← map_add, ← map_add]
      congr 1
      norm_num
    rw [h3, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_add,
      ← map_zero (algebraMap F E)] at h1
    apply h1
    congr 1
    rw [twoParamOmega_def] at hzero
    linear_combination 128 * hzero
  · intro hne
    have hE₀ : E₀ ≠ 0 := left_ne_zero_of_mul hne
    have hω : twoParamOmega D E₀ ≠ 0 := right_ne_zero_of_mul hne
    let ω := twoParamOmega D E₀
    have hP1 : ∀ ε : E, ε ≠ 0 →
        ((trinomialPoly (Nat.card F) (4 : F) 4 0).map (algebraMap F E)).eval ε ≠ 0 := by
      rw [trinomialPoly_no_nonzero_roots_iff hdeg]
      have hval : (4 : F) ^ 3 + 4 ^ 3 + 0 ^ 3 - 3 * 4 * 4 * 0 = 2 * 4 ^ 3 := by ring
      rw [hval]
      exact mul_ne_zero h2F (pow_ne_zero 3 h4F)
    have hP2 : ∀ ε : E, ε ≠ 0 →
        ((trinomialPoly (Nat.card F) E₀ 0 E₀).map (algebraMap F E)).eval ε ≠ 0 := by
      rw [trinomialPoly_no_nonzero_roots_iff hdeg]
      have hval : E₀ ^ 3 + 0 ^ 3 + E₀ ^ 3 - 3 * E₀ * 0 * E₀ = 2 * E₀ ^ 3 := by ring
      rw [hval]
      exact mul_ne_zero h2F (pow_ne_zero 3 hE₀)
    have hP3 : ∀ ε : E, ε ≠ 0 →
        ((trinomialPoly (Nat.card F) (0 : F) ω ω).map (algebraMap F E)).eval ε ≠ 0 := by
      rw [trinomialPoly_no_nonzero_roots_iff hdeg]
      have hval : (0 : F) ^ 3 + ω ^ 3 + ω ^ 3 - 3 * 0 * ω * ω = 2 * ω ^ 3 := by ring
      rw [hval]
      exact mul_ne_zero h2F (pow_ne_zero 3 hω)
    have hsym : HasSymmetricTrinomialCoeffs (4 : F) 4 0 E₀ 0 E₀ 0 ω ω := by
      rw [hasSymmetricTrinomialCoeffs_iff]
      refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
    have ha : factorAlpha (4 : F) E₀ 0 = 0 := by
      rw [factorAlpha_def]
      ring
    have hb : factorBeta (4 : F) 4 E₀ 0 0 ω = 4 * E₀ * ω := by
      rw [factorBeta_def]
      ring
    have hc : factorGamma (4 : F) 0 E₀ E₀ 0 ω = 4 * E₀ * ω := by
      rw [factorGamma_def]
      ring
    have hd : factorDelta (4 : F) 4 0 E₀ 0 E₀ 0 ω ω = 8 * E₀ * ω := by
      rw [factorDelta_def]
      ring
    have hsys : SatisfiesFactorSystem (factorAlpha (4 : F) E₀ 0)
        (factorGamma (4 : F) 0 E₀ E₀ 0 ω) (factorBeta (4 : F) 4 E₀ 0 0 ω)
        (factorDelta (4 : F) 4 0 E₀ 0 E₀ 0 ω ω)
        E₀ (2 * (E₀ - D)) (2 * D) (E₀ - D) D := by
      rw [ha, hb, hc, hd, satisfiesFactorSystem_iff]
      dsimp only [ω, twoParamOmega]
      refine ⟨by ring, by ring, by ring, by ring⟩
    exact prod_polis hdeg hodd hP1 hP2 hP3 hsym hsys

end TwoParameterFamily

/-! ### 5. Two Explicit Planar Pentanomials (`teo: two pent`) -/

section TwoExplicitPentanomials

/-- **First explicit planar pentanomial**: over a degree-$3$ finite field extension $E / F$ of odd
cardinality $q = |F|$, the pentanomial
$f_{1, -1, -1, 1, 1}(X) = X^2 - X^{q + 1} - X^{q^2 + 1} + X^{2 q} + X^{2 q^2}$ is planar over
$E$. -/
theorem isPlanar_first_pentanomial
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (hodd : Odd (Nat.card F)) :
    ((familyPoly (Nat.card F) 1 (-1) (-1) 1 1).map (algebraMap F E)).IsPlanar := by
  have hdiff : ∀ ε : E, ε ≠ 0 →
      ((familyPoly (Nat.card F) 1 (-1) (-1) 1 1).map (algebraMap F E)).comp (X + Polynomial.C ε) -
          (familyPoly (Nat.card F) 1 (-1) (-1) 1 1).map (algebraMap F E) -
          Polynomial.C (((familyPoly (Nat.card F) 1 (-1) (-1) 1 1).map (algebraMap F E)).eval ε) =
        qLinearizedFin (Nat.card F)
          (familyDiffCoeffs (Nat.card F) (algebraMap F E 1) (algebraMap F E (-1))
            (algebraMap F E (-1)) (algebraMap F E 1) (algebraMap F E 1) ε) :=
    fun ε _ ↦ (diffPoly_def _ ε).symm.trans (diffPoly_familyPoly_eq 1 (-1) (-1) 1 1 ε)
  rw [PaperLib.FiniteField.isPlanar_iff_det_dicksonMatrix_ne_zero_of_diff_eq hdeg hdiff]
  intro ε hε
  have hdet :
      (FiniteField.dicksonMatrix (Nat.card F)
        (familyDiffCoeffs (Nat.card F) (algebraMap F E 1) (algebraMap F E (-1))
          (algebraMap F E (-1)) (algebraMap F E 1) (algebraMap F E 1) ε)).det =
        (matrixB (Nat.card F) ε).det := by
    rw [det_dicksonMatrix_familyDiffCoeffs_eq hdeg, det_matrixB_eq hdeg]
    let q := Nat.card F
    have c1 : (-2 * (-1 : F) ^ 2 * 1 + 2 * (-1) * (-1) * 1 - 2 * (-1) ^ 2 * 1 : F) = -2 := by
      norm_num
    have c2 : (2 * (-1 : F) ^ 2 * 1 - 2 * (-1) * (-1) * 1 - 4 * (-1) * 1 * 1 +
        4 * (-1) * 1 ^ 2 + 2 * (-1) ^ 2 * 1 - 4 * (-1) * 1 * 1 + 4 * (-1) * 1 ^ 2 : F) = 2 := by
      norm_num
    have c3 : (2 * (-1 : F) ^ 2 * 1 - 2 * (-1) * (-1) * 1 + 4 * (-1) * 1 ^ 2 -
        4 * (-1) * 1 * 1 + 2 * (-1) ^ 2 * 1 - 4 * (-1) * 1 * 1 + 4 * (-1) * 1 ^ 2 : F) = 2 := by
      norm_num
    have c4 : (2 * (-1 : F) ^ 3 + 2 * (-1) ^ 3 + 8 * 1 ^ 3 - 24 * 1 * 1 * 1 +
        8 * 1 ^ 3 + 8 * 1 ^ 3 : F) = -4 := by norm_num
    rw [c1, c2, c3, c4]
    simp only [map_neg, map_ofNat]
    rw [show ε ^ (3 * q) = (ε ^ q) ^ 3 by rw [mul_comm 3 q, pow_mul],
      show ε ^ (3 * q ^ 2) = (ε ^ (q ^ 2)) ^ 3 by rw [mul_comm 3 (q ^ 2), pow_mul],
      show ε ^ (2 + q) = ε ^ 2 * ε ^ q by rw [pow_add],
      show ε ^ (1 + 2 * q ^ 2) = ε * (ε ^ (q ^ 2)) ^ 2 by
        rw [pow_add, pow_one, mul_comm 2 (q ^ 2), pow_mul],
      show ε ^ (2 * q + q ^ 2) = (ε ^ q) ^ 2 * ε ^ (q ^ 2) by
        rw [pow_add, mul_comm 2 q, pow_mul],
      show ε ^ (2 + q ^ 2) = ε ^ 2 * ε ^ (q ^ 2) by rw [pow_add],
      show ε ^ (1 + 2 * q) = ε * (ε ^ q) ^ 2 by
        rw [pow_add, pow_one, mul_comm 2 q, pow_mul],
      show ε ^ (q + 2 * q ^ 2) = ε ^ q * (ε ^ (q ^ 2)) ^ 2 by
        rw [pow_add, mul_comm 2 (q ^ 2), pow_mul],
      show ε ^ (1 + q + q ^ 2) = ε * ε ^ q * ε ^ (q ^ 2) by
        rw [pow_add, pow_add, pow_one]]
    ring
  rw [hdet]
  exact det_matrixB_ne_zero hdeg hodd hε

/-- **Second explicit planar pentanomial**: over a degree-$3$ finite field extension $E / F$ of odd
cardinality $q = |F|$, the pentanomial
$f_{1, 1, 1, 1/2, 1/2}(X) = X^2 + X^{q + 1} + X^{q^2 + 1} + \frac{1}{2} X^{2 q} +
\frac{1}{2} X^{2 q^2}$ is planar over $E$. -/
theorem isPlanar_second_pentanomial
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 3) (hodd : Odd (Nat.card F)) :
    ((familyPoly (Nat.card F) 1 1 1 ((2 : F)⁻¹) ((2 : F)⁻¹)).map (algebraMap F E)).IsPlanar := by
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_odd hodd
  have h2E : (2 : E) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr h2F
  have hdiff : ∀ ε : E, ε ≠ 0 →
      ((familyPoly (Nat.card F) 1 1 1 ((2 : F)⁻¹) ((2 : F)⁻¹)).map (algebraMap F E)).comp
          (X + Polynomial.C ε) -
          (familyPoly (Nat.card F) 1 1 1 ((2 : F)⁻¹) ((2 : F)⁻¹)).map (algebraMap F E) -
          Polynomial.C (((familyPoly (Nat.card F) 1 1 1 ((2 : F)⁻¹) ((2 : F)⁻¹)).map
            (algebraMap F E)).eval ε) =
        qLinearizedFin (Nat.card F)
          (familyDiffCoeffs (Nat.card F) (algebraMap F E 1) (algebraMap F E 1)
            (algebraMap F E 1) (algebraMap F E ((2 : F)⁻¹)) (algebraMap F E ((2 : F)⁻¹)) ε) :=
    fun ε _ ↦
      (diffPoly_def _ ε).symm.trans (diffPoly_familyPoly_eq 1 1 1 ((2 : F)⁻¹) ((2 : F)⁻¹) ε)
  rw [PaperLib.FiniteField.isPlanar_iff_det_dicksonMatrix_ne_zero_of_diff_eq hdeg hdiff]
  intro ε hε
  have hmat :
      FiniteField.dicksonMatrix (Nat.card F)
        (familyDiffCoeffs (Nat.card F) (algebraMap F E 1) (algebraMap F E 1)
          (algebraMap F E 1) (algebraMap F E ((2 : F)⁻¹)) (algebraMap F E ((2 : F)⁻¹)) ε) =
        matrixA (Nat.card F) ε := by
    rw [PaperLib.FiniteField.dicksonMatrix_fin_three, matrixA_def]
    simp only [familyDiffCoeffs_zero, familyDiffCoeffs_one, familyDiffCoeffs_two,
      map_one, map_inv₀, map_ofNat]
    have hv0 : 2 * (1 : E) * ε + 1 * ε ^ Nat.card F + 1 * ε ^ (Nat.card F ^ 2) =
        2 * ε + ε ^ Nat.card F + ε ^ (Nat.card F ^ 2) := by ring
    have hv1 : 1 * ε + 2 * (2 : E)⁻¹ * ε ^ Nat.card F = ε + ε ^ Nat.card F := by
      rw [mul_inv_cancel₀ h2E, one_mul, one_mul]
    have hv2 : 1 * ε + 2 * (2 : E)⁻¹ * ε ^ (Nat.card F ^ 2) = ε + ε ^ (Nat.card F ^ 2) := by
      rw [mul_inv_cancel₀ h2E, one_mul, one_mul]
    have hq_pair1 : (ε + ε ^ (Nat.card F)) ^ Nat.card F =
        ε ^ Nat.card F + ε ^ (Nat.card F ^ 2) := by
      rw [add_pow_natCard, ← pow_mul, ← pow_two]
    have hq_pair2 : (ε + ε ^ (Nat.card F ^ 2)) ^ Nat.card F = ε + ε ^ Nat.card F := by
      rw [add_pow_natCard, pow_natCard_sq_pow_natCard hdeg, add_comm]
    have hq2_pair1 : (ε + ε ^ (Nat.card F ^ 2)) ^ (Nat.card F ^ 2) =
        ε ^ Nat.card F + ε ^ (Nat.card F ^ 2) := by
      rw [add_pow_natCard_pow, pow_natCard_sq_pow_natCard_sq hdeg, add_comm]
    have hq2_pair2 : (ε + ε ^ (Nat.card F)) ^ (Nat.card F ^ 2) = ε + ε ^ (Nat.card F ^ 2) := by
      rw [add_pow_natCard_pow, pow_natCard_pow_natCard_sq hdeg, add_comm]
    rw [hv0, hv1, hv2, hq_pair1, hq_pair2, hq2_pair1, hq2_pair2]
  rw [hmat]
  exact det_matrixA_ne_zero hdeg hodd hε

end TwoExplicitPentanomials

/-! ### 6. Intended-Domain Non-Vacuity Witnesses over $\mathbb{F}_{27} / \mathbb{F}_3$ -/

section IntendedDomainWitnesses

private theorem finrank_zmod_three_galoisField_three_three :
    Module.finrank (ZMod 3) (GaloisField 3 3) = 3 :=
  GaloisField.finrank 3 (by decide)

private theorem odd_natCard_zmod_three : Odd (Nat.card (ZMod 3)) := by
  rw [Nat.card_zmod]
  decide

/-- Concrete intended-domain witness for `isPlanar_trinomial_family`: $X^2 + X^6$
($(E_0, C, D) = (1, 1, 0)$) is planar over `GaloisField 3 3`. -/
theorem witness_trinomial_galoisField_three_three :
    ((familyPoly (Nat.card (ZMod 3)) (1 : ZMod 3) 0 0 1 0).map
      (algebraMap (ZMod 3) (GaloisField 3 3))).IsPlanar := by
  refine isPlanar_trinomial_family finrank_zmod_three_galoisField_three_three
    odd_natCard_zmod_three ?_
  have hinv : (2 : ZMod 3)⁻¹ = 2 := by
    have h1 : (2 : ZMod 3) * 2 = 1 := by decide
    calc (2 : ZMod 3)⁻¹ = 1 * (2 : ZMod 3)⁻¹ := (one_mul _).symm
      _ = (2 * 2) * (2 : ZMod 3)⁻¹ := by rw [h1]
      _ = 2 * (2 * (2 : ZMod 3)⁻¹) := mul_assoc _ _ _
      _ = 2 * 1 := by rw [mul_inv_cancel₀ (by decide)]
      _ = 2 := mul_one 2
  rw [hinv]
  decide

/-- Concrete intended-domain witness for `isPlanar_quadrinomial_family`:
$-X^2 + 2 X^{10} + X^6 - X^{18}$ is planar over `GaloisField 3 3`. -/
theorem witness_quadrinomial_galoisField_three_three :
    ((familyPoly (Nat.card (ZMod 3)) (-1 : ZMod 3) 0 2 1 (-1)).map
      (algebraMap (ZMod 3) (GaloisField 3 3))).IsPlanar :=
  isPlanar_quadrinomial_family finrank_zmod_three_galoisField_three_three odd_natCard_zmod_three

/-- Concrete intended-domain witness for `isPlanar_two_param_family_iff`: the two-parameter
family at $(D, E_0) = (1, 1)$ is planar over `GaloisField 3 3`. -/
theorem witness_two_param_galoisField_three_three :
    ((familyPoly (Nat.card (ZMod 3)) (1 : ZMod 3) (2 * (1 - 1)) (2 * 1) (1 - 1) 1).map
      (algebraMap (ZMod 3) (GaloisField 3 3))).IsPlanar :=
  (isPlanar_two_param_family_iff finrank_zmod_three_galoisField_three_three
    odd_natCard_zmod_three 1 1).mpr (by decide)

/-- Concrete intended-domain witness for `isPlanar_first_pentanomial`:
$f_{1, -1, -1, 1, 1}$ is planar over `GaloisField 3 3`. -/
theorem witness_first_pentanomial_galoisField_three_three :
    ((familyPoly (Nat.card (ZMod 3)) (1 : ZMod 3) (-1) (-1) 1 1).map
      (algebraMap (ZMod 3) (GaloisField 3 3))).IsPlanar :=
  isPlanar_first_pentanomial finrank_zmod_three_galoisField_three_three odd_natCard_zmod_three

/-- Concrete intended-domain witness for `isPlanar_second_pentanomial`:
$f_{1, 1, 1, 1/2, 1/2}$ is planar over `GaloisField 3 3`. -/
theorem witness_second_pentanomial_galoisField_three_three :
    ((familyPoly (Nat.card (ZMod 3)) (1 : ZMod 3) 1 1 ((2 : ZMod 3)⁻¹) ((2 : ZMod 3)⁻¹)).map
      (algebraMap (ZMod 3) (GaloisField 3 3))).IsPlanar :=
  isPlanar_second_pentanomial finrank_zmod_three_galoisField_three_three odd_natCard_zmod_three

end IntendedDomainWitnesses

end Papers.arxiv_2605_26263
