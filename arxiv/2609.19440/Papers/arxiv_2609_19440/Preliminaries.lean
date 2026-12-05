module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Jameson, James A. Sellers, "A uniform
   proof approach for congruences modulo 3 for partitions with $k$-colored odd parts",
   arXiv:2609.19440, https://arxiv.org/abs/2609.19440. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.PowerSeries.Expand
public import Papers.arxiv_2609_19440.Basic

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Mathlib.FieldTheory.Finite.Basic

/-!
# Auxiliary $q$-Series, Hauptmodul Relations, and $3$-Dissections

This module formalizes the preliminary $q$-series machinery of Section 2 of
Marie Jameson and James A. Sellers, *A uniform proof approach for congruences modulo 3 for
partitions with $k$-colored odd parts* (`arXiv:2609.19440`), under standard Lean axioms:

- **Auxiliary series $F(q)$, $H(q)$, and $g_{3\alpha+2}(q)$**:
  Defines `bigFSeries` ($F(q) = f_2^8 / f_1^8$), its reciprocal `bigFInvSeries` ($F(q)^{-1}$),
  `hSeries` ($H(q) = q F(q)^3 = q f_2^{24} / f_1^{24}$), and `gSeries`
  ($g_{3\alpha+2}(q) = q^{\alpha} \phi_{3\alpha+2}(q^9) / \phi_{3\alpha+2}(q)$), together with
  unit, constant-coefficient, base-change, and multiplicative reciprocity lemmas over any
  commutative ring `R`.
- **Frobenius identities modulo $3$**:
  Proves `expand_three_eq_pow_three` ($f(q^3) = f(q)^3$ in `(ZMod 3)⟦X⟧`) and specializations
  for `fSeries`, `fInvSeries`, `bigFSeries`, `bigFInvSeries`, and `hSeries` (yielding
  $H(q) = q F(q^3)$ and $H(q)^3 = H(q^3)$ in `(ZMod 3)⟦X⟧`).
- **Ramanujan's $3$-dissection of $\varphi(-q)$**:
  Proves $\varphi(-q) = f_1^2 / f_2 = f_9^2 / f_{18} - 2 q f_3 f_{18}^2 / (f_6 f_9)$ over any
  commutative ring `R` from `PowerSeries.jacobi_triple_product` and `PowerSeries.ramanujanPhi`,
  giving the $\alpha = 0$ base case `gSeries_zero_eq` and `gSeries_zero_mod_three`.
- **Hauptmodul and $3$-dissection lemmas modulo $3$**:
  Establishes $g_{3\alpha+2}(q) = (1 + H(q)) H(q)^\alpha$ (`gSeries_mod_three`), the
  generating-series congruence for $\phi_{3\alpha+2}(q)$ (`oddColoredPartitionSeries_mod_three`),
  the $3$-dissections of $(1 + H(q))^{-1}$ and $(1 + H(q))^{-2}$ modulo $3$, and `dissect 3 r`
  extraction helpers.

## Main declarations

- `Papers.arxiv_2609_19440.bigFSeries`, `Papers.arxiv_2609_19440.bigFInvSeries`,
  `Papers.arxiv_2609_19440.hSeries`, `Papers.arxiv_2609_19440.gSeries`: auxiliary $q$-series
  over any commutative ring `R`.
- `Papers.arxiv_2609_19440.expand_three_eq_pow_three`,
  `Papers.arxiv_2609_19440.hSeries_eq_X_mul_expand_three_bigFSeries`: Frobenius power-series
  reductions modulo $3$.
- `Papers.arxiv_2609_19440.fSeries_one_sq_mul_fInvSeries_two_eq`,
  `Papers.arxiv_2609_19440.gSeries_zero_eq`: characteristic-free $3$-dissection of
  $\varphi(-q) = f_1^2 / f_2$.
- `Papers.arxiv_2609_19440.gSeries_mod_three`,
  `Papers.arxiv_2609_19440.oddColoredPartitionSeries_mod_three`: Hauptmodul relations modulo
  $3$.
- `Papers.arxiv_2609_19440.ringInverse_one_add_hSeries_three_dissection`,
  `Papers.arxiv_2609_19440.ringInverse_one_add_hSeries_sq_three_dissection`: $3$-dissections of
  $(1 + H(q))^{-1}$ and $(1 + H(q))^{-2}$ in `(ZMod 3)⟦X⟧`.

## Source correspondence

Source file: `Jameson_Sellers_ak_RamJ_16Sept2026.tex`,
Section `\label{sec:preliminaries}`:

- Definitions of $g_k(q)$, $F(q)$, $H(q)$, and $H(q) \equiv q F(q^3) \pmod 3$:
  `bigFSeries`, `bigFInvSeries`, `hSeries`, `gSeries`, `expand_three_eq_pow_three`,
  `hSeries_eq_X_mul_expand_three_bigFSeries`.
- Ramanujan's $\varphi(-q)$ $3$-dissection and `\label{lem:Gkhauptrelation}`:
  `fSeries_one_sq_mul_fInvSeries_two_eq`, `gSeries_zero_eq`, `gSeries_mod_three`,
  `oddColoredPartitionSeries_mul_expand_bigFSeries_pow_mul_one_add_hSeries`,
  `oddColoredPartitionSeries_mod_three`.
- `\label{lem:3diss}`:
  `ringInverse_one_add_hSeries_three_dissection`,
  `ringInverse_one_add_hSeries_pow_two_three_dissection`,
  `ringInverse_one_add_hSeries_sq_three_dissection`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_19440

open PowerSeries (X expand pentagonalSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Private Algebraic and Power-Series Helpers -/

private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = a := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  calc Ring.inverse b = (a * b) * Ring.inverse b := by rw [h, one_mul]
    _ = a * (b * Ring.inverse b) := mul_assoc a b _
    _ = a := by rw [Ring.mul_inverse_cancel b hb, mul_one]

private theorem mul_X_pow_cancel {R : Type*} [CommRing R] {m : ℕ} {a b : R⟦X⟧}
    (h : (X : R⟦X⟧) ^ m * a = (X : R⟦X⟧) ^ m * b) : a = b := by
  ext n
  have hcoeff := congrArg (PowerSeries.coeff (n + m)) h
  simpa [PowerSeries.coeff_X_pow_mul'] using hcoeff

/-! ### Expansion, Unit, and Reciprocity Helpers for `fSeries` and `fInvSeries` -/

section BasicQSeriesHelpers

/-- Congruence on the index `j` of `fSeries`. -/
theorem fSeries_congr (R : Type*) [CommRing R] {j₁ j₂ : ℕ} (h : j₁ = j₂)
    (hj₁ : j₁ ≠ 0) (hj₂ : j₂ ≠ 0) : fSeries R j₁ hj₁ = fSeries R j₂ hj₂ := by
  subst h
  rfl

/-- Congruence on the index `j` of `fInvSeries`. -/
theorem fInvSeries_congr (R : Type*) [CommRing R] {j₁ j₂ : ℕ} (h : j₁ = j₂)
    (hj₁ : j₁ ≠ 0) (hj₂ : j₂ ≠ 0) : fInvSeries R j₁ hj₁ = fInvSeries R j₂ hj₂ := by
  subst h
  rfl

/-- Every reciprocal $q$-series `fInvSeries R j hj` is a unit in $R\llbracket X \rrbracket$. -/
theorem isUnit_fInvSeries (R : Type*) [CommRing R] (j : ℕ) (hj : j ≠ 0) :
    IsUnit (fInvSeries R j hj) :=
  .of_mul_eq_one (fSeries R j hj) (fInvSeries_mul_fSeries R j hj)

/-- Ring inverse of `fSeries R j hj` is `fInvSeries R j hj`. -/
theorem ringInverse_fSeries (R : Type*) [CommRing R] (j : ℕ) (hj : j ≠ 0) :
    Ring.inverse (fSeries R j hj) = fInvSeries R j hj :=
  eq_ringInverse_of_mul_eq_one (fInvSeries_mul_fSeries R j hj)

/-- Ring inverse of `fInvSeries R j hj` is `fSeries R j hj`. -/
theorem ringInverse_fInvSeries (R : Type*) [CommRing R] (j : ℕ) (hj : j ≠ 0) :
    Ring.inverse (fInvSeries R j hj) = fSeries R j hj :=
  eq_ringInverse_of_mul_eq_one (fSeries_mul_fInvSeries R j hj)

/-- Expanding `fSeries R j hj` by `m ≠ 0` yields `fSeries R (m * j)`. -/
theorem expand_fSeries (R : Type*) [CommRing R] {m j : ℕ} (hm : m ≠ 0) (hj : j ≠ 0) :
    expand m hm (fSeries R j hj) = fSeries R (m * j) (mul_ne_zero hm hj) := by
  rw [fSeries_def, fSeries_def, PowerSeries.expand_mul]

/-- Expanding `fInvSeries R j hj` by `m ≠ 0` yields `fInvSeries R (m * j)`. -/
theorem expand_fInvSeries (R : Type*) [CommRing R] {m j : ℕ} (hm : m ≠ 0) (hj : j ≠ 0) :
    expand m hm (fInvSeries R j hj) = fInvSeries R (m * j) (mul_ne_zero hm hj) := by
  rw [fInvSeries_def, fInvSeries_def, PowerSeries.expand_mul]

/-- The generating series `oddColoredPartitionSeries R k` is a unit in $R\llbracket X \rrbracket$.
-/
theorem isUnit_oddColoredPartitionSeries (R : Type*) [CommRing R] (k : ℕ) :
    IsUnit (oddColoredPartitionSeries R k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_oddColoredPartitionSeries]
  exact isUnit_one

private theorem ringInverse_expand (R : Type*) [CommRing R] {m : ℕ} (hm : m ≠ 0) {u : R⟦X⟧}
    (hu : IsUnit u) : Ring.inverse (expand m hm u) = expand m hm (Ring.inverse u) :=
  eq_ringInverse_of_mul_eq_one (by rw [← map_mul, Ring.inverse_mul_cancel u hu, map_one])

private theorem ringInverse_pow (R : Type*) [CommRing R] {u : R⟦X⟧} (hu : IsUnit u) (n : ℕ) :
    Ring.inverse (u ^ n) = Ring.inverse u ^ n :=
  eq_ringInverse_of_mul_eq_one (by rw [← mul_pow, Ring.inverse_mul_cancel u hu, one_pow])

end BasicQSeriesHelpers

/-! ### Auxiliary $q$-Series $F(q)$, $F(q)^{-1}$, $H(q)$, and $g_{3\alpha+2}(q)$ -/

section AuxiliarySeries
variable (R : Type*) [CommRing R]

/-- The auxiliary $q$-series $F(q) := f_2^8 / f_1^8 \in R\llbracket X \rrbracket$. -/
noncomputable def bigFSeries : R⟦X⟧ :=
  fSeries R 2 (NeZero.ne 2) ^ 8 * fInvSeries R 1 one_ne_zero ^ 8

/-- Definitional unfolding of `bigFSeries`. -/
theorem bigFSeries_def :
    bigFSeries R = fSeries R 2 (NeZero.ne 2) ^ 8 * fInvSeries R 1 one_ne_zero ^ 8 :=
  rfl

/-- The reciprocal auxiliary $q$-series $F(q)^{-1} := f_1^8 / f_2^8 \in R\llbracket X \rrbracket$.
-/
noncomputable def bigFInvSeries : R⟦X⟧ :=
  fSeries R 1 one_ne_zero ^ 8 * fInvSeries R 2 (NeZero.ne 2) ^ 8

/-- Definitional unfolding of `bigFInvSeries`. -/
theorem bigFInvSeries_def :
    bigFInvSeries R = fSeries R 1 one_ne_zero ^ 8 * fInvSeries R 2 (NeZero.ne 2) ^ 8 :=
  rfl

/-- Multiplicative reciprocity $F(q) \cdot F(q)^{-1} = 1$ in $R\llbracket X \rrbracket$. -/
theorem bigFSeries_mul_bigFInvSeries : bigFSeries R * bigFInvSeries R = 1 := by
  rw [bigFSeries_def, bigFInvSeries_def]
  calc (fSeries R 2 (NeZero.ne 2) ^ 8 * fInvSeries R 1 one_ne_zero ^ 8) *
        (fSeries R 1 one_ne_zero ^ 8 * fInvSeries R 2 (NeZero.ne 2) ^ 8)
      = (fSeries R 2 (NeZero.ne 2) * fInvSeries R 2 (NeZero.ne 2)) ^ 8 *
          (fInvSeries R 1 one_ne_zero * fSeries R 1 one_ne_zero) ^ 8 := by ring
    _ = 1 := by rw [fSeries_mul_fInvSeries, fInvSeries_mul_fSeries, one_pow, mul_one]

/-- Commuted multiplicative reciprocity $F(q)^{-1} \cdot F(q) = 1$ in $R\llbracket X \rrbracket$.
-/
theorem bigFInvSeries_mul_bigFSeries : bigFInvSeries R * bigFSeries R = 1 := by
  rw [mul_comm, bigFSeries_mul_bigFInvSeries]

/-- `bigFSeries R` is a unit in $R\llbracket X \rrbracket$. -/
theorem isUnit_bigFSeries : IsUnit (bigFSeries R) :=
  .of_mul_eq_one (bigFInvSeries R) (bigFSeries_mul_bigFInvSeries R)

/-- `bigFInvSeries R` is a unit in $R\llbracket X \rrbracket$. -/
theorem isUnit_bigFInvSeries : IsUnit (bigFInvSeries R) :=
  .of_mul_eq_one (bigFSeries R) (bigFInvSeries_mul_bigFSeries R)

/-- `Ring.inverse (bigFSeries R) = bigFInvSeries R`. -/
theorem ringInverse_bigFSeries : Ring.inverse (bigFSeries R) = bigFInvSeries R :=
  eq_ringInverse_of_mul_eq_one (bigFInvSeries_mul_bigFSeries R)

/-- `Ring.inverse (bigFInvSeries R) = bigFSeries R`. -/
theorem ringInverse_bigFInvSeries : Ring.inverse (bigFInvSeries R) = bigFSeries R :=
  eq_ringInverse_of_mul_eq_one (bigFSeries_mul_bigFInvSeries R)

/-- Constant coefficient of `bigFSeries R` is `1`. -/
@[simp]
theorem constantCoeff_bigFSeries : (bigFSeries R).constantCoeff = 1 := by
  rw [bigFSeries_def, map_mul, map_pow, map_pow, constantCoeff_fSeries, constantCoeff_fInvSeries,
    one_pow, mul_one]

/-- Constant coefficient of `bigFInvSeries R` is `1`. -/
@[simp]
theorem constantCoeff_bigFInvSeries : (bigFInvSeries R).constantCoeff = 1 := by
  rw [bigFInvSeries_def, map_mul, map_pow, map_pow, constantCoeff_fSeries, constantCoeff_fInvSeries,
    one_pow, mul_one]

/-- Base-change compatibility for `bigFSeries`. -/
@[simp]
theorem map_bigFSeries {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (bigFSeries R) = bigFSeries S := by
  rw [bigFSeries_def, bigFSeries_def, map_mul, map_pow, map_pow, map_fSeries, map_fInvSeries]

/-- Base-change compatibility for `bigFInvSeries`. -/
@[simp]
theorem map_bigFInvSeries {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (bigFInvSeries R) = bigFInvSeries S := by
  rw [bigFInvSeries_def, bigFInvSeries_def, map_mul, map_pow, map_pow, map_fSeries,
    map_fInvSeries]

/-- The Hauptmodul $q$-series $H(q) := q F(q)^3 \in R\llbracket X \rrbracket$. -/
noncomputable def hSeries : R⟦X⟧ :=
  X * bigFSeries R ^ 3

/-- Definitional unfolding of `hSeries`. -/
theorem hSeries_def : hSeries R = X * bigFSeries R ^ 3 :=
  rfl

/-- Expansion $H(q) = q f_2^{24} / f_1^{24}$ in $R\llbracket X \rrbracket$. -/
theorem hSeries_eq_X_mul_fSeries_pow :
    hSeries R = X * fSeries R 2 (NeZero.ne 2) ^ 24 * fInvSeries R 1 one_ne_zero ^ 24 := by
  rw [hSeries_def, bigFSeries_def]
  ring

/-- Constant coefficient of `hSeries R` is `0`. -/
@[simp]
theorem constantCoeff_hSeries : (hSeries R).constantCoeff = 0 := by
  rw [hSeries_def, map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- Constant coefficient of `1 + hSeries R` is `1`. -/
@[simp]
theorem constantCoeff_one_add_hSeries : (1 + hSeries R).constantCoeff = 1 := by
  rw [map_add, map_one, constantCoeff_hSeries, add_zero]

/-- `1 + hSeries R` is a unit in $R\llbracket X \rrbracket$. -/
theorem isUnit_one_add_hSeries : IsUnit (1 + hSeries R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_one_add_hSeries]
  exact isUnit_one

/-- `1 + expand m hm (hSeries R)` is a unit in $R\llbracket X \rrbracket$ for every `m ≠ 0`. -/
theorem isUnit_one_add_expand_hSeries {m : ℕ} (hm : m ≠ 0) :
    IsUnit (1 + expand m hm (hSeries R)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, PowerSeries.constantCoeff_expand,
    constantCoeff_hSeries, add_zero]
  exact isUnit_one

/-- Base-change compatibility for `hSeries`. -/
@[simp]
theorem map_hSeries {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (hSeries R) = hSeries S := by
  rw [hSeries_def, hSeries_def, map_mul, map_pow, PowerSeries.map_X, map_bigFSeries]

/-- The auxiliary series $g_{3\alpha+2}(q) = q^{\alpha} \phi_{3\alpha+2}(q^9) / \phi_{3\alpha+2}(q)$
for $k = 3\alpha + 2$. -/
noncomputable def gSeries (α : ℕ) : R⟦X⟧ :=
  X ^ α * expand 9 (NeZero.ne 9) (oddColoredPartitionSeries R (3 * α + 2)) *
    fSeries R 1 one_ne_zero ^ (3 * α + 2) * fInvSeries R 2 (NeZero.ne 2) ^ (3 * α + 1)

/-- Definitional unfolding of `gSeries`. -/
theorem gSeries_def (α : ℕ) :
    gSeries R α = X ^ α * expand 9 (NeZero.ne 9) (oddColoredPartitionSeries R (3 * α + 2)) *
      fSeries R 1 one_ne_zero ^ (3 * α + 2) * fInvSeries R 2 (NeZero.ne 2) ^ (3 * α + 1) :=
  rfl

/-- Clearing the denominator $\phi_{3\alpha+2}(q)$ in $g_{3\alpha+2}(q)$:
$g_{3\alpha+2}(q) \phi_{3\alpha+2}(q) = q^\alpha \phi_{3\alpha+2}(q^9)$. -/
theorem gSeries_mul_phi (α : ℕ) :
    gSeries R α * oddColoredPartitionSeries R (3 * α + 2) =
      X ^ α * expand 9 (NeZero.ne 9) (oddColoredPartitionSeries R (3 * α + 2)) := by
  rw [gSeries_def, oddColoredPartitionSeries_eq_fSeries_pow_mul_fInvSeries_pow R (by omega : 1 ≤ _),
    show 3 * α + 2 - 1 = 3 * α + 1 by omega]
  calc X ^ α * expand 9 (NeZero.ne 9) (fSeries R 2 (NeZero.ne 2) ^ (3 * α + 1) *
        fInvSeries R 1 one_ne_zero ^ (3 * α + 2)) * fSeries R 1 one_ne_zero ^ (3 * α + 2) *
        fInvSeries R 2 (NeZero.ne 2) ^ (3 * α + 1) *
        (fSeries R 2 (NeZero.ne 2) ^ (3 * α + 1) * fInvSeries R 1 one_ne_zero ^ (3 * α + 2))
      = X ^ α * expand 9 (NeZero.ne 9) (fSeries R 2 (NeZero.ne 2) ^ (3 * α + 1) *
          fInvSeries R 1 one_ne_zero ^ (3 * α + 2)) *
          ((fSeries R 1 one_ne_zero * fInvSeries R 1 one_ne_zero) ^ (3 * α + 2) *
            (fInvSeries R 2 (NeZero.ne 2) * fSeries R 2 (NeZero.ne 2)) ^ (3 * α + 1)) := by
          ring
    _ = X ^ α * expand 9 (NeZero.ne 9) (fSeries R 2 (NeZero.ne 2) ^ (3 * α + 1) *
          fInvSeries R 1 one_ne_zero ^ (3 * α + 2)) := by
          rw [fSeries_mul_fInvSeries, fInvSeries_mul_fSeries, one_pow, one_pow, mul_one, mul_one]

/-- Product factorization of `gSeries R α` in terms of $f_1, f_{18}, f_2^{-1}, f_9^{-1}$. -/
theorem gSeries_eq_fSeries (α : ℕ) :
    gSeries R α = X ^ α * fSeries R 1 one_ne_zero ^ (3 * α + 2) *
      fSeries R 18 (NeZero.ne 18) ^ (3 * α + 1) * fInvSeries R 2 (NeZero.ne 2) ^ (3 * α + 1) *
      fInvSeries R 9 (NeZero.ne 9) ^ (3 * α + 2) := by
  rw [gSeries_def, oddColoredPartitionSeries_eq_fSeries_pow_mul_fInvSeries_pow R (by omega : 1 ≤ _),
    show 3 * α + 2 - 1 = 3 * α + 1 by omega]
  simp only [map_mul, map_pow]
  rw [expand_fSeries R (NeZero.ne 9) (NeZero.ne 2), expand_fInvSeries R (NeZero.ne 9) one_ne_zero]
  rw [fSeries_congr R (by decide : 9 * 2 = 18) _ (NeZero.ne 18),
    fInvSeries_congr R (by decide : 9 * 1 = 9) _ (NeZero.ne 9)]
  ring

/-- Base case `α = 0` for `gSeries`: $g_2(q) = f_1^2 f_{18} / (f_2 f_9^2)$. -/
theorem gSeries_zero :
    gSeries R 0 = fSeries R 1 one_ne_zero ^ 2 * fSeries R 18 (NeZero.ne 18) *
      fInvSeries R 2 (NeZero.ne 2) * fInvSeries R 9 (NeZero.ne 9) ^ 2 := by
  simpa only [pow_zero, one_mul, mul_zero, zero_add, pow_one] using gSeries_eq_fSeries R 0

/-- Inductive step for `gSeries`: $g_{3(\alpha+1)+2}(q) = q (f_1^3 f_{18}^3 / (f_2^3 f_9^3))
g_{3\alpha+2}(q)$. -/
theorem gSeries_succ (α : ℕ) :
    gSeries R (α + 1) = X * fSeries R 1 one_ne_zero ^ 3 * fSeries R 18 (NeZero.ne 18) ^ 3 *
      fInvSeries R 2 (NeZero.ne 2) ^ 3 * fInvSeries R 9 (NeZero.ne 9) ^ 3 * gSeries R α := by
  rw [gSeries_eq_fSeries R (α + 1), gSeries_eq_fSeries R α]
  rw [show 3 * (α + 1) + 2 = (3 * α + 2) + 3 by omega,
    show 3 * (α + 1) + 1 = (3 * α + 1) + 3 by omega]
  ring

/-- Base-change compatibility for `gSeries`. -/
@[simp]
theorem map_gSeries {S : Type*} [CommRing S] (φ : R →+* S) (α : ℕ) :
    PowerSeries.map φ (gSeries R α) = gSeries S α := by
  rw [gSeries_def, gSeries_def, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
    PowerSeries.map_X, PowerSeries.map_expand, map_oddColoredPartitionSeries, map_fSeries,
    map_fInvSeries]

end AuxiliarySeries

/-! ### Frobenius Identities Modulo $3$ in `(ZMod 3)⟦X⟧` -/

section FrobeniusModThree

/-- In `(ZMod 3)⟦X⟧`, substituting $q \mapsto q^3$ equals cubing: $f(q^3) = f(q)^3$. -/
theorem expand_three_eq_pow_three (f : (ZMod 3)⟦X⟧) :
    expand 3 (NeZero.ne 3) f = f ^ 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have heq : expand 3 (NeZero.ne 3) f =
      expand (Fintype.card (ZMod 3)) Fintype.card_ne_zero f := by
    ext n
    simp only [PowerSeries.coeff_expand, ZMod.card 3]
  rw [heq, FiniteField.PowerSeries.expand_card, ZMod.card 3]

/-- In `(ZMod 3)⟦X⟧`, substituting $q \mapsto q^9$ equals raising to the ninth power. -/
theorem expand_nine_eq_pow_nine (f : (ZMod 3)⟦X⟧) :
    expand 9 (NeZero.ne 9) f = f ^ 9 := by
  have hmul : expand 9 (NeZero.ne 9) f = expand 3 (NeZero.ne 3) (expand 3 (NeZero.ne 3) f) := by
    ext n
    simpa only [show (3 * 3 : ℕ) = 9 from rfl] using
      congrArg (PowerSeries.coeff n) (PowerSeries.expand_mul 3 (NeZero.ne 3) 3 (NeZero.ne 3) f)
  rw [hmul, expand_three_eq_pow_three, expand_three_eq_pow_three, ← pow_mul]

/-- $f_3 = f_1^3$ in `(ZMod 3)⟦X⟧`. -/
theorem fSeries_three_eq_fSeries_one_cube :
    fSeries (ZMod 3) 3 (NeZero.ne 3) = fSeries (ZMod 3) 1 one_ne_zero ^ 3 := by
  rw [← expand_three_eq_pow_three, expand_fSeries,
    fSeries_congr (ZMod 3) (by decide) _ (NeZero.ne 3)]

/-- $f_6 = f_2^3$ in `(ZMod 3)⟦X⟧`. -/
theorem fSeries_six_eq_fSeries_two_cube :
    fSeries (ZMod 3) 6 (NeZero.ne 6) = fSeries (ZMod 3) 2 (NeZero.ne 2) ^ 3 := by
  rw [← expand_three_eq_pow_three, expand_fSeries,
    fSeries_congr (ZMod 3) (by decide) _ (NeZero.ne 6)]

/-- $f_9 = f_1^9$ in `(ZMod 3)⟦X⟧`. -/
theorem fSeries_nine_eq_fSeries_one_pow_nine :
    fSeries (ZMod 3) 9 (NeZero.ne 9) = fSeries (ZMod 3) 1 one_ne_zero ^ 9 := by
  rw [← expand_nine_eq_pow_nine, expand_fSeries, fSeries_congr (ZMod 3) (by decide) _ (NeZero.ne 9)]

/-- $f_{18} = f_2^9$ in `(ZMod 3)⟦X⟧`. -/
theorem fSeries_eighteen_eq_fSeries_two_pow_nine :
    fSeries (ZMod 3) 18 (NeZero.ne 18) = fSeries (ZMod 3) 2 (NeZero.ne 2) ^ 9 := by
  rw [← expand_nine_eq_pow_nine, expand_fSeries,
    fSeries_congr (ZMod 3) (by decide) _ (NeZero.ne 18)]

/-- $f_3^{-1} = (f_1^{-1})^3$ in `(ZMod 3)⟦X⟧`. -/
theorem fInvSeries_three_eq_fInvSeries_one_cube :
    fInvSeries (ZMod 3) 3 (NeZero.ne 3) = fInvSeries (ZMod 3) 1 one_ne_zero ^ 3 := by
  rw [← expand_three_eq_pow_three, expand_fInvSeries,
    fInvSeries_congr (ZMod 3) (by decide) _ (NeZero.ne 3)]

/-- $f_6^{-1} = (f_2^{-1})^3$ in `(ZMod 3)⟦X⟧`. -/
theorem fInvSeries_six_eq_fInvSeries_two_cube :
    fInvSeries (ZMod 3) 6 (NeZero.ne 6) = fInvSeries (ZMod 3) 2 (NeZero.ne 2) ^ 3 := by
  rw [← expand_three_eq_pow_three, expand_fInvSeries,
    fInvSeries_congr (ZMod 3) (by decide) _ (NeZero.ne 6)]

/-- $f_9^{-1} = (f_1^{-1})^9$ in `(ZMod 3)⟦X⟧`. -/
theorem fInvSeries_nine_eq_fInvSeries_one_pow_nine :
    fInvSeries (ZMod 3) 9 (NeZero.ne 9) = fInvSeries (ZMod 3) 1 one_ne_zero ^ 9 := by
  rw [← expand_nine_eq_pow_nine, expand_fInvSeries,
    fInvSeries_congr (ZMod 3) (by decide) _ (NeZero.ne 9)]

/-- $f_{18}^{-1} = (f_2^{-1})^9$ in `(ZMod 3)⟦X⟧`. -/
theorem fInvSeries_eighteen_eq_fInvSeries_two_pow_nine :
    fInvSeries (ZMod 3) 18 (NeZero.ne 18) = fInvSeries (ZMod 3) 2 (NeZero.ne 2) ^ 9 := by
  rw [← expand_nine_eq_pow_nine, expand_fInvSeries,
    fInvSeries_congr (ZMod 3) (by decide) _ (NeZero.ne 18)]

/-- $F(q^3) = F(q)^3$ in `(ZMod 3)⟦X⟧`. -/
theorem expand_three_bigFSeries :
    expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) = bigFSeries (ZMod 3) ^ 3 :=
  expand_three_eq_pow_three (bigFSeries (ZMod 3))

/-- $F(q^3)^{-1} = F(q)^{-3}$ in `(ZMod 3)⟦X⟧`. -/
theorem expand_three_bigFInvSeries :
    expand 3 (NeZero.ne 3) (bigFInvSeries (ZMod 3)) = bigFInvSeries (ZMod 3) ^ 3 :=
  expand_three_eq_pow_three (bigFInvSeries (ZMod 3))

/-- $H(q) = q F(q^3)$ in `(ZMod 3)⟦X⟧`. -/
theorem hSeries_eq_X_mul_expand_three_bigFSeries :
    hSeries (ZMod 3) = X * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) := by
  rw [hSeries_def, expand_three_bigFSeries]

/-- $H(q)^3 = H(q^3)$ in `(ZMod 3)⟦X⟧`. -/
theorem hSeries_cube_eq_expand_three_hSeries :
    hSeries (ZMod 3) ^ 3 = expand 3 (NeZero.ne 3) (hSeries (ZMod 3)) :=
  (expand_three_eq_pow_three (hSeries (ZMod 3))).symm

/-- $(1 + H(q))^3 = 1 + H(q^3)$ in `(ZMod 3)⟦X⟧`. -/
theorem one_add_hSeries_cube_eq :
    (1 + hSeries (ZMod 3)) ^ 3 = 1 + expand 3 (NeZero.ne 3) (hSeries (ZMod 3)) := by
  rw [← expand_three_eq_pow_three, map_add, map_one]

end FrobeniusModThree

/-! ### Ramanujan's $3$-Dissection of $\varphi(-q)$ -/

section RamanujanPhiThreeDissection

private def zSplitThreeEquiv : ℤ ⊕ ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun m ↦ 3 * m) (Sum.elim (fun m ↦ 3 * m + 1) (fun m ↦ -(3 * m + 1)))
  invFun k :=
    if k % 3 = 0 then Sum.inl (k / 3)
    else if k % 3 = 1 then Sum.inr (Sum.inl (k / 3))
    else Sum.inr (Sum.inr (-(k + 1) / 3))
  left_inv x := by
    rcases x with m | (m | m) <;> dsimp only <;>
      simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp <;> omega
  right_inv k := by
    dsimp only
    split_ifs with h0 h1
    · simp; omega
    · simp; omega
    · simp; omega

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_tri_pred_nat (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]
    exact two_mul_tri_nat m

private lemma negOnePow_sq_nat {R : Type*} [Ring R] (n : ℕ) :
    (-1 : R) ^ (n * n) = (-1 : R) ^ n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : Even ((m + m) * (m + m)) := ⟨2 * m * m, by ring⟩
    have h2 : Even (m + m) := ⟨m, rfl⟩
    rw [h1.neg_one_pow, h2.neg_one_pow]
  · have h1 : Odd ((2 * m + 1) * (2 * m + 1)) := ⟨2 * m * m + 2 * m, by ring⟩
    have h2 : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [h1.neg_one_pow, h2.neg_one_pow]

private lemma neg_X_mul_expand_three_jacobiTerm {R : Type*} [CommRing R] (m : ℤ) :
    -((X : R⟦X⟧) * expand 3 (NeZero.ne 3) (QAnalogue.jacobiTerm (-X ^ 5 : R⟦X⟧) (-X) m)) =
      (3 * m + 1).negOnePow • (X : R⟦X⟧) ^ (3 * m + 1).natAbs ^ 2 := by
  have hneg : ∀ (k : ℤ) (y : R⟦X⟧), k.negOnePow • y = (-1 : R⟦X⟧) ^ k.natAbs * y := fun k y ↦ by
    rw [Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow]
  rw [hneg]
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast]
    have ht1 := two_mul_tri_nat n
    have ht2 := two_mul_tri_pred_nat n
    have hexp_sum : n * (n + 1) / 2 + n * (n - 1) / 2 = n * n := by
      rcases n with _ | k
      · rfl
      · simp only [Nat.add_sub_cancel] at ht2 ⊢
        linarith
    have hq_exp : 5 * (n * (n + 1) / 2) + n * (n - 1) / 2 = 3 * n ^ 2 + 2 * n := by
      rcases n with _ | k
      · rfl
      · simp only [Nat.add_sub_cancel] at ht2 ⊢
        linarith
    have hj : QAnalogue.jacobiTerm (-X ^ 5 : R⟦X⟧) (-X) (n : ℤ) =
        (-1 : R⟦X⟧) ^ n * X ^ (3 * n ^ 2 + 2 * n) := by
      rw [QAnalogue.jacobiTerm_natCast, neg_eq_neg_one_mul (X ^ 5 : R⟦X⟧),
        neg_eq_neg_one_mul (X : R⟦X⟧), mul_pow, mul_pow, ← pow_mul]
      calc ((-1 : R⟦X⟧) ^ (n * (n + 1) / 2) * X ^ (5 * (n * (n + 1) / 2))) *
            ((-1 : R⟦X⟧) ^ (n * (n - 1) / 2) * X ^ (n * (n - 1) / 2))
          = (-1 : R⟦X⟧) ^ (n * (n + 1) / 2 + n * (n - 1) / 2) *
              X ^ (5 * (n * (n + 1) / 2) + n * (n - 1) / 2) := by
            rw [pow_add, pow_add]; ring
        _ = (-1 : R⟦X⟧) ^ n * X ^ (3 * n ^ 2 + 2 * n) := by
            rw [hexp_sum, negOnePow_sq_nat, hq_exp]
    rw [hj, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
    have hnat : (3 * (n : ℤ) + 1).natAbs = 3 * n + 1 := by omega
    rw [hnat]
    have hpar : (-1 : R⟦X⟧) ^ (3 * n + 1) = (-1 : R⟦X⟧) ^ (n + 1) := by
      rw [show 3 * n + 1 = (n + 1) + 2 * n by omega, pow_add, pow_mul, neg_sq]
      simp only [one_pow, mul_one]
    rw [hpar, pow_succ (-1 : R⟦X⟧) n, show (3 * n + 1) ^ 2 = 1 + 3 * (3 * n ^ 2 + 2 * n) by ring,
      pow_add, pow_one]
    ring
  | negSucc n =>
    have ht1 := two_mul_tri_nat n
    have ht2 := two_mul_tri_nat (n + 1)
    rw [show n + 1 + 1 = n + 2 from rfl] at ht2
    have hexp_sum : n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = (n + 1) * (n + 1) := by linarith
    have hq_exp : 5 * (n * (n + 1) / 2) + (n + 1) * (n + 2) / 2 = 3 * n ^ 2 + 4 * n + 1 := by
      linarith
    have hj : QAnalogue.jacobiTerm (-X ^ 5 : R⟦X⟧) (-X) (Int.negSucc n) =
        (-1 : R⟦X⟧) ^ (n + 1) * X ^ (3 * n ^ 2 + 4 * n + 1) := by
      rw [QAnalogue.jacobiTerm_negSucc, neg_eq_neg_one_mul (X ^ 5 : R⟦X⟧),
        neg_eq_neg_one_mul (X : R⟦X⟧), mul_pow, mul_pow, ← pow_mul]
      calc ((-1 : R⟦X⟧) ^ (n * (n + 1) / 2) * X ^ (5 * (n * (n + 1) / 2))) *
            ((-1 : R⟦X⟧) ^ ((n + 1) * (n + 2) / 2) * X ^ ((n + 1) * (n + 2) / 2))
          = (-1 : R⟦X⟧) ^ (n * (n + 1) / 2 + (n + 1) * (n + 2) / 2) *
              X ^ (5 * (n * (n + 1) / 2) + (n + 1) * (n + 2) / 2) := by
            rw [pow_add, pow_add]; ring
        _ = (-1 : R⟦X⟧) ^ (n + 1) * X ^ (3 * n ^ 2 + 4 * n + 1) := by
            rw [hexp_sum, negOnePow_sq_nat, hq_exp]
    rw [hj, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
    have hnat : (3 * Int.negSucc n + 1).natAbs = 3 * n + 2 := by
      rw [Int.negSucc_eq]; omega
    rw [hnat]
    have hpar : (-1 : R⟦X⟧) ^ (3 * n + 2) = (-1 : R⟦X⟧) ^ (n + 2) := by
      rw [show 3 * n + 2 = (n + 2) + 2 * n by omega, pow_add, pow_mul, neg_sq]
      simp only [one_pow, mul_one]
    rw [hpar, pow_succ (-1 : R⟦X⟧) (n + 1),
      show (3 * n + 2) ^ 2 = 1 + 3 * (3 * n ^ 2 + 4 * n + 1) by ring, pow_add, pow_one]
    ring

private lemma rescale_neg_one_ramanujanPhi_three_dissection {R : Type*} [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] :
    PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R) =
      expand 9 (NeZero.ne 9) (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R)) -
        2 * X * expand 3 (NeZero.ne 3) (∑' m : ℤ, QAnalogue.jacobiTerm (-X ^ 5 : R⟦X⟧) (-X) m) := by
  set S : R⟦X⟧ := PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R)
  set T : R⟦X⟧ := ∑' m : ℤ, QAnalogue.jacobiTerm (-X ^ 5 : R⟦X⟧) (-X) m
  let f : ℤ → R⟦X⟧ := fun k ↦ k.negOnePow • (X : R⟦X⟧) ^ k.natAbs ^ 2
  have hf : HasSum f S := PowerSeries.hasSum_rescale_neg_one_ramanujanPhi
  have hT : HasSum (QAnalogue.jacobiTerm (-X ^ 5 : R⟦X⟧) (-X)) T :=
    (PowerSeries.summable_jacobiTerm (by simp) (by simp)).hasSum
  have hpow : ∀ k : ℤ, k.negOnePow • (X : R⟦X⟧) ^ k.natAbs ^ 2 =
      (-1 : R⟦X⟧) ^ k.natAbs * (X : R⟦X⟧) ^ k.natAbs ^ 2 := fun k ↦ by
    rw [Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow]
  have h0_raw : HasSum (fun m : ℤ ↦ expand 9 (NeZero.ne 9) (f m)) (expand 9 (NeZero.ne 9) S) :=
    PowerSeries.hasSum_expand hf 9 (NeZero.ne 9)
  have h0 : HasSum (fun m : ℤ ↦ f (3 * m)) (expand 9 (NeZero.ne 9) S) := by
    refine h0_raw.congr_fun fun m ↦ ?_
    dsimp [f]
    rw [hpow, hpow, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
    have hnat : (3 * m).natAbs = 3 * m.natAbs := by omega
    rw [hnat]
    congr 1
    · rw [show 3 * m.natAbs = m.natAbs + 2 * m.natAbs by omega, pow_add, pow_mul, neg_sq]
      simp only [one_pow, mul_one]
    · congr 1
      ring
  have h1_raw : HasSum (fun m : ℤ ↦
      -(X * expand 3 (NeZero.ne 3) (QAnalogue.jacobiTerm (-X ^ 5 : R⟦X⟧) (-X) m)))
      (-(X * expand 3 (NeZero.ne 3) T)) :=
    ((PowerSeries.hasSum_expand hT 3 (NeZero.ne 3)).mul_left X).neg
  have h1 : HasSum (fun m : ℤ ↦ f (3 * m + 1)) (-(X * expand 3 (NeZero.ne 3) T)) :=
    h1_raw.congr_fun fun m ↦ (neg_X_mul_expand_three_jacobiTerm m).symm
  have h2 : HasSum (fun m : ℤ ↦ f (-(3 * m + 1))) (-(X * expand 3 (NeZero.ne 3) T)) := by
    refine h1.congr_fun fun m ↦ ?_
    dsimp [f]
    rw [Int.negOnePow_neg, Int.natAbs_neg]
  have h12 : HasSum (Sum.elim (fun m : ℤ ↦ f (3 * m + 1)) (fun m : ℤ ↦ f (-(3 * m + 1))))
      (-(X * expand 3 (NeZero.ne 3) T) + -(X * expand 3 (NeZero.ne 3) T)) :=
    HasSum.sum
      (f := Sum.elim (fun m : ℤ ↦ f (3 * m + 1)) (fun m : ℤ ↦ f (-(3 * m + 1)))) h1 h2
  have h012 : HasSum (Sum.elim (fun m : ℤ ↦ f (3 * m))
        (Sum.elim (fun m : ℤ ↦ f (3 * m + 1)) (fun m : ℤ ↦ f (-(3 * m + 1)))))
      (expand 9 (NeZero.ne 9) S +
        (-(X * expand 3 (NeZero.ne 3) T) + -(X * expand 3 (NeZero.ne 3) T))) :=
    HasSum.sum (f := Sum.elim (fun m : ℤ ↦ f (3 * m))
      (Sum.elim (fun m : ℤ ↦ f (3 * m + 1)) (fun m : ℤ ↦ f (-(3 * m + 1))))) h0 h12
  have hsum_all : HasSum (f ∘ zSplitThreeEquiv)
      (expand 9 (NeZero.ne 9) S +
        (-(X * expand 3 (NeZero.ne 3) T) + -(X * expand 3 (NeZero.ne 3) T))) :=
    h012.congr_fun fun x ↦ by rcases x with m | (m | m) <;> rfl
  have hsum_f : HasSum f (expand 9 (NeZero.ne 9) S +
      (-(X * expand 3 (NeZero.ne 3) T) + -(X * expand 3 (NeZero.ne 3) T))) :=
    (zSplitThreeEquiv.hasSum_iff (f := f)).mp hsum_all
  calc S = expand 9 (NeZero.ne 9) S +
        (-(X * expand 3 (NeZero.ne 3) T) + -(X * expand 3 (NeZero.ne 3) T)) :=
      hf.unique hsum_f
    _ = expand 9 (NeZero.ne 9) S - 2 * X * expand 3 (NeZero.ne 3) T := by ring

private lemma rescale_neg_one_ramanujanPhi_mul_fSeries_two {R : Type*} [CommRing R] :
    PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R) * fSeries R 2 (NeZero.ne 2) =
      fSeries R 1 one_ne_zero ^ 2 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  rw [PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod, fSeries_def, fSeries_def,
    PowerSeries.expand_one_apply]
  calc ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
        expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R)
      = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 := by ring
    _ = pentagonalSeries R ^ 2 := by rw [PowerSeries.tprod_one_sub_odd_mul_expand_two]

private lemma tsum_jacobiTerm_neg_X_pow_five_mul {R : Type*} [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] :
    (∑' m : ℤ, QAnalogue.jacobiTerm (-X ^ 5 : R⟦X⟧) (-X) m) * fSeries R 2 (NeZero.ne 2) *
        fSeries R 3 (NeZero.ne 3) =
      fSeries R 1 one_ne_zero * fSeries R 6 (NeZero.ne 6) ^ 2 := by
  have hjtp := PowerSeries.jacobi_triple_product (a := (-X ^ 5 : R⟦X⟧)) (b := -X)
    (by simp) (by simp)
  have hab : (-X ^ 5 : R⟦X⟧) * (-X) = X ^ 6 := by ring
  rw [hab] at hjtp
  have hP6 : (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 6) ^ (n + 1))) = fSeries R 6 (NeZero.ne 6) := by
    rw [fSeries_def, PowerSeries.expand_pentagonalSeries_eq_tprod (NeZero.ne 6)]
    congr 1
    funext n
    rw [← pow_mul]
  have hP65 : (∏' n : ℕ, (1 + (-X ^ 5 : R⟦X⟧) * ((X : R⟦X⟧) ^ 6) ^ n)) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 5)) := by
    congr 1
    funext n
    rw [← pow_mul, neg_mul, ← pow_add, add_comm 5, ← sub_eq_add_neg]
  have hP61 : (∏' n : ℕ, (1 + (-X : R⟦X⟧) * ((X : R⟦X⟧) ^ 6) ^ n)) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 1)) := by
    congr 1
    funext n
    rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg]
  rw [hP6, hP65, hP61] at hjtp
  have hdvd_odd : ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (X : R⟦X⟧) ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (2 * i + 1)) - 1 := fun d ↦
    ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))⟩
  have hodd_split := PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 3) hdvd_odd
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hodd_split
  have hodd_multi : Multipliable (fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * n + 1))) :=
    (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
      fun d i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧)
          (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega))).multipliable
  have hmid : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (3 * n + 1) + 1))) =
      expand 3 (NeZero.ne 3) (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) := by
    rw [PowerSeries.expand_tprod hodd_multi 3 (NeZero.ne 3)]
    congr 1
    funext n
    rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
    congr 2
    omega
  have hr0 : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (3 * n + 0) + 1))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 1)) := by
    congr 1; funext n; congr 2; omega
  have hr2 : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (3 * n + 2) + 1))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 5)) := by
    congr 1; funext n; congr 2; omega
  rw [hmid, hr0, hr2] at hodd_split
  have hf3 : expand 3 (NeZero.ne 3) (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
      fSeries R 6 (NeZero.ne 6) = fSeries R 3 (NeZero.ne 3) := by
    have h := congrArg (expand 3 (NeZero.ne 3))
      (PowerSeries.tprod_one_sub_odd_mul_expand_two (R := R))
    rw [map_mul, ← PowerSeries.expand_mul, ← fSeries_def, ← fSeries_def] at h
    simpa only [fSeries_congr R (by decide : 3 * 2 = 6) _ (NeZero.ne 6)] using h
  have hf1 : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * fSeries R 2 (NeZero.ne 2) =
      fSeries R 1 one_ne_zero := by
    rw [fSeries_def, fSeries_def, PowerSeries.expand_one_apply]
    exact PowerSeries.tprod_one_sub_odd_mul_expand_two
  calc (∑' m : ℤ, QAnalogue.jacobiTerm (-X ^ 5 : R⟦X⟧) (-X) m) * fSeries R 2 (NeZero.ne 2) *
        fSeries R 3 (NeZero.ne 3)
      = (fSeries R 6 (NeZero.ne 6) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 5))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 1)))) * fSeries R 2 (NeZero.ne 2) *
          (expand 3 (NeZero.ne 3) (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
            fSeries R 6 (NeZero.ne 6)) := by
          rw [← hjtp, ← hf3]
    _ = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 1))) *
          expand 3 (NeZero.ne 3) (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 5)))) *
          fSeries R 2 (NeZero.ne 2) * fSeries R 6 (NeZero.ne 6) ^ 2 := by ring
    _ = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * fSeries R 2 (NeZero.ne 2)) *
          fSeries R 6 (NeZero.ne 6) ^ 2 := by rw [← hodd_split]
    _ = fSeries R 1 one_ne_zero * fSeries R 6 (NeZero.ne 6) ^ 2 := by rw [hf1]

/-- Denominator-free $3$-dissection of $\varphi(-q) = f_1^2 / f_2$ over any commutative ring `R`:
$f_1^2 f_6 f_9 f_{18} = f_9^3 f_2 f_6 - 2 q f_2 f_3 f_{18}^3$. -/
theorem fSeries_one_sq_mul_fSeries_six_mul_fSeries_nine_mul_fSeries_eighteen
    (R : Type*) [CommRing R] :
    fSeries R 1 one_ne_zero ^ 2 * fSeries R 6 (NeZero.ne 6) * fSeries R 9 (NeZero.ne 9) *
        fSeries R 18 (NeZero.ne 18) =
      fSeries R 9 (NeZero.ne 9) ^ 3 * fSeries R 2 (NeZero.ne 2) * fSeries R 6 (NeZero.ne 6) -
        2 * X * fSeries R 2 (NeZero.ne 2) * fSeries R 3 (NeZero.ne 3) *
          fSeries R 18 (NeZero.ne 18) ^ 3 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hdis := rescale_neg_one_ramanujanPhi_three_dissection (R := R)
  have hmul := congrArg
    (fun s ↦ s * fSeries R 2 (NeZero.ne 2) * fSeries R 6 (NeZero.ne 6) *
      fSeries R 9 (NeZero.ne 9) * fSeries R 18 (NeZero.ne 18)) hdis
  have hlhs : PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R) * fSeries R 2 (NeZero.ne 2) *
      fSeries R 6 (NeZero.ne 6) * fSeries R 9 (NeZero.ne 9) * fSeries R 18 (NeZero.ne 18) =
      fSeries R 1 one_ne_zero ^ 2 * fSeries R 6 (NeZero.ne 6) * fSeries R 9 (NeZero.ne 9) *
        fSeries R 18 (NeZero.ne 18) := by
    rw [rescale_neg_one_ramanujanPhi_mul_fSeries_two]
  have hr1 : expand 9 (NeZero.ne 9) (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R)) *
      fSeries R 18 (NeZero.ne 18) = fSeries R 9 (NeZero.ne 9) ^ 2 := by
    have h9 := congrArg (expand 9 (NeZero.ne 9))
      (rescale_neg_one_ramanujanPhi_mul_fSeries_two (R := R))
    rw [map_mul, map_pow, expand_fSeries R (NeZero.ne 9) (NeZero.ne 2),
      expand_fSeries R (NeZero.ne 9) one_ne_zero] at h9
    simpa only [fSeries_congr R (by decide : 9 * 2 = 18) _ (NeZero.ne 18),
      fSeries_congr R (by decide : 9 * 1 = 9) _ (NeZero.ne 9)] using h9
  have hr2 : expand 3 (NeZero.ne 3)
        (∑' m : ℤ, QAnalogue.jacobiTerm (-X ^ 5 : R⟦X⟧) (-X) m) *
      fSeries R 6 (NeZero.ne 6) * fSeries R 9 (NeZero.ne 9) =
      fSeries R 3 (NeZero.ne 3) * fSeries R 18 (NeZero.ne 18) ^ 2 := by
    have h3 := congrArg (expand 3 (NeZero.ne 3)) (tsum_jacobiTerm_neg_X_pow_five_mul (R := R))
    rw [map_mul, map_mul, map_mul, map_pow,
      expand_fSeries R (NeZero.ne 3) (NeZero.ne 2), expand_fSeries R (NeZero.ne 3) (NeZero.ne 3),
      expand_fSeries R (NeZero.ne 3) one_ne_zero, expand_fSeries R (NeZero.ne 3) (NeZero.ne 6)]
      at h3
    simpa only [fSeries_congr R (by decide : 3 * 2 = 6) _ (NeZero.ne 6),
      fSeries_congr R (by decide : 3 * 3 = 9) _ (NeZero.ne 9),
      fSeries_congr R (by decide : 3 * 1 = 3) _ (NeZero.ne 3),
      fSeries_congr R (by decide : 3 * 6 = 18) _ (NeZero.ne 18)] using h3
  rw [hlhs, sub_mul, sub_mul, sub_mul, sub_mul] at hmul
  have hr1' : expand 9 (NeZero.ne 9) (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R)) *
      fSeries R 2 (NeZero.ne 2) * fSeries R 6 (NeZero.ne 6) * fSeries R 9 (NeZero.ne 9) *
      fSeries R 18 (NeZero.ne 18) =
      fSeries R 9 (NeZero.ne 9) ^ 3 * fSeries R 2 (NeZero.ne 2) * fSeries R 6 (NeZero.ne 6) := by
    calc expand 9 (NeZero.ne 9) (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R)) *
          fSeries R 2 (NeZero.ne 2) * fSeries R 6 (NeZero.ne 6) * fSeries R 9 (NeZero.ne 9) *
          fSeries R 18 (NeZero.ne 18)
        = (expand 9 (NeZero.ne 9) (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R)) *
            fSeries R 18 (NeZero.ne 18)) * fSeries R 9 (NeZero.ne 9) * fSeries R 2 (NeZero.ne 2) *
            fSeries R 6 (NeZero.ne 6) := by ring
      _ = fSeries R 9 (NeZero.ne 9) ^ 3 * fSeries R 2 (NeZero.ne 2) *
            fSeries R 6 (NeZero.ne 6) := by rw [hr1]; ring
  have hr2' : 2 * X * expand 3 (NeZero.ne 3)
        (∑' m : ℤ, QAnalogue.jacobiTerm (-X ^ 5 : R⟦X⟧) (-X) m) *
      fSeries R 2 (NeZero.ne 2) * fSeries R 6 (NeZero.ne 6) * fSeries R 9 (NeZero.ne 9) *
      fSeries R 18 (NeZero.ne 18) =
      2 * X * fSeries R 2 (NeZero.ne 2) * fSeries R 3 (NeZero.ne 3) *
        fSeries R 18 (NeZero.ne 18) ^ 3 := by
    calc 2 * X * expand 3 (NeZero.ne 3)
            (∑' m : ℤ, QAnalogue.jacobiTerm (-X ^ 5 : R⟦X⟧) (-X) m) *
          fSeries R 2 (NeZero.ne 2) * fSeries R 6 (NeZero.ne 6) * fSeries R 9 (NeZero.ne 9) *
          fSeries R 18 (NeZero.ne 18)
        = 2 * X * fSeries R 2 (NeZero.ne 2) * (expand 3 (NeZero.ne 3)
            (∑' m : ℤ, QAnalogue.jacobiTerm (-X ^ 5 : R⟦X⟧) (-X) m) *
            fSeries R 6 (NeZero.ne 6) * fSeries R 9 (NeZero.ne 9)) *
            fSeries R 18 (NeZero.ne 18) := by ring
      _ = 2 * X * fSeries R 2 (NeZero.ne 2) * fSeries R 3 (NeZero.ne 3) *
            fSeries R 18 (NeZero.ne 18) ^ 3 := by rw [hr2]; ring
  rw [hr1', hr2'] at hmul
  exact hmul

/-- Ramanujan's $3$-dissection of $\varphi(-q) = f_1^2 / f_2$:
$f_1^2 / f_2 = f_9^2 / f_{18} - 2 q f_3 f_{18}^2 / (f_6 f_9)$ over any commutative ring `R`. -/
theorem fSeries_one_sq_mul_fInvSeries_two_eq (R : Type*) [CommRing R] :
    fSeries R 1 one_ne_zero ^ 2 * fInvSeries R 2 (NeZero.ne 2) =
      fSeries R 9 (NeZero.ne 9) ^ 2 * fInvSeries R 18 (NeZero.ne 18) -
        2 * X * fSeries R 3 (NeZero.ne 3) * fSeries R 18 (NeZero.ne 18) ^ 2 *
          fInvSeries R 6 (NeZero.ne 6) * fInvSeries R 9 (NeZero.ne 9) := by
  have h := congrArg
    (fun s ↦ s * fInvSeries R 2 (NeZero.ne 2) * fInvSeries R 6 (NeZero.ne 6) *
      fInvSeries R 9 (NeZero.ne 9) * fInvSeries R 18 (NeZero.ne 18))
    (fSeries_one_sq_mul_fSeries_six_mul_fSeries_nine_mul_fSeries_eighteen R)
  have hlhs : fSeries R 1 one_ne_zero ^ 2 * fSeries R 6 (NeZero.ne 6) *
      fSeries R 9 (NeZero.ne 9) * fSeries R 18 (NeZero.ne 18) *
      fInvSeries R 2 (NeZero.ne 2) * fInvSeries R 6 (NeZero.ne 6) *
      fInvSeries R 9 (NeZero.ne 9) * fInvSeries R 18 (NeZero.ne 18) =
      fSeries R 1 one_ne_zero ^ 2 * fInvSeries R 2 (NeZero.ne 2) := by
    calc _ = fSeries R 1 one_ne_zero ^ 2 * fInvSeries R 2 (NeZero.ne 2) *
          ((fSeries R 6 (NeZero.ne 6) * fInvSeries R 6 (NeZero.ne 6)) *
            (fSeries R 9 (NeZero.ne 9) * fInvSeries R 9 (NeZero.ne 9)) *
            (fSeries R 18 (NeZero.ne 18) * fInvSeries R 18 (NeZero.ne 18))) := by ring
      _ = fSeries R 1 one_ne_zero ^ 2 * fInvSeries R 2 (NeZero.ne 2) := by
          rw [fSeries_mul_fInvSeries, fSeries_mul_fInvSeries, fSeries_mul_fInvSeries,
            mul_one, mul_one, mul_one]
  have hr1 : fSeries R 9 (NeZero.ne 9) ^ 3 * fSeries R 2 (NeZero.ne 2) *
      fSeries R 6 (NeZero.ne 6) * fInvSeries R 2 (NeZero.ne 2) *
      fInvSeries R 6 (NeZero.ne 6) * fInvSeries R 9 (NeZero.ne 9) *
      fInvSeries R 18 (NeZero.ne 18) =
      fSeries R 9 (NeZero.ne 9) ^ 2 * fInvSeries R 18 (NeZero.ne 18) := by
    calc _ = fSeries R 9 (NeZero.ne 9) ^ 2 * fInvSeries R 18 (NeZero.ne 18) *
          ((fSeries R 9 (NeZero.ne 9) * fInvSeries R 9 (NeZero.ne 9)) *
            (fSeries R 2 (NeZero.ne 2) * fInvSeries R 2 (NeZero.ne 2)) *
            (fSeries R 6 (NeZero.ne 6) * fInvSeries R 6 (NeZero.ne 6))) := by ring
      _ = fSeries R 9 (NeZero.ne 9) ^ 2 * fInvSeries R 18 (NeZero.ne 18) := by
          rw [fSeries_mul_fInvSeries, fSeries_mul_fInvSeries, fSeries_mul_fInvSeries,
            mul_one, mul_one, mul_one]
  have hr2 : 2 * X * fSeries R 2 (NeZero.ne 2) * fSeries R 3 (NeZero.ne 3) *
      fSeries R 18 (NeZero.ne 18) ^ 3 * fInvSeries R 2 (NeZero.ne 2) *
      fInvSeries R 6 (NeZero.ne 6) * fInvSeries R 9 (NeZero.ne 9) *
      fInvSeries R 18 (NeZero.ne 18) =
      2 * X * fSeries R 3 (NeZero.ne 3) * fSeries R 18 (NeZero.ne 18) ^ 2 *
        fInvSeries R 6 (NeZero.ne 6) * fInvSeries R 9 (NeZero.ne 9) := by
    calc _ = 2 * X * fSeries R 3 (NeZero.ne 3) * fSeries R 18 (NeZero.ne 18) ^ 2 *
          fInvSeries R 6 (NeZero.ne 6) * fInvSeries R 9 (NeZero.ne 9) *
          ((fSeries R 2 (NeZero.ne 2) * fInvSeries R 2 (NeZero.ne 2)) *
            (fSeries R 18 (NeZero.ne 18) * fInvSeries R 18 (NeZero.ne 18))) := by ring
      _ = 2 * X * fSeries R 3 (NeZero.ne 3) * fSeries R 18 (NeZero.ne 18) ^ 2 *
          fInvSeries R 6 (NeZero.ne 6) * fInvSeries R 9 (NeZero.ne 9) := by
          rw [fSeries_mul_fInvSeries, fSeries_mul_fInvSeries, mul_one, mul_one]
  rw [hlhs, sub_mul, sub_mul, sub_mul, sub_mul, hr1, hr2] at h
  exact h

/-- Characteristic-free $g_2(q)$ identity:
$g_2(q) = f_1^2 f_{18} / (f_2 f_9^2) = 1 - 2 q f_3 f_{18}^3 / (f_6 f_9^3)$. -/
theorem gSeries_zero_eq (R : Type*) [CommRing R] :
    gSeries R 0 = 1 - 2 * X * fSeries R 3 (NeZero.ne 3) * fSeries R 18 (NeZero.ne 18) ^ 3 *
      fInvSeries R 6 (NeZero.ne 6) * fInvSeries R 9 (NeZero.ne 9) ^ 3 := by
  have h := congrArg
    (fun s ↦ s * fSeries R 18 (NeZero.ne 18) * fInvSeries R 9 (NeZero.ne 9) ^ 2)
    (fSeries_one_sq_mul_fInvSeries_two_eq R)
  have hlhs : fSeries R 1 one_ne_zero ^ 2 * fInvSeries R 2 (NeZero.ne 2) *
      fSeries R 18 (NeZero.ne 18) * fInvSeries R 9 (NeZero.ne 9) ^ 2 = gSeries R 0 := by
    rw [gSeries_zero]
    ring
  have hr1 : fSeries R 9 (NeZero.ne 9) ^ 2 * fInvSeries R 18 (NeZero.ne 18) *
      fSeries R 18 (NeZero.ne 18) * fInvSeries R 9 (NeZero.ne 9) ^ 2 = 1 := by
    calc _ = (fSeries R 9 (NeZero.ne 9) * fInvSeries R 9 (NeZero.ne 9)) ^ 2 *
          (fInvSeries R 18 (NeZero.ne 18) * fSeries R 18 (NeZero.ne 18)) := by ring
      _ = 1 := by rw [fSeries_mul_fInvSeries, fInvSeries_mul_fSeries, one_pow, mul_one]
  have hr2 : 2 * X * fSeries R 3 (NeZero.ne 3) * fSeries R 18 (NeZero.ne 18) ^ 2 *
      fInvSeries R 6 (NeZero.ne 6) * fInvSeries R 9 (NeZero.ne 9) *
      fSeries R 18 (NeZero.ne 18) * fInvSeries R 9 (NeZero.ne 9) ^ 2 =
      2 * X * fSeries R 3 (NeZero.ne 3) * fSeries R 18 (NeZero.ne 18) ^ 3 *
        fInvSeries R 6 (NeZero.ne 6) * fInvSeries R 9 (NeZero.ne 9) ^ 3 := by
    ring
  rw [hlhs, sub_mul, sub_mul, hr1, hr2] at h
  exact h

end RamanujanPhiThreeDissection

/-! ### Hauptmodul Relation and $3$-Dissections Modulo $3$ -/

section HauptmodulAndDissectionsModThree

/-- Base case modulo $3$: $g_2(q) = 1 + H(q)$ in `(ZMod 3)⟦X⟧`. -/
theorem gSeries_zero_mod_three : gSeries (ZMod 3) 0 = 1 + hSeries (ZMod 3) := by
  rw [gSeries_zero_eq, fSeries_three_eq_fSeries_one_cube, fSeries_eighteen_eq_fSeries_two_pow_nine,
    fInvSeries_six_eq_fInvSeries_two_cube, fInvSeries_nine_eq_fInvSeries_one_pow_nine,
    hSeries_eq_X_mul_fSeries_pow]
  have hneg2 : (-2 : (ZMod 3)⟦X⟧) = 1 := by
    rw [← map_ofNat (PowerSeries.C (R := ZMod 3)) 2, ← map_neg,
      show (-2 : ZMod 3) = 1 by decide, map_one]
  calc 1 - 2 * X * fSeries (ZMod 3) 1 one_ne_zero ^ 3 *
        (fSeries (ZMod 3) 2 (NeZero.ne 2) ^ 9) ^ 3 *
        fInvSeries (ZMod 3) 2 (NeZero.ne 2) ^ 3 *
        (fInvSeries (ZMod 3) 1 one_ne_zero ^ 9) ^ 3
      = 1 + (-2 : (ZMod 3)⟦X⟧) * X *
          (fSeries (ZMod 3) 1 one_ne_zero * fInvSeries (ZMod 3) 1 one_ne_zero) ^ 3 *
          (fSeries (ZMod 3) 2 (NeZero.ne 2) * fInvSeries (ZMod 3) 2 (NeZero.ne 2)) ^ 3 *
          fSeries (ZMod 3) 2 (NeZero.ne 2) ^ 24 * fInvSeries (ZMod 3) 1 one_ne_zero ^ 24 := by
          ring
    _ = 1 + X * fSeries (ZMod 3) 2 (NeZero.ne 2) ^ 24 * fInvSeries (ZMod 3) 1 one_ne_zero ^ 24 := by
          rw [hneg2, fSeries_mul_fInvSeries, fSeries_mul_fInvSeries, one_pow, one_mul, mul_one,
            mul_one]

/-- Inductive step modulo $3$: $g_{3(\alpha+1)+2}(q) = H(q) g_{3\alpha+2}(q)$ in `(ZMod 3)⟦X⟧`.
-/
theorem gSeries_succ_mod_three (α : ℕ) :
    gSeries (ZMod 3) (α + 1) = hSeries (ZMod 3) * gSeries (ZMod 3) α := by
  rw [gSeries_succ, fSeries_eighteen_eq_fSeries_two_pow_nine,
    fInvSeries_nine_eq_fInvSeries_one_pow_nine, hSeries_eq_X_mul_fSeries_pow]
  have hfac : X * fSeries (ZMod 3) 1 one_ne_zero ^ 3 *
      (fSeries (ZMod 3) 2 (NeZero.ne 2) ^ 9) ^ 3 * fInvSeries (ZMod 3) 2 (NeZero.ne 2) ^ 3 *
      (fInvSeries (ZMod 3) 1 one_ne_zero ^ 9) ^ 3 =
      X * fSeries (ZMod 3) 2 (NeZero.ne 2) ^ 24 * fInvSeries (ZMod 3) 1 one_ne_zero ^ 24 := by
    calc _ = X * fSeries (ZMod 3) 2 (NeZero.ne 2) ^ 24 * fInvSeries (ZMod 3) 1 one_ne_zero ^ 24 *
          ((fSeries (ZMod 3) 1 one_ne_zero * fInvSeries (ZMod 3) 1 one_ne_zero) ^ 3 *
            (fSeries (ZMod 3) 2 (NeZero.ne 2) * fInvSeries (ZMod 3) 2 (NeZero.ne 2)) ^ 3) := by
          ring
      _ = X * fSeries (ZMod 3) 2 (NeZero.ne 2) ^ 24 * fInvSeries (ZMod 3) 1 one_ne_zero ^ 24 := by
          rw [fSeries_mul_fInvSeries, fSeries_mul_fInvSeries, one_pow, mul_one, mul_one]
  rw [hfac]

/-- Hauptmodul relation for $g_{3\alpha+2}(q)$ modulo $3$:
$g_{3\alpha+2}(q) = (1 + H(q)) H(q)^\alpha$ in `(ZMod 3)⟦X⟧`. -/
theorem gSeries_mod_three (α : ℕ) :
    gSeries (ZMod 3) α = (1 + hSeries (ZMod 3)) * hSeries (ZMod 3) ^ α := by
  induction α with
  | zero => simp [gSeries_zero_mod_three]
  | succ α ih =>
    rw [gSeries_succ_mod_three, ih]
    ring

/-- Denominator-free generating-series congruence for $\phi_{3\alpha+2}(q)$ modulo $3$:
$\phi_{3\alpha+2}(q) F(q^3)^\alpha (1 + H(q)) = \phi_{3\alpha+2}(q^9)$ in `(ZMod 3)⟦X⟧`. -/
theorem oddColoredPartitionSeries_mul_expand_bigFSeries_pow_mul_one_add_hSeries (α : ℕ) :
    oddColoredPartitionSeries (ZMod 3) (3 * α + 2) *
        expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) ^ α * (1 + hSeries (ZMod 3)) =
      expand 9 (NeZero.ne 9) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) := by
  refine mul_X_pow_cancel (m := α) ?_
  have h1 := gSeries_mul_phi (ZMod 3) α
  rw [gSeries_mod_three, hSeries_eq_X_mul_expand_three_bigFSeries, mul_pow] at h1
  rw [hSeries_eq_X_mul_expand_three_bigFSeries, ← h1]
  ring

/-- Generating-series congruence for $\phi_{3\alpha+2}(q)$ modulo $3$:
$\phi_{3\alpha+2}(q) = \phi_{3\alpha+2}(q^9) F(q^3)^{-\alpha} (1 + H(q))^{-1}$ in
`(ZMod 3)⟦X⟧`. -/
theorem oddColoredPartitionSeries_mod_three (α : ℕ) :
    oddColoredPartitionSeries (ZMod 3) (3 * α + 2) =
      expand 9 (NeZero.ne 9) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) *
        expand 3 (NeZero.ne 3) (bigFInvSeries (ZMod 3)) ^ α *
        Ring.inverse (1 + hSeries (ZMod 3)) := by
  have h := congrArg
    (fun s ↦ s * expand 3 (NeZero.ne 3) (bigFInvSeries (ZMod 3)) ^ α *
      Ring.inverse (1 + hSeries (ZMod 3)))
    (oddColoredPartitionSeries_mul_expand_bigFSeries_pow_mul_one_add_hSeries α)
  have hF : expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) *
      expand 3 (NeZero.ne 3) (bigFInvSeries (ZMod 3)) = 1 := by
    rw [← map_mul, bigFSeries_mul_bigFInvSeries, map_one]
  have hH : (1 + hSeries (ZMod 3)) * Ring.inverse (1 + hSeries (ZMod 3)) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_add_hSeries (ZMod 3))
  calc oddColoredPartitionSeries (ZMod 3) (3 * α + 2)
      = oddColoredPartitionSeries (ZMod 3) (3 * α + 2) *
          ((expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) *
              expand 3 (NeZero.ne 3) (bigFInvSeries (ZMod 3))) ^ α *
            ((1 + hSeries (ZMod 3)) * Ring.inverse (1 + hSeries (ZMod 3)))) := by
          rw [hF, hH, one_pow, mul_one, mul_one]
    _ = oddColoredPartitionSeries (ZMod 3) (3 * α + 2) *
          expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) ^ α * (1 + hSeries (ZMod 3)) *
          expand 3 (NeZero.ne 3) (bigFInvSeries (ZMod 3)) ^ α *
          Ring.inverse (1 + hSeries (ZMod 3)) := by ring
    _ = expand 9 (NeZero.ne 9) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) *
          expand 3 (NeZero.ne 3) (bigFInvSeries (ZMod 3)) ^ α *
          Ring.inverse (1 + hSeries (ZMod 3)) := h

/-- $3$-dissection of $(1 + H(q))^{-1}$ in `(ZMod 3)⟦X⟧`:
$(1 + H(q))^{-1} = (1 + H(q^3))^{-1} (1 - q F(q^3) + q^2 F(q^3)^2)$. -/
theorem ringInverse_one_add_hSeries_three_dissection :
    Ring.inverse (1 + hSeries (ZMod 3)) =
      Ring.inverse (1 + expand 3 (NeZero.ne 3) (hSeries (ZMod 3))) *
        (1 - X * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) +
          X ^ 2 * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) ^ 2) := by
  have hmul : (1 + hSeries (ZMod 3)) *
      (1 - X * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) +
        X ^ 2 * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) ^ 2) =
      1 + expand 3 (NeZero.ne 3) (hSeries (ZMod 3)) := by
    rw [← hSeries_cube_eq_expand_three_hSeries, hSeries_eq_X_mul_expand_three_bigFSeries]
    ring
  have h1 := Ring.inverse_mul_cancel _ (isUnit_one_add_hSeries (ZMod 3))
  have h2 := Ring.mul_inverse_cancel _ (isUnit_one_add_expand_hSeries (ZMod 3) (NeZero.ne 3))
  calc Ring.inverse (1 + hSeries (ZMod 3))
      = Ring.inverse (1 + hSeries (ZMod 3)) *
          ((1 + expand 3 (NeZero.ne 3) (hSeries (ZMod 3))) *
            Ring.inverse (1 + expand 3 (NeZero.ne 3) (hSeries (ZMod 3)))) := by
          rw [h2, mul_one]
    _ = Ring.inverse (1 + expand 3 (NeZero.ne 3) (hSeries (ZMod 3))) *
          ((Ring.inverse (1 + hSeries (ZMod 3)) * (1 + hSeries (ZMod 3))) *
            (1 - X * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) +
              X ^ 2 * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) ^ 2)) := by
          rw [← hmul]; ring
    _ = Ring.inverse (1 + expand 3 (NeZero.ne 3) (hSeries (ZMod 3))) *
          (1 - X * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) +
            X ^ 2 * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) ^ 2) := by
          rw [h1, one_mul]

/-- $3$-dissection of $(1 + H(q))^{-1}$ with `expand 3` pushed out of `Ring.inverse` and `^ 2`. -/
theorem ringInverse_one_add_hSeries_three_dissection' :
    Ring.inverse (1 + hSeries (ZMod 3)) =
      expand 3 (NeZero.ne 3) (Ring.inverse (1 + hSeries (ZMod 3))) *
        (1 - X * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) +
          X ^ 2 * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3) ^ 2)) := by
  nth_rw 1 [ringInverse_one_add_hSeries_three_dissection]
  rw [show 1 + expand 3 (NeZero.ne 3) (hSeries (ZMod 3)) =
      expand 3 (NeZero.ne 3) (1 + hSeries (ZMod 3)) by rw [map_add, map_one],
    ringInverse_expand (ZMod 3) (NeZero.ne 3) (isUnit_one_add_hSeries (ZMod 3)), map_pow]

/-- $3$-dissection of $(1 + H(q))^{-2}$ in `(ZMod 3)⟦X⟧`:
$\mathrm{Ring.inverse} ((1 + H(q))^2) = (1 + H(q^3))^{-1} (1 + q F(q^3))$. -/
theorem ringInverse_one_add_hSeries_pow_two_three_dissection :
    Ring.inverse ((1 + hSeries (ZMod 3)) ^ 2) =
      Ring.inverse (1 + expand 3 (NeZero.ne 3) (hSeries (ZMod 3))) *
        (1 + X * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3))) := by
  have hmul : (1 + hSeries (ZMod 3)) ^ 2 * (1 + X * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3))) =
      1 + expand 3 (NeZero.ne 3) (hSeries (ZMod 3)) := by
    rw [← hSeries_eq_X_mul_expand_three_bigFSeries, ← one_add_hSeries_cube_eq]
    ring
  have h1 : Ring.inverse ((1 + hSeries (ZMod 3)) ^ 2) * (1 + hSeries (ZMod 3)) ^ 2 = 1 :=
    Ring.inverse_mul_cancel _ ((isUnit_one_add_hSeries (ZMod 3)).pow 2)
  have h2 := Ring.mul_inverse_cancel _ (isUnit_one_add_expand_hSeries (ZMod 3) (NeZero.ne 3))
  calc Ring.inverse ((1 + hSeries (ZMod 3)) ^ 2)
      = Ring.inverse ((1 + hSeries (ZMod 3)) ^ 2) *
          ((1 + expand 3 (NeZero.ne 3) (hSeries (ZMod 3))) *
            Ring.inverse (1 + expand 3 (NeZero.ne 3) (hSeries (ZMod 3)))) := by
          rw [h2, mul_one]
    _ = Ring.inverse (1 + expand 3 (NeZero.ne 3) (hSeries (ZMod 3))) *
          ((Ring.inverse ((1 + hSeries (ZMod 3)) ^ 2) * (1 + hSeries (ZMod 3)) ^ 2) *
            (1 + X * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)))) := by
          rw [← hmul]; ring
    _ = Ring.inverse (1 + expand 3 (NeZero.ne 3) (hSeries (ZMod 3))) *
          (1 + X * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3))) := by
          rw [h1, one_mul]

/-- $3$-dissection of $(\mathrm{Ring.inverse} (1 + H(q)))^2$ in `(ZMod 3)⟦X⟧`:
$(1 + H(q))^{-2} = (1 + H(q^3))^{-1} (1 + q F(q^3))$. -/
theorem ringInverse_one_add_hSeries_sq_three_dissection :
    Ring.inverse (1 + hSeries (ZMod 3)) ^ 2 =
      Ring.inverse (1 + expand 3 (NeZero.ne 3) (hSeries (ZMod 3))) *
        (1 + X * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3))) := by
  rw [← ringInverse_pow (ZMod 3) (isUnit_one_add_hSeries (ZMod 3)) 2]
  exact ringInverse_one_add_hSeries_pow_two_three_dissection

/-- $3$-dissection of $(1 + H(q))^{-2}$ with `expand 3` pushed out of `Ring.inverse`. -/
theorem ringInverse_one_add_hSeries_sq_three_dissection' :
    Ring.inverse (1 + hSeries (ZMod 3)) ^ 2 =
      expand 3 (NeZero.ne 3) (Ring.inverse (1 + hSeries (ZMod 3))) *
        (1 + X * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3))) := by
  rw [ringInverse_one_add_hSeries_sq_three_dissection,
    show 1 + expand 3 (NeZero.ne 3) (hSeries (ZMod 3)) =
      expand 3 (NeZero.ne 3) (1 + hSeries (ZMod 3)) by rw [map_add, map_one],
    ringInverse_expand (ZMod 3) (NeZero.ne 3) (isUnit_one_add_hSeries (ZMod 3))]

end HauptmodulAndDissectionsModThree

/-! ### General $3$-Dissection Extraction Helpers -/

section DissectionHelpers

/-- Composing dissections: `dissect p c (dissect q r f) = dissect (q * p) (q * c + r) f`. -/
theorem dissect_dissect (R : Type*) [Semiring R] (p q c r : ℕ) (f : R⟦X⟧) :
    PowerSeries.dissect p c (PowerSeries.dissect q r f) =
      PowerSeries.dissect (q * p) (q * c + r) f := by
  ext n
  simp only [PowerSeries.coeff_dissect]
  ring_nf

/-- Extracting the `r`-th `m`-dissection of `X ^ k * expand m hm f` for `k < m` and `r < m`. -/
theorem dissect_X_pow_mul_expand (R : Type*) [CommRing R] {m k r : ℕ} (hm : m ≠ 0)
    (hk : k < m) (hr : r < m) (f : R⟦X⟧) :
    PowerSeries.dissect m r (X ^ k * expand m hm f) = if r = k then f else 0 := by
  split_ifs with hrk
  · subst hrk
    rw [PowerSeries.dissect_X_pow_mul, PowerSeries.dissect_expand_zero]
  · ext n
    rw [PowerSeries.coeff_dissect, map_zero, PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · refine PowerSeries.coeff_expand_of_not_dvd m hm f fun hdvd ↦ ?_
      obtain ⟨q, hq⟩ := hdvd
      rcases lt_or_gt_of_ne hrk with hlt | hgt
      · rcases n with _ | n'
        · omega
        · have hmod : (m * (n' + 1) + r - k) % m = m + r - k := by
            rw [show m * (n' + 1) + r - k = m * n' + (m + r - k) by
                rw [mul_add, mul_one]; omega,
              Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hq, Nat.mul_mod_right] at hmod
          omega
      · have hmod : (m * n + r - k) % m = r - k := by
          rw [show m * n + r - k = m * n + (r - k) by omega, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega)]
        rw [hq, Nat.mul_mod_right] at hmod
        omega
    · rfl

/-- Constant-residue $3$-dissection of `expand 3 _ f * (1 - X * expand 3 _ g + X ^ 2 * expand 3 _
(g ^ 2))`. -/
theorem dissect_three_zero_expand_mul_one_sub_add (R : Type*) [CommRing R] (f g : R⟦X⟧) :
    PowerSeries.dissect 3 0 (expand 3 (NeZero.ne 3) f *
        (1 - X * expand 3 (NeZero.ne 3) g + X ^ 2 * expand 3 (NeZero.ne 3) (g ^ 2))) =
      f := by
  rw [PowerSeries.dissect_expand_mul (NeZero.ne 3) (by decide), PowerSeries.dissect_add,
    PowerSeries.dissect_sub, PowerSeries.dissect_one_zero (NeZero.ne 3),
    show (X : R⟦X⟧) * expand 3 (NeZero.ne 3) g = X ^ 1 * expand 3 (NeZero.ne 3) g by rw [pow_one],
    dissect_X_pow_mul_expand R (NeZero.ne 3) (by decide) (by decide),
    dissect_X_pow_mul_expand R (NeZero.ne 3) (by decide) (by decide)]
  simp

/-- Residue-$1$ $3$-dissection of `expand 3 _ f * (1 - X * expand 3 _ g + X ^ 2 * expand 3 _
(g ^ 2))`. -/
theorem dissect_three_one_expand_mul_one_sub_add (R : Type*) [CommRing R] (f g : R⟦X⟧) :
    PowerSeries.dissect 3 1 (expand 3 (NeZero.ne 3) f *
        (1 - X * expand 3 (NeZero.ne 3) g + X ^ 2 * expand 3 (NeZero.ne 3) (g ^ 2))) =
      -(f * g) := by
  rw [PowerSeries.dissect_expand_mul (NeZero.ne 3) (by decide), PowerSeries.dissect_add,
    PowerSeries.dissect_sub, PowerSeries.dissect_one_of_pos 3 (by decide),
    show (X : R⟦X⟧) * expand 3 (NeZero.ne 3) g = X ^ 1 * expand 3 (NeZero.ne 3) g by rw [pow_one],
    dissect_X_pow_mul_expand R (NeZero.ne 3) (by decide) (by decide),
    dissect_X_pow_mul_expand R (NeZero.ne 3) (by decide) (by decide)]
  simp

/-- Residue-$2$ $3$-dissection of `expand 3 _ f * (1 - X * expand 3 _ g + X ^ 2 * expand 3 _
(g ^ 2))`. -/
theorem dissect_three_two_expand_mul_one_sub_add (R : Type*) [CommRing R] (f g : R⟦X⟧) :
    PowerSeries.dissect 3 2 (expand 3 (NeZero.ne 3) f *
        (1 - X * expand 3 (NeZero.ne 3) g + X ^ 2 * expand 3 (NeZero.ne 3) (g ^ 2))) =
      f * g ^ 2 := by
  rw [PowerSeries.dissect_expand_mul (NeZero.ne 3) (by decide), PowerSeries.dissect_add,
    PowerSeries.dissect_sub, PowerSeries.dissect_one_of_pos 3 (by decide),
    show (X : R⟦X⟧) * expand 3 (NeZero.ne 3) g = X ^ 1 * expand 3 (NeZero.ne 3) g by rw [pow_one],
    dissect_X_pow_mul_expand R (NeZero.ne 3) (by decide) (by decide),
    dissect_X_pow_mul_expand R (NeZero.ne 3) (by decide) (by decide)]
  simp

/-- Constant-residue $3$-dissection of `expand 3 _ f * (1 + X * expand 3 _ g)`. -/
theorem dissect_three_zero_expand_mul_one_add (R : Type*) [CommRing R] (f g : R⟦X⟧) :
    PowerSeries.dissect 3 0 (expand 3 (NeZero.ne 3) f *
        (1 + X * expand 3 (NeZero.ne 3) g)) = f := by
  rw [PowerSeries.dissect_expand_mul (NeZero.ne 3) (by decide), PowerSeries.dissect_add,
    PowerSeries.dissect_one_zero (NeZero.ne 3), ← pow_one (X : R⟦X⟧),
    dissect_X_pow_mul_expand R (NeZero.ne 3) (by decide) (by decide)]
  simp

/-- Residue-$1$ $3$-dissection of `expand 3 _ f * (1 + X * expand 3 _ g)`. -/
theorem dissect_three_one_expand_mul_one_add (R : Type*) [CommRing R] (f g : R⟦X⟧) :
    PowerSeries.dissect 3 1 (expand 3 (NeZero.ne 3) f *
        (1 + X * expand 3 (NeZero.ne 3) g)) = f * g := by
  rw [PowerSeries.dissect_expand_mul (NeZero.ne 3) (by decide), PowerSeries.dissect_add,
    PowerSeries.dissect_one_of_pos 3 (by decide), ← pow_one (X : R⟦X⟧),
    dissect_X_pow_mul_expand R (NeZero.ne 3) (by decide) (by decide)]
  simp

/-- Residue-$2$ $3$-dissection of `expand 3 _ f * (1 + X * expand 3 _ g)`. -/
theorem dissect_three_two_expand_mul_one_add (R : Type*) [CommRing R] (f g : R⟦X⟧) :
    PowerSeries.dissect 3 2 (expand 3 (NeZero.ne 3) f *
        (1 + X * expand 3 (NeZero.ne 3) g)) = 0 := by
  rw [PowerSeries.dissect_expand_mul (NeZero.ne 3) (by decide), PowerSeries.dissect_add,
    PowerSeries.dissect_one_of_pos 3 (by decide), ← pow_one (X : R⟦X⟧),
    dissect_X_pow_mul_expand R (NeZero.ne 3) (by decide) (by decide)]
  simp

end DissectionHelpers

end Papers.arxiv_2609_19440
