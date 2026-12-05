module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "The transcendence of
   $\mathrm{e}$ via formal power series", arXiv:2601.01019, https://arxiv.org/abs/2601.01019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Partial Fraction Atoms and Canonical Representations

This module defines the partial fraction atoms and canonical partial fraction decompositions over
$\mathbb{C}$ from Martin Klazar's *"The transcendence of $\mathrm{e}$ via formal power series"*
(`arXiv:2601.01019v8`, `SFtwoP.tex`, Section 2, lines 236–255) under standard Lean axioms.

Over $\mathbb{C}$, the partial fraction atoms $(1 - \alpha X)^{-i}$ are formalized as
`invOneSubPowSeries α i`, together with their inverse, product, coefficient, formal derivative,
and rationality API. Canonical partial fraction representations
$$
r(X) + \sum_{j=1}^t \sum_{i=1}^{m_j} \frac{\beta_{j,i}}{(1 - \alpha_j X)^i}
$$
with $r \in \mathbb{C}[X]$, distinct nonzero $\alpha_j \in \mathbb{C}$, orders $m_j \ge 1$, and
nonzero top coefficients $\beta_{j, m_j} \ne 0$ are packaged in `PartialFractionRep` and evaluated
to $\mathbb{C}\llbracket X \rrbracket$ via `PartialFractionRep.toPowerSeries`.

## Main declarations

* `Papers.arxiv_2601_01019.invOneSubPowSeries`: partial fraction atom $(1 - \alpha X)^{-i}$.
* `Papers.arxiv_2601_01019.invOneSubPowSeries_def`,
  `Papers.arxiv_2601_01019.invOneSubPowSeries_zero`,
  `Papers.arxiv_2601_01019.one_sub_C_mul_X_pow_mul_invOneSubPowSeries`,
  `Papers.arxiv_2601_01019.one_sub_C_mul_X_pow_mul_invOneSubPowSeries_of_le`,
  `Papers.arxiv_2601_01019.invOneSubPowSeries_eq_inv_pow`,
  `Papers.arxiv_2601_01019.coeff_invOneSubPowSeries`,
  `Papers.arxiv_2601_01019.derivative_invOneSubPowSeries`,
  `Papers.arxiv_2601_01019.isRational_invOneSubPowSeries`: coefficient, derivative, inverse, and
  rationality API for partial fraction atoms.
* `Papers.arxiv_2601_01019.PartialFractionRep`,
  `Papers.arxiv_2601_01019.PartialFractionRep.toPowerSeries`,
  `Papers.arxiv_2601_01019.PartialFractionRep.toPowerSeries_def`,
  `Papers.arxiv_2601_01019.PartialFractionRep.toPowerSeries_eq_polyPart_of_numPoles_eq_zero`,
  `Papers.arxiv_2601_01019.PartialFractionRep.isRational_toPowerSeries`: canonical partial
  fraction decomposition data and evaluation to $\mathbb{C}\llbracket X \rrbracket$.

## Source correspondence

* `SFtwoP.tex` (`arXiv:2601.01019v8`, Section 2, lines 236–255):
  * Partial fraction atoms $(1 - \alpha_j x)^{-i}$: `invOneSubPowSeries`,
    `coeff_invOneSubPowSeries`, `derivative_invOneSubPowSeries`,
    `isRational_invOneSubPowSeries`.
  * Canonical partial fraction decomposition data (`t = 0` empty double-sum convention included):
    `PartialFractionRep`, `PartialFractionRep.toPowerSeries`,
    `PartialFractionRep.toPowerSeries_eq_polyPart_of_numPoles_eq_zero`,
    `PartialFractionRep.isRational_toPowerSeries`.

## Formalization notes

None in this module's scope.
-/

public section

namespace Papers.arxiv_2601_01019

open PowerSeries
open scoped Polynomial

/-! ### Partial fraction atoms -/

/-- The partial fraction atom `(1 - α X)⁻¹ ^ i` in `ℂ⟦X⟧`, defined by rescaling
`(PowerSeries.invOneSubPow ℂ i).val` by `α`. -/
noncomputable def invOneSubPowSeries (α : ℂ) (i : ℕ) : ℂ⟦X⟧ :=
  PowerSeries.rescale α (PowerSeries.invOneSubPow ℂ i).val

/-- Definitional unfolding of `invOneSubPowSeries`. -/
theorem invOneSubPowSeries_def (α : ℂ) (i : ℕ) :
    invOneSubPowSeries α i = PowerSeries.rescale α (PowerSeries.invOneSubPow ℂ i).val := by
  rfl

/-- The zeroth partial fraction atom is `1`. -/
@[simp]
theorem invOneSubPowSeries_zero (α : ℂ) : invOneSubPowSeries α 0 = 1 := by
  rw [invOneSubPowSeries_def, PowerSeries.invOneSubPow_zero, Units.val_one, map_one]

/-- Multiplying `invOneSubPowSeries α i` on the left by `(1 - C α * X) ^ i` yields `1`. -/
theorem one_sub_C_mul_X_pow_mul_invOneSubPowSeries (α : ℂ) (i : ℕ) :
    (1 - C α * X) ^ i * invOneSubPowSeries α i = 1 := by
  have h := congrArg (PowerSeries.rescale α) (PowerSeries.invOneSubPow ℂ i).inv_val
  rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, map_mul, map_pow, map_sub, map_one,
    PowerSeries.rescale_X] at h
  rw [invOneSubPowSeries_def]
  exact h

/-- Multiplying `invOneSubPowSeries α k` by `(1 - C α * X) ^ s` for `s ≤ k` lowers the order
to `k - s`. -/
theorem one_sub_C_mul_X_pow_mul_invOneSubPowSeries_of_le (α : ℂ) {s k : ℕ}
    (hsk : s ≤ k) :
    (1 - C α * X) ^ s * invOneSubPowSeries α k = invOneSubPowSeries α (k - s) := by
  have h := congrArg (PowerSeries.rescale α)
    (PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℂ (k - s) s)
  rw [Nat.sub_add_cancel hsk, map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_X] at h
  rw [invOneSubPowSeries_def, invOneSubPowSeries_def]
  exact h

/-- `invOneSubPowSeries α i` equals `((1 - C α * X : ℂ⟦X⟧)⁻¹) ^ i` in `ℂ⟦X⟧`. -/
theorem invOneSubPowSeries_eq_inv_pow (α : ℂ) (i : ℕ) :
    invOneSubPowSeries α i = ((1 - C α * X : ℂ⟦X⟧)⁻¹) ^ i := by
  have h1 : (1 - C α * X : ℂ⟦X⟧)⁻¹ = invOneSubPowSeries α 1 := by
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
    simpa [mul_comm] using one_sub_C_mul_X_pow_mul_invOneSubPowSeries α 1
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← ih, h1, invOneSubPowSeries_def, invOneSubPowSeries_def,
      invOneSubPowSeries_def, ← map_mul, ← Units.val_mul, ← PowerSeries.invOneSubPow_add]

/-- The `n`-th coefficient of `invOneSubPowSeries α (i + 1)` is
`Nat.choose (i + n) i * α ^ n`. -/
@[simp]
theorem coeff_invOneSubPowSeries (α : ℂ) (i n : ℕ) :
    coeff n (invOneSubPowSeries α (i + 1)) = (Nat.choose (i + n) i : ℂ) * α ^ n := by
  rw [invOneSubPowSeries_def, coeff_rescale, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    coeff_mk, mul_comm]

/-- Formal derivative of a partial fraction atom:
`d⁄dX (invOneSubPowSeries α i) = (i : ℂ) • (C α * invOneSubPowSeries α (i + 1))`. -/
theorem derivative_invOneSubPowSeries (α : ℂ) (i : ℕ) :
    d⁄dX (invOneSubPowSeries α i) = (i : ℂ) • (C α * invOneSubPowSeries α (i + 1)) := by
  cases i with
  | zero => simp
  | succ k =>
    ext n
    rw [coeff_derivative, coeff_invOneSubPowSeries, coeff_smul, smul_eq_mul, coeff_C_mul,
      coeff_invOneSubPowSeries]
    have hchoose : Nat.choose (k + (n + 1)) k * (n + 1) =
        (k + 1) * Nat.choose (k + 1 + n) (k + 1) := by
      have h := Nat.choose_succ_right_eq (k + n + 1) k
      rw [show k + n + 1 - k = n + 1 by omega, show k + n + 1 = k + 1 + n by omega] at h
      rw [show k + (n + 1) = k + 1 + n by omega, ← h, mul_comm]
    have hchooseC := congrArg (Nat.cast (R := ℂ)) hchoose
    push_cast at hchooseC ⊢
    linear_combination α ^ (n + 1) * hchooseC

/-- Every partial fraction atom `invOneSubPowSeries α i` is a rational power series. -/
theorem isRational_invOneSubPowSeries (α : ℂ) (i : ℕ) :
    (invOneSubPowSeries α i).IsRational := by
  rw [PowerSeries.isRational_def]
  refine ⟨1, (1 - Polynomial.C α * Polynomial.X) ^ i, ?_, ?_⟩
  · intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp at hev
  · push_cast
    exact one_sub_C_mul_X_pow_mul_invOneSubPowSeries α i

/-! ### Canonical partial fraction representation -/

/-- Canonical partial fraction decomposition of a rational formal power series over `ℂ`:
`polyPart + ∑ j, ∑ i, coeff j i / (1 - poleInv j * X) ^ (i + 1)`, with distinct nonzero
`poleInv`, positive `poleOrder`, and nonzero top coefficient at each pole. -/
@[ext]
structure PartialFractionRep where
  /-- Polynomial part $r(X) \in \mathbb{C}[X]$. -/
  polyPart : ℂ[X]
  /-- Number $t \in \mathbb{N}$ of distinct nonzero reciprocal poles. -/
  numPoles : ℕ
  /-- Reciprocal poles $\alpha_j \in \mathbb{C}^\times$ for $0 \le j < t$. -/
  poleInv : Fin numPoles → ℂ
  /-- Pole orders $m_j \ge 1$ for $0 \le j < t$. -/
  poleOrder : Fin numPoles → ℕ
  /-- Partial fraction numerators $\beta_{j, i+1} \in \mathbb{C}$ for $0 \le i < m_j$. -/
  coeff : ∀ j : Fin numPoles, Fin (poleOrder j) → ℂ
  poleInv_ne_zero : ∀ j, poleInv j ≠ 0
  poleInv_injective : Function.Injective poleInv
  poleOrder_pos : ∀ j, 0 < poleOrder j
  topCoeff_ne_zero : ∀ j (hj : 0 < poleOrder j),
    coeff j ⟨poleOrder j - 1, Nat.sub_lt hj Nat.one_pos⟩ ≠ 0

/-- Evaluate a `PartialFractionRep` to its formal power series in `ℂ⟦X⟧`. -/
noncomputable def PartialFractionRep.toPowerSeries (pf : PartialFractionRep) : ℂ⟦X⟧ :=
  (pf.polyPart : ℂ⟦X⟧) +
    ∑ j : Fin pf.numPoles, ∑ i : Fin (pf.poleOrder j),
      C (pf.coeff j i) * invOneSubPowSeries (pf.poleInv j) (i.1 + 1)

/-- Definitional unfolding of `PartialFractionRep.toPowerSeries`. -/
theorem PartialFractionRep.toPowerSeries_def (pf : PartialFractionRep) :
    pf.toPowerSeries =
      (pf.polyPart : ℂ⟦X⟧) +
        ∑ j : Fin pf.numPoles, ∑ i : Fin (pf.poleOrder j),
          C (pf.coeff j i) * invOneSubPowSeries (pf.poleInv j) (i.1 + 1) := by
  rfl

/-- If a `PartialFractionRep` has zero poles (`pf.numPoles = 0`), it evaluates to its polynomial
part. -/
theorem PartialFractionRep.toPowerSeries_eq_polyPart_of_numPoles_eq_zero
    (pf : PartialFractionRep) (h0 : pf.numPoles = 0) :
    pf.toPowerSeries = (pf.polyPart : ℂ⟦X⟧) := by
  rw [PartialFractionRep.toPowerSeries_def]
  have hzero :
      (∑ j : Fin pf.numPoles, ∑ i : Fin (pf.poleOrder j),
        C (pf.coeff j i) * invOneSubPowSeries (pf.poleInv j) (i.1 + 1)) = 0 :=
    Finset.sum_eq_zero fun j _ => Fin.elim0 (Fin.cast h0 j)
  rw [hzero, add_zero]

private theorem isRational_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ⟦X⟧)
    (hg : ∀ x ∈ s, (g x).IsRational) : (∑ x ∈ s, g x).IsRational := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun x hx => hg x (Finset.mem_insert_of_mem hx))

/-- Every `PartialFractionRep` evaluates to a rational formal power series in `ℂ⟦X⟧`. -/
theorem PartialFractionRep.isRational_toPowerSeries (pf : PartialFractionRep) :
    pf.toPowerSeries.IsRational := by
  rw [PartialFractionRep.toPowerSeries_def]
  refine (PowerSeries.isRational_polynomial pf.polyPart).add
    (isRational_finset_sum Finset.univ _ fun j _ =>
      isRational_finset_sum Finset.univ _ fun i _ => ?_)
  exact (PowerSeries.isRational_C _).mul (isRational_invOneSubPowSeries _ _)

end Papers.arxiv_2601_01019
