module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isonormal potentials in
   one degree of freedom", arXiv:2608.24624, https://arxiv.org/abs/2608.24624. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.RingTheory.PowerSeries.Derivative
import PaperLib.Analysis.Analytic.GermRing
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Spaces of Power Series, Involutions, and the Analytic–Taylor Bridge

This module formalizes Section 3 of Treschev (*Isonormal potentials in one degree of freedom*,
`arXiv:2608.24624v1`), together with the convergent-analytic bridge linking formal coordinate
operations in `TauCeti.FormalCoordinate ℂ` and `ℂ⟦X⟧` with holomorphic germs at `0`.

## Main declarations

* `Papers.arxiv_2608_24624.IsEvenSeries`, `IsOddSeries`, `IsInvolution`: formal even series
  (`f(-X) = f`), odd series (`f(-X) = -f`), and coordinate involutions (`h₁ = -1`, `h ∘ h = id`).
* `Papers.arxiv_2608_24624.IsConvergentZero`, `IsConvergentCoord`: convergent power series with
  vanishing constant term (`ℱ`) and convergent formal coordinates (`ℱ_*`), forming a subgroup
  `convergentCoordSubgroup` of `TauCeti.FormalCoordinate ℂ`.
* `Papers.arxiv_2608_24624.coordInvolution`, `oddInversePart`, `oddInversePartCoord`: the
  associated involution `h_v = v⁻¹ ∘ (-id) ∘ v` and odd part `ψ_v = v⁻¹ - v⁻¹ ∘ (-id)`.
* `Papers.arxiv_2608_24624.sub_coordInvolution_eq_oddInversePart_subst`: `id - h_v = ψ_v ∘ v`.
* `Papers.arxiv_2608_24624.unique_involution_odd_factorization` and
  `Papers.arxiv_2608_24624.convergentCoordEquivOddAndInvolution`: uniqueness and the bijection
  `ℱ_* ≃ ℱ_{odd *} × ℱ_inv`.
* `Papers.arxiv_2608_24624.taylorSeries_comp_zero`, `radius_pos_subst`,
  `radius_pos_substInvOfIsUnit`: closure of convergent series under composition and inversion.

## Source correspondence

* `isonormal_01.tex`, Section 3.

## Formalization Notes

None in Section 3.
-/

public section

open Filter Metric PowerSeries Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_24624

section ParityAndInvolution

variable {R : Type*} [CommRing R]

/-- A formal power series `f` is even when `f(-X) = f`. -/
def IsEvenSeries (f : R⟦X⟧) : Prop :=
  f.subst (-X : R⟦X⟧) = f

theorem isEvenSeries_def (f : R⟦X⟧) :
    IsEvenSeries f ↔ f.subst (-X : R⟦X⟧) = f :=
  Iff.rfl

/-- A formal power series `f` is odd when `f(-X) = -f`. -/
def IsOddSeries (f : R⟦X⟧) : Prop :=
  f.subst (-X : R⟦X⟧) = -f

theorem isOddSeries_def (f : R⟦X⟧) :
    IsOddSeries f ↔ f.subst (-X : R⟦X⟧) = -f :=
  Iff.rfl

/-- Substituting `-X` into a univariate power series rescales the variable by `-1`. -/
private lemma subst_neg_X (f : R⟦X⟧) : f.subst (-X : R⟦X⟧) = rescale (-1 : R) f := by
  rw [← neg_one_smul R (X : R⟦X⟧), rescale_eq_subst]

private lemma subst_neg_X_apply {g : R⟦X⟧} (hg : HasSubst g) :
    (-X : R⟦X⟧).subst g = -g := by
  rw [← neg_one_smul R (X : R⟦X⟧), subst_smul hg, subst_X hg, neg_one_smul]

/-- The `n`-th coefficient of `f(-X)` is `(-1)^n` times the `n`-th coefficient of `f`. -/
private lemma coeff_subst_neg_X (f : R⟦X⟧) (n : ℕ) :
    coeff n (f.subst (-X : R⟦X⟧)) = (-1 : R) ^ n * coeff n f := by
  rw [subst_neg_X, coeff_rescale]

@[simp]
theorem isEvenSeries_zero : IsEvenSeries (0 : R⟦X⟧) := by
  simp [IsEvenSeries]

@[simp]
theorem isEvenSeries_C (c : R) : IsEvenSeries (C c) := by
  rw [IsEvenSeries, subst_C]
  rfl

@[simp]
theorem isEvenSeries_one : IsEvenSeries (1 : R⟦X⟧) := by
  simp [IsEvenSeries]

@[simp]
theorem isOddSeries_zero : IsOddSeries (0 : R⟦X⟧) := by
  simp [IsOddSeries]

@[simp]
theorem isOddSeries_X : IsOddSeries (X : R⟦X⟧) := by
  have hneg : HasSubst (-X : R⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  simp [IsOddSeries, subst_X hneg]

theorem isEvenSeries_X_sq : IsEvenSeries (X ^ 2 : R⟦X⟧) := by
  have hneg : HasSubst (-X : R⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  rw [IsEvenSeries, subst_pow hneg, subst_X hneg, neg_sq]

theorem IsEvenSeries.add {f g : R⟦X⟧} (hf : IsEvenSeries f) (hg : IsEvenSeries g) :
    IsEvenSeries (f + g) := by
  have hneg : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [IsEvenSeries, subst_add hneg, hf, hg]

theorem IsEvenSeries.sub {f g : R⟦X⟧} (hf : IsEvenSeries f) (hg : IsEvenSeries g) :
    IsEvenSeries (f - g) := by
  have hneg : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [IsEvenSeries, subst_sub hneg, hf, hg]

theorem IsEvenSeries.neg {f : R⟦X⟧} (hf : IsEvenSeries f) : IsEvenSeries (-f) := by
  simpa using (isEvenSeries_zero.sub hf)

theorem IsEvenSeries.mul {f g : R⟦X⟧} (hf : IsEvenSeries f) (hg : IsEvenSeries g) :
    IsEvenSeries (f * g) := by
  have hneg : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [IsEvenSeries, subst_mul hneg, hf, hg]

theorem IsEvenSeries.smul {f : R⟦X⟧} (c : R) (hf : IsEvenSeries f) :
    IsEvenSeries (c • f) := by
  have hneg : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [IsEvenSeries, subst_smul hneg, hf]

theorem IsEvenSeries.pow {f : R⟦X⟧} (hf : IsEvenSeries f) (n : ℕ) :
    IsEvenSeries (f ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using ih.mul hf

theorem IsOddSeries.add {f g : R⟦X⟧} (hf : IsOddSeries f) (hg : IsOddSeries g) :
    IsOddSeries (f + g) := by
  have hneg : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [IsOddSeries, subst_add hneg, hf, hg, neg_add]

theorem IsOddSeries.sub {f g : R⟦X⟧} (hf : IsOddSeries f) (hg : IsOddSeries g) :
    IsOddSeries (f - g) := by
  have hneg : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [IsOddSeries, subst_sub hneg, hf, hg, neg_sub_neg, sub_eq_neg_add, add_comm,
    ← sub_eq_add_neg, neg_sub]

theorem IsOddSeries.neg {f : R⟦X⟧} (hf : IsOddSeries f) : IsOddSeries (-f) := by
  simpa using (isOddSeries_zero.sub hf)

theorem IsOddSeries.smul {f : R⟦X⟧} (c : R) (hf : IsOddSeries f) :
    IsOddSeries (c • f) := by
  have hneg : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [IsOddSeries, subst_smul hneg, hf, smul_neg]

theorem IsEvenSeries.mul_odd {f g : R⟦X⟧} (hf : IsEvenSeries f) (hg : IsOddSeries g) :
    IsOddSeries (f * g) := by
  have hneg : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [IsOddSeries, subst_mul hneg, hf, hg, mul_neg]

theorem IsOddSeries.mul_odd {f g : R⟦X⟧} (hf : IsOddSeries f) (hg : IsOddSeries g) :
    IsEvenSeries (f * g) := by
  have hneg : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [IsEvenSeries, subst_mul hneg, hf, hg, neg_mul_neg]

theorem IsOddSeries.subst_odd {f g : R⟦X⟧} (hf : IsOddSeries f) (hg : IsOddSeries g)
    (hg0 : constantCoeff g = 0) : IsOddSeries (f.subst g) := by
  have hneg : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have hg' : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  rw [IsOddSeries, subst_comp_subst_apply hg' hneg, hg, ← subst_neg_X_apply hg',
    ← subst_comp_subst_apply hneg hg', hf, ← neg_one_smul R (f : R⟦X⟧), subst_smul hg',
    neg_one_smul]

theorem IsEvenSeries.subst_odd {f g : R⟦X⟧} (hf : IsEvenSeries f) (hg : IsOddSeries g)
    (hg0 : constantCoeff g = 0) : IsEvenSeries (f.subst g) := by
  have hneg : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have hg' : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  rw [IsEvenSeries, subst_comp_subst_apply hg' hneg, hg, ← subst_neg_X_apply hg',
    ← subst_comp_subst_apply hneg hg', hf]

theorem IsEvenSeries.subst_even {f g : R⟦X⟧} (hf : f = g.subst (X ^ 2 : R⟦X⟧)) :
    IsEvenSeries f := by
  have hneg : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have hsq : HasSubst (X ^ 2 : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [IsEvenSeries, hf, subst_comp_subst_apply hsq hneg, subst_pow hneg, subst_X hneg, neg_sq]

/-- Substituting any coordinate into an even series, or composing `f - f(-X)` and `f + f(-X)`:
`f - f(-X)` is always odd and `f + f(-X)` is always even. -/
theorem isOddSeries_sub_subst_neg_X (f : R⟦X⟧) :
    IsOddSeries (f - f.subst (-X : R⟦X⟧)) := by
  have hneg : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [IsOddSeries, subst_sub hneg, subst_comp_subst_apply hneg hneg, subst_neg_X_apply hneg,
    neg_neg, X_subst f, neg_sub]

theorem isEvenSeries_add_subst_neg_X (f : R⟦X⟧) :
    IsEvenSeries (f + f.subst (-X : R⟦X⟧)) := by
  have hneg : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [IsEvenSeries, subst_add hneg, subst_comp_subst_apply hneg hneg, subst_neg_X_apply hneg,
    neg_neg, X_subst f, add_comm]

theorem IsEvenSeries.coeff_odd_eq_zero {K : Type*} [Field K] [NeZero (2 : K)] {f : K⟦X⟧}
    (hf : IsEvenSeries f) (k : ℕ) : coeff (2 * k + 1) f = 0 := by
  have h := congrArg (coeff (2 * k + 1)) hf
  rw [coeff_subst_neg_X, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
    neg_one_mul] at h
  have h2 : (2 : K) * coeff (2 * k + 1) f = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne 2)

theorem isEvenSeries_iff_coeff_odd_eq_zero {K : Type*} [Field K] [NeZero (2 : K)] {f : K⟦X⟧} :
    IsEvenSeries f ↔ ∀ k : ℕ, coeff (2 * k + 1) f = 0 := by
  refine ⟨fun hf ↦ hf.coeff_odd_eq_zero, fun h ↦ ?_⟩
  ext n
  rw [coeff_subst_neg_X]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [h k, mul_zero]

theorem IsOddSeries.coeff_even_eq_zero {K : Type*} [Field K] [NeZero (2 : K)] {f : K⟦X⟧}
    (hf : IsOddSeries f) (k : ℕ) : coeff (2 * k) f = 0 := by
  have h := congrArg (coeff (2 * k)) hf
  rw [coeff_subst_neg_X, pow_mul, neg_one_sq, one_pow, one_mul, map_neg] at h
  have h2 : (2 : K) * coeff (2 * k) f = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne 2)

theorem IsOddSeries.constantCoeff_eq_zero {K : Type*} [Field K] [NeZero (2 : K)] {f : K⟦X⟧}
    (hf : IsOddSeries f) : constantCoeff f = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact hf.coeff_even_eq_zero 0

theorem isOddSeries_iff_coeff_even_eq_zero {K : Type*} [Field K] [NeZero (2 : K)] {f : K⟦X⟧} :
    IsOddSeries f ↔ ∀ k : ℕ, coeff (2 * k) f = 0 := by
  refine ⟨fun hf ↦ hf.coeff_even_eq_zero, fun h ↦ ?_⟩
  ext n
  rw [coeff_subst_neg_X, map_neg]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, h k, mul_zero, neg_zero]
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]

/-- The compositional inverse of an odd formal coordinate is odd. -/
theorem IsOddSeries.substInv {K : Type*} [Field K] {f : K⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf1 : IsUnit (coeff 1 f)) (hfodd : IsOddSeries f) :
    IsOddSeries (f.substInvOfIsUnit hf1) := by
  have hneg : HasSubst (-X : K⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  set g : K⟦X⟧ := f.substInvOfIsUnit hf1
  have hinv : HasSubst g := HasSubst.substInvOfIsUnit f hf1
  have hneg0 : MvPowerSeries.constantCoeff (-X : K⟦X⟧) = 0 := by
    rw [map_neg]
    exact neg_eq_zero.mpr (PowerSeries.constantCoeff_X (R := K))
  have hg_neg_0 : constantCoeff (PowerSeries.subst (-X : K⟦X⟧) g) = 0 :=
    constantCoeff_subst_eq_zero hneg0 g (constantCoeff_substInvOfIsUnit f hf1)
  have hg_neg : HasSubst (PowerSeries.subst (-X : K⟦X⟧) g) :=
    HasSubst.of_constantCoeff_zero' hg_neg_0
  have hfg : f.subst (-(PowerSeries.subst (-X : K⟦X⟧) g)) = X := by
    calc
      f.subst (-(PowerSeries.subst (-X : K⟦X⟧) g))
          = f.subst ((-X : K⟦X⟧).subst (PowerSeries.subst (-X : K⟦X⟧) g)) := by
            rw [subst_neg_X_apply hg_neg]
      _ = PowerSeries.subst (PowerSeries.subst (-X : K⟦X⟧) g) (f.subst (-X : K⟦X⟧)) := by
            rw [(subst_comp_subst_apply hneg hg_neg f).symm]
      _ = PowerSeries.subst (PowerSeries.subst (-X : K⟦X⟧) g) (-f) := by rw [hfodd]
      _ = -(f.subst (PowerSeries.subst (-X : K⟦X⟧) g)) := by
            rw [← neg_one_smul K f, subst_smul hg_neg, neg_one_smul]
      _ = -(PowerSeries.subst (-X : K⟦X⟧) (f.subst g)) := by
            rw [(subst_comp_subst_apply hinv hneg f).symm]
      _ = -((X : K⟦X⟧).subst (-X : K⟦X⟧)) := by rw [subst_substInvOfIsUnit_right f hf0 hf1]
      _ = X := by rw [subst_X hneg, neg_neg]
  have hneg_g0 : HasSubst (-(PowerSeries.subst (-X : K⟦X⟧) g)) :=
    HasSubst.of_constantCoeff_zero' (by rw [map_neg, hg_neg_0, neg_zero])
  have heq : -(PowerSeries.subst (-X : K⟦X⟧) g) = g :=
    eq_substInvOfIsUnit_of_subst_eq_X (P := f) hf0 hf1 hneg_g0 hfg
  exact neg_eq_iff_eq_neg.mp heq

/-- Formal derivative sends even series to odd series and odd series to even series. -/
theorem IsEvenSeries.derivative {f : R⟦X⟧} (hf : IsEvenSeries f) :
    IsOddSeries (d⁄dX f) := by
  have hneg : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have hd : d⁄dX (f.subst (-X : R⟦X⟧)) = (d⁄dX f).subst (-X : R⟦X⟧) * d⁄dX (-X : R⟦X⟧) :=
    derivative_subst hneg
  rw [hf, map_neg, derivative_X, mul_neg_one] at hd
  exact neg_eq_iff_eq_neg.mp hd.symm

theorem IsOddSeries.derivative {f : R⟦X⟧} (hf : IsOddSeries f) :
    IsEvenSeries (d⁄dX f) := by
  have hneg : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have hd : d⁄dX (f.subst (-X : R⟦X⟧)) = (d⁄dX f).subst (-X : R⟦X⟧) * d⁄dX (-X : R⟦X⟧) :=
    derivative_subst hneg
  rw [hf, map_neg, map_neg, derivative_X, mul_neg_one] at hd
  exact neg_inj.mp hd.symm

/-- A formal coordinate `h` is an involution (`h ∈ ℱ_inv`) when `h₁ = -1` and `h ∘ h = id`. -/
def IsInvolution (h : TauCeti.FormalCoordinate R) : Prop :=
  coeff 1 h.toPowerSeries = -1 ∧ h * h = 1

theorem isInvolution_def (h : TauCeti.FormalCoordinate R) :
    IsInvolution h ↔ coeff 1 h.toPowerSeries = -1 ∧ h * h = 1 :=
  Iff.rfl

@[simp]
theorem isInvolution_homothety_neg_one :
    IsInvolution (TauCeti.FormalCoordinate.homothety (-1 : Rˣ)) := by
  refine ⟨by simp, ?_⟩
  rw [← map_mul]
  simp

theorem IsInvolution.conj {v h : TauCeti.FormalCoordinate R} (hh : IsInvolution h) :
    IsInvolution (v⁻¹ * h * v) := by
  refine ⟨?_, ?_⟩
  · have hh1 : TauCeti.FormalCoordinate.linearCoeff (R := R) h = -1 := by
      ext
      rw [TauCeti.FormalCoordinate.val_linearCoeff, hh.1]
      rfl
    have hlin : TauCeti.FormalCoordinate.linearCoeff (R := R) (v⁻¹ * h * v) = -1 := by
      rw [map_mul, map_mul, map_inv, hh1]
      ext
      simp [mul_comm]
    have hv := congrArg Units.val hlin
    rw [TauCeti.FormalCoordinate.val_linearCoeff] at hv
    simpa using hv
  · calc
      (v⁻¹ * h * v) * (v⁻¹ * h * v) = v⁻¹ * h * (v * v⁻¹) * h * v := by group
      _ = v⁻¹ * (h * h) * v := by simp [mul_assoc]
      _ = 1 := by rw [hh.2]; simp

end ParityAndInvolution

section SectionThreeFormal

open TauCeti

variable {K : Type*} [Field K] [NeZero (2 : K)]

omit [NeZero (2 : K)] in
/-- The involution `h_v = v⁻¹ ∘ (-id) ∘ v` associated to a formal coordinate `v ∈ ℱ_*`. -/
@[expose] noncomputable def coordInvolution (v : FormalCoordinate K) : FormalCoordinate K :=
  v⁻¹ * FormalCoordinate.homothety (-1 : Kˣ) * v

omit [NeZero (2 : K)] in
theorem coordInvolution_def (v : FormalCoordinate K) :
    coordInvolution v = v⁻¹ * FormalCoordinate.homothety (-1 : Kˣ) * v :=
  rfl

omit [NeZero (2 : K)] in
theorem coordInvolution_isInvolution (v : FormalCoordinate K) :
    IsInvolution (coordInvolution v) :=
  (isInvolution_homothety_neg_one (R := K)).conj

omit [NeZero (2 : K)] in
/-- The odd inverse series `ψ_v = v⁻¹ - v⁻¹ ∘ (-id)` associated to `v ∈ ℱ_*`. -/
@[expose] noncomputable def oddInversePart (v : FormalCoordinate K) : K⟦X⟧ :=
  v⁻¹.toPowerSeries - v⁻¹.toPowerSeries.subst (-X : K⟦X⟧)

omit [NeZero (2 : K)] in
theorem oddInversePart_def (v : FormalCoordinate K) :
    oddInversePart v = v⁻¹.toPowerSeries - v⁻¹.toPowerSeries.subst (-X : K⟦X⟧) :=
  rfl

omit [NeZero (2 : K)] in
theorem oddInversePart_isOdd (v : FormalCoordinate K) :
    IsOddSeries (oddInversePart v) :=
  isOddSeries_sub_subst_neg_X _

theorem oddInversePart_constantCoeff (v : FormalCoordinate K) :
    constantCoeff (oddInversePart v) = 0 :=
  (oddInversePart_isOdd v).constantCoeff_eq_zero

omit [NeZero (2 : K)] in
theorem oddInversePart_coeff_one (v : FormalCoordinate K) :
    coeff 1 (oddInversePart v) = 2 * (coeff 1 v.toPowerSeries)⁻¹ := by
  rw [oddInversePart_def, map_sub, coeff_subst_neg_X, pow_one, neg_one_mul, sub_neg_eq_add,
    ← two_mul, FormalCoordinate.toPowerSeries_inv, coeff_one_substInvOfIsUnit]
  simp

theorem isUnit_coeff_one_oddInversePart (v : FormalCoordinate K) :
    IsUnit (coeff 1 (oddInversePart v)) := by
  rw [oddInversePart_coeff_one]
  exact (NeZero.ne 2).isUnit.mul (inv_ne_zero v.isUnit_coeff_one.ne_zero).isUnit

/-- The odd formal coordinate `ψ_v ∈ ℱ_{odd *}` associated to `v ∈ ℱ_*`. -/
@[expose] noncomputable def oddInversePartCoord (v : FormalCoordinate K) : FormalCoordinate K where
  toPowerSeries := oddInversePart v
  constantCoeff_toPowerSeries := oddInversePart_constantCoeff v
  isUnit_coeff_one := isUnit_coeff_one_oddInversePart v

@[simp]
theorem toPowerSeries_oddInversePartCoord (v : FormalCoordinate K) :
    (oddInversePartCoord v).toPowerSeries = oddInversePart v :=
  rfl

omit [NeZero (2 : K)] in
/-- Section 3 identity `\eqref{vhpsi}`: `id - h_v = ψ_v ∘ v`. -/
theorem sub_coordInvolution_eq_oddInversePart_subst (v : FormalCoordinate K) :
    X - (coordInvolution v).toPowerSeries = (oddInversePart v).subst v.toPowerSeries := by
  have hneg : HasSubst (-X : K⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [oddInversePart_def, subst_sub v.hasSubst, subst_comp_subst_apply hneg v.hasSubst,
    subst_neg_X_apply v.hasSubst]
  have hv1 : v⁻¹.toPowerSeries.subst v.toPowerSeries = X := by
    rw [← FormalCoordinate.toPowerSeries_mul, inv_mul_cancel, FormalCoordinate.toPowerSeries_one]
  have hv2 : v⁻¹.toPowerSeries.subst (-v.toPowerSeries) = (coordInvolution v).toPowerSeries := by
    rw [coordInvolution_def, FormalCoordinate.toPowerSeries_mul, FormalCoordinate.toPowerSeries_mul,
      FormalCoordinate.toPowerSeries_homothety]
    have hmh : ((-1 : Kˣ) : K) • (X : K⟦X⟧) = -X := by simp
    rw [hmh, subst_comp_subst_apply hneg v.hasSubst, subst_neg_X_apply v.hasSubst]
  rw [hv1, hv2]

/-- **Proposition 3.1, algebraic uniqueness**:
if `v ∈ ℱ_*`, `h ∈ ℱ_inv`, and `ψ ∈ ℱ_odd` satisfy `id - h = ψ ∘ v`, then
`h = h_v` and `ψ = ψ_v`. -/
theorem unique_involution_odd_factorization {v h : FormalCoordinate K} {ψ : K⟦X⟧}
    (hh : IsInvolution h) (hψ : IsOddSeries ψ)
    (heq : X - h.toPowerSeries = ψ.subst v.toPowerSeries) :
    h = coordInvolution v ∧ ψ = oddInversePart v := by
  have hψ1 : IsUnit (coeff 1 ψ) := by
    have h1 := congrArg (coeff 1) heq
    rw [map_sub, coeff_X, ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim), hh.1, sub_neg_eq_add,
      coeff_one_subst v.constantCoeff_toPowerSeries, Algebra.algebraMap_self_apply] at h1
    have hne : coeff 1 ψ ≠ 0 := fun hz ↦ by
      rw [hz, zero_mul] at h1
      exact NeZero.ne (2 : K) (by simpa [one_add_one_eq_two] using h1)
    exact hne.isUnit
  let hψ_coord : FormalCoordinate K :=
    ⟨ψ, hψ.constantCoeff_eq_zero, hψ1⟩
  have hleft : hψ_coord⁻¹.toPowerSeries.subst ψ = X := by
    have hmul : (hψ_coord⁻¹ * hψ_coord).toPowerSeries = X := by
      rw [inv_mul_cancel, FormalCoordinate.toPowerSeries_one]
    rw [FormalCoordinate.toPowerSeries_mul] at hmul
    exact hmul
  have hsub0 : HasSubst (h.toPowerSeries - X : K⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp [h.constantCoeff_toPowerSeries])
  have hvh : v * h = FormalCoordinate.homothety (-1 : Kˣ) * v := by
    have h1 : ψ.subst (v * h).toPowerSeries = h.toPowerSeries - X := by
      rw [FormalCoordinate.toPowerSeries_mul, ← subst_comp_subst_apply v.hasSubst h.hasSubst,
        ← heq, subst_sub h.hasSubst, subst_X h.hasSubst,
        ← FormalCoordinate.toPowerSeries_mul, hh.2, FormalCoordinate.toPowerSeries_one]
    have h2 : ψ.subst (FormalCoordinate.homothety (-1 : Kˣ) * v).toPowerSeries =
        h.toPowerSeries - X := by
      have hneg : HasSubst (-X : K⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
      rw [FormalCoordinate.toPowerSeries_mul, FormalCoordinate.toPowerSeries_homothety]
      have hmh : ((-1 : Kˣ) : K) • (X : K⟦X⟧) = -X := by simp
      rw [hmh, ← subst_comp_subst_apply hneg v.hasSubst,
        hψ, ← neg_one_smul K ψ, subst_smul v.hasSubst, neg_one_smul, ← heq, neg_sub]
    have hv1 : (v * h).toPowerSeries =
        PowerSeries.subst (h.toPowerSeries - X) hψ_coord⁻¹.toPowerSeries := by
      calc
        (v * h).toPowerSeries = PowerSeries.subst (v * h).toPowerSeries (X : K⟦X⟧) :=
              (subst_X (v * h).hasSubst).symm
        _ = PowerSeries.subst (v * h).toPowerSeries
              (PowerSeries.subst ψ hψ_coord⁻¹.toPowerSeries) := by rw [hleft]
        _ = PowerSeries.subst (PowerSeries.subst (v * h).toPowerSeries ψ)
              hψ_coord⁻¹.toPowerSeries :=
              subst_comp_subst_apply hψ_coord.hasSubst (v * h).hasSubst
                hψ_coord⁻¹.toPowerSeries
        _ = PowerSeries.subst (h.toPowerSeries - X) hψ_coord⁻¹.toPowerSeries := by rw [h1]
    have hv2 : (FormalCoordinate.homothety (-1 : Kˣ) * v).toPowerSeries =
        PowerSeries.subst (h.toPowerSeries - X) hψ_coord⁻¹.toPowerSeries := by
      calc
        (FormalCoordinate.homothety (-1 : Kˣ) * v).toPowerSeries
            = PowerSeries.subst (FormalCoordinate.homothety (-1 : Kˣ) * v).toPowerSeries
                (X : K⟦X⟧) :=
              (subst_X (FormalCoordinate.homothety (-1 : Kˣ) * v).hasSubst).symm
        _ = PowerSeries.subst (FormalCoordinate.homothety (-1 : Kˣ) * v).toPowerSeries
              (PowerSeries.subst ψ hψ_coord⁻¹.toPowerSeries) := by rw [hleft]
        _ = PowerSeries.subst (PowerSeries.subst
              (FormalCoordinate.homothety (-1 : Kˣ) * v).toPowerSeries ψ)
              hψ_coord⁻¹.toPowerSeries :=
              subst_comp_subst_apply hψ_coord.hasSubst
                (FormalCoordinate.homothety (-1 : Kˣ) * v).hasSubst hψ_coord⁻¹.toPowerSeries
        _ = PowerSeries.subst (h.toPowerSeries - X) hψ_coord⁻¹.toPowerSeries := by rw [h2]
    exact FormalCoordinate.ext (hv1.trans hv2.symm)
  have hh_eq : h = coordInvolution v := by
    calc
      h = v⁻¹ * (v * h) := by group
      _ = v⁻¹ * (FormalCoordinate.homothety (-1 : Kˣ) * v) := by rw [hvh]
      _ = coordInvolution v := by simp [coordInvolution_def, mul_assoc]
  refine ⟨hh_eq, ?_⟩
  rw [hh_eq, sub_coordInvolution_eq_oddInversePart_subst] at heq
  calc
    ψ = PowerSeries.subst (X : K⟦X⟧) ψ := (X_subst ψ).symm
    _ = PowerSeries.subst (PowerSeries.subst v⁻¹.toPowerSeries v.toPowerSeries) ψ := by
          rw [← FormalCoordinate.toPowerSeries_mul, mul_inv_cancel,
            FormalCoordinate.toPowerSeries_one]
    _ = PowerSeries.subst v⁻¹.toPowerSeries (PowerSeries.subst v.toPowerSeries ψ) :=
          (subst_comp_subst_apply v.hasSubst v⁻¹.hasSubst ψ).symm
    _ = PowerSeries.subst v⁻¹.toPowerSeries (PowerSeries.subst v.toPowerSeries
          (oddInversePart v)) := by rw [heq]
    _ = PowerSeries.subst (PowerSeries.subst v⁻¹.toPowerSeries v.toPowerSeries)
          (oddInversePart v) :=
          subst_comp_subst_apply v.hasSubst v⁻¹.hasSubst (oddInversePart v)
    _ = PowerSeries.subst (X : K⟦X⟧) (oddInversePart v) := by
          rw [← FormalCoordinate.toPowerSeries_mul, mul_inv_cancel,
            FormalCoordinate.toPowerSeries_one]
    _ = oddInversePart v := X_subst (oddInversePart v)

private noncomputable def subInvolutionCoord (h : FormalCoordinate K)
    (hh : IsInvolution h) : FormalCoordinate K where
  toPowerSeries := X - h.toPowerSeries
  constantCoeff_toPowerSeries := by simp
  isUnit_coeff_one := by
    rw [map_sub, coeff_X, ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim), hh.1, sub_neg_eq_add,
      one_add_one_eq_two]
    exact (NeZero.ne (2 : K)).isUnit

/-- Reconstruct a formal coordinate `v ∈ ℱ_*` from `(ψ, h) ∈ ℱ_{odd *} × ℱ_inv` via
`ψ ∘ v = id - h`, i.e., `v = ψ⁻¹ ∘ (id - h)`. -/
noncomputable def coordOfOddAndInvolution (ψ h : FormalCoordinate K)
    (hh : IsInvolution h) : FormalCoordinate K :=
  ψ⁻¹ * subInvolutionCoord h hh

private lemma coordOfOddAndInvolution_def (ψ h : FormalCoordinate K) (hh : IsInvolution h) :
    coordOfOddAndInvolution ψ h hh = ψ⁻¹ * subInvolutionCoord h hh :=
  rfl

private lemma coordOfOddAndInvolution_eq_of_sub_eq {ψ h v : FormalCoordinate K}
    (hh : IsInvolution h) (heq : X - h.toPowerSeries = ψ.toPowerSeries.subst v.toPowerSeries) :
    coordOfOddAndInvolution ψ h hh = v := by
  have hd : subInvolutionCoord h hh = ψ * v :=
    FormalCoordinate.ext (by
      simpa [subInvolutionCoord, FormalCoordinate.toPowerSeries_mul] using heq)
  rw [coordOfOddAndInvolution_def, hd, ← mul_assoc, inv_mul_cancel, one_mul]

theorem subst_coordOfOddAndInvolution (ψ h : FormalCoordinate K) (hh : IsInvolution h) :
    ψ.toPowerSeries.subst (coordOfOddAndInvolution ψ h hh).toPowerSeries =
      X - h.toPowerSeries := by
  rw [coordOfOddAndInvolution_def, FormalCoordinate.toPowerSeries_mul,
    ← subst_comp_subst_apply ψ⁻¹.hasSubst (FormalCoordinate.hasSubst _) ψ.toPowerSeries,
    ← FormalCoordinate.toPowerSeries_mul, mul_inv_cancel, FormalCoordinate.toPowerSeries_one,
    subst_X (FormalCoordinate.hasSubst _)]
  rfl

end SectionThreeFormal

section AnalyticPowerSeriesBridge

open TauCeti

/-- A power series in `ℂ⟦X⟧` belongs to `ℱ` if it has zero constant coefficient and positive
convergence radius. -/
def IsConvergentZero (f : ℂ⟦X⟧) : Prop :=
  constantCoeff f = 0 ∧ 0 < f.radius

theorem isConvergentZero_def (f : ℂ⟦X⟧) :
    IsConvergentZero f ↔ constantCoeff f = 0 ∧ 0 < f.radius :=
  Iff.rfl

/-- A formal coordinate over `ℂ` belongs to `ℱ_*` if it has positive convergence radius. -/
def IsConvergentCoord (v : FormalCoordinate ℂ) : Prop :=
  0 < v.toPowerSeries.radius

theorem isConvergentCoord_def (v : FormalCoordinate ℂ) :
    IsConvergentCoord v ↔ 0 < v.toPowerSeries.radius :=
  Iff.rfl

/-- A convergent formal power series evaluates to a holomorphic function at `0`. -/
theorem analyticAt_of_radius_pos {f : ℂ⟦X⟧} (hf : 0 < f.radius) :
    AnalyticAt ℂ (fun z : ℂ ↦ f.evalAt z) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f
  have hpr : 0 < p.radius := by rwa [← radius_eq_radius_ofScalars ℂ f]
  have hp : HasFPowerSeriesOnBall p.sum p 0 p.radius := p.hasFPowerSeriesOnBall hpr
  have hsum : p.sum = fun z : ℂ ↦ f.evalAt z := funext fun z ↦ (evalAt_eq_ofScalarsSum f z).symm
  rw [hsum] at hp
  exact hp.analyticAt

/-- The Taylor series at `0` of `f.evalAt` recovers the convergent power series `f`. -/
theorem taylorSeries_evalAt_of_radius_pos {f : ℂ⟦X⟧} (hf : 0 < f.radius) :
    taylorSeries (fun z : ℂ ↦ f.evalAt z) 0 = f := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f
  have hpr : 0 < p.radius := by rwa [← radius_eq_radius_ofScalars ℂ f]
  have hp : HasFPowerSeriesOnBall (fun z : ℂ ↦ f.evalAt z) p 0 p.radius := by
    have h0 := p.hasFPowerSeriesOnBall hpr
    rwa [show p.sum = fun z : ℂ ↦ f.evalAt z from funext fun z ↦ (evalAt_eq_ofScalarsSum f z).symm]
      at h0
  ext n
  rw [hp.hasFPowerSeriesAt.coeff_taylorSeries]
  simp [p, FormalMultilinearSeries.coeff, FormalMultilinearSeries.ofScalars, List.prod_ofFn]

/-- A formal power series in `ℂ⟦X⟧` has positive radius iff it is the Taylor series at `0` of
a function holomorphic at `0`. -/
theorem radius_pos_iff_exists_analyticAt {f : ℂ⟦X⟧} :
    0 < f.radius ↔ ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ taylorSeries g 0 = f := by
  refine ⟨fun hf ↦ ⟨fun z : ℂ ↦ f.evalAt z, analyticAt_of_radius_pos hf,
    taylorSeries_evalAt_of_radius_pos hf⟩, ?_⟩
  rintro ⟨g, hg, rfl⟩
  have hr : 0 < (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n (taylorSeries g 0)).radius :=
    (analyticGerms.mem_range_taylorSeriesAlgHom_iff (𝕜 := ℂ) (a := (0 : ℂ))).mp
      ⟨analyticGerms.ofAnalyticAt g hg, by simp⟩
  rwa [radius_eq_radius_ofScalars ℂ]

private lemma analyticAt_polynomial_eval (P : Polynomial ℂ) (z₀ : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ P.eval z) z₀ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : (fun z : ℂ ↦ (p + q).eval z) =
        (fun z : ℂ ↦ p.eval z) + (fun z : ℂ ↦ q.eval z) := by
      ext z; simp
    rw [hadd]
    exact hp.add hq
  | monomial k a =>
    have hmon : (fun z : ℂ ↦ (Polynomial.monomial k a).eval z) =
        (fun _ : ℂ ↦ a) * ((fun z : ℂ ↦ z) ^ k) := by
      ext z; simp
    rw [hmon]
    exact (analyticAt_const (v := a)).mul (analyticAt_id.pow k)

private lemma taylorSeries_polynomial_eval (P : Polynomial ℂ) :
    taylorSeries (fun z : ℂ ↦ P.eval z) 0 = (P : ℂ⟦X⟧) := by
  have hX : taylorSeries (fun z : ℂ ↦ z) 0 = X := by
    simpa using (taylorSeries_sub_const (𝕜 := ℂ) (a := 0))
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : (fun z : ℂ ↦ (p + q).eval z) =
        (fun z : ℂ ↦ p.eval z) + (fun z : ℂ ↦ q.eval z) := by
      ext z; simp
    rw [hadd, taylorSeries_add (analyticAt_polynomial_eval p 0) (analyticAt_polynomial_eval q 0),
      hp, hq, Polynomial.coe_add]
  | monomial k a =>
    have hmon : (fun z : ℂ ↦ (Polynomial.monomial k a).eval z) =
        (fun _ : ℂ ↦ a) * ((fun z : ℂ ↦ z) ^ k) := by
      ext z; simp
    rw [hmon, Polynomial.coe_monomial,
      taylorSeries_mul analyticAt_const (analyticAt_id.pow k), taylorSeries_const,
      taylorSeries_pow analyticAt_id k, hX, ← monomial_eq_C_mul_X_pow]

private lemma eq_trunc_add_pow_mul_of_analyticAt {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), f z = (trunc (n + 1) (taylorSeries f 0)).eval z + z ^ (n + 1) * r z := by
  have hrad : 0 < (taylorSeries f 0).radius :=
    radius_pos_iff_exists_analyticAt.mpr ⟨f, hf, rfl⟩
  set P := trunc (n + 1) (taylorSeries f 0)
  set S : ℂ⟦X⟧ := mk fun k ↦ coeff (k + (n + 1)) (taylorSeries f 0)
  have hS_rad : 0 < S.radius := by
    rw [radius_pos_iff] at hrad ⊢
    obtain ⟨ρ, hρ, hrest⟩ := hrad
    refine ⟨ρ, hρ, ?_⟩
    rw [isRestricted_iff'] at hrest ⊢
    have hshift := hrest.comp (Filter.tendsto_add_atTop_nat (n + 1))
    have hρ0 : ρ ≠ 0 := hρ.ne'
    have hmul : (fun k ↦ ‖coeff k S‖ * ρ ^ k) =
        fun k ↦ (‖coeff (k + (n + 1)) (taylorSeries f 0)‖ * ρ ^ (k + (n + 1))) *
          (ρ⁻¹ ^ (n + 1)) := by
      ext k
      simp only [S, coeff_mk]
      have hcancel : ρ ^ (n + 1) * ρ⁻¹ ^ (n + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hρ0, one_pow]
      calc
        ‖coeff (k + (n + 1)) (taylorSeries f 0)‖ * ρ ^ k
            = ‖coeff (k + (n + 1)) (taylorSeries f 0)‖ * ρ ^ k *
                (ρ ^ (n + 1) * ρ⁻¹ ^ (n + 1)) := by rw [hcancel, mul_one]
        _ = ‖coeff (k + (n + 1)) (taylorSeries f 0)‖ * (ρ ^ k * ρ ^ (n + 1)) *
                ρ⁻¹ ^ (n + 1) := by ring
        _ = ‖coeff (k + (n + 1)) (taylorSeries f 0)‖ * ρ ^ (k + (n + 1)) *
                ρ⁻¹ ^ (n + 1) := by rw [← pow_add]
    rw [hmul]
    simpa using hshift.mul_const (ρ⁻¹ ^ (n + 1))
  have hseries_eq : taylorSeries f 0 = (P : ℂ⟦X⟧) + X ^ (n + 1) * S := by
    ext k
    rw [map_add, Polynomial.coeff_coe, coeff_trunc, coeff_X_pow_mul']
    by_cases hk : k < n + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim),
        ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hk h).elim), add_zero]
    · have hle : n + 1 ≤ k := not_lt.mp hk
      rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), zero_add]
      simp [S, Nat.sub_add_cancel hle]
  have hP_an : AnalyticAt ℂ (fun z : ℂ ↦ P.eval z) 0 := analyticAt_polynomial_eval P 0
  have hS_an : AnalyticAt ℂ (fun z : ℂ ↦ S.evalAt z) 0 := analyticAt_of_radius_pos hS_rad
  have hXn_an : AnalyticAt ℂ ((fun z : ℂ ↦ z) ^ (n + 1)) 0 := analyticAt_id.pow (n + 1)
  have hX : taylorSeries (fun z : ℂ ↦ z) 0 = X := by
    simpa using (taylorSeries_sub_const (𝕜 := ℂ) (a := 0))
  have hev : taylorSeries (fun z : ℂ ↦ P.eval z + z ^ (n + 1) * S.evalAt z) 0 =
      taylorSeries f 0 := by
    have hfun : (fun z : ℂ ↦ P.eval z + z ^ (n + 1) * S.evalAt z) =
        (fun z : ℂ ↦ P.eval z) + ((fun z : ℂ ↦ z) ^ (n + 1) * fun z : ℂ ↦ S.evalAt z) := rfl
    rw [hfun, taylorSeries_add hP_an (hXn_an.mul hS_an),
      taylorSeries_mul hXn_an hS_an, taylorSeries_pow analyticAt_id (n + 1),
      taylorSeries_evalAt_of_radius_pos hS_rad, taylorSeries_polynomial_eval P, hX, ← hseries_eq]
  have hgerm : analyticGerms.ofAnalyticAt (fun z : ℂ ↦ P.eval z + z ^ (n + 1) * S.evalAt z)
      (hP_an.add (hXn_an.mul hS_an)) =
      analyticGerms.ofAnalyticAt f hf := by
    apply analyticGerms.taylorSeriesAlgHom_injective (𝕜 := ℂ) (0 : ℂ)
    simpa [analyticGerms.taylorSeriesAlgHom_ofAnalyticAt] using hev
  have hfg : (fun z : ℂ ↦ P.eval z + z ^ (n + 1) * S.evalAt z) =ᶠ[𝓝 (0 : ℂ)] f := by
    simpa [Filter.Germ.coe_eq] using congrArg Subtype.val hgerm
  exact ⟨fun z : ℂ ↦ S.evalAt z, hS_an, hfg.mono fun z hz ↦ hz.symm⟩

private lemma coeff_eq_of_sub_eq_pow_mul {f g r : ℂ → ℂ} {n : ℕ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hr : AnalyticAt ℂ r 0)
    (heq : ∀ᶠ z in 𝓝 (0 : ℂ), f z - g z = z ^ (n + 1) * r z) :
    ∀ k ≤ n, coeff k (taylorSeries f 0) = coeff k (taylorSeries g 0) := by
  intro k hk
  have hsub : taylorSeries (fun z ↦ f z - g z) 0 =
      taylorSeries (fun z ↦ z ^ (n + 1) * r z) 0 := taylorSeries_congr heq
  have hsub' : taylorSeries (fun z ↦ f z - g z) 0 = taylorSeries f 0 - taylorSeries g 0 := by
    have : (fun z ↦ f z - g z) = f + (-g) := by ext z; simp [sub_eq_add_neg]
    rw [this, taylorSeries_add hf hg.neg]
    have hneg : taylorSeries (-g) 0 = -taylorSeries g 0 := by
      have h0 := taylorSeries_add hg hg.neg
      have hz : g + (-g) = fun _ : ℂ ↦ 0 := by ext z; simp
      rw [hz, taylorSeries_const, map_zero] at h0
      exact eq_neg_of_add_eq_zero_right h0.symm
    rw [hneg, sub_eq_add_neg]
  have hX : taylorSeries (fun z : ℂ ↦ z) 0 = X := by
    simpa using (taylorSeries_sub_const (𝕜 := ℂ) (a := 0))
  have hXn_an : AnalyticAt ℂ ((fun z : ℂ ↦ z) ^ (n + 1)) 0 := analyticAt_id.pow (n + 1)
  have hmul : (fun z : ℂ ↦ z ^ (n + 1) * r z) = (fun z : ℂ ↦ z) ^ (n + 1) * r := rfl
  rw [hsub', hmul, taylorSeries_mul hXn_an hr, taylorSeries_pow analyticAt_id _, hX] at hsub
  have hc := congrArg (coeff k) hsub
  rw [map_sub, coeff_X_pow_mul',
    ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr (Nat.lt_succ_of_le hk) h).elim)] at hc
  exact sub_eq_zero.mp hc

/-- **Chain rule for Taylor series at zero**: if `f, g : ℂ → ℂ` are analytic at `0` with `g 0 = 0`,
then `taylorSeries (f ∘ g) 0 = (taylorSeries f 0).subst (taylorSeries g 0)`. -/
theorem taylorSeries_comp_zero {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0 = 0) :
    taylorSeries (f ∘ g) 0 = (taylorSeries f 0).subst (taylorSeries g 0) := by
  ext n
  have hg_zero_coeff : constantCoeff (taylorSeries g 0) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries, Function.iterate_zero_apply, hg0]
  set P := trunc (n + 1) (taylorSeries f 0)
  set Q := trunc (n + 1) (taylorSeries g 0)
  have hQ0' : Q.coeff 0 = 0 := by
    rw [show Q = trunc (n + 1) (taylorSeries g 0) from rfl, coeff_trunc,
      ite_eq_left_iff.mpr (fun h ↦ (h (Nat.zero_lt_succ n)).elim),
      coeff_zero_eq_constantCoeff_apply, hg_zero_coeff]
  have hQ0_val : Q.eval 0 = 0 := by
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.sum_eq_zero fun i _ ↦ by rcases i with _ | i <;> simp [hQ0']
  obtain ⟨r_g, hrg_an, hrg⟩ := eq_trunc_add_pow_mul_of_analyticAt hg n
  obtain ⟨r_f, hrf_an, hrf⟩ := eq_trunc_add_pow_mul_of_analyticAt hf n
  have hQ_div : ∃ s_Q : ℂ → ℂ, AnalyticAt ℂ s_Q 0 ∧ ∀ z, Q.eval z = z * s_Q z := by
    obtain ⟨S, hS⟩ := (Polynomial.X_dvd_iff (f := Q)).mpr hQ0'
    exact ⟨fun z ↦ S.eval z, analyticAt_polynomial_eval S 0, fun z ↦ by
      rw [hS, Polynomial.eval_mul, Polynomial.eval_X]⟩
  obtain ⟨s_Q, hsQ_an, hsQ⟩ := hQ_div
  have hP_sub : ∃ D : ℂ × ℂ → ℂ, AnalyticAt ℂ D (0, 0) ∧
      ∀ a b : ℂ, P.eval a - P.eval b = (a - b) * D (a, b) := by
    refine ⟨fun p ↦ ∑ k ∈ Finset.range (n + 1), P.coeff k *
        ∑ j ∈ Finset.range k, p.1 ^ j * p.2 ^ (k - 1 - j), ?_, fun a b ↦ ?_⟩
    · have hfn : (fun p : ℂ × ℂ ↦ ∑ k ∈ Finset.range (n + 1), P.coeff k *
          ∑ j ∈ Finset.range k, p.1 ^ j * p.2 ^ (k - 1 - j)) =
          ∑ k ∈ Finset.range (n + 1), (fun _ : ℂ × ℂ ↦ P.coeff k) *
            ∑ j ∈ Finset.range k,
              (fun p : ℂ × ℂ ↦ p.1) ^ j * (fun p : ℂ × ℂ ↦ p.2) ^ (k - 1 - j) := by
        ext p; simp
      rw [hfn]
      exact Finset.analyticAt_sum _ fun k _ ↦ analyticAt_const.mul
        (Finset.analyticAt_sum _ fun j _ ↦ (analyticAt_fst.pow j).mul (analyticAt_snd.pow _))
    · have hsum_P : ∀ x : ℂ, P.eval x = ∑ i ∈ Finset.range (n + 1), P.coeff i * x ^ i := by
        intro x
        rw [Polynomial.eval_eq_sum_range]
        rcases eq_or_ne P 0 with h0 | hne
        · simp [h0]
        · have hd : P.natDegree + 1 ≤ n + 1 := Nat.succ_le_of_lt
            ((Polynomial.natDegree_lt_iff_degree_lt hne).mpr
              (degree_trunc_lt (taylorSeries f 0) (n + 1)))
          refine Finset.sum_subset (Finset.range_mono hd) fun k hk hkn ↦ ?_
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hkn), zero_mul]
      rw [hsum_P a, hsum_P b, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_sub, mul_left_comm]
      congr 1
      rcases k with _ | k
      · simp
      · have hgs := geom_sum₂_mul (R := ℂ) a b (k + 1)
        simp only [Nat.add_sub_cancel] at hgs ⊢
        rw [mul_comm, hgs]
  obtain ⟨D, hD_an, hD⟩ := hP_sub
  have hg_cont : ContinuousAt g 0 := hg.continuousAt
  have hr_err : ∃ R_err : ℂ → ℂ, AnalyticAt ℂ R_err 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), f (g z) - P.eval (Q.eval z) = z ^ (n + 1) * R_err z := by
    have hg_div : ∃ s_g : ℂ → ℂ, AnalyticAt ℂ s_g 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), g z = z * s_g z :=
      ⟨fun z ↦ s_Q z + z ^ n * r_g z, hsQ_an.add ((analyticAt_id.pow n).mul hrg_an),
        hrg.mono fun z hz ↦ by rw [hz, hsQ z, pow_succ']; ring⟩
    obtain ⟨s_g, hsg_an, hsg⟩ := hg_div
    let R_err : ℂ → ℂ := fun z ↦ s_g z ^ (n + 1) * r_f (g z) + r_g z * D (g z, Q.eval z)
    refine ⟨R_err, ?_, ?_⟩
    · have hrf_g : AnalyticAt ℂ (fun z ↦ r_f (g z)) 0 :=
        hrf_an.comp_of_eq hg hg0
      have hD_comp : AnalyticAt ℂ (fun z ↦ D (g z, Q.eval z)) 0 :=
        hD_an.comp_of_eq (hg.prod (analyticAt_polynomial_eval Q 0)) (Prod.ext hg0 hQ0_val)
      exact ((hsg_an.pow (n + 1)).mul hrf_g).add (hrg_an.mul hD_comp)
    · have hfg_nhds : ∀ᶠ z in 𝓝 (0 : ℂ),
          f (g z) = P.eval (g z) + (g z) ^ (n + 1) * r_f (g z) := by
        have hrf' : ∀ᶠ z in 𝓝 (g 0), f z = P.eval z + z ^ (n + 1) * r_f z := by
          simpa [hg0] using hrf
        exact hg_cont.tendsto.eventually hrf'
      filter_upwards [hrg, hsg, hfg_nhds] with z hz_rg hz_sg hz_fg
      have hsub_rg : g z - Q.eval z = z ^ (n + 1) * r_g z := by rw [hz_rg, add_sub_cancel_left]
      have hpow_sg : (g z) ^ (n + 1) = (z * s_g z) ^ (n + 1) := by rw [hz_sg]
      calc
        f (g z) - P.eval (Q.eval z)
            = (f (g z) - P.eval (g z)) + (P.eval (g z) - P.eval (Q.eval z)) := by ring
        _ = (g z) ^ (n + 1) * r_f (g z) + (g z - Q.eval z) * D (g z, Q.eval z) := by
            rw [hz_fg, add_sub_cancel_left, hD]
        _ = (z * s_g z) ^ (n + 1) * r_f (g z) + (z ^ (n + 1) * r_g z) * D (g z, Q.eval z) := by
            rw [hpow_sg, hsub_rg]
        _ = z ^ (n + 1) * R_err z := by
            simp only [R_err, mul_pow]
            ring
  obtain ⟨R_err, hR_an, hR_eq⟩ := hr_err
  have hcomp_an : AnalyticAt ℂ (f ∘ g) 0 := hf.comp_of_eq hg hg0
  have hPQ_an : AnalyticAt ℂ (fun z ↦ P.eval (Q.eval z)) 0 :=
    (analyticAt_polynomial_eval P (Q.eval 0)).comp_of_eq (analyticAt_polynomial_eval Q 0) rfl
  have hcoeff_fg := coeff_eq_of_sub_eq_pow_mul hcomp_an hPQ_an hR_an hR_eq n le_rfl
  rw [hcoeff_fg]
  have hPQ_ts : taylorSeries (fun z ↦ P.eval (Q.eval z)) 0 = (P : ℂ⟦X⟧).subst (Q : ℂ⟦X⟧) := by
    have hcomp_poly : (fun z : ℂ ↦ P.eval (Q.eval z)) = fun z ↦ (P.comp Q).eval z := by
      ext z; simp [Polynomial.eval_comp]
    have hPQ_coe : ((P.comp Q : Polynomial ℂ) : ℂ⟦X⟧) = (P : ℂ⟦X⟧).subst (Q : ℂ⟦X⟧) := by
      have hQ0_subst : HasSubst (Q : ℂ⟦X⟧) :=
        HasSubst.of_constantCoeff_zero' (by
          rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hQ0'])
      calc
        ((P.comp Q : Polynomial ℂ) : ℂ⟦X⟧)
            = PowerSeries.subst (X : ℂ⟦X⟧) ((P.comp Q : Polynomial ℂ) : ℂ⟦X⟧) :=
                (X_subst _).symm
        _ = Polynomial.aeval (X : ℂ⟦X⟧) (P.comp Q) := subst_coe HasSubst.X' (P.comp Q)
        _ = Polynomial.aeval (Polynomial.aeval (X : ℂ⟦X⟧) Q) P := Polynomial.aeval_comp X
        _ = Polynomial.aeval (PowerSeries.subst (X : ℂ⟦X⟧) (Q : ℂ⟦X⟧)) P := by
              rw [← subst_coe HasSubst.X' Q]
        _ = Polynomial.aeval (Q : ℂ⟦X⟧) P := by rw [X_subst]
        _ = (P : ℂ⟦X⟧).subst (Q : ℂ⟦X⟧) := (subst_coe hQ0_subst P).symm
    rw [hcomp_poly, taylorSeries_polynomial_eval (P.comp Q), hPQ_coe]
  rw [hPQ_ts]
  have hQ0'' : constantCoeff (Q : ℂ⟦X⟧) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hQ0']
  have hpow_eq : ∀ k : ℕ, ∀ m ≤ n, coeff m ((Q : ℂ⟦X⟧) ^ k) = coeff m ((taylorSeries g 0) ^ k) := by
    intro k
    induction k with
    | zero => intro m _; simp
    | succ k ihk =>
      intro m hm
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
      have hab' := Finset.mem_antidiagonal.mp hab
      have ha : a ≤ n := by omega
      have hb : b < n + 1 := by omega
      rw [ihk a ha, Polynomial.coeff_coe, coeff_trunc,
        ite_eq_left_iff.mpr (fun h ↦ (h hb).elim)]
  rw [coeff_subst_eq_sum_range _ hQ0'', coeff_subst_eq_sum_range _ hg_zero_coeff]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n + 1 := Finset.mem_range.mp hk
  rw [Polynomial.coeff_coe, coeff_trunc, ite_eq_left_iff.mpr (fun h ↦ (h hk_lt).elim),
    hpow_eq k n le_rfl]

/-- Substitution of two convergent series (with inner constant term zero) is convergent. -/
theorem radius_pos_subst {f g : ℂ⟦X⟧} (hf : 0 < f.radius) (hg : 0 < g.radius)
    (hg0 : constantCoeff g = 0) :
    0 < PowerSeries.radius (PowerSeries.subst g f) := by
  rw [radius_pos_iff_exists_analyticAt] at hf hg ⊢
  obtain ⟨F, hF, rfl⟩ := hf
  obtain ⟨G, hG, rfl⟩ := hg
  have hG0 : G 0 = 0 := by
    simpa [← coeff_zero_eq_constantCoeff_apply] using hg0
  refine ⟨F ∘ G, hF.comp_of_eq hG hG0, ?_⟩
  exact taylorSeries_comp_zero hF hG hG0

/-- Compositional inverse of a convergent coordinate is convergent. -/
theorem radius_pos_substInvOfIsUnit {f : ℂ⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf1 : IsUnit (coeff 1 f)) (hf : 0 < f.radius) :
    0 < (f.substInvOfIsUnit hf1).radius := by
  let F : ℂ → ℂ := fun z ↦ f.evalAt z
  have hFan : AnalyticAt ℂ F 0 := analyticAt_of_radius_pos hf
  have hf_ts : taylorSeries F 0 = f := taylorSeries_evalAt_of_radius_pos hf
  have hderiv : deriv F 0 = coeff 1 f := by
    have h1 := congrArg (coeff 1) hf_ts
    rw [coeff_taylorSeries, Function.iterate_one] at h1
    dsimp [Function.swap] at h1
    rw [dslope_same] at h1
    exact h1
  have hF0 : F 0 = 0 := by simp [F, hf0]
  have hne : deriv F 0 ≠ 0 := hderiv ▸ hf1.ne_zero
  let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv F 0) hne)
  have hL : fderiv ℂ F 0 = (L : ℂ →L[ℂ] ℂ) := by
    apply ContinuousLinearMap.ext_ring
    simp [L]
  obtain ⟨Θ, hΘ_coe, h0_src, -, -, hΘ_symm⟩ := hFan.exists_openPartialHomeomorph hL univ_mem
  have h0_tgt : 0 ∈ Θ.target := by
    simpa [hΘ_coe, hF0] using Θ.map_source h0_src
  have hGan : AnalyticAt ℂ Θ.symm 0 := hΘ_symm 0 h0_tgt
  have hG0 : Θ.symm 0 = 0 := by
    have h := Θ.left_inv h0_src
    rwa [hΘ_coe, hF0] at h
  have hcomp_id : F ∘ Θ.symm =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt] with z hz
    have h := Θ.right_inv hz
    rwa [Function.comp_apply, ← hΘ_coe]
  have hX : taylorSeries (fun z : ℂ ↦ z) 0 = X := by
    simpa using (taylorSeries_sub_const (𝕜 := ℂ) (a := 0))
  have hts_eq : f.subst (taylorSeries Θ.symm 0) = X := by
    rw [← hf_ts, ← taylorSeries_comp_zero hFan hGan hG0, taylorSeries_congr hcomp_id]
    exact hX
  have hts_g0 : HasSubst (taylorSeries Θ.symm 0) :=
    HasSubst.of_constantCoeff_zero' (by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries,
        Function.iterate_zero_apply, hG0])
  have hinv_eq : taylorSeries Θ.symm 0 = f.substInvOfIsUnit hf1 :=
    eq_substInvOfIsUnit_of_subst_eq_X (P := f) hf0 hf1 hts_g0 hts_eq
  rw [← hinv_eq]
  exact radius_pos_iff_exists_analyticAt.mpr ⟨Θ.symm, hGan, rfl⟩

/-- `evalAt` of a composition matches composition of `evalAt` near `0`. -/
theorem eventually_evalAt_subst {f g : ℂ⟦X⟧} (hf : 0 < f.radius) (hg : 0 < g.radius)
    (hg0 : constantCoeff g = 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      PowerSeries.evalAt (PowerSeries.subst g f : ℂ⟦X⟧) z = f.evalAt (g.evalAt z) := by
  have hfg : 0 < PowerSeries.radius (PowerSeries.subst g f) := radius_pos_subst hf hg hg0
  have h1 : AnalyticAt ℂ
      (fun z : ℂ ↦ PowerSeries.evalAt (PowerSeries.subst g f : ℂ⟦X⟧) z) 0 :=
    analyticAt_of_radius_pos hfg
  have h2 : AnalyticAt ℂ (fun z : ℂ ↦ f.evalAt (g.evalAt z)) 0 :=
    (analyticAt_of_radius_pos hf).comp_of_eq (analyticAt_of_radius_pos hg) (by simp [hg0])
  have hcomp : (fun z : ℂ ↦ f.evalAt (g.evalAt z)) =
      (fun z : ℂ ↦ f.evalAt z) ∘ (fun z : ℂ ↦ g.evalAt z) := rfl
  have hts : taylorSeries
      (fun z : ℂ ↦ PowerSeries.evalAt (PowerSeries.subst g f : ℂ⟦X⟧) z) 0 =
      taylorSeries (fun z : ℂ ↦ f.evalAt (g.evalAt z)) 0 := by
    rw [taylorSeries_evalAt_of_radius_pos hfg, hcomp,
      taylorSeries_comp_zero (analyticAt_of_radius_pos hf) (analyticAt_of_radius_pos hg)
        (by simp [hg0]),
      taylorSeries_evalAt_of_radius_pos hf, taylorSeries_evalAt_of_radius_pos hg]
  have hgerm : analyticGerms.ofAnalyticAt
      (fun z : ℂ ↦ PowerSeries.evalAt (PowerSeries.subst g f : ℂ⟦X⟧) z) h1 =
      analyticGerms.ofAnalyticAt (fun z : ℂ ↦ f.evalAt (g.evalAt z)) h2 := by
    apply analyticGerms.taylorSeriesAlgHom_injective (𝕜 := ℂ) (0 : ℂ)
    simpa [analyticGerms.taylorSeriesAlgHom_ofAnalyticAt] using hts
  have hev : (fun z : ℂ ↦ PowerSeries.evalAt (PowerSeries.subst g f : ℂ⟦X⟧) z) =ᶠ[𝓝 (0 : ℂ)]
      (fun z : ℂ ↦ f.evalAt (g.evalAt z)) := by
    simpa [Filter.Germ.coe_eq] using congrArg Subtype.val hgerm
  exact hev

/-- `evalAt` of `substInvOfIsUnit` is a two-sided local analytic inverse near `0`. -/
theorem eventually_evalAt_substInvOfIsUnit {f : ℂ⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf1 : IsUnit (coeff 1 f)) (hf : 0 < f.radius) :
    (∀ᶠ z in 𝓝 (0 : ℂ), f.evalAt ((f.substInvOfIsUnit hf1).evalAt z) = z) ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), (f.substInvOfIsUnit hf1).evalAt (f.evalAt z) = z) := by
  have hinv_r := radius_pos_substInvOfIsUnit hf0 hf1 hf
  have hinv_0 : constantCoeff (f.substInvOfIsUnit hf1) = 0 := constantCoeff_substInvOfIsUnit f hf1
  constructor
  · have hcomp := eventually_evalAt_subst hf hinv_r hinv_0
    rw [subst_substInvOfIsUnit_right f hf0 hf1] at hcomp
    refine hcomp.mono fun z hz ↦ ?_
    simpa [evalAt_X] using hz.symm
  · have hcomp := eventually_evalAt_subst hinv_r hf hf0
    rw [subst_substInvOfIsUnit_left f hf0 hf1] at hcomp
    refine hcomp.mono fun z hz ↦ ?_
    simpa [evalAt_X] using hz.symm

private lemma radius_X_pos : 0 < (X : ℂ⟦X⟧).radius := by
  have hp : ((Polynomial.X : Polynomial ℂ) : ℂ⟦X⟧) = X := by simp
  rw [← hp, radius_coe]
  exact ENNReal.zero_lt_top

/-- `ℱ_*` as a subgroup of `TauCeti.FormalCoordinate ℂ`. -/
noncomputable def convergentCoordSubgroup : Subgroup (FormalCoordinate ℂ) where
  carrier := {v | IsConvergentCoord v}
  one_mem' := radius_X_pos
  mul_mem' {_ w} hv hw := radius_pos_subst hv hw w.constantCoeff_toPowerSeries
  inv_mem' {v} hv := radius_pos_substInvOfIsUnit v.constantCoeff_toPowerSeries v.isUnit_coeff_one hv

/-- `ℱ_{odd *}` as a subgroup of `TauCeti.FormalCoordinate ℂ`. -/
noncomputable def oddConvergentCoordSubgroup : Subgroup (FormalCoordinate ℂ) where
  carrier := {v | IsConvergentCoord v ∧ IsOddSeries v.toPowerSeries}
  one_mem' := ⟨radius_X_pos, isOddSeries_X⟩
  mul_mem' {v w} hv hw := by
    refine ⟨radius_pos_subst hv.1 hw.1 w.constantCoeff_toPowerSeries, ?_⟩
    rw [FormalCoordinate.toPowerSeries_mul]
    exact hv.2.subst_odd hw.2 w.constantCoeff_toPowerSeries
  inv_mem' {v} hv := by
    refine ⟨radius_pos_substInvOfIsUnit v.constantCoeff_toPowerSeries v.isUnit_coeff_one hv.1, ?_⟩
    exact hv.2.substInv v.constantCoeff_toPowerSeries v.isUnit_coeff_one

theorem isConvergent_coordInvolution {v : FormalCoordinate ℂ} (hv : IsConvergentCoord v) :
    IsConvergentCoord (coordInvolution v) := by
  have h1 : IsConvergentCoord (FormalCoordinate.homothety (-1 : ℂˣ)) := by
    have heq : (FormalCoordinate.homothety (-1 : ℂˣ)).toPowerSeries = (-X : ℂ⟦X⟧) := by
      simp
    rw [IsConvergentCoord, heq]
    have hneg_r : (-X : ℂ⟦X⟧).radius = (X : ℂ⟦X⟧).radius :=
      le_antisymm (radius_le_radius_of_norm_coeff_le fun n ↦ by simp)
        (radius_le_radius_of_norm_coeff_le fun n ↦ by simp)
    rw [hneg_r]
    exact radius_X_pos
  exact convergentCoordSubgroup.mul_mem
    (convergentCoordSubgroup.mul_mem (convergentCoordSubgroup.inv_mem hv) h1) hv

theorem isConvergent_oddInversePart {v : FormalCoordinate ℂ} (hv : IsConvergentCoord v) :
    0 < (oddInversePart v).radius := by
  have hinv : 0 < v⁻¹.toPowerSeries.radius := convergentCoordSubgroup.inv_mem hv
  let negv : ℂ⟦X⟧ := PowerSeries.subst (-X : ℂ⟦X⟧) v⁻¹.toPowerSeries
  have hneg : 0 < negv.radius := by
    have hneg_r : (-X : ℂ⟦X⟧).radius = (X : ℂ⟦X⟧).radius :=
      le_antisymm (radius_le_radius_of_norm_coeff_le fun n ↦ by simp)
        (radius_le_radius_of_norm_coeff_le fun n ↦ by simp)
    exact radius_pos_subst hinv (hneg_r ▸ radius_X_pos) (by simp)
  rw [oddInversePart_def, sub_eq_add_neg]
  refine (lt_min hinv hneg).trans_le ?_
  calc
    min v⁻¹.toPowerSeries.radius negv.radius
        = min v⁻¹.toPowerSeries.radius (-negv).radius := by
          congr 1
          exact le_antisymm (radius_le_radius_of_norm_coeff_le fun n ↦ by simp)
            (radius_le_radius_of_norm_coeff_le fun n ↦ by simp)
    _ ≤ (v⁻¹.toPowerSeries + -negv).radius :=
          min_radius_le_radius_add _ _

theorem isConvergent_oddInversePartCoord {v : FormalCoordinate ℂ} (hv : IsConvergentCoord v) :
    IsConvergentCoord (oddInversePartCoord v) :=
  isConvergent_oddInversePart hv

theorem isConvergent_coordOfOddAndInvolution {ψ h : FormalCoordinate ℂ}
    (hψ : IsConvergentCoord ψ) (hhc : IsConvergentCoord h) (hh : IsInvolution h) :
    IsConvergentCoord (coordOfOddAndInvolution ψ h hh) := by
  have hd_rad : 0 < (X - h.toPowerSeries).radius := by
    have hneg_h : (-h.toPowerSeries).radius = h.toPowerSeries.radius :=
      le_antisymm (radius_le_radius_of_norm_coeff_le fun n ↦ by simp)
        (radius_le_radius_of_norm_coeff_le fun n ↦ by simp)
    rw [sub_eq_add_neg]
    exact (lt_min radius_X_pos (hneg_h ▸ hhc)).trans_le (min_radius_le_radius_add _ _)
  have hd : IsConvergentCoord (subInvolutionCoord h hh) := hd_rad
  rw [coordOfOddAndInvolution_def]
  exact convergentCoordSubgroup.mul_mem (convergentCoordSubgroup.inv_mem hψ) hd

/-- **Proposition 3.1, bijection on convergent coordinates**:
`v ↦ (ψ_v, h_v)` determines a bijection `ℱ_* ≃ ℱ_{odd *} × ℱ_inv`. -/
noncomputable def convergentCoordEquivOddAndInvolution :
    {v : FormalCoordinate ℂ // IsConvergentCoord v} ≃
      {ψ : FormalCoordinate ℂ // IsConvergentCoord ψ ∧ IsOddSeries ψ.toPowerSeries} ×
      {h : FormalCoordinate ℂ // IsConvergentCoord h ∧ IsInvolution h} where
  toFun v :=
    (⟨oddInversePartCoord v.1, isConvergent_oddInversePartCoord v.2, oddInversePart_isOdd v.1⟩,
     ⟨coordInvolution v.1, isConvergent_coordInvolution v.2, coordInvolution_isInvolution v.1⟩)
  invFun p :=
    ⟨coordOfOddAndInvolution p.1.1 p.2.1 p.2.2.2,
     isConvergent_coordOfOddAndInvolution p.1.2.1 p.2.2.1 p.2.2.2⟩
  left_inv v := by
    ext1
    exact coordOfOddAndInvolution_eq_of_sub_eq (coordInvolution_isInvolution v.1)
      (sub_coordInvolution_eq_oddInversePart_subst v.1)
  right_inv p := by
    rcases p with ⟨⟨ψ, hψc, hψo⟩, ⟨h, hhc, hhi⟩⟩
    set v := coordOfOddAndInvolution ψ h hhi
    have heq : X - h.toPowerSeries = ψ.toPowerSeries.subst v.toPowerSeries :=
      (subst_coordOfOddAndInvolution ψ h hhi).symm
    obtain ⟨hh_eq, hψ_eq⟩ := unique_involution_odd_factorization hhi hψo heq
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact FormalCoordinate.ext (by rw [toPowerSeries_oddInversePartCoord, ← hψ_eq])
    · exact hh_eq.symm

end AnalyticPowerSeriesBridge

end Papers.arxiv_2608_24624
