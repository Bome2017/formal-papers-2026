module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Wilson, "A face-isolation proof of
   the two-variable Gaussian Moments Conjecture", arXiv:2607.23887,
   https://arxiv.org/abs/2607.23887. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Complex Coordinates, Gaussian Moments, and One-Sided Weights

This module formalizes Section 2 of Michael Wilson's paper *A face-isolation proof of the
two-variable Gaussian Moments Conjecture* (`arXiv:2607.23887`), under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2607_23887.coordZ`, `Papers.arxiv_2607_23887.coordW`: complex linear
  coordinates $Z = (X + iY)/\sqrt{2}$ and $W = (X - iY)/\sqrt{2}$ in $\mathbb{C}[X, Y]$.
* `Papers.arxiv_2607_23887.zwToXYAlgEquiv`, `Papers.arxiv_2607_23887.xyToZWAlgEquiv`:
  mutual inverse $\mathbb{C}$-algebra automorphisms between $\mathbb{C}[Z, W]$ and
  $\mathbb{C}[X, Y]$, preserving total degree.
* `Papers.arxiv_2607_23887.monomialWeight`: the monomial weight $\mathrm{wt}(Z^a W^b) = a - b$.
* `Papers.arxiv_2607_23887.stdGaussian2D`, `Papers.arxiv_2607_23887.polyExpectation`:
  standard 2D real Gaussian measure and polynomial expectation $\mathbb{E}[P(X, Y)]$.
* `Papers.arxiv_2607_23887.expectation_zwMonomial`: $\mathbb{E}[Z^a W^b] = \delta_{ab} a!$.
* `Papers.arxiv_2607_23887.one_sided_weights`: one-sided weight vanishing of $\mathbb{E}[P^m]$
  and $\mathbb{E}[Q P^m]$ for $m > \deg Q$.
-/

public section

namespace Papers.arxiv_2607_23887

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

/-! ### Complex coordinates and change-of-variables algebra equivalence -/

/-- Complex coordinate `Z = (X + iY) / √2` in `ℂ[X, Y]`. -/
noncomputable def coordZ : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) *
    (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1)

/-- Definitional equation for `coordZ`. -/
theorem coordZ_def :
    coordZ = MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) *
      (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) := by
  rfl

/-- Complex coordinate `W = (X - iY) / √2` in `ℂ[X, Y]`. -/
noncomputable def coordW : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) *
    (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1)

/-- Definitional equation for `coordW`. -/
theorem coordW_def :
    coordW = MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) *
      (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1) := by
  rfl

private lemma sqrt_two_complex_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma sqrt_two_inv_mul_inv :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← sq, sqrt_two_complex_sq]

@[simp]
private lemma fin2_cases_one {α : Type*} (a b : α) :
    Fin.cases a (fun _ ↦ b) (1 : Fin 2) = b :=
  rfl

private noncomputable def zwToXYHom : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval (Fin.cases coordZ (fun _ ↦ coordW))

private noncomputable def xyToZWHom : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval
    (Fin.cases
      (MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) * (MvPolynomial.X 0 + MvPolynomial.X 1))
      (fun _ ↦ MvPolynomial.C (-Complex.I * (Real.sqrt 2 : ℂ)⁻¹) *
        (MvPolynomial.X 0 - MvPolynomial.X 1)))

private lemma zwToXYHom_comp_xyToZWHom :
    zwToXYHom.comp xyToZWHom = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  fin_cases i
  · change zwToXYHom (xyToZWHom (MvPolynomial.X 0)) = MvPolynomial.X 0
    simp only [zwToXYHom, xyToZWHom, MvPolynomial.aeval_X, Fin.cases_zero, fin2_cases_one,
      map_mul, map_add, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, coordZ_def, coordW_def]
    have h1 : MvPolynomial.C (σ := Fin 2) ((Real.sqrt 2 : ℂ)⁻¹) *
        (MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) *
            (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) +
          MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) *
            (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1)) =
        MvPolynomial.C (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2) *
          MvPolynomial.X 0 := by
      simp only [map_mul, map_ofNat]
      ring
    rw [h1, sqrt_two_inv_mul_inv, inv_mul_cancel₀ (by norm_num), map_one, one_mul]
  · change zwToXYHom (xyToZWHom (MvPolynomial.X 1)) = MvPolynomial.X 1
    simp only [zwToXYHom, xyToZWHom, MvPolynomial.aeval_X, Fin.cases_zero, fin2_cases_one,
      map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, coordZ_def, coordW_def]
    have h1 : MvPolynomial.C (σ := Fin 2) (-Complex.I) *
        MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) *
        (MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) *
            (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) -
          MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) *
            (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1)) =
        MvPolynomial.C ((-Complex.I * Complex.I) *
            (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2)) *
          MvPolynomial.X 1 := by
      simp only [map_mul, map_ofNat, MvPolynomial.C_neg]
      ring
    rw [h1, neg_mul, Complex.I_mul_I, neg_neg, sqrt_two_inv_mul_inv,
      inv_mul_cancel₀ (by norm_num), mul_one, map_one, one_mul]

private lemma xyToZWHom_comp_zwToXYHom :
    xyToZWHom.comp zwToXYHom = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  fin_cases i
  · change xyToZWHom (zwToXYHom (MvPolynomial.X 0)) = MvPolynomial.X 0
    simp only [zwToXYHom, xyToZWHom, MvPolynomial.aeval_X, Fin.cases_zero, fin2_cases_one,
      coordZ_def, map_mul, map_add, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    have h1 : MvPolynomial.C (σ := Fin 2) ((Real.sqrt 2 : ℂ)⁻¹) *
        (MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) * (MvPolynomial.X 0 + MvPolynomial.X 1) +
          MvPolynomial.C Complex.I *
            (MvPolynomial.C (-Complex.I) * MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) *
              (MvPolynomial.X 0 - MvPolynomial.X 1))) =
        MvPolynomial.C (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) *
            (1 + Complex.I * -Complex.I)) * MvPolynomial.X 0 +
          MvPolynomial.C (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) *
            (1 - Complex.I * -Complex.I)) * MvPolynomial.X 1 := by
      simp only [map_mul, map_add, map_sub, map_one, MvPolynomial.C_neg]
      ring
    rw [h1, mul_neg, Complex.I_mul_I, neg_neg, sub_self, mul_zero, map_zero, zero_mul, add_zero,
      sqrt_two_inv_mul_inv, show (1 + 1 : ℂ) = 2 by norm_num, inv_mul_cancel₀ (by norm_num),
      map_one, one_mul]
  · change xyToZWHom (zwToXYHom (MvPolynomial.X 1)) = MvPolynomial.X 1
    simp only [zwToXYHom, xyToZWHom, MvPolynomial.aeval_X, Fin.cases_zero, fin2_cases_one,
      coordW_def, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    have h1 : MvPolynomial.C (σ := Fin 2) ((Real.sqrt 2 : ℂ)⁻¹) *
        (MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) * (MvPolynomial.X 0 + MvPolynomial.X 1) -
          MvPolynomial.C Complex.I *
            (MvPolynomial.C (-Complex.I) * MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) *
              (MvPolynomial.X 0 - MvPolynomial.X 1))) =
        MvPolynomial.C (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) *
            (1 - Complex.I * -Complex.I)) * MvPolynomial.X 0 +
          MvPolynomial.C (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) *
            (1 + Complex.I * -Complex.I)) * MvPolynomial.X 1 := by
      simp only [map_mul, map_add, map_sub, map_one, MvPolynomial.C_neg]
      ring
    rw [h1, mul_neg, Complex.I_mul_I, neg_neg, sub_self, mul_zero, map_zero, zero_mul, zero_add,
      sqrt_two_inv_mul_inv, show (1 + 1 : ℂ) = 2 by norm_num, inv_mul_cancel₀ (by norm_num),
      map_one, one_mul]

/-- The `ℂ`-algebra equivalence sending `(Z, W)`-polynomials (`X 0 ↦ Z`, `X 1 ↦ W`) to
`(X, Y)`-polynomials in `ℂ[X, Y]`. -/
noncomputable def zwToXYAlgEquiv : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  AlgEquiv.ofAlgHom zwToXYHom xyToZWHom zwToXYHom_comp_xyToZWHom xyToZWHom_comp_zwToXYHom

/-- Definitional equation for the underlying algebra homomorphism of `zwToXYAlgEquiv`. -/
theorem zwToXYAlgEquiv_toAlgHom_def :
    zwToXYAlgEquiv.toAlgHom = MvPolynomial.aeval (Fin.cases coordZ (fun _ ↦ coordW)) := by rfl

/-- The `ℂ`-algebra equivalence converting `P ∈ ℂ[X, Y]` into its `(Z, W)`-coordinate
polynomial `P_zw ∈ ℂ[Z, W]`. -/
noncomputable def xyToZWAlgEquiv : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  zwToXYAlgEquiv.symm

/-- Definitional equation for `xyToZWAlgEquiv`. -/
theorem xyToZWAlgEquiv_def : xyToZWAlgEquiv = zwToXYAlgEquiv.symm := by rfl

/-- Application formula for `zwToXYAlgEquiv`. -/
theorem zwToXYAlgEquiv_apply (P : MvPolynomial (Fin 2) ℂ) :
    zwToXYAlgEquiv P = MvPolynomial.aeval (Fin.cases coordZ (fun _ ↦ coordW)) P := by rfl

/-- Application formula for `xyToZWAlgEquiv`. -/
theorem xyToZWAlgEquiv_apply (P : MvPolynomial (Fin 2) ℂ) :
    xyToZWAlgEquiv P = MvPolynomial.aeval
      (Fin.cases (MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) * (MvPolynomial.X 0 + MvPolynomial.X 1))
        (fun _ ↦ MvPolynomial.C (-Complex.I * (Real.sqrt 2 : ℂ)⁻¹) *
          (MvPolynomial.X 0 - MvPolynomial.X 1))) P := by rfl

/-- `zwToXYAlgEquiv` maps `X 0` (`Z`) to `coordZ`. -/
@[simp]
theorem zwToXYAlgEquiv_X_zero : zwToXYAlgEquiv (MvPolynomial.X 0) = coordZ := by
  simp [zwToXYAlgEquiv_apply]

/-- `zwToXYAlgEquiv` maps `X 1` (`W`) to `coordW`. -/
@[simp]
theorem zwToXYAlgEquiv_X_one : zwToXYAlgEquiv (MvPolynomial.X 1) = coordW := by
  simp [zwToXYAlgEquiv_apply]

/-- `xyToZWAlgEquiv` maps `X 0` (`X`) to `(Z + W) / √2`. -/
@[simp]
theorem xyToZWAlgEquiv_X_zero :
    xyToZWAlgEquiv (MvPolynomial.X 0) =
      MvPolynomial.C ((Real.sqrt 2 : ℂ)⁻¹) * (MvPolynomial.X 0 + MvPolynomial.X 1) := by
  simp [xyToZWAlgEquiv_apply]

/-- `xyToZWAlgEquiv` maps `X 1` (`Y`) to `-i (Z - W) / √2`. -/
@[simp]
theorem xyToZWAlgEquiv_X_one :
    xyToZWAlgEquiv (MvPolynomial.X 1) =
      MvPolynomial.C (-Complex.I * (Real.sqrt 2 : ℂ)⁻¹) *
        (MvPolynomial.X 0 - MvPolynomial.X 1) := by
  rw [xyToZWAlgEquiv_apply, MvPolynomial.aeval_X, fin2_cases_one]

/-- `xyToZWAlgEquiv` sends `coordZ` to `X 0`. -/
@[simp]
theorem xyToZWAlgEquiv_coordZ : xyToZWAlgEquiv coordZ = MvPolynomial.X 0 := by
  rw [← zwToXYAlgEquiv_X_zero, xyToZWAlgEquiv_def, AlgEquiv.symm_apply_apply]

/-- `xyToZWAlgEquiv` sends `coordW` to `X 1`. -/
@[simp]
theorem xyToZWAlgEquiv_coordW : xyToZWAlgEquiv coordW = MvPolynomial.X 1 := by
  rw [← zwToXYAlgEquiv_X_one, xyToZWAlgEquiv_def, AlgEquiv.symm_apply_apply]

private lemma totalDegree_algHom_le_of_X_le_one
    (φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (hX : ∀ i : Fin 2, (φ (MvPolynomial.X i)).totalDegree ≤ 1)
    (P : MvPolynomial (Fin 2) ℂ) : (φ P).totalDegree ≤ P.totalDegree := by
  classical
  have hsum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (f : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) ℂ),
      (∑ α ∈ s, f α).totalDegree ≤ s.sup fun α ↦ (f α).totalDegree := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)
  conv_lhs => rw [P.as_sum, map_sum]
  refine (hsum P.support _).trans (Finset.sup_le fun α hα ↦ ?_)
  have hmon : MvPolynomial.monomial α (P.coeff α) =
      P.coeff α • ∏ i : Fin 2, MvPolynomial.X i ^ α i := by
    have hprod : ∏ i : Fin 2, MvPolynomial.X i ^ α i = MvPolynomial.monomial α (1 : ℂ) := by
      rw [← MvPolynomial.prod_X_pow_eq_monomial]
      refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [hprod, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, map_prod]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  have hdeg_prod : (∏ i : Fin 2, φ (MvPolynomial.X i ^ α i)).totalDegree ≤
      (α.sum fun _ e ↦ e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.prod_univ_two, Fin.sum_univ_two,
      map_pow, map_pow]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h0 := (MvPolynomial.totalDegree_pow (φ (MvPolynomial.X 0)) (α 0)).trans
      (Nat.mul_le_mul_left (α 0) (hX 0))
    have h1 := (MvPolynomial.totalDegree_pow (φ (MvPolynomial.X 1)) (α 1)).trans
      (Nat.mul_le_mul_left (α 1) (hX 1))
    simpa [mul_one] using Nat.add_le_add h0 h1
  exact hdeg_prod.trans (MvPolynomial.le_totalDegree hα)

/-- Total degree is preserved by `zwToXYAlgEquiv`. -/
theorem zwToXYAlgEquiv_totalDegree (P : MvPolynomial (Fin 2) ℂ) :
    (zwToXYAlgEquiv P).totalDegree = P.totalDegree := by
  have h1 : (zwToXYAlgEquiv P).totalDegree ≤ P.totalDegree := by
    refine totalDegree_algHom_le_of_X_le_one zwToXYAlgEquiv.toAlgHom (fun i ↦ ?_) P
    fin_cases i
    · change (zwToXYAlgEquiv (MvPolynomial.X 0)).totalDegree ≤ 1
      rw [zwToXYAlgEquiv_X_zero, coordZ_def]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
    · change (zwToXYAlgEquiv (MvPolynomial.X 1)).totalDegree ≤ 1
      rw [zwToXYAlgEquiv_X_one, coordW_def]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  have h2 : (xyToZWAlgEquiv (zwToXYAlgEquiv P)).totalDegree ≤ (zwToXYAlgEquiv P).totalDegree := by
    refine totalDegree_algHom_le_of_X_le_one xyToZWAlgEquiv.toAlgHom (fun i ↦ ?_) _
    fin_cases i
    · change (xyToZWAlgEquiv (MvPolynomial.X 0)).totalDegree ≤ 1
      rw [xyToZWAlgEquiv_X_zero]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
    · change (xyToZWAlgEquiv (MvPolynomial.X 1)).totalDegree ≤ 1
      rw [xyToZWAlgEquiv_X_one]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  rw [xyToZWAlgEquiv_def, AlgEquiv.symm_apply_apply] at h2
  exact le_antisymm h1 h2

/-- Total degree is preserved by `xyToZWAlgEquiv`. -/
theorem xyToZWAlgEquiv_totalDegree (P : MvPolynomial (Fin 2) ℂ) :
    (xyToZWAlgEquiv P).totalDegree = P.totalDegree := by
  have h := zwToXYAlgEquiv_totalDegree (xyToZWAlgEquiv P)
  rw [xyToZWAlgEquiv_def, AlgEquiv.apply_symm_apply] at h
  exact h.symm

/-! ### Monomial weight -/

/-- Monomial weight `wt(Z^a W^b) = a - b` on exponent pairs `α : Fin 2 →₀ ℕ`. -/
def monomialWeight (α : Fin 2 →₀ ℕ) : ℤ := (α 0 : ℤ) - (α 1 : ℤ)

/-- Unapplied definitional equation for `monomialWeight`. -/
theorem monomialWeight_def : monomialWeight = fun α : Fin 2 →₀ ℕ ↦ (α 0 : ℤ) - (α 1 : ℤ) := by rfl

/-- Evaluation formula for `monomialWeight`. -/
@[simp]
theorem monomialWeight_apply (α : Fin 2 →₀ ℕ) : monomialWeight α = (α 0 : ℤ) - (α 1 : ℤ) := by rfl

/-- Additivity of `monomialWeight` on exponent sums. -/
theorem monomialWeight_add (α β : Fin 2 →₀ ℕ) :
    monomialWeight (α + β) = monomialWeight α + monomialWeight β := by
  simp only [monomialWeight_apply, Finsupp.add_apply, Nat.cast_add]; ring

/-- The zero exponent has weight zero. -/
theorem monomialWeight_zero : monomialWeight 0 = 0 := by simp [monomialWeight_apply]

/-- For every exponent pair `(a, b)`, `|a - b| ≤ a + b`. -/
theorem abs_monomialWeight_le_sum (α : Fin 2 →₀ ℕ) :
    |monomialWeight α| ≤ ((α.sum fun _ e ↦ e : ℕ) : ℤ) := by
  rw [monomialWeight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, Nat.cast_add,
    abs_le]
  constructor <;> omega

/-! ### Standard 2D Gaussian measure and polynomial expectation -/

/-- The standard two-dimensional real Gaussian measure `𝒩(0, 1) ⊗ 𝒩(0, 1)` on `ℝ × ℝ`. -/
noncomputable def stdGaussian2D : MeasureTheory.Measure (ℝ × ℝ) :=
  (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)

/-- Definitional equation for `stdGaussian2D`. -/
theorem stdGaussian2D_def :
    stdGaussian2D =
      (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1) := by rfl

/-- Expectation `𝔼[P(X, Y)]` of a complex bivariate polynomial `P ∈ ℂ[X, Y]` evaluated on
real-valued random variables `X, Y : Ω → ℝ` under measure `μ`. -/
noncomputable def polyExpectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X Y : Ω → ℝ) (P : MvPolynomial (Fin 2) ℂ) : ℂ :=
  ∫ ω, MvPolynomial.eval (fun i : Fin 2 ↦ (Fin.cases (X ω) (fun _ ↦ Y ω) i : ℂ)) P ∂μ

/-- Unapplied definitional equation for `polyExpectation`. -/
theorem polyExpectation_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X Y : Ω → ℝ) :
    polyExpectation μ X Y = fun P ↦
      ∫ ω, MvPolynomial.eval (fun i : Fin 2 ↦ (Fin.cases (X ω) (fun _ ↦ Y ω) i : ℂ)) P ∂μ := by rfl

/-- Evaluation formula for `polyExpectation`. -/
@[simp]
theorem polyExpectation_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X Y : Ω → ℝ) (P : MvPolynomial (Fin 2) ℂ) :
    polyExpectation μ X Y P =
      ∫ ω, MvPolynomial.eval (fun i : Fin 2 ↦ (Fin.cases (X ω) (fun _ ↦ Y ω) i : ℂ)) P ∂μ := by rfl

private noncomputable def evalXY (P : MvPolynomial (Fin 2) ℂ) (p : ℝ × ℝ) : ℂ :=
  MvPolynomial.eval (fun i : Fin 2 ↦ (Fin.cases p.1 (fun _ ↦ p.2) i : ℂ)) P

private lemma continuous_evalXY (P : MvPolynomial (Fin 2) ℂ) : Continuous (evalXY P) := by
  refine MvPolynomial.induction_on (motive := fun Q ↦ Continuous (evalXY Q)) P
    (fun c ↦ ?_) (fun p q hp hq ↦ ?_) (fun p i hp ↦ ?_)
  · rw [show evalXY (MvPolynomial.C c) = fun _ ↦ c by ext; simp [evalXY]]; exact continuous_const
  · rw [show evalXY (p + q) = fun z ↦ evalXY p z + evalXY q z by ext; simp [evalXY]]
    exact hp.add hq
  · rw [show evalXY (p * MvPolynomial.X i) =
        fun z ↦ evalXY p z * (Fin.cases z.1 (fun _ ↦ z.2) i : ℂ) by ext z; simp [evalXY]]
    refine hp.mul ?_
    fin_cases i
    · exact Complex.continuous_ofReal.comp continuous_fst
    · dsimp only [fin2_cases_one]; exact Complex.continuous_ofReal.comp continuous_snd

/-- Reduction of `polyExpectation μ X Y P` for independent standard real Gaussians `X, Y` to
integration against `stdGaussian2D`. -/
theorem polyExpectation_eq_integral_stdGaussian2D {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {X Y : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) μ)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) μ)
    (hind : ProbabilityTheory.IndepFun X Y μ) (P : MvPolynomial (Fin 2) ℂ) :
    polyExpectation μ X Y P =
      ∫ p : ℝ × ℝ,
        MvPolynomial.eval (fun i : Fin 2 ↦ (Fin.cases p.1 (fun _ ↦ p.2) i : ℂ)) P
          ∂stdGaussian2D := by
  have : MeasureTheory.IsFiniteMeasure μ := hX.isFiniteMeasure
  have hXY : ProbabilityTheory.HasLaw (fun ω ↦ (X ω, Y ω)) stdGaussian2D μ :=
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hX hY).mp hind
  simpa [polyExpectation_apply, evalXY, Function.comp_def] using
    hXY.integral_comp (continuous_evalXY P).aestronglyMeasurable

/-! ### Moment evaluation (`\eqref{eq:moments}`) -/

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h_eq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ x, (∑ i ∈ s, f i x) ∂ν = ∑ i ∈ s, ∫ x, f i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h_eq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h_eq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_ofReal_pow_gaussianReal (n : ℕ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) ^ n) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hlp : MemLp id (n : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal (n : ℝ≥0)
    have hnorm : Integrable (fun x : ℝ ↦ ‖x‖ ^ (n : ℝ)) (gaussianReal 0 1) :=
      hlp.integrable_norm_rpow (Nat.cast_ne_zero.mpr hn.ne') ENNReal.coe_ne_top
    refine hnorm.mono' ((Complex.continuous_ofReal.pow n).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    simp [Real.rpow_natCast]

private lemma integrable_gaussianPDF_mul_pow (n : ℕ) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x • (x : ℂ) ^ n) volume := by
  have h := integrable_ofReal_pow_gaussianReal n
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
  simpa using h

private lemma integrable_evalXY_stdGaussian2D (P : MvPolynomial (Fin 2) ℂ) :
    Integrable (evalXY P) stdGaussian2D := by
  have hmeas : Measurable (fun z : ℝ × ℝ ↦ gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  have hlt : ∀ᵐ z : ℝ × ℝ ∂(volume : Measure ℝ).prod (volume : Measure ℝ),
      gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2 < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top
  have hmono : ∀ a b : ℕ,
      Integrable (fun z : ℝ × ℝ ↦ (z.1 : ℂ) ^ a * (z.2 : ℂ) ^ b) stdGaussian2D := by
    intro a b
    rw [stdGaussian2D_def, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      MeasureTheory.prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
      integrable_withDensity_iff_integrable_smul' hmeas hlt]
    have hprod := (integrable_gaussianPDF_mul_pow a).mul_prod (integrable_gaussianPDF_mul_pow b)
    refine hprod.congr (ae_of_all _ fun z ↦ ?_)
    simp only [ENNReal.toReal_mul, toReal_gaussianPDF, Complex.real_smul, Complex.ofReal_mul]
    ring
  have hsum : evalXY P =
      fun z : ℝ × ℝ ↦ ∑ α ∈ P.support, P.coeff α * ((z.1 : ℂ) ^ α 0 * (z.2 : ℂ) ^ α 1) := by
    ext z
    conv_lhs => rw [P.as_sum]
    simp only [evalXY, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two, Fin.cases_zero,
      fin2_cases_one]
  rw [hsum]
  exact integrable_finset_sum_fun _ fun α _ ↦ (hmono (α 0) (α 1)).const_mul _

private lemma integral_stdGaussian2D_eq_lebesgue (P : MvPolynomial (Fin 2) ℂ) :
    ∫ p : ℝ × ℝ, evalXY P p ∂stdGaussian2D =
      ∫ p : ℝ × ℝ, (gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2) • evalXY P p := by
  have hmeas : Measurable (fun z : ℝ × ℝ ↦ gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  have hlt : ∀ᵐ z : ℝ × ℝ ∂(volume : Measure ℝ).prod (volume : Measure ℝ),
      gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2 < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top
  rw [stdGaussian2D_def, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    MeasureTheory.prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
    integral_withDensity_eq_integral_toReal_smul hmeas hlt, ← Measure.volume_eq_prod]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp only [ENNReal.toReal_mul, toReal_gaussianPDF]

private lemma evalXY_zwMonomial_polar (a b : ℕ) (r θ : ℝ) :
    evalXY (coordZ ^ a * coordW ^ b) (polarCoord.symm (r, θ)) =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ (a + b) * (r : ℂ) ^ (a + b) *
        Complex.exp (((a : ℤ) - (b : ℤ)) * (θ : ℂ) * Complex.I) := by
  have hz : evalXY coordZ (polarCoord.symm (r, θ)) =
      ((Real.sqrt 2 : ℂ)⁻¹) * (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    simp only [evalXY, coordZ_def, map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Fin.cases_zero, fin2_cases_one, polarCoord_symm_apply, Complex.ofReal_mul,
      Complex.ofReal_cos, Complex.ofReal_sin, Complex.exp_mul_I]
    ring
  have hw : evalXY coordW (polarCoord.symm (r, θ)) =
      ((Real.sqrt 2 : ℂ)⁻¹) * (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
    have hexp : Complex.exp (-((θ : ℂ) * Complex.I)) =
        Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
      rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    simp only [evalXY, coordW_def, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Fin.cases_zero, fin2_cases_one, polarCoord_symm_apply, Complex.ofReal_mul,
      Complex.ofReal_cos, Complex.ofReal_sin, hexp]
    ring
  have hmul : evalXY (coordZ ^ a * coordW ^ b) (polarCoord.symm (r, θ)) =
      evalXY coordZ (polarCoord.symm (r, θ)) ^ a *
        evalXY coordW (polarCoord.symm (r, θ)) ^ b := by simp [evalXY]
  rw [hmul, hz, hw, mul_pow, mul_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul]
  have harrange :
      (((Real.sqrt 2 : ℂ)⁻¹) ^ a * (r : ℂ) ^ a * Complex.exp (↑a * (↑θ * Complex.I))) *
          (((Real.sqrt 2 : ℂ)⁻¹) ^ b * (r : ℂ) ^ b * Complex.exp (↑b * -(↑θ * Complex.I))) =
        (((Real.sqrt 2 : ℂ)⁻¹) ^ a * ((Real.sqrt 2 : ℂ)⁻¹) ^ b) * ((r : ℂ) ^ a * (r : ℂ) ^ b) *
          (Complex.exp (↑a * (↑θ * Complex.I)) * Complex.exp (↑b * -(↑θ * Complex.I))) := by ring
  rw [harrange, ← pow_add, ← pow_add, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma gaussianPDFReal_prod_polar (r θ : ℝ) :
    gaussianPDFReal 0 1 (polarCoord.symm (r, θ)).1 *
        gaussianPDFReal 0 1 (polarCoord.symm (r, θ)).2 =
      (2 * Real.pi)⁻¹ * Real.exp (-(1 / 2 * r ^ 2)) := by
  simp only [gaussianPDFReal_def, polarCoord_symm_apply, NNReal.coe_one, mul_one, sub_zero]
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
      _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hmul : (√(2 * Real.pi))⁻¹ * Real.exp (-(r * Real.cos θ) ^ 2 / 2) *
      ((√(2 * Real.pi))⁻¹ * Real.exp (-(r * Real.sin θ) ^ 2 / 2)) =
      ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
        (Real.exp (-(r * Real.cos θ) ^ 2 / 2) * Real.exp (-(r * Real.sin θ) ^ 2 / 2)) := by ring
  rw [hmul, ← mul_inv, ← sq, Real.sq_sqrt (by positivity), ← Real.exp_add]
  congr 2; linarith [hsq]

private lemma integral_angular_Ioo (k : ℤ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hpi]
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      mul_one, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_neg]
    ring
  · let c : ℂ := (k : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * (t : ℂ)))
          (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have hd1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      have hd := hd1.cexp.const_mul c⁻¹
      have heq_val : c⁻¹ * (Complex.exp (c * (θ : ℂ)) * (c * 1)) =
          Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
        have h1 : c⁻¹ * (Complex.exp (c * (θ : ℂ)) * (c * 1)) =
            (c⁻¹ * c) * Complex.exp (c * (θ : ℂ)) := by ring
        rw [h1, inv_mul_cancel₀ hc, one_mul]; congr 1; dsimp [c]; ring
      rwa [heq_val] at hd
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I))
        volume (-Real.pi) Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have harg : c * (Real.pi : ℂ) =
        c * ((-Real.pi : ℝ) : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I) := by
      simp only [c, Complex.ofReal_neg]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]

private lemma integral_radial_Ioi (a : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * a + 1) * Real.exp (-(1 / 2 * r ^ 2)) =
      (a.factorial : ℝ) * 2 ^ a := by
  have hcomp := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ ↦ y ^ a * Real.exp (-(1 / 2 * y))) (p := (2 : ℝ)) (by norm_num)
  have hmul :
      (∫ x in Set.Ioi (0 : ℝ), ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) •
        ((x ^ (2 : ℝ)) ^ a * Real.exp (-(1 / 2 * x ^ (2 : ℝ))))) =
      2 * ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * a + 1) * Real.exp (-(1 / 2 * x ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, smul_eq_mul, ← pow_mul]
    ring
  rw [hmul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi a (by norm_num : (0 : ℝ) < 1 / 2)] at hcomp
  have hval : (a.factorial : ℝ) / (1 / 2 : ℝ) ^ (a + 1) = 2 * ((a.factorial : ℝ) * 2 ^ a) := by
    rw [one_div, inv_pow, div_inv_eq_mul, pow_succ']; ring
  linarith

/-- Equation `\eqref{eq:moments}`: for independent standard real Gaussians `X, Y` and
`Z = (X + iY)/√2`, `W = (X - iY)/√2`, we have `𝔼[Z^a W^b] = δ_{ab} a!`. -/
theorem expectation_zwMonomial {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {X Y : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) μ)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) μ)
    (hind : ProbabilityTheory.IndepFun X Y μ) (a b : ℕ) :
    polyExpectation μ X Y (coordZ ^ a * coordW ^ b) =
      if a = b then (a.factorial : ℂ) else 0 := by
  rw [polyExpectation_eq_integral_stdGaussian2D hX hY hind]
  change ∫ p : ℝ × ℝ, evalXY (coordZ ^ a * coordW ^ b) p ∂stdGaussian2D = _
  rw [integral_stdGaussian2D_eq_lebesgue, ← integral_comp_polarCoord_symm, polarCoord_target]
  have hrew :
      (∫ q : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        q.1 • ((gaussianPDFReal 0 1 (polarCoord.symm q).1 *
            gaussianPDFReal 0 1 (polarCoord.symm q).2) •
          evalXY (coordZ ^ a * coordW ^ b) (polarCoord.symm q))) =
      ((∫ r in Set.Ioi (0 : ℝ),
        ((2 * Real.pi : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹) ^ (a + b)) *
          ((r : ℂ) ^ (a + b + 1) * (Real.exp (-(1 / 2 * r ^ 2)) : ℂ))) *
        ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          Complex.exp ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
    rw [Measure.volume_eq_prod, ← MeasureTheory.setIntegral_prod_mul]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q _ ↦ ?_
    rcases q with ⟨r, θ⟩
    rw [gaussianPDFReal_prod_polar, evalXY_zwMonomial_polar, smul_smul]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      Int.cast_sub, Int.cast_natCast]
    ring
  rw [hrew, integral_angular_Ioo]
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, ↓reduceIte]
    have hrad_c :
        (∫ r in Set.Ioi (0 : ℝ),
          ((2 * Real.pi : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹) ^ (a + a)) *
            ((r : ℂ) ^ (a + a + 1) * (Real.exp (-(1 / 2 * r ^ 2)) : ℂ))) =
        ((2 * Real.pi : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹) ^ (2 * a)) *
          ((∫ r in Set.Ioi (0 : ℝ), r ^ (2 * a + 1) * Real.exp (-(1 / 2 * r ^ 2)) : ℝ) : ℂ) := by
      rw [integral_const_mul, ← two_mul]
      congr 1
      have hreal : (fun r : ℝ ↦ (r : ℂ) ^ (2 * a + 1) * (Real.exp (-(1 / 2 * r ^ 2)) : ℂ)) =
          fun r : ℝ ↦ ((r ^ (2 * a + 1) * Real.exp (-(1 / 2 * r ^ 2)) : ℝ) : ℂ) := by ext r; simp
      rw [hreal]
      exact integral_ofReal
    rw [hrad_c, integral_radial_Ioi]
    have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hsqrt : ((Real.sqrt 2 : ℂ)⁻¹) ^ (2 * a) = ((2 : ℂ)⁻¹) ^ a := by
      rw [pow_mul, inv_pow, sqrt_two_complex_sq]
    rw [hsqrt]
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    have h_rearranging :
        ((2 * Real.pi : ℂ)⁻¹ * ((2 : ℂ)⁻¹) ^ a) * ((a.factorial : ℂ) * (2 : ℂ) ^ a) *
          (2 * Real.pi : ℂ) =
        (((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)) * (((2 : ℂ)⁻¹) ^ a * (2 : ℂ) ^ a)) *
          (a.factorial : ℂ) := by ring
    rw [h_rearranging, inv_mul_cancel₀ hpi_ne, ← mul_pow, inv_mul_cancel₀ (by norm_num),
      one_pow, mul_one, one_mul]
  · have hne : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
    simp [hab, hne]

/-- Monomial form of `\eqref{eq:moments}`: `𝔼[(zwToXYAlgEquiv (Z^a W^b))(X, Y)] = δ_{ab} a!`. -/
theorem expectation_zwMonomial_pair {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {X Y : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) μ)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) μ)
    (hind : ProbabilityTheory.IndepFun X Y μ) (a b : ℕ) :
    polyExpectation μ X Y
        (zwToXYAlgEquiv (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1)) =
      if a = b then (a.factorial : ℂ) else 0 := by
  have hmon :
      zwToXYAlgEquiv (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) (1 : ℂ)) =
        coordZ ^ a * coordW ^ b := by
    rw [← one_mul (1 : ℂ), ← MvPolynomial.monomial_mul_monomial, map_mul,
      ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial,
      map_pow, map_pow, zwToXYAlgEquiv_X_zero, zwToXYAlgEquiv_X_one]
  rw [hmon]
  exact expectation_zwMonomial hX hY hind a b

/-- Linearity of `polyExpectation` over finite sums of `MvPolynomial`s. -/
theorem polyExpectation_sum {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {X Y : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) μ)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) μ)
    (hind : ProbabilityTheory.IndepFun X Y μ)
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℂ) :
    polyExpectation μ X Y (∑ i ∈ s, f i) = ∑ i ∈ s, polyExpectation μ X Y (f i) := by
  simp_rw [polyExpectation_eq_integral_stdGaussian2D hX hY hind]
  change ∫ p : ℝ × ℝ, evalXY (∑ i ∈ s, f i) p ∂stdGaussian2D =
    ∑ i ∈ s, ∫ p : ℝ × ℝ, evalXY (f i) p ∂stdGaussian2D
  have heval : evalXY (∑ i ∈ s, f i) = fun p : ℝ × ℝ ↦ ∑ i ∈ s, evalXY (f i) p := by
    ext p; simp [evalXY, map_sum]
  rw [heval]
  exact integral_finset_sum_fun s fun i _ ↦ integrable_evalXY_stdGaussian2D (f i)

/-- Scalar linearity of `polyExpectation`. -/
theorem polyExpectation_smul {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {X Y : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) μ)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) μ)
    (hind : ProbabilityTheory.IndepFun X Y μ) (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    polyExpectation μ X Y (c • P) = c * polyExpectation μ X Y P := by
  rw [polyExpectation_eq_integral_stdGaussian2D hX hY hind,
    polyExpectation_eq_integral_stdGaussian2D hX hY hind]
  change ∫ p : ℝ × ℝ, evalXY (c • P) p ∂stdGaussian2D =
    c * ∫ p : ℝ × ℝ, evalXY P p ∂stdGaussian2D
  have heval : evalXY (c • P) = fun p : ℝ × ℝ ↦ c * evalXY P p := by ext p; simp [evalXY]
  rw [heval, integral_const_mul]

/-- If every monomial of `R ∈ ℂ[Z, W]` has nonzero weight `a - b ≠ 0`, then
`𝔼[(zwToXYAlgEquiv R)(X, Y)] = 0`. -/
theorem polyExpectation_zwToXYAlgEquiv_eq_zero_of_weight_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {X Y : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) μ)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) μ)
    (hind : ProbabilityTheory.IndepFun X Y μ) {R : MvPolynomial (Fin 2) ℂ}
    (hR : ∀ α ∈ R.support, monomialWeight α ≠ 0) :
    polyExpectation μ X Y (zwToXYAlgEquiv R) = 0 := by
  conv_lhs => rw [R.as_sum, map_sum]
  rw [polyExpectation_sum hX hY hind]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hdecomp : α = Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1) := by
    ext i; fin_cases i <;> simp
  have hmon : MvPolynomial.monomial α (R.coeff α) =
      R.coeff α • MvPolynomial.monomial (Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1)) 1 := by
    rw [← hdecomp, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, polyExpectation_smul hX hY hind, expectation_zwMonomial_pair hX hY hind]
  have hne : α 0 ≠ α 1 := by
    have hw := hR α hα; rw [monomialWeight_apply] at hw; omega
  simp [hne]

/-! ### Lemma `\ref{lem:weights}`: One-sided weights -/

private lemma support_pow_signed_weight_ge (s : ℤ) {R : MvPolynomial (Fin 2) ℂ}
    (hR : ∀ α ∈ R.support, 1 ≤ s * monomialWeight α) (m : ℕ) :
    ∀ β ∈ (R ^ m).support, (m : ℤ) ≤ s * monomialWeight β := by
  classical
  induction m with
  | zero =>
    intro β hβ
    rw [pow_zero, MvPolynomial.support_one] at hβ
    simp [Finset.mem_singleton.mp hβ]
  | succ m ih =>
    intro β hβ
    rw [pow_succ] at hβ
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hβ) with ⟨β₁, hβ₁, α, hα, rfl⟩
    rw [monomialWeight_add, mul_add, Nat.cast_add, Nat.cast_one]
    linarith [ih β₁ hβ₁, hR α hα]

/-- Lemma `\ref{lem:weights}` (One-sided weights): if every monomial occurring in `P` in `(Z, W)`
coordinates has weight at least `1`, or every monomial has weight at most `-1`, then
`𝔼[P^m] = 0` for every `m ≥ 1`, and `𝔼[Q P^m] = 0` for every `Q ∈ ℂ[X, Y]` whenever `m > deg Q`. -/
theorem one_sided_weights {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {X Y : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) μ)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) μ)
    (hind : ProbabilityTheory.IndepFun X Y μ) {P : MvPolynomial (Fin 2) ℂ}
    (hP : (∀ α ∈ (xyToZWAlgEquiv P).support, 1 ≤ monomialWeight α) ∨
      (∀ α ∈ (xyToZWAlgEquiv P).support, monomialWeight α ≤ -1)) :
    (∀ m : ℕ, 1 ≤ m → polyExpectation μ X Y (P ^ m) = 0) ∧
      ∀ Q : MvPolynomial (Fin 2) ℂ, ∀ m : ℕ, Q.totalDegree < m →
        polyExpectation μ X Y (Q * P ^ m) = 0 := by
  classical
  have hQ : ∀ Q : MvPolynomial (Fin 2) ℂ, ∀ m : ℕ, Q.totalDegree < m →
      polyExpectation μ X Y (Q * P ^ m) = 0 := by
    intro Q m hm
    have hrew : Q * P ^ m =
        zwToXYAlgEquiv (xyToZWAlgEquiv Q * (xyToZWAlgEquiv P) ^ m) := by
      rw [map_mul, map_pow, xyToZWAlgEquiv_def, AlgEquiv.apply_symm_apply,
        AlgEquiv.apply_symm_apply]
    rw [hrew]
    refine polyExpectation_zwToXYAlgEquiv_eq_zero_of_weight_ne_zero hX hY hind fun γ hγ ↦ ?_
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hγ) with ⟨δ, hδ, β, hβ, rfl⟩
    have hδ_abs : |monomialWeight δ| < (m : ℤ) := by
      have h1 := abs_monomialWeight_le_sum δ
      have h2 : ((δ.sum fun _ e ↦ e : ℕ) : ℤ) ≤ ((xyToZWAlgEquiv Q).totalDegree : ℤ) :=
        Int.ofNat_le.mpr (MvPolynomial.le_totalDegree hδ)
      have h3 : ((xyToZWAlgEquiv Q).totalDegree : ℤ) < (m : ℤ) := by
        rw [xyToZWAlgEquiv_totalDegree]; exact Int.ofNat_lt.mpr hm
      linarith
    rw [abs_lt] at hδ_abs
    rw [monomialWeight_add]
    rcases hP with hpos | hneg
    · have hβ_ge := support_pow_signed_weight_ge 1 (by simpa using hpos) m β hβ
      omega
    · have hβ_le := support_pow_signed_weight_ge (-1)
        (fun α hα ↦ by linarith [hneg α hα]) m β hβ
      omega
  refine ⟨fun m hm ↦ ?_, hQ⟩
  have h1 : polyExpectation μ X Y (1 * P ^ m) = 0 :=
    hQ 1 m (by rw [MvPolynomial.totalDegree_one]; omega)
  simpa using h1

end Papers.arxiv_2607_23887
