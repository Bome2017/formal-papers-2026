module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Gabrielov, Dm. Novikov, T. Novikov, B.
   Shapiro, "From 12 to 6: Sharpening the Three-Charge Bound in Maxwell's Problem",
   arXiv:2607.28785, https://arxiv.org/abs/2607.28785. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2607_28785.CurveMultiplicity
public import Papers.arxiv_2607_28785.Defs
public import Papers.arxiv_2607_28785.FourContacts
public import Papers.arxiv_2607_28785.GenericityProofs
public import Papers.arxiv_2607_28785.LocalMultiplicity

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import TauCeti.Algebra.Polynomial.Roots

/-!
# Complex Torus Multiplicity Bound and Positive-Quadrant Contact Count

This module formalizes the complex torus intersection multiplicity bound `\eqref{eq:BKK}` and the
resulting positive-quadrant contact bound `\eqref{eq:new-N4}` (`N₄ ≤ 4`) of Section 2 in
Gabrielov--Novikov--Novikov--Shapiro (`arXiv:2607.28785`):

1. Using the Bernstein--Kushnirenko reduction `RTildePoly θ = X 0 * X 1 * RHatPoly θ`, we analyze
   the univariate resultant
   `resRHat θ = (toBivarG (QPoly θ)).resultant (toBivarG (RHatPoly θ)) 4 4`
   in `K[f]`, proving that `X ^ 2 ∣ resRHat θ` and `(resRHat θ).natDegree ≤ 30`, so its
   non-origin factor has degree at most `28` (`\eqref{eq:BKK}`).
2. Combining the resultant root-multiplicity bound on `(ℂ^*)^2` with the two nonreal conjugate
   common zeros of `ξ₁, ξ₂, ξ₃` of multiplicity `≥ 6` each (`exists_conjugate_zeros_mult_ge_six`)
   and the total multiplicity `≥ 4` in each of the three open quadrants outside `ℝ_{>0}^2`, we
   deduce `N₄ ≤ 28 - 12 - 12 = 4` (`\eqref{eq:new-N4}`).

## Main declarations

* `resRHat`: the univariate resultant `Res_g(Q, RHat)` in `K[f]`.
* `X_sq_dvd_resRHat`, `natDegree_resRHat_le`: exact lower valuation `≥ 2` at `f = 0` and upper
  degree bound `≤ 30` for `resRHat θ`.
* `torus_mult_sum_le_28`: total complex torus intersection multiplicity bound `≤ 28`
  (`\eqref{eq:BKK}`).
* `positive_quadrant_contact_mult_le_four`: `N₄ ≤ 4` (`\eqref{eq:new-N4}`).

## Source correspondence

* Section `\label{sec:reduction}`: `\eqref{eq:BKK}`, `\eqref{eq:old-bound}`, and
  `\eqref{eq:new-N4}`.

## Formalization Notes

None.
-/

public section

open MvPolynomial Polynomial
open scoped Polynomial

namespace Papers.arxiv_2607_28785

/-! ### 1. Bivariate-to-univariate representation `K[f][g]` and resultant bounds -/

@[simp, grind =]
theorem toBivarG_C {K : Type*} [CommRing K] (c : K) :
    toBivarG (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  simp [toBivarG_def]

@[simp, grind =]
theorem toBivarG_X_zero {K : Type*} [CommRing K] :
    toBivarG (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = Polynomial.C Polynomial.X := by
  simp [toBivarG_def]

@[simp, grind =]
theorem toBivarG_X_one {K : Type*} [CommRing K] :
    toBivarG (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = Polynomial.X := by
  simp [toBivarG_def]

/-- Univariate resultant `Res_g(Q, RHat)` of bidegree `(4, 4)` in `K[f]`. -/
@[expose]
noncomputable def resRHat {K : Type*} [CommRing K] (θ : ChargeParams K) : K[X] :=
  (toBivarG (QPoly θ)).resultant (toBivarG (RHatPoly θ)) 4 4

/-- Defining formula for `resRHat`. -/
theorem resRHat_def {K : Type*} [CommRing K] (θ : ChargeParams K) :
    resRHat θ = (toBivarG (QPoly θ)).resultant (toBivarG (RHatPoly θ)) 4 4 := rfl

private theorem toBivarG_eq_sum {K : Type*} [CommRing K] (P : MvPolynomial (Fin 2) K) :
    toBivarG P =
      ∑ m ∈ P.support,
        Polynomial.C (Polynomial.C (P.coeff m) * Polynomial.X ^ m 0) *
          (Polynomial.X : K[X][X]) ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_two, ← mul_assoc]
  simp [toBivarG_def, mul_assoc]

private theorem natDegree_coeff_toBivarG_le {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin 2) K) (j : ℕ) :
    ((toBivarG P).coeff j).natDegree ≤ P.degreeOf 0 := by
  rw [toBivarG_eq_sum, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_degreeOf_of_mem_support 0 hm)
  · simp

private theorem natDegree_coeff_toBivarG_le_totalDegree_sub {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin 2) K) (j : ℕ) :
    ((toBivarG P).coeff j).natDegree ≤ P.totalDegree - j := by
  rw [toBivarG_eq_sum, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hj
  · have hle := le_totalDegree hm
    have hsum : m.sum (fun _ e ↦ e) = m 0 + m 1 := by
      have hm2 : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hm2]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    omega
  · simp

private theorem X_pow_dvd_coeff_toBivarG_of_support {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin 2) K) (d j : ℕ)
    (hsupp : ∀ m ∈ P.support, d ≤ m 0 + m 1) :
    Polynomial.X ^ (d - j) ∣ (toBivarG P).coeff j := by
  rw [toBivarG_eq_sum, Polynomial.finsetSum_coeff]
  refine Finset.dvd_sum fun m hm ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hj
  · have hle := hsupp m hm
    exact dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X (by omega)) _
  · simp

private theorem coeff_zero_eq_eval_zero {K : Type*} [CommRing K] (P : MvPolynomial (Fin 2) K) :
    P.coeff 0 = MvPolynomial.eval 0 P := by
  rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]

private theorem RHatPoly_support_sum_ge_one {K : Type*} [CommRing K] (θ : ChargeParams K)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (RHatPoly θ).support) :
    1 ≤ m 0 + m 1 := by
  by_contra hlt
  push Not at hlt
  have hm_eq : m = 0 := by ext k; fin_cases k <;> simp <;> omega
  subst hm_eq
  have h0 : (RHatPoly θ).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, RHatPoly_def, Q1Poly_def, BHatPoly_def]
    simp
  exact MvPolynomial.mem_support_iff.mp hm h0

/-- `X ^ 2` divides `resRHat θ` over every commutative ring `K`. -/
theorem X_sq_dvd_resRHat {K : Type*} [CommRing K] (θ : ChargeParams K) :
    Polynomial.X ^ 2 ∣ resRHat θ := by
  rw [resRHat_def, Polynomial.resultant, Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine dvd_mul_of_dvd_right ?_ _
  let M := Polynomial.sylvester (toBivarG (QPoly θ)) (toBivarG (RHatPoly θ)) 4 4
  have hQ0 : Polynomial.X ^ 2 ∣ (toBivarG (QPoly θ)).coeff 0 :=
    X_pow_dvd_coeff_toBivarG_of_support (QPoly θ) 2 0 (fun _ hm ↦ QPoly_support_sum_ge_two θ hm)
  have hQ1 : Polynomial.X ∣ (toBivarG (QPoly θ)).coeff 1 := by
    simpa using
      X_pow_dvd_coeff_toBivarG_of_support (QPoly θ) 2 1 (fun _ hm ↦ QPoly_support_sum_ge_two θ hm)
  have hR0 : Polynomial.X ∣ (toBivarG (RHatPoly θ)).coeff 0 := by
    simpa using
      X_pow_dvd_coeff_toBivarG_of_support (RHatPoly θ) 1 0
        (fun _ hm ↦ RHatPoly_support_sum_ge_one θ hm)
  let c0 : Fin (4 + 4) := σ.symm ⟨0, by decide⟩
  let c1 : Fin (4 + 4) := σ.symm ⟨1, by decide⟩
  have hc01 : c0 ≠ c1 := σ.symm.injective.ne (by decide)
  have hprod : ∏ c : Fin (4 + 4), M (σ c) c =
      M (σ c0) c0 * M (σ c1) c1 *
        ∏ c ∈ (Finset.univ.erase c0).erase c1, M (σ c) c := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hc01.symm, Finset.mem_univ c1⟩),
      mul_assoc]
  rw [hprod]
  refine dvd_mul_of_dvd_left ?_ _
  have hrow0 : σ c0 = ⟨0, by decide⟩ := σ.apply_symm_apply _
  have hrow1 : σ c1 = ⟨1, by decide⟩ := σ.apply_symm_apply _
  rw [hrow0, hrow1]
  suffices ∀ c0' c1' : Fin (4 + 4), c0' ≠ c1' →
      Polynomial.X ^ 2 ∣ M ⟨0, by decide⟩ c0' * M ⟨1, by decide⟩ c1' from this c0 c1 hc01
  intro c0' c1' hne
  induction c0' using Fin.addCases with
  | left j0 =>
    simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
    fin_cases j0
    · induction c1' using Fin.addCases with
      | left j1 =>
        simp only [Fin.addCases_left]
        fin_cases j1
        · exact absurd rfl hne
        · simpa [sq] using mul_dvd_mul hR0 hR0
        · simp
        · simp
      | right j1 =>
        simp only [Fin.addCases_right]
        fin_cases j1
        · simpa [sq] using mul_dvd_mul hR0 hQ1
        · simpa using dvd_mul_of_dvd_right hQ0 ((toBivarG (RHatPoly θ)).coeff 0)
        · simp
        · simp
    · simp
    · simp
    · simp
  | right j0 =>
    simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
    fin_cases j0
    · simpa using dvd_mul_of_dvd_left hQ0 _
    · simp
    · simp
    · simp

/-- `(resRHat θ).natDegree ≤ 30` over every commutative ring `K`. -/
theorem natDegree_resRHat_le {K : Type*} [CommRing K] (θ : ChargeParams K) :
    (resRHat θ).natDegree ≤ 30 := by
  rw [resRHat_def, Polynomial.resultant, Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  let M := Polynomial.sylvester (toBivarG (QPoly θ)) (toBivarG (RHatPoly θ)) 4 4
  have hdeg_all : ∀ c : Fin (4 + 4), (M (σ c) c).natDegree ≤ 4 := by
    intro c
    induction c using Fin.addCases with
    | left j =>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact (natDegree_coeff_toBivarG_le (RHatPoly θ) _).trans (degreeOf_zero_RHatPoly_le θ)
      · simp
    | right j =>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact (natDegree_coeff_toBivarG_le (QPoly θ) _).trans (degreeOf_zero_QPoly_le θ)
      · simp
  have hQ4 : ((toBivarG (QPoly θ)).coeff 4).natDegree ≤ 2 :=
    (natDegree_coeff_toBivarG_le_totalDegree_sub (QPoly θ) 4).trans
      (by have := totalDegree_QPoly_le θ; omega)
  have hQ3 : ((toBivarG (QPoly θ)).coeff 3).natDegree ≤ 3 :=
    (natDegree_coeff_toBivarG_le_totalDegree_sub (QPoly θ) 3).trans
      (by have := totalDegree_QPoly_le θ; omega)
  have hR4 : ((toBivarG (RHatPoly θ)).coeff 4).natDegree ≤ 3 :=
    (natDegree_coeff_toBivarG_le_totalDegree_sub (RHatPoly θ) 4).trans
      (by have := totalDegree_RHatPoly_le θ; omega)
  let c7 : Fin (4 + 4) := σ.symm ⟨7, by decide⟩
  let c6 : Fin (4 + 4) := σ.symm ⟨6, by decide⟩
  have hc67 : c7 ≠ c6 := σ.symm.injective.ne (by decide)
  have hrow7 : σ c7 = ⟨7, by decide⟩ := σ.apply_symm_apply _
  have hrow6 : σ c6 = ⟨6, by decide⟩ := σ.apply_symm_apply _
  have hprod : ∏ c : Fin (4 + 4), M (σ c) c =
      M (σ c7) c7 * M (σ c6) c6 *
        ∏ c ∈ (Finset.univ.erase c7).erase c6, M (σ c) c := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c7),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hc67.symm, Finset.mem_univ c6⟩),
      mul_assoc]
  rw [hprod]
  have hrest : (∏ c ∈ (Finset.univ.erase c7).erase c6, M (σ c) c).natDegree ≤ 24 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hsum : ∑ c ∈ (Finset.univ.erase c7).erase c6, (M (σ c) c).natDegree ≤
        ∑ _c ∈ (Finset.univ.erase c7).erase c6, 4 :=
      Finset.sum_le_sum fun c _ ↦ hdeg_all c
    have hcard : ((Finset.univ.erase c7).erase c6).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc67.symm, Finset.mem_univ c6⟩),
        Finset.card_erase_of_mem (Finset.mem_univ c7), Finset.card_fin]
    simpa [hcard] using hsum
  refine Polynomial.natDegree_mul_le.trans ?_
  have h67 : (M (σ c7) c7 * M (σ c6) c6).natDegree ≤ 6 := by
    rw [hrow7, hrow6]
    have hc6_deg : (M ⟨6, by decide⟩ c6).natDegree ≤ 4 := hrow6 ▸ hdeg_all c6
    revert hc6_deg hc67
    generalize c7 = c7'
    generalize c6 = c6'
    intro hne hc6_deg'
    dsimp only [M] at hc6_deg'
    induction c7' using Fin.addCases with
    | left j7 =>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
      fin_cases j7
      · simp
      · simp
      · simp
      · induction c6' using Fin.addCases with
        | left j6 =>
          simp only [Fin.addCases_left]
          fin_cases j6
          · simp
          · simp
          · refine Polynomial.natDegree_mul_le.trans ?_
            simpa using Nat.add_le_add hR4 hR4
          · exact absurd rfl hne
        | right j6 =>
          simp only [Fin.addCases_right]
          fin_cases j6
          · simp
          · simp
          · refine Polynomial.natDegree_mul_le.trans ?_
            exact (Nat.add_le_add (by simpa using hR4) (by simpa using hQ4)).trans (by omega)
          · refine Polynomial.natDegree_mul_le.trans ?_
            simpa using Nat.add_le_add hR4 hQ3
    | right j7 =>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
      fin_cases j7
      · simp
      · simp
      · simp
      · refine Polynomial.natDegree_mul_le.trans ?_
        simp only [Polynomial.sylvester, Matrix.of_apply, Set.mem_Icc] at hc6_deg'
        have hm7_deg : ((if (3 : ℕ) ≤ 7 ∧ 7 ≤ 3 + 4 then (toBivarG (QPoly θ)).coeff (7 - 3)
            else 0).natDegree) ≤ 2 := by simpa using hQ4
        exact Nat.add_le_add hm7_deg hc6_deg'
  omega

/-- For generic complex parameters `θ ∈ genericParams`, the resultant `resRHat θ` is nonzero. -/
theorem resRHat_ne_zero_of_mem_genericParams {θ : ChargeParams ℂ} (hθ : θ ∈ genericParams) :
    resRHat θ ≠ 0 := by
  rw [mem_genericParams_iff, witnessPoly_def, MvPolynomial.eval_map] at hθ
  let evθ : UnivRing →+* ℂ := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) θ.toVec
  have hθ_map : thetaUniv.map evθ = θ := by
    ext <;> simp [thetaUniv_def, evθ]
  have hprod : evθ witnessPolyInt ≠ 0 := hθ
  rw [witnessPolyInt_def, map_mul, map_mul, map_mul] at hprod
  have hG1 : evθ resG1Int ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hprod))
  intro h0
  have hev1 : (resRHat θ).eval 1 = 0 := by simp [h0]
  have hEq : (resRHat θ).eval 1 = evθ resG1Int := by
    rw [resRHat_def, ← Polynomial.coe_evalRingHom, ← Polynomial.resultant_map_map,
      map_evalRingHom_toBivarG, map_evalRingHom_toBivarG, resG1Int_def,
      ← Polynomial.resultant_map_map, map_evalFPoly, map_evalFPoly,
      map_QPoly, map_RHatPoly, hθ_map, map_one]
  exact hG1 (hEq.symm.trans hev1)

/-! ### 2. Smith normal form bound over `ℂ[X]` -/

private theorem mulVecLin_injective_of_det_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {S : Matrix (Fin n) (Fin n) R} (hdet : S.det ≠ 0) :
    Function.Injective S.mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h := congr_arg S.adjugate.mulVec (show S.mulVec v = 0 from hv)
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  ext i
  have hi : S.det * v i = 0 := congr_fun h i
  exact (mul_eq_zero.mp hi).resolve_left hdet

private theorem rootMultiplicity_eq_zero_of_isUnit {f₀ : ℂ} {u : ℂ[X]} (hu : IsUnit u) :
    u.rootMultiplicity f₀ = 0 := by
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
  exact Polynomial.rootMultiplicity_eq_zero fun hroot ↦ hc.ne_zero (by simpa using hroot)

private theorem rootMultiplicity_prod {ι : Type*} (s : Finset ι) (a : ι → ℂ[X]) (f₀ : ℂ)
    (ha : ∀ i ∈ s, a i ≠ 0) :
    (∏ i ∈ s, a i).rootMultiplicity f₀ = ∑ i ∈ s, (a i).rootMultiplicity f₀ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hai : a i ≠ 0 := ha i (Finset.mem_insert_self i s)
    have has : ∏ j ∈ s, a j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hai has),
      ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)]

private theorem exists_bezout_X_sub_C_pow {f₀ : ℂ} {u : ℂ[X]}
    (hu : ¬ (Polynomial.X - Polynomial.C f₀) ∣ u) (k : ℕ) :
    ∃ α β : ℂ[X], α * u + β * (Polynomial.X - Polynomial.C f₀) ^ k = 1 := by
  set c : ℂ := u.eval f₀
  have hc : c ≠ 0 := mt Polynomial.dvd_iff_isRoot.mpr hu
  obtain ⟨v, hv⟩ := @Polynomial.X_sub_C_dvd_sub_C_eval ℂ f₀ _ u
  let z : ℂ[X] := (-Polynomial.C c⁻¹ * v) * (Polynomial.X - Polynomial.C f₀)
  let g : ℂ[X] := ∑ j ∈ Finset.range k, z ^ j
  refine ⟨g * Polynomial.C c⁻¹, (-Polynomial.C c⁻¹ * v) ^ k, ?_⟩
  have hu_eq : Polynomial.C c⁻¹ * u = 1 - z := by
    have hv' : u = Polynomial.C c + (Polynomial.X - Polynomial.C f₀) * v :=
      sub_eq_iff_eq_add'.mp hv
    rw [hv', mul_add, ← Polynomial.C_mul, inv_mul_cancel₀ hc, map_one]
    dsimp [z]
    ring
  have hgeom : g * (1 - z) = 1 - z ^ k := by
    have hm := mul_geom_sum z k
    dsimp [g]
    linear_combination -hm
  calc g * Polynomial.C c⁻¹ * u +
        (-Polynomial.C c⁻¹ * v) ^ k * (Polynomial.X - Polynomial.C f₀) ^ k
      = g * (Polynomial.C c⁻¹ * u) + z ^ k := by rw [← mul_pow]; ring
    _ = g * (1 - z) + z ^ k := by rw [hu_eq]
    _ = 1 := by rw [hgeom]; ring

private theorem eq_mul_X_sub_C_pow_add_sum (f₀ : ℂ) (m : ℕ) (p : ℂ[X]) :
    ∃ (q : ℂ[X]) (c : Fin m → ℂ),
      p = q * (Polynomial.X - Polynomial.C f₀) ^ m +
        ∑ j : Fin m, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) := by
  cases m with
  | zero =>
    exact ⟨p, Fin.elim0, by simp⟩
  | succ m =>
    let g : ℂ[X] := (Polynomial.X - Polynomial.C f₀) ^ (m + 1)
    have hg : g.Monic := (Polynomial.monic_X_sub_C f₀).pow (m + 1)
    have hg_deg : g.natDegree = m + 1 := by simp [g]
    let r : ℂ[X] := p %ₘ g
    have hr_deg : r.natDegree < m + 1 := by
      rcases eq_or_ne r 0 with hr0 | hr_ne
      · simp [hr0]
      · have hlt := Polynomial.degree_modByMonic_lt p hg
        exact hg_deg ▸ Polynomial.natDegree_lt_natDegree hr_ne hlt
    refine ⟨p /ₘ g, fun j ↦ r.coeff j, ?_⟩
    have hdiv : r + g * (p /ₘ g) = p := Polynomial.modByMonic_add_div p g
    have hr_sum : r = ∑ j : Fin (m + 1), Polynomial.C (r.coeff j) * Polynomial.X ^ (j : ℕ) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ Polynomial.C (r.coeff j) * Polynomial.X ^ j) (m + 1)]
      conv_lhs => rw [Polynomial.as_sum_range' r (m + 1) hr_deg]
      exact Finset.sum_congr rfl fun j _ ↦ Polynomial.C_mul_X_pow_eq_monomial.symm
    conv_lhs => rw [← hdiv, hr_sum]
    dsimp only [g]
    ring

private theorem finrank_le_det_rootMultiplicity {n : ℕ} {f₀ : ℂ}
    {S : Matrix (Fin n) (Fin n) ℂ[X]} (hdet : S.det ≠ 0)
    {V : Type*} [CommRing V] [Algebra ℂ V]
    (ψ : ℂ[X] →ₐ[ℂ] V) (v : Fin n → V)
    (hspan : ∀ z : V, ∃ c : Fin n → ℂ[X], z = ∑ m : Fin n, ψ (c m) * v m)
    (hker : ∀ c : Fin n → ℂ[X], ∑ m : Fin n, ψ ((S.mulVec c) m) * v m = 0)
    (hnil : ∃ k : ℕ, ψ ((Polynomial.X - Polynomial.C f₀) ^ k) = 0) :
    Module.finrank ℂ V ≤ S.det.rootMultiplicity f₀ := by
  classical
  obtain ⟨k, hk⟩ := hnil
  let b : Module.Basis (Fin n) ℂ[X] (Fin n → ℂ[X]) := Pi.basisFun ℂ[X] (Fin n)
  let N : Submodule ℂ[X] (Fin n → ℂ[X]) := LinearMap.range S.mulVecLin
  have hinj := mulVecLin_injective_of_det_ne_zero hdet
  let eN : (Fin n → ℂ[X]) ≃ₗ[ℂ[X]] N := LinearEquiv.ofInjective S.mulVecLin hinj
  let bS : Module.Basis (Fin n) ℂ[X] N := b.map eN
  have hrank : Module.finrank ℂ[X] N = Module.finrank ℂ[X] (Fin n → ℂ[X]) := eN.symm.finrank_eq
  let b' : Module.Basis (Fin n) ℂ[X] (Fin n → ℂ[X]) := Submodule.smithNormalFormTopBasis b hrank
  let a : Fin n → ℂ[X] := Submodule.smithNormalFormCoeffs b hrank
  let ab' : Module.Basis (Fin n) ℂ[X] N := Submodule.smithNormalFormBotBasis b hrank
  have ha_eq : ∀ i, (ab' i : Fin n → ℂ[X]) = a i • b' i :=
    Submodule.smithNormalFormBotBasis_def b hrank
  have ha_ne : ∀ i, a i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero b hrank
  have hdet_mult : S.det.rootMultiplicity f₀ = ∑ i : Fin n, (a i).rootMultiplicity f₀ := by
    let v₁ : Fin n → (Fin n → ℂ[X]) := fun j ↦ (bS j : Fin n → ℂ[X])
    let v₂ : Fin n → (Fin n → ℂ[X]) := fun j ↦ (ab' j : Fin n → ℂ[X])
    have hb_v₁ : b.toMatrix v₁ = S := by
      refine Matrix.ext fun i j ↦ ?_
      change (b.repr (S.mulVec (b j))) i = S i j
      simp [b, Pi.basisFun_repr, Pi.basisFun_apply]
    have hb'_v₂ : b'.toMatrix v₂ = Matrix.diagonal a := by
      refine Matrix.ext fun i j ↦ ?_
      change (b'.repr (v₂ j)) i = Matrix.diagonal a i j
      dsimp only [v₂]
      rw [ha_eq, map_smul, Module.Basis.repr_self, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hv₂_v₁ : b.toMatrix v₂ = b.toMatrix v₁ * bS.toMatrix ab' := by
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.mul_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
      have hv₂_eq : v₂ j = ∑ l : Fin n, (bS.repr (ab' j) l) • v₁ l := by
        dsimp only [v₁, v₂]
        conv_lhs => rw [← bS.sum_repr (ab' j)]
        simpa [Finsupp.sum_fintype] using
          map_sum (N.subtype : N →ₗ[ℂ[X]] (Fin n → ℂ[X]))
            (fun l ↦ (bS.repr (ab' j) l) • bS l) Finset.univ
      have hi := congr_fun hv₂_eq i
      rw [Finset.sum_apply] at hi
      rw [hi]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, Module.Basis.toMatrix_apply, Pi.basisFun_repr,
        Module.Basis.toMatrix_apply, mul_comm]
    have hmat : b.toMatrix b' * Matrix.diagonal a = S * bS.toMatrix ab' := by
      rw [← hb'_v₂, Module.Basis.toMatrix_mul_toMatrix, hv₂_v₁, hb_v₁]
    have hP_unit : IsUnit (b.toMatrix b').det :=
      isUnit_iff_exists_inv.mpr ⟨(b'.toMatrix b).det, by
        rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self,
          Matrix.det_one]⟩
    have hQ_unit : IsUnit (bS.toMatrix ab').det :=
      isUnit_iff_exists_inv.mpr ⟨(ab'.toMatrix bS).det, by
        rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self,
          Matrix.det_one]⟩
    have hdet_eq : (b.toMatrix b').det * ∏ i : Fin n, a i = S.det * (bS.toMatrix ab').det := by
      simpa [Matrix.det_mul, Matrix.det_diagonal] using congr_arg Matrix.det hmat
    have hprod_ne : (∏ i : Fin n, a i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha_ne i
    have hm_lhs := Polynomial.rootMultiplicity_mul (x := f₀) (mul_ne_zero hP_unit.ne_zero hprod_ne)
    have hm_rhs := Polynomial.rootMultiplicity_mul (x := f₀) (mul_ne_zero hdet hQ_unit.ne_zero)
    rw [hdet_eq, hm_rhs, rootMultiplicity_eq_zero_of_isUnit hP_unit,
      rootMultiplicity_eq_zero_of_isUnit hQ_unit,
      rootMultiplicity_prod Finset.univ a f₀ (fun i _ ↦ ha_ne i)] at hm_lhs
    omega
  let μ : (Fin n → ℂ[X]) → V := fun c ↦ ∑ m : Fin n, ψ (c m) * v m
  have hμ_zero : μ 0 = 0 := by simp [μ]
  have hμ_add : ∀ x y : Fin n → ℂ[X], μ (x + y) = μ x + μ y := fun x y ↦ by
    simp only [μ, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hμ_smul : ∀ (p : ℂ[X]) (x : Fin n → ℂ[X]), μ (p • x) = ψ p * μ x := fun p x ↦ by
    simp only [μ, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  have hμ_sum : ∀ (s : Finset (Fin n)) (g : Fin n → Fin n → ℂ[X]),
      μ (∑ i ∈ s, g i) = ∑ i ∈ s, μ (g i) := by
    intro s g
    induction s using Finset.induction with
    | empty => exact hμ_zero
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hμ_add, ih]
  let Idx := Σ i : Fin n, Fin ((a i).rootMultiplicity f₀)
  let f_idx : Idx → V := fun ij ↦ μ ((Polynomial.X : ℂ[X]) ^ (ij.2 : ℕ) • b' ij.1)
  let Φ_lin : (Idx → ℂ) →ₗ[ℂ] V :=
    { toFun := fun c ↦ ∑ ij : Idx, c ij • f_idx ij
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hΦ_surj : Function.Surjective Φ_lin := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro z _
    obtain ⟨w, rfl⟩ := hspan z
    have hw : w = ∑ i : Fin n, (b'.repr w i) • b' i := (b'.sum_repr w).symm
    change μ w ∈ LinearMap.range Φ_lin
    rw [hw, hμ_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    set m_i := (a i).rootMultiplicity f₀
    obtain ⟨u_i, hu_eq, hu_ndvd⟩ :=
      Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (a i) (ha_ne i) f₀
    obtain ⟨α, β, hbez⟩ := exists_bezout_X_sub_C_pow hu_ndvd k
    have hμ_ai : μ (a i • b' i) = 0 := by
      rw [← ha_eq i]
      obtain ⟨c, hc⟩ := (ab' i).2
      rw [← hc]
      exact hker c
    have hμ_mi : ψ ((Polynomial.X - Polynomial.C f₀) ^ m_i) * μ (b' i) = 0 := by
      have hid : (Polynomial.X - Polynomial.C f₀) ^ m_i =
          α * a i + β * (Polynomial.X - Polynomial.C f₀) ^ m_i *
            (Polynomial.X - Polynomial.C f₀) ^ k := by
        calc (Polynomial.X - Polynomial.C f₀) ^ m_i
            = (α * u_i + β * (Polynomial.X - Polynomial.C f₀) ^ k) *
                (Polynomial.X - Polynomial.C f₀) ^ m_i := by rw [hbez, one_mul]
          _ = α * ((Polynomial.X - Polynomial.C f₀) ^ m_i * u_i) +
                β * (Polynomial.X - Polynomial.C f₀) ^ m_i *
                  (Polynomial.X - Polynomial.C f₀) ^ k := by ring
          _ = α * a i + β * (Polynomial.X - Polynomial.C f₀) ^ m_i *
                (Polynomial.X - Polynomial.C f₀) ^ k := by rw [← hu_eq]
      rw [hid, map_add, add_mul, map_mul, mul_assoc, ← hμ_smul (a i), hμ_ai, mul_zero, zero_add,
        map_mul, hk, mul_zero, zero_mul]
    obtain ⟨q, c, hp_eq⟩ := eq_mul_X_sub_C_pow_add_sum f₀ m_i (b'.repr w i)
    rw [hμ_smul, hp_eq, map_add, add_mul, map_mul, mul_assoc, hμ_mi, mul_zero, zero_add,
      map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hterm : ψ (Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) * μ (b' i) =
        c j • f_idx ⟨i, j⟩ := by
      dsimp only [f_idx]
      rw [hμ_smul, map_mul, ← Polynomial.algebraMap_eq, ψ.commutes (c j),
        Algebra.smul_def, mul_assoc]
    rw [hterm]
    refine Submodule.smul_mem _ (c j) ⟨Pi.single ⟨i, j⟩ 1, ?_⟩
    simp [Φ_lin, Pi.single_apply]
  calc Module.finrank ℂ V
      ≤ Module.finrank ℂ (Idx → ℂ) := LinearMap.finrank_le_finrank_of_surjective hΦ_surj
    _ = Fintype.card Idx := Module.finrank_pi ℂ
    _ = ∑ i : Fin n, (a i).rootMultiplicity f₀ := by simp [Idx]
    _ = S.det.rootMultiplicity f₀ := hdet_mult.symm

/-! ### 3. Local quotient isolation, fiber multiplicity bound, and `\eqref{eq:BKK}` -/

/-- At every torus point `p ∈ (ℂ^*)^2`, `localQuotient (QPoly θ) (RPoly θ) p` and
`localQuotient (QPoly θ) (RHatPoly θ) p` are `ℂ`-algebra isomorphic. -/
noncomputable def localQuotientRPolyEquivRHatPoly (θ : ChargeParams ℂ) {p : Fin 2 → ℂ}
    (hp0 : p 0 ≠ 0) (hp1 : p 1 ≠ 0) :
    localQuotient (QPoly θ) (RPoly θ) p ≃ₐ[ℂ] localQuotient (QPoly θ) (RHatPoly θ) p := by
  let R := MvPolynomial (Fin 2) ℂ
  let A := Localization.AtPrime (maxIdealAt p)
  let ι : R →+* A := algebraMap R A
  have hu_mem : MvPolynomial.X 0 * MvPolynomial.X 1 ∈ (maxIdealAt p).primeCompl := by
    rw [Ideal.mem_primeCompl_iff, mem_maxIdealAt_iff]
    simp [hp0, hp1]
  have hu : IsUnit (ι (MvPolynomial.X 0 * MvPolynomial.X 1)) :=
    IsLocalization.map_units A (⟨_, hu_mem⟩ : (maxIdealAt p).primeCompl)
  have hspan1 := (span_sub_mul_eq (QPoly θ) (RPoly θ) (qBoundPoly θ) p).symm
  rw [← RTildePoly_eq θ] at hspan1
  have hspan2 : Ideal.span {ι (QPoly θ), ι (RTildePoly θ)} =
      Ideal.span {ι (QPoly θ), ι (RHatPoly θ)} := by
    rw [RTildePoly_eq_mul_RHatPoly θ, map_mul]
    refine le_antisymm ?_ ?_ <;> rw [Ideal.span_le]
    · rintro x (rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rintro x (rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · obtain ⟨u, hu_eq⟩ := hu
        have hmem : (u : A) * ι (RHatPoly θ) ∈
            Ideal.span {ι (QPoly θ), ι (MvPolynomial.X 0 * MvPolynomial.X 1) * ι (RHatPoly θ)} := by
          rw [hu_eq]
          exact Ideal.subset_span (by simp)
        simpa [← mul_assoc] using Ideal.mul_mem_left _ (↑u⁻¹ : A) hmem
  exact localQuotientEquivOfIdealEq (hspan1.trans hspan2)

/-- Equality of `localMult` for `(QPoly θ, RPoly θ)` and `(QPoly θ, RHatPoly θ)` on `(ℂ^*)^2`. -/
theorem localMult_RPoly_eq_RHatPoly (θ : ChargeParams ℂ) {p : Fin 2 → ℂ}
    (hp0 : p 0 ≠ 0) (hp1 : p 1 ≠ 0) :
    localMult (QPoly θ) (RPoly θ) p = localMult (QPoly θ) (RHatPoly θ) p :=
  (localQuotientRPolyEquivRHatPoly θ hp0 hp1).toLinearEquiv.finrank_eq

private theorem eval_map_toBivarG {S : Type*} [CommRing S] [Algebra ℂ S]
    (x₀ x₁ : S) (P : MvPolynomial (Fin 2) ℂ) :
    ((toBivarG P).map (Polynomial.aeval x₀ : ℂ[X] →ₐ[ℂ] S).toRingHom).eval x₁ =
      MvPolynomial.aeval ![x₀, x₁] P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [Algebra.algebraMap_eq_smul_one]
  | add A B hA hB =>
    rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, hA, hB]
  | mul_X A i hA =>
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [map_mul, toBivarG_X_zero, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
        Polynomial.eval_C, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, hA]
      simp
    · simp only [Fin.mk_one]
      rw [map_mul, toBivarG_X_one, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul,
        Polynomial.eval_X, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hA]

private theorem natDegree_toBivarG_le_degreeOf_one {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin 2) K) :
    (toBivarG P).natDegree ≤ P.degreeOf 1 := by
  rw [toBivarG_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_degreeOf_of_mem_support 1 hm)

private theorem aeval_resRHat_mem_span (θ : ChargeParams ℂ) :
    Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) (resRHat θ) ∈
      Ideal.span {QPoly θ, RHatPoly θ} := by
  let R := MvPolynomial (Fin 2) ℂ
  let I : Ideal R := Ideal.span {QPoly θ, RHatPoly θ}
  let π : R →ₐ[ℂ] R ⧸ I := Ideal.Quotient.mkₐ ℂ I
  let φ : ℂ[X] →+* R ⧸ I := (Polynomial.aeval (π (MvPolynomial.X 0)) : ℂ[X] →ₐ[ℂ] R ⧸ I).toRingHom
  have hev : ∀ P : R, ((toBivarG P).map φ).eval (π (MvPolynomial.X 1)) = π P := by
    intro P
    dsimp only [φ]
    rw [eval_map_toBivarG]
    have hcomp : MvPolynomial.aeval ![π (MvPolynomial.X 0), π (MvPolynomial.X 1)] = π :=
      MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp
    rw [hcomp]
  have hQ0 : ((toBivarG (QPoly θ)).map φ).eval (π (MvPolynomial.X 1)) = 0 := by
    rw [hev]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hR0 : ((toBivarG (RHatPoly θ)).map φ).eval (π (MvPolynomial.X 1)) = 0 := by
    rw [hev]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hdQ : ((toBivarG (QPoly θ)).map φ).natDegree ≤ 4 :=
    Polynomial.natDegree_map_le.trans
      ((natDegree_toBivarG_le_degreeOf_one (QPoly θ)).trans (degreeOf_one_QPoly_le θ))
  have hdR : ((toBivarG (RHatPoly θ)).map φ).natDegree ≤ 4 :=
    Polynomial.natDegree_map_le.trans
      ((natDegree_toBivarG_le_degreeOf_one (RHatPoly θ)).trans (degreeOf_one_RHatPoly_le θ))
  have hres0 : φ (resRHat θ) = 0 := by
    rw [resRHat_def, ← Polynomial.resultant_map_map]
    exact resultant_eq_zero_of_eval_eq_zero (m := 3) (n := 3) hdQ hdR hQ0 hR0
  have hφ_eq : φ (resRHat θ) = π (Polynomial.aeval (MvPolynomial.X 0) (resRHat θ)) := by
    dsimp [φ]
    rw [← Polynomial.aeval_algHom_apply π (MvPolynomial.X 0) (resRHat θ)]
  rw [hφ_eq] at hres0
  exact Ideal.Quotient.eq_zero_iff_mem.mp hres0

private theorem X_zero_sub_C_dvd_sub_aeval_evalFPoly (f₀ : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    (MvPolynomial.X 0 - MvPolynomial.C f₀) ∣
      P - Polynomial.aeval (MvPolynomial.X 1) (evalFPoly f₀ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [evalFPoly_def]
  | add A B hA hB =>
    rw [map_add, map_add,
      show A + B - (Polynomial.aeval (MvPolynomial.X 1) (evalFPoly f₀ A) +
          Polynomial.aeval (MvPolynomial.X 1) (evalFPoly f₀ B)) =
        (A - Polynomial.aeval (MvPolynomial.X 1) (evalFPoly f₀ A)) +
        (B - Polynomial.aeval (MvPolynomial.X 1) (evalFPoly f₀ B)) by ring]
    exact dvd_add hA hB
  | mul_X A i hA =>
    fin_cases i
    · change (MvPolynomial.X 0 - MvPolynomial.C f₀) ∣
        A * MvPolynomial.X 0 -
          Polynomial.aeval (MvPolynomial.X 1) (evalFPoly f₀ (A * MvPolynomial.X 0))
      have hid : evalFPoly f₀ (A * MvPolynomial.X 0) = evalFPoly f₀ A * Polynomial.C f₀ := by
        simp [evalFPoly_def]
      rw [hid, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [show A * MvPolynomial.X 0 -
            Polynomial.aeval (MvPolynomial.X 1) (evalFPoly f₀ A) * MvPolynomial.C f₀ =
          (A - Polynomial.aeval (MvPolynomial.X 1) (evalFPoly f₀ A)) * MvPolynomial.X 0 +
          Polynomial.aeval (MvPolynomial.X 1) (evalFPoly f₀ A) *
            (MvPolynomial.X 0 - MvPolynomial.C f₀) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_left _ _)
    · change (MvPolynomial.X 0 - MvPolynomial.C f₀) ∣
        A * MvPolynomial.X 1 -
          Polynomial.aeval (MvPolynomial.X 1) (evalFPoly f₀ (A * MvPolynomial.X 1))
      have hid : evalFPoly f₀ (A * MvPolynomial.X 1) = evalFPoly f₀ A * Polynomial.X := by
        simp [evalFPoly_def]
      rw [hid, map_mul, Polynomial.aeval_X]
      rw [show A * MvPolynomial.X 1 -
            Polynomial.aeval (MvPolynomial.X 1) (evalFPoly f₀ A) * MvPolynomial.X 1 =
          (A - Polynomial.aeval (MvPolynomial.X 1) (evalFPoly f₀ A)) * MvPolynomial.X 1 by ring]
      exact dvd_mul_of_dvd_left hA _

private theorem evalFPoly_not_both_zero {θ : ChargeParams ℂ}
    (hfin : {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 ≠ 0 ∧
      MvPolynomial.eval p (QPoly θ) = 0 ∧ MvPolynomial.eval p (RHatPoly θ) = 0}.Finite)
    {f₀ : ℂ} (hf₀ : f₀ ≠ 0) :
    evalFPoly f₀ (QPoly θ) ≠ 0 ∨ evalFPoly f₀ (RHatPoly θ) ≠ 0 := by
  by_contra hboth
  rw [not_or, not_not, not_not] at hboth
  let emb : ℕ → Fin 2 → ℂ := fun n ↦ ![f₀, (n + 1 : ℂ)]
  have hinj : Function.Injective emb := by
    intro m n hmn
    have h1 : ((m : ℂ) + 1) = ((n : ℂ) + 1) := congr_fun hmn 1
    exact Nat.cast_injective (add_right_cancel h1)
  have hmem : ∀ n : ℕ, emb n ∈ {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 ≠ 0 ∧
      MvPolynomial.eval p (QPoly θ) = 0 ∧ MvPolynomial.eval p (RHatPoly θ) = 0} := by
    intro n
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine ⟨hf₀, hn, ?_, ?_⟩
    · rw [← eval_evalFPoly, hboth.1, Polynomial.eval_zero]
    · rw [← eval_evalFPoly, hboth.2, Polynomial.eval_zero]
  have hfin_pre : (emb ⁻¹' {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 ≠ 0 ∧
      MvPolynomial.eval p (QPoly θ) = 0 ∧ MvPolynomial.eval p (RHatPoly θ) = 0}).Finite :=
    hfin.preimage fun _ _ _ _ h ↦ hinj h
  have huniv : (Set.univ : Set ℕ).Finite := hfin_pre.subset fun n _ ↦ hmem n
  exact Set.infinite_univ huniv

private theorem span_pair_pow_le {R : Type*} [CommRing R] {a b : R} :
    ∀ (k m : ℕ) {K : Ideal R}, a ^ k ∈ K → b ^ m ∈ K →
      (Ideal.span {a, b}) ^ (k + m) ≤ K
  | 0, m, K, hk, _ => by
    rw [pow_zero] at hk
    rw [Ideal.eq_top_of_isUnit_mem K hk isUnit_one]
    exact le_top
  | k + 1, 0, K, _, hm => by
    rw [pow_zero] at hm
    rw [Ideal.eq_top_of_isUnit_mem K hm isUnit_one]
    exact le_top
  | k + 1, m + 1, K, hk, hm => by
    let Ka : Ideal R :=
      { carrier := {x : R | x * a ∈ K}
        add_mem' := fun hx hy ↦ by change _ ∈ K; rw [add_mul]; exact K.add_mem hx hy
        zero_mem' := by change 0 * a ∈ K; simp
        smul_mem' := fun r x hx ↦ by
          change r • x * a ∈ K
          rw [smul_eq_mul, mul_assoc]
          exact K.mul_mem_left r hx }
    let Kb : Ideal R :=
      { carrier := {x : R | x * b ∈ K}
        add_mem' := fun hx hy ↦ by change _ ∈ K; rw [add_mul]; exact K.add_mem hx hy
        zero_mem' := by change 0 * b ∈ K; simp
        smul_mem' := fun r x hx ↦ by
          change r • x * b ∈ K
          rw [smul_eq_mul, mul_assoc]
          exact K.mul_mem_left r hx }
    have hKa : (Ideal.span {a, b}) ^ (k + (m + 1)) ≤ Ka :=
      span_pair_pow_le k (m + 1) (by change a ^ k * a ∈ K; rwa [← pow_succ])
        (by change b ^ (m + 1) * a ∈ K; exact K.mul_mem_right a hm)
    have hKb : (Ideal.span {a, b}) ^ ((k + 1) + m) ≤ Kb :=
      span_pair_pow_le (k + 1) m
        (by change a ^ (k + 1) * b ∈ K; exact K.mul_mem_right b hk)
        (by change b ^ m * b ∈ K; rwa [← pow_succ])
    rw [show k + 1 + (m + 1) = (k + 1 + m) + 1 by omega, pow_succ]
    refine Submodule.mul_le.mpr fun u hu v hv ↦ ?_
    obtain ⟨p, q, rfl⟩ := Ideal.mem_span_pair.mp hv
    rw [show u * (p * a + q * b) = p * (u * a) + q * (u * b) by ring]
    have hua : u * a ∈ K := hKa (by rwa [show k + (m + 1) = k + 1 + m by omega])
    have hub : u * b ∈ K := hKb hu
    exact K.add_mem (K.mul_mem_left p hua) (K.mul_mem_left q hub)

private noncomputable def mkLocalQuotientAlgHom (F G : MvPolynomial (Fin 2) ℂ)
    (p : Fin 2 → ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] localQuotient F G p where
  toRingHom :=
    (Ideal.Quotient.mk _).comp
      (algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maxIdealAt p)))
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply ℂ (Localization.AtPrime (maxIdealAt p))
        (localQuotient F G p),
      Ideal.Quotient.algebraMap_eq,
      IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ)
        (Localization.AtPrime (maxIdealAt p)) c]
    rfl

private theorem mkLocalQuotient_X_zero_pow_eq_zero {θ : ChargeParams ℂ} (hres : resRHat θ ≠ 0)
    (p : Fin 2 → ℂ) :
    mkLocalQuotientAlgHom (QPoly θ) (RHatPoly θ) p
      ((MvPolynomial.X 0 - MvPolynomial.C (p 0)) ^ ((resRHat θ).rootMultiplicity (p 0))) = 0 := by
  let A := Localization.AtPrime (maxIdealAt p)
  let mkQ := mkLocalQuotientAlgHom (QPoly θ) (RHatPoly θ) p
  set k := (resRHat θ).rootMultiplicity (p 0)
  obtain ⟨u, hu_eq, hu_ndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (resRHat θ) hres (p 0)
  have hu_eval : u.eval (p 0) ≠ 0 := mt Polynomial.dvd_iff_isRoot.mpr hu_ndvd
  have hu_notMem : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) u ∉
      maxIdealAt p := by
    rw [mem_maxIdealAt_iff]
    have hev :
        MvPolynomial.eval p (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) u) =
          u.eval (p 0) := by
      calc MvPolynomial.eval p (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) u)
          = (MvPolynomial.aeval p)
              (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) u) := by
              rw [← MvPolynomial.coe_aeval_eq_eval]; rfl
        _ = Polynomial.aeval ((MvPolynomial.aeval p) (MvPolynomial.X 0)) u :=
              (Polynomial.aeval_algHom_apply (MvPolynomial.aeval p) (MvPolynomial.X 0) u).symm
        _ = u.eval (p 0) := by simp
    rw [hev]
    exact hu_eval
  have hu_unit : IsUnit (mkQ (Polynomial.aeval (MvPolynomial.X 0) u)) :=
    RingHom.isUnit_map (Ideal.Quotient.mk _)
      (IsLocalization.map_units A (⟨_, hu_notMem⟩ : (maxIdealAt p).primeCompl))
  have hmem := aeval_resRHat_mem_span θ
  have hzero : mkQ (Polynomial.aeval (MvPolynomial.X 0) (resRHat θ)) = 0 := by
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem
    rw [← hab, map_add, map_mul, map_mul]
    have hQ : mkQ (QPoly θ) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    have hR : mkQ (RHatPoly θ) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [hQ, hR, mul_zero, mul_zero, add_zero]
  rw [hu_eq, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq, map_mul] at hzero
  exact hu_unit.mul_left_eq_zero.mp hzero

private theorem exists_maxIdealAt_pow_le_ker_mkLocalQuotient {θ : ChargeParams ℂ}
    (hres : resRHat θ ≠ 0)
    (hfin : {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 ≠ 0 ∧
      MvPolynomial.eval p (QPoly θ) = 0 ∧ MvPolynomial.eval p (RHatPoly θ) = 0}.Finite)
    {p : Fin 2 → ℂ} (hp0 : p 0 ≠ 0) :
    ∃ M : ℕ, 1 ≤ M ∧
      maxIdealAt p ^ M ≤
        RingHom.ker (mkLocalQuotientAlgHom (QPoly θ) (RHatPoly θ) p).toRingHom := by
  let A := Localization.AtPrime (maxIdealAt p)
  let mkQ := mkLocalQuotientAlgHom (QPoly θ) (RHatPoly θ) p
  have hx0_raw := mkLocalQuotient_X_zero_pow_eq_zero hres p
  generalize hk_def : (resRHat θ).rootMultiplicity (p 0) = k at hx0_raw
  have hx0 : mkQ ((MvPolynomial.X 0 - MvPolynomial.C (p 0)) ^ k) = 0 := hx0_raw
  have hH_exists : ∃ H : MvPolynomial (Fin 2) ℂ, mkQ H = 0 ∧ evalFPoly (p 0) H ≠ 0 := by
    rcases evalFPoly_not_both_zero hfin hp0 with hQ | hR
    · exact ⟨QPoly θ,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _)), hQ⟩
    · exact ⟨RHatPoly θ,
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))), hR⟩
  obtain ⟨H, hH0, hPH_ne⟩ := hH_exists
  let PH := evalFPoly (p 0) H
  obtain ⟨H₁, hH₁⟩ := X_zero_sub_C_dvd_sub_aeval_evalFPoly (p 0) H
  have hPH_pow0 : mkQ (Polynomial.aeval (MvPolynomial.X 1) (PH ^ k)) = 0 := by
    have h1 : mkQ (Polynomial.aeval (MvPolynomial.X 1) PH) =
        -(mkQ (MvPolynomial.X 0 - MvPolynomial.C (p 0)) * mkQ H₁) := by
      have hsub := congr_arg mkQ hH₁
      rw [map_sub, hH0, zero_sub, map_mul] at hsub
      exact neg_eq_iff_eq_neg.mp hsub
    rw [map_pow, map_pow, h1, neg_pow, mul_pow, ← map_pow, hx0, zero_mul, mul_zero]
  have hPHk_ne : PH ^ k ≠ 0 := pow_ne_zero k hPH_ne
  obtain ⟨v, hv_eq, hv_ndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (PH ^ k) hPHk_ne (p 1)
  generalize hm_def : (PH ^ k).rootMultiplicity (p 1) = m at hv_eq
  have hv_eval : v.eval (p 1) ≠ 0 := mt Polynomial.dvd_iff_isRoot.mpr hv_ndvd
  have hv_notMem : Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) v ∉
      maxIdealAt p := by
    rw [mem_maxIdealAt_iff]
    have hev :
        MvPolynomial.eval p (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) v) =
          v.eval (p 1) := by
      calc MvPolynomial.eval p (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) v)
          = (MvPolynomial.aeval p)
              (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) v) := by
              rw [← MvPolynomial.coe_aeval_eq_eval]; rfl
        _ = Polynomial.aeval ((MvPolynomial.aeval p) (MvPolynomial.X 1)) v :=
              (Polynomial.aeval_algHom_apply (MvPolynomial.aeval p) (MvPolynomial.X 1) v).symm
        _ = v.eval (p 1) := by simp
    rw [hev]
    exact hv_eval
  have hv_unit : IsUnit (mkQ (Polynomial.aeval (MvPolynomial.X 1) v)) :=
    RingHom.isUnit_map (Ideal.Quotient.mk _)
      (IsLocalization.map_units A (⟨_, hv_notMem⟩ : (maxIdealAt p).primeCompl))
  rw [hv_eq, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq, map_mul] at hPH_pow0
  have hx1 : mkQ ((MvPolynomial.X 1 - MvPolynomial.C (p 1)) ^ m) = 0 :=
    hv_unit.mul_left_eq_zero.mp hPH_pow0
  refine ⟨k + m + 1, Nat.le_add_left 1 (k + m), ?_⟩
  refine (Ideal.pow_le_pow_right (Nat.le_succ (k + m))).trans ?_
  have hspan_le :
      (Ideal.span {MvPolynomial.X 0 - MvPolynomial.C (p 0),
        MvPolynomial.X 1 - MvPolynomial.C (p 1)}) ^ (k + m) ≤ RingHom.ker mkQ.toRingHom :=
    span_pair_pow_le k m (K := RingHom.ker mkQ.toRingHom)
      (RingHom.mem_ker.mpr hx0) (RingHom.mem_ker.mpr hx1)
  rwa [← maxIdealAt_def] at hspan_le

private theorem surjective_mkLocalQuotient_of_pow_le {F G : MvPolynomial (Fin 2) ℂ}
    {p : Fin 2 → ℂ} {M : ℕ}
    (hM : maxIdealAt p ^ M ≤ RingHom.ker (mkLocalQuotientAlgHom F G p).toRingHom) :
    Function.Surjective (mkLocalQuotientAlgHom F G p) := by
  let R := MvPolynomial (Fin 2) ℂ
  let A := Localization.AtPrime (maxIdealAt p)
  let mkQ := mkLocalQuotientAlgHom F G p
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨r, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq (maxIdealAt p).primeCompl x
  have hc : MvPolynomial.eval p s ≠ 0 := fun h0 ↦ hs ((mem_maxIdealAt_iff s).mpr h0)
  let w : R := 1 - MvPolynomial.C (MvPolynomial.eval p s)⁻¹ * s
  have hw : w ∈ maxIdealAt p := by
    rw [mem_maxIdealAt_iff]
    simp [w, inv_mul_cancel₀ hc]
  let t : R := MvPolynomial.C (MvPolynomial.eval p s)⁻¹ * ∑ j ∈ Finset.range M, w ^ j
  have h1st : 1 - s * t ∈ maxIdealAt p ^ M := by
    have hid : 1 - s * t = w ^ M := by
      have hsw : s * MvPolynomial.C (MvPolynomial.eval p s)⁻¹ = 1 - w := by
        dsimp [w]; ring
      calc 1 - s * t = 1 - (s * MvPolynomial.C (MvPolynomial.eval p s)⁻¹) *
            ∑ j ∈ Finset.range M, w ^ j := by dsimp [t]; ring
        _ = 1 + (w - 1) * ∑ j ∈ Finset.range M, w ^ j := by rw [hsw]; ring
        _ = 1 + (w ^ M - 1) := by rw [mul_geom_sum]
        _ = w ^ M := by ring
    rw [hid]
    exact Ideal.pow_mem_pow hw M
  have hst_one : mkQ s * mkQ t = 1 := by
    have h0 : mkQ (1 - s * t) = 0 := hM h1st
    rw [map_sub, map_one, map_mul, sub_eq_zero] at h0
    exact h0.symm
  refine ⟨r * t, ?_⟩
  have hsy : mkQ s * Ideal.Quotient.mk _ (IsLocalization.mk' A r ⟨s, hs⟩) = mkQ r := by
    change Ideal.Quotient.mk _ (algebraMap R A s) *
      Ideal.Quotient.mk _ (IsLocalization.mk' A r ⟨s, hs⟩) =
      Ideal.Quotient.mk _ (algebraMap R A r)
    rw [← map_mul, mul_comm, IsLocalization.mk'_spec]
  calc mkQ (r * t) = mkQ t * mkQ r := by rw [map_mul, mul_comm]
    _ = mkQ t * (mkQ s * Ideal.Quotient.mk _ (IsLocalization.mk' A r ⟨s, hs⟩)) := by rw [hsy]
    _ = (mkQ s * mkQ t) * Ideal.Quotient.mk _ (IsLocalization.mk' A r ⟨s, hs⟩) := by ring
    _ = Ideal.Quotient.mk _ (IsLocalization.mk' A r ⟨s, hs⟩) := by rw [hst_one, one_mul]

/-- Every torus point `p ∈ (ℂ^*)^2` has finite-dimensional local quotient for `(QPoly, RHatPoly)`
whenever `resRHat θ ≠ 0` and the torus common zero set is finite. -/
theorem finiteDimensional_localQuotient_of_torus {θ : ChargeParams ℂ} (hres : resRHat θ ≠ 0)
    (hfin : {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 ≠ 0 ∧
      MvPolynomial.eval p (QPoly θ) = 0 ∧ MvPolynomial.eval p (RHatPoly θ) = 0}.Finite)
    {p : Fin 2 → ℂ} (hp0 : p 0 ≠ 0) :
    FiniteDimensional ℂ (localQuotient (QPoly θ) (RHatPoly θ) p) := by
  obtain ⟨M, hM1, hM_le⟩ := exists_maxIdealAt_pow_le_ker_mkLocalQuotient hres hfin hp0
  have hsurj := surjective_mkLocalQuotient_of_pow_le hM_le
  have hpos : 0 < Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ maxIdealAt p ^ M) := by
    rw [finrank_quotient_maxIdeal_pow]
    have hmul : 2 ≤ M * (M + 1) := by nlinarith
    omega
  have : FiniteDimensional ℂ (MvPolynomial (Fin 2) ℂ ⧸ maxIdealAt p ^ M) :=
    Module.finite_of_finrank_pos hpos
  let π_lin : (MvPolynomial (Fin 2) ℂ ⧸ maxIdealAt p ^ M) →ₗ[ℂ]
      localQuotient (QPoly θ) (RHatPoly θ) p :=
    Submodule.liftQ ((maxIdealAt p ^ M).restrictScalars ℂ)
      (mkLocalQuotientAlgHom (QPoly θ) (RHatPoly θ) p).toLinearMap
      fun r hr ↦ hM_le hr
  have hπ_surj : Function.Surjective π_lin := by
    intro y
    obtain ⟨r, rfl⟩ := hsurj y
    exact ⟨Ideal.Quotient.mk _ r, rfl⟩
  exact Module.Finite.of_surjective π_lin hπ_surj

private theorem isCoprime_maxIdealAt_of_ne {p q : Fin 2 → ℂ} (hpq : p ≠ q) :
    IsCoprime (maxIdealAt p) (maxIdealAt q) := by
  have hex : ∃ i : Fin 2, p i ≠ q i := by
    by_contra hall
    push Not at hall
    exact hpq (funext hall)
  obtain ⟨i, hi⟩ := hex
  rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff]
  intro r _
  have hsub_ne : q i - p i ≠ 0 := sub_ne_zero.mpr hi.symm
  have hmem_p : MvPolynomial.X i - MvPolynomial.C (p i) ∈ maxIdealAt p := by
    rw [maxIdealAt_def]
    fin_cases i <;> exact Ideal.subset_span (by simp)
  have hmem_q : MvPolynomial.X i - MvPolynomial.C (q i) ∈ maxIdealAt q := by
    rw [maxIdealAt_def]
    fin_cases i <;> exact Ideal.subset_span (by simp)
  have hdiff : MvPolynomial.C (q i - p i) ∈ maxIdealAt p ⊔ maxIdealAt q := by
    have hsub_eq : (MvPolynomial.C (q i - p i) : MvPolynomial (Fin 2) ℂ) =
        (MvPolynomial.X i - MvPolynomial.C (p i)) -
        (MvPolynomial.X i - MvPolynomial.C (q i)) := by
      rw [map_sub]
      ring
    rw [hsub_eq]
    exact Submodule.sub_mem _ (Ideal.mem_sup_left hmem_p) (Ideal.mem_sup_right hmem_q)
  have hone : (1 : MvPolynomial (Fin 2) ℂ) ∈ maxIdealAt p ⊔ maxIdealAt q := by
    have hm := (maxIdealAt p ⊔ maxIdealAt q).mul_mem_left (MvPolynomial.C (q i - p i)⁻¹) hdiff
    rwa [← map_mul, inv_mul_cancel₀ hsub_ne, map_one] at hm
  simpa using (maxIdealAt p ⊔ maxIdealAt q).mul_mem_left r hone

private theorem sylvester_4_4_mulVec_sum_eq_zero {V : Type*} [CommRing V]
    (P Q : ℂ[X][X]) (ψ : ℂ[X] →+* V) (y : V)
    (hP : ∑ i ∈ Finset.range 5, ψ (P.coeff i) * y ^ i = 0)
    (hQ : ∑ i ∈ Finset.range 5, ψ (Q.coeff i) * y ^ i = 0)
    (c : Fin (4 + 4) → ℂ[X]) :
    ∑ r : Fin (4 + 4), ψ (((Polynomial.sylvester P Q 4 4).mulVec c) r) * y ^ (r : ℕ) = 0 := by
  let S := Polynomial.sylvester P Q 4 4
  have hcol : ∀ col : Fin (4 + 4), ∑ r : Fin (4 + 4), ψ (S r col) * y ^ (r : ℕ) = 0 := by
    intro col
    change ∑ r : Fin 8, ψ (S r col) * y ^ (r : ℕ) = 0
    induction col using Fin.addCases with
    | left j =>
      have hid : ∑ r : Fin 8, ψ (S r (Fin.castAdd 4 j)) * y ^ (r : ℕ) =
          y ^ (j : ℕ) * ∑ i ∈ Finset.range 5, ψ (Q.coeff i) * y ^ i := by
        simp only [S, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
        fin_cases j <;> simp [Fin.sum_univ_eight, Finset.sum_range_succ] <;> ring
      rw [hid, hQ, mul_zero]
    | right j =>
      have hid : ∑ r : Fin 8, ψ (S r (Fin.natAdd 4 j)) * y ^ (r : ℕ) =
          y ^ (j : ℕ) * ∑ i ∈ Finset.range 5, ψ (P.coeff i) * y ^ i := by
        simp only [S, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
        fin_cases j <;> simp [Fin.sum_univ_eight, Finset.sum_range_succ] <;> ring
      rw [hid, hP, mul_zero]
  have hswap : ∑ r : Fin (4 + 4), ψ ((S.mulVec c) r) * y ^ (r : ℕ) =
      ∑ col : Fin (4 + 4), ψ (c col) * ∑ r : Fin (4 + 4), ψ (S r col) * y ^ (r : ℕ) := by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun col _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hswap]
  simp [hcol]

private theorem fiber_mult_sum_le_rootMultiplicity {θ : ChargeParams ℂ} (hres : resRHat θ ≠ 0)
    (hfin : {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 ≠ 0 ∧
      MvPolynomial.eval p (QPoly θ) = 0 ∧ MvPolynomial.eval p (RHatPoly θ) = 0}.Finite)
    {f₀ : ℂ} (hf₀ : f₀ ≠ 0) (G₀ : Finset (Fin 2 → ℂ))
    (hG₀ : ∀ p ∈ G₀, p 0 = f₀) :
    ∑ p ∈ G₀, localMult (QPoly θ) (RHatPoly θ) p ≤ (resRHat θ).rootMultiplicity f₀ := by
  classical
  let V := ∀ p : G₀, localQuotient (QPoly θ) (RHatPoly θ) p.1
  have hfin_p : ∀ p : G₀, FiniteDimensional ℂ (localQuotient (QPoly θ) (RHatPoly θ) p.1) :=
    fun p ↦ finiteDimensional_localQuotient_of_torus hres hfin (hG₀ p.1 p.2 ▸ hf₀)
  have hdim_V : Module.finrank ℂ V = ∑ p ∈ G₀, localMult (QPoly θ) (RHatPoly θ) p := by
    rw [Module.finrank_pi_fintype ℂ,
      ← Finset.sum_coe_sort G₀ (fun p ↦ localMult (QPoly θ) (RHatPoly θ) p)]
    rfl
  let Φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] V :=
    AlgHom.pi (fun p : G₀ ↦ mkLocalQuotientAlgHom (QPoly θ) (RHatPoly θ) p.1)
  have hM_all : ∀ p : G₀, ∃ M : ℕ, 1 ≤ M ∧
      maxIdealAt p.1 ^ M ≤
        RingHom.ker (mkLocalQuotientAlgHom (QPoly θ) (RHatPoly θ) p.1).toRingHom :=
    fun p ↦ exists_maxIdealAt_pow_le_ker_mkLocalQuotient hres hfin (hG₀ p.1 p.2 ▸ hf₀)
  choose M_fn hM1_fn hM_le_fn using hM_all
  have hΦ_surj : Function.Surjective Φ := by
    let K_fn : G₀ → Ideal (MvPolynomial (Fin 2) ℂ) :=
      fun p ↦ RingHom.ker (mkLocalQuotientAlgHom (QPoly θ) (RHatPoly θ) p.1).toRingHom
    have hcop : Pairwise (Function.onFun IsCoprime K_fn) := by
      intro p q hpq
      change IsCoprime (K_fn p) (K_fn q)
      have hpq_val : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
      have hcop_pow : IsCoprime (maxIdealAt p.1 ^ M_fn p) (maxIdealAt q.1 ^ M_fn q) :=
        (isCoprime_maxIdealAt_of_ne hpq_val).pow
      rw [Ideal.isCoprime_iff_sup_eq] at hcop_pow ⊢
      exact eq_top_iff.mpr (hcop_pow ▸ sup_le_sup (hM_le_fn p) (hM_le_fn q))
    let crt := Ideal.quotientInfRingEquivPiQuotient K_fn hcop
    intro y
    have hy_lift : ∀ p : G₀, ∃ r : MvPolynomial (Fin 2) ℂ,
        mkLocalQuotientAlgHom (QPoly θ) (RHatPoly θ) p.1 r = y p :=
      fun p ↦ surjective_mkLocalQuotient_of_pow_le (hM_le_fn p) (y p)
    choose r_fn hr_fn using hy_lift
    obtain ⟨q_inf, hq_inf⟩ := crt.surjective (fun p ↦ Ideal.Quotient.mk (K_fn p) (r_fn p))
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q_inf
    refine ⟨r, funext fun p ↦ ?_⟩
    have hp_eq := congr_fun hq_inf p
    rw [Ideal.quotientInfRingEquivPiQuotient_mk_apply] at hp_eq
    have hsub : r - r_fn p ∈ K_fn p := Ideal.Quotient.eq.mp hp_eq
    change mkLocalQuotientAlgHom (QPoly θ) (RHatPoly θ) p.1 r = y p
    rw [← hr_fn p, ← sub_eq_zero, ← map_sub]
    exact hsub
  have hΦ_Q : Φ (QPoly θ) = 0 := by
    ext p
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hΦ_R : Φ (RHatPoly θ) = 0 := by
    ext p
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  let ψ : ℂ[X] →ₐ[ℂ] V := Polynomial.aeval (Φ (MvPolynomial.X 0))
  let y : V := Φ (MvPolynomial.X 1)
  let k := (resRHat θ).rootMultiplicity f₀
  have hnil : ψ ((Polynomial.X - Polynomial.C f₀) ^ k) = 0 := by
    rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← Φ.commutes f₀,
      MvPolynomial.algebraMap_eq, ← map_sub, ← map_pow]
    ext p
    change mkLocalQuotientAlgHom (QPoly θ) (RHatPoly θ) p.1
      ((MvPolynomial.X 0 - MvPolynomial.C f₀) ^ k) = 0
    dsimp only [k]
    rw [← hG₀ p.1 p.2]
    exact mkLocalQuotient_X_zero_pow_eq_zero hres p.1
  let S := Polynomial.sylvester (toBivarG (QPoly θ)) (toBivarG (RHatPoly θ)) 4 4
  have hdet_S : S.det = resRHat θ := rfl
  have hspan : ∀ z : V, ∃ c : Fin (4 + 4) → ℂ[X],
      z = ∑ m : Fin (4 + 4), ψ (c m) * y ^ (m : ℕ) := by
    let W : Submodule ℂ V :=
      { carrier := {z : V | ∃ c : Fin 8 → ℂ[X], z = ∑ m : Fin 8, ψ (c m) * y ^ (m : ℕ)}
        add_mem' := by
          rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          exact ⟨c₁ + c₂, by simp [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro r _ ⟨c, rfl⟩
          refine ⟨fun m ↦ Polynomial.C r * c m, ?_⟩
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [map_mul, Polynomial.aeval_C, Algebra.smul_def, mul_assoc] }
    let t : V := ψ (Polynomial.X - Polynomial.C f₀)
    have ht_pow : t ^ k = 0 := by dsimp [t]; rw [← map_pow, hnil]
    have ht_W : ∀ w ∈ W, t * w ∈ W := by
      rintro _ ⟨c, rfl⟩
      refine ⟨fun m ↦ (Polynomial.X - Polynomial.C f₀) * c m, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [t]
      rw [map_mul, mul_assoc]
    have ht_pow_W : ∀ (n : ℕ), ∀ w ∈ W, t ^ n * w ∈ W := by
      intro n
      induction n with
      | zero => intro w hw; simpa using hw
      | succ n ih =>
        intro w hw
        rw [pow_succ', mul_assoc]
        exact ht_W _ (ih w hw)
    have hH_exists : ∃ H : MvPolynomial (Fin 2) ℂ,
        Φ H = 0 ∧ evalFPoly f₀ H ≠ 0 ∧ (evalFPoly f₀ H).natDegree ≤ 4 := by
      rcases evalFPoly_not_both_zero hfin hf₀ with hQ | hR
      · exact ⟨QPoly θ, hΦ_Q, hQ,
          (natDegree_evalFPoly_le f₀ (QPoly θ)).trans (degreeOf_one_QPoly_le θ)⟩
      · exact ⟨RHatPoly θ, hΦ_R, hR,
          (natDegree_evalFPoly_le f₀ (RHatPoly θ)).trans (degreeOf_one_RHatPoly_le θ)⟩
    obtain ⟨H, hΦH, hPH_ne, hPH_deg⟩ := hH_exists
    let PH := evalFPoly f₀ H
    obtain ⟨H₁, hH₁⟩ := X_zero_sub_C_dvd_sub_aeval_evalFPoly f₀ H
    have hΦ_aeval : ∀ p_g : ℂ[X],
        Φ (Polynomial.aeval (MvPolynomial.X 1) p_g) = Polynomial.aeval y p_g := by
      intro p_g
      rw [← Polynomial.aeval_algHom_apply Φ (MvPolynomial.X 1) p_g]
    have hΦ_X0_sub : Φ (MvPolynomial.X 0 - MvPolynomial.C f₀) = t := by
      dsimp [t, ψ]
      rw [map_sub, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        ← Φ.commutes f₀, MvPolynomial.algebraMap_eq]
    have hPH_t : Polynomial.aeval y PH = t * (-Φ H₁) := by
      have hsub := congr_arg Φ hH₁
      rw [map_sub, hΦH, zero_sub, map_mul, hΦ_X0_sub, hΦ_aeval] at hsub
      linear_combination -hsub
    have hdecomp : ∀ z : V, ∃ w ∈ W, ∃ z' : V, z = w + t * z' := by
      intro z
      obtain ⟨P, rfl⟩ := hΦ_surj z
      let pg := evalFPoly f₀ P
      obtain ⟨P₁, hP₁⟩ := X_zero_sub_C_dvd_sub_aeval_evalFPoly f₀ P
      have hP_eq : Φ P = Polynomial.aeval y pg + t * Φ P₁ := by
        have hsub := congr_arg Φ hP₁
        rw [map_sub, map_mul, hΦ_X0_sub, hΦ_aeval] at hsub
        linear_combination hsub
      let q := pg / PH
      let r := pg % PH
      have hdiv : PH * q + r = pg := EuclideanDomain.div_add_mod pg PH
      have hr_deg : r.natDegree < 8 := by
        rcases eq_or_ne r 0 with hr0 | hr_ne
        · simp [hr0]
        · have hlt := Polynomial.degree_mod_lt pg hPH_ne
          have hlt_nat := Polynomial.natDegree_lt_natDegree hr_ne hlt
          omega
      have hr_W : Polynomial.aeval y r ∈ W := by
        refine ⟨fun m ↦ Polynomial.C (r.coeff m), ?_⟩
        conv_lhs => rw [Polynomial.as_sum_range' r 8 hr_deg]
        rw [map_sum, Fin.sum_univ_eq_sum_range (fun m ↦ ψ (Polynomial.C (r.coeff m)) * y ^ m) 8]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X]
        simp only [ψ, Polynomial.aeval_C]
      refine ⟨Polynomial.aeval y r, hr_W, Φ P₁ - Polynomial.aeval y q * Φ H₁, ?_⟩
      have hpg_eq : Polynomial.aeval y pg =
          Polynomial.aeval y r + t * (-Polynomial.aeval y q * Φ H₁) := by
        rw [← hdiv, map_add, map_mul, hPH_t]
        ring
      rw [hP_eq, hpg_eq]
      ring
    have hind : ∀ (n : ℕ) (z : V), ∃ z' : V, z - t ^ n * z' ∈ W := by
      intro n
      induction n with
      | zero => exact fun z ↦ ⟨z, by simp⟩
      | succ n ih =>
        intro z
        obtain ⟨z₁, hz₁⟩ := ih z
        obtain ⟨w, hw, z₂, rfl⟩ := hdecomp z₁
        refine ⟨z₂, ?_⟩
        rw [show z - t ^ (n + 1) * z₂ = (z - t ^ n * (w + t * z₂)) + t ^ n * w by ring]
        exact W.add_mem hz₁ (ht_pow_W n w hw)
    intro z
    obtain ⟨z', hz'⟩ := hind k z
    rw [ht_pow, zero_mul, sub_zero] at hz'
    exact hz'
  have hker : ∀ c : Fin (4 + 4) → ℂ[X],
      ∑ r : Fin (4 + 4), ψ ((S.mulVec c) r) * y ^ (r : ℕ) = 0 := by
    have heval_bivar : ∀ M : MvPolynomial (Fin 2) ℂ, (toBivarG M).natDegree ≤ 4 →
        ∑ i ∈ Finset.range 5, ψ ((toBivarG M).coeff i) * y ^ i = Φ M := by
      intro M hdeg
      have hsum := Polynomial.as_sum_range' (toBivarG M) 5 (by omega)
      have hev := eval_map_toBivarG (Φ (MvPolynomial.X 0)) y M
      have hcomp : MvPolynomial.aeval ![Φ (MvPolynomial.X 0), y] = Φ :=
        MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [y]
      rw [hcomp] at hev
      rw [← hev]
      conv_rhs => rw [hsum]
      rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rfl
    have hsum_R : ∑ i ∈ Finset.range 5, ψ ((toBivarG (RHatPoly θ)).coeff i) * y ^ i = 0 := by
      rw [heval_bivar (RHatPoly θ)
        ((natDegree_toBivarG_le_degreeOf_one (RHatPoly θ)).trans (degreeOf_one_RHatPoly_le θ)),
        hΦ_R]
    have hsum_Q : ∑ i ∈ Finset.range 5, ψ ((toBivarG (QPoly θ)).coeff i) * y ^ i = 0 := by
      rw [heval_bivar (QPoly θ)
        ((natDegree_toBivarG_le_degreeOf_one (QPoly θ)).trans (degreeOf_one_QPoly_le θ)),
        hΦ_Q]
    intro c
    exact sylvester_4_4_mulVec_sum_eq_zero (toBivarG (QPoly θ)) (toBivarG (RHatPoly θ))
      (ψ : ℂ[X] →+* V) y hsum_Q hsum_R c
  rw [← hdim_V, ← hdet_S]
  exact finrank_le_det_rootMultiplicity (hdet_S ▸ hres) ψ (fun m ↦ y ^ (m : ℕ)) hspan hker ⟨k, hnil⟩

/-- **Complex Torus Multiplicity Bound**:
Whenever `resRHat θ ≠ 0` and `(QPoly θ, RHatPoly θ)` has finitely many common zeros in `(ℂ^*)^2`,
every finite set `Z` of common zeros in `(ℂ^*)^2` has total local intersection multiplicity at
most `28`. -/
theorem torus_mult_sum_le_28 {θ : ChargeParams ℂ} (hres : resRHat θ ≠ 0)
    (hfin : {p : Fin 2 → ℂ | p 0 ≠ 0 ∧ p 1 ≠ 0 ∧
      MvPolynomial.eval p (QPoly θ) = 0 ∧ MvPolynomial.eval p (RHatPoly θ) = 0}.Finite)
    (Z : Finset (Fin 2 → ℂ))
    (hZ : ∀ p ∈ Z, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧
      MvPolynomial.eval p (QPoly θ) = 0 ∧ MvPolynomial.eval p (RHatPoly θ) = 0) :
    ∑ p ∈ Z, localMult (QPoly θ) (RHatPoly θ) p ≤ 28 := by
  classical
  obtain ⟨P₀, hP₀_eq⟩ := X_sq_dvd_resRHat θ
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ hres (by simp [hP₀_eq, h0])
  have hX2_monic : (Polynomial.X ^ 2 : ℂ[X]).Monic := Polynomial.monic_X_pow 2
  have hdeg_P₀ : P₀.natDegree ≤ 28 := by
    have hdeg_mul := hX2_monic.natDegree_mul' hP₀_ne
    rw [Polynomial.natDegree_X_pow, ← hP₀_eq] at hdeg_mul
    have hle := natDegree_resRHat_le θ
    omega
  let F_set : Finset ℂ := Z.image (fun p ↦ p 0)
  have hmaps : ∀ p ∈ Z, p 0 ∈ F_set := fun p hp ↦ Finset.mem_image_of_mem _ hp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber_le : ∀ f₀ ∈ F_set,
      (∑ p ∈ Z with p 0 = f₀, localMult (QPoly θ) (RHatPoly θ) p) ≤ P₀.rootMultiplicity f₀ := by
    intro f₀ hf₀_mem
    obtain ⟨p₀, hp₀Z, rfl⟩ := Finset.mem_image.mp hf₀_mem
    have hf₀_ne : p₀ 0 ≠ 0 := (hZ p₀ hp₀Z).1
    have hle := fiber_mult_sum_le_rootMultiplicity hres hfin hf₀_ne
      ({p ∈ Z | p 0 = p₀ 0}) (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    have hmult_eq : (resRHat θ).rootMultiplicity (p₀ 0) = P₀.rootMultiplicity (p₀ 0) := by
      have hX2_zero : (Polynomial.X ^ 2 : ℂ[X]).rootMultiplicity (p₀ 0) = 0 :=
        Polynomial.rootMultiplicity_eq_zero fun hroot ↦
          pow_ne_zero 2 hf₀_ne (by simpa using hroot)
      rw [hP₀_eq, Polynomial.rootMultiplicity_mul (hP₀_eq ▸ hres), hX2_zero, zero_add]
    exact hle.trans_eq hmult_eq
  calc ∑ f₀ ∈ F_set, ∑ p ∈ Z with p 0 = f₀, localMult (QPoly θ) (RHatPoly θ) p
      ≤ ∑ f₀ ∈ F_set, P₀.rootMultiplicity f₀ := Finset.sum_le_sum hfiber_le
    _ ≤ P₀.natDegree := Polynomial.sum_rootMultiplicity_le_natDegree P₀ F_set
    _ ≤ 28 := hdeg_P₀

/-- Complex torus multiplicity bound `≤ 28` specialized to `θ ∈ genericParams` for
`(QPoly θ, RHatPoly θ)`. -/
theorem torus_mult_sum_le_28_of_mem_genericParams {θ : ChargeParams ℂ} (hθ : θ ∈ genericParams)
    (Z : Finset (Fin 2 → ℂ))
    (hZ : ∀ p ∈ Z, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧
      MvPolynomial.eval p (QPoly θ) = 0 ∧ MvPolynomial.eval p (RHatPoly θ) = 0) :
    ∑ p ∈ Z, localMult (QPoly θ) (RHatPoly θ) p ≤ 28 :=
  torus_mult_sum_le_28 (resRHat_ne_zero_of_mem_genericParams hθ) (genericity_G1_RHat hθ) Z hZ

/-- Complex torus multiplicity bound `≤ 28` specialized to `θ ∈ genericParams` for
`(QPoly θ, RPoly θ)`. -/
theorem torus_mult_RPoly_sum_le_28_of_mem_genericParams {θ : ChargeParams ℂ}
    (hθ : θ ∈ genericParams) (Z : Finset (Fin 2 → ℂ))
    (hZ : ∀ p ∈ Z, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧
      MvPolynomial.eval p (QPoly θ) = 0 ∧ MvPolynomial.eval p (RPoly θ) = 0) :
    ∑ p ∈ Z, localMult (QPoly θ) (RPoly θ) p ≤ 28 := by
  have hZ' : ∀ p ∈ Z, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧
      MvPolynomial.eval p (QPoly θ) = 0 ∧ MvPolynomial.eval p (RHatPoly θ) = 0 := by
    intro p hp
    rcases hZ p hp with ⟨hp0, hp1, hQ, hR⟩
    refine ⟨hp0, hp1, hQ, ?_⟩
    have hRT1 := congr_arg (MvPolynomial.eval p) (RTildePoly_eq θ)
    have hRT2 := congr_arg (MvPolynomial.eval p) (RTildePoly_eq_mul_RHatPoly θ)
    simp only [map_sub, map_mul, MvPolynomial.eval_X, hQ, hR, mul_zero, sub_self] at hRT1 hRT2
    have hmul0 : p 0 * p 1 * MvPolynomial.eval p (RHatPoly θ) = 0 := hRT2.symm.trans hRT1
    exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero hp0 hp1)
  have heq : ∑ p ∈ Z, localMult (QPoly θ) (RPoly θ) p =
      ∑ p ∈ Z, localMult (QPoly θ) (RHatPoly θ) p :=
    Finset.sum_congr rfl fun p hp ↦ localMult_RPoly_eq_RHatPoly θ (hZ p hp).1 (hZ p hp).2.1
  rw [heq]
  exact torus_mult_sum_le_28_of_mem_genericParams hθ Z hZ'

/-! ### 4. Positive-quadrant contact bound `N₄ ≤ 4` -/

private theorem disjoint_quadrant_of_ne {s₁ s₂ s₁' s₂' : Bool}
    (hne : (s₁, s₂) ≠ (s₁', s₂')) :
    Disjoint (quadrant s₁ s₂) (quadrant s₁' s₂') := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  apply hne
  have h1 : s₁ = s₁' := by
    have ha := hz1.1
    have hb := hz2.1
    cases s₁ <;> cases s₁' <;> simp at ha hb ⊢ <;> linarith
  have h2 : s₂ = s₂' := by
    have ha := hz1.2
    have hb := hz2.2
    cases s₂ <;> cases s₂' <;> simp at ha hb ⊢ <;> linarith
  exact Prod.ext h1 h2

/-- **Positive-Quadrant Contact Bound**:
For every admissible generic real parameter tuple `θ`, every finite set `S_pos` of common zeros of
`QPoly` and `RPoly` in the positive quadrant `quadrant true true` (`ℝ_{>0}^2`) has total local
intersection multiplicity at most `4`. -/
theorem positive_quadrant_contact_mult_le_four {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    (hgen : θ.toComplex ∈ genericParams) (S_pos : Finset (ℝ × ℝ))
    (hS_pos : ∀ z ∈ S_pos, z ∈ quadrant true true ∧
      MvPolynomial.eval (fun i : Fin 2 ↦ ((![z.1, z.2] i : ℝ) : ℂ)) (QPoly θ.toComplex) = 0 ∧
      MvPolynomial.eval (fun i : Fin 2 ↦ ((![z.1, z.2] i : ℝ) : ℂ)) (RPoly θ.toComplex) = 0) :
    ∑ z ∈ S_pos, localMult (QPoly θ.toComplex) (RPoly θ.toComplex)
      (fun i : Fin 2 ↦ ((![z.1, z.2] i : ℝ) : ℂ)) ≤ 4 := by
  classical
  let emb : ℝ × ℝ → (Fin 2 → ℂ) := fun z i ↦ ((![z.1, z.2] i : ℝ) : ℂ)
  have hemb_inj : Function.Injective emb := by
    intro z₁ z₂ h
    have h0 := Complex.ofReal_injective (by simpa [emb] using congr_fun h 0)
    have h1 := Complex.ofReal_injective (by simpa [emb] using congr_fun h 1)
    exact Prod.ext h0 h1
  obtain ⟨S_tf, hS_tf, h4_tf⟩ := four_solutions_in_quadrant_of_genericParams hθ hgen true false
  obtain ⟨S_ft, hS_ft, h4_ft⟩ := four_solutions_in_quadrant_of_genericParams hθ hgen false true
  obtain ⟨S_ff, hS_ff, h4_ff⟩ := four_solutions_in_quadrant_of_genericParams hθ hgen false false
  have hdisj_finset : ∀ {s₁ s₂ s₁' s₂' : Bool} {A B : Finset (ℝ × ℝ)},
      (s₁, s₂) ≠ (s₁', s₂') → (∀ z ∈ A, z ∈ quadrant s₁ s₂) → (∀ z ∈ B, z ∈ quadrant s₁' s₂') →
      Disjoint A B := by
    intro s₁ s₂ s₁' s₂' A B hne hA hB
    rw [Finset.disjoint_left]
    intro z hzA hzB
    exact Set.disjoint_left.mp (disjoint_quadrant_of_ne hne) (hA z hzA) (hB z hzB)
  have hd1 : Disjoint S_pos S_tf :=
    hdisj_finset (by decide) (fun z hz ↦ (hS_pos z hz).1) (fun z hz ↦ (hS_tf z hz).1)
  have hd2 : Disjoint (S_pos ∪ S_tf) S_ft := Finset.disjoint_union_left.mpr
    ⟨hdisj_finset (by decide) (fun z hz ↦ (hS_pos z hz).1) (fun z hz ↦ (hS_ft z hz).1),
     hdisj_finset (by decide) (fun z hz ↦ (hS_tf z hz).1) (fun z hz ↦ (hS_ft z hz).1)⟩
  have hd3 : Disjoint ((S_pos ∪ S_tf) ∪ S_ft) S_ff := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr
      ⟨hdisj_finset (by decide) (fun z hz ↦ (hS_pos z hz).1) (fun z hz ↦ (hS_ff z hz).1),
       hdisj_finset (by decide) (fun z hz ↦ (hS_tf z hz).1) (fun z hz ↦ (hS_ff z hz).1)⟩,
     hdisj_finset (by decide) (fun z hz ↦ (hS_ft z hz).1) (fun z hz ↦ (hS_ff z hz).1)⟩
  let S_real : Finset (ℝ × ℝ) := ((S_pos ∪ S_tf) ∪ S_ft) ∪ S_ff
  let f_mult : (Fin 2 → ℂ) → ℕ := localMult (QPoly θ.toComplex) (RPoly θ.toComplex)
  have hsum_real : ∑ z ∈ S_real, f_mult (emb z) =
      (∑ z ∈ S_pos, f_mult (emb z)) + (∑ z ∈ S_tf, f_mult (emb z)) +
        (∑ z ∈ S_ft, f_mult (emb z)) + (∑ z ∈ S_ff, f_mult (emb z)) := by
    dsimp [S_real]
    rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  let Z_real : Finset (Fin 2 → ℂ) := S_real.image emb
  have hZ_real_sum : ∑ p ∈ Z_real, f_mult p = ∑ z ∈ S_real, f_mult (emb z) :=
    Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h
  have hZ_real_mem : ∀ p ∈ Z_real, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧
      MvPolynomial.eval p (QPoly θ.toComplex) = 0 ∧
      MvPolynomial.eval p (RPoly θ.toComplex) = 0 ∧
      p ∈ Set.range (fun w : Fin 2 → ℝ ↦ Complex.ofReal ∘ w) := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have hzq : (∃ s₁ s₂ : Bool, z ∈ quadrant s₁ s₂) ∧
        MvPolynomial.eval (emb z) (QPoly θ.toComplex) = 0 ∧
        MvPolynomial.eval (emb z) (RPoly θ.toComplex) = 0 := by
      simp only [S_real, Finset.mem_union] at hz
      rcases hz with ((hz | hz) | hz) | hz
      · exact ⟨⟨true, true, (hS_pos z hz).1⟩, (hS_pos z hz).2⟩
      · exact ⟨⟨true, false, (hS_tf z hz).1⟩, (hS_tf z hz).2⟩
      · exact ⟨⟨false, true, (hS_ft z hz).1⟩, (hS_ft z hz).2⟩
      · exact ⟨⟨false, false, (hS_ff z hz).1⟩, (hS_ff z hz).2⟩
    rcases hzq with ⟨⟨s₁, s₂, hzq⟩, hQ, hR⟩
    refine ⟨?_, ?_, hQ, hR, ⟨![z.1, z.2], rfl⟩⟩
    · simpa [emb] using Complex.ofReal_ne_zero.mpr (fst_ne_zero_of_mem_quadrant hzq)
    · simpa [emb] using Complex.ofReal_ne_zero.mpr (snd_ne_zero_of_mem_quadrant hzq)
  obtain ⟨pPlus, pMinus, hp_ne, _, hpP0, hpP1, hpM0, hpM1, hpP_nr, hpM_nr,
      _, _, _, _, _, _, hpP_Q, hpP_R, hpM_Q, hpM_R, hp_ge6⟩ :=
    exists_conjugate_zeros_mult_ge_six hθ
  have hres_ne : resRHat θ.toComplex ≠ 0 := resRHat_ne_zero_of_mem_genericParams hgen
  have hfin_RHat := genericity_G1_RHat hgen
  have hfin_pPlus : FiniteDimensional ℂ
      (localQuotient (QPoly θ.toComplex) (RPoly θ.toComplex) pPlus) := by
    have := finiteDimensional_localQuotient_of_torus hres_ne hfin_RHat hpP0
    exact Module.Finite.equiv
      (localQuotientRPolyEquivRHatPoly θ.toComplex hpP0 hpP1).symm.toLinearEquiv
  have hfin_pMinus : FiniteDimensional ℂ
      (localQuotient (QPoly θ.toComplex) (RPoly θ.toComplex) pMinus) := by
    have := finiteDimensional_localQuotient_of_torus hres_ne hfin_RHat hpM0
    exact Module.Finite.equiv
      (localQuotientRPolyEquivRHatPoly θ.toComplex hpM0 hpM1).symm.toLinearEquiv
  have h6_plus : 6 ≤ f_mult pPlus := hp_ge6 pPlus (by simp) hfin_pPlus
  have h6_minus : 6 ≤ f_mult pMinus := hp_ge6 pMinus (by simp) hfin_pMinus
  have hpM_notMem : pMinus ∉ Z_real := fun hm ↦ hpM_nr (hZ_real_mem pMinus hm).2.2.2.2
  have hpP_notMem : pPlus ∉ insert pMinus Z_real := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hp_ne, fun hm ↦ hpP_nr (hZ_real_mem pPlus hm).2.2.2.2⟩
  let Z_all : Finset (Fin 2 → ℂ) := insert pPlus (insert pMinus Z_real)
  have hZ_all : ∀ p ∈ Z_all, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧
      MvPolynomial.eval p (QPoly θ.toComplex) = 0 ∧
      MvPolynomial.eval p (RPoly θ.toComplex) = 0 := by
    intro p hp
    simp only [Z_all, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp_real
    · exact ⟨hpP0, hpP1, hpP_Q, hpP_R⟩
    · exact ⟨hpM0, hpM1, hpM_Q, hpM_R⟩
    · rcases hZ_real_mem p hp_real with ⟨h0, h1, hQ, hR, _⟩
      exact ⟨h0, h1, hQ, hR⟩
  have hle28 : ∑ p ∈ Z_all, f_mult p ≤ 28 :=
    torus_mult_RPoly_sum_le_28_of_mem_genericParams hgen Z_all hZ_all
  rw [Finset.sum_insert hpP_notMem, Finset.sum_insert hpM_notMem, hZ_real_sum, hsum_real] at hle28
  change 4 ≤ ∑ z ∈ S_tf, f_mult (emb z) at h4_tf
  change 4 ≤ ∑ z ∈ S_ft, f_mult (emb z) at h4_ft
  change 4 ≤ ∑ z ∈ S_ff, f_mult (emb z) at h4_ff
  change ∑ z ∈ S_pos, f_mult (emb z) ≤ 4
  omega

end Papers.arxiv_2607_28785

end
