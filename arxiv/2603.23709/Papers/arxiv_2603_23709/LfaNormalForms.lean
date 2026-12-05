module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Cid, Marcelo Veloso, "On isotropy
   group of locally finite derivations on $\mathbb{K}[X,Y]$", arXiv:2603.23709 (v1),
   https://arxiv.org/abs/2603.23709v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.TameCoordinate
public import Papers.arxiv_2603_23709.Preliminaries
public import Papers.arxiv_2603_23709.ExponentialIsotropy

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Normal-Form Locally Finite Plane Automorphisms and Linear Resonance

Section 4.2 (repaired LFA classification, `Remark \ref{rem:BassMeisters}`, and
`Remark \ref{rem:linear-resonance}`) of Luis Cid & Marcelo Veloso,
*On isotropy group of locally finite derivations on $\mathbb{K}[X,Y]$* (`arXiv:2603.23709v1`),
inside `Papers.arxiv_2603_23709`:

- **Canonical normal-form automorphisms**: `shearAut`, `shiftScaleAut`, `powerShearAut`, and
  `jordanAut`, together with their exponential realizations and Jordan–Chevalley decompositions.
- **Repaired LFA classification (`Remark \ref{rem:BassMeisters}`)**:
  `algEquiv_isLocallyFinite_plane_classification_paper` translates
  `AlgEquiv.isLocallyFinite_plane_classification` into the paper's exponential normal forms
  together with the root-of-unity resonant shear branch `(ζ X_0, ζ^m X_1 + X_0^m g(X_0^d))`.
- **Linear resonance (`Remark \ref{rem:linear-resonance}`)**: `IsNonResonantLinearAut`,
  `scalar_not_isNonResonantLinearAut`, `IsNonResonantScalarAut`, and both resonance examples
  (`rem_linearResonance_diag_example`, `rem_linearResonance_scalar_example`).

## Main declarations

- `Papers.arxiv_2603_23709.shearAut`
- `Papers.arxiv_2603_23709.isUnipotent_shearAut`
- `Papers.arxiv_2603_23709.shiftScaleAut`
- `Papers.arxiv_2603_23709.powerShearAut`
- `Papers.arxiv_2603_23709.jordanAut`
- `Papers.arxiv_2603_23709.algEquiv_isLocallyFinite_plane_classification_paper`
- `Papers.arxiv_2603_23709.IsNonResonantLinearAut`
- `Papers.arxiv_2603_23709.IsNonResonantScalarAut`
- `Papers.arxiv_2603_23709.scalar_not_isNonResonantLinearAut`
- `Papers.arxiv_2603_23709.rem_linearResonance_diag_example`
- `Papers.arxiv_2603_23709.rem_linearResonance_scalar_example`

## Formalization Notes

None (Errata #3 disproofs are in `Papers.arxiv_2603_23709.LfaClassificationErrata`).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2603_23709

open MvPolynomial

/-! ### 1. Canonical normal-form automorphisms and Jordan decompositions -/

section NormalFormAutomorphisms

private lemma algEquiv_C_complex (ρ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (r : ℂ) :
    ρ (C r) = C r := by
  rw [← algebraMap_eq, ρ.commutes, algebraMap_eq]

private lemma algEquiv_ext_generators {K : Type*} [CommSemiring K]
    {φ ψ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K}
    (h0 : φ (X 0) = ψ (X 0)) (h1 : φ (X 1) = ψ (X 1)) :
    φ = ψ := by
  apply AlgEquiv.ext
  intro p
  change φ.toAlgHom p = ψ.toAlgHom p
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) p
  fin_cases i
  · exact h0
  · exact h1

private lemma commute_of_generators
    (S U : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (h0 : S (U (X 0)) = U (S (X 0))) (h1 : S (U (X 1)) = U (S (X 1))) :
    Commute S U :=
  algEquiv_ext_generators h0 h1

/-- Every diagonal automorphism `diagAut μ₁ μ₂` on `ℂ[X_0, X_1]` is semisimple. -/
theorem isSemisimple_diagAut (μ₁ μ₂ : ℂˣ) :
    (MvPolynomial.diagAut μ₁ μ₂).IsSemisimple := by
  refine AlgEquiv.isSemisimple_of_adjoin_eq_top (MvPolynomial.adjoin_range_X (R := ℂ)) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · refine Submodule.mem_iSup_of_mem (μ₁ : ℂ) ?_
    rw [Module.End.mem_eigenspace_iff]
    change MvPolynomial.diagAut μ₁ μ₂ (X 0) = (μ₁ : ℂ) • X 0
    rw [MvPolynomial.diagAut_X_zero, Algebra.smul_def, algebraMap_eq]
  · refine Submodule.mem_iSup_of_mem (μ₂ : ℂ) ?_
    rw [Module.End.mem_eigenspace_iff]
    change MvPolynomial.diagAut μ₁ μ₂ (X 1) = (μ₂ : ℂ) • X 1
    rw [MvPolynomial.diagAut_X_one, Algebra.smul_def, algebraMap_eq]

/-- The identity automorphism `1` on `ℂ[X_0, X_1]` is semisimple. -/
theorem isSemisimple_one_plane :
    (1 : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ).IsSemisimple := by
  have hone : MvPolynomial.diagAut (1 : ℂˣ) (1 : ℂˣ) = 1 :=
    algEquiv_ext_generators (by simp) (by simp)
  rw [← hone]
  exact isSemisimple_diagAut 1 1

private lemma shearAut_rightInv {K : Type*} [CommRing K] (f : K[X]) :
    (MvPolynomial.aeval ![X (0 : Fin 2), X 1 + Polynomial.aeval (R := K) (X 0) f]).comp
        (MvPolynomial.aeval ![X (0 : Fin 2), X 1 - Polynomial.aeval (R := K) (X 0) f]) =
      AlgHom.id K (MvPolynomial (Fin 2) K) := by
  refine MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨by simp, ?_⟩)
  rw [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
    Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, MvPolynomial.aeval_X,
    Matrix.cons_val_one, Matrix.cons_val_zero, ← Polynomial.aeval_algHom_apply,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, add_sub_cancel_right]

private lemma shearAut_leftInv {K : Type*} [CommRing K] (f : K[X]) :
    (MvPolynomial.aeval ![X (0 : Fin 2), X 1 - Polynomial.aeval (R := K) (X 0) f]).comp
        (MvPolynomial.aeval ![X (0 : Fin 2), X 1 + Polynomial.aeval (R := K) (X 0) f]) =
      AlgHom.id K (MvPolynomial (Fin 2) K) := by
  refine MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨by simp, ?_⟩)
  rw [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
    Matrix.cons_val_one, Matrix.cons_val_zero, map_add, MvPolynomial.aeval_X,
    Matrix.cons_val_one, Matrix.cons_val_zero, ← Polynomial.aeval_algHom_apply,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, sub_add_cancel]

/-- The triangular shear automorphism `(X_0, X_1 + f(X_0))` of `K[X_0, X_1]`. -/
noncomputable def shearAut {K : Type*} [CommRing K] (f : K[X]) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X (0 : Fin 2), X 1 + Polynomial.aeval (R := K) (X 0) f])
    (MvPolynomial.aeval ![X (0 : Fin 2), X 1 - Polynomial.aeval (R := K) (X 0) f])
    (shearAut_rightInv f) (shearAut_leftInv f)

@[simp]
theorem shearAut_X_zero {K : Type*} [CommRing K] (f : K[X]) :
    shearAut f (X 0) = X 0 := by
  simp [shearAut]

@[simp]
theorem shearAut_X_one {K : Type*} [CommRing K] (f : K[X]) :
    shearAut f (X 1) = X 1 + Polynomial.aeval (R := K) (X (0 : Fin 2)) f := by
  simp [shearAut]

@[simp]
theorem shearAut_symm {K : Type*} [CommRing K] (f : K[X]) :
    (shearAut f).symm = shearAut (-f) := by
  refine algEquiv_ext_generators ?_ ?_
  · rw [AlgEquiv.symm_apply_eq, shearAut_X_zero, shearAut_X_zero]
  · rw [AlgEquiv.symm_apply_eq, shearAut_X_one, map_add, shearAut_X_one,
      ← AlgEquiv.coe_toAlgHom (shearAut f), ← Polynomial.aeval_algHom_apply,
      AlgEquiv.coe_toAlgHom, shearAut_X_zero, map_neg, add_neg_cancel_right]

/-- Every triangular shear `shearAut f` is unipotent. -/
theorem isUnipotent_shearAut {K : Type*} [Field K] (f : K[X]) :
    (shearAut f).IsUnipotent := by
  let U := shearAut f
  let T : Module.End K (MvPolynomial (Fin 2) K) := U.toLinearMap - LinearMap.id
  let fx : MvPolynomial (Fin 2) K := Polynomial.aeval (R := K) (X (0 : Fin 2)) f
  have hT_aeval : ∀ q : K[X], T (Polynomial.aeval (R := K) (X (0 : Fin 2)) q) = 0 := fun q ↦ by
    change U (Polynomial.aeval (R := K) (X (0 : Fin 2)) q) -
      Polynomial.aeval (R := K) (X (0 : Fin 2)) q = 0
    rw [← AlgEquiv.coe_toAlgHom U, ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom,
      show U (X 0) = X 0 from shearAut_X_zero f, sub_self]
  have hT_mul_aeval : ∀ (q : K[X]) (p : MvPolynomial (Fin 2) K),
      T (Polynomial.aeval (R := K) (X (0 : Fin 2)) q * p) =
        Polynomial.aeval (R := K) (X (0 : Fin 2)) q * T p := fun q p ↦ by
    have hUq : U (Polynomial.aeval (R := K) (X (0 : Fin 2)) q) =
        Polynomial.aeval (R := K) (X (0 : Fin 2)) q := sub_eq_zero.mp (hT_aeval q)
    change U (Polynomial.aeval (R := K) (X (0 : Fin 2)) q * p) -
        Polynomial.aeval (R := K) (X (0 : Fin 2)) q * p =
      Polynomial.aeval (R := K) (X (0 : Fin 2)) q * (U p - p)
    rw [map_mul, hUq, mul_sub]
  have hT_pow_mul_aeval : ∀ (n : ℕ) (q : K[X]) (p : MvPolynomial (Fin 2) K),
      (T ^ n) (Polynomial.aeval (R := K) (X (0 : Fin 2)) q * p) =
        Polynomial.aeval (R := K) (X (0 : Fin 2)) q * (T ^ n) p := fun n q p ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, hT_mul_aeval, ← mul_apply_eq_comp]
  have hpow_X1 : ∀ (k : ℕ) (q : K[X]),
      (T ^ (k + 1)) (Polynomial.aeval (R := K) (X (0 : Fin 2)) q * X 1 ^ k) = 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      cases k with
      | zero =>
        intro q
        simp only [pow_zero, mul_one]
        exact hT_aeval q
      | succ k =>
        intro q
        rw [hT_pow_mul_aeval, pow_succ, mul_apply_eq_comp]
        have hTX : T (X (1 : Fin 2) ^ (k + 1)) =
            ∑ j ∈ Finset.range (k + 1),
              Polynomial.aeval (R := K) (X (0 : Fin 2))
                (Polynomial.C (((k + 1).choose j : K)) * f ^ (k + 1 - j)) * X 1 ^ j := by
          change U (X (1 : Fin 2) ^ (k + 1)) - X (1 : Fin 2) ^ (k + 1) = _
          rw [map_pow, show U (X 1) = X 1 + fx from shearAut_X_one f, add_pow,
            Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
            Nat.cast_one, mul_one, add_sub_cancel_right]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [fx, map_mul, map_pow, map_natCast]
          ring
        rw [hTX, map_sum]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj ↦ ?_)
        have hj_lt : j < k + 1 := Finset.mem_range.mp hj
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ k + 1 by omega)
        rw [hm, add_comm (j + 1), pow_add, mul_apply_eq_comp, ih j hj_lt _, map_zero]
  intro a
  have ha_sum : a = ∑ k ∈ (bivarEquiv K a).support,
      Polynomial.aeval (R := K) (X (0 : Fin 2)) ((bivarEquiv K a).coeff k) * X 1 ^ k := by
    apply (bivarEquiv K).injective
    conv_lhs => rw [(bivarEquiv K a).as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, bivarEquiv_aeval_X_zero, bivarEquiv_X_one]
  let N := (bivarEquiv K a).natDegree + 1
  refine ⟨N, ?_⟩
  rw [ha_sum, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_le : k ≤ (bivarEquiv K a).natDegree :=
    Polynomial.le_natDegree_of_mem_supp _ hk
  have hge : k + 1 ≤ N := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge
  rw [hm, add_comm (k + 1), pow_add, mul_apply_eq_comp, hpow_X1 k _, map_zero]

/-- `shearAut f` coincides with `exp(f(X_0) ∂_1)`. -/
theorem shearAut_eq_exp (f : ℂ[X]) :
    let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      Polynomial.aeval (R := ℂ) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) f •
        MvPolynomial.pderiv (1 : Fin 2)
    ∀ hD : D.IsLocallyFinite, D.exp hD = shearAut f := by
  intro D hD
  have h := exp_shearDeriv f hD
  exact algEquiv_ext_generators (h.1.trans (shearAut_X_zero f).symm)
    (h.2.trans (shearAut_X_one f).symm)

/-- The shift-scaling normal-form automorphism `(X_0 + 1, exp(b) X_1)` of `ℂ[X_0, X_1]`. -/
noncomputable def shiftScaleAut (b : ℂ) :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.diagAut (1 : ℂˣ) (expUnit b) *
    (MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1 * shearAut (1 : ℂ[X]) *
      MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1)

theorem shiftScaleAut_def (b : ℂ) :
    shiftScaleAut b =
      MvPolynomial.diagAut (1 : ℂˣ) (expUnit b) *
        (MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1 * shearAut (1 : ℂ[X]) *
          MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1) := by
  rw [shiftScaleAut]

@[simp]
theorem shiftScaleAut_X_zero (b : ℂ) :
    shiftScaleAut b (X 0) = X 0 + 1 := by
  simp [shiftScaleAut]

@[simp]
theorem shiftScaleAut_X_one (b : ℂ) :
    shiftScaleAut b (X 1) = C (Complex.exp b) * X 1 := by
  simp [shiftScaleAut]

/-- `shiftScaleAut b` coincides with `exp(∂_0 + b X_1 ∂_1)`. -/
theorem shiftScaleAut_eq_exp (b : ℂ) :
    let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      MvPolynomial.pderiv (0 : Fin 2) +
        (C b * X (1 : Fin 2)) • MvPolynomial.pderiv (1 : Fin 2)
    ∀ hD : D.IsLocallyFinite, D.exp hD = shiftScaleAut b := by
  intro D hD
  have h := exp_shiftScaleDeriv b hD
  exact algEquiv_ext_generators (h.1.trans (shiftScaleAut_X_zero b).symm)
    (h.2.trans (shiftScaleAut_X_one b).symm)

private lemma lfParts_of_semisimple_unipotent
    {ψ S U : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ}
    (hmul : S * U = ψ) (hS : S.IsSemisimple) (hU : U.IsUnipotent) (hcomm : Commute S U) :
    ψ.IsLocallyFinite ∧
      ∀ hψ : ψ.IsLocallyFinite,
        ψ.lfSemisimplePart hψ = S ∧ ψ.lfUnipotentPart hψ = U ∧ Commute S U := by
  have hLF : ψ.IsLocallyFinite := by
    rw [← hmul]; exact hS.isLocallyFinite.mul_of_commute hU.isLocallyFinite hcomm
  refine ⟨hLF, fun hψ ↦ ?_⟩
  have hparts :=
    AlgEquiv.eq_lfSemisimplePart_and_lfUnipotentPart_of_isSemisimple hψ hmul hS hU hcomm
  exact ⟨hparts.1.symm, hparts.2.symm, hcomm⟩

/-- Multiplicative Jordan–Chevalley factorization of `shiftScaleAut b`. -/
theorem shiftScaleAut_lfParts (b : ℂ) :
    let S := MvPolynomial.diagAut (1 : ℂˣ) (expUnit b)
    let U := MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1 * shearAut (1 : ℂ[X]) *
      (MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1)⁻¹
    (shiftScaleAut b).IsLocallyFinite ∧
      ∀ hψ : (shiftScaleAut b).IsLocallyFinite,
        (shiftScaleAut b).lfSemisimplePart hψ = S ∧
          (shiftScaleAut b).lfUnipotentPart hψ = U ∧ Commute S U := by
  intro S U
  have hS : S.IsSemisimple := isSemisimple_diagAut 1 (expUnit b)
  have hU : U.IsUnipotent :=
    (AlgEquiv.isUnipotent_conj_iff (shearAut (1 : ℂ[X]))
      (MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1)).mpr (isUnipotent_shearAut 1)
  have hsw : (MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1)⁻¹ = MvPolynomial.swapAut 0 1 :=
    MvPolynomial.swapAut_symm _ _
  have hcomm : Commute S U := by
    have hU0 : U (X 0) = X 0 + 1 := by simp [U, hsw]
    have hU1 : U (X 1) = X 1 := by simp [U, hsw]
    refine commute_of_generators S U ?_ ?_
    · rw [hU0, map_add, map_one, show S (X 0) = X 0 by simp [S], hU0]
    · rw [hU1, show S (X 1) = C (Complex.exp b) * X 1 by simp [S], map_mul, algEquiv_C_complex,
        hU1]
  have hmul : S * U = shiftScaleAut b := by
    dsimp only [S, U]
    rw [shiftScaleAut_def, hsw]
  exact lfParts_of_semisimple_unipotent hmul hS hU hcomm

/-- The power-shear normal-form automorphism `(exp(a) X_0, exp(a m) X_1 + exp(a m) X_0^m)`. -/
noncomputable def powerShearAut (a : ℂ) (m : ℕ) :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.diagAut (expUnit a) (expUnit (a * (m : ℂ))) * shearAut (Polynomial.X ^ m)

theorem powerShearAut_def (a : ℂ) (m : ℕ) :
    powerShearAut a m =
      MvPolynomial.diagAut (expUnit a) (expUnit (a * (m : ℂ))) * shearAut (Polynomial.X ^ m) := by
  rw [powerShearAut]

@[simp]
theorem powerShearAut_X_zero (a : ℂ) (m : ℕ) :
    powerShearAut a m (X 0) = C (Complex.exp a) * X 0 := by
  simp [powerShearAut]

@[simp]
theorem powerShearAut_X_one (a : ℂ) (m : ℕ) :
    powerShearAut a m (X 1) =
      C (Complex.exp (a * (m : ℂ))) * X 1 + C (Complex.exp (a * (m : ℂ))) * X (0 : Fin 2) ^ m := by
  rw [powerShearAut_def, AlgEquiv.mul_apply, shearAut_X_one, Polynomial.aeval_X_pow,
    map_add, map_pow, MvPolynomial.diagAut_X_zero, MvPolynomial.diagAut_X_one,
    coe_expUnit, coe_expUnit, mul_pow, ← C_pow, ← Complex.exp_nat_mul, mul_comm (m : ℂ) a]

/-- `powerShearAut a m` coincides with `exp(a X_0 ∂_0 + (a m X_1 + X_0^m) ∂_1)`. -/
theorem powerShearAut_eq_exp (a : ℂ) (m : ℕ) :
    let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      (C a * X (0 : Fin 2)) • MvPolynomial.pderiv (0 : Fin 2) +
        (C (a * (m : ℂ)) * X (1 : Fin 2) + X (0 : Fin 2) ^ m) •
          MvPolynomial.pderiv (1 : Fin 2)
    ∀ hD : D.IsLocallyFinite, D.exp hD = powerShearAut a m := by
  intro D hD
  have h := exp_powerShearDeriv a m hD
  exact algEquiv_ext_generators (h.1.trans (powerShearAut_X_zero a m).symm)
    (h.2.trans (powerShearAut_X_one a m).symm)

/-- Multiplicative Jordan–Chevalley factorization of `powerShearAut a m`. -/
theorem powerShearAut_lfParts (a : ℂ) (m : ℕ) :
    let S := MvPolynomial.diagAut (expUnit a) (expUnit (a * (m : ℂ)))
    let U := shearAut (Polynomial.X ^ m : ℂ[X])
    (powerShearAut a m).IsLocallyFinite ∧
      ∀ hψ : (powerShearAut a m).IsLocallyFinite,
        (powerShearAut a m).lfSemisimplePart hψ = S ∧
          (powerShearAut a m).lfUnipotentPart hψ = U ∧ Commute S U := by
  intro S U
  have hS : S.IsSemisimple := isSemisimple_diagAut _ _
  have hU : U.IsUnipotent := isUnipotent_shearAut _
  have hcomm : Commute S U := by
    refine commute_of_generators S U ?_ ?_
    · dsimp only [S, U]
      rw [shearAut_X_zero, MvPolynomial.diagAut_X_zero, map_mul, algEquiv_C_complex,
        shearAut_X_zero]
    · dsimp only [S, U]
      rw [shearAut_X_one, Polynomial.aeval_X_pow, map_add, map_pow, MvPolynomial.diagAut_X_zero,
        MvPolynomial.diagAut_X_one, coe_expUnit, coe_expUnit, map_mul, algEquiv_C_complex,
        shearAut_X_one, Polynomial.aeval_X_pow, mul_pow, ← C_pow, ← Complex.exp_nat_mul,
        mul_comm (m : ℂ) a, mul_add]
  have hmul : S * U = powerShearAut a m := (powerShearAut_def a m).symm
  exact lfParts_of_semisimple_unipotent hmul hS hU hcomm

/-- The linear upper Jordan block automorphism `(exp(λ)(X_0 + X_1), exp(λ) X_1)`. -/
noncomputable def jordanAut (lam : ℂ) :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.diagAut (expUnit lam) (expUnit lam) *
    (MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1 * shearAut Polynomial.X *
      MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1)

theorem jordanAut_def (lam : ℂ) :
    jordanAut lam =
      MvPolynomial.diagAut (expUnit lam) (expUnit lam) *
        (MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1 * shearAut Polynomial.X *
          MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1) := by
  rw [jordanAut]

@[simp]
theorem jordanAut_X_zero (lam : ℂ) :
    jordanAut lam (X 0) = C (Complex.exp lam) * (X 0 + X 1) := by
  simp [jordanAut, mul_add]

@[simp]
theorem jordanAut_X_one (lam : ℂ) :
    jordanAut lam (X 1) = C (Complex.exp lam) * X 1 := by
  simp [jordanAut]

/-- `jordanAut lam` coincides with `exp((lam X_0 + X_1) ∂_0 + lam X_1 ∂_1)`. -/
theorem jordanAut_eq_exp (lam : ℂ) (hD : (linearDeriv lam 1 0 lam).IsLocallyFinite) :
    (linearDeriv lam 1 0 lam).exp hD = jordanAut lam := by
  have h := exp_jordanLinearDeriv lam hD
  exact algEquiv_ext_generators (h.1.trans (jordanAut_X_zero lam).symm)
    (h.2.trans (jordanAut_X_one lam).symm)

/-- Multiplicative Jordan–Chevalley factorization of `jordanAut lam`. -/
theorem jordanAut_lfParts (lam : ℂ) :
    let S := MvPolynomial.diagAut (expUnit lam) (expUnit lam)
    let U := MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1 * shearAut Polynomial.X *
      (MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1)⁻¹
    (jordanAut lam).IsLocallyFinite ∧
      ∀ hψ : (jordanAut lam).IsLocallyFinite,
        (jordanAut lam).lfSemisimplePart hψ = S ∧
          (jordanAut lam).lfUnipotentPart hψ = U ∧ Commute S U := by
  intro S U
  have hS : S.IsSemisimple := isSemisimple_diagAut _ _
  have hU : U.IsUnipotent :=
    (AlgEquiv.isUnipotent_conj_iff (shearAut Polynomial.X)
      (MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1)).mpr (isUnipotent_shearAut _)
  have hsw : (MvPolynomial.swapAut (R := ℂ) (0 : Fin 2) 1)⁻¹ = MvPolynomial.swapAut 0 1 :=
    MvPolynomial.swapAut_symm _ _
  have hcomm : Commute S U := by
    have hU0 : U (X 0) = X 0 + X 1 := by simp [U, hsw]
    have hU1 : U (X 1) = X 1 := by simp [U, hsw]
    refine commute_of_generators S U ?_ ?_
    · rw [hU0, map_add, show S (X 0) = C (Complex.exp lam) * X 0 by simp [S],
        show S (X 1) = C (Complex.exp lam) * X 1 by simp [S], map_mul, algEquiv_C_complex,
        hU0, mul_add]
    · rw [hU1, show S (X 1) = C (Complex.exp lam) * X 1 by simp [S], map_mul, algEquiv_C_complex,
        hU1]
  have hmul : S * U = jordanAut lam := by
    dsimp only [S, U]
    rw [jordanAut_def, hsw]
  exact lfParts_of_semisimple_unipotent hmul hS hU hcomm

end NormalFormAutomorphisms

/-! ### 2. Repaired LFA classification (`Remark \ref{rem:BassMeisters}`) -/

section RepairedLfaClassification

/-- **Repaired Section 4.2 LFA classification theorem** (corresponding to
`AlgEquiv.isLocallyFinite_plane_classification` over `ℂ`, `Remark \ref{rem:BassMeisters}`):
every locally finite `ℂ`-algebra automorphism of `ℂ[X_0, X_1]` conjugates to one of:
1. `(X_0, X_1 + f(X_0))` (`shearAut f`),
2. `(X_0 + 1, exp(b) X_1)` (`shiftScaleAut b`),
3. `(exp(a) X_0, exp(a m) X_1 + exp(a m) X_0^m)` (`powerShearAut a m`, `∀ d ≥ 1, exp(d a) ≠ 1`,
   `2 ≤ m`),
4. `(ζ X_0, ζ^m X_1 + X_0^m g(X_0^d))` (root-of-unity resonant shear, `IsPrimitiveRoot ζ d`,
   `1 ≤ d`),
5. `(exp(λ₁) X_0, exp(λ₂) X_1)` (`diagAut (expUnit λ₁) (expUnit λ₂)` with `exp(λ₁) ≠ exp(λ₂)`),
6. `(exp(λ) X_0, exp(λ) X_1)` (`diagAut (expUnit λ) (expUnit λ)`), or
7. `(exp(λ)(X_0 + X_1), exp(λ) X_1)` (`jordanAut lam`). -/
theorem algEquiv_isLocallyFinite_plane_classification_paper
    (ψ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) (hψ : ψ.IsLocallyFinite) :
    ∃ φ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ,
      let ψ' := φ * ψ * φ⁻¹
      (∃ f : ℂ[X], ψ' = shearAut f) ∨
      (∃ b : ℂ, ψ' = shiftScaleAut b) ∨
      (∃ (a : ℂ) (m : ℕ), (∀ d : ℕ, 1 ≤ d → Complex.exp ((d : ℂ) * a) ≠ 1) ∧ 2 ≤ m ∧
        ψ' = powerShearAut a m) ∨
      (∃ (ζ : ℂˣ) (d m : ℕ) (g : ℂ[X]), IsPrimitiveRoot (ζ : ℂ) d ∧ 1 ≤ d ∧
        ψ' (X 0) = C (ζ : ℂ) * X 0 ∧
        ψ' (X 1) = C ((ζ : ℂ) ^ m) * X 1 + X 0 ^ m * Polynomial.aeval (X 0 ^ d) g) ∨
      (∃ lam₁ lam₂ : ℂ, Complex.exp lam₁ ≠ Complex.exp lam₂ ∧
        ψ' = MvPolynomial.diagAut (expUnit lam₁) (expUnit lam₂)) ∨
      (∃ lam : ℂ, ψ' = MvPolynomial.diagAut (expUnit lam) (expUnit lam)) ∨
      (∃ lam : ℂ, ψ' = jordanAut lam) := by
  obtain ⟨φ, h1 | h2 | (h3a | h3b) | (h4d | h4j)⟩ :=
    AlgEquiv.isLocallyFinite_plane_classification ψ hψ
  · rcases h1 with ⟨f, h0, h1⟩
    exact ⟨φ, Or.inl ⟨f, algEquiv_ext_generators (by simpa using h0) (by simpa using h1)⟩⟩
  · rcases h2 with ⟨μ, h0, h1⟩
    let b := Complex.log (μ : ℂ)
    have hb : Complex.exp b = (μ : ℂ) := Complex.exp_log μ.ne_zero
    exact ⟨φ, Or.inr (Or.inl ⟨b,
      algEquiv_ext_generators (by simpa using h0) (by simpa [hb] using h1)⟩)⟩
  · rcases h3a with ⟨β, m, hnr, hm, h0, h1⟩
    let a := Complex.log (β : ℂ)
    have ha : Complex.exp a = (β : ℂ) := Complex.exp_log β.ne_zero
    refine ⟨φ, Or.inr (Or.inr (Or.inl ⟨a, m, ?_, hm, ?_⟩))⟩
    · intro d hd hpow
      apply hnr d hd
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, ← ha, ← Complex.exp_nat_mul]
      exact hpow
    · have ham : Complex.exp (a * (m : ℂ)) = (β : ℂ) ^ m := by
        rw [mul_comm, Complex.exp_nat_mul, ha]
      exact algEquiv_ext_generators (by simpa [ha] using h0) (by simpa [ham] using h1)
  · exact ⟨φ, Or.inr (Or.inr (Or.inr (Or.inl h3b)))⟩
  · rcases h4d with ⟨μ₁, μ₂, h0, h1⟩
    by_cases hμ : μ₁ = μ₂
    · subst hμ
      let lam := Complex.log (μ₁ : ℂ)
      have hu : expUnit lam = μ₁ := Units.ext (Complex.exp_log μ₁.ne_zero)
      exact ⟨φ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lam,
        algEquiv_ext_generators (by simp [hu, h0]) (by simp [hu, h1])⟩)))))⟩
    · let lam₁ := Complex.log (μ₁ : ℂ)
      let lam₂ := Complex.log (μ₂ : ℂ)
      have hlam₁ : Complex.exp lam₁ = (μ₁ : ℂ) := Complex.exp_log μ₁.ne_zero
      have hlam₂ : Complex.exp lam₂ = (μ₂ : ℂ) := Complex.exp_log μ₂.ne_zero
      have hu₁ : expUnit lam₁ = μ₁ := Units.ext hlam₁
      have hu₂ : expUnit lam₂ = μ₂ := Units.ext hlam₂
      refine ⟨φ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lam₁, lam₂, ?_, ?_⟩))))⟩
      · rw [hlam₁, hlam₂]; exact fun heq ↦ hμ (Units.ext heq)
      · exact algEquiv_ext_generators (by simp [hu₁, h0]) (by simp [hu₂, h1])
  · rcases h4j with ⟨μ, h0, h1⟩
    let lam := Complex.log (μ : ℂ)
    have hlam : Complex.exp lam = (μ : ℂ) := Complex.exp_log μ.ne_zero
    exact ⟨φ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lam,
      algEquiv_ext_generators (by simp [hlam, h0]) (by simp [hlam, h1])⟩)))))⟩

end RepairedLfaClassification

/-! ### 3. Linear non-resonance and examples (`Remark \ref{rem:linear-resonance}`) -/

section LinearResonance

/-- Non-resonance condition on eigenvalues `μ₁, μ₂ ∈ ℂˣ` (`Remark \ref{rem:linear-resonance}`):
`μ₁^k μ₂^l = μ_i` implies `(k, l) = e_i` for `i = 1, 2`. -/
def IsNonResonantLinearAut (μ₁ μ₂ : ℂˣ) : Prop :=
  ∀ k l : ℕ,
    ((μ₁ : ℂ) ^ k * (μ₂ : ℂ) ^ l = (μ₁ : ℂ) → k = 1 ∧ l = 0) ∧
    ((μ₁ : ℂ) ^ k * (μ₂ : ℂ) ^ l = (μ₂ : ℂ) → k = 0 ∧ l = 1)

@[simp]
theorem isNonResonantLinearAut_iff (μ₁ μ₂ : ℂˣ) :
    IsNonResonantLinearAut μ₁ μ₂ ↔
      ∀ k l : ℕ,
        ((μ₁ : ℂ) ^ k * (μ₂ : ℂ) ^ l = (μ₁ : ℂ) → k = 1 ∧ l = 0) ∧
        ((μ₁ : ℂ) ^ k * (μ₂ : ℂ) ^ l = (μ₂ : ℂ) → k = 0 ∧ l = 1) :=
  Iff.rfl

/-- Under the literal condition `Remark \ref{rem:linear-resonance}`, no scalar linear
automorphism `(μ X_0, μ X_1)` (`μ₁ = μ₂ = μ`) is non-resonant. -/
theorem scalar_not_isNonResonantLinearAut (μ : ℂˣ) :
    ¬ IsNonResonantLinearAut μ μ := by
  intro h
  exact zero_ne_one ((h 0 1).1 (by simp)).1

/-- True non-resonance condition for scalar / Jordan-block linear automorphisms `(μ X_0, μ X_1)`
and `(μ(X_0 + X_1), μ X_1)`: `μ` is not a root of unity (`∀ d ≥ 1, μ^d ≠ 1`). -/
def IsNonResonantScalarAut (μ : ℂˣ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → (μ : ℂ) ^ d ≠ 1

@[simp]
theorem isNonResonantScalarAut_iff (μ : ℂˣ) :
    IsNonResonantScalarAut μ ↔ ∀ d : ℕ, 1 ≤ d → (μ : ℂ) ^ d ≠ 1 :=
  Iff.rfl

/-- **First resonance example (`Remark \ref{rem:linear-resonance}`, L785)**: for `k ≥ 2`, the
nonlinear shear `(X_0, X_1 + X_0^k)` commutes with `(λ X_0, λ^k X_1)`. -/
theorem rem_linearResonance_diag_example (lam : ℂˣ) (k : ℕ) :
    shearAut (Polynomial.X ^ k) ∈ (MvPolynomial.diagAut lam (lam ^ k)).isotropySubgroup ∧
      (∀ (a b c d : ℂ), 2 ≤ k →
        ¬ (shearAut (Polynomial.X ^ k) (X 0) = C a * X 0 + C b * X 1 ∧
           shearAut (Polynomial.X ^ k) (X 1) = C c * X 0 + C d * X 1)) := by
  refine ⟨?_, ?_⟩
  · rw [AlgEquiv.mem_isotropySubgroup_iff]
    refine algEquiv_ext_generators ?_ ?_
    · change shearAut (Polynomial.X ^ k) (MvPolynomial.diagAut lam (lam ^ k) (X 0)) =
        MvPolynomial.diagAut lam (lam ^ k) (shearAut (Polynomial.X ^ k) (X 0))
      rw [MvPolynomial.diagAut_X_zero, shearAut_X_zero, map_mul, algEquiv_C_complex,
        shearAut_X_zero, MvPolynomial.diagAut_X_zero]
    · change shearAut (Polynomial.X ^ k) (MvPolynomial.diagAut lam (lam ^ k) (X 1)) =
        MvPolynomial.diagAut lam (lam ^ k) (shearAut (Polynomial.X ^ k) (X 1))
      rw [MvPolynomial.diagAut_X_one, Units.val_pow_eq_pow_val, map_mul, algEquiv_C_complex,
        shearAut_X_one, Polynomial.aeval_X_pow, map_add, MvPolynomial.diagAut_X_one,
        map_pow (MvPolynomial.diagAut lam (lam ^ k)), MvPolynomial.diagAut_X_zero,
        Units.val_pow_eq_pow_val, mul_pow, ← C_pow]
      ring
  · rintro a b c d hk ⟨-, h1⟩
    simp only [shearAut_X_one, Polynomial.aeval_X_pow] at h1
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single 0 k)) h1
    have hk0 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 k := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this; omega
    have hk1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 k := fun h ↦ by
      have := DFunLike.congr_fun h 1; simp at this
    have hxk : (X (0 : Fin 2) ^ k : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 0 k) 1 := by
      rw [X_pow_eq_monomial]
    simp [AddMonoidAlgebra.coeff_add, coeff_C_mul, coeff_X, hk0, hk1, hxk, coeff_monomial] at hc

/-- **Second resonance example (`Remark \ref{rem:linear-resonance}`, L786)**: if `λ` is a `d`-th
root of unity (`1 ≤ d`, `λ^d = 1`), the nonlinear automorphism `(X_0, X_1 + X_0^(d + 1))` commutes
with `λ · Id`. -/
theorem rem_linearResonance_scalar_example {lam : ℂˣ} {d : ℕ} (hd : 1 ≤ d)
    (hpow : (lam : ℂ) ^ d = 1) :
    shearAut (Polynomial.X ^ (d + 1)) ∈ (MvPolynomial.diagAut lam lam).isotropySubgroup ∧
      ∀ (a b c e : ℂ),
        ¬ (shearAut (Polynomial.X ^ (d + 1)) (X 0) = C a * X 0 + C b * X 1 ∧
           shearAut (Polynomial.X ^ (d + 1)) (X 1) = C c * X 0 + C e * X 1) := by
  refine ⟨?_, ?_⟩
  · rw [AlgEquiv.mem_isotropySubgroup_iff]
    refine algEquiv_ext_generators ?_ ?_
    · change shearAut (Polynomial.X ^ (d + 1)) (MvPolynomial.diagAut lam lam (X 0)) =
        MvPolynomial.diagAut lam lam (shearAut (Polynomial.X ^ (d + 1)) (X 0))
      rw [MvPolynomial.diagAut_X_zero, shearAut_X_zero, map_mul, algEquiv_C_complex,
        shearAut_X_zero, MvPolynomial.diagAut_X_zero]
    · change shearAut (Polynomial.X ^ (d + 1)) (MvPolynomial.diagAut lam lam (X 1)) =
        MvPolynomial.diagAut lam lam (shearAut (Polynomial.X ^ (d + 1)) (X 1))
      rw [MvPolynomial.diagAut_X_one, map_mul, algEquiv_C_complex, shearAut_X_one,
        Polynomial.aeval_X_pow, map_add, MvPolynomial.diagAut_X_one,
        map_pow (MvPolynomial.diagAut lam lam), MvPolynomial.diagAut_X_zero, mul_pow, ← C_pow,
        show (lam : ℂ) ^ (d + 1) = (lam : ℂ) ^ d * (lam : ℂ) from pow_succ _ d, hpow,
        one_mul, mul_add]
  · intro a b c e hlin
    exact (rem_linearResonance_diag_example lam (d + 1)).2 a b c e (by omega) hlin

end LinearResonance

end Papers.arxiv_2603_23709
