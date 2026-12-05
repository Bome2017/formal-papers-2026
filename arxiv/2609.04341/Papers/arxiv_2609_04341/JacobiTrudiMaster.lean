module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Áron Juhász, Mihály Weiner,
   "Schatten norms and determinants of linear combinations of matrix tensor powers via virtual
   representations", arXiv:2609.04341, https://arxiv.org/abs/2609.04341. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04341.UnitaryDecomp
public import Papers.arxiv_2609_04341.VirtualFunctionals
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import PaperLib.LinearAlgebra.SymmetricPower.Grading
import PaperLib.RepresentationTheory.ClassicalGroups.PieriCauchy.Pieri
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RepresentationTheory.Character
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Pi
import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.RepresentationTheory.ClassicalGroups.Diagonal
import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
import TauCeti.RepresentationTheory.ClassicalGroups.ExtremeShape
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Character
import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi

/-!
# Jacobi–Trudi master reduction and low-dimensional formulas (`d = 2, 3`)

Formalizes Sections 4 and 5 of `arXiv:2609.04341`: determinant twists, the Jacobi–Trudi virtual
identity in `polyRepK0 d`, the master Schatten-norm formula (`thm:master-formula`), the
determinant and cross-multiplied/quotient formulas (`cor:det-master`), and the explicit `d = 2, 3`
specializations together with the Pieri orthogonal-summand decomposition.

## Main declarations

* `detTwistExp`, `reducedDiagram`, `diagramSchurPoly_eq_prod_X_pow_mul_reducedDiagram`,
  `nonempty_equiv_weylRepOfShape_detPower_tprod`, `Phi_p_weylRepOfShape_eq_detTwist`,
  `exists_linearEquiv_weylModuleAction_eq_det_pow_smul`, `Delta_weylRepOfShape_eq_detTwist`,
  `charpolyDelta_weylRepOfShape_eq_detTwist`.
* `weylPolyRep`, `weylClass`, `detPowerPolyRep`, `detPowerClass`, `symPowerPolyRep`,
  `symPowerClass`, `finProdPolyRep`, `jacobiTrudiExp`, `jacobiTrudiMatrix`,
  `jacobiTrudiTermPolyRep`, `weylClass_eq_det_jacobiTrudiMatrix`,
  `weylClass_eq_sum_jacobiTrudiPerm`: Jacobi–Trudi identities in `polyRepK0 d`.
* `BPolyRep`, `finrank_BPolyRep`, `Phi_p_weylRepOfShape_eq_sum_BPolyRep`, `Delta_weyl_cross`,
  `Delta_weyl_quotient`, `schattenRpow_linCombTensorPower_eq_masterFormula`,
  `det_linCombTensorPower_eq_prod_Delta`, `schattenRpow_linCombTensorPower_eq_masterFormula_fixed`,
  `charpolyDelta_weyl_cross`, `charpolyDelta_weyl_div`.
* `nonempty_equiv_weylRepOfShape_fin_two`, `exists_linearEquiv_weylModuleAction_fin_two`,
  `schattenRpow_linCombTensorPower_fin_two`, `det_linCombTensorPower_fin_two`, `TwoRowSpace`,
  `twoRowRep`, `twoRowPolyRep`, `nonempty_equiv_twoRowPolyRep`,
  `weylClass_fin_three_eq_virtual_diff`, `Phi_p_weyl_fin_three_eq_sub`,
  `schattenRpow_linCombTensorPower_fin_three`, `nonempty_iso_twoRowPolyRep_fin_three_of_pieri`,
  `nonempty_iso_twoRowPolyRep_activePartition_fin_three_of_pieri`,
  `exists_unitaryEquiv_twoRowConcrete_fin_three_of_pieri`,
  `exists_cores_and_unitaryEquiv_twoRowConcrete_fin_three_of_pieri`.

## Source correspondence

Corresponds to `final_version.tex`, Sections 4–5 (`L477–668`):
* `\label{eq:det-twist}`: `diagramSchurPoly_eq_prod_X_pow_mul_reducedDiagram`,
  `nonempty_equiv_weylRepOfShape_detPower_tprod`,
  `exists_linearEquiv_weylModuleAction_eq_det_pow_smul`.
* `\label{eq:JT}`, `\label{eq:JT-expanded}`: `weylClass_eq_det_jacobiTrudiMatrix`,
  `weylClass_eq_sum_jacobiTrudiPerm`.
* `\label{eq:B-def}`: `BPolyRep`; `\label{thm:master-formula}`, `\label{eq:master-formula}`:
  `schattenRpow_linCombTensorPower_eq_masterFormula`,
  `schattenRpow_linCombTensorPower_eq_masterFormula_fixed`.
* `\label{cor:det-master}`, `\label{eq:schur-det-cross}`:
  `det_linCombTensorPower_eq_prod_Delta`, `Delta_weyl_cross`, `Delta_weyl_quotient`,
  `charpolyDelta_weyl_cross`, `charpolyDelta_weyl_div`.
* `\label{eq:d2}`: `nonempty_equiv_weylRepOfShape_fin_two`, `det_linCombTensorPower_fin_two`,
  `exists_linearEquiv_weylModuleAction_fin_two`, `schattenRpow_linCombTensorPower_fin_two`.
* `\label{eq:d3-virtual}`, `\label{eq:d3-functional}`: `weylClass_fin_three_eq_virtual_diff`,
  `Phi_p_weyl_fin_three_eq_sub`, `schattenRpow_linCombTensorPower_fin_three`.
* Pieri orthogonal-summand remark (`L663–667`): `nonempty_iso_twoRowPolyRep_fin_three_of_pieri`,
  `nonempty_iso_twoRowPolyRep_activePartition_fin_three_of_pieri`,
  `exists_unitaryEquiv_twoRowConcrete_fin_three_of_pieri`,
  `exists_cores_and_unitaryEquiv_twoRowConcrete_fin_three_of_pieri`.

## Formalization Notes

None.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ZeroObject Module
open scoped ComplexOrder DirectSum InnerProductSpace Matrix TensorProduct
open scoped Papers.arxiv_2609_04341

namespace Papers.arxiv_2609_04341

section DeterminantTwist

private noncomputable def repEquivTprod {d : ℕ} {V₁ V₂ W₁ W₂ : Type*} [AddCommGroup V₁]
    [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] {ρ₁ : Representation ℂ (GL (Fin d) ℂ) V₁}
    {ρ₂ : Representation ℂ (GL (Fin d) ℂ) V₂} {σ₁ : Representation ℂ (GL (Fin d) ℂ) W₁}
    {σ₂ : Representation ℂ (GL (Fin d) ℂ) W₂} (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) :
    (ρ₁.tprod ρ₂).Equiv (σ₁.tprod σ₂) :=
  Representation.Equiv.mk (TensorProduct.congr e₁.toLinearEquiv e₂.toLinearEquiv) fun g ↦
    TensorProduct.ext' fun v₁ v₂ ↦ by
      have h1 := LinearMap.congr_fun (e₁.isIntertwining' g) v₁
      have h2 := LinearMap.congr_fun (e₂.isIntertwining' g) v₂
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.tprod_apply,
        TensorProduct.map_tmul, TensorProduct.congr_tmul,
        Representation.Equiv.coe_toLinearMap] at h1 h2 ⊢; exact congrArg₂ (· ⊗ₜ[ℂ] ·) h1 h2
private noncomputable def repEquivOfEq {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ σ : Representation ℂ (GL (Fin d) ℂ) V} (h : ρ = σ) : ρ.Equiv σ :=
  Representation.Equiv.mk (.refl ℂ V) fun _ ↦ by subst h; rfl
/-- Determinant twist exponent `m = λ_d` for a `d`-row partition (`0` when `d = 0`). -/
def detTwistExp (d : ℕ) (μ : YoungDiagram) : ℕ := if d = 0 then 0 else μ.rowLen (d - 1)
/-- Definitional expansion of `detTwistExp`. -/
theorem detTwistExp_def (d : ℕ) (μ : YoungDiagram) :
    detTwistExp d μ = if d = 0 then 0 else μ.rowLen (d - 1) := (rfl)
/-- For `d = 0`, `detTwistExp 0 μ = 0`. -/
@[simp] theorem detTwistExp_zero (μ : YoungDiagram) : detTwistExp 0 μ = 0 := ite_eq_left rfl
/-- For `d + 1`, `detTwistExp (d + 1) μ = μ.rowLen d`. -/
@[simp] theorem detTwistExp_succ (d : ℕ) (μ : YoungDiagram) :
    detTwistExp (d + 1) μ = μ.rowLen d := by simp [detTwistExp]
/-- Determinant-shifted reduced Young diagram `μ = λ - λ_d (1, …, 1)`. -/
def reducedDiagram (d : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  (TauCeti.weightOfShape d μ).detShiftShape
/-- Definitional expansion of `reducedDiagram`. -/
theorem reducedDiagram_def (d : ℕ) (μ : YoungDiagram) :
    reducedDiagram d μ = (TauCeti.weightOfShape d μ).detShiftShape := (rfl)
/-- The reduced Young diagram has at most `d - 1` rows (`r = ℓ(μ) ≤ d - 1`). -/
theorem reducedDiagram_colLen_le (d : ℕ) (μ : YoungDiagram) :
    (reducedDiagram d μ).colLen 0 ≤ d - 1 :=
  TauCeti.DominantWeight.colLen_zero_detShiftShape_le_pred (TauCeti.weightOfShape d μ)
/-- In particular, `(reducedDiagram d μ).colLen 0 ≤ d`. -/
theorem reducedDiagram_colLen_le_dim (d : ℕ) (μ : YoungDiagram) :
    (reducedDiagram d μ).colLen 0 ≤ d := (reducedDiagram_colLen_le d μ).trans (Nat.sub_le d 1)
/-- Row lengths of `reducedDiagram d μ` satisfy `μ_i + λ_d = λ_i` for `i : Fin d`. -/
theorem rowLen_reducedDiagram_add {d : ℕ} (μ : YoungDiagram) (i : Fin d) :
    (reducedDiagram d μ).rowLen i + detTwistExp d μ = μ.rowLen i := by
  have hdet : (detTwistExp d μ : ℤ) = (TauCeti.weightOfShape d μ).detShift := by
    cases d <;> simp [TauCeti.DominantWeight.detShift_eq_zero_of_isEmpty,
      TauCeti.DominantWeight.detShift_succ, TauCeti.weightOfShape_apply]
  have h := TauCeti.DominantWeight.natCast_rowLen_detShiftShape_add_detShift
    (TauCeti.weightOfShape d μ) i
  rw [← reducedDiagram_def, ← hdet, TauCeti.weightOfShape_apply] at h; exact Int.ofNat.inj h
/-- Row lengths of `reducedDiagram d μ` are `μ.rowLen i - detTwistExp d μ` for `i < d`. -/
theorem rowLen_reducedDiagram {d : ℕ} (μ : YoungDiagram) {i : ℕ} (hi : i < d) :
    (reducedDiagram d μ).rowLen i = μ.rowLen i - detTwistExp d μ := by
  have := rowLen_reducedDiagram_add μ ⟨i, hi⟩; dsimp only [Fin.val_mk] at this; omega
/-- Card of `reducedDiagram d μ` plus `d * detTwistExp d μ` equals `μ.card`. -/
theorem card_reducedDiagram_add {d : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ d) :
    (reducedDiagram d μ).card + d * detTwistExp d μ = μ.card := by
  rw [YoungDiagram.card_eq_sum_range_rowLen _ hμ,
    YoungDiagram.card_eq_sum_range_rowLen _ (reducedDiagram_colLen_le_dim d μ),
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, show d * detTwistExp d μ =
      ∑ _ : Fin d, detTwistExp d μ by simp [smul_eq_mul], ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ rowLen_reducedDiagram_add μ i
/-- Schur-polynomial determinant twist over any commutative semiring `R`. -/
theorem diagramSchurPoly_eq_prod_X_pow_mul_reducedDiagram {d : ℕ} (R : Type*) [CommSemiring R]
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ d) :
    TauCeti.diagramSchurPoly d R μ =
      (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) R)) ^ detTwistExp d μ *
        TauCeti.diagramSchurPoly d R (reducedDiagram d μ) := by
  have hz : TauCeti.diagramSchurPoly d ℤ μ =
      (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℤ)) ^ detTwistExp d μ *
        TauCeti.diagramSchurPoly d ℤ (reducedDiagram d μ) := by
    refine mul_right_cancel₀ (TauCeti.alternant_ne_zero_of_injective
      (TauCeti.injective_staircase d)) ?_
    have hbeta : (fun j : Fin d ↦ μ.betaNumber d j) =
        fun j : Fin d ↦ (reducedDiagram d μ).betaNumber d j + detTwistExp d μ := funext fun j ↦ by
      rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def, ← rowLen_reducedDiagram_add]
      ring
    rw [TauCeti.diagramSchurPoly_mul_alternant (R := ℤ) d μ hμ, hbeta,
      TauCeti.alternant_add_const _ (detTwistExp d μ), mul_assoc,
      TauCeti.diagramSchurPoly_mul_alternant (R := ℤ) d _ (reducedDiagram_colLen_le_dim d μ)]
  have hnat : TauCeti.diagramSchurPoly d ℕ μ =
      (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℕ)) ^ detTwistExp d μ *
        TauCeti.diagramSchurPoly d ℕ (reducedDiagram d μ) :=
    MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective <| by
      simpa only [TauCeti.map_diagramSchurPoly, map_mul, map_pow, map_prod, MvPolynomial.map_X]
        using hz
  simpa only [TauCeti.map_diagramSchurPoly, map_mul, map_pow, map_prod, MvPolynomial.map_X] using
    congrArg (MvPolynomial.map (Nat.castRingHom R)) hnat
/-- Determinant twist at the level of `GL(d, ℂ)` representations (`eq:det-twist`). -/
theorem nonempty_equiv_weylRepOfShape_detPower_tprod {d : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ d) :
    Nonempty (Representation.Equiv (TauCeti.weylRepOfShape ℂ d μ)
      ((TauCeti.detPowerRep ℂ d (detTwistExp d μ : ℤ)).tprod
        (TauCeti.weylRepOfShape ℂ d (reducedDiagram d μ)))) := by
  have := (TauCeti.isPolynomialRep_weylRepOfShape d (reducedDiagram d μ)).finite
  refine TauCeti.IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (TauCeti.isPolynomialRep_weylRepOfShape d μ).isRationalRep
    ((TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d) (Int.natCast_nonneg
      (detTwistExp d μ))).tprod (TauCeti.isPolynomialRep_weylRepOfShape d _)).isRationalRep
    fun t ↦ by
      rw [Representation.char_tensor, Pi.mul_apply,
        TauCeti.char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly,
        TauCeti.char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly, TauCeti.char_detPowerRep,
        TauCeti.det_diagGL, diagramSchurPoly_eq_prod_X_pow_mul_reducedDiagram ℂ hμ, map_mul,
        map_pow, map_prod]; simp
private theorem lid_conj_detPower_tprod {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) (m : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) :
    (TensorProduct.lid ℂ V).conj (∑ i : Fin s, t i • polyExtension
        ((TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d)
          (Int.natCast_nonneg m)).tprod hρ) (A i)) =
      ∑ i : Fin s, (t i * (A i).det ^ m) • polyExtension hρ (A i) := by
  let hσdet := TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d) (Int.natCast_nonneg m)
  ext v; simp [LinearEquiv.conj_apply, polyExtension_tprod hσdet hρ, smul_smul]
private theorem exists_linearEquiv_conj_detPower_tprod {d m : ℕ} {V W : Type*} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GL (Fin d) ℂ) V}
    {σ : Representation ℂ (GL (Fin d) ℂ) W} (hρ : TauCeti.IsPolynomialRep ρ)
    (hσ : TauCeti.IsPolynomialRep σ)
    (he₀ : Nonempty (ρ.Equiv ((TauCeti.detPowerRep ℂ d (m : ℤ)).tprod σ))) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ A : Matrix (Fin d) (Fin d) ℂ,
      e.conj (polyExtension hρ A) = A.det ^ m • polyExtension hσ A := by
  obtain ⟨e₀⟩ := he₀
  let hσdet := TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d) (Int.natCast_nonneg m)
  refine ⟨e₀.toLinearEquiv.trans (TensorProduct.lid ℂ W), fun A ↦ ?_⟩
  have hinter := polyExtension_intertwines hρ (hσdet.tprod hσ) (e₀.toLinearEquiv : V →ₗ[ℂ] _)
    (fun U ↦ LinearMap.ext fun x ↦ by
      simpa using LinearMap.congr_fun (e₀.isIntertwining' (Unitary.toUnits U)) x) A
  have heq : e₀.toLinearEquiv.conj (polyExtension hρ A) = polyExtension (hσdet.tprod hσ) A :=
    LinearMap.ext fun v ↦ by
      have hv := LinearMap.congr_fun hinter (e₀.toLinearEquiv.symm v)
      change e₀.toLinearEquiv (polyExtension hρ A (e₀.toLinearEquiv.symm v)) =
        polyExtension (hσdet.tprod hσ) A (e₀.toLinearEquiv (e₀.toLinearEquiv.symm v)) at hv
      rw [e₀.toLinearEquiv.apply_symm_apply] at hv; exact hv
  rw [show (e₀.toLinearEquiv.trans (TensorProduct.lid ℂ W)).conj (polyExtension hρ A) =
      (TensorProduct.lid ℂ W).conj (e₀.toLinearEquiv.conj (polyExtension hρ A)) from rfl, heq]
  simpa only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    one_smul, one_mul] using lid_conj_detPower_tprod (fun _ : Fin 1 ↦ A) (fun _ ↦ 1) m hσ
/-- Intertwiner version of `eq:det-twist` valid for ALL complex matrices `A ∈ M_d(ℂ)`. -/
theorem exists_linearEquiv_weylModuleAction_eq_det_pow_smul {d : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ d) :
    ∃ e : (TauCeti.weylModuleOfShape ℂ d μ).toSubmodule ≃ₗ[ℂ]
        (TauCeti.weylModuleOfShape ℂ d (reducedDiagram d μ)).toSubmodule,
      ∀ A : Matrix (Fin d) (Fin d) ℂ, e.conj (weylModuleAction μ A) =
        A.det ^ detTwistExp d μ • weylModuleAction (reducedDiagram d μ) A := by
  simpa only [polyExtension_weylRepOfShape] using exists_linearEquiv_conj_detPower_tprod
    (TauCeti.isPolynomialRep_weylRepOfShape d μ) (TauCeti.isPolynomialRep_weylRepOfShape d _)
    (nonempty_equiv_weylRepOfShape_detPower_tprod hμ)
private theorem Phi_p_detPower_tprod {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) (p : ℝ) (m : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) :
    Phi_p A t p ((TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d)
        (Int.natCast_nonneg m)).tprod hρ) =
      Phi_p A (fun i ↦ t i * (A i).det ^ m) p hρ := by
  let hσdet := TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d) (Int.natCast_nonneg m)
  obtain ⟨c, hc⟩ := exists_isUnitaryCore hρ; let lid := TensorProduct.lid ℂ V
  let c' : InnerProductSpace.Core ℂ (ℂ ⊗[ℂ] V) :=
    { inner := fun x y ↦ c.inner (lid x) (lid y),
      conj_inner_symm := fun _ _ ↦ c.conj_inner_symm _ _,
      re_inner_nonneg := fun _ ↦ c.re_inner_nonneg _,
      definite := fun _ hx ↦ lid.injective (c.definite _ hx),
      add_left := fun _ _ _ ↦ by rw [map_add, c.add_left],
      smul_left := fun _ _ _ ↦ by rw [map_smul, c.smul_left] }
  have hc' : IsUnitaryCore ((TauCeti.detPowerRep ℂ d (m : ℤ)).tprod ρ) c' :=
    (isUnitaryCore_iff _ _).mpr fun U x y ↦ by
      let u : ℂ := ((Matrix.GeneralLinearGroup.det (Unitary.toUnits U) : ℂˣ) : ℂ)
      have hlid (z) : lid (((TauCeti.detPowerRep ℂ d (m : ℤ)).tprod ρ) (Unitary.toUnits U) z) =
          u ^ m • ρ (Unitary.toUnits U) (lid z) := by
        induction z using TensorProduct.inductionOn with
        | tmul _ _ => simp [lid, u, Representation.tprod_apply, TauCeti.detPowerRep_apply,
            zpow_natCast, smul_smul]
        | add _ _ h1 h2 => simp only [map_add, h1, h2, smul_add]
      have hζ : star (u ^ m) * u ^ m = 1 := by
        have hdet : star u * u = 1 := by
          simpa [u, Matrix.GeneralLinearGroup.val_det_apply, Matrix.star_eq_conjTranspose,
            ← Matrix.det_conjTranspose, ← Matrix.det_mul] using
            congrArg Matrix.det (Unitary.coe_star_mul_self U)
        simp only [star_pow, ← mul_pow, hdet, one_pow]
      have hsr := (c.conj_inner_symm (ρ (Unitary.toUnits U) (lid x))
        (u ^ m • ρ (Unitary.toUnits U) (lid y))).symm
      rw [c.smul_left, map_mul, Complex.conj_conj, c.conj_inner_symm] at hsr
      change c.inner (lid _) (lid _) = c.inner (lid x) (lid y)
      rw [hlid x, hlid y, c.smul_left, hsr,
        show starRingEnd ℂ (u ^ m) = star (u ^ m) from rfl, ← mul_assoc, hζ, one_mul]
      exact (isUnitaryCore_iff ρ c).mp hc U (lid x) (lid y)
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  have := hρ.finite; have := (hσdet.tprod hρ).finite
  have hconj := lid_conj_detPower_tprod A t m hρ
  simp only [LinearEquiv.conj_apply, LinearMap.comp_assoc] at hconj
  rw [Phi_p_eq_schattenRpowWithCore A t p (hσdet.tprod hρ) c' hc',
    Phi_p_eq_schattenRpowWithCore A (fun i ↦ t i * (A i).det ^ m) p hρ c hc,
    schattenRpowWithCore_eq_opSchattenRpow p c' lid (fun _ _ ↦ rfl),
    schattenRpowWithCore_eq_opSchattenRpow p c (.refl ℂ V) (fun _ _ ↦ rfl)]
  simp only [LinearEquiv.refl_toLinearMap, LinearEquiv.refl_symm, LinearMap.id_comp,
    LinearMap.comp_id]
  dsimp only [lid]; rw [hconj]
private theorem Delta_detPower_tprod {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) (m : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) :
    Delta A t ((TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d)
        (Int.natCast_nonneg m)).tprod hρ) = Delta A (fun i ↦ t i * (A i).det ^ m) hρ := by
  rw [Delta_def, Delta_def, ← lid_conj_detPower_tprod A t m hρ, LinearEquiv.conj_apply,
    LinearMap.comp_assoc, LinearMap.det_conj]
private theorem charpolyDelta_detPower_tprod {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) (m : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) :
    charpolyDelta A t ((TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d)
        (Int.natCast_nonneg m)).tprod hρ) = charpolyDelta A (fun i ↦ t i * (A i).det ^ m) hρ := by
  have := hρ.finite; rw [charpolyDelta_def, charpolyDelta_def, ← lid_conj_detPower_tprod A t m hρ,
    (TensorProduct.lid ℂ V).charpoly_conj]
/-- Determinant twist for the additive functional `Phi_p`. -/
theorem Phi_p_weylRepOfShape_eq_detTwist {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) (p : ℝ) {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ d) :
    Phi_p A t p (TauCeti.isPolynomialRep_weylRepOfShape d μ) =
      Phi_p A (fun i ↦ t i * (A i).det ^ detTwistExp d μ) p
        (TauCeti.isPolynomialRep_weylRepOfShape d (reducedDiagram d μ)) := by
  obtain ⟨e⟩ := nonempty_equiv_weylRepOfShape_detPower_tprod hμ
  rw [Phi_p_eq_of_equiv A t p _ _ e]; exact Phi_p_detPower_tprod A t p _ _
/-- Determinant twist for the multiplicative determinant functional `Delta`. -/
theorem Delta_weylRepOfShape_eq_detTwist {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ d) :
    Delta A t (TauCeti.isPolynomialRep_weylRepOfShape d μ) =
      Delta A (fun i ↦ t i * (A i).det ^ detTwistExp d μ)
        (TauCeti.isPolynomialRep_weylRepOfShape d (reducedDiagram d μ)) := by
  obtain ⟨e⟩ := nonempty_equiv_weylRepOfShape_detPower_tprod hμ
  rw [Delta_eq_of_equiv A t _ _ e]; exact Delta_detPower_tprod A t _ _
/-- Determinant twist for the characteristic-polynomial invariant `charpolyDelta`. -/
theorem charpolyDelta_weylRepOfShape_eq_detTwist {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ d) :
    charpolyDelta A t (TauCeti.isPolynomialRep_weylRepOfShape d μ) =
      charpolyDelta A (fun i ↦ t i * (A i).det ^ detTwistExp d μ)
        (TauCeti.isPolynomialRep_weylRepOfShape d (reducedDiagram d μ)) := by
  obtain ⟨e⟩ := nonempty_equiv_weylRepOfShape_detPower_tprod hμ
  rw [charpolyDelta_eq_of_equiv A t _ _ e]; exact charpolyDelta_detPower_tprod A t _ _

end DeterminantTwist

section JacobiTrudiK0

private noncomputable def biprodRepEquiv {d : ℕ} (X Y : PolyRep d) :
    Representation.Equiv (Representation.prod X.obj.ρ Y.obj.ρ) (X ⊞ Y).obj.ρ := by
  let h {A B : PolyRep d} (f : A ⟶ B) : ↥A.obj →ₗ[ℂ] ↥B.obj := f.hom.hom.hom.hom
  have htot : h (biprod.inl : X ⟶ X ⊞ Y) ∘ₗ h biprod.fst +
      h (biprod.inr : Y ⟶ X ⊞ Y) ∘ₗ h biprod.snd = LinearMap.id :=
    congrArg h (biprod.total (X := X) (Y := Y))
  have h11 : h (biprod.fst : X ⊞ Y ⟶ X) ∘ₗ h biprod.inl = LinearMap.id :=
    congrArg h biprod.inl_fst
  have h12 : h (biprod.fst : X ⊞ Y ⟶ X) ∘ₗ h biprod.inr = 0 := congrArg h biprod.inr_fst
  have h21 : h (biprod.snd : X ⊞ Y ⟶ Y) ∘ₗ h biprod.inl = 0 := congrArg h biprod.inl_snd
  have h22 : h (biprod.snd : X ⊞ Y ⟶ Y) ∘ₗ h biprod.inr = LinearMap.id :=
    congrArg h biprod.inr_snd
  let f : (↥X.obj × ↥Y.obj) ≃ₗ[ℂ] ↥(X ⊞ Y).obj := LinearEquiv.ofLinearMap
    ((h biprod.inl).coprod (h biprod.inr)) ((h biprod.fst).prod (h biprod.snd))
    (LinearMap.ext fun z ↦ by simpa using LinearMap.congr_fun htot z)
    (LinearMap.ext fun ⟨p₁, p₂⟩ ↦ Prod.ext
      (by simpa using congrArg₂ (· + ·) (LinearMap.congr_fun h11 p₁) (LinearMap.congr_fun h12 p₂))
      (by
        simpa using congrArg₂ (· + ·)
          (LinearMap.congr_fun h21 p₁) (LinearMap.congr_fun h22 p₂)))
  refine Representation.Equiv.mk f fun g ↦ LinearMap.ext fun ⟨p₁, p₂⟩ ↦ ?_
  have h1 := LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biprod.inl : X ⟶ X ⊞ Y).hom g) p₁
  have h2 := LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biprod.inr : Y ⟶ X ⊞ Y).hom g) p₂
  simp only [LinearMap.comp_apply] at h1 h2; change h biprod.inl (X.obj.ρ g p₁) +
    h biprod.inr (Y.obj.ρ g p₂) = (X ⊞ Y).obj.ρ g (h biprod.inl p₁ + h biprod.inr p₂)
  rw [map_add, ← h1, ← h2]
private theorem polyRep_biprod_character {d : ℕ} (X Y : PolyRep d) (g : GL (Fin d) ℂ) :
    (X ⊞ Y).obj.character g = X.obj.character g + Y.obj.character g := by
  have := (polyRep_isPolynomialRep X).finite; have := (polyRep_isPolynomialRep Y).finite
  rw [← FDRep.character_ρ, ← FDRep.character_ρ X.obj, ← FDRep.character_ρ Y.obj,
    ← congrFun (Representation.char_iso (biprodRepEquiv X Y)) g]
  exact Representation.char_prod X.obj.ρ Y.obj.ρ g
private noncomputable def polyRepCharInv (d : ℕ) :
    TauCeti.SplitK0.AdditiveInvariant (PolyRep d) (GL (Fin d) ℂ → ℂ) where
  obj X g := X.obj.character g
  map_iso _ _ e := funext fun g ↦ by
    rw [← FDRep.character_ρ, ← FDRep.character_ρ]
    exact congrFun (Representation.char_iso (FDRep.isoToEquiv ((polyRepProp d).ι.mapIso e))) g
  map_biprod X Y := funext (polyRep_biprod_character X Y)
private noncomputable def polyRepCharRingHom (d : ℕ) : polyRepK0 d →+* (GL (Fin d) ℂ → ℂ) :=
  TauCeti.SplitK0.liftRingHom (polyRepCharInv d)
    (funext fun g ↦ by simp [polyRepCharInv, FDRep.char_tensorUnit])
    (fun X Y ↦ funext fun g ↦ by
      have heq : (X ⊗ Y : PolyRep d).obj.ρ = Representation.tprod X.obj.ρ Y.obj.ρ := by
        ext g' v; change (X.obj ⊗ Y.obj : FDRep ℂ (GL (Fin d) ℂ)).ρ g' v = _
        rw [FDRep.tensor_ρ]; rfl
      change (X ⊗ Y : PolyRep d).obj.character g = X.obj.character g * Y.obj.character g
      rw [← FDRep.character_ρ, ← FDRep.character_ρ X.obj, ← FDRep.character_ρ Y.obj,
        heq, Representation.char_tensor]; rfl)
private theorem polyRepCharRingHom_of (d : ℕ) (X : PolyRep d) (g : GL (Fin d) ℂ) :
    polyRepCharRingHom d (TauCeti.SplitK0.of X) g = X.obj.character g :=
  congrFun (TauCeti.SplitK0.liftRingHom_of _ _ _ X) g
private theorem polyRepK0_eq_of_forall_char_diagGL_eq {d : ℕ} {x y : polyRepK0 d}
    (h : ∀ t : Fin d → ℂˣ,
      polyRepCharRingHom d x (TauCeti.diagGL t) = polyRepCharRingHom d y (TauCeti.diagGL t)) :
    x = y := by
  obtain ⟨X₁, X₂, rfl⟩ := TauCeti.SplitK0.exists_eq_sub x
  obtain ⟨Y₁, Y₂, rfl⟩ := TauCeti.SplitK0.exists_eq_sub y
  obtain ⟨e⟩ := TauCeti.IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (polyRep_isPolynomialRep (X₁ ⊞ Y₂)).isRationalRep
    (polyRep_isPolynomialRep (Y₁ ⊞ X₂)).isRationalRep fun t ↦ by
      have ht := h t; simp only [map_sub, Pi.sub_apply, polyRepCharRingHom_of] at ht
      rw [FDRep.character_ρ, FDRep.character_ρ, polyRep_biprod_character,
        polyRep_biprod_character]; linear_combination ht
  have hof := TauCeti.SplitK0.of_congr ((polyRepProp d).isoMk (LinearEquiv.toFDRepIso
    e.toLinearEquiv fun g v ↦ LinearMap.congr_fun (e.isIntertwining' g) v))
  simp only [TauCeti.SplitK0.of_biprod] at hof; rwa [sub_eq_sub_iff_add_eq_add]
private noncomputable def concretePolyRep {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin d) ℂ) V} (hρ : TauCeti.IsPolynomialRep ρ) : PolyRep d :=
  have := hρ.finite; ⟨FDRep.of ρ, (mem_polyRepProp _).mpr hρ⟩
/-- Canonical `PolyRep d` object wrapping `TauCeti.weylRepOfShape ℂ d μ`. -/
noncomputable def weylPolyRep (d : ℕ) (μ : YoungDiagram) : PolyRep d :=
  concretePolyRep (TauCeti.isPolynomialRep_weylRepOfShape d μ)
/-- Class `[𝕊_μ(ℂ^d)]` in `polyRepK0 d`. -/
noncomputable def weylClass (d : ℕ) (μ : YoungDiagram) : polyRepK0 d :=
  TauCeti.SplitK0.of (weylPolyRep d μ)
/-- Definitional expansion of `weylClass`. -/
theorem weylClass_def (d : ℕ) (μ : YoungDiagram) :
    weylClass d μ = TauCeti.SplitK0.of (weylPolyRep d μ) := (rfl)
/-- Canonical `PolyRep d` object wrapping `TauCeti.detPowerRep ℂ d (m : ℤ)`. -/
noncomputable def detPowerPolyRep (d m : ℕ) : PolyRep d :=
  concretePolyRep (TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d) (Int.natCast_nonneg m))
/-- Class `[det^m]` in `polyRepK0 d`. -/
noncomputable def detPowerClass (d m : ℕ) : polyRepK0 d :=
  TauCeti.SplitK0.of (detPowerPolyRep d m)
/-- Definitional expansion of `detPowerClass`. -/
theorem detPowerClass_def (d m : ℕ) :
    detPowerClass d m = TauCeti.SplitK0.of (detPowerPolyRep d m) := (rfl)
/-- For `m = 0`, `detPowerPolyRep d 0` is isomorphic to `𝟙_ (PolyRep d)`. -/
noncomputable def detPowerPolyRepZeroIso (d : ℕ) : detPowerPolyRep d 0 ≅ 𝟙_ (PolyRep d) := by
  have := (TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d) (Int.natCast_nonneg 0)).finite
  refine (polyRepProp d).isoMk (LinearEquiv.toFDRepIso (LinearEquiv.refl ℂ ℂ) fun g x ↦ by
    change TauCeti.detPowerRep ℂ d (0 : ℤ) g x = (𝟙_ (FDRep ℂ (GL (Fin d) ℂ))).ρ g x
    rw [FDRep.tensorUnit_ρ, TauCeti.detPowerRep_zero]; rfl)
/-- In `polyRepK0 d`, `detPowerClass d 0 = 1`. -/
@[simp] theorem detPowerClass_zero (d : ℕ) : detPowerClass d 0 = 1 := by
  rw [detPowerClass_def, TauCeti.SplitK0.of_congr (detPowerPolyRepZeroIso d),
    TauCeti.SplitK0.one_def]
/-- Symmetric-power representation `Sym^q(ℂ^d)` in `PolyRep d`, equal to `0` when `q < 0`. -/
noncomputable def symPowerPolyRep (d : ℕ) (q : ℤ) : PolyRep d :=
  if 0 ≤ q then concretePolyRep (TauCeti.isPolynomialRep_symPowerRep d q.toNat) else 0
private theorem symPowerPolyRep_eq_concrete {d : ℕ} {q : ℤ} (hq : 0 ≤ q) : symPowerPolyRep d q =
    concretePolyRep (TauCeti.isPolynomialRep_symPowerRep d q.toNat) := ite_eq_left hq
/-- For `0 ≤ q`, `(symPowerPolyRep d q).obj` wraps `symPowerRep ℂ d q.toNat`. -/
theorem symPowerPolyRep_of_nonneg {d : ℕ} {q : ℤ} (hq : 0 ≤ q) :
    have := (TauCeti.isPolynomialRep_symPowerRep d q.toNat).finite
    (symPowerPolyRep d q).obj = FDRep.of (TauCeti.symPowerRep ℂ d q.toNat) := by
  rw [symPowerPolyRep_eq_concrete hq]; rfl
/-- For `q < 0`, `symPowerPolyRep d q = 0`. -/
@[simp] theorem symPowerPolyRep_of_neg {d : ℕ} {q : ℤ} (hq : q < 0) :
    symPowerPolyRep d q = 0 := ite_eq_right (not_le.mpr hq)
private theorem subsingleton_zero_obj' {d : ℕ} : Subsingleton (0 : PolyRep d).obj := ⟨fun x y ↦ by
  have h0 (z : (0 : PolyRep d).obj) : z = 0 := congrArg (fun f : (0 : PolyRep d) ⟶ 0 ↦
    f.hom.hom.hom.hom z) ((Limits.isZero_zero (PolyRep d)).eq_of_src (𝟙 (0 : PolyRep d)) 0)
  rw [h0 x, h0 y]⟩
/-- For `0 < p`, `Phi_p` on the zero `PolyRep d` object vanishes. -/
@[simp] theorem Phi_p_zero_polyRep {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) {p : ℝ} (hp : 0 < p) :
    Phi_p A t p (polyRep_isPolynomialRep (0 : PolyRep d)) = 0 := by
  rw [← Phi_pK0_of A t p hp, TauCeti.SplitK0.of_zero, map_zero]
/-- `Delta` on the zero `PolyRep d` object equals `1`. -/
@[simp] theorem Delta_zero_polyRep {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) : Delta A t (polyRep_isPolynomialRep (0 : PolyRep d)) = 1 :=
  @Delta_eq_one_of_subsingleton _ _ A t _ _ _ subsingleton_zero_obj' _ _
/-- `charpolyDelta` on the zero `PolyRep d` object equals `1`. -/
@[simp] theorem charpolyDelta_zero_polyRep {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) : charpolyDelta A t (polyRep_isPolynomialRep (0 : PolyRep d)) = 1 :=
  @charpolyDelta_eq_one_of_subsingleton _ _ A t _ _ _ subsingleton_zero_obj' _ _
/-- For `0 < p` and `q < 0`, `Phi_p` on `symPowerPolyRep d q` vanishes. -/
theorem Phi_p_symPowerPolyRep_of_neg {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) {p : ℝ} (hp : 0 < p) {q : ℤ} (hq : q < 0) :
    Phi_p A t p (polyRep_isPolynomialRep (symPowerPolyRep d q)) = 0 := by
  rw [symPowerPolyRep_of_neg hq, Phi_p_zero_polyRep A t hp]
/-- For `q < 0`, `Delta` on `symPowerPolyRep d q` equals `1`. -/
theorem Delta_symPowerPolyRep_of_neg {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) {q : ℤ} (hq : q < 0) :
    Delta A t (polyRep_isPolynomialRep (symPowerPolyRep d q)) = 1 := by
  rw [symPowerPolyRep_of_neg hq, Delta_zero_polyRep]
/-- For `q < 0`, `charpolyDelta` on `symPowerPolyRep d q` equals `1`. -/
theorem charpolyDelta_symPowerPolyRep_of_neg {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) {q : ℤ} (hq : q < 0) :
    charpolyDelta A t (polyRep_isPolynomialRep (symPowerPolyRep d q)) = 1 := by
  rw [symPowerPolyRep_of_neg hq, charpolyDelta_zero_polyRep]
/-- Isomorphism `symPowerPolyRep d 0 ≅ 𝟙_ (PolyRep d)`. -/
noncomputable def symPowerPolyRepZeroIso (d : ℕ) : symPowerPolyRep d 0 ≅ 𝟙_ (PolyRep d) := by
  have := (TauCeti.isPolynomialRep_symPowerRep d 0).finite
  rw [symPowerPolyRep_eq_concrete le_rfl]; dsimp only [concretePolyRep]
  refine (polyRepProp d).isoMk (LinearEquiv.toFDRepIso
    (SymmetricPower.zeroEquiv ℂ (Fin d → ℂ)) fun g x ↦ by
      change SymmetricPower.zeroEquiv ℂ (Fin d → ℂ) (TauCeti.symPowerRep ℂ d 0 g x) =
        (𝟙_ (FDRep ℂ (GL (Fin d) ℂ))).ρ g (SymmetricPower.zeroEquiv ℂ (Fin d → ℂ) x)
      rw [FDRep.tensorUnit_ρ, Representation.symmetricPower_apply, SymmetricPower.zeroEquiv_map]
      rfl)
/-- Class `H_q = [Sym^q(ℂ^d)]` in `polyRepK0 d` (`H_0 = 1`, `H_q = 0` for `q < 0`). -/
noncomputable def symPowerClass (d : ℕ) (q : ℤ) : polyRepK0 d :=
  TauCeti.SplitK0.of (symPowerPolyRep d q)
/-- Definitional expansion of `symPowerClass`. -/
theorem symPowerClass_def (d : ℕ) (q : ℤ) :
    symPowerClass d q = TauCeti.SplitK0.of (symPowerPolyRep d q) := (rfl)
/-- `H_0 = 1` in `polyRepK0 d`. -/
@[simp] theorem symPowerClass_zero (d : ℕ) : symPowerClass d 0 = 1 := by
  rw [symPowerClass_def, TauCeti.SplitK0.of_congr (symPowerPolyRepZeroIso d),
    TauCeti.SplitK0.one_def]
/-- `H_q = 0` for `q < 0` in `polyRepK0 d`. -/
@[simp] theorem symPowerClass_of_neg {d : ℕ} {q : ℤ} (hq : q < 0) : symPowerClass d q = 0 := by
  rw [symPowerClass_def, symPowerPolyRep_of_neg hq, TauCeti.SplitK0.of_zero]
private theorem polyRepCharRingHom_symPowerClass_diagGL (d : ℕ) (q : ℤ) (t : Fin d → ℂˣ) :
    polyRepCharRingHom d (symPowerClass d q) (TauCeti.diagGL t) =
      MvPolynomial.eval (fun i ↦ (t i : ℂ)) (TauCeti.hsymmInt (Fin d) ℂ q) := by
  by_cases hq : 0 ≤ q
  · have := (TauCeti.isPolynomialRep_symPowerRep d q.toNat).finite
    rw [symPowerClass_def, polyRepCharRingHom_of, symPowerPolyRep_of_nonneg hq,
      TauCeti.hsymmInt_of_nonneg hq, FDRep.character_of, TauCeti.char_symPowerRep_diagonal]
  · have hlt : q < 0 := lt_of_not_ge hq
    rw [symPowerClass_of_neg hlt, map_zero, Pi.zero_apply, TauCeti.hsymmInt_of_neg hlt, map_zero]
/-- Finite iterated monoidal tensor product `⨂_{j=1}^r F_j` in `PolyRep d`. -/
noncomputable def finProdPolyRep {d : ℕ} : {r : ℕ} → (Fin r → PolyRep d) → PolyRep d
  | 0, _ => 𝟙_ (PolyRep d)
  | _ + 1, F => F 0 ⊗ finProdPolyRep (fun i ↦ F i.succ)
/-- `finProdPolyRep` at `r = 0` is `𝟙_ (PolyRep d)`. -/
@[simp] theorem finProdPolyRep_zero {d : ℕ} (F : Fin 0 → PolyRep d) :
    finProdPolyRep F = 𝟙_ (PolyRep d) := by simp [finProdPolyRep]
/-- Step law for `finProdPolyRep` at `r + 1`. -/
@[simp] theorem finProdPolyRep_succ {d r : ℕ} (F : Fin (r + 1) → PolyRep d) :
    finProdPolyRep F = F 0 ⊗ finProdPolyRep (fun i ↦ F i.succ) := by simp [finProdPolyRep]
/-- Class of `finProdPolyRep F` in `polyRepK0 d` is `∏ j, SplitK0.of (F j)`. -/
@[simp] theorem splitK0_of_finProdPolyRep {d r : ℕ} (F : Fin r → PolyRep d) :
    TauCeti.SplitK0.of (finProdPolyRep F) = ∏ j : Fin r, TauCeti.SplitK0.of (F j) := by
  induction r with
  | zero => simp [TauCeti.SplitK0.one_def]
  | succ r ih => rw [finProdPolyRep_succ, ← TauCeti.SplitK0.of_mul_of, ih, Fin.prod_univ_succ]
/-- Jacobi–Trudi exponent `μ_j - j + σ(j)` (`0`-indexed `j : Fin r`). -/
def jacobiTrudiExp (μ : YoungDiagram) (r : ℕ) (σ : Equiv.Perm (Fin r)) (j : Fin r) : ℤ :=
  (μ.rowLen j : ℤ) - (j : ℕ) + (σ j : ℕ)
/-- Definitional expansion of `jacobiTrudiExp`. -/
theorem jacobiTrudiExp_def (μ : YoungDiagram) (r : ℕ) (σ : Equiv.Perm (Fin r)) (j : Fin r) :
    jacobiTrudiExp μ r σ j = (μ.rowLen j : ℤ) - (j : ℕ) + (σ j : ℕ) := (rfl)
/-- Jacobi–Trudi matrix `(H_{μ_i - i + j})_{i,j=1}^r` with entries in `polyRepK0 d`. -/
noncomputable def jacobiTrudiMatrix (d : ℕ) (μ : YoungDiagram) (r : ℕ) :
    Matrix (Fin r) (Fin r) (polyRepK0 d) :=
  Matrix.of fun i j : Fin r ↦ symPowerClass d ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))
/-- Entry formula for `jacobiTrudiMatrix`. -/
@[simp] theorem jacobiTrudiMatrix_apply (d : ℕ) (μ : YoungDiagram) (r : ℕ) (i j : Fin r) :
    jacobiTrudiMatrix d μ r i j = symPowerClass d ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ)) := (rfl)
/-- Tensor-product summand `⨂_{j=1}^r Sym^{μ_j - j + σ(j)}(ℂ^d)` in `PolyRep d` (`0` if any
exponent is negative). -/
noncomputable def jacobiTrudiTermPolyRep (d : ℕ) (μ : YoungDiagram) (r : ℕ)
    (σ : Equiv.Perm (Fin r)) : PolyRep d :=
  if ∀ j : Fin r, 0 ≤ jacobiTrudiExp μ r σ j then
    finProdPolyRep fun j : Fin r ↦ symPowerPolyRep d (jacobiTrudiExp μ r σ j)
  else 0
/-- When all exponents are nonnegative, `jacobiTrudiTermPolyRep` is `finProdPolyRep`. -/
theorem jacobiTrudiTermPolyRep_of_nonneg {d : ℕ} {μ : YoungDiagram} {r : ℕ}
    {σ : Equiv.Perm (Fin r)} (h : ∀ j : Fin r, 0 ≤ jacobiTrudiExp μ r σ j) :
    jacobiTrudiTermPolyRep d μ r σ =
      finProdPolyRep fun j : Fin r ↦ symPowerPolyRep d (jacobiTrudiExp μ r σ j) := ite_eq_left h
/-- When any exponent is negative, `jacobiTrudiTermPolyRep d μ r σ = 0`. -/
@[simp] theorem jacobiTrudiTermPolyRep_of_neg {d : ℕ} {μ : YoungDiagram} {r : ℕ}
    {σ : Equiv.Perm (Fin r)} (h : ∃ j : Fin r, jacobiTrudiExp μ r σ j < 0) :
    jacobiTrudiTermPolyRep d μ r σ = 0 :=
  ite_eq_right fun hall ↦ have ⟨_, hj⟩ := h; (not_le_of_gt hj) (hall _)
/-- Class of `jacobiTrudiTermPolyRep d μ r σ` in `polyRepK0 d` as `∏ j, H_{μ_j - j + σ(j)}`. -/
@[simp] theorem splitK0_of_jacobiTrudiTermPolyRep (d : ℕ) (μ : YoungDiagram) (r : ℕ)
    (σ : Equiv.Perm (Fin r)) :
    TauCeti.SplitK0.of (jacobiTrudiTermPolyRep d μ r σ) =
      ∏ j : Fin r, symPowerClass d (jacobiTrudiExp μ r σ j) := by
  by_cases h : ∀ j : Fin r, 0 ≤ jacobiTrudiExp μ r σ j
  · rw [jacobiTrudiTermPolyRep_of_nonneg h, splitK0_of_finProdPolyRep]; rfl
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp h; replace hj₀ := lt_of_not_ge hj₀
    rw [jacobiTrudiTermPolyRep_of_neg ⟨j₀, hj₀⟩, TauCeti.SplitK0.of_zero]
    exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (symPowerClass_of_neg hj₀)).symm
/-- **Jacobi–Trudi determinant identity in `polyRepK0 d` (`eq:JT`)**:
`[𝕊_μ(ℂ^d)] = det (H_{μ_i - i + j})_{i,j=1}^r` for every `r ≥ ℓ(μ)`. -/
theorem weylClass_eq_det_jacobiTrudiMatrix (d : ℕ) {μ : YoungDiagram} {r : ℕ}
    (hr : μ.colLen 0 ≤ r) : weylClass d μ = (jacobiTrudiMatrix d μ r).det := by
  refine polyRepK0_eq_of_forall_char_diagGL_eq fun t ↦ ?_
  have := (TauCeti.isPolynomialRep_weylRepOfShape d μ).finite
  let ev : polyRepK0 d →+* ℂ :=
    (Pi.evalRingHom (fun _ : GL (Fin d) ℂ ↦ ℂ) (TauCeti.diagGL t)).comp (polyRepCharRingHom d)
  have hlhs : polyRepCharRingHom d (weylClass d μ) (TauCeti.diagGL t) =
      MvPolynomial.eval (fun i ↦ (t i : ℂ)) (TauCeti.diagramSchurPoly d ℂ μ) := by
    rw [weylClass_def, polyRepCharRingHom_of]; dsimp only [weylPolyRep, concretePolyRep]
    rw [FDRep.character_of, TauCeti.char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]
  rw [hlhs, TauCeti.diagramSchurPoly_eq_det_hsymmInt d μ hr]
  change (MvPolynomial.eval fun i ↦ (t i : ℂ)) _ = ev (jacobiTrudiMatrix d μ r).det
  rw [RingHom.map_det, RingHom.map_det]; congr 1; ext i j
  exact (polyRepCharRingHom_symPowerClass_diagGL d _ t).symm
/-- **Expanded Jacobi–Trudi virtual decomposition (`eq:JT-expanded`)**. -/
theorem weylClass_eq_sum_jacobiTrudiPerm (d : ℕ) {μ : YoungDiagram} {r : ℕ}
    (hr : μ.colLen 0 ≤ r) : weylClass d μ = ∑ σ : Equiv.Perm (Fin r),
      (Equiv.Perm.sign σ : ℤ) • TauCeti.SplitK0.of (jacobiTrudiTermPolyRep d μ r σ) := by
  rw [weylClass_eq_det_jacobiTrudiMatrix d hr, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, splitK0_of_jacobiTrudiTermPolyRep]; simp [jacobiTrudiExp]

end JacobiTrudiK0

section MasterFormulaAndDeterminants

/-- Polynomial representation `B_{λ,σ}` from `eq:B-def`, equal to `0` if any exponent
`μ_j - j + σ(j)` is negative, and using the empty tensor `𝟙_ (PolyRep d)` when `r = 0`. -/
noncomputable def BPolyRep (d : ℕ) (lam : YoungDiagram) (r : ℕ)
    (σ : Equiv.Perm (Fin r)) : PolyRep d :=
  if ∀ j : Fin r, 0 ≤ jacobiTrudiExp (reducedDiagram d lam) r σ j then
    detPowerPolyRep d (detTwistExp d lam) ⊗
      finProdPolyRep fun j ↦ symPowerPolyRep d (jacobiTrudiExp (reducedDiagram d lam) r σ j)
  else 0
/-- Definitional expansion of `BPolyRep`. -/
theorem BPolyRep_def (d : ℕ) (lam : YoungDiagram) (r : ℕ) (σ : Equiv.Perm (Fin r)) :
    BPolyRep d lam r σ = if ∀ j : Fin r, 0 ≤ jacobiTrudiExp (reducedDiagram d lam) r σ j then
      detPowerPolyRep d (detTwistExp d lam) ⊗
        finProdPolyRep fun j ↦ symPowerPolyRep d (jacobiTrudiExp (reducedDiagram d lam) r σ j)
    else 0 := (rfl)
/-- When all exponents are nonnegative, `BPolyRep` is `det^m ⊗ jacobiTrudiTermPolyRep`. -/
theorem BPolyRep_of_nonneg {d : ℕ} {lam : YoungDiagram} {r : ℕ} {σ : Equiv.Perm (Fin r)}
    (h : ∀ j : Fin r, 0 ≤ jacobiTrudiExp (reducedDiagram d lam) r σ j) :
    BPolyRep d lam r σ = detPowerPolyRep d (detTwistExp d lam) ⊗
      jacobiTrudiTermPolyRep d (reducedDiagram d lam) r σ := by
  rw [BPolyRep_def, ite_eq_left h, jacobiTrudiTermPolyRep_of_nonneg h]
/-- When any exponent is negative, `BPolyRep d lam r σ = 0`. -/
@[simp] theorem BPolyRep_of_neg {d : ℕ} {lam : YoungDiagram} {r : ℕ} {σ : Equiv.Perm (Fin r)}
    (h : ∃ j : Fin r, jacobiTrudiExp (reducedDiagram d lam) r σ j < 0) : BPolyRep d lam r σ = 0 :=
  ite_eq_right fun hall ↦ have ⟨_, hj⟩ := h; (not_le_of_gt hj) (hall _)
/-- For `r = 0` (empty tensor `𝟙_ (PolyRep d)`), `BPolyRep d lam 0 σ ≅ detPowerPolyRep`. -/
noncomputable def BPolyRepZeroIso (d : ℕ) (lam : YoungDiagram) (σ : Equiv.Perm (Fin 0)) :
    BPolyRep d lam 0 σ ≅ detPowerPolyRep d (detTwistExp d lam) := by
  rw [show BPolyRep d lam 0 σ = detPowerPolyRep d (detTwistExp d lam) ⊗ 𝟙_ (PolyRep d) by
    simp [BPolyRep_def]]; exact ρ_ _
/-- Class of `BPolyRep d lam r σ` in `polyRepK0 d`. -/
@[simp] theorem splitK0_of_BPolyRep (d : ℕ) (lam : YoungDiagram) (r : ℕ)
    (σ : Equiv.Perm (Fin r)) :
    TauCeti.SplitK0.of (BPolyRep d lam r σ) = detPowerClass d (detTwistExp d lam) *
      TauCeti.SplitK0.of (jacobiTrudiTermPolyRep d (reducedDiagram d lam) r σ) := by
  by_cases h : ∀ j : Fin r, 0 ≤ jacobiTrudiExp (reducedDiagram d lam) r σ j
  · rw [BPolyRep_of_nonneg h, ← TauCeti.SplitK0.of_mul_of, detPowerClass_def]
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp h; have hj := lt_of_not_ge hj₀
    rw [BPolyRep_of_neg ⟨j₀, hj⟩, jacobiTrudiTermPolyRep_of_neg ⟨j₀, hj⟩,
      TauCeti.SplitK0.of_zero, mul_zero]
/-- For `0 < p`, `Phi_p` on `BPolyRep` vanishes if any exponent is negative. -/
theorem Phi_p_BPolyRep_of_neg {d s r : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {p : ℝ} (hp : 0 < p) {lam : YoungDiagram} {σ : Equiv.Perm (Fin r)}
    (h : ∃ j : Fin r, jacobiTrudiExp (reducedDiagram d lam) r σ j < 0) :
    Phi_p A t p (polyRep_isPolynomialRep (BPolyRep d lam r σ)) = 0 := by
  rw [BPolyRep_of_neg h, Phi_p_zero_polyRep A t hp]
private theorem finrank_tensorObj_polyRep {d : ℕ} (X Y : PolyRep d) :
    Module.finrank ℂ (X ⊗ Y).obj = Module.finrank ℂ X.obj * Module.finrank ℂ Y.obj := by
  change Module.finrank ℂ (X.obj ⊗[ℂ] Y.obj) = _
  exact Module.finrank_tensorProduct
private theorem finrank_finProdPolyRep {d : ℕ} :
    ∀ {k : ℕ} (F : Fin k → PolyRep d),
      Module.finrank ℂ (finProdPolyRep F).obj = ∏ j : Fin k, Module.finrank ℂ (F j).obj
  | 0, F => by rw [finProdPolyRep_zero, Fintype.prod_empty]; exact Module.finrank_self ℂ
  | _ + 1, F => by
      rw [finProdPolyRep_succ, finrank_tensorObj_polyRep,
        finrank_finProdPolyRep (fun i ↦ F i.succ), Fin.prod_univ_succ]
/-- Dimension `Module.finrank ℂ (BPolyRep d lam r σ).obj` of each Jacobi–Trudi block
`B_{λ,σ}(ℂ^d)` for `1 ≤ d`, equal to `∏ j, symDim d (μ_j - j + σ(j))` when all exponents are
nonnegative and `0` otherwise. -/
theorem finrank_BPolyRep {d : ℕ} (hd : 1 ≤ d) (lam : YoungDiagram) (r : ℕ)
    (σ : Equiv.Perm (Fin r)) :
    Module.finrank ℂ (BPolyRep d lam r σ).obj =
      if ∀ j : Fin r, 0 ≤ jacobiTrudiExp (reducedDiagram d lam) r σ j then
        ∏ j : Fin r, symDim d (jacobiTrudiExp (reducedDiagram d lam) r σ j).toNat
      else 0 := by
  have hfin_det (m : ℕ) : Module.finrank ℂ (detPowerPolyRep d m).obj = 1 :=
    Module.finrank_self ℂ
  have hfin_sym {q : ℤ} (hq : 0 ≤ q) :
      Module.finrank ℂ (symPowerPolyRep d q).obj = symDim d q.toNat := by
    rw [symPowerPolyRep_of_nonneg hq]
    exact (symDim_eq_finrank hd q.toNat).symm
  by_cases h : ∀ j : Fin r, 0 ≤ jacobiTrudiExp (reducedDiagram d lam) r σ j
  · rw [ite_eq_left h, BPolyRep_def, ite_eq_left h, finrank_tensorObj_polyRep, hfin_det,
      one_mul, finrank_finProdPolyRep]
    exact Finset.prod_congr rfl fun j _ ↦ hfin_sym (h j)
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp h
    rw [ite_eq_right h, BPolyRep_of_neg ⟨j₀, lt_of_not_ge hj₀⟩]
    let _ : Subsingleton (0 : PolyRep d).obj := subsingleton_zero_obj'
    exact Module.finrank_zero_of_subsingleton
/-- Determinant twist in `polyRepK0 d`: `[𝕊_λ] = [det^{λ_d}] * [𝕊_μ]`. -/
theorem weylClass_eq_detPower_mul {d : ℕ} {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ d) :
    weylClass d lam =
      detPowerClass d (detTwistExp d lam) * weylClass d (reducedDiagram d lam) := by
  refine polyRepK0_eq_of_forall_char_diagGL_eq fun t ↦ ?_
  have := (TauCeti.isPolynomialRep_weylRepOfShape d lam).finite
  have := (TauCeti.isPolynomialRep_weylRepOfShape d (reducedDiagram d lam)).finite
  obtain ⟨e⟩ := nonempty_equiv_weylRepOfShape_detPower_tprod hlam
  simp only [map_mul, Pi.mul_apply, weylClass_def, detPowerClass_def, polyRepCharRingHom_of]
  dsimp only [weylPolyRep, detPowerPolyRep, concretePolyRep]
  rw [FDRep.character_of, FDRep.character_of, FDRep.character_of,
    congrFun (Representation.char_iso e) (TauCeti.diagGL t), Representation.char_tensor]; rfl
/-- Combined determinant-twist + Jacobi–Trudi identity in `polyRepK0 d`. -/
theorem weylClass_eq_sum_BPolyRep {d : ℕ} {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ d)
    {r : ℕ} (hr : (reducedDiagram d lam).colLen 0 ≤ r) :
    weylClass d lam = ∑ σ : Equiv.Perm (Fin r),
      (Equiv.Perm.sign σ : ℤ) • TauCeti.SplitK0.of (BPolyRep d lam r σ) := by
  rw [weylClass_eq_detPower_mul hlam, weylClass_eq_sum_jacobiTrudiPerm d hr, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [mul_smul_comm, ← splitK0_of_BPolyRep]
private noncomputable def weylPolyRep_equiv (d : ℕ) (lam : YoungDiagram) :
    Representation.Equiv (weylPolyRep d lam).obj.ρ (TauCeti.weylRepOfShape ℂ d lam) :=
  have := (TauCeti.isPolynomialRep_weylRepOfShape d lam).finite; repEquivOfEq rfl
private theorem Phi_p_weylPolyRep_eq {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) (p : ℝ) (lam : YoungDiagram) :
    Phi_p A t p (polyRep_isPolynomialRep (weylPolyRep d lam)) =
      Phi_p A t p (TauCeti.isPolynomialRep_weylRepOfShape d lam) :=
  Phi_p_eq_of_equiv A t p _ _ (weylPolyRep_equiv d lam)
private theorem schattenRpowWithCore_weylCore_eq_Phi_p {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (p : ℝ) (μ : YoungDiagram) :
    schattenRpowWithCore p (weylCore d μ) (∑ i : Fin s, t i • weylModuleAction μ (A i)) =
      Phi_p A t p (TauCeti.isPolynomialRep_weylRepOfShape d μ) := by
  simp_rw [← polyExtension_weylRepOfShape]
  exact (Phi_p_eq_schattenRpowWithCore A t p _ (weylCore d μ) (isUnitaryCore_weylCore d μ)).symm
/-- Single-Weyl-block virtual evaluation:
`Φ_p(𝕊_λ) = ∑_{σ ∈ S_r} sgn(σ) Φ_p(B_{λ,σ})` for any `r ≥ ℓ(μ)`. -/
theorem Phi_p_weylRepOfShape_eq_sum_BPolyRep {d s r : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) {p : ℝ} (hp : 0 < p)
    {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ d) (hr : (reducedDiagram d lam).colLen 0 ≤ r) :
    Phi_p A t p (TauCeti.isPolynomialRep_weylRepOfShape d lam) = ∑ σ : Equiv.Perm (Fin r),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        Phi_p A t p (polyRep_isPolynomialRep (BPolyRep d lam r σ)) := by
  rw [← Phi_p_weylPolyRep_eq A t p lam, ← Phi_pK0_of A t p hp, ← weylClass_def,
    weylClass_eq_sum_BPolyRep hlam hr, map_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [map_zsmul, zsmul_eq_mul, Phi_pK0_of]
/-- **Theorem `thm:master-formula` (`eq:master-formula`)**:
`‖∑_i t_i A_i^{⊗ n}‖_p^p = ∑_{λ ⊢ n, ℓ(λ) ≤ d} f^λ ∑_{σ ∈ S_{ℓ(μ)}} sgn(σ) Φ_p(B_{λ,σ})`. -/
theorem schattenRpow_linCombTensorPower_eq_masterFormula {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (n : ℕ) {p : ℝ} (hp : 0 < p) :
    Matrix.schattenNorm p (linCombTensorPower A t n) ^ p =
      ∑ lam : ActivePartitions d n, (spechtDim lam.1 : ℝ) *
        ∑ σ : Equiv.Perm (Fin ((reducedDiagram d (YoungDiagram.ofPartition lam.1)).colLen 0)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * Phi_p A t p (polyRep_isPolynomialRep
            (BPolyRep d (YoungDiagram.ofPartition lam.1)
              ((reducedDiagram d (YoungDiagram.ofPartition lam.1)).colLen 0) σ)) := by
  rw [schattenRpow_linCombTensorPower_eq_sum_weyl A t n hp]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [schattenRpowWithCore_weylCore_eq_Phi_p,
    Phi_p_weylRepOfShape_eq_sum_BPolyRep A t hp lam.2 le_rfl]
/-- Fixed-size `S_r` variant of `thm:master-formula` valid for every fixed `r ≥ d - 1`. -/
theorem schattenRpow_linCombTensorPower_eq_masterFormula_fixed {d s : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) (n : ℕ)
    {p : ℝ} (hp : 0 < p) {r : ℕ} (hr : d - 1 ≤ r) :
    Matrix.schattenNorm p (linCombTensorPower A t n) ^ p =
      ∑ lam : ActivePartitions d n, (spechtDim lam.1 : ℝ) * ∑ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * Phi_p A t p
          (polyRep_isPolynomialRep (BPolyRep d (YoungDiagram.ofPartition lam.1) r σ)) := by
  rw [schattenRpow_linCombTensorPower_eq_sum_weyl A t n hp]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [schattenRpowWithCore_weylCore_eq_Phi_p, Phi_p_weylRepOfShape_eq_sum_BPolyRep A t hp lam.2
    ((reducedDiagram_colLen_le d (YoungDiagram.ofPartition lam.1)).trans hr)]
private abbrev SpechtI {n : ℕ} (μ : n.Partition) : Type :=
  (Ideal.span {μ.youngSymmetrizer ℂ} : Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin n))))
private abbrev WeylS (d : ℕ) (μ : YoungDiagram) : Type :=
  (TauCeti.weylModuleOfShape ℂ d μ).toSubmodule
private theorem det_one_tensorProduct_map {K V : Type*} [AddCommGroup K] [Module ℂ K]
    [FiniteDimensional ℂ K] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) :
    LinearMap.det (TensorProduct.map (1 : Module.End ℂ K) T) = T.det ^ Module.finrank ℂ K := by
  let b := Module.finBasis ℂ K; let m := Module.finrank ℂ K
  let toFun : (K ⊗[ℂ] V) →ₗ[ℂ] (Fin m → V) := TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun k (v : V) (j : Fin m) ↦ b.repr k j • v) (fun _ _ _ ↦ by ext; simp [add_smul])
    (fun _ _ _ ↦ by ext; simp [smul_smul]) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp [smul_smul, mul_comm]))
  let invFun : (Fin m → V) →ₗ[ℂ] (K ⊗[ℂ] V) := ⟨⟨fun f ↦ ∑ j : Fin m, b j ⊗ₜ[ℂ] f j,
    fun _ _ ↦ by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩,
    fun _ _ ↦ by simp [TensorProduct.tmul_smul, Finset.smul_sum]⟩
  have hright (f) : toFun (invFun f) = f := funext fun _ ↦ by
    simp [toFun, invFun, b.repr_self, Finsupp.single_apply]
  let e : (K ⊗[ℂ] V) ≃ₗ[ℂ] (Fin m → V) := LinearEquiv.ofLinearMap toFun invFun
    (LinearMap.ext hright) (TensorProduct.ext' fun k v ↦ by
      change (∑ j : Fin m, b j ⊗ₜ[ℂ] (b.repr k j • v)) = k ⊗ₜ[ℂ] v
      conv_rhs => rw [← b.sum_repr k, TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [TensorProduct.smul_tmul])
  have hconj : (e : _ →ₗ[ℂ] _) ∘ₗ TensorProduct.map (1 : Module.End ℂ K) T ∘ₗ
      (e.symm : _ →ₗ[ℂ] _) = LinearMap.piMap fun _ : Fin m ↦ T := LinearMap.ext fun f ↦
    funext fun j ↦ by simp [e, toFun, invFun, b.repr_self, Finsupp.single_apply]
  rw [← LinearMap.det_conj _ e, hconj, LinearMap.det_piMap, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
private theorem inactive_weyl_zero {d n : ℕ} {μ : n.Partition}
    (hμ : ¬(YoungDiagram.ofPartition μ).colLen 0 ≤ d)
    (z : SpechtI μ ⊗[ℂ] WeylS d (YoungDiagram.ofPartition μ)) : z = 0 := by
  have hbot : (TauCeti.weylModuleOfShape ℂ d (YoungDiagram.ofPartition μ)).toSubmodule = ⊥ := by
    rw [(TauCeti.weylModuleOfShape_eq_bot_iff ℂ d _).mpr (not_le.mp hμ),
      Subrepresentation.toSubmodule_bot]
  induction z using TensorProduct.inductionOn with
  | tmul _ v =>
    have hv : v = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp (by rw [← hbot]; exact v.property))
    rw [hv, TensorProduct.tmul_zero]
  | add _ _ hz₁ hz₂ => rw [hz₁, hz₂, add_zero]
private theorem isPolynomialRep_triv (d : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] :
    TauCeti.IsPolynomialRep (Representation.trivial ℂ (GL (Fin d) ℂ) V) :=
  (TauCeti.isPolynomialRep_iff_forall_mem_polynomialFunctions (Module.finBasis ℂ V)).mpr
    fun i j ↦ by
      let P := TauCeti.Matrix.GeneralLinearGroup.polynomialFunctions ℂ d
      rw [show (fun g : GL (Fin d) ℂ ↦ LinearMap.toMatrix (Module.finBasis ℂ V)
          (Module.finBasis ℂ V) (Representation.trivial ℂ (GL (Fin d) ℂ) V g) i j) =
          fun _ ↦ if i = j then (1 : ℂ) else 0 by
        ext g; simp [LinearMap.toMatrix_apply, Finsupp.single_apply, eq_comm]]
      split_ifs <;> [exact P.one_mem; exact P.zero_mem]
private theorem polyExtension_triv (d : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A : Matrix (Fin d) (Fin d) ℂ) :
    polyExtension (isPolynomialRep_triv d V) A = 1 :=
  (polyExtension_eq_of_unitary _ (Module.finBasis ℂ V) (fun _ ↦ (1 : Module.End ℂ V))
    (fun i j ↦ ⟨if i = j then 1 else 0, fun _ ↦ by
      split_ifs with h <;> simp [h, LinearMap.toMatrix_apply]⟩) (fun _ ↦ by ext; simp) A).symm
private noncomputable def activeSchurWeylEquiv (d n : ℕ) :
    (⨂[ℂ]^n (Fin d → ℂ)) ≃ₗ[ℂ] (∀ lam : ActivePartitions d n,
      SpechtI lam.1 ⊗[ℂ] WeylS d (YoungDiagram.ofPartition lam.1)) :=
  (TauCeti.schurWeylEquiv ℂ d n).toLinearEquiv.symm.trans
    ((DirectSum.linearEquivFunOnFintype ℂ n.Partition _).trans
      { toFun := fun x lam ↦ x lam.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun y μ ↦ if h : (YoungDiagram.ofPartition μ).colLen 0 ≤ d then y ⟨μ, h⟩ else 0
        left_inv := fun x ↦ by
          ext μ; dsimp only; split_ifs with h <;> [rfl; exact (inactive_weyl_zero h (x μ)).symm]
        right_inv := fun y ↦ by
          ext lam; dsimp only; split_ifs with h <;> [rfl; exact absurd lam.2 h] })
private theorem spechtI_finite {n : ℕ} (μ : n.Partition) : Module.Finite ℂ (SpechtI μ) :=
  Module.Finite.of_injective ((Ideal.span {μ.youngSymmetrizer ℂ} :
    Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin n)))).restrictScalars ℂ).subtype Subtype.coe_injective
private theorem activeSchurWeylEquiv_intertwines (d n : ℕ) (lam : ActivePartitions d n)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    ((LinearMap.proj lam).comp (activeSchurWeylEquiv d n).toLinearMap) ∘ₗ tensorPowerMap M n =
      TensorProduct.map (1 : Module.End ℂ (SpechtI lam.1))
          (weylModuleAction (YoungDiagram.ofPartition lam.1) M) ∘ₗ
        ((LinearMap.proj lam).comp (activeSchurWeylEquiv d n).toLinearMap) := by
  let π := (LinearMap.proj lam).comp (activeSchurWeylEquiv d n).toLinearMap
  let σ₁ := Representation.trivial ℂ (GL (Fin d) ℂ) (SpechtI lam.1)
  let σ₂ := TauCeti.weylRepOfShape ℂ d (YoungDiagram.ofPartition lam.1)
  have := spechtI_finite lam.1
  have hU : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, π ∘ₗ TauCeti.tensorPowerRep ℂ d n
      (Unitary.toUnits U) = (σ₁.tprod σ₂) (Unitary.toUnits U) ∘ₗ π := fun U ↦
    LinearMap.ext fun y ↦ by
      obtain ⟨y', rfl⟩ := (TauCeti.schurWeylEquiv ℂ d n).toLinearEquiv.surjective y
      induction y' using DirectSum.induction_on with
      | zero => simp
      | add _ _ h1 h2 => simp only [map_add, LinearMap.comp_apply, h1, h2]
      | of μ z =>
        by_cases hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ d
        · induction z using TensorProduct.inductionOn with
          | add _ _ h1 h2 => simp only [map_add, LinearMap.comp_apply, h1, h2]
          | tmul a v =>
            have hsw := LinearMap.congr_fun ((TauCeti.schurWeylEquiv ℂ d n).isIntertwining'
              (1, Unitary.toUnits U)) (DirectSum.lof ℂ n.Partition _ μ (a ⊗ₜ v))
            simp only [LinearMap.coe_comp, Function.comp_apply, Representation.directSum_apply,
              Representation.tprod_apply, MonoidHom.coe_comp, MonoidHom.coe_fst,
              MonoidHom.coe_snd, map_one, one_apply_eq_self, TauCeti.permTensorPowerRep_apply,
              mul_apply_eq_comp, show TauCeti.permTensorAction ℂ d n 1 = 1 from map_one _,
              Representation.Equiv.coe_toLinearMap, DirectSum.lof_eq_of] at hsw
            simp only [π, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
              activeSchurWeylEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
              AddHom.coe_mk, Representation.Equiv.coe_symm,
              Representation.Equiv.toLinearEquiv_apply,
              Representation.Equiv.coe_toIntertwiningMap]
            change _ = (σ₁.tprod σ₂) (Unitary.toUnits U) _
            rw [← hsw, Representation.Equiv.symm_apply_apply,
              Representation.Equiv.symm_apply_apply, DirectSum.linearEquivFunOnFintype_apply,
              DirectSum.linearEquivFunOnFintype_apply]
            by_cases heq : lam.1 = μ
            · obtain rfl : lam = ⟨μ, hμ⟩ := Subtype.ext heq
              simp [DirectSum.of_eq_same, Representation.tprod_apply, σ₁, σ₂]
            · simp [DirectSum.of_eq_of_ne _ _ _ heq]
        · simp [inactive_weyl_zero hμ z]
  have hpoly := polyExtension_intertwines (TauCeti.isPolynomialRep_tensorPowerRep d n)
    ((isPolynomialRep_triv d (SpechtI lam.1)).tprod
      (TauCeti.isPolynomialRep_weylRepOfShape d (YoungDiagram.ofPartition lam.1))) π hU M
  rwa [polyExtension_tensorPowerRep, polyExtension_tprod (isPolynomialRep_triv _ _)
    (TauCeti.isPolynomialRep_weylRepOfShape _ _), polyExtension_triv,
    polyExtension_weylRepOfShape] at hpoly
/-- **Corollary `cor:det-master` (`eq:full-det-schur`)**:
`det(∑_i t_i A_i^{⊗ n}) = ∏_{λ ⊢ n, ℓ(λ) ≤ d} Δ_λ^{f^λ}`. -/
theorem det_linCombTensorPower_eq_prod_Delta {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) (n : ℕ) :
    (linCombTensorPower A t n).det = ∏ lam : ActivePartitions d n,
      Delta A t (TauCeti.isPolynomialRep_weylRepOfShape d
        (YoungDiagram.ofPartition lam.1)) ^ spechtDim lam.1 := by
  let e := activeSchurWeylEquiv d n
  have := fun l : ActivePartitions d n ↦ spechtI_finite l.1
  have := fun l : ActivePartitions d n ↦
    (TauCeti.isPolynomialRep_weylRepOfShape d (YoungDiagram.ofPartition l.1)).finite
  have hconj : (e : _ →ₗ[ℂ] _) ∘ₗ linCombTensorPowerMap A t n ∘ₗ (e.symm : _ →ₗ[ℂ] _) =
      LinearMap.piMap fun lam : ActivePartitions d n ↦
        TensorProduct.map (1 : Module.End ℂ (SpechtI lam.1))
          (∑ i : Fin s, t i • weylModuleAction (YoungDiagram.ofPartition lam.1) (A i)) := by
    refine LinearMap.ext fun x ↦ funext fun lam ↦ ?_
    have hint (i : Fin s) : e (tensorPowerMap (A i) n (e.symm x)) lam = TensorProduct.map
        (1 : Module.End ℂ (SpechtI lam.1)) (weylModuleAction (YoungDiagram.ofPartition lam.1)
          (A i)) (x lam) := by
      simpa [e, LinearMap.comp_apply] using
        LinearMap.congr_fun (activeSchurWeylEquiv_intertwines d n lam (A i)) (e.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, linCombTensorPowerMap_def,
      LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, LinearMap.coe_piMap, Pi.map_apply, hint]
    generalize x lam = z; induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp only [TensorProduct.map_tmul, one_apply_eq_self, LinearMap.sum_apply,
        LinearMap.smul_apply, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    | add _ _ h1 h2 => simp only [map_add, Finset.sum_add_distrib, smul_add, h1, h2]
  rw [← toMatrix_linCombTensorPowerMap A t n, LinearMap.det_toMatrix,
    ← LinearMap.det_conj (linCombTensorPowerMap A t n) e, hconj, LinearMap.det_piMap]
  refine Finset.prod_congr rfl fun lam _ ↦ ?_
  rw [det_one_tensorProduct_map, show Module.finrank ℂ (SpechtI lam.1) = spechtDim lam.1 by
    rw [spechtDim_def, TauCeti.finrank_spechtModuleℂ]
    exact Nat.Partition.finrank_span_youngSymmetrizer lam.1 ℂ, Delta_def]
  simp_rw [polyExtension_weylRepOfShape]
private theorem cross_sign_norm {M : Type*} [CommMonoid M] (r : ℕ) (a : M)
    (f : Equiv.Perm (Fin r) → M)
    (h : a * ∏ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ (Equiv.Perm.sign σ : ℤ) < 0),
        f σ ^ (-((Equiv.Perm.sign σ : ℤ))).natAbs =
      ∏ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ 0 < (Equiv.Perm.sign σ : ℤ)),
        f σ ^ (Equiv.Perm.sign σ : ℤ).natAbs) :
    a * ∏ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ Equiv.Perm.sign σ = -1), f σ =
      ∏ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ Equiv.Perm.sign σ = 1), f σ := by
  have hs (s : ℤˣ) (p : Equiv.Perm (Fin r) → Prop) [DecidablePred p]
      (k : Equiv.Perm (Fin r) → ℕ) (hp : ∀ σ, p σ ↔ Equiv.Perm.sign σ = s)
      (hk : ∀ σ, Equiv.Perm.sign σ = s → k σ = 1) :
      (∏ σ ∈ Finset.univ.filter p, f σ ^ k σ) =
        ∏ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ Equiv.Perm.sign σ = s), f σ := by
    rw [Finset.filter_congr (q := fun σ ↦ Equiv.Perm.sign σ = s) fun σ _ ↦ hp σ]
    exact Finset.prod_congr rfl fun σ hσ ↦ by rw [hk σ (Finset.mem_filter.mp hσ).2, pow_one]
  rwa [hs (-1) _ _ (fun σ ↦ by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;>
      simp [e]) (fun σ hσ ↦ by simp [hσ]),
    hs 1 _ _ (fun σ ↦ by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;>
      simp [e]) (fun σ hσ ↦ by simp [hσ])] at h
/-- **Corollary `cor:det-master` (`eq:schur-det-cross`)**:
`Δ_λ ∏_{sgn(σ)=-1} Δ_{λ,σ} = ∏_{sgn(σ)=1} Δ_{λ,σ}` for any `r ≥ ℓ(μ)`. -/
theorem Delta_weyl_cross {d s r : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ d) (hr : (reducedDiagram d lam).colLen 0 ≤ r) :
    Delta A t (TauCeti.isPolynomialRep_weylRepOfShape d lam) *
        ∏ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ Equiv.Perm.sign σ = -1),
          Delta A t (polyRep_isPolynomialRep (BPolyRep d lam r σ)) =
      ∏ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ Equiv.Perm.sign σ = 1),
        Delta A t (polyRep_isPolynomialRep (BPolyRep d lam r σ)) := by
  refine cross_sign_norm r _ _ ?_
  have hc := Delta_virtual_cross A t (weylPolyRep d lam) (fun σ ↦ BPolyRep d lam r σ)
    (fun σ ↦ (Equiv.Perm.sign σ : ℤ)) (weylClass_eq_sum_BPolyRep hlam hr)
  rwa [Delta_eq_of_equiv A t (polyRep_isPolynomialRep _)
    (TauCeti.isPolynomialRep_weylRepOfShape d _) (weylPolyRep_equiv d lam)] at hc
/-- Quotient determinant formula from `cor:det-master`. -/
theorem Delta_weyl_quotient {d s r : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ d) (hr : (reducedDiagram d lam).colLen 0 ≤ r)
    (hneg : ∀ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ = -1 →
      Delta A t (polyRep_isPolynomialRep (BPolyRep d lam r σ)) ≠ 0) :
    Delta A t (TauCeti.isPolynomialRep_weylRepOfShape d lam) = ∏ σ : Equiv.Perm (Fin r),
      Delta A t (polyRep_isPolynomialRep (BPolyRep d lam r σ)) ^ (Equiv.Perm.sign σ : ℤ) := by
  have hq := Delta_virtual_quotient A t (weylPolyRep d lam) (fun σ ↦ BPolyRep d lam r σ)
    (fun σ ↦ (Equiv.Perm.sign σ : ℤ)) (weylClass_eq_sum_BPolyRep hlam hr) fun σ hσ ↦ hneg σ
      (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp_all)
  rwa [Delta_eq_of_equiv A t (polyRep_isPolynomialRep _)
    (TauCeti.isPolynomialRep_weylRepOfShape d _) (weylPolyRep_equiv d lam)] at hq
/-- Cross-multiplied characteristic-polynomial variant of `cor:det-master`. -/
theorem charpolyDelta_weyl_cross {d s r : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ d)
    (hr : (reducedDiagram d lam).colLen 0 ≤ r) :
    charpolyDelta A t (TauCeti.isPolynomialRep_weylRepOfShape d lam) *
        ∏ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ Equiv.Perm.sign σ = -1),
          charpolyDelta A t (polyRep_isPolynomialRep (BPolyRep d lam r σ)) =
      ∏ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ Equiv.Perm.sign σ = 1),
        charpolyDelta A t (polyRep_isPolynomialRep (BPolyRep d lam r σ)) := by
  refine cross_sign_norm r _ _ ?_
  have hc := charpolyDelta_virtual_eq A t (weylPolyRep d lam) (fun σ ↦ BPolyRep d lam r σ)
    (fun σ ↦ (Equiv.Perm.sign σ : ℤ)) (weylClass_eq_sum_BPolyRep hlam hr)
  rwa [charpolyDelta_eq_of_equiv A t (polyRep_isPolynomialRep _)
    (TauCeti.isPolynomialRep_weylRepOfShape d _) (weylPolyRep_equiv d lam)] at hc
/-- Unconditional quotient characteristic-polynomial identity in `Polynomial ℂ`. -/
theorem charpolyDelta_weyl_div {d s r : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ)
    {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ d) (hr : (reducedDiagram d lam).colLen 0 ≤ r) :
    charpolyDelta A t (TauCeti.isPolynomialRep_weylRepOfShape d lam) =
      (∏ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ Equiv.Perm.sign σ = 1),
          charpolyDelta A t (polyRep_isPolynomialRep (BPolyRep d lam r σ))) /
        (∏ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ Equiv.Perm.sign σ = -1),
          charpolyDelta A t (polyRep_isPolynomialRep (BPolyRep d lam r σ))) := by
  rw [← charpolyDelta_weyl_cross A t hlam hr, mul_div_cancel_right₀ _
    (Finset.prod_ne_zero_iff.mpr fun σ _ ↦ charpolyDelta_ne_zero A t _)]

end MasterFormulaAndDeterminants

section DimensionsTwoAndThree

private noncomputable def symPowerRepEquivOfEq {d m n : ℕ} (h : m = n) :
    (TauCeti.symPowerRep ℂ d m).Equiv (TauCeti.symPowerRep ℂ d n) := by subst h; exact .refl _
/-- Explicit `d = 2` representation equivalence (`eq:d2`):
`𝕊_{(a+m,m)}(ℂ^2) ≃ det^m ⊗ Sym^a(ℂ^2)`. -/
theorem nonempty_equiv_weylRepOfShape_fin_two {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 2) :
    Nonempty (Representation.Equiv (TauCeti.weylRepOfShape ℂ 2 μ)
      ((TauCeti.detPowerRep ℂ 2 (detTwistExp 2 μ : ℤ)).tprod
        (TauCeti.symPowerRep ℂ 2 (μ.rowLen 0 - μ.rowLen 1)))) := by
  obtain ⟨e₁⟩ := nonempty_equiv_weylRepOfShape_detPower_tprod hμ
  have hcol := reducedDiagram_colLen_le 2 μ
  have hcard : (reducedDiagram 2 μ).card = μ.rowLen 0 - μ.rowLen 1 := by
    rw [YoungDiagram.card_eq_rowLen_of_colLen_le_one hcol,
      rowLen_reducedDiagram μ (by decide), detTwistExp_succ]
  exact ⟨e₁.trans (repEquivTprod (.refl _)
    ((TauCeti.weylRepOfShapeEquivSymPowerRep ℂ 2 _ hcol).trans (symPowerRepEquivOfEq hcard)))⟩
/-- Matrix intertwiner for `d = 2` (`eq:d2`), valid for ALL `A ∈ M_2(ℂ)`. -/
theorem exists_linearEquiv_weylModuleAction_fin_two {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 2) :
    ∃ e : (TauCeti.weylModuleOfShape ℂ 2 μ).toSubmodule ≃ₗ[ℂ]
        Sym[ℂ]^(μ.rowLen 0 - μ.rowLen 1) (Fin 2 → ℂ),
      ∀ A : Matrix (Fin 2) (Fin 2) ℂ, e.conj (weylModuleAction μ A) = A.det ^ detTwistExp 2 μ •
        SymmetricPower.map (ι := Fin (μ.rowLen 0 - μ.rowLen 1)) A.mulVecLin := by
  simpa only [polyExtension_weylRepOfShape, polyExtension_symPowerRep] using
    exists_linearEquiv_conj_detPower_tprod (TauCeti.isPolynomialRep_weylRepOfShape 2 μ)
      (TauCeti.isPolynomialRep_symPowerRep 2 _) (nonempty_equiv_weylRepOfShape_fin_two hμ)
/-- Explicit `d = 2` Schatten-norm formula (`eq:d2`). -/
theorem schattenRpow_linCombTensorPower_fin_two {s : ℕ}
    (A : Fin s → Matrix (Fin 2) (Fin 2) ℂ) (t : Fin s → ℂ) (n : ℕ) {p : ℝ} (hp : 0 < p) :
    Matrix.schattenNorm p (linCombTensorPower A t n) ^ p =
      ∑ lam : ActivePartitions 2 n, (spechtDim lam.1 : ℝ) *
        Phi_p A (fun i ↦ t i * (A i).det ^ detTwistExp 2 (YoungDiagram.ofPartition lam.1)) p
          (TauCeti.isPolynomialRep_symPowerRep 2 ((YoungDiagram.ofPartition lam.1).rowLen 0 -
            (YoungDiagram.ofPartition lam.1).rowLen 1)) := by
  rw [schattenRpow_linCombTensorPower_eq_sum_weyl A t n hp]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  obtain ⟨e⟩ := nonempty_equiv_weylRepOfShape_fin_two lam.2; congr 1
  rw [schattenRpowWithCore_weylCore_eq_Phi_p, Phi_p_eq_of_equiv A t p _ _ e]
  exact Phi_p_detPower_tprod A t p _ _
/-- Explicit `d = 2` determinant formula (`eq:d2`). -/
theorem det_linCombTensorPower_fin_two {s : ℕ}
    (A : Fin s → Matrix (Fin 2) (Fin 2) ℂ) (t : Fin s → ℂ) (n : ℕ) :
    (linCombTensorPower A t n).det =
      ∏ lam : ActivePartitions 2 n,
        Delta A (fun i ↦ t i * (A i).det ^ detTwistExp 2 (YoungDiagram.ofPartition lam.1))
          (TauCeti.isPolynomialRep_symPowerRep 2 ((YoungDiagram.ofPartition lam.1).rowLen 0 -
            (YoungDiagram.ofPartition lam.1).rowLen 1)) ^ spechtDim lam.1 := by
  rw [det_linCombTensorPower_eq_prod_Delta A t n]; refine Finset.prod_congr rfl fun lam _ ↦ ?_
  obtain ⟨e⟩ := nonempty_equiv_weylRepOfShape_fin_two lam.2; congr 1
  exact (Delta_eq_of_equiv A t _ _ e).trans (Delta_detPower_tprod A t _ _)
/-- Ambient carrier `ℂ ⊗ (Sym^u(ℂ^d) ⊗ Sym^v(ℂ^d))` for two-row symmetric-power blocks. -/
abbrev TwoRowSpace (d u v : ℕ) : Type :=
  ℂ ⊗[ℂ] (Sym[ℂ]^u (Fin d → ℂ) ⊗[ℂ] Sym[ℂ]^v (Fin d → ℂ))
/-- Concrete `GL(d, ℂ)` representation `det^m ⊗ (Sym^u ⊗ Sym^v)` on `TwoRowSpace d u v`. -/
noncomputable abbrev twoRowRep (d m u v : ℕ) :
    Representation ℂ (GL (Fin d) ℂ) (TwoRowSpace d u v) :=
  (TauCeti.detPowerRep ℂ d (m : ℤ)).tprod
    ((TauCeti.symPowerRep ℂ d u).tprod (TauCeti.symPowerRep ℂ d v))
private theorem isPolynomialRep_twoRowRep (d m u v : ℕ) :
    TauCeti.IsPolynomialRep (twoRowRep d m u v) :=
  (TauCeti.isPolynomialRep_detPowerRep_of_nonneg (n := d) (Int.natCast_nonneg m)).tprod
    ((TauCeti.isPolynomialRep_symPowerRep d u).tprod (TauCeti.isPolynomialRep_symPowerRep d v))
/-- Two-row symmetric-power representation `det^m ⊗ Sym^u ⊗ Sym^v` in `PolyRep d`. -/
noncomputable def twoRowPolyRep (d m u v : ℕ) : PolyRep d :=
  detPowerPolyRep d m ⊗ (symPowerPolyRep d u ⊗ symPowerPolyRep d v)
/-- Definitional expansion of `twoRowPolyRep`. -/
theorem twoRowPolyRep_def (d m u v : ℕ) : twoRowPolyRep d m u v =
    detPowerPolyRep d m ⊗ (symPowerPolyRep d u ⊗ symPowerPolyRep d v) := (rfl)
/-- Class of `twoRowPolyRep d m u v` in `polyRepK0 d`. -/
@[simp] theorem splitK0_of_twoRowPolyRep (d m u v : ℕ) :
    TauCeti.SplitK0.of (twoRowPolyRep d m u v) =
      detPowerClass d m * (symPowerClass d u * symPowerClass d v) := by
  rw [twoRowPolyRep_def, ← TauCeti.SplitK0.of_mul_of, ← TauCeti.SplitK0.of_mul_of,
    detPowerClass_def, symPowerClass_def, symPowerClass_def]
private theorem sum_perm_fin_two {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 2) → M) :
    ∑ σ : Equiv.Perm (Fin 2), f σ = f 1 + f (Equiv.swap 0 1) := by
  rw [Equiv.Perm.univ_fin_two, Finset.sum_pair fun h ↦ by
    simpa using congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h]
/-- **Explicit `d = 3` virtual Jacobi–Trudi identity (`eq:d3-virtual`)**. -/
theorem weylClass_fin_three_eq_virtual_diff {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ 3) :
    weylClass 3 lam =
      TauCeti.SplitK0.of (twoRowPolyRep 3 (detTwistExp 3 lam)
        (lam.rowLen 0 - lam.rowLen 2) (lam.rowLen 1 - lam.rowLen 2)) -
        (if lam.rowLen 1 - lam.rowLen 2 = 0 then 0 else
          TauCeti.SplitK0.of (twoRowPolyRep 3 (detTwistExp 3 lam)
            (lam.rowLen 0 - lam.rowLen 2 + 1) (lam.rowLen 1 - lam.rowLen 2 - 1))) := by
  rw [weylClass_eq_sum_BPolyRep hlam (reducedDiagram_colLen_le 3 lam), sum_perm_fin_two]
  set a := lam.rowLen 0 - lam.rowLen 2; set b := lam.rowLen 1 - lam.rowLen 2
  have ha : ((reducedDiagram 3 lam).rowLen 0 : ℤ) = a := by
    rw [rowLen_reducedDiagram lam (by decide), detTwistExp_succ]
  have hb : ((reducedDiagram 3 lam).rowLen 1 : ℤ) = b := by
    rw [rowLen_reducedDiagram lam (by decide), detTwistExp_succ]
  rw [map_one, Units.val_one, one_zsmul, Equiv.Perm.sign_swap (by decide), Units.val_neg,
    Units.val_one, neg_one_zsmul, ← sub_eq_add_neg]; congr 1
  · rw [splitK0_of_BPolyRep, splitK0_of_jacobiTrudiTermPolyRep, Fin.prod_univ_two,
      splitK0_of_twoRowPolyRep]; simp [jacobiTrudiExp, ha, hb]
  · by_cases hb0 : b = 0
    · rw [ite_eq_left hb0, BPolyRep_of_neg ⟨1, by simp [jacobiTrudiExp, hb, hb0]⟩,
        TauCeti.SplitK0.of_zero]
    · rw [ite_eq_right hb0, splitK0_of_BPolyRep, splitK0_of_jacobiTrudiTermPolyRep,
        Fin.prod_univ_two, splitK0_of_twoRowPolyRep,
        show jacobiTrudiExp _ 2 (Equiv.swap 0 1) 0 = ((a + 1 : ℕ) : ℤ) by
          simp [jacobiTrudiExp, ha],
        show jacobiTrudiExp _ 2 (Equiv.swap 0 1) 1 = ((b - 1 : ℕ) : ℤ) by
          simp [jacobiTrudiExp, hb]; omega]
/-- **Explicit `d = 3` virtual functional formula (`eq:d3-functional`)**. -/
theorem Phi_p_weyl_fin_three_eq_sub {s : ℕ} (A : Fin s → Matrix (Fin 3) (Fin 3) ℂ)
    (t : Fin s → ℂ) {p : ℝ} (hp : 0 < p) {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ 3) :
    Phi_p A t p (TauCeti.isPolynomialRep_weylRepOfShape 3 lam) =
      Phi_p A t p (polyRep_isPolynomialRep (twoRowPolyRep 3 (detTwistExp 3 lam)
        (lam.rowLen 0 - lam.rowLen 2) (lam.rowLen 1 - lam.rowLen 2))) -
        (if lam.rowLen 1 - lam.rowLen 2 = 0 then 0 else
          Phi_p A t p (polyRep_isPolynomialRep (twoRowPolyRep 3 (detTwistExp 3 lam)
            (lam.rowLen 0 - lam.rowLen 2 + 1) (lam.rowLen 1 - lam.rowLen 2 - 1)))) := by
  rw [← Phi_p_weylPolyRep_eq A t p lam, ← Phi_pK0_of A t p hp, ← weylClass_def,
    weylClass_fin_three_eq_virtual_diff hlam, map_sub, Phi_pK0_of]; congr 1
  split_ifs <;> [simp; rw [Phi_pK0_of]]
/-- Explicit `d = 3` Schatten-norm formula (`eq:d3-functional` + `eq:schurweyl-norm`). -/
theorem schattenRpow_linCombTensorPower_fin_three {s : ℕ}
    (A : Fin s → Matrix (Fin 3) (Fin 3) ℂ) (t : Fin s → ℂ) (n : ℕ) {p : ℝ} (hp : 0 < p) :
    Matrix.schattenNorm p (linCombTensorPower A t n) ^ p =
      ∑ lam : ActivePartitions 3 n, (spechtDim lam.1 : ℝ) *
        (Phi_p A t p (polyRep_isPolynomialRep (twoRowPolyRep 3
          (detTwistExp 3 (YoungDiagram.ofPartition lam.1))
      ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2)
      ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2)))
          - (if (YoungDiagram.ofPartition lam.1).rowLen 1 -
              (YoungDiagram.ofPartition lam.1).rowLen 2 = 0 then 0 else
            Phi_p A t p (polyRep_isPolynomialRep (twoRowPolyRep 3
              (detTwistExp 3 (YoungDiagram.ofPartition lam.1))
      ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2 + 1)
  ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2 - 1)))))
    := by
  rw [schattenRpow_linCombTensorPower_eq_sum_weyl A t n hp]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [schattenRpowWithCore_weylCore_eq_Phi_p, Phi_p_weyl_fin_three_eq_sub A t hp lam.2]
private abbrev PieriIdx (k r : ℕ) : Type :=
  {κ : ((YoungDiagram.ofPartition (Nat.Partition.indiscrete k)).card + r).Partition //
    (YoungDiagram.ofPartition κ).colLen 0 ≤ 3 ∧ (YoungDiagram.ofPartition κ).InterlacedBy
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete k))}
private theorem colLen_le_two_of_rowLen_two_eq_zero {K : YoungDiagram} (h2 : K.rowLen 2 = 0) :
    K.colLen 0 ≤ 2 := by
  by_contra hlt; have := YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hlt)); omega
private theorem twoRow_interlacedBy_indiscrete {D : YoungDiagram} (k : ℕ) :
    D.InterlacedBy (YoungDiagram.ofPartition (Nat.Partition.indiscrete k)) ↔
      D.rowLen 2 = 0 ∧ D.rowLen 1 ≤ k ∧ k ≤ D.rowLen 0 := by
  let ω := YoungDiagram.ofPartition (Nat.Partition.indiscrete k)
  have hωc : ω.colLen 0 ≤ 1 := YoungDiagram.colLen_ofPartition_indiscrete_le_one k
  have hω0 : ω.rowLen 0 = k := by
    rw [← YoungDiagram.card_eq_rowLen_of_colLen_le_one hωc, YoungDiagram.card_ofPartition]
  rw [YoungDiagram.interlacedBy_iff]; refine ⟨fun h ↦ ?_, fun ⟨h2, h1k, hk0⟩ i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; rw [hω0] at h0
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hωc] at h1
    exact ⟨Nat.eq_zero_of_le_zero h1.1, h0⟩
  · rcases i with _ | i; · rw [hω0]; exact ⟨h1k, hk0⟩
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hωc.trans (by omega)),
        Nat.eq_zero_of_le_zero ((D.rowLen_anti 2 (i + 2) (by omega)).trans h2.le)]
      exact ⟨le_rfl, Nat.zero_le _⟩
private theorem twoRow_pieri_rows {k r : ℕ} (κ : PieriIdx k r) :
    let D := YoungDiagram.ofPartition κ.1
    D.rowLen 2 = 0 ∧ D.rowLen 1 ≤ k ∧ k ≤ D.rowLen 0 ∧ D.card = k + r ∧
      D.card = D.rowLen 0 + D.rowLen 1 := by
  obtain ⟨h2, h1k, hk0⟩ := (twoRow_interlacedBy_indiscrete k).mp κ.2.2
  refine ⟨h2, h1k, hk0, by rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition], ?_⟩
  rw [YoungDiagram.card_eq_sum_range_rowLen _ (colLen_le_two_of_rowLen_two_eq_zero h2),
    Finset.sum_range_succ, Finset.sum_range_one]
private noncomputable def mkPieriIdx {k r : ℕ} (D : YoungDiagram) (hcol : D.colLen 0 ≤ 3)
    (h2 : D.rowLen 2 = 0) (h1k : D.rowLen 1 ≤ k) (hk0 : k ≤ D.rowLen 0)
    (hcard : D.card = k + r) : PieriIdx k r :=
  ⟨D.toPartition (by rw [YoungDiagram.card_ofPartition]; exact hcard), by
    rw [YoungDiagram.ofPartition_toPartition, twoRow_interlacedBy_indiscrete]
    exact ⟨hcol, h2, h1k, hk0⟩⟩
private theorem ofPartition_mkPieriIdx {k r : ℕ} (D : YoungDiagram) (hcol : D.colLen 0 ≤ 3)
    (h2 : D.rowLen 2 = 0) (h1k : D.rowLen 1 ≤ k) (hk0 : k ≤ D.rowLen 0) (hcard : D.card = k + r) :
    YoungDiagram.ofPartition (mkPieriIdx D hcol h2 h1k hk0 hcard).1 = D :=
  YoungDiagram.ofPartition_toPartition (by rw [YoungDiagram.card_ofPartition]; exact hcard)
private theorem pieriTwoRowDiagramBijection (a b : ℕ) (hb : 0 < b) (hba : b ≤ a)
    {ν : YoungDiagram} (hν_col : ν.colLen 0 ≤ 2) (hν0 : ν.rowLen 0 = a)
    (hν1 : ν.rowLen 1 = b) (hν2 : ν.rowLen 2 = 0) (hν_card : ν.card = a + b) :
    ∃ eIdx : PieriIdx a b ≃ Option (PieriIdx (a + 1) (b - 1)),
      ∀ x, (match eIdx x with | none => ν | some κ₂ => YoungDiagram.ofPartition κ₂.1) =
        YoungDiagram.ofPartition x.1 := by
  let κ₀ := mkPieriIdx ν (hν_col.trans (by omega)) hν2 (by omega) (by omega) hν_card
  have hκ₀ : YoungDiagram.ofPartition κ₀.1 = ν := ofPartition_mkPieriIdx ..
  have hκ₁_eq_iff (κ : PieriIdx a b) : κ = κ₀ ↔ (YoungDiagram.ofPartition κ.1).rowLen 1 = b := by
    refine ⟨fun h ↦ by subst h; rw [hκ₀, hν1], fun hb1 ↦ Subtype.ext <|
      YoungDiagram.ofPartition_injective <| by
        obtain ⟨hk2, _, _, _, _⟩ := twoRow_pieri_rows κ; rw [hκ₀]
        refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
        rcases i with _ | _ | i <;> [omega; exact hb1.trans hν1.symm;
          rw [YoungDiagram.rowLen_eq_zero_of_colLen_le ((colLen_le_two_of_rowLen_two_eq_zero
            hk2).trans (by omega)), YoungDiagram.rowLen_eq_zero_of_colLen_le (hν_col.trans
              (by omega))]]⟩
  classical
  let fwd : PieriIdx a b → Option (PieriIdx (a + 1) (b - 1)) := fun κ ↦ if h : κ = κ₀ then none
    else have ⟨hk2, _, _, _, _⟩ := twoRow_pieri_rows κ; have := mt (hκ₁_eq_iff κ).mpr h
      some (mkPieriIdx (YoungDiagram.ofPartition κ.1) κ.2.1 hk2 (by omega) (by omega) (by omega))
  let bwd : Option (PieriIdx (a + 1) (b - 1)) → PieriIdx a b
    | none => κ₀
    | some κ => have ⟨hk2, _, _, _, _⟩ := twoRow_pieri_rows κ
        mkPieriIdx (YoungDiagram.ofPartition κ.1) κ.2.1 hk2 (by omega) (by omega) (by omega)
  refine ⟨⟨fwd, bwd, fun κ ↦ ?_, ?_⟩, fun x ↦ ?_⟩
  · by_cases h : κ = κ₀; · subst h; simp [fwd, bwd]
    · simp only [fwd, h, ↓reduceDIte, bwd]
      exact Subtype.ext (YoungDiagram.ofPartition_injective (by simp [ofPartition_mkPieriIdx]))
  · rintro (_ | κ); · simp [fwd, bwd]
    · have hne : bwd (some κ) ≠ κ₀ := fun heq ↦ by
        have hb1 := (hκ₁_eq_iff _).mp heq; simp only [bwd, ofPartition_mkPieriIdx] at hb1
        obtain ⟨_, _, _, _, _⟩ := twoRow_pieri_rows κ; omega
      simp only [bwd, fwd, hne, ↓reduceDIte]; congr 1
      exact Subtype.ext (YoungDiagram.ofPartition_injective (by simp [ofPartition_mkPieriIdx]))
  · by_cases h : x = κ₀; · subst h; simp [fwd, hκ₀]
    · simp [fwd, h, ofPartition_mkPieriIdx]
private theorem twoRowConcreteEquivOfPieri (m a b : ℕ) {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 3)
    (hm : m = detTwistExp 3 μ) (ha : a = μ.rowLen 0 - μ.rowLen 2)
    (hb_eq : b = μ.rowLen 1 - μ.rowLen 2) (hb : 0 < b) :
    Nonempty (Representation.Equiv (twoRowRep 3 m a b)
      ((TauCeti.weylRepOfShape ℂ 3 μ).prod (twoRowRep 3 m (a + 1) (b - 1)))) := by
  subst hm; let ν := reducedDiagram 3 μ; have hνc := reducedDiagram_colLen_le 3 μ
  have hba : b ≤ a := by have := μ.rowLen_anti 0 1 (by omega); omega
  have hν0 : ν.rowLen 0 = a := by rw [ha, rowLen_reducedDiagram μ (by decide)]; simp
  have hν1 : ν.rowLen 1 = b := by rw [hb_eq, rowLen_reducedDiagram μ (by decide)]; simp
  have hν2 : ν.rowLen 2 = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le hνc
  have hν_card : ν.card = a + b := by rw [YoungDiagram.card_eq_sum_range_rowLen _ hνc,
    Finset.sum_range_succ, Finset.sum_range_one, hν0, hν1]
  let eSym (k : ℕ) : (TauCeti.symPowerRep ℂ 3 k).Equiv (TauCeti.weylRepOfShape ℂ 3
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete k))) :=
    (symPowerRepEquivOfEq (YoungDiagram.card_ofPartition _).symm).trans
      (TauCeti.weylRepOfShapeEquivSymPowerRep ℂ 3 _
        (YoungDiagram.colLen_ofPartition_indiscrete_le_one k)).symm
  obtain ⟨ep₁⟩ := TauCeti.nonempty_equiv_tprod_weylRepOfShape_symPowerRep 3 b
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete a))
  obtain ⟨ep₂⟩ := TauCeti.nonempty_equiv_tprod_weylRepOfShape_symPowerRep 3 (b - 1)
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete (a + 1)))
  obtain ⟨eIdx, hmatch⟩ := pieriTwoRowDiagramBijection a b hb hba hνc hν0 hν1 hν2 hν_card
  refine TauCeti.IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (isPolynomialRep_twoRowRep 3 _ a b).isRationalRep (isPolynomialRep_prod
      (TauCeti.isPolynomialRep_weylRepOfShape 3 μ)
      (isPolynomialRep_twoRowRep 3 _ (a + 1) (b - 1))).isRationalRep fun t ↦ ?_
  have hc1 := congrFun (Representation.char_iso ((repEquivTprod (eSym a) (.refl _)).trans ep₁))
    (TauCeti.diagGL t)
  have hc2 := congrFun (Representation.char_iso ((repEquivTprod (eSym (a + 1)) (.refl _)).trans
    ep₂)) (TauCeti.diagGL t)
  let cW (D : YoungDiagram) : ℂ := (TauCeti.weylRepOfShape ℂ 3 D).character (TauCeti.diagGL t)
  have hsplit : (∑ κ : PieriIdx a b, cW (YoungDiagram.ofPartition κ.1)) =
      cW ν + ∑ κ₂ : PieriIdx (a + 1) (b - 1), cW (YoungDiagram.ofPartition κ₂.1) := by
    classical
    rw [Fintype.sum_equiv eIdx _ (Option.elim · (cW ν) fun κ₂ ↦
        cW (YoungDiagram.ofPartition κ₂.1)) fun κ ↦ by rw [← hmatch κ]; cases eIdx κ <;> rfl,
      Fintype.sum_option]; rfl
  obtain ⟨eWeyl⟩ := nonempty_equiv_weylRepOfShape_detPower_tprod hμ
  have hfin (u v : ℕ) := ((TauCeti.isPolynomialRep_symPowerRep 3 u).tprod
    (TauCeti.isPolynomialRep_symPowerRep 3 v)).finite
  have := (TauCeti.isPolynomialRep_weylRepOfShape 3 μ).finite; have := hfin a b
  have := (TauCeti.isPolynomialRep_weylRepOfShape 3 ν).finite; have := hfin (a + 1) (b - 1)
  have := (isPolynomialRep_twoRowRep 3 (detTwistExp 3 μ) (a + 1) (b - 1)).finite
  rw [Representation.char_tensor, Pi.mul_apply, hc1, Representation.char_prod,
    Representation.char_tensor, Pi.mul_apply, hc2, Representation.char_directSum,
    Representation.char_directSum]
  change _ * ∑ κ : PieriIdx a b, cW (YoungDiagram.ofPartition κ.1) = cW μ + _ * _
  rw [hsplit, show cW μ = (TauCeti.weylRepOfShape ℂ 3 μ).character (TauCeti.diagGL t) from rfl,
    congrFun (Representation.char_iso eWeyl) (TauCeti.diagGL t), Representation.char_tensor,
    Pi.mul_apply]; dsimp only [cW]; ring
private noncomputable def repEquivProd {d : ℕ} {V₁ V₂ W₁ W₂ : Type*} [AddCommGroup V₁]
    [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] {ρ₁ : Representation ℂ (GL (Fin d) ℂ) V₁}
    {ρ₂ : Representation ℂ (GL (Fin d) ℂ) V₂} {σ₁ : Representation ℂ (GL (Fin d) ℂ) W₁}
    {σ₂ : Representation ℂ (GL (Fin d) ℂ) W₂} (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) :
    (ρ₁.prod ρ₂).Equiv (σ₁.prod σ₂) :=
  Representation.Equiv.mk (LinearEquiv.prodCongr e₁.toLinearEquiv e₂.toLinearEquiv) fun g ↦
    LinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext
      (by simpa [LinearEquiv.prodCongr_apply] using LinearMap.congr_fun (e₁.isIntertwining' g) v₁)
      (by simpa [LinearEquiv.prodCongr_apply] using LinearMap.congr_fun (e₂.isIntertwining' g) v₂)
private noncomputable def twoRowPolyRepConcreteEquiv (d m u v : ℕ) :
    Representation.Equiv (twoRowPolyRep d m u v).obj.ρ (twoRowRep d m u v) :=
  have hS (k : ℕ) : Representation.Equiv (symPowerPolyRep d k).obj.ρ
      (TauCeti.symPowerRep ℂ d k) := by
    rw [symPowerPolyRep_eq_concrete (Int.natCast_nonneg k)]; exact .refl _
  have hobj : Representation.Equiv (twoRowPolyRep d m u v).obj.ρ
      (Representation.tprod (detPowerPolyRep d m).obj.ρ
        (Representation.tprod (symPowerPolyRep d u).obj.ρ (symPowerPolyRep d v).obj.ρ)) :=
    repEquivOfEq <| by
      ext g z
      change (((detPowerPolyRep d m).obj ⊗ ((symPowerPolyRep d u).obj ⊗
        (symPowerPolyRep d v).obj) : FDRep ℂ (GL (Fin d) ℂ)).ρ g z) = _
      rw [FDRep.tensor_ρ, FDRep.tensor_ρ]; rfl
  hobj.trans (repEquivTprod (repEquivOfEq rfl) (repEquivTprod (hS u) (hS v)))
/-- Equivalence between `twoRowPolyRep d m u v` and the concrete `GL(d, ℂ)` tensor representation
`det^m ⊗ (Sym^u ⊗ Sym^v)` (`twoRowRep d m u v`). -/
theorem nonempty_equiv_twoRowPolyRep (d m u v : ℕ) :
    Nonempty (Representation.Equiv (twoRowPolyRep d m u v).obj.ρ (twoRowRep d m u v)) :=
  ⟨twoRowPolyRepConcreteEquiv d m u v⟩
/-- **Pieri orthogonal-summand decomposition in `PolyRep 3` (`L663–667`)**. -/
theorem nonempty_iso_twoRowPolyRep_fin_three_of_pieri {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 3)
    (hb : 0 < μ.rowLen 1 - μ.rowLen 2) :
    Nonempty (twoRowPolyRep 3 (detTwistExp 3 μ) (μ.rowLen 0 - μ.rowLen 2)
        (μ.rowLen 1 - μ.rowLen 2) ≅
      weylPolyRep 3 μ ⊞ twoRowPolyRep 3 (detTwistExp 3 μ)
        (μ.rowLen 0 - μ.rowLen 2 + 1) (μ.rowLen 1 - μ.rowLen 2 - 1)) := by
  let m := detTwistExp 3 μ; let a := μ.rowLen 0 - μ.rowLen 2; let b := μ.rowLen 1 - μ.rowLen 2
  obtain ⟨ePieri⟩ := twoRowConcreteEquivOfPieri m a b hμ rfl rfl rfl hb
  have eAll := (twoRowPolyRepConcreteEquiv 3 m a b).trans <| ePieri.trans <| (repEquivProd
    (weylPolyRep_equiv 3 μ).symm (twoRowPolyRepConcreteEquiv 3 m (a + 1) (b - 1)).symm).trans
    (biprodRepEquiv (weylPolyRep 3 μ) (twoRowPolyRep 3 m (a + 1) (b - 1)))
  exact ⟨(polyRepProp 3).isoMk (LinearEquiv.toFDRepIso eAll.toLinearEquiv fun g x ↦
    LinearMap.congr_fun (eAll.isIntertwining' g) x)⟩
/-- Specialization of `nonempty_iso_twoRowPolyRep_fin_three_of_pieri` to
`lam : ActivePartitions 3 n`. -/
theorem nonempty_iso_twoRowPolyRep_activePartition_fin_three_of_pieri {n : ℕ}
    (lam : ActivePartitions 3 n) (hb : 0 < (YoungDiagram.ofPartition lam.1).rowLen 1 -
      (YoungDiagram.ofPartition lam.1).rowLen 2) :
    Nonempty (twoRowPolyRep 3 (detTwistExp 3 (YoungDiagram.ofPartition lam.1))
      ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2)
      ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2) ≅
      weylPolyRep 3 (YoungDiagram.ofPartition lam.1) ⊞ twoRowPolyRep 3
        (detTwistExp 3 (YoungDiagram.ofPartition lam.1))
      ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2 + 1)
  ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2 - 1)) :=
  nonempty_iso_twoRowPolyRep_fin_three_of_pieri lam.2 hb
private theorem core_inner_eq_zero_of_re_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : InnerProductSpace.Core ℂ V) {x : V} (h : (c.inner x x).re = 0) : c.inner x x = 0 :=
  Complex.ext h <| by
    have him := congrArg Complex.im (c.conj_inner_symm x x)
    simp only [Complex.conj_im, Complex.zero_im] at him ⊢; linarith
private theorem exists_unitaryEquiv_twoRowConcrete_aux {m a b : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ 3) (hm : m = detTwistExp 3 μ) (ha : a = μ.rowLen 0 - μ.rowLen 2)
    (hb_eq : b = μ.rowLen 1 - μ.rowLen 2) (hb : 0 < b)
    (c₂ : InnerProductSpace.Core ℂ (TwoRowSpace 3 (a + 1) (b - 1)))
    (hc₂ : IsUnitaryCore (twoRowRep 3 m (a + 1) (b - 1)) c₂)
    (cW : InnerProductSpace.Core ℂ (TwoRowSpace 3 a b))
    (hcW : IsUnitaryCore (twoRowRep 3 m a b) cW) :
    ∃ u : ((TauCeti.weylModuleOfShape ℂ 3 μ).toSubmodule ×
        TwoRowSpace 3 (a + 1) (b - 1)) ≃ₗ[ℂ] TwoRowSpace 3 a b,
      (∀ x y, cW.inner (u x) (u y) = (weylCore 3 μ).inner x.1 y.1 + c₂.inner x.2 y.2) ∧
      (∀ (v₁ : (TauCeti.weylModuleOfShape ℂ 3 μ).toSubmodule)
        (v₂ : TwoRowSpace 3 (a + 1) (b - 1)), cW.inner (u (v₁, 0)) (u (0, v₂)) = 0) ∧
      (∀ U : Matrix.unitaryGroup (Fin 3) ℂ, (u : _ →ₗ[ℂ] _) ∘ₗ
        ((TauCeti.weylRepOfShape ℂ 3 μ).prod
          (twoRowRep 3 m (a + 1) (b - 1))) (Unitary.toUnits U) =
        twoRowRep 3 m a b (Unitary.toUnits U) ∘ₗ (u : _ →ₗ[ℂ] _)) := by
  let V₁ := (TauCeti.weylModuleOfShape ℂ 3 μ).toSubmodule; let V₂ := TwoRowSpace 3 (a + 1) (b - 1)
  let ρ₁ := TauCeti.weylRepOfShape ℂ 3 μ; let ρ₂ := twoRowRep 3 m (a + 1) (b - 1)
  obtain ⟨ePieri⟩ := twoRowConcreteEquivOfPieri m a b hμ hm ha hb_eq hb
  let cProd : InnerProductSpace.Core ℂ (V₁ × V₂) :=
    { inner := fun x y ↦ (weylCore 3 μ).inner x.1 y.1 + c₂.inner x.2 y.2,
      conj_inner_symm := fun _ _ ↦ by
        rw [map_add, (weylCore 3 μ).conj_inner_symm, c₂.conj_inner_symm],
      re_inner_nonneg := fun x ↦
        add_nonneg ((weylCore 3 μ).re_inner_nonneg x.1) (c₂.re_inner_nonneg x.2),
      definite := fun x hx ↦ by
        have hre := congrArg Complex.re hx; simp only [Complex.add_re, Complex.zero_re] at hre
        have h1 := (weylCore 3 μ).re_inner_nonneg x.1; have h2 := c₂.re_inner_nonneg x.2
        simp only [RCLike.re_to_complex] at h1 h2; exact Prod.ext
          ((weylCore 3 μ).definite x.1 (core_inner_eq_zero_of_re_eq_zero _ (by linarith)))
          (c₂.definite x.2 (core_inner_eq_zero_of_re_eq_zero _ (by linarith))),
      add_left := fun _ _ _ ↦ by dsimp; rw [(weylCore 3 μ).add_left, c₂.add_left]; ring,
      smul_left := fun _ _ _ ↦ by dsimp; rw [(weylCore 3 μ).smul_left, c₂.smul_left]; ring }
  have hcProd : IsUnitaryCore (ρ₁.prod ρ₂) cProd := (isUnitaryCore_iff _ _).mpr fun U x y ↦
    congrArg₂ (· + ·) ((isUnitaryCore_iff ρ₁ (weylCore 3 μ)).mp (isUnitaryCore_weylCore 3 μ) U
      x.1 y.1) ((isUnitaryCore_iff ρ₂ c₂).mp hc₂ U x.2 y.2)
  obtain ⟨u, hu_inner, hu_inter⟩ := unitaryEquiv_of_intertwining (isPolynomialRep_prod
    (TauCeti.isPolynomialRep_weylRepOfShape 3 μ) (isPolynomialRep_twoRowRep 3 m (a + 1) (b - 1)))
    (isPolynomialRep_twoRowRep 3 m a b) cProd hcProd cW hcW ePieri.symm.toLinearEquiv
    fun U ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun (ePieri.symm.isIntertwining' _) x
  refine ⟨u, hu_inner, fun v₁ v₂ ↦ ?_, hu_inter⟩
  rw [hu_inner (v₁, 0) (0, v₂)]; change (weylCore 3 μ).inner v₁ 0 + c₂.inner 0 v₂ = 0
  rw [weylCore_inner, map_zero,
    show c₂.inner (0 : V₂) v₂ = 0 by simpa using c₂.smul_left 0 v₂ 0, add_zero]
/-- Exact `U(3)`-unitary orthogonal direct-sum equivalence (`L663–667`). -/
theorem exists_unitaryEquiv_twoRowConcrete_fin_three_of_pieri {n : ℕ} (lam : ActivePartitions 3 n)
    (hb : 0 < (YoungDiagram.ofPartition lam.1).rowLen 1 -
      (YoungDiagram.ofPartition lam.1).rowLen 2)
    (c₂ : InnerProductSpace.Core ℂ (TwoRowSpace 3
      ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2 + 1)
    ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2 - 1)))
    (hc₂ : IsUnitaryCore (twoRowRep 3 (detTwistExp 3 (YoungDiagram.ofPartition lam.1))
      ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2 + 1)
      ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2 - 1))
      c₂)
    (cW : InnerProductSpace.Core ℂ (TwoRowSpace 3
      ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2)
      ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2)))
    (hcW : IsUnitaryCore (twoRowRep 3 (detTwistExp 3 (YoungDiagram.ofPartition lam.1))
      ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2)
    ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2)) cW) :
    ∃ u : ((TauCeti.weylModuleOfShape ℂ 3 (YoungDiagram.ofPartition lam.1)).toSubmodule ×
        TwoRowSpace 3
      ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2 + 1)
    ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2 - 1))
        ≃ₗ[ℂ] TwoRowSpace 3
        ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2)
        ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2),
      (∀ x y, cW.inner (u x) (u y) =
        (weylCore 3 (YoungDiagram.ofPartition lam.1)).inner x.1 y.1 + c₂.inner x.2 y.2) ∧
      (∀ (v₁ : (TauCeti.weylModuleOfShape ℂ 3 (YoungDiagram.ofPartition lam.1)).toSubmodule)
        (v₂ : TwoRowSpace 3
      ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2 + 1)
    ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2 - 1)),
        cW.inner (u (v₁, 0)) (u (0, v₂)) = 0) ∧
      (∀ U : Matrix.unitaryGroup (Fin 3) ℂ, (u : _ →ₗ[ℂ] _) ∘ₗ
        ((TauCeti.weylRepOfShape ℂ 3 (YoungDiagram.ofPartition lam.1)).prod
          (twoRowRep 3 (detTwistExp 3 (YoungDiagram.ofPartition lam.1))
      ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2 + 1)
    ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2 - 1)))
          (Unitary.toUnits U) =
        twoRowRep 3 (detTwistExp 3 (YoungDiagram.ofPartition lam.1))
          ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2)
          ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2)
          (Unitary.toUnits U) ∘ₗ (u : _ →ₗ[ℂ] _)) :=
  exists_unitaryEquiv_twoRowConcrete_aux lam.2 rfl rfl rfl hb c₂ hc₂ cW hcW
/-- Non-vacuity corollary for `exists_unitaryEquiv_twoRowConcrete_fin_three_of_pieri`, exhibiting
`U(3)`-unitary cores together with a `U(3)`-intertwining orthogonal direct-sum equivalence. -/
theorem exists_cores_and_unitaryEquiv_twoRowConcrete_fin_three_of_pieri {n : ℕ}
    (lam : ActivePartitions 3 n) (hb : 0 < (YoungDiagram.ofPartition lam.1).rowLen 1 -
      (YoungDiagram.ofPartition lam.1).rowLen 2) :
    ∃ (c₂ : InnerProductSpace.Core ℂ (TwoRowSpace 3
      ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2 + 1)
    ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2 - 1)))
      (cW : InnerProductSpace.Core ℂ (TwoRowSpace 3
        ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2)
        ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2))),
      IsUnitaryCore (twoRowRep 3 (detTwistExp 3 (YoungDiagram.ofPartition lam.1))
      ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2 + 1)
      ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2 - 1))
        c₂ ∧
      IsUnitaryCore (twoRowRep 3 (detTwistExp 3 (YoungDiagram.ofPartition lam.1))
        ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2)
    ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2)) cW ∧
      ∃ u : ((TauCeti.weylModuleOfShape ℂ 3 (YoungDiagram.ofPartition lam.1)).toSubmodule ×
          TwoRowSpace 3
      ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2 + 1)
    ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2 - 1))
          ≃ₗ[ℂ] TwoRowSpace 3
          ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2)
      ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2),
        (∀ x y, cW.inner (u x) (u y) =
          (weylCore 3 (YoungDiagram.ofPartition lam.1)).inner x.1 y.1 + c₂.inner x.2 y.2) ∧
        (∀ (v₁ : (TauCeti.weylModuleOfShape ℂ 3 (YoungDiagram.ofPartition lam.1)).toSubmodule)
          (v₂ : TwoRowSpace 3
      ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2 + 1)
    ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2 - 1)),
          cW.inner (u (v₁, 0)) (u (0, v₂)) = 0) ∧
        (∀ U : Matrix.unitaryGroup (Fin 3) ℂ, (u : _ →ₗ[ℂ] _) ∘ₗ
          ((TauCeti.weylRepOfShape ℂ 3 (YoungDiagram.ofPartition lam.1)).prod
            (twoRowRep 3 (detTwistExp 3 (YoungDiagram.ofPartition lam.1))
        ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2 + 1)
      ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2 - 1)))
            (Unitary.toUnits U) =
          twoRowRep 3 (detTwistExp 3 (YoungDiagram.ofPartition lam.1))
            ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2)
            ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2)
            (Unitary.toUnits U) ∘ₗ (u : _ →ₗ[ℂ] _)) := by
  let μ := YoungDiagram.ofPartition lam.1; let m := detTwistExp 3 μ
  let a := μ.rowLen 0 - μ.rowLen 2; let b := μ.rowLen 1 - μ.rowLen 2
  obtain ⟨c₂, hc₂⟩ := exists_isUnitaryCore (isPolynomialRep_twoRowRep 3 m (a + 1) (b - 1))
  obtain ⟨cW, hcW⟩ := exists_isUnitaryCore (isPolynomialRep_twoRowRep 3 m a b)
  obtain ⟨u, hu_inner, hu_orth, hu_inter⟩ :=
    exists_unitaryEquiv_twoRowConcrete_fin_three_of_pieri lam hb c₂ hc₂ cW hcW
  exact ⟨c₂, cW, hc₂, hcW, u, hu_inner, hu_orth, hu_inter⟩
end DimensionsTwoAndThree

end Papers.arxiv_2609_04341
