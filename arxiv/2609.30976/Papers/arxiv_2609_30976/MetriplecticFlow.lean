module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Frédéric
   Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand Djiadeu Ngaha, Nozah Mba Frankel,
   "Geometric Dissipation Structures and the Koszul Form", arXiv:2609.30976,
   https://arxiv.org/abs/2609.30976. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.30976/README.md.
-/

public import Papers.arxiv_2609_30976.CoadjointAndLibermann
public import Papers.arxiv_2609_30976.KoszulLegendre

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Metriplectic Dissipation Flow and Libermann Transversality on `ℍ`

Under standard Lean axioms, this module formalizes Section 4 (`\label{sec4}`, `\label{tho2}`,
lines 848–932) and Section 5 Part 2 (`\label{sec5}`, `\label{tho3}` part 2, lines 951, 1054–1082)
of Prosper Rosaire Mama Assandje, Frédéric Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand
Djiadeu Ngaha, and Nozah Mba Frankel, *"Geometric Dissipation Structures and the Koszul Form"*
(`arXiv:2609.30976v1`), on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
* Dissipative metriplectic vector field `metriplecticVectorComplex` / `metriplecticVectorField`,
  sign-flipped generator `sl2Flip₂`, exact Koszul Hessian–Euler contraction
  `koszulHessianMatrix_mulVec_coords`, and Fisher–Souriau metric-bracket remark.
* Poincaré Riemannian metric `poincareMetric`, exact gradient-flow identification with
  `upperHalfPlaneMomentMap · (sl2Flip₂ β)`, and Poincaré orthogonality to the Hamiltonian field
  `sl2FundamentalComplex (sl2Flip₂ β)`.
* Unique equilibrium `metriplecticEquilibrium` in `ℍ` for `β ∈ koszulCone`, exact global Riccati
  ODE flow `metriplecticFlow` on `β ∈ koszulUpperCone` with exponential convergence to
  `metriplecticEquilibrium`, and strict Lyapunov monotonicity on `ℍ \ {z_eq(β)}`.
* Injectivity of `dJ_z`, exact transversality of `metriplecticVectorField β` to
  `poincarePointFoliation` on `ℍ \ {z_eq(β)}`, tangency to `poincareFullFoliation`, and the
  equilibrium erratum counterexample (`libermann_transversality_erratum_counterexample`).

## Source correspondence & errata
`Manuscript1.tex` (`arXiv:2609.30976v1`, `\label{sec4}` `\label{tho2}` and `\label{sec5}`
`\label{tho3}` Part 2). Errata: (1) At lines 905–927, the real Hessian contraction
`fisherSouriauMatrix β *ᵥ sl2CoordEquiv β = (1 / q) • ![β₀, -β₁, -β₂]` yields a real vector
without the factor `2 i` and with opposite sign on `β₃` (`fisherSouriau_contraction_complex`);
(2) at lines 951 and 1075, `X_S(β, z)` vanishes at the unique equilibrium `z_eq(β) ∈ ℍ`, so
strict transversality to `poincarePointFoliation` holds precisely on `ℍ \ {z_eq(β)}`
(`libermann_transversality_erratum_counterexample`).
-/

public section
noncomputable section
namespace Papers.arxiv_2609_30976
open Bundle Complex Filter Function Matrix Module Set TauCeti Topology UpperHalfPlane
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator MatrixGroups Topology UpperHalfPlane
attribute [local instance] Matrix.linftyOpTopologicalSpace
local notation "sl2R" => LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

/-! ### 1. Dissipative vector field, sign-flipped generator, and Koszul Hessian–Euler identity -/

/-- Sign flip `sl2Flip₂(β) = (β₁, -β₂, β₃)` in the `sl(2, ℝ)` basis `(α₁, α₂, α₃)`. -/
def sl2Flip₂ (β : sl2R) : sl2R :=
  sl2CoordEquiv.symm ![sl2CoordEquiv β 0, -sl2CoordEquiv β 1, sl2CoordEquiv β 2]
theorem sl2Flip₂_def (β : sl2R) :
    sl2Flip₂ β = sl2CoordEquiv.symm ![sl2CoordEquiv β 0, -sl2CoordEquiv β 1, sl2CoordEquiv β 2] :=
  (rfl)
theorem sl2CoordEquiv_sl2Flip₂_zero (β : sl2R) :
    sl2CoordEquiv (sl2Flip₂ β) 0 = sl2CoordEquiv β 0 := by
  rw [sl2Flip₂_def, LinearEquiv.apply_symm_apply]; rfl
theorem sl2CoordEquiv_sl2Flip₂_one (β : sl2R) :
    sl2CoordEquiv (sl2Flip₂ β) 1 = -sl2CoordEquiv β 1 := by
  rw [sl2Flip₂_def, LinearEquiv.apply_symm_apply]; rfl
theorem sl2CoordEquiv_sl2Flip₂_two (β : sl2R) :
    sl2CoordEquiv (sl2Flip₂ β) 2 = sl2CoordEquiv β 2 := by
  rw [sl2Flip₂_def, LinearEquiv.apply_symm_apply]; rfl
@[simp] theorem sl2Flip₂_sl2Flip₂ (β : sl2R) : sl2Flip₂ (sl2Flip₂ β) = β := by
  apply sl2CoordEquiv.injective; ext i; fin_cases i
  · exact (sl2CoordEquiv_sl2Flip₂_zero _).trans (sl2CoordEquiv_sl2Flip₂_zero β)
  · change sl2CoordEquiv (sl2Flip₂ (sl2Flip₂ β)) 1 = sl2CoordEquiv β 1
    rw [sl2CoordEquiv_sl2Flip₂_one, sl2CoordEquiv_sl2Flip₂_one, neg_neg]
  · exact (sl2CoordEquiv_sl2Flip₂_two _).trans (sl2CoordEquiv_sl2Flip₂_two β)
theorem sl2ConeQuad_sl2Flip₂ (β : sl2R) : sl2ConeQuad (sl2Flip₂ β) = sl2ConeQuad β := by
  rw [sl2ConeQuad_apply, sl2ConeQuad_apply, sl2CoordEquiv_sl2Flip₂_zero,
    sl2CoordEquiv_sl2Flip₂_one, sl2CoordEquiv_sl2Flip₂_two, neg_sq]
theorem mem_koszulCone_sl2Flip₂_iff {β : sl2R} :
    sl2Flip₂ β ∈ koszulCone ↔ β ∈ koszulCone := by
  rw [mem_koszulCone_iff, mem_koszulCone_iff, sl2ConeQuad_sl2Flip₂]
theorem mem_koszulUpperCone_sl2Flip₂_iff {β : sl2R} :
    sl2Flip₂ β ∈ koszulUpperCone ↔ β ∈ koszulUpperCone := by
  rw [mem_koszulUpperCone_iff, mem_koszulUpperCone_iff, sl2ConeQuad_sl2Flip₂,
    sl2CoordEquiv_sl2Flip₂_zero]
theorem mem_koszulCone_of_mem_koszulUpperCone {β : sl2R} (hβ : β ∈ koszulUpperCone) :
    β ∈ koszulCone :=
  mem_koszulCone_iff.mpr (mem_koszulUpperCone_iff.mp hβ).1

/-- Complex coordinate expression of the dissipative metriplectic vector field
`X_S(β, z) = (2 i / (β₁² - β₂² - β₃²)) (β₁ (1 + z²) - 2 β₂ z + β₃ (1 - z²))`. -/
def metriplecticVectorComplex (β : sl2R) (z : ℂ) : ℂ :=
  (2 * Complex.I / (sl2ConeQuad β : ℂ)) *
    ((sl2CoordEquiv β 0 : ℂ) * (1 + z ^ 2) - 2 * (sl2CoordEquiv β 1 : ℂ) * z +
      (sl2CoordEquiv β 2 : ℂ) * (1 - z ^ 2))
@[simp] theorem metriplecticVectorComplex_apply (β : sl2R) (z : ℂ) :
    metriplecticVectorComplex β z =
      (2 * Complex.I / (sl2ConeQuad β : ℂ)) *
        ((sl2CoordEquiv β 0 : ℂ) * (1 + z ^ 2) - 2 * (sl2CoordEquiv β 1 : ℂ) * z +
          (sl2CoordEquiv β 2 : ℂ) * (1 - z ^ 2)) := (rfl)

/-- Dissipative metriplectic vector field `X_S(β)` on the Poincaré upper half-plane `ℍ`. -/
def metriplecticVectorField (β : sl2R) (z : ℍ) : TangentSpace 𝓘(ℝ, ℂ) z :=
  metriplecticVectorComplex β (z : ℂ)
theorem metriplecticVectorField_def (β : sl2R) (z : ℍ) :
    metriplecticVectorField β z = metriplecticVectorComplex β (z : ℂ) := (rfl)

private theorem sl2FundamentalComplex_basis_zero (z : ℍ) :
    sl2FundamentalComplex (sl2BasisVec 0) z = 1 + (z : ℂ) ^ 2 := by
  simp only [sl2FundamentalComplex_apply, coe_sl2BasisVec, sl2BasisMat_zero, mat2_apply_00,
    mat2_apply_01, mat2_apply_10, mat2_apply_11]; push_cast; ring
private theorem sl2FundamentalComplex_basis_one (z : ℍ) :
    sl2FundamentalComplex (sl2BasisVec 1) z = 2 * (z : ℂ) := by
  simp only [sl2FundamentalComplex_apply, coe_sl2BasisVec, sl2BasisMat_one, mat2_apply_00,
    mat2_apply_01, mat2_apply_10, mat2_apply_11]; push_cast; ring
private theorem sl2FundamentalComplex_basis_two (z : ℍ) :
    sl2FundamentalComplex (sl2BasisVec 2) z = 1 - (z : ℂ) ^ 2 := by
  simp only [sl2FundamentalComplex_apply, coe_sl2BasisVec, sl2BasisMat_two, mat2_apply_00,
    mat2_apply_01, mat2_apply_10, mat2_apply_11]; push_cast; ring
private theorem sl2FundamentalComplex_eq_coords (A : sl2R) (z : ℍ) :
    sl2FundamentalComplex A z =
      (sl2CoordEquiv A 0 : ℂ) * (1 + (z : ℂ) ^ 2) + 2 * (sl2CoordEquiv A 1 : ℂ) * (z : ℂ) +
        (sl2CoordEquiv A 2 : ℂ) * (1 - (z : ℂ) ^ 2) := by
  have hA : A = ∑ i : Fin 3, sl2CoordEquiv A i • sl2BasisVec i := by
    rw [← sl2CoordEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  have hmat : A.1 = sl2CoordEquiv A 0 • sl2BasisMat 0 + sl2CoordEquiv A 1 • sl2BasisMat 1 +
      sl2CoordEquiv A 2 • sl2BasisMat 2 := by
    conv_lhs => rw [hA]
    rw [Fin.sum_univ_three]
    change (sl2CoordEquiv A 0 • (sl2BasisVec 0).1 + sl2CoordEquiv A 1 • (sl2BasisVec 1).1 +
      sl2CoordEquiv A 2 • (sl2BasisVec 2).1) = _
    simp only [coe_sl2BasisVec]
  rw [sl2FundamentalComplex_apply, hmat]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sl2BasisMat_zero, sl2BasisMat_one,
    sl2BasisMat_two, mat2_apply_00, mat2_apply_01, mat2_apply_10, mat2_apply_11]
  push_cast; ring

/-- Exact factorization `X_S(β, z) = (2 i / q(β)) X_{sl2Flip₂ β}(z)` in terms of the fundamental
`sl(2, ℝ)` vector field. -/
theorem metriplecticVectorComplex_eq_mul_sl2FundamentalComplex (β : sl2R) (z : ℍ) :
    metriplecticVectorComplex β (z : ℂ) =
      (2 * Complex.I / (sl2ConeQuad β : ℂ)) * sl2FundamentalComplex (sl2Flip₂ β) z := by
  rw [metriplecticVectorComplex_apply, sl2FundamentalComplex_eq_coords]
  simp only [sl2CoordEquiv_sl2Flip₂_zero, sl2CoordEquiv_sl2Flip₂_one, sl2CoordEquiv_sl2Flip₂_two]
  push_cast; ring

/-- Metriplectic evolution identity `{z, H} + (z, S) = (z, S)` since `{z, H} = 0`. -/
theorem metriplectic_total_rhs_eq_dissipative (β : sl2R) (z : ℍ) :
    poincareComplexCoordBracket poincareCasimirHamiltonian z +
      metriplecticVectorComplex β (z : ℂ) = metriplecticVectorComplex β (z : ℂ) := by
  rw [poincareComplexCoordBracket_poincareCasimirHamiltonian, zero_add]

private theorem hasDerivAt_neg_koszulPotential_ray {β : sl2R} (hβ : β ∈ koszulCone) (i : Fin 3) :
    HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ (fun x ↦ -koszulPotential 0 x) (t • β) (sl2BasisVec i))
      (hessianBilinForm (fun x ↦ -koszulPotential 0 x) β β (sl2BasisVec i)) 1 := by
  have hcd_fd : ContDiffOn ℝ ∞ (fderiv ℝ (fun x ↦ -koszulPotential 0 x)) koszulCone :=
    (contDiffOn_koszulPotential 0).neg.fderiv_of_isOpen isOpen_koszulCone (m := ∞) (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun x ↦ -koszulPotential 0 x)) β :=
    (hcd_fd.contDiffAt (isOpen_koszulCone.mem_nhds hβ)).differentiableAt (by simp)
  let ray : ℝ →L[ℝ] sl2R := (1 : ℝ →L[ℝ] ℝ).smulRight β
  have hfd : HasFDerivAt (fderiv ℝ (fun x ↦ -koszulPotential 0 x))
      (fderiv ℝ (fderiv ℝ (fun x ↦ -koszulPotential 0 x)) β) (ray 1) := by
    simpa [ray] using hdiff.hasFDerivAt
  have hcomp := (hfd.comp (1 : ℝ) ray.hasFDerivAt).clm_apply
    (hasFDerivAt_const (sl2BasisVec i) (1 : ℝ))
  simpa [ray, hessianBilinForm_apply] using hcomp.hasDerivAt

/-- Exact Euler radial identity `Hess(Φ)(β) *ᵥ β = (1 / q(β)) • ![-β₁, β₂, β₃]` on `koszulCone`. -/
theorem koszulHessianMatrix_mulVec_coords {β : sl2R} (hβ : β ∈ koszulCone) :
    koszulHessianMatrix β *ᵥ sl2CoordEquiv β =
      (1 / sl2ConeQuad β) • ![-sl2CoordEquiv β 0, sl2CoordEquiv β 1, sl2CoordEquiv β 2] := by
  have hq : 0 < sl2ConeQuad β := mem_koszulCone_iff.mp hβ
  have hs : 0 < Real.sqrt (sl2ConeQuad β) := Real.sqrt_pos.mpr hq
  have hsymm := (isHessianMetric_neg_koszulPotential 0).isSymm hβ
  have hvec (i : Fin 3) : (koszulHessianMatrix β *ᵥ sl2CoordEquiv β) i =
      -hessianBilinForm (fun x ↦ -koszulPotential 0 x) β β (sl2BasisVec i) := by
    rw [Matrix.mulVec, dotProduct]
    have hsum : ∑ j : Fin 3, koszulHessianMatrix β i j * sl2CoordEquiv β j =
        -(∑ j : Fin 3, sl2CoordEquiv β j •
          hessianBilinForm (fun x ↦ -koszulPotential 0 x) β (sl2BasisVec j) (sl2BasisVec i)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← neg_neg (koszulHessianMatrix β i j), ← fisherSouriauMatrix_apply,
        ← hessianBilinForm_neg_koszulPotential_basis hβ 0 i j,
        hsymm.eq (sl2BasisVec i) (sl2BasisVec j), smul_eq_mul]; ring
    have hβsum : β = ∑ j : Fin 3, sl2CoordEquiv β j • sl2BasisVec j := by
      rw [← sl2CoordEquiv_symm_apply, LinearEquiv.symm_apply_apply]
    have hlin : hessianBilinForm (fun x ↦ -koszulPotential 0 x) β β (sl2BasisVec i) =
        ∑ j : Fin 3, sl2CoordEquiv β j •
          hessianBilinForm (fun x ↦ -koszulPotential 0 x) β (sl2BasisVec j) (sl2BasisVec i) := by
      conv_lhs => arg 1; arg 2; rw [hβsum]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    rw [hsum, hlin]
  have hEv (i : Fin 3) (c a : ℝ) (hval : ∀ t : ℝ, 0 < t →
      fderiv ℝ (fun x ↦ -koszulPotential 0 x) (t • β) (sl2BasisVec i) = c + a * t⁻¹) :
      hessianBilinForm (fun x ↦ -koszulPotential 0 x) β β (sl2BasisVec i) = -a :=
    ((hasDerivAt_neg_koszulPotential_ray hβ i).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht ↦ (hval t ht).symm)).unique
      (by simpa using ((hasDerivAt_inv one_ne_zero).const_mul a).const_add c)
  have hmem (t : ℝ) (ht : 0 < t) : t • β ∈ koszulCone := by
    rw [mem_koszulCone_iff, sl2ConeQuad_smul]; exact mul_pos (sq_pos_of_pos ht) hq
  have hsqrt (t : ℝ) (ht : 0 < t) :
      Real.sqrt (sl2ConeQuad (t • β)) = t * Real.sqrt (sl2ConeQuad β) := by
    rw [sl2ConeQuad_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  have hneg_fd (i : Fin 3) (t : ℝ) :
      fderiv ℝ (fun x ↦ -koszulPotential 0 x) (t • β) (sl2BasisVec i) =
        -sl2DualCoordEquiv (koszulLegendreMap (t • β)) i := by
    change fderiv ℝ (-koszulPotential 0) (t • β) (sl2BasisVec i) = _
    rw [fderiv_neg, _root_.neg_apply, fderiv_koszulPotential_apply, sl2DualCoordEquiv_apply]
  ext i; rw [hvec i]; fin_cases i
  · change -hessianBilinForm (fun x ↦ -koszulPotential 0 x) β β (sl2BasisVec 0) =
      (1 / sl2ConeQuad β) * -sl2CoordEquiv β 0
    rw [hEv 0 (-sl2CoordEquiv β 0 / Real.sqrt (sl2ConeQuad β))
      (-sl2CoordEquiv β 0 / sl2ConeQuad β) fun t ht ↦ by
        rw [hneg_fd 0 t, koszulLegendreMap_coord_zero (hmem t ht), hsqrt t ht, sl2ConeQuad_smul,
          map_smul, Pi.smul_apply, smul_eq_mul]; field_simp [ht.ne', hq.ne', hs.ne']; ring]; ring
  · change -hessianBilinForm (fun x ↦ -koszulPotential 0 x) β β (sl2BasisVec 1) =
      (1 / sl2ConeQuad β) * sl2CoordEquiv β 1
    rw [hEv 1 (sl2CoordEquiv β 1 / Real.sqrt (sl2ConeQuad β))
      (sl2CoordEquiv β 1 / sl2ConeQuad β) fun t ht ↦ by
        rw [hneg_fd 1 t, koszulLegendreMap_coord_one (hmem t ht), hsqrt t ht, sl2ConeQuad_smul,
          map_smul, Pi.smul_apply, smul_eq_mul]; field_simp [ht.ne', hq.ne', hs.ne']; ring]; ring
  · change -hessianBilinForm (fun x ↦ -koszulPotential 0 x) β β (sl2BasisVec 2) =
      (1 / sl2ConeQuad β) * sl2CoordEquiv β 2
    rw [hEv 2 (sl2CoordEquiv β 2 / Real.sqrt (sl2ConeQuad β))
      (sl2CoordEquiv β 2 / sl2ConeQuad β) fun t ht ↦ by
        rw [hneg_fd 2 t, koszulLegendreMap_coord_two (hmem t ht), hsqrt t ht, sl2ConeQuad_smul,
          map_smul, Pi.smul_apply, smul_eq_mul]; field_simp [ht.ne', hq.ne', hs.ne']; ring]; ring

/-- Equivalent Euler contraction for `-(fisherSouriauMatrix β) *ᵥ sl2CoordEquiv β`. -/
theorem neg_fisherSouriauMatrix_mulVec_coords {β : sl2R} (hβ : β ∈ koszulCone) :
    -(fisherSouriauMatrix β) *ᵥ sl2CoordEquiv β =
      (1 / sl2ConeQuad β) • ![-sl2CoordEquiv β 0, sl2CoordEquiv β 1, sl2CoordEquiv β 2] := by
  have hmat : -(fisherSouriauMatrix β) = koszulHessianMatrix β := by
    ext i j; simp [fisherSouriauMatrix_apply]
  rw [hmat, koszulHessianMatrix_mulVec_coords hβ]

/-- Equivalent Euler contraction for `fisherSouriauMatrix β *ᵥ sl2CoordEquiv β`. -/
theorem fisherSouriauMatrix_mulVec_coords {β : sl2R} (hβ : β ∈ koszulCone) :
    fisherSouriauMatrix β *ᵥ sl2CoordEquiv β =
      (1 / sl2ConeQuad β) • ![sl2CoordEquiv β 0, -sl2CoordEquiv β 1, -sl2CoordEquiv β 2] := by
  have h := congrArg Neg.neg (neg_fisherSouriauMatrix_mulVec_coords hβ)
  rw [Matrix.neg_mulVec, neg_neg] at h
  rw [h]; ext i; fin_cases i <;> simp

/-- Exact contraction of `fisherSouriauMatrix β *ᵥ sl2CoordEquiv β` against the fundamental fields
`X_{α_i}(z)`, documenting both the `2 i` factor and the `β₃` sign difference relative to the
dissipative vector field `metriplecticVectorComplex`. -/
theorem fisherSouriau_contraction_complex {β : sl2R} (hβ : β ∈ koszulCone) (z : ℍ) :
    ∑ i : Fin 3,
        (((fisherSouriauMatrix β *ᵥ sl2CoordEquiv β) i : ℝ) : ℂ) *
          sl2FundamentalComplex (sl2BasisVec i) z =
      (1 / (sl2ConeQuad β : ℂ)) *
        ((sl2CoordEquiv β 0 : ℂ) * (1 + (z : ℂ) ^ 2) - 2 * (sl2CoordEquiv β 1 : ℂ) * (z : ℂ) -
          (sl2CoordEquiv β 2 : ℂ) * (1 - (z : ℂ) ^ 2)) := by
  rw [fisherSouriauMatrix_mulVec_coords hβ, Fin.sum_univ_three,
    sl2FundamentalComplex_basis_zero, sl2FundamentalComplex_basis_one,
    sl2FundamentalComplex_basis_two]
  simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    smul_eq_mul]; push_cast; ring

/-! ### 2. Poincaré Riemannian metric, gradient-flow identity, and orthogonality -/

/-- The Poincaré Riemannian metric `g_z(u, v) = (u.re * v.re + u.im * v.im) / z.im ^ 2` on `ℍ`. -/
def poincareMetric (z : ℍ) (u v : ℂ) : ℝ := (u.re * v.re + u.im * v.im) / z.im ^ 2
@[simp] theorem poincareMetric_apply (z : ℍ) (u v : ℂ) :
    poincareMetric z u v = (u.re * v.re + u.im * v.im) / z.im ^ 2 := (rfl)
theorem poincareMetric_symm (z : ℍ) (u v : ℂ) : poincareMetric z u v = poincareMetric z v u := by
  simp only [poincareMetric_apply]; ring
theorem poincareMetric_self_nonneg (z : ℍ) (u : ℂ) : 0 ≤ poincareMetric z u u :=
  div_nonneg (add_nonneg (mul_self_nonneg u.re) (mul_self_nonneg u.im)) (sq_nonneg z.im)
theorem poincareMetric_self_eq_zero_iff (z : ℍ) (u : ℂ) :
    poincareMetric z u u = 0 ↔ u = 0 := by
  rw [poincareMetric_apply, div_eq_zero_iff]
  simp only [pow_ne_zero 2 z.im_ne_zero, or_false]
  refine ⟨fun h ↦ Complex.ext (by simp; nlinarith [sq_nonneg u.re, sq_nonneg u.im])
    (by simp; nlinarith [sq_nonneg u.re, sq_nonneg u.im]), fun h ↦ by simp [h]⟩
theorem poincareMetric_self_pos_iff (z : ℍ) (u : ℂ) : 0 < poincareMetric z u u ↔ u ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, poincareMetric_self_eq_zero_iff]
  exact and_iff_right (poincareMetric_self_nonneg z u)
theorem poincareMetric_I_mul_eq_poincareSymplecticForm (z : ℍ) (u v : ℂ) :
    poincareMetric z (Complex.I * u) v =
      SmoothBundleForm.eval₂ poincareSymplecticForm z u v := by
  have hsymp : SmoothBundleForm.eval₂ poincareSymplecticForm z (u : TangentSpace 𝓘(ℝ, ℂ) z)
      (v : TangentSpace 𝓘(ℝ, ℂ) z) = (u.re * v.im - u.im * v.re) / z.im ^ 2 :=
    poincareSymplecticForm_eval₂ z u v
  rw [hsymp, poincareMetric_apply]; simp; ring

/-- Kähler gradient identity `g_z(i X_A(z), v) = d⟨J, A⟩_z(v)` for all `A ∈ sl(2, ℝ)`. -/
theorem poincareMetric_I_mul_sl2FundamentalComplex_eq_mvfderiv (A : sl2R) (z : ℍ) (v : ℂ) :
    poincareMetric z (Complex.I * sl2FundamentalComplex A z) v =
      mvfderiv 𝓘(ℝ, ℂ) (fun w : ℍ ↦ upperHalfPlaneMomentMap w A) z v := by
  rw [poincareMetric_I_mul_eq_poincareSymplecticForm, ← sl2FundamentalField_def,
    ← hamiltonianVectorField_upperHalfPlaneMomentMap A]
  exact isNondegenerate_poincareSymplecticForm.eval₂_hamiltonianVectorField
    (fun w : ℍ ↦ upperHalfPlaneMomentMap w A) z v

/-- Gradient-flow identity: `X_S(β, z)` is `(2 / q(β))` times the Poincaré Riemannian gradient of
`w ↦ upperHalfPlaneMomentMap w (sl2Flip₂ β)`. -/
theorem poincareMetric_metriplecticVectorComplex_eq_mvfderiv (β : sl2R) (z : ℍ) (v : ℂ) :
    poincareMetric z (metriplecticVectorComplex β (z : ℂ)) v =
      (2 / sl2ConeQuad β) *
        mvfderiv 𝓘(ℝ, ℂ) (fun w : ℍ ↦ upperHalfPlaneMomentMap w (sl2Flip₂ β)) z v := by
  rw [← poincareMetric_I_mul_sl2FundamentalComplex_eq_mvfderiv,
    metriplecticVectorComplex_eq_mul_sl2FundamentalComplex]
  have hmul : (2 * Complex.I / (sl2ConeQuad β : ℂ)) * sl2FundamentalComplex (sl2Flip₂ β) z =
      ((2 / sl2ConeQuad β : ℝ) : ℂ) * (Complex.I * sl2FundamentalComplex (sl2Flip₂ β) z) := by
    push_cast; ring
  rw [hmul, poincareMetric_apply, poincareMetric_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero]; ring

/-- Poincaré orthogonality `g_z(X_S(β, z), X_{sl2Flip₂ β}(z)) = 0` between the dissipative vector
field and the matching Hamiltonian generator. -/
theorem poincareMetric_metriplecticVectorComplex_sl2FundamentalComplex
    (β : sl2R) (z : ℍ) :
    poincareMetric z (metriplecticVectorComplex β (z : ℂ))
      (sl2FundamentalComplex (sl2Flip₂ β) z) = 0 := by
  rw [metriplecticVectorComplex_eq_mul_sl2FundamentalComplex]
  have hmul : (2 * Complex.I / (sl2ConeQuad β : ℂ)) * sl2FundamentalComplex (sl2Flip₂ β) z =
      ((2 / sl2ConeQuad β : ℝ) : ℂ) * (Complex.I * sl2FundamentalComplex (sl2Flip₂ β) z) := by
    push_cast; ring
  rw [hmul, poincareMetric_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub, add_zero, zero_add]; ring

/-! ### 3. Unique equilibrium, exact global Riccati ODE flow, and strict Lyapunov dissipation -/

/-- For every `β ∈ koszulCone`, `β₁ - β₃ ≠ 0` because `β₁² - β₃² = q(β) + β₂² > 0`. -/
theorem sl2Cone_sub_coord_ne_zero {β : sl2R} (hβ : β ∈ koszulCone) :
    sl2CoordEquiv β 0 - sl2CoordEquiv β 2 ≠ 0 := by
  have hq : 0 < sl2ConeQuad β := mem_koszulCone_iff.mp hβ
  rw [sl2ConeQuad_apply] at hq
  intro h; have hsq : (sl2CoordEquiv β 0) ^ 2 = (sl2CoordEquiv β 2) ^ 2 := by rw [sub_eq_zero.mp h]
  nlinarith [sq_nonneg (sl2CoordEquiv β 1)]

/-- On the upper cone `koszulUpperCone` (`β₁ > 0`), `β₁ - β₃ > 0`. -/
theorem sl2UpperCone_sub_coord_pos {β : sl2R} (hβ : β ∈ koszulUpperCone) :
    0 < sl2CoordEquiv β 0 - sl2CoordEquiv β 2 := by
  obtain ⟨hq, hb0⟩ := mem_koszulUpperCone_iff.mp hβ
  rw [sl2ConeQuad_apply] at hq
  have habs : |sl2CoordEquiv β 2| < |sl2CoordEquiv β 0| :=
    sq_lt_sq.mp (by nlinarith [sq_nonneg (sl2CoordEquiv β 1)])
  rw [abs_of_pos hb0] at habs; linarith [(abs_lt.mp habs).2]

/-- Unique equilibrium `z_eq(β) = β₂ / (β₁ - β₃) + i √q(β) / |β₁ - β₃| ∈ ℍ` of the dissipative
metriplectic vector field for `β ∈ koszulCone`. -/
def metriplecticEquilibrium (β : sl2R) (hβ : β ∈ koszulCone) : ℍ :=
  ⟨((sl2CoordEquiv β 1 / (sl2CoordEquiv β 0 - sl2CoordEquiv β 2) : ℝ) : ℂ) +
      Complex.I * ((Real.sqrt (sl2ConeQuad β) / |sl2CoordEquiv β 0 - sl2CoordEquiv β 2| : ℝ) : ℂ),
    by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, one_mul, zero_mul, zero_add]
      exact div_pos (Real.sqrt_pos.mpr (mem_koszulCone_iff.mp hβ))
        (abs_pos.mpr (sl2Cone_sub_coord_ne_zero hβ))⟩
theorem coe_metriplecticEquilibrium (β : sl2R) (hβ : β ∈ koszulCone) :
    (metriplecticEquilibrium β hβ : ℂ) =
      ((sl2CoordEquiv β 1 / (sl2CoordEquiv β 0 - sl2CoordEquiv β 2) : ℝ) : ℂ) +
        Complex.I *
          ((Real.sqrt (sl2ConeQuad β) / |sl2CoordEquiv β 0 - sl2CoordEquiv β 2| : ℝ) : ℂ) := (rfl)
@[simp] theorem metriplecticEquilibrium_re (β : sl2R) (hβ : β ∈ koszulCone) :
    (metriplecticEquilibrium β hβ).re =
      sl2CoordEquiv β 1 / (sl2CoordEquiv β 0 - sl2CoordEquiv β 2) := by
  rw [← UpperHalfPlane.coe_re, coe_metriplecticEquilibrium]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
@[simp] theorem metriplecticEquilibrium_im (β : sl2R) (hβ : β ∈ koszulCone) :
    (metriplecticEquilibrium β hβ).im =
      Real.sqrt (sl2ConeQuad β) / |sl2CoordEquiv β 0 - sl2CoordEquiv β 2| := by
  rw [← UpperHalfPlane.coe_im, coe_metriplecticEquilibrium]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, one_mul, zero_mul, zero_add]
@[simp] theorem metriplecticEquilibrium_sl2BasisVec_zero :
    metriplecticEquilibrium (sl2BasisVec 0) sl2BasisVec_zero_mem_koszulCone = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  have hc (k : Fin 3) : sl2CoordEquiv (sl2BasisVec 0) k = if (0 : Fin 3) = k then 1 else 0 := by
    rw [sl2CoordEquiv_apply, slTracePairing_sl2BasisVec_sl2DualBasisVec]
  have hq : sl2ConeQuad (sl2BasisVec 0) = 1 := by rw [sl2ConeQuad_apply, hc 0, hc 1, hc 2]; norm_num
  rw [coe_metriplecticEquilibrium, hc 0, hc 1, hc 2, hq]; norm_num
@[simp] theorem metriplecticEquilibrium_neg_sl2BasisVec_zero :
    metriplecticEquilibrium (-sl2BasisVec 0) neg_sl2BasisVec_zero_mem_koszulCone =
      UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  have hc (k : Fin 3) : sl2CoordEquiv (-sl2BasisVec 0) k = -(if (0 : Fin 3) = k then 1 else 0) := by
    rw [map_neg, Pi.neg_apply, sl2CoordEquiv_apply, slTracePairing_sl2BasisVec_sl2DualBasisVec]
  have hq : sl2ConeQuad (-sl2BasisVec 0) = 1 := by
    rw [sl2ConeQuad_apply, hc 0, hc 1, hc 2]; norm_num
  rw [coe_metriplecticEquilibrium, hc 0, hc 1, hc 2, hq]; norm_num

/-- Quadratic factorization of `metriplecticVectorComplex` around `z₀ = metriplecticEquilibrium`. -/
theorem metriplecticVectorComplex_eq_factor {β : sl2R} (hβ : β ∈ koszulCone) (z : ℂ) :
    metriplecticVectorComplex β z =
      (2 * Complex.I / (sl2ConeQuad β : ℂ)) *
        ((sl2CoordEquiv β 0 - sl2CoordEquiv β 2 : ℝ) : ℂ) *
        (z - (metriplecticEquilibrium β hβ : ℂ)) *
        (z - starRingEnd ℂ (metriplecticEquilibrium β hβ : ℂ)) := by
  set z₀ : ℂ := (metriplecticEquilibrium β hβ : ℂ)
  have hq : 0 < sl2ConeQuad β := mem_koszulCone_iff.mp hβ
  have hd : sl2CoordEquiv β 0 - sl2CoordEquiv β 2 ≠ 0 := sl2Cone_sub_coord_ne_zero hβ
  have hdC : (sl2CoordEquiv β 0 : ℂ) - (sl2CoordEquiv β 2 : ℂ) ≠ 0 := by exact_mod_cast hd
  have hadd : z₀ + starRingEnd ℂ z₀ =
      (2 * sl2CoordEquiv β 1 / (sl2CoordEquiv β 0 - sl2CoordEquiv β 2) : ℝ) := by
    apply Complex.ext
    · simp only [z₀, Complex.add_re, Complex.conj_re, UpperHalfPlane.coe_re,
        metriplecticEquilibrium_re, Complex.ofReal_re]; ring
    · simp only [z₀, Complex.add_im, Complex.conj_im, Complex.ofReal_im]; ring
  have hmul : z₀ * starRingEnd ℂ z₀ =
      ((sl2CoordEquiv β 0 + sl2CoordEquiv β 2) / (sl2CoordEquiv β 0 - sl2CoordEquiv β 2) : ℝ) := by
    apply Complex.ext
    · simp only [z₀, Complex.mul_re, Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im, metriplecticEquilibrium_re, metriplecticEquilibrium_im,
        Complex.ofReal_re]
      have hsq : Real.sqrt (sl2ConeQuad β) ^ 2 = sl2ConeQuad β := Real.sq_sqrt hq.le
      have habs : |sl2CoordEquiv β 0 - sl2CoordEquiv β 2| ^ 2 =
          (sl2CoordEquiv β 0 - sl2CoordEquiv β 2) ^ 2 := sq_abs _
      have hsub : sl2CoordEquiv β 1 ^ 2 + sl2ConeQuad β =
          (sl2CoordEquiv β 0 - sl2CoordEquiv β 2) * (sl2CoordEquiv β 0 + sl2CoordEquiv β 2) := by
        rw [sl2ConeQuad_apply]; ring
      calc (sl2CoordEquiv β 1 / (sl2CoordEquiv β 0 - sl2CoordEquiv β 2)) *
              (sl2CoordEquiv β 1 / (sl2CoordEquiv β 0 - sl2CoordEquiv β 2)) -
            (Real.sqrt (sl2ConeQuad β) / |sl2CoordEquiv β 0 - sl2CoordEquiv β 2|) *
              -(Real.sqrt (sl2ConeQuad β) / |sl2CoordEquiv β 0 - sl2CoordEquiv β 2|)
          = (sl2CoordEquiv β 1 ^ 2 + Real.sqrt (sl2ConeQuad β) ^ 2) /
              (sl2CoordEquiv β 0 - sl2CoordEquiv β 2) ^ 2 := by
            field_simp [hd, abs_ne_zero.mpr hd]; rw [habs]; ring
        _ = (sl2CoordEquiv β 0 + sl2CoordEquiv β 2) / (sl2CoordEquiv β 0 - sl2CoordEquiv β 2) := by
            rw [hsq, hsub]; field_simp [hd]
    · simp only [z₀, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]; ring
  have hpoly : (z - z₀) * (z - starRingEnd ℂ z₀) =
      z ^ 2 - (z₀ + starRingEnd ℂ z₀) * z + z₀ * starRingEnd ℂ z₀ := by ring
  rw [metriplecticVectorComplex_apply, mul_assoc ((2 * Complex.I / (sl2ConeQuad β : ℂ)) * _),
    hpoly, hadd, hmul, mul_assoc (2 * Complex.I / (sl2ConeQuad β : ℂ))]
  congr 1; push_cast; field_simp [hdC]; ring

/-- Uniqueness of the equilibrium in `ℍ`: `X_S(β, z) = 0 ↔ z = metriplecticEquilibrium β hβ`. -/
theorem metriplecticVectorComplex_eq_zero_iff {β : sl2R} (hβ : β ∈ koszulCone) (z : ℍ) :
    metriplecticVectorComplex β (z : ℂ) = 0 ↔ z = metriplecticEquilibrium β hβ := by
  rw [metriplecticVectorComplex_eq_factor hβ]
  have hcoeff : (2 * Complex.I / (sl2ConeQuad β : ℂ)) *
      ((sl2CoordEquiv β 0 - sl2CoordEquiv β 2 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (mem_koszulCone_iff.mp hβ).ne'))
      (Complex.ofReal_ne_zero.mpr (sl2Cone_sub_coord_ne_zero hβ))
  have hconj : (z : ℂ) - starRingEnd ℂ (metriplecticEquilibrium β hβ : ℂ) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, UpperHalfPlane.coe_im, Complex.zero_im,
      sub_neg_eq_add] at him
    linarith [z.im_pos, (metriplecticEquilibrium β hβ).im_pos]
  simp only [mul_eq_zero, hcoeff, false_or, hconj, or_false, sub_eq_zero]
  exact ⟨UpperHalfPlane.ext, fun h ↦ congrArg ((↑) : ℍ → ℂ) h⟩

theorem metriplecticVectorField_eq_zero_iff {β : sl2R} (hβ : β ∈ koszulCone) (z : ℍ) :
    metriplecticVectorField β z = 0 ↔ z = metriplecticEquilibrium β hβ :=
  metriplecticVectorComplex_eq_zero_iff hβ z

private theorem sub_conj_ne_zero (z z₀ : ℍ) : (z : ℂ) - starRingEnd ℂ (z₀ : ℂ) ≠ 0 := fun h ↦ by
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, UpperHalfPlane.coe_im, Complex.zero_im,
    sub_neg_eq_add] at him
  linarith [z.im_pos, z₀.im_pos]

private theorem norm_moebius_lt_one (z z₀ : ℍ) :
    ‖((z : ℂ) - (z₀ : ℂ)) / ((z : ℂ) - starRingEnd ℂ (z₀ : ℂ))‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (sub_conj_ne_zero z z₀))]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  nlinarith [z.im_pos, z₀.im_pos]

private theorem inv_moebius_im_pos (z₀ : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (((z₀ : ℂ) - w * starRingEnd ℂ (z₀ : ℂ)) / (1 - w)).im := by
  have hden : 1 - w ≠ 0 := fun h ↦ by
    have hw1 : w = 1 := (sub_eq_zero.mp h).symm; rw [hw1, norm_one] at hw; exact lt_irrefl 1 hw
  rw [Complex.div_im, ← sub_div]
  have hnum : ((z₀ : ℂ) - w * starRingEnd ℂ (z₀ : ℂ)).im * (1 - w).re -
      ((z₀ : ℂ) - w * starRingEnd ℂ (z₀ : ℂ)).re * (1 - w).im = z₀.im * (1 - ‖w‖ ^ 2) := by
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.one_re, Complex.one_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hnum]
  exact div_pos (mul_pos z₀.im_pos (by nlinarith [norm_nonneg w])) (Complex.normSq_pos.mpr hden)

/-- Explicit complex Riccati flow formula
`γ(t) = (z₀ - e^{-4 t / √q} w₀ z̄₀) / (1 - e^{-4 t / √q} w₀)` for `β ∈ koszulCone`. -/
def metriplecticFlowComplex (β : sl2R) (hβ : β ∈ koszulCone) (z : ℍ) (t : ℝ) : ℂ :=
  let z₀ : ℂ := (metriplecticEquilibrium β hβ : ℂ)
  let w₀ : ℂ := ((z : ℂ) - z₀) / ((z : ℂ) - starRingEnd ℂ z₀)
  let e : ℂ := (Real.exp (-4 * t / Real.sqrt (sl2ConeQuad β)) : ℂ)
  (z₀ - e * w₀ * starRingEnd ℂ z₀) / (1 - e * w₀)
theorem metriplecticFlowComplex_def (β : sl2R) (hβ : β ∈ koszulCone) (z : ℍ) (t : ℝ) :
    metriplecticFlowComplex β hβ z t =
      let z₀ : ℂ := (metriplecticEquilibrium β hβ : ℂ)
      let w₀ : ℂ := ((z : ℂ) - z₀) / ((z : ℂ) - starRingEnd ℂ z₀)
      let e : ℂ := (Real.exp (-4 * t / Real.sqrt (sl2ConeQuad β)) : ℂ)
      (z₀ - e * w₀ * starRingEnd ℂ z₀) / (1 - e * w₀) := (rfl)

theorem metriplecticFlowComplex_im_pos {β : sl2R} (hβ : β ∈ koszulCone) (z : ℍ) {t : ℝ}
    (ht : Real.exp (-4 * t / Real.sqrt (sl2ConeQuad β)) *
      ‖((z : ℂ) - (metriplecticEquilibrium β hβ : ℂ)) /
        ((z : ℂ) - starRingEnd ℂ (metriplecticEquilibrium β hβ : ℂ))‖ < 1) :
    0 < (metriplecticFlowComplex β hβ z t).im := by
  rw [metriplecticFlowComplex_def]
  refine inv_moebius_im_pos (metriplecticEquilibrium β hβ) ?_
  rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem exp_mul_norm_moebius_lt_one_of_nonneg {β : sl2R} (hβ : β ∈ koszulCone) (z : ℍ)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-4 * t / Real.sqrt (sl2ConeQuad β)) *
      ‖((z : ℂ) - (metriplecticEquilibrium β hβ : ℂ)) /
        ((z : ℂ) - starRingEnd ℂ (metriplecticEquilibrium β hβ : ℂ))‖ < 1 := by
  have hs : 0 < Real.sqrt (sl2ConeQuad β) := Real.sqrt_pos.mpr (mem_koszulCone_iff.mp hβ)
  have hexp : Real.exp (-4 * t / Real.sqrt (sl2ConeQuad β)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le)
  calc Real.exp (-4 * t / Real.sqrt (sl2ConeQuad β)) * _
      ≤ 1 * _ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact norm_moebius_lt_one z (metriplecticEquilibrium β hβ)

theorem metriplecticFlowComplex_im_pos_of_nonneg {β : sl2R} (hβ : β ∈ koszulCone) (z : ℍ)
    {t : ℝ} (ht : 0 ≤ t) : 0 < (metriplecticFlowComplex β hβ z t).im :=
  metriplecticFlowComplex_im_pos hβ z (exp_mul_norm_moebius_lt_one_of_nonneg hβ z ht)

/-- Global forward-time metriplectic Riccati flow `metriplecticFlow β hβ z t ∈ ℍ` for
`β ∈ koszulUpperCone`. -/
def metriplecticFlow (β : sl2R) (hβ : β ∈ koszulUpperCone) (z : ℍ) (t : ℝ) : ℍ :=
  UpperHalfPlane.ofComplex
    (metriplecticFlowComplex β (mem_koszulCone_of_mem_koszulUpperCone hβ) z t)
theorem metriplecticFlow_def (β : sl2R) (hβ : β ∈ koszulUpperCone) (z : ℍ) (t : ℝ) :
    metriplecticFlow β hβ z t = UpperHalfPlane.ofComplex
      (metriplecticFlowComplex β (mem_koszulCone_of_mem_koszulUpperCone hβ) z t) := (rfl)

theorem coe_metriplecticFlow_of_norm_lt_one {β : sl2R} (hβ : β ∈ koszulUpperCone) (z : ℍ) {t : ℝ}
    (ht : Real.exp (-4 * t / Real.sqrt (sl2ConeQuad β)) *
      ‖((z : ℂ) - (metriplecticEquilibrium β (mem_koszulCone_of_mem_koszulUpperCone hβ) : ℂ)) /
        ((z : ℂ) - starRingEnd ℂ
          (metriplecticEquilibrium β (mem_koszulCone_of_mem_koszulUpperCone hβ) : ℂ))‖ < 1) :
    (metriplecticFlow β hβ z t : ℂ) =
      metriplecticFlowComplex β (mem_koszulCone_of_mem_koszulUpperCone hβ) z t := by
  rw [metriplecticFlow_def,
    UpperHalfPlane.ofComplex_apply_of_im_pos (metriplecticFlowComplex_im_pos _ z ht)]

theorem coe_metriplecticFlow_of_nonneg {β : sl2R} (hβ : β ∈ koszulUpperCone) (z : ℍ)
    {t : ℝ} (ht : 0 ≤ t) :
    (metriplecticFlow β hβ z t : ℂ) =
      metriplecticFlowComplex β (mem_koszulCone_of_mem_koszulUpperCone hβ) z t := by
  rw [metriplecticFlow_def,
    UpperHalfPlane.ofComplex_apply_of_im_pos (metriplecticFlowComplex_im_pos_of_nonneg _ z ht)]

@[simp] theorem metriplecticFlow_zero {β : sl2R} (hβ : β ∈ koszulUpperCone) (z : ℍ) :
    metriplecticFlow β hβ z 0 = z := by
  apply UpperHalfPlane.ext
  rw [coe_metriplecticFlow_of_nonneg hβ z le_rfl, metriplecticFlowComplex_def]
  set z₀ : ℍ := metriplecticEquilibrium β (mem_koszulCone_of_mem_koszulUpperCone hβ)
  have hsub : (z : ℂ) - starRingEnd ℂ (z₀ : ℂ) ≠ 0 := sub_conj_ne_zero z z₀
  have hdiff : (z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) ≠ 0 := sub_conj_ne_zero z₀ z₀
  simp only [mul_zero, zero_div, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hden : 1 - ((z : ℂ) - (z₀ : ℂ)) / ((z : ℂ) - starRingEnd ℂ (z₀ : ℂ)) ≠ 0 := by
    rw [show 1 - ((z : ℂ) - (z₀ : ℂ)) / ((z : ℂ) - starRingEnd ℂ (z₀ : ℂ)) =
      ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ)) / ((z : ℂ) - starRingEnd ℂ (z₀ : ℂ)) by
      field_simp [hsub]; ring]
    exact div_ne_zero hdiff hsub
  field_simp [hsub, hden, hdiff]; ring

/-- Exact Riccati ODE derivative `d/dt γ(t) = X_S(β, γ(t))` at every `t` in the maximal domain
`exp(-4 t / √q) * ‖w₀‖ < 1`. -/
theorem hasDerivAt_metriplecticFlow_of_norm_lt_one {β : sl2R} (hβ : β ∈ koszulUpperCone) (z : ℍ)
    {t : ℝ}
    (ht : Real.exp (-4 * t / Real.sqrt (sl2ConeQuad β)) *
      ‖((z : ℂ) - (metriplecticEquilibrium β (mem_koszulCone_of_mem_koszulUpperCone hβ) : ℂ)) /
        ((z : ℂ) - starRingEnd ℂ
          (metriplecticEquilibrium β (mem_koszulCone_of_mem_koszulUpperCone hβ) : ℂ))‖ < 1) :
    HasDerivAt (fun s : ℝ ↦ (metriplecticFlow β hβ z s : ℂ))
      (metriplecticVectorComplex β (metriplecticFlow β hβ z t : ℂ)) t := by
  have hcone : β ∈ koszulCone := mem_koszulCone_of_mem_koszulUpperCone hβ
  set z₀ : ℍ := metriplecticEquilibrium β hcone
  set w₀ : ℂ := ((z : ℂ) - (z₀ : ℂ)) / ((z : ℂ) - starRingEnd ℂ (z₀ : ℂ))
  set s : ℝ := Real.sqrt (sl2ConeQuad β)
  have hq : 0 < sl2ConeQuad β := mem_koszulCone_iff.mp hcone
  have hs : 0 < s := Real.sqrt_pos.mpr hq
  have hsub_pos : 0 < sl2CoordEquiv β 0 - sl2CoordEquiv β 2 := sl2UpperCone_sub_coord_pos hβ
  have hev : (fun r : ℝ ↦ (metriplecticFlow β hβ z r : ℂ)) =ᶠ[𝓝 t]
      metriplecticFlowComplex β hcone z := by
    have hopen : IsOpen {r : ℝ | Real.exp (-4 * r / s) * ‖w₀‖ < 1} :=
      isOpen_lt ((Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).div_const s)).mul continuous_const) continuous_const
    filter_upwards [hopen.mem_nhds ht] with r hr
    exact coe_metriplecticFlow_of_norm_lt_one hβ z hr
  have hu : HasDerivAt (fun r : ℝ ↦ (Real.exp (-4 * r / s) : ℂ) * w₀)
      ((-4 / s : ℂ) * ((Real.exp (-4 * t / s) : ℂ) * w₀)) t := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -4 * r / s) (-4 / s) t := by
      simpa using ((hasDerivAt_id t).const_mul (-4 : ℝ)).div_const s
    have hexpC : HasDerivAt (fun r : ℝ ↦ (Real.exp (-4 * r / s) : ℂ))
        ((Real.exp (-4 * t / s) * (-4 / s) : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((Real.hasDerivAt_exp _).comp t hlin)
    refine (hexpC.mul_const w₀).congr_deriv ?_; push_cast; ring
  set u : ℂ := (Real.exp (-4 * t / s) : ℂ) * w₀
  have hden : 1 - u ≠ 0 := fun h ↦ by
    have hu1 : u = 1 := (sub_eq_zero.mp h).symm
    have hlt : ‖u‖ < 1 := by
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hu1, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hquot : HasDerivAt (metriplecticFlowComplex β hcone z)
      ((-((-4 / (s : ℂ)) * u * starRingEnd ℂ (z₀ : ℂ)) * (1 - u) -
        ((z₀ : ℂ) - u * starRingEnd ℂ (z₀ : ℂ)) * -((-4 / (s : ℂ)) * u)) / (1 - u) ^ 2) t :=
    (((hu.mul_const (starRingEnd ℂ (z₀ : ℂ))).const_sub (z₀ : ℂ)).div
      (hu.const_sub (1 : ℂ)) hden).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ (metriplecticFlowComplex_def β hcone z r).symm)
  refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [coe_metriplecticFlow_of_norm_lt_one hβ z ht, metriplecticVectorComplex_eq_factor hcone,
    metriplecticFlowComplex_def]
  have hdiff : (z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) =
      2 * Complex.I * ((s / (sl2CoordEquiv β 0 - sl2CoordEquiv β 2) : ℝ) : ℂ) := by
    refine Complex.ext ?_ ?_
    · simp only [Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, sub_self]; ring
    · simp only [z₀, Complex.sub_im, Complex.conj_im, UpperHalfPlane.coe_im,
        metriplecticEquilibrium_im, abs_of_pos hsub_pos, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
  have hq_sq : (sl2ConeQuad β : ℂ) = (s : ℂ) ^ 2 := by exact_mod_cast (Real.sq_sqrt hq.le).symm
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hdC : (sl2CoordEquiv β 0 : ℂ) - (sl2CoordEquiv β 2 : ℂ) ≠ 0 := by exact_mod_cast hsub_pos.ne'
  have hfactor : (2 * Complex.I / (s : ℂ) ^ 2) * ((sl2CoordEquiv β 0 - sl2CoordEquiv β 2 : ℝ) : ℂ) *
      ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ)) = -4 / (s : ℂ) := by
    rw [hdiff]; push_cast; field_simp [hsC, hdC]; ring_nf; simp [Complex.I_sq]
  have hsub1 : ((z₀ : ℂ) - u * starRingEnd ℂ (z₀ : ℂ)) / (1 - u) - (z₀ : ℂ) =
      u * ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ)) / (1 - u) := by field_simp [hden]; ring
  have hsub2 : ((z₀ : ℂ) - u * starRingEnd ℂ (z₀ : ℂ)) / (1 - u) - starRingEnd ℂ (z₀ : ℂ) =
      ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ)) / (1 - u) := by field_simp [hden]; ring
  change (-((-4 / (s : ℂ)) * u * starRingEnd ℂ (z₀ : ℂ)) * (1 - u) -
      ((z₀ : ℂ) - u * starRingEnd ℂ (z₀ : ℂ)) * -((-4 / (s : ℂ)) * u)) / (1 - u) ^ 2 =
    (2 * Complex.I / (sl2ConeQuad β : ℂ)) * ((sl2CoordEquiv β 0 - sl2CoordEquiv β 2 : ℝ) : ℂ) *
      (((z₀ : ℂ) - u * starRingEnd ℂ (z₀ : ℂ)) / (1 - u) - (z₀ : ℂ)) *
      (((z₀ : ℂ) - u * starRingEnd ℂ (z₀ : ℂ)) / (1 - u) - starRingEnd ℂ (z₀ : ℂ))
  rw [hsub1, hsub2, hq_sq]
  calc _ = (-4 / (s : ℂ)) * (u * ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ)) / (1 - u) ^ 2) := by
        field_simp [hden, hsC]; ring
    _ = ((2 * Complex.I / (s : ℂ) ^ 2) * ((sl2CoordEquiv β 0 - sl2CoordEquiv β 2 : ℝ) : ℂ) *
          ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ))) *
          (u * ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ)) / (1 - u) ^ 2) := by rw [hfactor]
    _ = _ := by field_simp [hden, hsC]

/-- Exact forward-time Riccati ODE derivative `d/dt γ(t) = X_S(β, γ(t))` for all `t ≥ 0`. -/
theorem hasDerivAt_metriplecticFlow {β : sl2R} (hβ : β ∈ koszulUpperCone) (z : ℍ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ ↦ (metriplecticFlow β hβ z s : ℂ))
      (metriplecticVectorComplex β (metriplecticFlow β hβ z t : ℂ)) t :=
  hasDerivAt_metriplecticFlow_of_norm_lt_one hβ z
    (exp_mul_norm_moebius_lt_one_of_nonneg (mem_koszulCone_of_mem_koszulUpperCone hβ) z ht)

/-- Exponential convergence `γ(t) → z_eq(β)` in `ℂ` as `t → +∞` for `β ∈ koszulUpperCone`. -/
theorem tendsto_metriplecticFlow_complex {β : sl2R} (hβ : β ∈ koszulUpperCone) (z : ℍ) :
    Tendsto (fun t : ℝ ↦ (metriplecticFlow β hβ z t : ℂ)) atTop
      (𝓝 (metriplecticEquilibrium β (mem_koszulCone_of_mem_koszulUpperCone hβ) : ℂ)) := by
  have hcone : β ∈ koszulCone := mem_koszulCone_of_mem_koszulUpperCone hβ
  set z₀ : ℂ := (metriplecticEquilibrium β hcone : ℂ)
  set w₀ : ℂ := ((z : ℂ) - z₀) / ((z : ℂ) - starRingEnd ℂ z₀)
  set s : ℝ := Real.sqrt (sl2ConeQuad β)
  have hs : 0 < s := Real.sqrt_pos.mpr (mem_koszulCone_iff.mp hcone)
  refine Tendsto.congr' (Filter.eventually_of_mem (Ici_mem_atTop (0 : ℝ)) fun t ht ↦
    (coe_metriplecticFlow_of_nonneg hβ z ht).symm) ?_
  have harg : Tendsto (fun t : ℝ ↦ -4 * t / s) atTop atBot := by
    rw [show (fun t : ℝ ↦ -4 * t / s) = fun t : ℝ ↦ (-4 / s) * t by ext t; ring]
    exact Tendsto.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (by norm_num) hs) tendsto_id
  have hexpC : Tendsto (fun t : ℝ ↦ (Real.exp (-4 * t / s) : ℂ)) atTop (𝓝 0) := by
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp harg)
  have hu : Tendsto (fun t : ℝ ↦ (Real.exp (-4 * t / s) : ℂ) * w₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using hexpC.mul_const w₀
  have hnum : Tendsto
      (fun t : ℝ ↦ z₀ - ((Real.exp (-4 * t / s) : ℂ) * w₀) * starRingEnd ℂ z₀) atTop (𝓝 z₀) := by
    simpa only [zero_mul, sub_zero] using tendsto_const_nhds.sub (hu.mul_const (starRingEnd ℂ z₀))
  have hden : Tendsto (fun t : ℝ ↦ 1 - (Real.exp (-4 * t / s) : ℂ) * w₀) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hu
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr fun t ↦ (metriplecticFlowComplex_def β hcone z t).symm

/-- Exponential convergence `γ(t) → z_eq(β)` in `ℍ` as `t → +∞` for `β ∈ koszulUpperCone`. -/
theorem tendsto_metriplecticFlow {β : sl2R} (hβ : β ∈ koszulUpperCone) (z : ℍ) :
    Tendsto (metriplecticFlow β hβ z) atTop
      (𝓝 (metriplecticEquilibrium β (mem_koszulCone_of_mem_koszulUpperCone hβ))) := by
  rw [UpperHalfPlane.isOpenEmbedding_coe.toIsInducing.tendsto_nhds_iff]
  exact tendsto_metriplecticFlow_complex hβ z

/-- Exact Lyapunov dissipation rate along `X_S(β, z)` for `f(w) = ⟨J(w), sl2Flip₂ β⟩`. -/
theorem mvfderiv_momentMap_metriplecticVectorField (β : sl2R) (z : ℍ) :
    mvfderiv 𝓘(ℝ, ℂ) (fun w : ℍ ↦ upperHalfPlaneMomentMap w (sl2Flip₂ β)) z
        (metriplecticVectorField β z) =
      (2 / sl2ConeQuad β) *
        poincareMetric z (sl2FundamentalComplex (sl2Flip₂ β) z)
          (sl2FundamentalComplex (sl2Flip₂ β) z) := by
  rw [metriplecticVectorField_def, ← poincareMetric_I_mul_sl2FundamentalComplex_eq_mvfderiv,
    metriplecticVectorComplex_eq_mul_sl2FundamentalComplex]
  have hmul : (2 * Complex.I / (sl2ConeQuad β : ℂ)) * sl2FundamentalComplex (sl2Flip₂ β) z =
      ((2 / sl2ConeQuad β : ℝ) : ℂ) * (Complex.I * sl2FundamentalComplex (sl2Flip₂ β) z) := by
    push_cast; ring
  rw [hmul, poincareMetric_apply, poincareMetric_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub, add_zero, zero_add]; ring

theorem mvfderiv_momentMap_metriplecticVectorField_nonneg {β : sl2R} (hβ : β ∈ koszulCone)
    (z : ℍ) :
    0 ≤ mvfderiv 𝓘(ℝ, ℂ) (fun w : ℍ ↦ upperHalfPlaneMomentMap w (sl2Flip₂ β)) z
      (metriplecticVectorField β z) := by
  rw [mvfderiv_momentMap_metriplecticVectorField]
  exact mul_nonneg (div_nonneg (by norm_num) (mem_koszulCone_iff.mp hβ).le)
    (poincareMetric_self_nonneg z _)

/-- Strict Lyapunov positivity: `d⟨J, sl2Flip₂ β⟩_z(X_S(β, z)) > 0` iff `z ≠ z_eq(β)`. -/
theorem mvfderiv_momentMap_metriplecticVectorField_pos_iff {β : sl2R} (hβ : β ∈ koszulCone)
    (z : ℍ) :
    0 < mvfderiv 𝓘(ℝ, ℂ) (fun w : ℍ ↦ upperHalfPlaneMomentMap w (sl2Flip₂ β)) z
        (metriplecticVectorField β z) ↔
      z ≠ metriplecticEquilibrium β hβ := by
  rw [mvfderiv_momentMap_metriplecticVectorField,
    mul_pos_iff_of_pos_left (div_pos (by norm_num) (mem_koszulCone_iff.mp hβ)),
    poincareMetric_self_pos_iff]
  have hcoeff : 2 * Complex.I / (sl2ConeQuad β : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (mem_koszulCone_iff.mp hβ).ne')
  refine not_congr ?_
  rw [← metriplecticVectorComplex_eq_zero_iff hβ z,
    metriplecticVectorComplex_eq_mul_sl2FundamentalComplex]
  simp only [mul_eq_zero, hcoeff, false_or]

/-! ### 4. Transversality to the Libermann foliation, erratum counterexample, and headlines -/

/-- `k`-th coordinate `J_k(z) = upperHalfPlaneMomentMap z (sl2BasisVec k)` (`k : Fin 3`). -/
def momentCoord (k : Fin 3) (z : ℍ) : ℝ := momentCoordVec z k
@[simp] theorem momentCoord_apply (k : Fin 3) (z : ℍ) :
    momentCoord k z = upperHalfPlaneMomentMap z (sl2BasisVec k) := momentCoordVec_apply z k
@[simp] theorem momentCoord_zero : momentCoord 0 = momentCoord₁ := by ext z; simp
@[simp] theorem momentCoord_one : momentCoord 1 = momentCoord₂ := by ext z; simp
@[simp] theorem momentCoord_two : momentCoord 2 = momentCoord₃ := by ext z; simp

/-- Injectivity of the differential `dJ_z : T_z ℍ → ℝ³` of the equivariant moment map at every
`z ∈ ℍ`. -/
theorem mvfderiv_momentCoord_injective (z : ℍ) {v : TangentSpace 𝓘(ℝ, ℂ) z}
    (hv : ∀ k : Fin 3, mvfderiv 𝓘(ℝ, ℂ) (momentCoord k) z v = 0) : v = 0 := by
  let vc : ℂ := v
  have heval (k : Fin 3) :
      (sl2FundamentalComplex (sl2BasisVec k) z).re * vc.im -
        (sl2FundamentalComplex (sl2BasisVec k) z).im * vc.re = 0 := by
    have hfun : momentCoord k = fun w : ℍ ↦ upperHalfPlaneMomentMap w (sl2BasisVec k) :=
      funext fun w ↦ momentCoord_apply k w
    have h0 := hv k
    rw [hfun, ← isNondegenerate_poincareSymplecticForm.eval₂_hamiltonianVectorField,
      hamiltonianVectorField_upperHalfPlaneMomentMap, sl2FundamentalField_def] at h0
    exact (div_eq_zero_iff.mp ((poincareSymplecticForm_eval₂ z
      (sl2FundamentalComplex (sl2BasisVec k) z) vc).symm.trans h0)).resolve_right
      (pow_ne_zero 2 z.im_ne_zero)
  have he0 := heval 0; have he1 := heval 1; have he2 := heval 2
  rw [sl2FundamentalComplex_basis_zero] at he0
  rw [sl2FundamentalComplex_basis_one] at he1
  rw [sl2FundamentalComplex_basis_two] at he2
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, sub_zero, add_zero] at he0 he1 he2
  have him : vc.im = 0 := by linarith
  have hre : vc.re = 0 := by
    rw [him, mul_zero, zero_sub] at he1
    exact (mul_eq_zero.mp (show 2 * z.im * vc.re = 0 by linarith)).resolve_left
      (mul_ne_zero two_ne_zero z.im_ne_zero)
  exact @Complex.ext vc 0 (by simpa using hre) (by simpa using him)

/-- The Casimir Hamiltonian `H ≡ -2` has vanishing directional derivative along `X_S(β)` everywhere
on `ℍ`. -/
theorem mvfderiv_poincareCasimirHamiltonian_metriplecticVectorField
    (β : sl2R) (z : ℍ) :
    mvfderiv 𝓘(ℝ, ℂ) poincareCasimirHamiltonian z (metriplecticVectorField β z) = 0 := by
  rw [show poincareCasimirHamiltonian = fun _ : ℍ ↦ (-2 : ℝ) from
    funext poincareCasimirHamiltonian_eq_neg_two]
  simp [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl

/-- `X_S(β)` is everywhere tangent to the full Casimir foliation `poincareFullFoliation`. -/
theorem metriplecticVectorField_mem_poincareFullFoliation (β : sl2R) (z : ℍ) :
    metriplecticVectorField β z ∈ poincareFullFoliation.distribution z := by
  rw [poincareFullFoliation_distribution]; exact Submodule.mem_top

/-- Exact transversality to `poincarePointFoliation`: `X_S(β, z) ∉ T_z ℱ_L` iff `z ≠ z_eq(β)`. -/
theorem metriplecticVectorField_not_mem_poincarePointFoliation_iff {β : sl2R}
    (hβ : β ∈ koszulCone) (z : ℍ) :
    metriplecticVectorField β z ∉ poincarePointFoliation.distribution z ↔
      z ≠ metriplecticEquilibrium β hβ := by
  rw [poincarePointFoliation_distribution, Submodule.mem_bot, ne_eq,
    metriplecticVectorField_eq_zero_iff hβ z]

/-- Exact breaking of moment-map conservation: `∃ k, dJ_k(X_S(β, z)) ≠ 0` iff `z ≠ z_eq(β)`. -/
theorem exists_mvfderiv_momentCoord_metriplecticVectorField_ne_zero_iff {β : sl2R}
    (hβ : β ∈ koszulCone) (z : ℍ) :
    (∃ k : Fin 3, mvfderiv 𝓘(ℝ, ℂ) (momentCoord k) z (metriplecticVectorField β z) ≠ 0) ↔
      z ≠ metriplecticEquilibrium β hβ := by
  refine ⟨fun ⟨k, hk⟩ hz ↦ ?_, fun hz ↦ ?_⟩
  · rw [hz, (metriplecticVectorField_eq_zero_iff hβ _).mpr rfl, map_zero] at hk; exact hk rfl
  · by_contra hall; push Not at hall
    exact hz ((metriplecticVectorField_eq_zero_iff hβ z).mp (mvfderiv_momentCoord_injective z hall))

theorem metriplecticVectorField_equilibrium_mem_poincarePointFoliation {β : sl2R}
    (hβ : β ∈ koszulCone) :
    metriplecticVectorField β (metriplecticEquilibrium β hβ) ∈
      poincarePointFoliation.distribution (metriplecticEquilibrium β hβ) := by
  rw [poincarePointFoliation_distribution, Submodule.mem_bot,
    metriplecticVectorField_eq_zero_iff hβ]

theorem metriplecticVectorField_equilibrium_mvfderiv_momentCoord_eq_zero {β : sl2R}
    (hβ : β ∈ koszulCone) (k : Fin 3) :
    mvfderiv 𝓘(ℝ, ℂ) (momentCoord k) (metriplecticEquilibrium β hβ)
      (metriplecticVectorField β (metriplecticEquilibrium β hβ)) = 0 := by
  rw [(metriplecticVectorField_eq_zero_iff hβ _).mpr rfl, map_zero]

/-- Concrete erratum counterexample (`Manuscript1.tex:951, 1075`): for `β = ±α₁ ∈ koszulCone` at
the equilibrium `z = i ∈ ℍ`, the dissipative field `X_S(β, i)` vanishes, lies in the point-leaf
distribution `poincarePointFoliation.distribution i`, and annihilates every `dJ_k`. -/
theorem libermann_transversality_erratum_counterexample :
    (metriplecticVectorField (sl2BasisVec 0) UpperHalfPlane.I = 0 ∧
      metriplecticVectorField (sl2BasisVec 0) UpperHalfPlane.I ∈
        poincarePointFoliation.distribution UpperHalfPlane.I ∧
      ∀ k : Fin 3, mvfderiv 𝓘(ℝ, ℂ) (momentCoord k) UpperHalfPlane.I
        (metriplecticVectorField (sl2BasisVec 0) UpperHalfPlane.I) = 0) ∧
    (metriplecticVectorField (-sl2BasisVec 0) UpperHalfPlane.I = 0 ∧
      metriplecticVectorField (-sl2BasisVec 0) UpperHalfPlane.I ∈
        poincarePointFoliation.distribution UpperHalfPlane.I ∧
      ∀ k : Fin 3, mvfderiv 𝓘(ℝ, ℂ) (momentCoord k) UpperHalfPlane.I
        (metriplecticVectorField (-sl2BasisVec 0) UpperHalfPlane.I) = 0) := by
  have h1 := metriplecticEquilibrium_sl2BasisVec_zero
  have h2 := metriplecticEquilibrium_neg_sl2BasisVec_zero
  refine ⟨⟨(metriplecticVectorField_eq_zero_iff sl2BasisVec_zero_mem_koszulCone _).mpr h1.symm,
      h1 ▸ metriplecticVectorField_equilibrium_mem_poincarePointFoliation
        sl2BasisVec_zero_mem_koszulCone,
      fun k ↦ h1 ▸ metriplecticVectorField_equilibrium_mvfderiv_momentCoord_eq_zero
        sl2BasisVec_zero_mem_koszulCone k⟩,
    ⟨(metriplecticVectorField_eq_zero_iff neg_sl2BasisVec_zero_mem_koszulCone _).mpr h2.symm,
      h2 ▸ metriplecticVectorField_equilibrium_mem_poincarePointFoliation
        neg_sl2BasisVec_zero_mem_koszulCone,
      fun k ↦ h2 ▸ metriplecticVectorField_equilibrium_mvfderiv_momentCoord_eq_zero
        neg_sl2BasisVec_zero_mem_koszulCone k⟩⟩

/-- Headline Theorem (Section 4, `tho2`): Casimir-dissipative metriplectic vector field, exact
Poincaré gradient-flow structure, unique equilibrium, global forward Riccati solution with
exponential convergence on `koszulUpperCone`, and strict Lyapunov dissipation on `ℍ \ {z_eq(β)}`. -/
theorem metriplectic_flow_poincareHalfPlane {β : sl2R} (hβ : β ∈ koszulUpperCone) :
    let hcone : β ∈ koszulCone := mem_koszulCone_of_mem_koszulUpperCone hβ
    (∀ z : ℍ, poincareComplexCoordBracket poincareCasimirHamiltonian z +
        metriplecticVectorComplex β (z : ℂ) = metriplecticVectorComplex β (z : ℂ)) ∧
      (∀ (z : ℍ) (v : ℂ), poincareMetric z (metriplecticVectorComplex β (z : ℂ)) v =
        (2 / sl2ConeQuad β) *
          mvfderiv 𝓘(ℝ, ℂ) (fun w : ℍ ↦ upperHalfPlaneMomentMap w (sl2Flip₂ β)) z v) ∧
      (∀ z : ℍ, poincareMetric z (metriplecticVectorComplex β (z : ℂ))
        (sl2FundamentalComplex (sl2Flip₂ β) z) = 0) ∧
      (∀ z : ℍ, metriplecticVectorComplex β (z : ℂ) = 0 ↔
        z = metriplecticEquilibrium β hcone) ∧
      (∀ z : ℍ, metriplecticFlow β hβ z 0 = z ∧
        (∀ t : ℝ, 0 ≤ t →
          HasDerivAt (fun s : ℝ ↦ (metriplecticFlow β hβ z s : ℂ))
            (metriplecticVectorComplex β (metriplecticFlow β hβ z t : ℂ)) t) ∧
        Tendsto (fun t : ℝ ↦ (metriplecticFlow β hβ z t : ℂ)) atTop
          (𝓝 (metriplecticEquilibrium β hcone : ℂ))) ∧
      (∀ z : ℍ,
        (0 < mvfderiv 𝓘(ℝ, ℂ) (fun w : ℍ ↦ upperHalfPlaneMomentMap w (sl2Flip₂ β)) z
          (metriplecticVectorField β z) ↔ z ≠ metriplecticEquilibrium β hcone)) :=
  ⟨metriplectic_total_rhs_eq_dissipative β,
    poincareMetric_metriplecticVectorComplex_eq_mvfderiv β,
    poincareMetric_metriplecticVectorComplex_sl2FundamentalComplex β,
    metriplecticVectorComplex_eq_zero_iff _,
    fun z ↦ ⟨metriplecticFlow_zero hβ z, fun _ ht ↦ hasDerivAt_metriplecticFlow hβ z ht,
      tendsto_metriplecticFlow_complex hβ z⟩,
    mvfderiv_momentMap_metriplecticVectorField_pos_iff _⟩

/-- Headline Theorem (Section 5, `tho3` Part 2): exact transversality of `metriplecticVectorField β`
to the point-leaf Libermann foliation `poincarePointFoliation` on `ℍ \ {z_eq(β)}`, breaking of
individual `J_k` conservation, Poincaré orthogonality to the Hamiltonian generator, and everywhere
tangency to the Casimir leaf `poincareFullFoliation`. -/
theorem metriplecticVectorField_transverse_libermann {β : sl2R} (hβ : β ∈ koszulCone) (z : ℍ) :
    (z ≠ metriplecticEquilibrium β hβ ↔
      metriplecticVectorField β z ∉ poincarePointFoliation.distribution z) ∧
    (z ≠ metriplecticEquilibrium β hβ ↔
      ∃ k : Fin 3, mvfderiv 𝓘(ℝ, ℂ) (momentCoord k) z (metriplecticVectorField β z) ≠ 0) ∧
    poincareMetric z (metriplecticVectorComplex β (z : ℂ))
      (sl2FundamentalComplex (sl2Flip₂ β) z) = 0 ∧
    mvfderiv 𝓘(ℝ, ℂ) poincareCasimirHamiltonian z (metriplecticVectorField β z) = 0 ∧
    metriplecticVectorField β z ∈ poincareFullFoliation.distribution z :=
  ⟨(metriplecticVectorField_not_mem_poincarePointFoliation_iff hβ z).symm,
    (exists_mvfderiv_momentCoord_metriplecticVectorField_ne_zero_iff hβ z).symm,
    poincareMetric_metriplecticVectorComplex_sl2FundamentalComplex β z,
    mvfderiv_poincareCasimirHamiltonian_metriplecticVectorField β z,
    metriplecticVectorField_mem_poincareFullFoliation β z⟩

end Papers.arxiv_2609_30976
