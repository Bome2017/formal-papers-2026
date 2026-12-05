module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chien V. Le and Kristof Cools,
   "Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE,
   Müller, and Multitrace Müller Integral Equations", arXiv:2608.08314 (v1),
   https://arxiv.org/abs/2608.08314. Original paper copyright (c) 2026 Chien V. Le and Kristof
   Cools, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.BoundaryElement.BlockConditioning
public import PaperLib.NumericalAnalysis.BoundaryElement.BlockVectorScaling
public import PaperLib.NumericalAnalysis.BoundaryElement.ProjectionRescaling
public import PaperLib.NumericalAnalysis.BoundaryElement.QuasiHelmholtzProjector
public import PaperLib.NumericalAnalysis.BoundaryElement.SurfaceMeshExt
public import Papers.arxiv_2608_08314.FarField
public import Papers.arxiv_2608_08314.GalerkinMatrices

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Low-Frequency Regularization of the Magnetic Field Integral Equation

Formalization of Section II.A–II.B (MFIE formulation, mixed RWG--BC and classical rotated-RWG
discretizations, quasi-Helmholtz projectors, right/left coefficient-space rescaling, discrete
Helmholtz bases, and the dual-basis row-ordering disproof and sharp repairs) of Chien V. Le
and Kristof Cools, *Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the
MFIE, Müller, and Multitrace Müller Integral Equations* (`arXiv:2608.08314v1`).

## Main declarations

* `Papers.arxiv_2608_08314.mfieContinuousOp`, `Papers.arxiv_2608_08314.mfieContinuousEq`,
  `Papers.arxiv_2608_08314.rwgExpansion`, `Papers.arxiv_2608_08314.mfieOpMatrix`,
  `Papers.arxiv_2608_08314.mfieSystemMatrix`, `Papers.arxiv_2608_08314.mfieRhsVector`.
* `Papers.arxiv_2608_08314.mfieRightRescaling`,
  `Papers.arxiv_2608_08314.l2CondNumber_mfieRightRescaling_eq`,
  `Papers.arxiv_2608_08314.isUnit_mfieRightRescaling`,
  `Papers.arxiv_2608_08314.hasVecScaling_mfieAuxUnknown`.
* `Papers.arxiv_2608_08314.helmholtzBasisComplex`,
  `Papers.arxiv_2608_08314.dualHelmholtzBasisComplex`,
  `Papers.arxiv_2608_08314.reorderedDualHelmholtzBasisComplex`,
  `Papers.arxiv_2608_08314.bcStarProjectorComplex`,
  `Papers.arxiv_2608_08314.bcSolenoidalProjectorComplex`,
  `Papers.arxiv_2608_08314.bcLeftRescaling`,
  `Papers.arxiv_2608_08314.dualHelmholtzBasisInv_mul_bcStarProjectorComplex_mul`,
  `Papers.arxiv_2608_08314.dualHelmholtzBasisInv_mul_bcSolenoidalProjectorComplex_mul`,
  `Papers.arxiv_2608_08314.dualHelmholtzBasisInv_mul_bcLeftRescaling_mul`,
  `Papers.arxiv_2608_08314.bcLeftRescaling_harmonic_blowup`,
  `Papers.arxiv_2608_08314.bcLeftRescaling_mulVec_harmonic`,
  `Papers.arxiv_2608_08314.not_isBlockLowerTri3_invGram_literalDual`,
  `Papers.arxiv_2608_08314.not_isBlockLowerTri3_invGram_octahedronMesh`,
  `Papers.arxiv_2608_08314.not_isBlockLowerTri3_invGram_torus7Mesh`,
  `Papers.arxiv_2608_08314.isBlockAntiLowerTri3_invGram_literalDual`,
  `Papers.arxiv_2608_08314.isBlockLowerTri3_invGram_reorderedDual`.

## Source correspondence

* `arXiv_qHP_MFIE_Mueller.tex`:
  * Section II.A (, , ,
    , lines 120–217): `mfieContinuousOp`, `mfieContinuousEq`,
    `rwgExpansion`, `mfieOpMatrix`, `mfieSystemMatrix`, `mfieRhsVector`,
    `classicalMFIESystemMatrix`, `classicalMFIERhsVector`.
  * Section II.B (, , ,
    , , lines 238–294):
    `euler_genus_relation`, `mfieRightRescaling`, `l2CondNumber_mfieRightRescaling_eq`,
    `isUnit_mfieRightRescaling`, `inv_mfieRightRescaling`,
    `hasVecScaling_mfieAuxUnknown`, `transformedMFIE_mulVec_iff`, `gramInvertedMFIE_mulVec_iff`,
    `bcStarProjectorComplex`, `bcSolenoidalProjectorComplex`, `bcLeftRescaling`.
  * Section II.B (, lines 320–353):
    `dualHelmholtzBasisInv_mul_bcStarProjectorComplex_mul`,
    `dualHelmholtzBasisInv_mul_bcSolenoidalProjectorComplex_mul`,
    `dualHelmholtzBasisInv_mul_bcLeftRescaling_mul`, `bcLeftRescaling_harmonic_blowup`,
    `bcLeftRescaling_mulVec_harmonic`, `not_isBlockLowerTri3_invGram_literalDual`,
    `not_isBlockLowerTri3_invGram_octahedronMesh`, `not_isBlockLowerTri3_invGram_torus7Mesh`,
    `isBlockAntiLowerTri3_invGram_literalDual`, `isBlockLowerTri3_invGram_reorderedDual`.
  * Stabilized MFIE block scaling, RHS balancing, conditioning convergence, and discrete far field
    appear in `Papers/arxiv_2608_08314/MFIEScaling.lean`.

## Formalization notes

* Dual-basis row ordering in  (lines 333–340) and
   /  (lines 297–319): under
  $\widetilde{D} = [\Lambda\;\mathrm{H}\;\Sigma]$, $\widetilde{D}^\top G D$ is block
  anti-upper-triangular (`IsBlockAntiUpperTri3`), so $D^{-1} G^{-1} \widetilde{D}^{-\top}$ is
  block anti-lower-triangular (`IsBlockAntiLowerTri3`) and provably fails `IsBlockLowerTri3` on
  any triangulated mesh with $N_v < N_f$ (including `octahedronMesh` and `torus7Mesh`).
  `stabilizedMFIE` preserves the exact scaling of  under
  both literal $\widetilde{D}$ and reordered
  $\widetilde{D}_{\mathrm{ord}} = [\Sigma\;\mathrm{H}\;\Lambda]$.
  See `Papers/arxiv_2608_08314/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2608_08314

open Asymptotics BoundaryElement Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Continuous and Discretized MFIE Formulations (`§II.A`) -/

section Formulation

/-- Continuous exterior MFIE operator $(\tfrac{1}{2} I - K^{(\kappa)}) j$ on $(\mathbb{R}^3,
\sigma)$ with normal `n`. -/
noncomputable def mfieContinuousOp (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (j : Euclid3 → Vec3C) (x : Euclid3) : Vec3C :=
  (1 / 2 : ℂ) • j x - mfieOp σ n κ j x

/-- Definitional expansion of `mfieContinuousOp`. -/
lemma mfieContinuousOp_def (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (j : Euclid3 → Vec3C) (x : Euclid3) :
    mfieContinuousOp σ n κ j x = (1 / 2 : ℂ) • j x - mfieOp σ n κ j x := by rfl

/-- Pointwise evaluation of `mfieContinuousOp`. -/
@[simp, grind =]
theorem mfieContinuousOp_apply (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ : ℂ)
    (j : Euclid3 → Vec3C) (x : Euclid3) :
    mfieContinuousOp σ n κ j x = (1 / 2 : ℂ) • j x - mfieOp σ n κ j x := by rfl

/-- Continuous MFIE equation:
$(\tfrac{1}{2} I - K^{(\kappa_0)}) \mathbf{j} = \mathbf{n} \times \mathbf{h}^{\mathrm{inc}}$
on $\sigma$. -/
def mfieContinuousEq (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ₀ : ℂ)
    (j hInc : Euclid3 → Vec3C) : Prop :=
  ∀ᵐ x ∂σ, mfieContinuousOp σ n κ₀ j x = crossVec3C (realToVec3C (n x)) (hInc x)

/-- Definitional expansion of `mfieContinuousEq`. -/
lemma mfieContinuousEq_def (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (κ₀ : ℂ)
    (j hInc : Euclid3 → Vec3C) :
    mfieContinuousEq σ n κ₀ j hInc ↔
      ∀ᵐ x ∂σ, mfieContinuousOp σ n κ₀ j x = crossVec3C (realToVec3C (n x)) (hInc x) := by
  rfl

/-- Discrete current expansion:
$\sum_n j_n \mathbf{f}_n(x)$ over an edge-indexed basis `f`. -/
def rwgExpansion {E : Type*} [Fintype E] (f : E → Euclid3 → Vec3C) (jVec : E → ℂ)
    (x : Euclid3) : Vec3C :=
  ∑ e : E, jVec e • f e x

/-- Definitional expansion of `rwgExpansion`. -/
lemma rwgExpansion_def {E : Type*} [Fintype E] (f : E → Euclid3 → Vec3C) (jVec : E → ℂ)
    (x : Euclid3) :
    rwgExpansion f jVec x = ∑ e : E, jVec e • f e x := by rfl

/-- Pointwise evaluation of `rwgExpansion`. -/
@[simp, grind =]
theorem rwgExpansion_apply {E : Type*} [Fintype E] (f : E → Euclid3 → Vec3C) (jVec : E → ℂ)
    (x : Euclid3) :
    rwgExpansion f jVec x = ∑ e : E, jVec e • f e x := by rfl

/-- Mixed Galerkin matrix $K^{(\kappa)}$:
$[K^{(\kappa)}]_{mk} = \langle g_m, K^{(\kappa)} f_k \rangle_{\times, \sigma}$. -/
noncomputable def mfieOpMatrix {α β : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) : Matrix α β ℂ :=
  skewGalerkinMatrix σ n g (fun k ↦ mfieOp σ n κ (f k))

/-- Definitional expansion of `mfieOpMatrix`. -/
lemma mfieOpMatrix_def {α β : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) :
    mfieOpMatrix σ n κ g f = skewGalerkinMatrix σ n g (fun k ↦ mfieOp σ n κ (f k)) := by rfl

/-- Entry evaluation of `mfieOpMatrix`. -/
@[simp, grind =]
theorem mfieOpMatrix_apply {α β : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) (m : α) (k : β) :
    mfieOpMatrix σ n κ g f m k = skewSurfacePairing σ n (g m) (mfieOp σ n κ (f k)) := by
  rw [mfieOpMatrix_def, skewGalerkinMatrix_apply]

/-- Discretized MFIE system matrix $\tfrac{1}{2} G - K$. -/
noncomputable def mfieSystemMatrix {α β : Type*} (G K : Matrix α β ℂ) : Matrix α β ℂ :=
  (1 / 2 : ℂ) • G - K

/-- Definitional expansion of `mfieSystemMatrix`. -/
lemma mfieSystemMatrix_def {α β : Type*} (G K : Matrix α β ℂ) :
    mfieSystemMatrix G K = (1 / 2 : ℂ) • G - K := by rfl

/-- Entry evaluation of `mfieSystemMatrix`. -/
@[simp, grind =]
theorem mfieSystemMatrix_apply {α β : Type*} (G K : Matrix α β ℂ) (m : α) (k : β) :
    mfieSystemMatrix G K m k = (1 / 2 : ℂ) * G m k - K m k := by rfl

/-- Discretized MFIE magnetic excitation vector
$[h^{\mathrm{inc}}]_m = \langle g_m, n \times h^{\mathrm{inc}} \rangle_{\times, \sigma}$. -/
noncomputable def mfieRhsVector {α : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g : α → Euclid3 → Vec3C) (hInc : Euclid3 → Vec3C) : α → ℂ :=
  skewRhsVector σ n g (fun x ↦ crossVec3C (realToVec3C (n x)) (hInc x))

/-- Definitional expansion of `mfieRhsVector`. -/
lemma mfieRhsVector_def {α : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g : α → Euclid3 → Vec3C) (hInc : Euclid3 → Vec3C) :
    mfieRhsVector σ n g hInc =
      skewRhsVector σ n g (fun x ↦ crossVec3C (realToVec3C (n x)) (hInc x)) := by rfl

/-- Entry evaluation of `mfieRhsVector`. -/
@[simp, grind =]
theorem mfieRhsVector_apply {α : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g : α → Euclid3 → Vec3C) (hInc : Euclid3 → Vec3C) (m : α) :
    mfieRhsVector σ n g hInc m =
      skewSurfacePairing σ n (g m) (fun x ↦ crossVec3C (realToVec3C (n x)) (hInc x)) := by
  rw [mfieRhsVector_def, skewRhsVector_apply]

/-- Classical rotated-RWG MFIE system matrix $\tfrac{1}{2} \widetilde{G} - \widetilde{K}$,
obtained by testing with $n \times f_m$. -/
noncomputable def classicalMFIESystemMatrix {α β : Type*} (σ : Measure Euclid3)
    (n : Euclid3 → Euclid3) (κ : ℂ) (f : α → Euclid3 → Vec3C) (fTrial : β → Euclid3 → Vec3C) :
    Matrix α β ℂ :=
  mfieSystemMatrix (skewGalerkinMatrix σ n (rotatedRwgTest n f) fTrial)
    (mfieOpMatrix σ n κ (rotatedRwgTest n f) fTrial)

/-- Definitional expansion of `classicalMFIESystemMatrix`. -/
lemma classicalMFIESystemMatrix_def {α β : Type*} (σ : Measure Euclid3)
    (n : Euclid3 → Euclid3) (κ : ℂ) (f : α → Euclid3 → Vec3C) (fTrial : β → Euclid3 → Vec3C) :
    classicalMFIESystemMatrix σ n κ f fTrial =
      mfieSystemMatrix (skewGalerkinMatrix σ n (rotatedRwgTest n f) fTrial)
        (mfieOpMatrix σ n κ (rotatedRwgTest n f) fTrial) := by rfl

/-- Classical rotated-RWG MFIE right-hand side vector $\widetilde{h}^{\mathrm{inc}}$. -/
noncomputable def classicalMFIERhsVector {α : Type*} (σ : Measure Euclid3)
    (n : Euclid3 → Euclid3) (f : α → Euclid3 → Vec3C) (hInc : Euclid3 → Vec3C) : α → ℂ :=
  mfieRhsVector σ n (rotatedRwgTest n f) hInc

/-- Definitional expansion of `classicalMFIERhsVector`. -/
lemma classicalMFIERhsVector_def {α : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (f : α → Euclid3 → Vec3C) (hInc : Euclid3 → Vec3C) :
    classicalMFIERhsVector σ n f hInc = mfieRhsVector σ n (rotatedRwgTest n f) hInc := by rfl

/-- Entry evaluation of `classicalMFIERhsVector` for unit normal $n$ and tangential $f_m$. -/
theorem classicalMFIERhsVector_apply_of_orthogonal {α : Type*} (σ : Measure Euclid3)
    (n : Euclid3 → Euclid3) (f : α → Euclid3 → Vec3C) (hInc : Euclid3 → Vec3C) (m : α)
    (hn : ∀ᵐ x ∂σ, ‖n x‖ = 1) (htan : ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (f m x) = 0) :
    classicalMFIERhsVector σ n f hInc m =
      -∫ x, dotVec3C (f m x) (crossVec3C (realToVec3C (n x)) (hInc x)) ∂σ := by
  rw [classicalMFIERhsVector_def, mfieRhsVector_apply, skewSurfacePairing_rotatedRwgTest_left
    σ n f m _ hn htan]

end Formulation

/-! ### Quasi-Helmholtz Projectors, Euler Relation, and Right Rescaling (`§II.B`) -/

section RightRescaling

/-- Euler genus identity:
$2g = N_e - N_f - N_v + 2$ where $2g = \dim W^{\mathrm{H}}$ on `ClosedOrientableSurfaceMesh`. -/
theorem euler_genus_relation (M : ClosedOrientableSurfaceMesh) :
    (Module.finrank ℝ M.quasiHarmonicSubspace : ℤ) =
      (Fintype.card M.E : ℤ) - (Fintype.card M.F : ℤ) - (Fintype.card M.V : ℤ) + 2 :=
  M.finrank_quasiHarmonicSubspace_int

/-- Right rescaling operator:
$P(\omega) = (\iota \omega c_0^{-1} d) P^{\Sigma} + P^{\Lambda\mathrm{H}}$. -/
noncomputable def mfieRightRescaling (M : ClosedOrientableSurfaceMesh) (c₀ d ω : ℝ) :
    Matrix M.E M.E ℂ :=
  projRescaling M.starProjectorComplex (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))

/-- Definitional expansion of `mfieRightRescaling`. -/
lemma mfieRightRescaling_def (M : ClosedOrientableSurfaceMesh) (c₀ d ω : ℝ) :
    mfieRightRescaling M c₀ d ω =
      projRescaling M.starProjectorComplex (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ)) := by
  rfl

/-- Explicit decomposition of `mfieRightRescaling`:
$P(\omega) = (\iota \omega c_0^{-1} d) P^{\Sigma} + P^{\Lambda\mathrm{H}}$. -/
theorem mfieRightRescaling_eq (M : ClosedOrientableSurfaceMesh) (c₀ d ω : ℝ) :
    mfieRightRescaling M c₀ d ω =
      (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ)) • M.starProjectorComplex +
        M.solenoidalProjectorComplex := by
  rw [mfieRightRescaling_def, projRescaling_def, M.one_sub_starProjectorComplex]

/-- Nonzero frequency factor `i * ω * c₀⁻¹ * d` when `c₀ ≠ 0`, `d ≠ 0`, and `ω ≠ 0`. -/
private lemma imagFreqFactor_ne_zero {c₀ d ω : ℝ} (hc₀ : c₀ ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) :
    Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ) ≠ 0 := by
  simp [Complex.I_ne_zero, hc₀, hd, hω]

/-- Invertibility of `mfieRightRescaling` when `c₀ ≠ 0`, `d ≠ 0`, and `ω ≠ 0`. -/
theorem isUnit_mfieRightRescaling (M : ClosedOrientableSurfaceMesh) {c₀ d ω : ℝ}
    (hc₀ : c₀ ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) :
    IsUnit (mfieRightRescaling M c₀ d ω) :=
  isUnit_projRescaling M.starProjectorComplex_mul_self (imagFreqFactor_ne_zero hc₀ hd hω)

/-- Explicit formula for `(mfieRightRescaling M c₀ d ω)⁻¹`:
$P(\omega)^{-1} = (\iota \omega c_0^{-1} d)^{-1} P^{\Sigma} + P^{\Lambda\mathrm{H}}$. -/
theorem inv_mfieRightRescaling (M : ClosedOrientableSurfaceMesh) {c₀ d ω : ℝ}
    (hc₀ : c₀ ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) :
    (mfieRightRescaling M c₀ d ω)⁻¹ =
      (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ • M.starProjectorComplex +
        M.solenoidalProjectorComplex := by
  rw [mfieRightRescaling_def,
    inv_projRescaling M.starProjectorComplex_mul_self (imagFreqFactor_ne_zero hc₀ hd hω),
    projRescaling_def, M.one_sub_starProjectorComplex]

/-- Exact $l_2$-condition number of `mfieRightRescaling M c₀ d ω` (Section II.B, line 272):
for $0 < c_0$, $0 < d$, and $0 < \omega \le c_0 / d$,
$\kappa_2(P(\omega)) = (\omega c_0^{-1} d)^{-1}$. -/
theorem l2CondNumber_mfieRightRescaling_eq (M : ClosedOrientableSurfaceMesh) {c₀ d ω : ℝ}
    (hc₀ : 0 < c₀) (hd : 0 < d) (hω : 0 < ω) (hω_le : ω ≤ c₀ / d) :
    (mfieRightRescaling M c₀ d ω).l2CondNumber = (ω * c₀⁻¹ * d)⁻¹ := by
  rw [mfieRightRescaling_def]
  exact l2CondNumber_projRescaling_imag_freq M.isHermitian_starProjectorComplex
    M.starProjectorComplex_mul_self M.starProjectorComplex_ne_zero
    (by rw [M.one_sub_starProjectorComplex]; exact M.solenoidalProjectorComplex_ne_zero)
    hc₀ hd hω hω_le

/-- Projector action of `mfieRightRescaling⁻¹` on the non-solenoidal component:
$P^{\Sigma} (P(\omega)^{-1} j) = (\iota \omega c_0^{-1} d)^{-1} P^{\Sigma} j$. -/
theorem starProjector_mulVec_inv_mfieRightRescaling (M : ClosedOrientableSurfaceMesh)
    {c₀ d ω : ℝ} (hc₀ : c₀ ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) (j : M.E → ℂ) :
    M.starProjectorComplex *ᵥ ((mfieRightRescaling M c₀ d ω)⁻¹ *ᵥ j) =
      (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ • (M.starProjectorComplex *ᵥ j) := by
  rw [Matrix.mulVec_mulVec, inv_mfieRightRescaling M hc₀ hd hω, Matrix.mul_add, Matrix.mul_smul,
    M.starProjectorComplex_mul_self, M.starProjectorComplex_mul_solenoidalProjectorComplex,
    add_zero, Matrix.smul_mulVec]

/-- Projector action of `mfieRightRescaling⁻¹` on the solenoidal component:
$P^{\Lambda\mathrm{H}} (P(\omega)^{-1} j) = P^{\Lambda\mathrm{H}} j$. -/
theorem solenoidalProjector_mulVec_inv_mfieRightRescaling (M : ClosedOrientableSurfaceMesh)
    {c₀ d ω : ℝ} (hc₀ : c₀ ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) (j : M.E → ℂ) :
    M.solenoidalProjectorComplex *ᵥ ((mfieRightRescaling M c₀ d ω)⁻¹ *ᵥ j) =
      M.solenoidalProjectorComplex *ᵥ j := by
  rw [Matrix.mulVec_mulVec, inv_mfieRightRescaling M hc₀ hd hω, Matrix.mul_add, Matrix.mul_smul,
    M.solenoidalProjectorComplex_mul_starProjectorComplex, smul_zero, zero_add,
    M.solenoidalProjectorComplex_mul_self]

/-- Balanced scaling of the auxiliary unknown
$\mathbf{i}(\omega) = P(\omega)^{-1} \mathbf{j}(\omega)$
(Section II.B,  and lines 261–264): if
$\|P^{\Sigma} \mathbf{j}(\omega)\| = \mathcal{O}(\omega)$ and
$\|P^{\Lambda\mathrm{H}} \mathbf{j}(\omega)\| = \mathcal{O}(1)$ as $\omega \to 0^+$, then
$\|P^{\Sigma} \mathbf{i}(\omega)\| = \mathcal{O}(1)$ and
$\|P^{\Lambda\mathrm{H}} \mathbf{i}(\omega)\| = \mathcal{O}(1)$. -/
theorem hasVecScaling_mfieAuxUnknown (M : ClosedOrientableSurfaceMesh) {c₀ d : ℝ}
    (hc₀ : 0 < c₀) (hd : 0 < d) (j : ℝ → M.E → ℂ)
    (hSigma : (fun ω ↦ ‖WithLp.toLp 2 (M.starProjectorComplex *ᵥ j ω)‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω)
    (hSol : (fun ω ↦ ‖WithLp.toLp 2 (M.solenoidalProjectorComplex *ᵥ j ω)‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ)) :
    ((fun ω ↦ ‖WithLp.toLp 2 (M.starProjectorComplex *ᵥ
        ((mfieRightRescaling M c₀ d ω)⁻¹ *ᵥ j ω))‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ)) ∧
    ((fun ω ↦ ‖WithLp.toLp 2 (M.solenoidalProjectorComplex *ᵥ
        ((mfieRightRescaling M c₀ d ω)⁻¹ *ᵥ j ω))‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ)) := by
  have h1 : (fun ω ↦ ‖WithLp.toLp 2 (M.starProjectorComplex *ᵥ
      ((mfieRightRescaling M c₀ d ω)⁻¹ *ᵥ j ω))‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ) := by
    have hcoeff : (fun ω : ℝ ↦ ‖(Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹‖)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω⁻¹ := by
      refine Asymptotics.IsBigO.of_bound (c₀ / d) ?_
      filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_inv, Complex.norm_mul, Complex.norm_mul,
        Complex.norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hω.le, Real.norm_of_nonneg hc₀.le,
        Real.norm_of_nonneg hd.le, Real.norm_of_nonneg (inv_nonneg.mpr hω.le)]
      have hle : (ω * c₀⁻¹ * d)⁻¹ ≤ (c₀ / d) * ω⁻¹ := by
        rw [div_eq_mul_inv]
        field_simp [hc₀.ne', hd.ne', hω.ne']
        rfl
      exact hle
    have hmul := hcoeff.mul hSigma
    have hnorm : (fun ω ↦ ‖WithLp.toLp 2 (M.starProjectorComplex *ᵥ
        ((mfieRightRescaling M c₀ d ω)⁻¹ *ᵥ j ω))‖) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun ω ↦ ‖(Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹‖ *
          ‖WithLp.toLp 2 (M.starProjectorComplex *ᵥ j ω)‖ := by
      filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
      rw [starProjector_mulVec_inv_mfieRightRescaling M hc₀.ne' hd.ne' hω.ne']
      change ‖(Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ •
          WithLp.toLp 2 (M.starProjectorComplex *ᵥ j ω)‖ = _
      exact norm_smul _ _
    have hid : (fun ω : ℝ ↦ ω⁻¹ * ω) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
      exact inv_mul_cancel₀ hω.ne'
    exact (hmul.congr' hnorm.symm id_eventuallyEq).trans_eventuallyEq hid
  have h2 : (fun ω ↦ ‖WithLp.toLp 2 (M.solenoidalProjectorComplex *ᵥ
      ((mfieRightRescaling M c₀ d ω)⁻¹ *ᵥ j ω))‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ) := by
    refine hSol.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    rw [solenoidalProjector_mulVec_inv_mfieRightRescaling M hc₀.ne' hd.ne' hω.ne']
  exact ⟨h1, h2⟩
where
  id_eventuallyEq : (fun ω : ℝ ↦ ω⁻¹ * ω) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω⁻¹ * ω :=
    Filter.EventuallyEq.rfl

/-- Algebraic equivalence between the mixed MFIE and the
right-transformed MFIE:
$M \mathbf{j} = \mathbf{h}^{\mathrm{inc}} \iff (M P(\omega)) \mathbf{i} = \mathbf{h}^{\mathrm{inc}}$
with $\mathbf{j} = P(\omega)\mathbf{i}$. -/
theorem transformedMFIE_mulVec_iff (M : ClosedOrientableSurfaceMesh) {c₀ d ω : ℝ}
    (S : Matrix M.E M.E ℂ) (i h : M.E → ℂ) :
    (S * mfieRightRescaling M c₀ d ω) *ᵥ i = h ↔
      S *ᵥ (mfieRightRescaling M c₀ d ω *ᵥ i) = h := by
  rw [Matrix.mulVec_mulVec]

/-- Equivalence between the right-transformed MFIE and the
Gram-inverted MFIE: when `IsUnit G`,
$((\tfrac{1}{2} G - K) P(\omega)) \mathbf{i} = \mathbf{h}^{\mathrm{inc}} \iff
((\tfrac{1}{2} I - G^{-1} K) P(\omega)) \mathbf{i} = G^{-1} \mathbf{h}^{\mathrm{inc}}$. -/
theorem gramInvertedMFIE_mulVec_iff (M : ClosedOrientableSurfaceMesh) {c₀ d ω : ℝ}
    {G K : Matrix M.E M.E ℂ} (hG : IsUnit G) (i h : M.E → ℂ) :
    (mfieSystemMatrix G K * mfieRightRescaling M c₀ d ω) *ᵥ i = h ↔
      (((1 / 2 : ℂ) • (1 : Matrix M.E M.E ℂ) - G⁻¹ * K) * mfieRightRescaling M c₀ d ω) *ᵥ i =
        G⁻¹ *ᵥ h := by
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hmat : G⁻¹ * mfieSystemMatrix G K = (1 / 2 : ℂ) • (1 : Matrix M.E M.E ℂ) - G⁻¹ * K := by
    rw [mfieSystemMatrix_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hGdet]
  constructor
  · intro heq
    calc (((1 / 2 : ℂ) • (1 : Matrix M.E M.E ℂ) - G⁻¹ * K) *
          mfieRightRescaling M c₀ d ω) *ᵥ i
        = ((G⁻¹ * mfieSystemMatrix G K) * mfieRightRescaling M c₀ d ω) *ᵥ i := by rw [← hmat]
      _ = G⁻¹ *ᵥ ((mfieSystemMatrix G K * mfieRightRescaling M c₀ d ω) *ᵥ i) := by
          rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = G⁻¹ *ᵥ h := by rw [heq]
  · intro heq
    have h1 : G⁻¹ *ᵥ ((mfieSystemMatrix G K * mfieRightRescaling M c₀ d ω) *ᵥ i) =
        G⁻¹ *ᵥ h := by
      calc G⁻¹ *ᵥ ((mfieSystemMatrix G K * mfieRightRescaling M c₀ d ω) *ᵥ i)
          = (G⁻¹ * (mfieSystemMatrix G K * mfieRightRescaling M c₀ d ω)) *ᵥ i := by
              rw [Matrix.mulVec_mulVec]
        _ = ((G⁻¹ * mfieSystemMatrix G K) * mfieRightRescaling M c₀ d ω) *ᵥ i := by
              rw [← Matrix.mul_assoc]
        _ = G⁻¹ *ᵥ h := by rw [hmat, heq]
    calc (mfieSystemMatrix G K * mfieRightRescaling M c₀ d ω) *ᵥ i
        = (1 : Matrix M.E M.E ℂ) *ᵥ
            ((mfieSystemMatrix G K * mfieRightRescaling M c₀ d ω) *ᵥ i) := by
            rw [Matrix.one_mulVec]
      _ = (G * G⁻¹) *ᵥ ((mfieSystemMatrix G K * mfieRightRescaling M c₀ d ω) *ᵥ i) := by
            rw [Matrix.mul_nonsing_inv _ hGdet]
      _ = G *ᵥ (G⁻¹ *ᵥ ((mfieSystemMatrix G K * mfieRightRescaling M c₀ d ω) *ᵥ i)) := by
            rw [← Matrix.mulVec_mulVec]
      _ = G *ᵥ (G⁻¹ *ᵥ h) := by rw [h1]
      _ = (G * G⁻¹) *ᵥ h := by rw [Matrix.mulVec_mulVec]
      _ = h := by rw [Matrix.mul_nonsing_inv _ hGdet, Matrix.one_mulVec]

end RightRescaling

/-! ### Discrete Helmholtz Bases, Dual-Basis Ordering, and Block Scaling (`§II.B`) -/

section DiscreteHelmholtzAnalysis

/-- Complexified discrete RWG Helmholtz basis matrix $D = [\Sigma\;\mathrm{H}\;\Lambda]$
(`Matrix M.E (M.HelmholtzIdx f₀ v₀) ℂ`). -/
noncomputable def helmholtzBasisComplex (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix M.E (M.HelmholtzIdx f₀ v₀) ℂ :=
  (M.helmholtzBasisMatrix f₀ v₀ bH).map Complex.ofReal

/-- Definitional expansion of `helmholtzBasisComplex`. -/
lemma helmholtzBasisComplex_def (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    helmholtzBasisComplex M f₀ v₀ bH =
      (M.helmholtzBasisMatrix f₀ v₀ bH).map Complex.ofReal := by rfl

/-- Inverse of `helmholtzBasisComplex`. -/
noncomputable def helmholtzBasisInvComplex (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix (M.HelmholtzIdx f₀ v₀) M.E ℂ :=
  (M.helmholtzBasisInv f₀ v₀ bH).map Complex.ofReal

/-- Definitional expansion of `helmholtzBasisInvComplex`. -/
lemma helmholtzBasisInvComplex_def (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    helmholtzBasisInvComplex M f₀ v₀ bH =
      (M.helmholtzBasisInv f₀ v₀ bH).map Complex.ofReal := by rfl

/-- Complexified literal BC dual Helmholtz basis matrix
$\widetilde{D} = [\Lambda\;\mathrm{H}\;\Sigma]$
(`Matrix M.E (M.DualHelmholtzIdx f₀ v₀) ℂ`). -/
noncomputable def dualHelmholtzBasisComplex (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix M.E (M.DualHelmholtzIdx f₀ v₀) ℂ :=
  (M.dualHelmholtzBasisMatrix f₀ v₀ bH).map Complex.ofReal

/-- Definitional expansion of `dualHelmholtzBasisComplex`. -/
lemma dualHelmholtzBasisComplex_def (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    dualHelmholtzBasisComplex M f₀ v₀ bH =
      (M.dualHelmholtzBasisMatrix f₀ v₀ bH).map Complex.ofReal := by rfl

/-- Inverse of `dualHelmholtzBasisComplex`. -/
noncomputable def dualHelmholtzBasisInvComplex (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix (M.DualHelmholtzIdx f₀ v₀) M.E ℂ :=
  (M.dualHelmholtzBasisInv f₀ v₀ bH).map Complex.ofReal

/-- Definitional expansion of `dualHelmholtzBasisInvComplex`. -/
lemma dualHelmholtzBasisInvComplex_def (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    dualHelmholtzBasisInvComplex M f₀ v₀ bH =
      (M.dualHelmholtzBasisInv f₀ v₀ bH).map Complex.ofReal := by rfl

/-- Reordered BC dual Helmholtz basis matrix $\widetilde{D}_{\mathrm{ord}} =
[\Sigma\;\mathrm{H}\;\Lambda]$, reversing the block columns of `dualHelmholtzBasisComplex` via
`antiDiagSwap`. -/
noncomputable def reorderedDualHelmholtzBasisComplex (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix M.E (M.HelmholtzIdx f₀ v₀) ℂ :=
  dualHelmholtzBasisComplex M f₀ v₀ bH *
    antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
      {v : M.V // v ≠ v₀} ℂ

/-- Definitional expansion of `reorderedDualHelmholtzBasisComplex`. -/
lemma reorderedDualHelmholtzBasisComplex_def (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    reorderedDualHelmholtzBasisComplex M f₀ v₀ bH =
      dualHelmholtzBasisComplex M f₀ v₀ bH *
        antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
          {v : M.V // v ≠ v₀} ℂ := by rfl

/-- Inverse of `reorderedDualHelmholtzBasisComplex`. -/
noncomputable def reorderedDualHelmholtzBasisInvComplex (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix (M.HelmholtzIdx f₀ v₀) M.E ℂ :=
  (antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
      {v : M.V // v ≠ v₀} ℂ)ᵀ *
    dualHelmholtzBasisInvComplex M f₀ v₀ bH

/-- Definitional expansion of `reorderedDualHelmholtzBasisInvComplex`. -/
lemma reorderedDualHelmholtzBasisInvComplex_def (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    reorderedDualHelmholtzBasisInvComplex M f₀ v₀ bH =
      (antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
          {v : M.V // v ≠ v₀} ℂ)ᵀ *
        dualHelmholtzBasisInvComplex M f₀ v₀ bH := by rfl

theorem helmholtzBasisInvComplex_mul_matrix (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    helmholtzBasisInvComplex M f₀ v₀ bH * helmholtzBasisComplex M f₀ v₀ bH = 1 := by
  rw [helmholtzBasisInvComplex_def, helmholtzBasisComplex_def]
  change (M.helmholtzBasisInv f₀ v₀ bH).map Complex.ofRealHom *
    (M.helmholtzBasisMatrix f₀ v₀ bH).map Complex.ofRealHom = 1
  rw [← Matrix.map_mul, M.helmholtzBasisInv_mul_matrix, Matrix.map_one Complex.ofRealHom rfl rfl]

theorem helmholtzBasisComplex_mul_inv (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    helmholtzBasisComplex M f₀ v₀ bH * helmholtzBasisInvComplex M f₀ v₀ bH = 1 := by
  rw [helmholtzBasisInvComplex_def, helmholtzBasisComplex_def]
  change (M.helmholtzBasisMatrix f₀ v₀ bH).map Complex.ofRealHom *
    (M.helmholtzBasisInv f₀ v₀ bH).map Complex.ofRealHom = 1
  rw [← Matrix.map_mul, M.helmholtzBasisMatrix_mul_inv, Matrix.map_one Complex.ofRealHom rfl rfl]

theorem dualHelmholtzBasisInvComplex_mul_matrix (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    dualHelmholtzBasisInvComplex M f₀ v₀ bH * dualHelmholtzBasisComplex M f₀ v₀ bH = 1 := by
  rw [dualHelmholtzBasisInvComplex_def, dualHelmholtzBasisComplex_def]
  change (M.dualHelmholtzBasisInv f₀ v₀ bH).map Complex.ofRealHom *
    (M.dualHelmholtzBasisMatrix f₀ v₀ bH).map Complex.ofRealHom = 1
  rw [← Matrix.map_mul, M.dualHelmholtzBasisInv_mul_matrix,
    Matrix.map_one Complex.ofRealHom rfl rfl]

theorem dualHelmholtzBasisComplex_mul_inv (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    dualHelmholtzBasisComplex M f₀ v₀ bH * dualHelmholtzBasisInvComplex M f₀ v₀ bH = 1 := by
  rw [dualHelmholtzBasisInvComplex_def, dualHelmholtzBasisComplex_def]
  change (M.dualHelmholtzBasisMatrix f₀ v₀ bH).map Complex.ofRealHom *
    (M.dualHelmholtzBasisInv f₀ v₀ bH).map Complex.ofRealHom = 1
  rw [← Matrix.map_mul, M.dualHelmholtzBasisMatrix_mul_inv,
    Matrix.map_one Complex.ofRealHom rfl rfl]

theorem helmholtzBasisMatrix_mulVec_inv_eq (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    (helmholtzBasisComplex M f₀ v₀ bH).mulVecLin.comp
        (helmholtzBasisInvComplex M f₀ v₀ bH).mulVecLin = LinearMap.id := by
  ext x e
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
    Matrix.mulVec_mulVec, helmholtzBasisComplex_mul_inv, Matrix.one_mulVec]

theorem reorderedDualHelmholtzBasisInvComplex_mul_matrix (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    reorderedDualHelmholtzBasisInvComplex M f₀ v₀ bH *
      reorderedDualHelmholtzBasisComplex M f₀ v₀ bH = 1 := by
  let S := antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
    {v : M.V // v ≠ v₀} ℂ
  rw [reorderedDualHelmholtzBasisInvComplex_def, reorderedDualHelmholtzBasisComplex_def]
  calc (Sᵀ * dualHelmholtzBasisInvComplex M f₀ v₀ bH) *
        (dualHelmholtzBasisComplex M f₀ v₀ bH * S)
      = Sᵀ * ((dualHelmholtzBasisInvComplex M f₀ v₀ bH *
          dualHelmholtzBasisComplex M f₀ v₀ bH) * S) := by simp only [Matrix.mul_assoc]
    _ = Sᵀ * ((1 : Matrix _ _ ℂ) * S) := by rw [dualHelmholtzBasisInvComplex_mul_matrix]
    _ = 1 := by rw [Matrix.one_mul, transpose_antiDiagSwap_mul]

theorem reorderedDualHelmholtzBasisComplex_mul_inv (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    reorderedDualHelmholtzBasisComplex M f₀ v₀ bH *
      reorderedDualHelmholtzBasisInvComplex M f₀ v₀ bH = 1 := by
  let S := antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
    {v : M.V // v ≠ v₀} ℂ
  rw [reorderedDualHelmholtzBasisInvComplex_def, reorderedDualHelmholtzBasisComplex_def]
  calc (dualHelmholtzBasisComplex M f₀ v₀ bH * S) *
        (Sᵀ * dualHelmholtzBasisInvComplex M f₀ v₀ bH)
      = dualHelmholtzBasisComplex M f₀ v₀ bH *
          ((S * Sᵀ) * dualHelmholtzBasisInvComplex M f₀ v₀ bH) := by simp only [Matrix.mul_assoc]
    _ = dualHelmholtzBasisComplex M f₀ v₀ bH *
          ((1 : Matrix _ _ ℂ) * dualHelmholtzBasisInvComplex M f₀ v₀ bH) := by
          rw [antiDiagSwap_mul_transpose]
    _ = 1 := by rw [Matrix.one_mul, dualHelmholtzBasisComplex_mul_inv]

/-- Exact block diagonalization of `starProjectorComplex` in `helmholtzBasisComplex`:
$D^{-1} P^{\Sigma} D = \mathrm{diag}(I, 0, 0)$. -/
theorem helmholtzBasisInv_mul_starProjectorComplex_mul (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    helmholtzBasisInvComplex M f₀ v₀ bH * M.starProjectorComplex *
        helmholtzBasisComplex M f₀ v₀ bH =
      blockDiag3 (α₁ := {f : M.F // f ≠ f₀})
        (α₂ := Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) (α₃ := {v : M.V // v ≠ v₀})
        1 0 0 := by
  have hreal := M.helmholtzBasisInv_mul_starProjector_mul f₀ v₀ bH
  have hmap :
      (M.helmholtzBasisInv f₀ v₀ bH * M.starProjector * M.helmholtzBasisMatrix f₀ v₀ bH).map
          Complex.ofReal =
        helmholtzBasisInvComplex M f₀ v₀ bH * M.starProjectorComplex *
          helmholtzBasisComplex M f₀ v₀ bH := by
    rw [helmholtzBasisInvComplex_def, helmholtzBasisComplex_def, M.starProjectorComplex_def]
    change (M.helmholtzBasisInv f₀ v₀ bH * M.starProjector *
        M.helmholtzBasisMatrix f₀ v₀ bH).map Complex.ofRealHom =
      (M.helmholtzBasisInv f₀ v₀ bH).map Complex.ofRealHom *
        M.starProjector.map Complex.ofRealHom *
        (M.helmholtzBasisMatrix f₀ v₀ bH).map Complex.ofRealHom
    rw [Matrix.map_mul, Matrix.map_mul]
  rw [← hmap, hreal]
  ext (i₁ | i₂ | i₃) (j₁ | j₂ | j₃) <;>
    simp [blockDiag3_def, Matrix.fromBlocks, Matrix.one_apply];
    split_ifs <;> simp

/-- Exact block diagonalization of `solenoidalProjectorComplex` in `helmholtzBasisComplex`:
$D^{-1} P^{\Lambda\mathrm{H}} D = \mathrm{diag}(0, I, I)$. -/
theorem helmholtzBasisInv_mul_solenoidalProjectorComplex_mul (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    helmholtzBasisInvComplex M f₀ v₀ bH * M.solenoidalProjectorComplex *
        helmholtzBasisComplex M f₀ v₀ bH =
      blockDiag3 (α₁ := {f : M.F // f ≠ f₀})
        (α₂ := Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) (α₃ := {v : M.V // v ≠ v₀})
        0 1 1 := by
  have hreal := M.helmholtzBasisInv_mul_solenoidalProjector_mul f₀ v₀ bH
  have hmap :
      (M.helmholtzBasisInv f₀ v₀ bH * M.solenoidalProjector * M.helmholtzBasisMatrix f₀ v₀ bH).map
          Complex.ofReal =
        helmholtzBasisInvComplex M f₀ v₀ bH * M.solenoidalProjectorComplex *
          helmholtzBasisComplex M f₀ v₀ bH := by
    rw [helmholtzBasisInvComplex_def, helmholtzBasisComplex_def,
      M.solenoidalProjectorComplex_def]
    change (M.helmholtzBasisInv f₀ v₀ bH * M.solenoidalProjector *
        M.helmholtzBasisMatrix f₀ v₀ bH).map Complex.ofRealHom =
      (M.helmholtzBasisInv f₀ v₀ bH).map Complex.ofRealHom *
        M.solenoidalProjector.map Complex.ofRealHom *
        (M.helmholtzBasisMatrix f₀ v₀ bH).map Complex.ofRealHom
    rw [Matrix.map_mul, Matrix.map_mul]
  rw [← hmap, hreal]
  ext (i₁ | i₂ | i₃) (j₁ | j₂ | j₃) <;>
    simp [blockDiag3_def, Matrix.fromBlocks, Matrix.one_apply] <;>
    split_ifs <;> simp

/-- Exact block diagonalization of `mfieRightRescaling` in `helmholtzBasisComplex`:
$D^{-1} P(\omega) D = \mathrm{diag}(\iota \omega c_0^{-1} d, 1, 1)$. -/
theorem helmholtzBasisInv_mul_mfieRightRescaling_mul (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) (c₀ d ω : ℝ) :
    helmholtzBasisInvComplex M f₀ v₀ bH * mfieRightRescaling M c₀ d ω *
        helmholtzBasisComplex M f₀ v₀ bH =
      blockDiag3 (α₁ := {f : M.F // f ≠ f₀})
        (α₂ := Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) (α₃ := {v : M.V // v ≠ v₀})
        (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ)) 1 1 := by
  rw [mfieRightRescaling_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
    helmholtzBasisInv_mul_starProjectorComplex_mul,
    helmholtzBasisInv_mul_solenoidalProjectorComplex_mul]
  ext (i₁ | i₂ | i₃) (j₁ | j₂ | j₃) <;> simp [blockDiag3_def]

/-- Exact block diagonalization of `(mfieRightRescaling M c₀ d ω)⁻¹` in `helmholtzBasisComplex`:
$D^{-1} P(\omega)^{-1} D = \mathrm{diag}((\iota \omega c_0^{-1} d)^{-1}, 1, 1)$. -/
theorem helmholtzBasisInv_mul_inv_mfieRightRescaling_mul (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) {c₀ d ω : ℝ} (hc₀ : c₀ ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) :
    helmholtzBasisInvComplex M f₀ v₀ bH * (mfieRightRescaling M c₀ d ω)⁻¹ *
        helmholtzBasisComplex M f₀ v₀ bH =
      blockDiag3 (α₁ := {f : M.F // f ≠ f₀})
        (α₂ := Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) (α₃ := {v : M.V // v ≠ v₀})
        ((Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹) 1 1 := by
  rw [inv_mfieRightRescaling M hc₀ hd hω, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul,
    Matrix.smul_mul, helmholtzBasisInv_mul_starProjectorComplex_mul,
    helmholtzBasisInv_mul_solenoidalProjectorComplex_mul]
  ext (i₁ | i₂ | i₃) (j₁ | j₂ | j₃) <;> simp [blockDiag3_def]

/-- BC-space non-solenoidal (dual star) quasi-Helmholtz projector
$\widetilde{P}^{\Lambda} = \widetilde{\Lambda}(\widetilde{\Lambda}^{\top}\widetilde{\Lambda})^{+}
\widetilde{\Lambda}^{\top}$ complexified to `ℂ`. In $\mathrm{BC}(\Gamma_h)$, the roles of
$\widetilde{\Sigma}$ and $\widetilde{\Lambda}$ are interchanged relative to
$\mathrm{RWG}(\Gamma_h)$. -/
noncomputable def bcStarProjectorComplex (M : ClosedOrientableSurfaceMesh) :
    Matrix M.E M.E ℂ :=
  (normalProj M.vertexEdgeMatrix).map Complex.ofReal

/-- BC-space solenoidal (dual loop plus quasi-harmonic) quasi-Helmholtz projector
$\widetilde{P}^{\Sigma\mathrm{H}} = I - \widetilde{P}^{\Lambda}$ complexified to `ℂ`. -/
noncomputable def bcSolenoidalProjectorComplex (M : ClosedOrientableSurfaceMesh) :
    Matrix M.E M.E ℂ :=
  (normalProjCompl M.vertexEdgeMatrix).map Complex.ofReal

/-- BC-space left rescaling operator scaling the BC solenoidal subspace
$\mathrm{range}(\widetilde{\Sigma}) \oplus W^{\mathrm{H}}$ by
$(\iota \omega c_0^{-1} d)^{-1}$ while leaving $\mathrm{range}(\widetilde{\Lambda})$ unscaled. -/
noncomputable def bcLeftRescaling (M : ClosedOrientableSurfaceMesh) (c₀ d ω : ℝ) :
    Matrix M.E M.E ℂ :=
  projRescaling (bcSolenoidalProjectorComplex M)
    (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹

/-- Complement relation $\widetilde{P}^{\Sigma\mathrm{H}} = I - \widetilde{P}^{\Lambda}$. -/
theorem bcSolenoidalProjectorComplex_eq_one_sub (M : ClosedOrientableSurfaceMesh) :
    bcSolenoidalProjectorComplex M = 1 - bcStarProjectorComplex M := by
  change Complex.ofRealHom.mapMatrix (normalProjCompl M.vertexEdgeMatrix) =
    1 - Complex.ofRealHom.mapMatrix (normalProj M.vertexEdgeMatrix)
  rw [normalProjCompl_def, map_sub, map_one]

/-- Complement relation $I - \widetilde{P}^{\Sigma\mathrm{H}} = \widetilde{P}^{\Lambda}$. -/
theorem one_sub_bcSolenoidalProjectorComplex (M : ClosedOrientableSurfaceMesh) :
    1 - bcSolenoidalProjectorComplex M = bcStarProjectorComplex M := by
  rw [bcSolenoidalProjectorComplex_eq_one_sub, sub_sub_cancel]

/-- Idempotence of the BC non-solenoidal projector:
$(\widetilde{P}^{\Lambda})^2 = \widetilde{P}^{\Lambda}$. -/
@[simp] theorem bcStarProjectorComplex_mul_self (M : ClosedOrientableSurfaceMesh) :
    bcStarProjectorComplex M * bcStarProjectorComplex M = bcStarProjectorComplex M := by
  change Complex.ofRealHom.mapMatrix (normalProj M.vertexEdgeMatrix) *
      Complex.ofRealHom.mapMatrix (normalProj M.vertexEdgeMatrix) =
    Complex.ofRealHom.mapMatrix (normalProj M.vertexEdgeMatrix)
  rw [← map_mul, normalProj_mul_self]

/-- Idempotence of the BC solenoidal projector:
$(\widetilde{P}^{\Sigma\mathrm{H}})^2 = \widetilde{P}^{\Sigma\mathrm{H}}$. -/
@[simp] theorem bcSolenoidalProjectorComplex_mul_self (M : ClosedOrientableSurfaceMesh) :
    bcSolenoidalProjectorComplex M * bcSolenoidalProjectorComplex M =
      bcSolenoidalProjectorComplex M := by
  change Complex.ofRealHom.mapMatrix (normalProjCompl M.vertexEdgeMatrix) *
      Complex.ofRealHom.mapMatrix (normalProjCompl M.vertexEdgeMatrix) =
    Complex.ofRealHom.mapMatrix (normalProjCompl M.vertexEdgeMatrix)
  rw [← map_mul, normalProjCompl_mul_self]

/-- Explicit decomposition of `bcLeftRescaling`:
$\widetilde{P}_{\mathrm{left}}(\omega) =
(\iota \omega c_0^{-1} d)^{-1} \widetilde{P}^{\Sigma\mathrm{H}} + \widetilde{P}^{\Lambda}$. -/
theorem bcLeftRescaling_eq (M : ClosedOrientableSurfaceMesh) (c₀ d ω : ℝ) :
    bcLeftRescaling M c₀ d ω =
      (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ • bcSolenoidalProjectorComplex M +
        bcStarProjectorComplex M := by
  rw [bcLeftRescaling, projRescaling_def, one_sub_bcSolenoidalProjectorComplex]

private lemma normalProj_vertexEdgeMatrix_mul_reducedVertexEdgeMatrix
    (M : ClosedOrientableSurfaceMesh) (v₀ : M.V) :
    normalProj M.vertexEdgeMatrix * M.reducedVertexEdgeMatrix v₀ =
      M.reducedVertexEdgeMatrix v₀ := by
  ext e v
  have h := congrFun (congrFun (normalProj_mul_eq M.vertexEdgeMatrix) e) v.val
  simpa only [Matrix.mul_apply, ClosedOrientableSurfaceMesh.reducedVertexEdgeMatrix_apply] using h

private lemma normalProj_vertexEdgeMatrix_mul_harmonicBasisMatrix
    (M : ClosedOrientableSurfaceMesh)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    normalProj M.vertexEdgeMatrix * M.harmonicBasisMatrix bH = 0 := by
  rw [normalProj_def, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc,
    Matrix.mul_assoc, M.vertexEdgeMatrix_transpose_mul_harmonicBasisMatrix bH,
    Matrix.mul_zero, Matrix.mul_zero]

private lemma normalProj_vertexEdgeMatrix_mul_reducedFaceEdgeMatrix
    (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) :
    normalProj M.vertexEdgeMatrix * M.reducedFaceEdgeMatrix f₀ = 0 := by
  have hface : normalProj M.vertexEdgeMatrix * M.faceEdgeMatrix = 0 := by
    rw [normalProj_def, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc,
      Matrix.mul_assoc, M.vertexEdgeMatrix_transpose_mul_faceEdgeMatrix,
      Matrix.mul_zero, Matrix.mul_zero]
  ext e f
  have h := congrFun (congrFun hface e) f.val
  simpa only [Matrix.mul_apply, ClosedOrientableSurfaceMesh.reducedFaceEdgeMatrix_apply,
    Matrix.zero_apply] using h

private lemma dualHelmholtzBasisInv_mul_normalProj_vertexEdgeMatrix_mul
    (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.dualHelmholtzBasisInv f₀ v₀ bH * normalProj M.vertexEdgeMatrix *
        M.dualHelmholtzBasisMatrix f₀ v₀ bH =
      Matrix.fromBlocks (1 : Matrix {v : M.V // v ≠ v₀} {v : M.V // v ≠ v₀} ℝ) 0 0 0 := by
  have hPD :
      normalProj M.vertexEdgeMatrix * M.dualHelmholtzBasisMatrix f₀ v₀ bH =
        M.dualHelmholtzBasisMatrix f₀ v₀ bH *
          Matrix.fromBlocks (1 : Matrix {v : M.V // v ≠ v₀} {v : M.V // v ≠ v₀} ℝ) 0 0 0 := by
    ext e idx
    rcases idx with v | (k | f)
    · have h1 :=
        congrFun (congrFun (normalProj_vertexEdgeMatrix_mul_reducedVertexEdgeMatrix M v₀) e) v
      simpa only [Matrix.mul_apply, Fintype.sum_sum_type,
        ClosedOrientableSurfaceMesh.dualHelmholtzBasisMatrix_apply_inl,
        ClosedOrientableSurfaceMesh.reducedVertexEdgeMatrix_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.one_apply,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h1
    · have h2 :=
        congrFun (congrFun (normalProj_vertexEdgeMatrix_mul_harmonicBasisMatrix M bH) e) k
      simpa only [Matrix.mul_apply, Fintype.sum_sum_type,
        ClosedOrientableSurfaceMesh.dualHelmholtzBasisMatrix_apply_inr_inl,
        ClosedOrientableSurfaceMesh.harmonicBasisMatrix_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero] using h2
    · have h3 :=
        congrFun (congrFun (normalProj_vertexEdgeMatrix_mul_reducedFaceEdgeMatrix M f₀) e) f
      simpa only [Matrix.mul_apply, Fintype.sum_sum_type,
        ClosedOrientableSurfaceMesh.dualHelmholtzBasisMatrix_apply_inr_inr,
        ClosedOrientableSurfaceMesh.reducedFaceEdgeMatrix_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero] using h3
  calc M.dualHelmholtzBasisInv f₀ v₀ bH * normalProj M.vertexEdgeMatrix *
        M.dualHelmholtzBasisMatrix f₀ v₀ bH
      = M.dualHelmholtzBasisInv f₀ v₀ bH *
          (normalProj M.vertexEdgeMatrix * M.dualHelmholtzBasisMatrix f₀ v₀ bH) :=
          Matrix.mul_assoc _ _ _
    _ = (M.dualHelmholtzBasisInv f₀ v₀ bH * M.dualHelmholtzBasisMatrix f₀ v₀ bH) *
          Matrix.fromBlocks 1 0 0 0 := by rw [hPD, ← Matrix.mul_assoc]
    _ = Matrix.fromBlocks 1 0 0 0 := by rw [M.dualHelmholtzBasisInv_mul_matrix, Matrix.one_mul]

/-- Exact block diagonalization of `bcStarProjectorComplex` in `dualHelmholtzBasisComplex`:
$\widetilde{D}^{-1} \widetilde{P}^{\Lambda} \widetilde{D} = \mathrm{diag}(I, 0, 0)$. -/
theorem dualHelmholtzBasisInv_mul_bcStarProjectorComplex_mul (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    dualHelmholtzBasisInvComplex M f₀ v₀ bH * bcStarProjectorComplex M *
        dualHelmholtzBasisComplex M f₀ v₀ bH =
      blockDiag3 (α₁ := {v : M.V // v ≠ v₀})
        (α₂ := Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) (α₃ := {f : M.F // f ≠ f₀})
        1 0 0 := by
  have hreal := dualHelmholtzBasisInv_mul_normalProj_vertexEdgeMatrix_mul M f₀ v₀ bH
  have hmap :
      (M.dualHelmholtzBasisInv f₀ v₀ bH * normalProj M.vertexEdgeMatrix *
          M.dualHelmholtzBasisMatrix f₀ v₀ bH).map Complex.ofReal =
        dualHelmholtzBasisInvComplex M f₀ v₀ bH * bcStarProjectorComplex M *
          dualHelmholtzBasisComplex M f₀ v₀ bH := by
    rw [dualHelmholtzBasisInvComplex_def, dualHelmholtzBasisComplex_def, bcStarProjectorComplex]
    change (M.dualHelmholtzBasisInv f₀ v₀ bH * normalProj M.vertexEdgeMatrix *
        M.dualHelmholtzBasisMatrix f₀ v₀ bH).map Complex.ofRealHom =
      (M.dualHelmholtzBasisInv f₀ v₀ bH).map Complex.ofRealHom *
        (normalProj M.vertexEdgeMatrix).map Complex.ofRealHom *
        (M.dualHelmholtzBasisMatrix f₀ v₀ bH).map Complex.ofRealHom
    rw [Matrix.map_mul, Matrix.map_mul]
  rw [← hmap, hreal]
  ext (i₁ | i₂ | i₃) (j₁ | j₂ | j₃) <;>
    simp [blockDiag3_def, Matrix.fromBlocks, Matrix.one_apply]
  split_ifs <;> simp

/-- Exact block diagonalization of `bcSolenoidalProjectorComplex` in `dualHelmholtzBasisComplex`:
$\widetilde{D}^{-1} \widetilde{P}^{\Sigma\mathrm{H}} \widetilde{D} = \mathrm{diag}(0, I, I)$. -/
theorem dualHelmholtzBasisInv_mul_bcSolenoidalProjectorComplex_mul
    (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    dualHelmholtzBasisInvComplex M f₀ v₀ bH * bcSolenoidalProjectorComplex M *
        dualHelmholtzBasisComplex M f₀ v₀ bH =
      blockDiag3 (α₁ := {v : M.V // v ≠ v₀})
        (α₂ := Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) (α₃ := {f : M.F // f ≠ f₀})
        0 1 1 := by
  rw [bcSolenoidalProjectorComplex_eq_one_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    dualHelmholtzBasisInvComplex_mul_matrix, dualHelmholtzBasisInv_mul_bcStarProjectorComplex_mul]
  ext (i₁ | i₂ | i₃) (j₁ | j₂ | j₃) <;>
    simp [blockDiag3_def, Matrix.fromBlocks, Matrix.one_apply]

/-- Exact block diagonalization of `bcLeftRescaling` in `dualHelmholtzBasisComplex`:
$\widetilde{D}^{-1} \widetilde{P}_{\mathrm{left}}(\omega) \widetilde{D} =
\mathrm{diag}(1, (\iota \omega c_0^{-1} d)^{-1}, (\iota \omega c_0^{-1} d)^{-1})$. -/
theorem dualHelmholtzBasisInv_mul_bcLeftRescaling_mul (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) (c₀ d ω : ℝ) :
    dualHelmholtzBasisInvComplex M f₀ v₀ bH * bcLeftRescaling M c₀ d ω *
        dualHelmholtzBasisComplex M f₀ v₀ bH =
      blockDiag3 (α₁ := {v : M.V // v ≠ v₀})
        (α₂ := Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) (α₃ := {f : M.F // f ≠ f₀})
        (1 : ℂ) ((Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹)
        ((Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹) := by
  rw [bcLeftRescaling_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
    dualHelmholtzBasisInv_mul_bcSolenoidalProjectorComplex_mul,
    dualHelmholtzBasisInv_mul_bcStarProjectorComplex_mul]
  ext (i₁ | i₂ | i₃) (j₁ | j₂ | j₃) <;> simp [blockDiag3_def, Matrix.one_apply]

/-- Algebraic BC left-rescaling obstruction for $g > 0$: on a mesh with positive quasi-harmonic
dimension ($\dim W^{\mathrm{H}} = 2g > 0$), conjugating the BC-space left rescaling operator
`bcLeftRescaling M c₀ d ω` by the dual discrete Helmholtz basis $\widetilde{D} =
[\Lambda\;\mathrm{H}\;\Sigma]$ multiplies every diagonal harmonic entry `(1, 1)` by
$(\iota \omega c_0^{-1} d)^{-1}$, so its norm blows up as $(c_0 / d)\,\omega^{-1}$ when
$\omega \to 0^+$. -/
theorem bcLeftRescaling_harmonic_blowup (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    (hg : 0 < Module.finrank ℝ M.quasiHarmonicSubspace) (c₀ d : ℝ)
    (hc₀ : 0 < c₀) (hd : 0 < d) :
    let k0 : Fin (Module.finrank ℝ M.quasiHarmonicSubspace) := ⟨0, hg⟩
    ∀ ω : ℝ, 0 < ω →
      ‖(dualHelmholtzBasisInvComplex M f₀ v₀ bH * bcLeftRescaling M c₀ d ω *
          dualHelmholtzBasisComplex M f₀ v₀ bH)
        (Sum.inr (Sum.inl k0)) (Sum.inr (Sum.inl k0))‖ = (c₀ / d) * ω⁻¹ := by
  intro k0 ω hω
  rw [dualHelmholtzBasisInv_mul_bcLeftRescaling_mul, blockDiag3_def, Matrix.fromBlocks_apply₂₂,
    Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    norm_inv, Complex.norm_mul, Complex.norm_mul, Complex.norm_mul, Complex.norm_I, one_mul,
    norm_inv, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hω.le, Real.norm_of_nonneg hc₀.le, Real.norm_of_nonneg hd.le]
  field_simp [hc₀.ne', hd.ne', hω.ne']

/-- Direct eigenvector action of `bcLeftRescaling` on the quasi-harmonic subspace: every
quasi-harmonic vector $h \in W^{\mathrm{H}}$ is an eigenvector of `bcLeftRescaling M c₀ d ω` with
eigenvalue $(\iota \omega c_0^{-1} d)^{-1}$, which blows up as $\mathcal{O}(\omega^{-1})$ when
$\omega \to 0^+$. -/
theorem bcLeftRescaling_mulVec_harmonic (M : ClosedOrientableSurfaceMesh)
    (c₀ d ω : ℝ) {h : EuclideanSpace ℝ M.E} (hh : h ∈ M.quasiHarmonicSubspace) :
    bcLeftRescaling M c₀ d ω *ᵥ (fun e ↦ ((h : EuclideanSpace ℝ M.E) e : ℂ)) =
      (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ •
        (fun e ↦ ((h : EuclideanSpace ℝ M.E) e : ℂ)) := by
  have hreal : normalProj M.vertexEdgeMatrix *ᵥ h.ofLp = 0 := by
    rw [mulVec_normalProj_eq_zero_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (M.mem_quasiHarmonicSubspace_iff.mp hh).2
  have hstar : bcStarProjectorComplex M *ᵥ (fun e ↦ ((h : EuclideanSpace ℝ M.E) e : ℂ)) = 0 := by
    ext e
    rw [bcStarProjectorComplex, Matrix.mulVec, dotProduct, Pi.zero_apply]
    simp only [Matrix.map_apply]
    have he := congrFun hreal e
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at he
    calc ∑ j : M.E, (((normalProj M.vertexEdgeMatrix e j : ℝ) : ℂ) * (h.ofLp j : ℂ))
        = ((∑ j : M.E, normalProj M.vertexEdgeMatrix e j * h.ofLp j : ℝ) : ℂ) := by
            push_cast; rfl
      _ = 0 := by rw [he, Complex.ofReal_zero]
  have hsol :
      bcSolenoidalProjectorComplex M *ᵥ (fun e ↦ ((h : EuclideanSpace ℝ M.E) e : ℂ)) =
        (fun e ↦ ((h : EuclideanSpace ℝ M.E) e : ℂ)) := by
    rw [bcSolenoidalProjectorComplex_eq_one_sub, Matrix.sub_mulVec, Matrix.one_mulVec, hstar,
      sub_zero]
  rw [bcLeftRescaling_eq, Matrix.add_mulVec, Matrix.smul_mulVec, hsol, hstar, add_zero]

/-- Dual-basis Gram pairing algebraic relation: under `IsUnit G`,
`(D̃ᵀ * G * D) * (D⁻¹ * G⁻¹ * D̃⁻ᵀ) = 1`. -/
theorem gramHelmholtzProduct_mul_inv (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    {G : Matrix M.E M.E ℂ} (hG : IsUnit G) :
    ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH) *
      (helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ *
        (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ) = 1 := by
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  calc ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH) *
        (helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ)
      = (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G *
          (helmholtzBasisComplex M f₀ v₀ bH * helmholtzBasisInvComplex M f₀ v₀ bH) *
          G⁻¹ * (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ := by simp only [Matrix.mul_assoc]
    _ = (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * (G * G⁻¹) *
          (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ := by
          rw [helmholtzBasisComplex_mul_inv, Matrix.mul_one, Matrix.mul_assoc _ G G⁻¹]
    _ = (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ := by
          rw [Matrix.mul_nonsing_inv _ hGdet, Matrix.mul_one]
    _ = (dualHelmholtzBasisInvComplex M f₀ v₀ bH * dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ := by
          rw [← Matrix.transpose_mul]
    _ = 1 := by rw [dualHelmholtzBasisInvComplex_mul_matrix, Matrix.transpose_one]

/-- Dual-basis Gram inverse left-inverse algebraic relation: under `IsUnit G`,
`(D⁻¹ * G⁻¹ * D̃⁻ᵀ) * (D̃ᵀ * G * D) = 1`. -/
theorem invGramHelmholtzProduct_mul (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    {G : Matrix M.E M.E ℂ} (hG : IsUnit G) :
    (helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ) *
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH) = 1 := by
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  calc (helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ) *
        ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH)
      = helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ *
          ((dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ * (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ) *
          G * helmholtzBasisComplex M f₀ v₀ bH := by simp only [Matrix.mul_assoc]
    _ = helmholtzBasisInvComplex M f₀ v₀ bH * (G⁻¹ * G) * helmholtzBasisComplex M f₀ v₀ bH := by
          rw [← Matrix.transpose_mul, dualHelmholtzBasisComplex_mul_inv, Matrix.transpose_one,
            Matrix.mul_one, Matrix.mul_assoc _ G⁻¹ G]
    _ = helmholtzBasisInvComplex M f₀ v₀ bH * helmholtzBasisComplex M f₀ v₀ bH := by
          rw [Matrix.nonsing_inv_mul _ hGdet, Matrix.mul_one]
    _ = 1 := helmholtzBasisInvComplex_mul_matrix M f₀ v₀ bH

/-- **Dual-Basis Ordering Disproof (General Form for , lines 333–340)**:
under literal dual basis orderings `D = [Σ H Λ]` and `D̃ = [Λ H Σ]`, on any closed orientable mesh
with `Fintype.card M.V < Fintype.card M.F` (such as any non-degenerate triangulated closed mesh,
where $N_v < N_f$ by Euler's formula) and any invertible Gram matrix `G`, the matrix
$D^{-1} G^{-1} \widetilde{D}^{-\top}$ cannot be block lower-triangular (`IsBlockLowerTri3`). -/
theorem not_isBlockLowerTri3_invGram_literalDual (M : ClosedOrientableSurfaceMesh)
    (hcard : Fintype.card M.V < Fintype.card M.F) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    {G : Matrix M.E M.E ℂ} (hG : IsUnit G) :
    ¬ IsBlockLowerTri3
        (helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ *
          (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ) := by
  have hv : Fintype.card {v : M.V // v ≠ v₀} = Fintype.card M.V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hf : Fintype.card {f : M.F // f ≠ f₀} = Fintype.card M.F - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hlt : Fintype.card {v : M.V // v ≠ v₀} < Fintype.card {f : M.F // f ≠ f₀} := by
    have hV : 1 ≤ Fintype.card M.V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  exact not_isBlockLowerTri3_of_mul_eq_one_of_card_lt hlt
    (invGramHelmholtzProduct_mul M f₀ v₀ bH hG)

/-- Invertible Gram-matrix witness on any `ClosedOrientableSurfaceMesh` realizing the exact
anti-upper-triangular dual-basis pairing `D̃ᵀ G D = antiDiagSwap` (`eq:Go_inv`). -/
private noncomputable def witnessGramAntiDiag (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix M.E M.E ℂ :=
  (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ *
    antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
      {v : M.V // v ≠ v₀} ℂ *
    helmholtzBasisInvComplex M f₀ v₀ bH

private noncomputable def witnessGramAntiDiagInv (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix M.E M.E ℂ :=
  helmholtzBasisComplex M f₀ v₀ bH *
    (antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
      {v : M.V // v ≠ v₀} ℂ)ᵀ *
    (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ

private lemma isUnit_witnessGramAntiDiag (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    IsUnit (witnessGramAntiDiag M f₀ v₀ bH) := by
  let S := antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
    {v : M.V // v ≠ v₀} ℂ
  refine ⟨⟨witnessGramAntiDiag M f₀ v₀ bH, witnessGramAntiDiagInv M f₀ v₀ bH, ?_, ?_⟩, rfl⟩
  · rw [witnessGramAntiDiag, witnessGramAntiDiagInv]
    calc ((dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ * S * helmholtzBasisInvComplex M f₀ v₀ bH) *
          (helmholtzBasisComplex M f₀ v₀ bH * Sᵀ * (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ)
        = (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ * (S *
            (helmholtzBasisInvComplex M f₀ v₀ bH * helmholtzBasisComplex M f₀ v₀ bH) * Sᵀ) *
            (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ * ((S * Sᵀ) *
            (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ) := by
            rw [helmholtzBasisInvComplex_mul_matrix, Matrix.mul_one, Matrix.mul_assoc]
      _ = (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ *
            (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ := by
            rw [antiDiagSwap_mul_transpose, Matrix.one_mul]
      _ = (dualHelmholtzBasisComplex M f₀ v₀ bH * dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ := by
            rw [← Matrix.transpose_mul]
      _ = 1 := by rw [dualHelmholtzBasisComplex_mul_inv, Matrix.transpose_one]
  · rw [witnessGramAntiDiag, witnessGramAntiDiagInv]
    calc (helmholtzBasisComplex M f₀ v₀ bH * Sᵀ * (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ) *
          ((dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ * S * helmholtzBasisInvComplex M f₀ v₀ bH)
        = helmholtzBasisComplex M f₀ v₀ bH * ((Sᵀ *
            ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ *
              (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ)) * S) *
            helmholtzBasisInvComplex M f₀ v₀ bH := by simp only [Matrix.mul_assoc]
      _ = helmholtzBasisComplex M f₀ v₀ bH * ((Sᵀ * S) *
            helmholtzBasisInvComplex M f₀ v₀ bH) := by
            rw [← Matrix.transpose_mul, dualHelmholtzBasisInvComplex_mul_matrix,
              Matrix.transpose_one, Matrix.mul_one, Matrix.mul_assoc]
      _ = helmholtzBasisComplex M f₀ v₀ bH * helmholtzBasisInvComplex M f₀ v₀ bH := by
            rw [transpose_antiDiagSwap_mul, Matrix.one_mul]
      _ = 1 := helmholtzBasisComplex_mul_inv M f₀ v₀ bH

private lemma isBlockAntiUpperTri3_witnessGramAntiDiag (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * witnessGramAntiDiag M f₀ v₀ bH *
        helmholtzBasisComplex M f₀ v₀ bH) := by
  let S := antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
    {v : M.V // v ≠ v₀} ℂ
  have heq :
      (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * witnessGramAntiDiag M f₀ v₀ bH *
          helmholtzBasisComplex M f₀ v₀ bH = S := by
    rw [witnessGramAntiDiag]
    calc (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ *
          ((dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ * S *
            helmholtzBasisInvComplex M f₀ v₀ bH) *
          helmholtzBasisComplex M f₀ v₀ bH
        = ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ) *
            (S * (helmholtzBasisInvComplex M f₀ v₀ bH * helmholtzBasisComplex M f₀ v₀ bH)) := by
            simp only [Matrix.mul_assoc]
      _ = (1 : Matrix _ _ ℂ) * (S * (1 : Matrix _ _ ℂ)) := by
            rw [← Matrix.transpose_mul, dualHelmholtzBasisInvComplex_mul_matrix,
              Matrix.transpose_one, helmholtzBasisInvComplex_mul_matrix]
      _ = S := by rw [Matrix.one_mul, Matrix.mul_one]
  rw [heq]
  exact isBlockAntiUpperTri3_antiDiagSwap _ _ _ ℂ

/-- **Concrete Counterexample on `octahedronMesh`** ($g = 0$, $N_v = 6 < 8 = N_f$):
there exists an invertible Gram matrix $G$ whose Helmholtz pairing
$\widetilde{D}^\top G D$ has the physical zero blocks (`IsBlockAntiUpperTri3`), yet
$D^{-1} G^{-1} \widetilde{D}^{-\top}$ fails `IsBlockLowerTri3`. -/
theorem not_isBlockLowerTri3_invGram_octahedronMesh (f₀ : octahedronMesh.F) (v₀ : octahedronMesh.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ octahedronMesh.quasiHarmonicSubspace)) ℝ
      octahedronMesh.quasiHarmonicSubspace) :
    ∃ G : Matrix octahedronMesh.E octahedronMesh.E ℂ,
      IsUnit G ∧
      IsBlockAntiUpperTri3
        ((dualHelmholtzBasisComplex octahedronMesh f₀ v₀ bH)ᵀ * G *
          helmholtzBasisComplex octahedronMesh f₀ v₀ bH) ∧
      ¬ IsBlockLowerTri3
          (helmholtzBasisInvComplex octahedronMesh f₀ v₀ bH * G⁻¹ *
            (dualHelmholtzBasisInvComplex octahedronMesh f₀ v₀ bH)ᵀ) :=
  ⟨witnessGramAntiDiag octahedronMesh f₀ v₀ bH,
    isUnit_witnessGramAntiDiag octahedronMesh f₀ v₀ bH,
    isBlockAntiUpperTri3_witnessGramAntiDiag octahedronMesh f₀ v₀ bH,
    not_isBlockLowerTri3_invGram_literalDual octahedronMesh
      card_vertices_lt_card_faces_octahedronMesh f₀ v₀ bH
      (isUnit_witnessGramAntiDiag octahedronMesh f₀ v₀ bH)⟩

/-- **Concrete Counterexample on `torus7Mesh`** ($g = 1$, $N_v = 7 < 14 = N_f$):
there exists an invertible Gram matrix $G$ whose Helmholtz pairing
$\widetilde{D}^\top G D$ has the physical zero blocks (`IsBlockAntiUpperTri3`), yet
$D^{-1} G^{-1} \widetilde{D}^{-\top}$ fails `IsBlockLowerTri3`. -/
theorem not_isBlockLowerTri3_invGram_torus7Mesh (f₀ : torus7Mesh.F) (v₀ : torus7Mesh.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ torus7Mesh.quasiHarmonicSubspace)) ℝ
      torus7Mesh.quasiHarmonicSubspace) :
    ∃ G : Matrix torus7Mesh.E torus7Mesh.E ℂ,
      IsUnit G ∧
      IsBlockAntiUpperTri3
        ((dualHelmholtzBasisComplex torus7Mesh f₀ v₀ bH)ᵀ * G *
          helmholtzBasisComplex torus7Mesh f₀ v₀ bH) ∧
      ¬ IsBlockLowerTri3
          (helmholtzBasisInvComplex torus7Mesh f₀ v₀ bH * G⁻¹ *
            (dualHelmholtzBasisInvComplex torus7Mesh f₀ v₀ bH)ᵀ) :=
  ⟨witnessGramAntiDiag torus7Mesh f₀ v₀ bH,
    isUnit_witnessGramAntiDiag torus7Mesh f₀ v₀ bH,
    isBlockAntiUpperTri3_witnessGramAntiDiag torus7Mesh f₀ v₀ bH,
    not_isBlockLowerTri3_invGram_literalDual torus7Mesh card_vertices_lt_card_faces_torus7Mesh
      f₀ v₀ bH (isUnit_witnessGramAntiDiag torus7Mesh f₀ v₀ bH)⟩

/-- **Sharp Formulation (Form 1 — Anti-Triangular Duality under literal $\widetilde{D} =
[\Lambda\;\mathrm{H}\;\Sigma]$)**: when $\widetilde{D}^\top G D$ is `IsBlockAntiUpperTri3`
(reflecting the vanishing local-loop/non-solenoidal BC--RWG Gram blocks) and `IsUnit G`, then
$D^{-1} G^{-1} \widetilde{D}^{-\top}$ is `IsBlockAntiLowerTri3`. -/
theorem isBlockAntiLowerTri3_invGram_literalDual (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (hanti : IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH)) :
    IsBlockAntiLowerTri3
      (helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ) :=
  isBlockAntiLowerTri3_inv_of_isBlockAntiUpperTri3 (gramHelmholtzProduct_mul_inv M f₀ v₀ bH hG)
    hanti

/-- **Sharp Formulation (Form 2 — Reordered Dual Basis $\widetilde{D}_{\mathrm{ord}} =
[\Sigma\;\mathrm{H}\;\Lambda]$)**: reordering the BC columns to match trial block sizes restores
exact block lower-triangularity (`IsBlockLowerTri3`) of
$D^{-1} G^{-1} \widetilde{D}_{\mathrm{ord}}^{-\top}$. -/
theorem isBlockLowerTri3_invGram_reorderedDual (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (hanti : IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH)) :
    IsBlockLowerTri3
      (helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ *
        (reorderedDualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ) := by
  have hantiInv := isBlockAntiLowerTri3_invGram_literalDual M f₀ v₀ bH hG hanti
  let A := helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ *
    (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ
  have heq :
      helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ *
          (reorderedDualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ =
        A * antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
          {v : M.V // v ≠ v₀} ℂ := by
    rw [reorderedDualHelmholtzBasisInvComplex_def, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [A, Matrix.mul_assoc]
  rw [heq, isBlockLowerTri3_iff]
  refine ⟨fun i₁ j₂ ↦ ?_, fun i₁ j₃ ↦ ?_, fun i₂ j₃ ↦ ?_⟩
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, antiDiagSwap_apply, blockRevEquiv3_inl,
      blockRevEquiv3_inr_inl, blockRevEquiv3_inr_inr, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, add_zero, zero_add]
    exact hantiInv.apply₁₂ i₁ j₂
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, antiDiagSwap_apply, blockRevEquiv3_inl,
      blockRevEquiv3_inr_inl, blockRevEquiv3_inr_inr, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Sum.inr.injEq, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, add_zero]
    exact hantiInv.apply₁₁ i₁ j₃
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, antiDiagSwap_apply, blockRevEquiv3_inl,
      blockRevEquiv3_inr_inl, blockRevEquiv3_inr_inr, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Sum.inr.injEq, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, add_zero]
    exact hantiInv.apply₂₁ i₂ j₃

end DiscreteHelmholtzAnalysis

end Papers.arxiv_2608_08314
