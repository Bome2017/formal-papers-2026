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

public import PaperLib.NumericalAnalysis.BoundaryElement.BlockScaling
public import PaperLib.NumericalAnalysis.BoundaryElement.MaxwellPlaneWave
public import PaperLib.NumericalAnalysis.BoundaryElement.QuasiHelmholtzProjector
public import PaperLib.NumericalAnalysis.BoundaryElement.SurfaceMeshExt
public import Papers.arxiv_2608_08314.GalerkinMatrices
public import Papers.arxiv_2608_08314.IntegralOperators
public import Papers.arxiv_2608_08314.MFIE
public import Papers.arxiv_2608_08314.Mueller

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
# Implementation Details and Asymptotic Complexity

Formalization of Section V.A–V.D (analytical static extraction in the regularized MFIE block
$R^{sl}$ and both magnetic/electric excitation components $r_s$, static-extracted Müller
off-diagonal single-layer operators vs. quadrature residual blowup, multitrace Müller joint
identity--static extraction with a concrete `(octahedronMesh, torus7Mesh)` witness, barycentric
refinement factor of six, and asymptotic complexity) of Chien V. Le and Kristof Cools,
*Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE, Müller,
and Multitrace Müller Integral Equations* (`arXiv:2608.08314v1`).

## Main declarations

* `Papers.arxiv_2608_08314.HasStaticMFIECancellation`,
  `Papers.arxiv_2608_08314.mfieFourBlockDecomposition`,
  `Papers.arxiv_2608_08314.mfieRslBlock`,
  `Papers.arxiv_2608_08314.mfieRslBlock_eq_ext_of_static_vanishing`,
  `Papers.arxiv_2608_08314.mfieRslBlock_eq_ext_of_static_cancellation`,
  `Papers.arxiv_2608_08314.extractedGreenGrad_eq_paper_formula`,
  `Papers.arxiv_2608_08314.mfieOpExtMatrix`,
  `Papers.arxiv_2608_08314.hasBlockScaling3_mfieRslBlock_ext`,
  `Papers.arxiv_2608_08314.mfieRslBlock_quadrature_blowup`,
  `Papers.arxiv_2608_08314.mfieRhsSolenoidalScaled`,
  `Papers.arxiv_2608_08314.mfieRhsTwoTermDecomp`,
  `Papers.arxiv_2608_08314.starRowTestField`,
  `Papers.arxiv_2608_08314.isBigO_mfieRhsSolenoidal_planeWave`,
  `Papers.arxiv_2608_08314.isBigO_muellerElectricRhsSolenoidal_planeWave`,
  `Papers.arxiv_2608_08314.mfieRhsSolenoidal_quadrature_blowup`.
* `Papers.arxiv_2608_08314.muellerOffDiagContinuousExt_isBigO`,
  `Papers.arxiv_2608_08314.muellerOffDiag_independent_quadrature_blowup`.
* `Papers.arxiv_2608_08314.HasStaticMFMTCancellation`,
  `Papers.arxiv_2608_08314.mtDiag_halfGram_vanishes`,
  `Papers.arxiv_2608_08314.mtDiag_static_vanishes_of_dis_vanishing`,
  `Papers.arxiv_2608_08314.mtOffDiag_joint_vs_separate_mismatch`,
  `Papers.arxiv_2608_08314.mtOffDiag_joint_vs_separate_of_cancellation`.
* `Papers.arxiv_2608_08314.barycentricRefinementFaces`,
  `Papers.arxiv_2608_08314.barycentricRefinementEdges`,
  `Papers.arxiv_2608_08314.barycentricRefinementEdges_eq_six_mul`,
  `Papers.arxiv_2608_08314.isLittleO_linear_vs_quadratic`,
  `Papers.arxiv_2608_08314.isBigO_quasilinear_add_linear`,
  `Papers.arxiv_2608_08314.isLittleO_linear_vs_quasilinear`.

## Source correspondence

* `arXiv_qHP_MFIE_Mueller.tex`:
  * Section V.A (, , ,
    lines 652–712): MFIE static extraction, `mfieRslBlock`, `mfieRhsSolenoidalScaled`.
  * Section V.B (lines 713–736): `muellerOffDiagContinuousExt_isBigO`,
    `muellerOffDiag_independent_quadrature_blowup`.
  * Section V.C (, , lines 737–768):
    `HasStaticMFMTCancellation`, diagonal/off-diagonal extraction, concrete witness.
  * Section V.D (lines 769–776): barycentric refinement counts and asymptotic complexity.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_08314

open Asymptotics BoundaryElement Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Private Norm, Integrability, and Sum Helpers -/

private lemma piLp_toLp_norm_le_sum {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖WithLp.toLp 2 v‖ ≤ ∑ i : ι, ‖v i‖ := by
  classical
  have hv : WithLp.toLp 2 v = ∑ i : ι, v i • EuclideanSpace.single i (1 : ℂ) := by
    ext i; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  rw [hv]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one]

private lemma l2OpNorm_le_sum_norm {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℂ) :
    l2OpNorm B ≤ ∑ i : m, ∑ j : n, ‖B i j‖ := by
  classical
  open Matrix.Norms.L2Operator in
  rw [l2OpNorm_eq_norm, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun x ↦ ?_
  change ‖WithLp.toLp 2 (B *ᵥ x.ofLp)‖ ≤ (∑ i : m, ∑ j : n, ‖B i j‖) * ‖x‖
  refine (piLp_toLp_norm_le_sum (B *ᵥ x.ofLp)).trans ?_
  calc ∑ i : m, ‖(B *ᵥ x.ofLp) i‖
      ≤ ∑ i : m, (∑ j : n, ‖B i j‖) * ‖x‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [Matrix.mulVec, dotProduct]
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ ↦ by rw [norm_mul]; gcongr; exact PiLp.norm_apply_le x j
    _ = (∑ i : m, ∑ j : n, ‖B i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm

private lemma l2OpNorm_pos_of_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} (hA : A ≠ 0) : 0 < l2OpNorm A := by
  refine lt_of_le_of_ne (l2OpNorm_nonneg A) fun h0 ↦ hA ?_
  ext i j
  have hle := norm_entry_le_l2OpNorm A i j
  rw [← h0] at hle
  exact norm_le_zero_iff.mp hle

private lemma isBigO_finsetSum {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {A : ι → ℝ → E} {g : ℝ → ℝ} {l : Filter ℝ} (hA : ∀ i ∈ s, A i =O[l] g) :
    (fun ω ↦ ∑ i ∈ s, A i ω) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Asymptotics.isBigO_zero]
  | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hA a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

private lemma integrable_finsetSum {ι E : Type*} [NormedAddCommGroup E] {σ : Measure Euclid3}
    (s : Finset ι) {f : ι → Euclid3 → E} (hf : ∀ i ∈ s, Integrable (f i) σ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_inv_imagFreqFactor_of_pos {c₀ d ω : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d)
    (hω : 0 < ω) :
    ‖(Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹‖ = (c₀ / d) * ω⁻¹ := by
  rw [norm_inv, Complex.norm_mul, Complex.norm_mul, Complex.norm_mul, Complex.norm_I, one_mul,
    norm_inv, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hω.le, Real.norm_of_nonneg hc₀.le, Real.norm_of_nonneg hd.le]
  field_simp [hc₀.ne', hd.ne', hω.ne']

/-! ### Section V.A: MFIE Static Extraction and Right-Hand Side Scaling -/

section MFIEImplementation

/-- Continuous static MFIE cancellation predicate (, line 657):
$\langle g, (\tfrac{1}{2} I - K^{(0)}) f \rangle_{\times, \sigma} = 0$. -/
def HasStaticMFIECancellation (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g f : Euclid3 → Vec3C) : Prop :=
  skewSurfacePairing σ n g (fun x ↦ (1 / 2 : ℂ) • f x - mfieOpStatic σ n f x) = 0

/-- Definitional characterization of `HasStaticMFIECancellation`. -/
lemma hasStaticMFIECancellation_def (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g f : Euclid3 → Vec3C) :
    HasStaticMFIECancellation σ n g f ↔
      skewSurfacePairing σ n g (fun x ↦ (1 / 2 : ℂ) • f x - mfieOpStatic σ n f x) = 0 := Iff.rfl

/-- Equivalence characterization of `HasStaticMFIECancellation`. -/
@[simp, grind =]
theorem hasStaticMFIECancellation_iff (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g f : Euclid3 → Vec3C) :
    HasStaticMFIECancellation σ n g f ↔
      skewSurfacePairing σ n g (fun x ↦ (1 / 2 : ℂ) • f x - mfieOpStatic σ n f x) = 0 := Iff.rfl

/-- Under `HasStaticMFIECancellation`, the `(m, k)` entry of the static MFIE Galerkin matrix
$\tfrac{1}{2} G - K^{(0)}$ vanishes. -/
theorem mfieSystemMatrix_static_apply_eq_zero_of_cancellation {α β : Type*}
    {σ : Measure Euclid3} (n : Euclid3 → Euclid3) (g : α → Euclid3 → Vec3C)
    (f : β → Euclid3 → Vec3C) (m : α) (k : β)
    (hf : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x)) (f k x)) σ)
    (hK : Integrable
      (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x)) (mfieOpStatic σ n (f k) x)) σ)
    (hcan : HasStaticMFIECancellation σ n (g m) (f k)) :
    mfieSystemMatrix (skewGalerkinMatrix σ n g f) (mfieOpMatrix σ n 0 g f) m k = 0 := by
  have hf_smul : Integrable
      (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x)) ((1 / 2 : ℂ) • f k x)) σ :=
    (hf.const_mul (1 / 2 : ℂ)).congr (Filter.Eventually.of_forall fun x ↦
      (dotVec3C_smul_right _ _ _).symm)
  have hop : mfieOp σ n 0 (f k) = mfieOpStatic σ n (f k) :=
    funext fun x ↦ (mfieOpStatic_def σ n (f k) x).symm
  rw [mfieSystemMatrix_apply, skewGalerkinMatrix_apply, mfieOpMatrix_apply, hop,
    ← skewSurfacePairing_smul_right σ n (g m) (1 / 2 : ℂ) (f k),
    ← skewSurfacePairing_sub_right hf_smul hK]
  exact (hasStaticMFIECancellation_iff σ n (g m) (f k)).mp hcan

/-- Projected non-solenoidal-to-solenoidal MFIE operator block (`§V.A`, line 670):
$R^{sl} = (\iota \omega c_0^{-1} d)^{-1} P^\Sigma G^{-1} K P^{\Lambda\mathrm{H}}$. -/
noncomputable def mfieRslBlock (M : ClosedOrientableSurfaceMesh) (c₀ d ω : ℝ)
    (G K : Matrix M.E M.E ℂ) : Matrix M.E M.E ℂ :=
  (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ •
    (M.starProjectorComplex * G⁻¹ * K * M.solenoidalProjectorComplex)

/-- Definitional expansion of `mfieRslBlock`. -/
lemma mfieRslBlock_def (M : ClosedOrientableSurfaceMesh) (c₀ d ω : ℝ)
    (G K : Matrix M.E M.E ℂ) :
    mfieRslBlock M c₀ d ω G K =
      (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ •
        (M.starProjectorComplex * G⁻¹ * K * M.solenoidalProjectorComplex) := by rfl

/-- Entry evaluation of `mfieRslBlock`. -/
@[simp, grind =]
theorem mfieRslBlock_apply (M : ClosedOrientableSurfaceMesh) (c₀ d ω : ℝ)
    (G K : Matrix M.E M.E ℂ) (i j : M.E) :
    mfieRslBlock M c₀ d ω G K i j =
      (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ *
        (M.starProjectorComplex * G⁻¹ * K * M.solenoidalProjectorComplex) i j := by rfl

/-- Four-block quasi-Helmholtz decomposition of the rescaled MFIE matrix (`§V.A`, lines
668–673). -/
theorem mfieFourBlockDecomposition (M : ClosedOrientableSurfaceMesh) {c₀ d ω : ℝ}
    (hc₀ : c₀ ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) (G K : Matrix M.E M.E ℂ) :
    (mfieRightRescaling M c₀ d ω)⁻¹ * G⁻¹ * K * mfieRightRescaling M c₀ d ω =
      M.starProjectorComplex * G⁻¹ * K * M.starProjectorComplex +
        (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ •
          (M.starProjectorComplex * G⁻¹ * K * M.solenoidalProjectorComplex) +
        (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ)) •
          (M.solenoidalProjectorComplex * G⁻¹ * K * M.starProjectorComplex) +
        M.solenoidalProjectorComplex * G⁻¹ * K * M.solenoidalProjectorComplex := by
  have hα : Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, hc₀, hd, hω]
  rw [inv_mfieRightRescaling M hc₀ hd hω, mfieRightRescaling_eq M c₀ d ω]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    smul_smul, mul_inv_cancel₀ hα, one_smul, Matrix.mul_assoc]
  abel

/-- Under $P^\Sigma G^{-1} K_0 P^{\Lambda\mathrm{H}} = 0$, `mfieRslBlock` of
$K_0 + K_{\mathrm{ext}}$ equals `mfieRslBlock` of $K_{\mathrm{ext}}$ alone. -/
theorem mfieRslBlock_eq_ext_of_static_vanishing (M : ClosedOrientableSurfaceMesh)
    (c₀ d ω : ℝ) (G K₀ Kext : Matrix M.E M.E ℂ)
    (hstat : M.starProjectorComplex * G⁻¹ * K₀ * M.solenoidalProjectorComplex = 0) :
    mfieRslBlock M c₀ d ω G (K₀ + Kext) = mfieRslBlock M c₀ d ω G Kext := by
  rw [mfieRslBlock_def, mfieRslBlock_def, Matrix.mul_add, Matrix.add_mul, hstat, zero_add]

private lemma cross_sum_right_local {γ : Type*} (s : Finset γ) (u : Vec3C) (v : γ → Vec3C) :
    crossVec3C u (∑ k ∈ s, v k) = ∑ k ∈ s, crossVec3C u (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [crossVec3C_zero_right]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, crossVec3C_add_right, ih]

private lemma dot_sum_left_local {γ : Type*} (s : Finset γ) (u : γ → Vec3C) (v : Vec3C) :
    dotVec3C (∑ k ∈ s, u k) v = ∑ k ∈ s, dotVec3C (u k) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dotVec3C_zero_left]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotVec3C_add_left, ih]

private lemma dot_sum_right_local {γ : Type*} (s : Finset γ) (u : Vec3C) (v : γ → Vec3C) :
    dotVec3C u (∑ k ∈ s, v k) = ∑ k ∈ s, dotVec3C u (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dotVec3C_zero_right]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotVec3C_add_right, ih]

private lemma integrable_finset_sum_local {γ : Type*} (s : Finset γ) {σ : Measure Euclid3}
    (f : γ → Euclid3 → ℂ) (hf : ∀ k ∈ s, Integrable (f k) σ) :
    Integrable (fun x ↦ ∑ k ∈ s, f k x) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero _ _ _
  | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma hasCauchyPVAt_static_finset_sum {γ : Type*} (s : Finset γ)
    (σ : Measure Euclid3) (x : Euclid3) (c : γ → ℂ) (f : γ → Euclid3 → Vec3C)
    (hpv : ∀ k ∈ s, ∃ L, HasCauchyPVAt σ x (fun y ↦ crossVec3C (staticGreenGrad x y) (f k y)) L)
    (hint_on : ∀ k ∈ s, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IntegrableOn (fun y ↦ crossVec3C (staticGreenGrad x y) (f k y))
        {y : Euclid3 | ε < ‖x - y‖} σ) :
    HasCauchyPVAt σ x (fun y ↦ crossVec3C (staticGreenGrad x y) (∑ k ∈ s, c k • f k y))
      (∑ k ∈ s, c k • cauchyPV3CAt σ x (fun y ↦ crossVec3C (staticGreenGrad x y) (f k y))) ∧
    (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IntegrableOn (fun y ↦ crossVec3C (staticGreenGrad x y) (∑ k ∈ s, c k • f k y))
        {y : Euclid3 | ε < ‖x - y‖} σ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, crossVec3C_zero_right]
      exact ⟨by rw [hasCauchyPVAt_iff]; simp only [integral_zero]; exact tendsto_const_nhds,
        Filter.Eventually.of_forall fun _ ↦ integrableOn_zero⟩
  | @insert a t ha ih =>
      rcases hpv a (Finset.mem_insert_self a t) with ⟨La, hLa⟩
      have hia := hint_on a (Finset.mem_insert_self a t)
      have hca : HasCauchyPVAt σ x (fun y ↦ crossVec3C (staticGreenGrad x y) (c a • f a y))
          (c a • cauchyPV3CAt σ x (fun y ↦ crossVec3C (staticGreenGrad x y) (f a y))) := by
        rw [cauchyPV3CAt_eq_of_tendsto hLa, hasCauchyPVAt_iff]
        rw [hasCauchyPVAt_iff] at hLa
        simp_rw [crossVec3C_smul_right, integral_smul]
        exact hLa.const_smul (c a)
      have hica : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          IntegrableOn (fun y ↦ crossVec3C (staticGreenGrad x y) (c a • f a y))
            {y : Euclid3 | ε < ‖x - y‖} σ :=
        hia.mono fun _ hε ↦ (hε.smul (c a)).congr (Filter.Eventually.of_forall fun y ↦ by
          simp [crossVec3C_smul_right])
      rcases ih (fun k hk ↦ hpv k (Finset.mem_insert_of_mem hk))
        (fun k hk ↦ hint_on k (Finset.mem_insert_of_mem hk)) with ⟨ht_pv, ht_int⟩
      rw [show (fun y ↦ crossVec3C (staticGreenGrad x y) (∑ k ∈ insert a t, c k • f k y)) =
          fun y ↦ crossVec3C (staticGreenGrad x y) (c a • f a y) +
            crossVec3C (staticGreenGrad x y) (∑ k ∈ t, c k • f k y) from
          funext fun y ↦ by rw [Finset.sum_insert ha, crossVec3C_add_right],
        Finset.sum_insert ha]
      exact ⟨hasCauchyPVAt_add hca ht_pv hica ht_int,
        hica.and ht_int |>.mono fun _ h ↦ h.1.add h.2⟩

private lemma mfieOpStatic_sum_ae {γ : Type*} [Fintype γ]
    (σj σk : Measure Euclid3) (nj : Euclid3 → Euclid3) (c : γ → ℂ) (f : γ → Euclid3 → Vec3C)
    (hpv : ∀ k, ∀ᵐ x ∂σj, ∃ L, HasCauchyPVAt σk x
      (fun y ↦ crossVec3C (staticGreenGrad x y) (f k y)) L)
    (hint_on : ∀ k, ∀ᵐ x ∂σj, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IntegrableOn (fun y ↦ crossVec3C (staticGreenGrad x y) (f k y))
        {y : Euclid3 | ε < ‖x - y‖} σk) :
    ∀ᵐ x ∂σj, mfieOpStatic σk nj (fun y ↦ ∑ k : γ, c k • f k y) x =
      ∑ k : γ, c k • mfieOpStatic σk nj (f k) x := by
  filter_upwards [Filter.eventually_all.mpr hpv, Filter.eventually_all.mpr hint_on]
    with x hpx hix
  have hfin := hasCauchyPVAt_static_finset_sum Finset.univ σk x c f
    (fun k _ ↦ hpx k) (fun k _ ↦ hix k)
  rw [mfieOpStatic_eq, cauchyPV3CAt_eq_of_tendsto hfin.1, cross_sum_right_local]
  simp_rw [crossVec3C_smul_right, mfieOpStatic_eq]

private lemma projected_static_block_eq_zero_of_cancellation
    (Mj Mk : ClosedOrientableSurfaceMesh) (f₀j : Mj.F) (v₀j : Mj.V)
    (bHj : Module.Basis (Fin (Module.finrank ℝ Mj.quasiHarmonicSubspace)) ℝ
      Mj.quasiHarmonicSubspace)
    (f₀k : Mk.F) (v₀k : Mk.V)
    (bHk : Module.Basis (Fin (Module.finrank ℝ Mk.quasiHarmonicSubspace)) ℝ
      Mk.quasiHarmonicSubspace)
    {σj σk : Measure Euclid3} (nj : Euclid3 → Euclid3)
    {Gj : Matrix Mj.E Mj.E ℂ} (hGj : IsUnit Gj)
    (hanti : IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex Mj f₀j v₀j bHj)ᵀ * Gj *
        helmholtzBasisComplex Mj f₀j v₀j bHj))
    (gj : Mj.E → Euclid3 → Vec3C) (fk : Mk.E → Euclid3 → Vec3C)
    (hf : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (gj m x))
      (fk k x)) σj)
    (hK : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (gj m x))
      (mfieOpStatic σk nj (fk k) x)) σj)
    (hpv : ∀ k, ∀ᵐ x ∂σj, ∃ L, HasCauchyPVAt σk x
      (fun y ↦ crossVec3C (staticGreenGrad x y) (fk k y)) L)
    (hint_on : ∀ k, ∀ᵐ x ∂σj, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IntegrableOn (fun y ↦ crossVec3C (staticGreenGrad x y) (fk k y))
        {y : Euclid3 | ε < ‖x - y‖} σk)
    (hcan : ∀ (a : {f : Mj.F // f ≠ f₀j})
        (b : Fin (Module.finrank ℝ Mk.quasiHarmonicSubspace) ⊕ {v : Mk.V // v ≠ v₀k}),
      skewSurfacePairing σj nj
        (fun x ↦ ∑ l : Mj.E, dualHelmholtzBasisComplex Mj f₀j v₀j bHj l (Sum.inr (Sum.inr a)) •
          gj l x)
        (fun x ↦ (1 / 2 : ℂ) • (∑ l : Mk.E, helmholtzBasisComplex Mk f₀k v₀k bHk l (Sum.inr b) •
            fk l x) -
          mfieOpStatic σk nj
            (fun y ↦ ∑ l : Mk.E, helmholtzBasisComplex Mk f₀k v₀k bHk l (Sum.inr b) •
              fk l y) x) = 0) :
    let Gjk := skewGalerkinMatrix σj nj gj fk
    let Kjk0 := skewGalerkinMatrix σj nj gj (fun l ↦ mfieOpStatic σk nj (fk l))
    Mj.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk - Kjk0) *
      Mk.solenoidalProjectorComplex = 0 := by
  intro Gjk Kjk0
  let Dj := helmholtzBasisComplex Mj f₀j v₀j bHj
  let DjInv := helmholtzBasisInvComplex Mj f₀j v₀j bHj
  let Dtildej := dualHelmholtzBasisComplex Mj f₀j v₀j bHj
  let DtildejInv := dualHelmholtzBasisInvComplex Mj f₀j v₀j bHj
  let Dk := helmholtzBasisComplex Mk f₀k v₀k bHk
  let DkInv := helmholtzBasisInvComplex Mk f₀k v₀k bHk
  let DtildeSub : Matrix Mj.E {f : Mj.F // f ≠ f₀j} ℂ :=
    Matrix.of fun l a ↦ Dtildej l (Sum.inr (Sum.inr a))
  let Dsub : Matrix Mk.E (Fin (Module.finrank ℝ Mk.quasiHarmonicSubspace) ⊕
      {v : Mk.V // v ≠ v₀k}) ℂ :=
    Matrix.of fun l b ↦ Dk l (Sum.inr b)
  have hG_int_mid : ∀ l k, Integrable (fun x ↦ dotVec3C
      (crossVec3C (realToVec3C (nj x)) (gj l x)) (∑ r : Mk.E, Dsub r k • fk r x)) σj := by
    intro l k; simp_rw [dot_sum_right_local, dotVec3C_smul_right]
    exact integrable_finset_sum_local _ _ fun r _ ↦ (hf l r).const_mul _
  have hG_full : DtildeSubᵀ * Gjk * Dsub =
      skewGalerkinMatrix σj nj (fun m x ↦ ∑ l : Mj.E, DtildeSub l m • gj l x)
        (fun k x ↦ ∑ l : Mk.E, Dsub l k • fk l x) := by
    rw [Matrix.mul_assoc, skewGalerkinMatrix_mul_right σj nj gj fk Dsub hf]
    exact transpose_mul_skewGalerkinMatrix σj nj gj _ DtildeSub hG_int_mid
  have hK_op : skewGalerkinMatrix σj nj gj
        (fun k x ↦ ∑ l : Mk.E, Dsub l k • mfieOpStatic σk nj (fk l) x) =
      skewGalerkinMatrix σj nj gj
        (fun k x ↦ mfieOpStatic σk nj (fun y ↦ ∑ l : Mk.E, Dsub l k • fk l y) x) := by
    ext l k; simp only [skewGalerkinMatrix_apply, skewSurfacePairing_def]
    exact integral_congr_ae ((mfieOpStatic_sum_ae σj σk nj (fun r ↦ Dsub r k) fk hpv hint_on).mono
      fun x hx ↦ by dsimp only; rw [hx])
  have hK_int_mid : ∀ l k, Integrable
      (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (gj l x))
        (mfieOpStatic σk nj (fun y ↦ ∑ r : Mk.E, Dsub r k • fk r y) x)) σj := by
    intro l k
    have hsum_int : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (gj l x))
        (∑ r : Mk.E, Dsub r k • mfieOpStatic σk nj (fk r) x)) σj := by
      simp_rw [dot_sum_right_local, dotVec3C_smul_right]
      exact integrable_finset_sum_local _ _ fun r _ ↦ (hK l r).const_mul _
    exact hsum_int.congr ((mfieOpStatic_sum_ae σj σk nj (fun r ↦ Dsub r k) fk hpv hint_on).mono
      fun x hx ↦ by dsimp only; rw [hx])
  have hK_full : DtildeSubᵀ * Kjk0 * Dsub =
      skewGalerkinMatrix σj nj (fun m x ↦ ∑ l : Mj.E, DtildeSub l m • gj l x)
        (fun k x ↦ mfieOpStatic σk nj (fun y ↦ ∑ l : Mk.E, Dsub l k • fk l y) x) := by
    rw [Matrix.mul_assoc, skewGalerkinMatrix_mul_right σj nj gj _ Dsub hK, hK_op]
    exact transpose_mul_skewGalerkinMatrix σj nj gj _ DtildeSub hK_int_mid
  have hblock : ∀ a b, (Dtildejᵀ * ((1 / 2 : ℂ) • Gjk - Kjk0) * Dk)
      (Sum.inr (Sum.inr a)) (Sum.inr b) = 0 := by
    intro a b
    have hG_full_int : Integrable (fun x ↦ dotVec3C
        (crossVec3C (realToVec3C (nj x)) (∑ l : Mj.E, DtildeSub l a • gj l x))
        ((1 / 2 : ℂ) • ∑ l : Mk.E, Dsub l b • fk l x)) σj := by
      simp_rw [cross_sum_right_local, crossVec3C_smul_right, dot_sum_left_local,
        dotVec3C_smul_left, dotVec3C_smul_right]
      exact integrable_finset_sum_local _ _ fun l _ ↦ ((hG_int_mid l b).const_mul _).const_mul _
    have hK_full_int : Integrable (fun x ↦ dotVec3C
        (crossVec3C (realToVec3C (nj x)) (∑ l : Mj.E, DtildeSub l a • gj l x))
        (mfieOpStatic σk nj (fun y ↦ ∑ l : Mk.E, Dsub l b • fk l y) x)) σj := by
      simp_rw [cross_sum_right_local, crossVec3C_smul_right, dot_sum_left_local,
        dotVec3C_smul_left]
      exact integrable_finset_sum_local _ _ fun l _ ↦ (hK_int_mid l b).const_mul _
    have hsub : (DtildeSubᵀ * ((1 / 2 : ℂ) • Gjk - Kjk0) * Dsub) a b = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, hG_full, hK_full, skewGalerkinMatrix_apply,
        skewGalerkinMatrix_apply, ← skewSurfacePairing_smul_right,
        ← skewSurfacePairing_sub_right hG_full_int hK_full_int]
      exact hcan a b
    simpa [DtildeSub, Dsub, Matrix.mul_apply] using hsub
  have hL : IsBlockAntiLowerTri3 (DjInv * Gj⁻¹ * DtildejInvᵀ) :=
    isBlockAntiLowerTri3_invGram_literalDual Mj f₀j v₀j bHj hGj hanti
  have hmid : ∀ a b, ((DjInv * Gj⁻¹ * DtildejInvᵀ) *
      (Dtildejᵀ * ((1 / 2 : ℂ) • Gjk - Kjk0) * Dk)) (Sum.inl a) (Sum.inr b) = 0 := by
    intro a b
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [hL.apply₁₁, hL.apply₁₂, zero_mul, Finset.sum_const_zero, zero_add]
    simp_rw [hblock _ b, mul_zero, Finset.sum_const_zero]
  let Mid := (DjInv * Gj⁻¹ * DtildejInvᵀ) * (Dtildejᵀ * ((1 / 2 : ℂ) • Gjk - Kjk0) * Dk)
  have hmid₁ : ∀ a b, Mid (Sum.inl a) (Sum.inr (Sum.inl b)) = 0 := fun a b ↦ hmid a (Sum.inl b)
  have hmid₂ : ∀ a b, Mid (Sum.inl a) (Sum.inr (Sum.inr b)) = 0 := fun a b ↦ hmid a (Sum.inr b)
  have hprod : (DjInv * Mj.starProjectorComplex * Dj) * Mid *
      (DkInv * Mk.solenoidalProjectorComplex * Dk) = 0 := by
    rw [helmholtzBasisInv_mul_starProjectorComplex_mul,
      helmholtzBasisInv_mul_solenoidalProjectorComplex_mul]
    ext (i₁ | i₂ | i₃) (j₁ | j₂ | j₃) <;>
      simp [blockDiag3_def, Matrix.mul_apply, Fintype.sum_sum_type, hmid₁, hmid₂]
  have hconj : (DjInv * Mj.starProjectorComplex * Dj) * Mid *
      (DkInv * Mk.solenoidalProjectorComplex * Dk) =
      DjInv * (Mj.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk - Kjk0) *
        Mk.solenoidalProjectorComplex) * Dk := by
    calc _ = DjInv * Mj.starProjectorComplex * (Dj * DjInv) * Gj⁻¹ *
            (DtildejInvᵀ * Dtildejᵀ) * ((1 / 2 : ℂ) • Gjk - Kjk0) * (Dk * DkInv) *
            Mk.solenoidalProjectorComplex * Dk := by simp only [Mid, Matrix.mul_assoc]
      _ = _ := by
            rw [helmholtzBasisComplex_mul_inv, Matrix.mul_one, ← Matrix.transpose_mul,
              dualHelmholtzBasisComplex_mul_inv, Matrix.transpose_one, Matrix.mul_one,
              helmholtzBasisComplex_mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hconj] at hprod
  calc Mj.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk - Kjk0) *
        Mk.solenoidalProjectorComplex
      = (Dj * DjInv) * (Mj.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk - Kjk0) *
          Mk.solenoidalProjectorComplex) * (Dk * DkInv) := by
          rw [helmholtzBasisComplex_mul_inv, helmholtzBasisComplex_mul_inv,
            Matrix.one_mul, Matrix.mul_one]
    _ = Dj * (DjInv * (Mj.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk - Kjk0) *
          Mk.solenoidalProjectorComplex) * Dk) * DkInv := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hprod, Matrix.mul_zero, Matrix.zero_mul]

/-- Under the algebraic Gram inverse structure  (`IsBlockAntiUpperTri3` of
$\widetilde{D}^\top G D$) and continuous static MFIE cancellation `HasStaticMFIECancellation` on
dual-loop test vs. harmonic/local-loop trial pairs (blocks
`(2, 1)` and `(2, 2)`, leaving star blocks arbitrary), the projected static block
$P^\Sigma G^{-1} K_0 P^{\Lambda\mathrm{H}}$ vanishes and `mfieRslBlock` of `K₀ + Kext` equals
`mfieRslBlock` of `Kext` alone. -/
theorem mfieRslBlock_eq_ext_of_static_cancellation (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    {σ : Measure Euclid3} (n : Euclid3 → Euclid3) (c₀ d ω : ℝ)
    (g f : M.E → Euclid3 → Vec3C) (hG : IsUnit (skewGalerkinMatrix σ n g f))
    (hanti : IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * skewGalerkinMatrix σ n g f *
        helmholtzBasisComplex M f₀ v₀ bH))
    (Kext : Matrix M.E M.E ℂ)
    (hf : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
      (f k x)) σ)
    (hK : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
      (mfieOpStatic σ n (f k) x)) σ)
    (hpv : ∀ k, ∀ᵐ x ∂σ, ∃ L, HasCauchyPVAt σ x
      (fun y ↦ crossVec3C (staticGreenGrad x y) (f k y)) L)
    (hint_on : ∀ k, ∀ᵐ x ∂σ, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IntegrableOn (fun y ↦ crossVec3C (staticGreenGrad x y) (f k y))
        {y : Euclid3 | ε < ‖x - y‖} σ)
    (hcan : ∀ (a : {f : M.F // f ≠ f₀})
        (b : Fin (Module.finrank ℝ M.quasiHarmonicSubspace) ⊕ {v : M.V // v ≠ v₀}),
      HasStaticMFIECancellation σ n
        (fun x ↦ ∑ l : M.E, dualHelmholtzBasisComplex M f₀ v₀ bH l (Sum.inr (Sum.inr a)) •
          g l x)
        (fun x ↦ ∑ l : M.E, helmholtzBasisComplex M f₀ v₀ bH l (Sum.inr b) • f l x)) :
    let G := skewGalerkinMatrix σ n g f
    let K₀ := mfieOpMatrix σ n 0 g f
    (M.starProjectorComplex * G⁻¹ * K₀ * M.solenoidalProjectorComplex = 0) ∧
    (mfieRslBlock M c₀ d ω G (K₀ + Kext) = mfieRslBlock M c₀ d ω G Kext) := by
  intro G K₀
  have hK0_eq : K₀ = skewGalerkinMatrix σ n g (fun l ↦ mfieOpStatic σ n (f l)) := by
    ext m k; dsimp only [K₀]; rw [mfieOpMatrix_apply, skewGalerkinMatrix_apply]
    exact congrArg (skewSurfacePairing σ n (g m))
      (funext fun x ↦ (mfieOpStatic_def σ n (f k) x).symm)
  have hdiff_zero : M.starProjectorComplex * G⁻¹ * ((1 / 2 : ℂ) • G - K₀) *
      M.solenoidalProjectorComplex = 0 := by
    rw [hK0_eq]
    exact projected_static_block_eq_zero_of_cancellation M M f₀ v₀ bH f₀ v₀ bH n hG hanti g f
      hf hK hpv hint_on (fun a b ↦ (hasStaticMFIECancellation_iff σ n _ _).mp (hcan a b))
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hhalf : M.starProjectorComplex * G⁻¹ * ((1 / 2 : ℂ) • G) *
      M.solenoidalProjectorComplex = 0 := by
    calc M.starProjectorComplex * G⁻¹ * ((1 / 2 : ℂ) • G) * M.solenoidalProjectorComplex
        = (1 / 2 : ℂ) • (M.starProjectorComplex * (G⁻¹ * G) * M.solenoidalProjectorComplex) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (1 / 2 : ℂ) • (M.starProjectorComplex * M.solenoidalProjectorComplex) := by
            rw [Matrix.nonsing_inv_mul _ hGdet, Matrix.mul_one]
      _ = 0 := by rw [M.starProjectorComplex_mul_solenoidalProjectorComplex, smul_zero]
  have hstat : M.starProjectorComplex * G⁻¹ * K₀ * M.solenoidalProjectorComplex = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hhalf, zero_sub, neg_eq_zero] at hdiff_zero
    exact hdiff_zero
  exact ⟨hstat, mfieRslBlock_eq_ext_of_static_vanishing M c₀ d ω G K₀ Kext hstat⟩

/-- Explicit kernel-gradient formula (, line 685):
$\nabla_x \frac{e^{-\iota \kappa R} - 1}{4\pi R} =
-\frac{x - y}{4\pi R^3} ((1 + \iota z)(e^{-\iota z} - 1) + \iota z)$ for $z = \kappa R$. -/
theorem extractedGreenGrad_eq_paper_formula (κ : ℂ) (x y : Euclid3) :
    extractedGreenGrad κ x y =
      (-(1 / (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ) ^ 3)) *
        ((1 + Complex.I * (κ * (‖x - y‖ : ℂ))) *
          (Complex.exp (-Complex.I * (κ * (‖x - y‖ : ℂ))) - 1) +
          Complex.I * (κ * (‖x - y‖ : ℂ)))) • realToVec3C (x - y) := by
  rw [extractedGreenGrad_def, extractedGradFactor_def]

/-- Static-extracted mixed MFIE Galerkin matrix $K_{\mathrm{ext}}^{(\kappa)}$ (`§V.A`, line
682). -/
noncomputable def mfieOpExtMatrix {α β : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) : Matrix α β ℂ :=
  skewGalerkinMatrix σ n g (fun k ↦ mfieOpExt σ n κ (f k))

/-- Definitional expansion of `mfieOpExtMatrix`. -/
lemma mfieOpExtMatrix_def {α β : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) :
    mfieOpExtMatrix σ n κ g f =
      skewGalerkinMatrix σ n g (fun k ↦ mfieOpExt σ n κ (f k)) := by rfl

/-- Entry evaluation of `mfieOpExtMatrix`. -/
@[simp, grind =]
theorem mfieOpExtMatrix_apply {α β : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) (m : α) (k : β) :
    mfieOpExtMatrix σ n κ g f m k =
      skewSurfacePairing σ n (g m) (mfieOpExt σ n κ (f k)) := by
  rw [mfieOpExtMatrix_def, skewGalerkinMatrix_apply]

/-- Linear $\mathcal{O}(\omega)$ scaling of the static-extracted operator block
`mfieRslBlock M c₀ d ω G (mfieOpExtMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f)` (`§V.A`, lines 678–687):
kernel-level extraction yields $K_{\mathrm{ext}}^{(\omega / c_0)} = \mathcal{O}(\omega^2)$ and
hence $R^{sl} = \mathcal{O}(\omega)$ as $\omega \to 0^+$. -/
theorem hasBlockScaling3_mfieRslBlock_ext (M : ClosedOrientableSurfaceMesh)
    (σ : Measure Euclid3) (n : Euclid3 → Euclid3) {c₀ d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d)
    (G : Matrix M.E M.E ℂ) (g f : M.E → Euclid3 → Vec3C)
    (hg : ∀ m, Integrable (fun x ↦ ‖n x‖ ^ 2 * ‖g m x‖) σ)
    (hf : ∀ k, Integrable (f k) σ) :
    (fun ω ↦ l2OpNorm
        (mfieRslBlock M c₀ d ω G (mfieOpExtMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f)))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω := by
  let Cmat : ℝ := ∑ m : M.E, ∑ k : M.E,
    ((2 / (8 * Real.pi * c₀ ^ 2) * ∫ y, ‖f k y‖ ∂σ) * ∫ x, ‖n x‖ ^ 2 * ‖g m x‖ ∂σ)
  let Ctot : ℝ := (c₀ / d) *
    (l2OpNorm (M.starProjectorComplex * G⁻¹) * Cmat * l2OpNorm M.solenoidalProjectorComplex)
  have hentry (m k : M.E) (ω : ℝ) :
      ‖mfieOpExtMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f m k‖ ≤
        ((2 / (8 * Real.pi * c₀ ^ 2) * ∫ y, ‖f k y‖ ∂σ) * ∫ x, ‖n x‖ ^ 2 * ‖g m x‖ ∂σ) *
          ω ^ 2 := by
    rw [mfieOpExtMatrix_apply, skewSurfacePairing_def]
    let c : ℝ := 2 * ((ω / c₀) ^ 2 / (8 * Real.pi)) * ∫ y, ‖f k y‖ ∂σ
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ((hg m).const_mul c)
      (Filter.Eventually.of_forall fun x ↦ ?_)).trans_eq ?_)
    · calc ‖dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
              (mfieOpExt σ n ((ω / c₀ : ℝ) : ℂ) (f k) x)‖
          ≤ ‖crossVec3C (realToVec3C (n x)) (g m x)‖ *
              ‖mfieOpExt σ n ((ω / c₀ : ℝ) : ℂ) (f k) x‖ := norm_dotVec3C_le _ _
        _ ≤ (‖n x‖ * ‖g m x‖) *
              (2 * ‖n x‖ * ((ω / c₀) ^ 2 / (8 * Real.pi)) * ∫ y, ‖f k y‖ ∂σ) := by
            gcongr
            · simpa [norm_realToVec3C] using MeasureTheory.norm_crossVec3C_le
                (realToVec3C (n x)) (g m x)
            · exact norm_mfieOpExt_le σ n (ω / c₀) (hf k) x
        _ = c * (‖n x‖ ^ 2 * ‖g m x‖) := by dsimp only [c]; ring
    · rw [integral_const_mul]; dsimp only [c]; field_simp [hc₀.ne', Real.pi_ne_zero]
  refine Asymptotics.IsBigO.of_bound Ctot ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  let Kext := mfieOpExtMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f
  have hK : l2OpNorm Kext ≤ Cmat * ω ^ 2 :=
    (l2OpNorm_le_sum_norm Kext).trans
      ((Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun k _ ↦ hentry m k ω).trans_eq
        (by simp only [Cmat, Finset.sum_mul]))
  have hmul : l2OpNorm (M.starProjectorComplex * G⁻¹ * Kext * M.solenoidalProjectorComplex) ≤
      l2OpNorm (M.starProjectorComplex * G⁻¹) * (Cmat * ω ^ 2) *
        l2OpNorm M.solenoidalProjectorComplex :=
    (l2OpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((l2OpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hK (l2OpNorm_nonneg _)))
      (l2OpNorm_nonneg _))
  rw [Real.norm_of_nonneg (l2OpNorm_nonneg _), Real.norm_of_nonneg hω.le, mfieRslBlock_def,
    l2OpNorm_smul, norm_inv_imagFreqFactor_of_pos hc₀ hd hω]
  exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq
    (by dsimp only [Ctot]; field_simp [hω.ne'])

/-- Spurious $\Theta(\omega^{-1})$ blowup of an unextracted static quadrature residual $E_0$ in
`mfieRslBlock` (`§V.A`, lines 680–681). -/
theorem mfieRslBlock_quadrature_blowup (M : ClosedOrientableSurfaceMesh) {c₀ d : ℝ}
    (hc₀ : 0 < c₀) (hd : 0 < d) (G E₀ : Matrix M.E M.E ℂ)
    (hE : M.starProjectorComplex * G⁻¹ * E₀ * M.solenoidalProjectorComplex ≠ 0) :
    0 < c₀ / d * l2OpNorm (M.starProjectorComplex * G⁻¹ * E₀ * M.solenoidalProjectorComplex) ∧
      ∀ ω : ℝ, 0 < ω →
        l2OpNorm (mfieRslBlock M c₀ d ω G E₀) =
          (c₀ / d *
            l2OpNorm (M.starProjectorComplex * G⁻¹ * E₀ * M.solenoidalProjectorComplex)) *
            ω⁻¹ := by
  refine ⟨mul_pos (div_pos hc₀ hd) (l2OpNorm_pos_of_ne_zero hE), fun ω hω ↦ ?_⟩
  rw [mfieRslBlock_def, l2OpNorm_smul, norm_inv_imagFreqFactor_of_pos hc₀ hd hω]
  ring

/-- Scaled non-solenoidal excitation component
$r_s = (\iota \omega c_0^{-1} d)^{-1} P^\Sigma G^{-1} h$ (`§V.A`, lines 704–706). -/
noncomputable def mfieRhsSolenoidalScaled (M : ClosedOrientableSurfaceMesh) (c₀ d ω : ℝ)
    (G : Matrix M.E M.E ℂ) (h : M.E → ℂ) : M.E → ℂ :=
  (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ • (M.starProjectorComplex *ᵥ (G⁻¹ *ᵥ h))

/-- Definitional expansion of `mfieRhsSolenoidalScaled`. -/
lemma mfieRhsSolenoidalScaled_def (M : ClosedOrientableSurfaceMesh) (c₀ d ω : ℝ)
    (G : Matrix M.E M.E ℂ) (h : M.E → ℂ) :
    mfieRhsSolenoidalScaled M c₀ d ω G h =
      (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ •
        (M.starProjectorComplex *ᵥ (G⁻¹ *ᵥ h)) := by rfl

/-- Entry evaluation of `mfieRhsSolenoidalScaled`. -/
@[simp, grind =]
theorem mfieRhsSolenoidalScaled_apply (M : ClosedOrientableSurfaceMesh) (c₀ d ω : ℝ)
    (G : Matrix M.E M.E ℂ) (h : M.E → ℂ) (i : M.E) :
    mfieRhsSolenoidalScaled M c₀ d ω G h i =
      (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ *
        (M.starProjectorComplex *ᵥ (G⁻¹ *ᵥ h)) i := by rfl

/-- Two-term decomposition of the stabilized MFIE right-hand side (`§V.A`, line 704):
$P(\omega)^{-1} G^{-1} h = P^{\Lambda\mathrm{H}} G^{-1} h + r_s$. -/
theorem mfieRhsTwoTermDecomp (M : ClosedOrientableSurfaceMesh) {c₀ d ω : ℝ}
    (hc₀ : c₀ ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) (G : Matrix M.E M.E ℂ) (h : M.E → ℂ) :
    (mfieRightRescaling M c₀ d ω)⁻¹ *ᵥ (G⁻¹ *ᵥ h) =
      M.solenoidalProjectorComplex *ᵥ (G⁻¹ *ᵥ h) +
        mfieRhsSolenoidalScaled M c₀ d ω G h := by
  rw [inv_mfieRightRescaling M hc₀ hd hω, Matrix.add_mulVec, Matrix.smul_mulVec,
    mfieRhsSolenoidalScaled_def, add_comm]

/-- Effective test field selected by row `m` of $P^\Sigma G^{-1}$:
$\sum_k (P^\Sigma G^{-1})_{mk} \, g_k$. -/
noncomputable def starRowTestField (M : ClosedOrientableSurfaceMesh)
    (G : Matrix M.E M.E ℂ) (g : M.E → Euclid3 → Vec3C) (m : M.E) (x : Euclid3) : Vec3C :=
  ∑ k : M.E, (M.starProjectorComplex * G⁻¹) m k • g k x

/-- Definitional expansion of `starRowTestField`. -/
lemma starRowTestField_def (M : ClosedOrientableSurfaceMesh)
    (G : Matrix M.E M.E ℂ) (g : M.E → Euclid3 → Vec3C) (m : M.E) :
    starRowTestField M G g m =
      fun x ↦ ∑ k : M.E, (M.starProjectorComplex * G⁻¹) m k • g k x := by rfl

/-- Pointwise evaluation of `starRowTestField`. -/
@[simp, grind =]
theorem starRowTestField_apply (M : ClosedOrientableSurfaceMesh)
    (G : Matrix M.E M.E ℂ) (g : M.E → Euclid3 → Vec3C) (m : M.E) (x : Euclid3) :
    starRowTestField M G g m x =
      ∑ k : M.E, (M.starProjectorComplex * G⁻¹) m k • g k x := by rfl

private lemma dotVec3C_sum_left {γ : Type*} (s : Finset γ) (u : γ → Vec3C) (v : Vec3C) :
    dotVec3C (∑ l ∈ s, u l) v = ∑ l ∈ s, dotVec3C (u l) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotVec3C_add_left, ih]

private lemma dotVec3C_sum_right {γ : Type*} (s : Finset γ) (u : Vec3C) (v : γ → Vec3C) :
    dotVec3C u (∑ l ∈ s, v l) = ∑ l ∈ s, dotVec3C u (v l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotVec3C_add_right, ih]

private lemma crossVec3C_sum_right {γ : Type*} (s : Finset γ) (u : Vec3C) (v : γ → Vec3C) :
    crossVec3C u (∑ l ∈ s, v l) = ∑ l ∈ s, crossVec3C u (v l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, crossVec3C_add_right, ih]

private lemma norm_exp_neg_I_mul_inner (κ : ℝ) (kHat x : Euclid3) :
    ‖Complex.exp (-Complex.I * (κ : ℂ) * (inner ℝ kHat x : ℂ))‖ = 1 := by
  rw [show -Complex.I * (κ : ℂ) * (inner ℝ kHat x : ℂ) =
      ((-(κ * inner ℝ kHat x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma integrable_dot_phase_smul {σ : Measure Euclid3} {g : Euclid3 → Vec3C}
    (hg : Integrable g σ) {phase : Euclid3 → ℂ} (hcont : Continuous phase) {B : ℝ}
    (hB : ∀ x, ‖phase x‖ ≤ B) (h0 : Vec3C) :
    Integrable (fun x ↦ dotVec3C (g x) (phase x • h0)) σ := by
  have hdot_eq : (fun x ↦ dotVec3C (g x) (phase x • h0)) =
      fun x ↦ phase x * dotVec3C (g x) h0 := funext fun x ↦ dotVec3C_smul_right _ _ _
  have hdot0 : Integrable (fun x ↦ dotVec3C (g x) h0) σ := by
    simp only [dotVec3C_def]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).integrable_comp hg).mul_const (h0 j)
  refine (hg.norm.const_mul (B * ‖h0‖)).mono'
    (hdot_eq ▸ hcont.aestronglyMeasurable.mul hdot0.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [congrFun hdot_eq x, norm_mul]
  calc ‖phase x‖ * ‖dotVec3C (g x) h0‖
      ≤ B * (‖g x‖ * ‖h0‖) := mul_le_mul (hB x) (norm_dotVec3C_le _ _) (norm_nonneg _)
        ((norm_nonneg (phase x)).trans (hB x))
    _ = B * ‖h0‖ * ‖g x‖ := by ring

private lemma integrable_cross_planeWaveH {σ : Measure Euclid3} {n : Euclid3 → Euclid3}
    {g : Euclid3 → Vec3C} (hn : ∀ᵐ x ∂σ, ‖n x‖ = 1)
    (htan : ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (g x) = 0) (hg : Integrable g σ)
    (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C) :
    Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g x))
      (crossVec3C (realToVec3C (n x)) (planeWaveH μ₀ ε₀ ω kHat p x))) σ := by
  let h0 : Vec3C := Real.sqrt (ε₀ / μ₀) • crossVec3C (realToVec3C kHat) p
  let ph : Euclid3 → ℂ := fun x ↦
    Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ))
  have hdot := integrable_dot_phase_smul hg (by fun_prop) (B := (1 : ℝ))
    (fun x ↦ (norm_exp_neg_I_mul_inner (wavenumber μ₀ ε₀ ω) kHat x).le) h0
  refine hdot.congr (hn.and htan |>.mono fun x ⟨hnx, htx⟩ ↦ ?_)
  dsimp only [ph, h0]
  rw [planeWaveH_def, ← Complex.coe_smul, smul_smul, mul_comm,
    dotVec3C_crossVec3C_crossVec3C_of_orthogonal hnx htx]

private lemma integrable_cross_extractedPlaneWaveH {σ : Measure Euclid3} {n : Euclid3 → Euclid3}
    {g : Euclid3 → Vec3C} (hn : ∀ᵐ x ∂σ, ‖n x‖ = 1)
    (htan : ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (g x) = 0) (hg : Integrable g σ)
    (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C) :
    Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g x))
      (crossVec3C (realToVec3C (n x)) (extractedPlaneWaveH μ₀ ε₀ ω kHat p x))) σ := by
  let h0 : Vec3C := Real.sqrt (ε₀ / μ₀) • crossVec3C (realToVec3C kHat) p
  let ph : Euclid3 → ℂ := fun x ↦
    Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) - 1
  have hB (x : Euclid3) : ‖ph x‖ ≤ (2 : ℝ) :=
    (norm_sub_le _ _).trans_eq (by rw [norm_exp_neg_I_mul_inner, norm_one]; norm_num)
  have hdot := integrable_dot_phase_smul hg (by fun_prop) (B := (2 : ℝ)) hB h0
  refine hdot.congr (hn.and htan |>.mono fun x ⟨hnx, htx⟩ ↦ ?_)
  dsimp only [ph, h0]
  rw [extractedPlaneWaveH_def, ← Complex.coe_smul, smul_smul, mul_comm,
    dotVec3C_crossVec3C_crossVec3C_of_orthogonal hnx htx]

private lemma starProjector_mulVec_inv_mfieRhsVector_eq_row (M : ClosedOrientableSurfaceMesh)
    (σ : Measure Euclid3) (n : Euclid3 → Euclid3) (G : Matrix M.E M.E ℂ)
    (g : M.E → Euclid3 → Vec3C) (h : Euclid3 → Vec3C) (m : M.E)
    (hint : ∀ k : M.E,
      Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g k x))
        (crossVec3C (realToVec3C (n x)) (h x))) σ) :
    (M.starProjectorComplex *ᵥ (G⁻¹ *ᵥ mfieRhsVector σ n g h)) m =
      skewSurfacePairing σ n (starRowTestField M G g m)
        (fun x ↦ crossVec3C (realToVec3C (n x)) (h x)) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  simp only [mfieRhsVector_apply, skewSurfacePairing_def, starRowTestField_apply]
  have hsum (x : Euclid3) :
      dotVec3C (crossVec3C (realToVec3C (n x))
          (∑ k : M.E, (M.starProjectorComplex * G⁻¹) m k • g k x))
          (crossVec3C (realToVec3C (n x)) (h x)) =
        ∑ k : M.E, (M.starProjectorComplex * G⁻¹) m k *
          dotVec3C (crossVec3C (realToVec3C (n x)) (g k x))
            (crossVec3C (realToVec3C (n x)) (h x)) := by
    rw [crossVec3C_sum_right, dotVec3C_sum_left]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [crossVec3C_smul_right, dotVec3C_smul_left]
  simp_rw [hsum]
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦
    (hint k).const_mul ((M.starProjectorComplex * G⁻¹) m k)]
  exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm

private lemma starRowTestField_tan_and_integrable (M : ClosedOrientableSurfaceMesh)
    {σ : Measure Euclid3} {n : Euclid3 → Euclid3} (G : Matrix M.E M.E ℂ)
    {g : M.E → Euclid3 → Vec3C}
    (htan : ∀ k, ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (g k x) = 0)
    (hg : ∀ k, Integrable (g k) σ) (m : M.E) :
    (∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (starRowTestField M G g m x) = 0) ∧
      Integrable (starRowTestField M G g m) σ := by
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr htan] with x htx
    rw [starRowTestField_apply, dotVec3C_sum_right]
    simp [dotVec3C_smul_right, htx]
  · rw [starRowTestField_def]
    exact integrable_finsetSum Finset.univ fun k _ ↦
      (hg k).smul ((M.starProjectorComplex * G⁻¹) m k)

/-- Exact static-extraction identity for the projected MFIE plane-wave excitation vector
(`§V.A`, lines 692–710): $P^\Sigma G^{-1} h^{\mathrm{inc}}(\omega) =
P^\Sigma G^{-1} h_{\mathrm{ext}}^{\mathrm{inc}}(\omega)$. -/
theorem starProjector_mulVec_inv_mfieRhsVector_planeWaveH_eq_extracted
    (M : ClosedOrientableSurfaceMesh) (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C)
    {σ : Measure Euclid3} {n : Euclid3 → Euclid3} (G : Matrix M.E M.E ℂ)
    {g : M.E → Euclid3 → Vec3C}
    (hn : ∀ᵐ x ∂σ, ‖n x‖ = 1)
    (htan : ∀ k, ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (g k x) = 0)
    (hdiv : ∀ m, HasWeakSurfaceDiv σ (starRowTestField M G g m) 0)
    (hg : ∀ k, Integrable (g k) σ) :
    M.starProjectorComplex *ᵥ (G⁻¹ *ᵥ mfieRhsVector σ n g (planeWaveH μ₀ ε₀ ω kHat p)) =
      M.starProjectorComplex *ᵥ
        (G⁻¹ *ᵥ mfieRhsVector σ n g (extractedPlaneWaveH μ₀ ε₀ ω kHat p)) := by
  ext m
  obtain ⟨htan_row, hg_row⟩ := starRowTestField_tan_and_integrable M G htan hg m
  rw [starProjector_mulVec_inv_mfieRhsVector_eq_row M σ n G g _ m
      (fun k ↦ integrable_cross_planeWaveH hn (htan k) (hg k) μ₀ ε₀ ω kHat p),
    starProjector_mulVec_inv_mfieRhsVector_eq_row M σ n G g _ m
      (fun k ↦ integrable_cross_extractedPlaneWaveH hn (htan k) (hg k) μ₀ ε₀ ω kHat p)]
  exact skewSurfacePairing_cross_planeWaveH_eq_extracted μ₀ ε₀ ω kHat p hn htan_row (hdiv m)
    hg_row

/-- Low-frequency $\mathcal{O}(\omega)$ scaling of $P^\Sigma G^{-1} h^{\mathrm{inc}}(\omega)$
(, lines 698–699) and uniform $\mathcal{O}(1)$ boundedness of
`mfieRhsSolenoidalScaled` (`r_s`, lines 704–710). -/
theorem isBigO_mfieRhsSolenoidal_planeWave (M : ClosedOrientableSurfaceMesh)
    {c₀ d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) (μ₀ ε₀ : ℝ) {kHat : Euclid3} (hk : ‖kHat‖ = 1)
    (p : Vec3C) {σ : Measure Euclid3} {n : Euclid3 → Euclid3} (G : Matrix M.E M.E ℂ)
    {g : M.E → Euclid3 → Vec3C}
    (hn : ∀ᵐ x ∂σ, ‖n x‖ = 1)
    (htan : ∀ k, ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (g k x) = 0)
    (hdiv : ∀ m, HasWeakSurfaceDiv σ (starRowTestField M G g m) 0)
    (hg : ∀ k, Integrable (g k) σ)
    (hgm : ∀ k, Integrable (fun x ↦ ‖g k x‖ * ‖x‖) σ) :
    ((fun ω : ℝ ↦ ‖WithLp.toLp 2 (M.starProjectorComplex *ᵥ
        (G⁻¹ *ᵥ mfieRhsVector σ n g (planeWaveH μ₀ ε₀ ω kHat p)))‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω) ∧
    ((fun ω : ℝ ↦ ‖WithLp.toLp 2 (mfieRhsSolenoidalScaled M c₀ d ω G
        (mfieRhsVector σ n g (planeWaveH μ₀ ε₀ ω kHat p)))‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ)) := by
  have hproj : (fun ω : ℝ ↦ ‖WithLp.toLp 2 (M.starProjectorComplex *ᵥ
      (G⁻¹ *ᵥ mfieRhsVector σ n g (planeWaveH μ₀ ε₀ ω kHat p)))‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω := by
    have hentry (m : M.E) : (fun ω : ℝ ↦ (M.starProjectorComplex *ᵥ
        (G⁻¹ *ᵥ mfieRhsVector σ n g (planeWaveH μ₀ ε₀ ω kHat p))) m)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω := by
      obtain ⟨htan_row, hg_row⟩ := starRowTestField_tan_and_integrable M G htan hg m
      have hgm_row : Integrable (fun x ↦ ‖starRowTestField M G g m x‖ * ‖x‖) σ := by
        refine (integrable_finsetSum (Finset.univ : Finset M.E) fun k _ ↦ (hgm k).const_mul
          ‖(M.starProjectorComplex * G⁻¹) m k‖).mono'
          (hg_row.aestronglyMeasurable.norm.mul continuous_norm.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          starRowTestField_apply]
        calc ‖∑ k : M.E, (M.starProjectorComplex * G⁻¹) m k • g k x‖ * ‖x‖
            ≤ (∑ k : M.E, ‖(M.starProjectorComplex * G⁻¹) m k • g k x‖) * ‖x‖ := by
              gcongr; exact norm_sum_le _ _
          _ = ∑ k : M.E, ‖(M.starProjectorComplex * G⁻¹) m k‖ * (‖g k x‖ * ‖x‖) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, mul_assoc]
      refine (isBigO_skewSurfacePairing_cross_planeWaveH μ₀ ε₀ hk p hn htan_row (hdiv m)
        hg_row hgm_row).congr' (Filter.Eventually.of_forall fun ω ↦ ?_) Filter.EventuallyEq.rfl
      exact (starProjector_mulVec_inv_mfieRhsVector_eq_row M σ n G g _ m
        (fun k ↦ integrable_cross_planeWaveH hn (htan k) (hg k) μ₀ ε₀ ω kHat p)).symm
    have hsum : (fun ω : ℝ ↦ ∑ m : M.E, ‖(M.starProjectorComplex *ᵥ
        (G⁻¹ *ᵥ mfieRhsVector σ n g (planeWaveH μ₀ ε₀ ω kHat p))) m‖)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω :=
      isBigO_finsetSum _ fun m _ ↦ (hentry m).norm_left
    refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun ω ↦ ?_)).trans hsum
    rw [one_mul, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact piLp_toLp_norm_le_sum _
  refine ⟨hproj, ?_⟩
  have hcoeff : (fun ω : ℝ ↦ ‖(Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω⁻¹ := by
    refine Asymptotics.IsBigO.of_bound (c₀ / d) ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (inv_nonneg.mpr hω.le),
      norm_inv_imagFreqFactor_of_pos hc₀ hd hω]
  have hnorm : (fun ω : ℝ ↦ ‖WithLp.toLp 2 (mfieRhsSolenoidalScaled M c₀ d ω G
        (mfieRhsVector σ n g (planeWaveH μ₀ ε₀ ω kHat p)))‖)
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦
        ‖(Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹‖ *
          ‖WithLp.toLp 2 (M.starProjectorComplex *ᵥ
            (G⁻¹ *ᵥ mfieRhsVector σ n g (planeWaveH μ₀ ε₀ ω kHat p)))‖ := by
    filter_upwards with ω
    rw [mfieRhsSolenoidalScaled_def]
    change ‖(Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ •
      WithLp.toLp 2 (M.starProjectorComplex *ᵥ
        (G⁻¹ *ᵥ mfieRhsVector σ n g (planeWaveH μ₀ ε₀ ω kHat p)))‖ = _
    rw [norm_smul]
  have hid : (fun ω : ℝ ↦ ω⁻¹ * ω) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω); exact inv_mul_cancel₀ hω.ne'
  exact ((hcoeff.mul hproj).congr' hnorm.symm Filter.EventuallyEq.rfl).trans_eventuallyEq hid

private lemma integrable_cross_planeWaveE {σ : Measure Euclid3} {n : Euclid3 → Euclid3}
    {g : Euclid3 → Vec3C} (hn : ∀ᵐ x ∂σ, ‖n x‖ = 1)
    (htan : ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (g x) = 0) (hg : Integrable g σ)
    (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C) :
    Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g x))
      (crossVec3C (planeWaveE μ₀ ε₀ ω kHat p x) (realToVec3C (n x)))) σ := by
  let ph : Euclid3 → ℂ := fun x ↦
    Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ))
  have hdot := integrable_dot_phase_smul hg (by fun_prop) (B := (1 : ℝ))
    (fun x ↦ (norm_exp_neg_I_mul_inner (wavenumber μ₀ ε₀ ω) kHat x).le) p
  refine hdot.neg.congr (hn.and htan |>.mono fun x ⟨hnx, htx⟩ ↦ ?_)
  rw [Pi.neg_apply]; dsimp only [ph]
  change -(dotVec3C (g x) (ph x • p)) =
    dotVec3C (crossVec3C (realToVec3C (n x)) (g x))
      (crossVec3C (planeWaveE μ₀ ε₀ ω kHat p x) (realToVec3C (n x)))
  rw [planeWaveE_def, crossVec3C_anticomm (ph x • p), dotVec3C_neg_right,
    dotVec3C_crossVec3C_crossVec3C_of_orthogonal hnx htx]

private lemma integrable_cross_extractedPlaneWaveE {σ : Measure Euclid3} {n : Euclid3 → Euclid3}
    {g : Euclid3 → Vec3C} (hn : ∀ᵐ x ∂σ, ‖n x‖ = 1)
    (htan : ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (g x) = 0) (hg : Integrable g σ)
    (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C) :
    Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g x))
      (crossVec3C (extractedPlaneWaveE μ₀ ε₀ ω kHat p x) (realToVec3C (n x)))) σ := by
  let ph : Euclid3 → ℂ := fun x ↦
    Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) - 1
  have hB (x : Euclid3) : ‖ph x‖ ≤ (2 : ℝ) :=
    (norm_sub_le _ _).trans_eq (by rw [norm_exp_neg_I_mul_inner, norm_one]; norm_num)
  have hdot := integrable_dot_phase_smul hg (by fun_prop) (B := (2 : ℝ)) hB p
  refine hdot.neg.congr (hn.and htan |>.mono fun x ⟨hnx, htx⟩ ↦ ?_)
  rw [Pi.neg_apply]; dsimp only [ph]
  change -(dotVec3C (g x) (ph x • p)) =
    dotVec3C (crossVec3C (realToVec3C (n x)) (g x))
      (crossVec3C (extractedPlaneWaveE μ₀ ε₀ ω kHat p x) (realToVec3C (n x)))
  rw [extractedPlaneWaveE_def, crossVec3C_anticomm (ph x • p), dotVec3C_neg_right,
    dotVec3C_crossVec3C_crossVec3C_of_orthogonal hnx htx]

private lemma starProjector_mulVec_inv_muellerElectricRhsVector_eq_row
    (M : ClosedOrientableSurfaceMesh) (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (G : Matrix M.E M.E ℂ) (g : M.E → Euclid3 → Vec3C) (eInc : Euclid3 → Vec3C) (m : M.E)
    (hint : ∀ k : M.E,
      Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g k x))
        (crossVec3C (eInc x) (realToVec3C (n x)))) σ) :
    (M.starProjectorComplex *ᵥ (G⁻¹ *ᵥ muellerElectricRhsVector σ n g eInc)) m =
      -(skewSurfacePairing σ n (starRowTestField M G g m)
        (fun x ↦ crossVec3C (realToVec3C (n x)) (eInc x))) := by
  have heq : muellerElectricRhsVector σ n g eInc = -mfieRhsVector σ n g eInc := by
    ext k
    rw [Pi.neg_apply, muellerElectricRhsVector_apply, mfieRhsVector_apply]
    simp_rw [crossVec3C_anticomm (eInc _) (realToVec3C (n _))]
    exact skewSurfacePairing_neg_right σ n (g k) _
  rw [heq, Matrix.mulVec_neg, Matrix.mulVec_neg, Pi.neg_apply]
  congr 1
  refine starProjector_mulVec_inv_mfieRhsVector_eq_row M σ n G g eInc m fun k ↦ ?_
  refine (hint k).neg.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Pi.neg_apply, crossVec3C_anticomm (eInc x) (realToVec3C (n x)), dotVec3C_neg_right,
    neg_neg]

/-- Exact static-extraction identity for the electric plane-wave excitation vector
(, §V.A–V.B):
$P^\Sigma G^{-1} e^{\mathrm{inc}}(\omega) =
P^\Sigma G^{-1} e_{\mathrm{ext}}^{\mathrm{inc}}(\omega)$. -/
theorem starProjector_mulVec_inv_muellerElectricRhsVector_planeWaveE_eq_extracted
    (M : ClosedOrientableSurfaceMesh) (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C)
    {σ : Measure Euclid3} {n : Euclid3 → Euclid3} (G : Matrix M.E M.E ℂ)
    {g : M.E → Euclid3 → Vec3C}
    (hn : ∀ᵐ x ∂σ, ‖n x‖ = 1)
    (htan : ∀ k, ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (g k x) = 0)
    (hdiv : ∀ m, HasWeakSurfaceDiv σ (starRowTestField M G g m) 0)
    (hg : ∀ k, Integrable (g k) σ) :
    M.starProjectorComplex *ᵥ
        (G⁻¹ *ᵥ muellerElectricRhsVector σ n g (planeWaveE μ₀ ε₀ ω kHat p)) =
      M.starProjectorComplex *ᵥ
        (G⁻¹ *ᵥ muellerElectricRhsVector σ n g (extractedPlaneWaveE μ₀ ε₀ ω kHat p)) := by
  ext m
  obtain ⟨htan_row, hg_row⟩ := starRowTestField_tan_and_integrable M G htan hg m
  rw [starProjector_mulVec_inv_muellerElectricRhsVector_eq_row M σ n G g _ m
      (fun k ↦ integrable_cross_planeWaveE hn (htan k) (hg k) μ₀ ε₀ ω kHat p),
    starProjector_mulVec_inv_muellerElectricRhsVector_eq_row M σ n G g _ m
      (fun k ↦ integrable_cross_extractedPlaneWaveE hn (htan k) (hg k) μ₀ ε₀ ω kHat p)]
  congr 1
  have hlin : ContDiff ℝ 1 (linearScalarPotential p) := by
    let r2c : Euclid3 →L[ℝ] Vec3C :=
      { toLinearMap :=
          { toFun := realToVec3C
            map_add' := fun a b ↦ by ext j; simp
            map_smul' := fun r a ↦ by ext j; simp }
        cont := (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℂ).comp (continuous_pi fun j ↦
          Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ j)) }
    let dclm : Vec3C →L[ℂ] ℂ :=
      ∑ j : Fin 3, ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).smulRight (p j))
    let L : Euclid3 →L[ℝ] ℂ := (dclm.restrictScalars ℝ).comp r2c
    have hL : linearScalarPotential p = L := by
      ext x
      change linearScalarPotential p x = dclm (r2c x)
      rw [linearScalarPotential_def, dotVec3C_def]
      simp only [dclm, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change p j * (realToVec3C x j) = (r2c x) j * p j
      rw [mul_comm]; rfl
    rw [hL]
    exact L.contDiff
  have hint0 : Integrable
      (fun x ↦ dotVec3C (starRowTestField M G g m x)
        (classicalGradScalar3C (linearScalarPotential p) x)) σ := by
    simp_rw [classicalGradScalar3C_linearScalarPotential, dotVec3C_def]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).integrable_comp hg_row).mul_const (p j)
  have hpair0 : skewSurfacePairing σ n (starRowTestField M G g m)
      (fun x ↦ crossVec3C (realToVec3C (n x)) p) = 0 := by
    simpa only [classicalGradScalar3C_linearScalarPotential] using
      skewSurfacePairing_cross_grad_eq_zero hn htan_row (hdiv m) hlin hint0
  have hint_const : Integrable
      (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (starRowTestField M G g m x))
        (crossVec3C (realToVec3C (n x)) p)) σ := by
    refine hint0.congr (hn.and htan_row |>.mono fun x ⟨hnx, htx⟩ ↦ ?_)
    dsimp only
    rw [classicalGradScalar3C_linearScalarPotential,
      dotVec3C_crossVec3C_crossVec3C_of_orthogonal hnx htx]
  have hint_pw : Integrable
      (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (starRowTestField M G g m x))
        (crossVec3C (realToVec3C (n x)) (planeWaveE μ₀ ε₀ ω kHat p x))) σ := by
    let ph : Euclid3 → ℂ := fun x ↦
      Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ))
    have hdot := integrable_dot_phase_smul hg_row (by fun_prop) (B := (1 : ℝ))
      (fun x ↦ (norm_exp_neg_I_mul_inner (wavenumber μ₀ ε₀ ω) kHat x).le) p
    refine hdot.congr (hn.and htan_row |>.mono fun x ⟨hnx, htx⟩ ↦ ?_)
    dsimp only [ph]
    rw [planeWaveE_def, dotVec3C_crossVec3C_crossVec3C_of_orthogonal hnx htx]
  have hsub : (fun x ↦ crossVec3C (realToVec3C (n x)) (extractedPlaneWaveE μ₀ ε₀ ω kHat p x)) =
      fun x ↦ crossVec3C (realToVec3C (n x)) (planeWaveE μ₀ ε₀ ω kHat p x) -
        crossVec3C (realToVec3C (n x)) p := by
    ext x
    rw [← crossVec3C_sub_right, planeWaveE_sub_static]
  rw [hsub, skewSurfacePairing_sub_right hint_pw hint_const, hpair0, sub_zero]

/-- Low-frequency $\mathcal{O}(\omega)$ scaling of $P^\Sigma G^{-1} e^{\mathrm{inc}}(\omega)$
(, lines 698–699) and uniform $\mathcal{O}(1)$ boundedness of the scaled
solenoidal electric excitation component `mfieRhsSolenoidalScaled`. -/
theorem isBigO_muellerElectricRhsSolenoidal_planeWave (M : ClosedOrientableSurfaceMesh)
    {c₀ d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) (μ₀ ε₀ : ℝ) {kHat : Euclid3} (hk : ‖kHat‖ = 1)
    (p : Vec3C) {σ : Measure Euclid3} {n : Euclid3 → Euclid3} (G : Matrix M.E M.E ℂ)
    {g : M.E → Euclid3 → Vec3C}
    (hn : ∀ᵐ x ∂σ, ‖n x‖ = 1)
    (htan : ∀ k, ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (g k x) = 0)
    (hdiv : ∀ m, HasWeakSurfaceDiv σ (starRowTestField M G g m) 0)
    (hg : ∀ k, Integrable (g k) σ)
    (hgm : ∀ k, Integrable (fun x ↦ ‖g k x‖ * ‖x‖) σ) :
    ((fun ω : ℝ ↦ ‖WithLp.toLp 2 (M.starProjectorComplex *ᵥ
        (G⁻¹ *ᵥ muellerElectricRhsVector σ n g (planeWaveE μ₀ ε₀ ω kHat p)))‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω) ∧
    ((fun ω : ℝ ↦ ‖WithLp.toLp 2 (mfieRhsSolenoidalScaled M c₀ d ω G
        (muellerElectricRhsVector σ n g (planeWaveE μ₀ ε₀ ω kHat p)))‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ)) := by
  have hproj : (fun ω : ℝ ↦ ‖WithLp.toLp 2 (M.starProjectorComplex *ᵥ
      (G⁻¹ *ᵥ muellerElectricRhsVector σ n g (planeWaveE μ₀ ε₀ ω kHat p)))‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω := by
    have hentry (m : M.E) : (fun ω : ℝ ↦ (M.starProjectorComplex *ᵥ
        (G⁻¹ *ᵥ muellerElectricRhsVector σ n g (planeWaveE μ₀ ε₀ ω kHat p))) m)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω := by
      obtain ⟨htan_row, hg_row⟩ := starRowTestField_tan_and_integrable M G htan hg m
      have hgm_row : Integrable (fun x ↦ ‖starRowTestField M G g m x‖ * ‖x‖) σ := by
        refine (integrable_finsetSum (Finset.univ : Finset M.E) fun k _ ↦ (hgm k).const_mul
          ‖(M.starProjectorComplex * G⁻¹) m k‖).mono'
          (hg_row.aestronglyMeasurable.norm.mul continuous_norm.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          starRowTestField_apply]
        calc ‖∑ k : M.E, (M.starProjectorComplex * G⁻¹) m k • g k x‖ * ‖x‖
            ≤ (∑ k : M.E, ‖(M.starProjectorComplex * G⁻¹) m k • g k x‖) * ‖x‖ := by
              gcongr; exact norm_sum_le _ _
          _ = ∑ k : M.E, ‖(M.starProjectorComplex * G⁻¹) m k‖ * (‖g k x‖ * ‖x‖) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, mul_assoc]
      let C : ℝ := Real.sqrt (μ₀ * ε₀) * ‖p‖ * ∫ x, ‖starRowTestField M G g m x‖ * ‖x‖ ∂σ
      refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hextr := congrFun
        (starProjector_mulVec_inv_muellerElectricRhsVector_planeWaveE_eq_extracted M μ₀ ε₀ ω kHat
          p G hn htan hdiv hg) m
      rw [hextr, starProjector_mulVec_inv_muellerElectricRhsVector_eq_row M σ n G g _ m
        (fun k ↦ integrable_cross_extractedPlaneWaveE hn (htan k) (hg k) μ₀ ε₀ ω kHat p)]
      have heq : skewSurfacePairing σ n (starRowTestField M G g m)
          (fun x ↦ crossVec3C (realToVec3C (n x)) (extractedPlaneWaveE μ₀ ε₀ ω kHat p x)) =
          ∫ x, dotVec3C (starRowTestField M G g m x)
            (extractedPlaneWaveE μ₀ ε₀ ω kHat p x) ∂σ := by
        rw [skewSurfacePairing_def]
        refine integral_congr_ae (hn.and htan_row |>.mono fun x ⟨hnx, htx⟩ ↦ ?_)
        exact dotVec3C_crossVec3C_crossVec3C_of_orthogonal hnx htx
      rw [norm_neg, heq, Real.norm_eq_abs]
      calc ‖∫ x, dotVec3C (starRowTestField M G g m x)
              (extractedPlaneWaveE μ₀ ε₀ ω kHat p x) ∂σ‖
          ≤ ∫ x, ‖dotVec3C (starRowTestField M G g m x)
              (extractedPlaneWaveE μ₀ ε₀ ω kHat p x)‖ ∂σ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, (|wavenumber μ₀ ε₀ ω| * ‖p‖) * (‖starRowTestField M G g m x‖ * ‖x‖) ∂σ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hgm_row.const_mul _) (Filter.Eventually.of_forall fun x ↦ ?_)
            calc ‖dotVec3C (starRowTestField M G g m x)
                    (extractedPlaneWaveE μ₀ ε₀ ω kHat p x)‖
                ≤ ‖starRowTestField M G g m x‖ * ‖extractedPlaneWaveE μ₀ ε₀ ω kHat p x‖ :=
                  norm_dotVec3C_le _ _
              _ ≤ ‖starRowTestField M G g m x‖ * (|wavenumber μ₀ ε₀ ω| * ‖p‖ * ‖x‖) := by
                  gcongr; exact norm_extractedPlaneWaveE_le μ₀ ε₀ ω hk p x
              _ = (|wavenumber μ₀ ε₀ ω| * ‖p‖) * (‖starRowTestField M G g m x‖ * ‖x‖) := by ring
        _ = C * |ω| := by
            rw [integral_const_mul, wavenumber_eq_mul_sqrt, abs_mul,
              abs_of_nonneg (Real.sqrt_nonneg _)]
            dsimp only [C]; ring
    have hsum : (fun ω : ℝ ↦ ∑ m : M.E, ‖(M.starProjectorComplex *ᵥ
        (G⁻¹ *ᵥ muellerElectricRhsVector σ n g (planeWaveE μ₀ ε₀ ω kHat p))) m‖)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω :=
      isBigO_finsetSum _ fun m _ ↦ (hentry m).norm_left
    refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun ω ↦ ?_)).trans hsum
    rw [one_mul, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact piLp_toLp_norm_le_sum _
  refine ⟨hproj, ?_⟩
  have hcoeff : (fun ω : ℝ ↦ ‖(Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω⁻¹ := by
    refine Asymptotics.IsBigO.of_bound (c₀ / d) ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (inv_nonneg.mpr hω.le),
      norm_inv_imagFreqFactor_of_pos hc₀ hd hω]
  have hnorm : (fun ω : ℝ ↦ ‖WithLp.toLp 2 (mfieRhsSolenoidalScaled M c₀ d ω G
        (muellerElectricRhsVector σ n g (planeWaveE μ₀ ε₀ ω kHat p)))‖)
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦
        ‖(Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹‖ *
          ‖WithLp.toLp 2 (M.starProjectorComplex *ᵥ
            (G⁻¹ *ᵥ muellerElectricRhsVector σ n g (planeWaveE μ₀ ε₀ ω kHat p)))‖ := by
    filter_upwards with ω
    rw [mfieRhsSolenoidalScaled_def]
    change ‖(Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ •
      WithLp.toLp 2 (M.starProjectorComplex *ᵥ
        (G⁻¹ *ᵥ muellerElectricRhsVector σ n g (planeWaveE μ₀ ε₀ ω kHat p)))‖ = _
    rw [norm_smul]
  have hid : (fun ω : ℝ ↦ ω⁻¹ * ω) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω); exact inv_mul_cancel₀ hω.ne'
  exact ((hcoeff.mul hproj).congr' hnorm.symm Filter.EventuallyEq.rfl).trans_eventuallyEq hid

/-- Spurious $\Theta(\omega^{-1})$ blowup of an unextracted static excitation residual $r_0$ in
`mfieRhsSolenoidalScaled` (`§V.A`, line 706). -/
theorem mfieRhsSolenoidal_quadrature_blowup (M : ClosedOrientableSurfaceMesh)
    {c₀ d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) (G : Matrix M.E M.E ℂ) (r₀ : M.E → ℂ)
    (hr : M.starProjectorComplex *ᵥ (G⁻¹ *ᵥ r₀) ≠ 0) :
    0 < c₀ / d * ‖WithLp.toLp 2 (M.starProjectorComplex *ᵥ (G⁻¹ *ᵥ r₀))‖ ∧
      ∀ ω : ℝ, 0 < ω →
        ‖WithLp.toLp 2 (mfieRhsSolenoidalScaled M c₀ d ω G r₀)‖ =
          (c₀ / d * ‖WithLp.toLp 2 (M.starProjectorComplex *ᵥ (G⁻¹ *ᵥ r₀))‖) * ω⁻¹ := by
  have hpos : 0 < ‖WithLp.toLp 2 (M.starProjectorComplex *ᵥ (G⁻¹ *ᵥ r₀))‖ :=
    norm_pos_iff.mpr fun h0 ↦ hr (congrArg WithLp.ofLp h0)
  refine ⟨mul_pos (div_pos hc₀ hd) hpos, fun ω hω ↦ ?_⟩
  rw [mfieRhsSolenoidalScaled_def]
  change ‖(Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ •
    WithLp.toLp 2 (M.starProjectorComplex *ᵥ (G⁻¹ *ᵥ r₀))‖ = _
  rw [norm_smul, norm_inv_imagFreqFactor_of_pos hc₀ hd hω]
  ring

end MFIEImplementation

/-! ### Section V.B: Müller Static Extraction and Hyper-Singularity Quadrature Blowup -/

section MuellerImplementation

/-- Low-frequency $\mathcal{O}(\omega)$ scaling of the continuous static-extracted Müller
off-diagonal single-layer combination
$-c_1^{-1} T_{\mathrm{ext}}^{(\omega / c_1)} j + c_0^{-1} T_{\mathrm{ext}}^{(\omega / c_0)} j$
(`§V.B`, lines 721–735). -/
theorem muellerOffDiagContinuousExt_isBigO (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) {j : Euclid3 → Vec3C}
    (hj : AEStronglyMeasurable j σ) {divJ : Euclid3 → ℂ} (hdiv : Integrable divJ σ)
    (x : Euclid3) :
    (fun ω : ℝ ↦
        -(c₁⁻¹ : ℂ) • singleLayerOpExt σ n ((ω / c₁ : ℝ) : ℂ) j divJ x +
          (c₀⁻¹ : ℂ) • singleLayerOpExt σ n ((ω / c₀ : ℝ) : ℂ) j divJ x)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω := by
  obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp (isBigO_singleLayerOpExt σ n hc₁ hj hdiv x)
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp (isBigO_singleLayerOpExt σ n hc₀ hj hdiv x)
  refine Asymptotics.IsBigO.of_bound (|c₁⁻¹| * C₁ + |c₀⁻¹| * C₀) ?_
  filter_upwards [hC₁, hC₀] with ω hω₁ hω₀
  calc ‖-(c₁⁻¹ : ℂ) • singleLayerOpExt σ n ((ω / c₁ : ℝ) : ℂ) j divJ x +
          (c₀⁻¹ : ℂ) • singleLayerOpExt σ n ((ω / c₀ : ℝ) : ℂ) j divJ x‖
      ≤ ‖-(c₁⁻¹ : ℂ) • singleLayerOpExt σ n ((ω / c₁ : ℝ) : ℂ) j divJ x‖ +
          ‖(c₀⁻¹ : ℂ) • singleLayerOpExt σ n ((ω / c₀ : ℝ) : ℂ) j divJ x‖ := norm_add_le _ _
    _ = |c₁⁻¹| * ‖singleLayerOpExt σ n ((ω / c₁ : ℝ) : ℂ) j divJ x‖ +
          |c₀⁻¹| * ‖singleLayerOpExt σ n ((ω / c₀ : ℝ) : ℂ) j divJ x‖ := by
        simp only [norm_smul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_inv]
    _ ≤ |c₁⁻¹| * (C₁ * ‖ω‖) + |c₀⁻¹| * (C₀ * ‖ω‖) := by gcongr
    _ = (|c₁⁻¹| * C₁ + |c₀⁻¹| * C₀) * ‖ω‖ := by ring

/-- Spurious $\Theta(\omega^{-1})$ blowup under independent quadrature of the static
scalar-potential hyper-singularity (`§V.B`, lines 718–720): unequal approximations $Q_0 \ne Q_1$
leave a residual $(\iota \omega)^{-1} (Q_0 - Q_1)$ scaling as $\|Q_0 - Q_1\|_2 \omega^{-1}$. -/
theorem muellerOffDiag_independent_quadrature_blowup {c₀ c₁ : ℝ}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) {Q₀ Q₁ : Vec3C} (hne : Q₀ ≠ Q₁) :
    0 < ‖Q₀ - Q₁‖ ∧
      ∀ ω : ℝ, 0 < ω →
        ((c₀⁻¹ : ℂ) • ((1 / (Complex.I * ((ω / c₀ : ℝ) : ℂ))) • Q₀) -
            (c₁⁻¹ : ℂ) • ((1 / (Complex.I * ((ω / c₁ : ℝ) : ℂ))) • Q₁) =
          (Complex.I * (ω : ℂ))⁻¹ • (Q₀ - Q₁)) ∧
        ‖(c₀⁻¹ : ℂ) • ((1 / (Complex.I * ((ω / c₀ : ℝ) : ℂ))) • Q₀) -
            (c₁⁻¹ : ℂ) • ((1 / (Complex.I * ((ω / c₁ : ℝ) : ℂ))) • Q₁)‖ =
          ‖Q₀ - Q₁‖ * ω⁻¹ := by
  refine ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hne), fun ω hω ↦ ?_⟩
  have hfac (c : ℝ) (hc : c ≠ 0) :
      (c⁻¹ : ℂ) * (1 / (Complex.I * ((ω / c : ℝ) : ℂ))) = (Complex.I * (ω : ℂ))⁻¹ := by
    rw [Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hc, Complex.ofReal_ne_zero.mpr hω.ne',
      Complex.I_ne_zero]
  have heq : (c₀⁻¹ : ℂ) • ((1 / (Complex.I * ((ω / c₀ : ℝ) : ℂ))) • Q₀) -
        (c₁⁻¹ : ℂ) • ((1 / (Complex.I * ((ω / c₁ : ℝ) : ℂ))) • Q₁) =
      (Complex.I * (ω : ℂ))⁻¹ • (Q₀ - Q₁) := by
    rw [smul_smul, smul_smul, hfac c₀ hc₀, hfac c₁ hc₁, ← smul_sub]
  refine ⟨heq, ?_⟩
  rw [heq, norm_smul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hω.le, mul_comm]

end MuellerImplementation

/-! ### Section V.C: Multitrace Müller Joint Extraction -/

section MultitraceImplementation

/-- Continuous multitrace static MFIE cancellation predicate (,
line 744): for $g$ on $\Gamma_j$ and $f$ supported on $\Gamma_k$,
$\langle g, (\tfrac{1}{2} I - K_{jk}^{(0)}) f \rangle_{\times, \sigma_j} = 0$. -/
def HasStaticMFMTCancellation (σj σk : Measure Euclid3) (nj : Euclid3 → Euclid3)
    (g f : Euclid3 → Vec3C) : Prop :=
  skewSurfacePairing σj nj g (fun x ↦ (1 / 2 : ℂ) • f x - mfieOpStatic σk nj f x) = 0

/-- Definitional characterization of `HasStaticMFMTCancellation`. -/
lemma hasStaticMFMTCancellation_def (σj σk : Measure Euclid3) (nj : Euclid3 → Euclid3)
    (g f : Euclid3 → Vec3C) :
    HasStaticMFMTCancellation σj σk nj g f ↔
      skewSurfacePairing σj nj g (fun x ↦ (1 / 2 : ℂ) • f x - mfieOpStatic σk nj f x) = 0 :=
  Iff.rfl

/-- Equivalence characterization of `HasStaticMFMTCancellation`. -/
@[simp, grind =]
theorem hasStaticMFMTCancellation_iff (σj σk : Measure Euclid3) (nj : Euclid3 → Euclid3)
    (g f : Euclid3 → Vec3C) :
    HasStaticMFMTCancellation σj σk nj g f ↔
      skewSurfacePairing σj nj g (fun x ↦ (1 / 2 : ℂ) • f x - mfieOpStatic σk nj f x) = 0 :=
  Iff.rfl

/-- On a single subdomain ($j = k$), `HasStaticMFMTCancellation` specializes to
`HasStaticMFIECancellation`. -/
theorem hasStaticMFMTCancellation_self (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g f : Euclid3 → Vec3C) :
    HasStaticMFMTCancellation σ σ n g f ↔ HasStaticMFIECancellation σ n g f := Iff.rfl

/-- On any diagonal subdomain ($j = k$), the projected Gram identity term vanishes identically
for invertible `G`: $P^\Sigma G^{-1} (\tfrac{1}{2} G) P^{\Lambda\mathrm{H}} = 0$ (`§V.C`,
lines 755–759). -/
theorem mtDiag_halfGram_vanishes (M : ClosedOrientableSurfaceMesh)
    {G : Matrix M.E M.E ℂ} (hG : IsUnit G) :
    M.starProjectorComplex * G⁻¹ * ((1 / 2 : ℂ) • G) * M.solenoidalProjectorComplex = 0 := by
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  calc M.starProjectorComplex * G⁻¹ * ((1 / 2 : ℂ) • G) * M.solenoidalProjectorComplex
      = (1 / 2 : ℂ) • (M.starProjectorComplex * (G⁻¹ * G) * M.solenoidalProjectorComplex) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (1 / 2 : ℂ) • (M.starProjectorComplex * M.solenoidalProjectorComplex) := by
          rw [Matrix.nonsing_inv_mul _ hGdet, Matrix.mul_one]
    _ = 0 := by rw [M.starProjectorComplex_mul_solenoidalProjectorComplex, smul_zero]

/-- On a diagonal subdomain ($j = k$), discrete multitrace cancellation implies independent
vanishing of the projected static block
$P_k^\Sigma G_k^{-1} K_{kk}^{(0)} P_k^{\Lambda\mathrm{H}} = 0$ (`§V.C`, lines 759–762). -/
theorem mtDiag_static_vanishes_of_dis_vanishing (M : ClosedOrientableSurfaceMesh)
    {G K₀ : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (hdis : M.starProjectorComplex * G⁻¹ * ((1 / 2 : ℂ) • G - K₀) *
      M.solenoidalProjectorComplex = 0) :
    M.starProjectorComplex * G⁻¹ * K₀ * M.solenoidalProjectorComplex = 0 := by
  rw [Matrix.mul_sub, Matrix.sub_mul, mtDiag_halfGram_vanishes M hG, zero_sub,
    neg_eq_zero] at hdis
  exact hdis

/-- On an off-diagonal subdomain ($j \ne k$), under joint discrete cancellation
$P_j^\Sigma G_j^{-1} (\tfrac{1}{2} G_{jk} - K_{jk}^{(0)}) P_k^{\Lambda\mathrm{H}} = 0$, joint
identity--static removal yields
$-P_j^\Sigma G_j^{-1} K_{jk,\mathrm{ext}} P_k^{\Lambda\mathrm{H}}$, whereas extracting
$K_{jk}^{(0)}$ alone leaves $\tfrac{1}{2} P_j^\Sigma G_j^{-1} G_{jk} P_k^{\Lambda\mathrm{H}} =
P_j^\Sigma G_j^{-1} K_{jk}^{(0)} P_k^{\Lambda\mathrm{H}}$ (`§V.C`, lines 765–767). -/
theorem mtOffDiag_joint_vs_separate_mismatch (Mj Mk : ClosedOrientableSurfaceMesh)
    (Gj : Matrix Mj.E Mj.E ℂ) (Gjk Kjk0 KjkExt : Matrix Mj.E Mk.E ℂ)
    (hdis : Mj.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk - Kjk0) *
      Mk.solenoidalProjectorComplex = 0) :
    (Mj.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk - (Kjk0 + KjkExt)) *
        Mk.solenoidalProjectorComplex =
      -(Mj.starProjectorComplex * Gj⁻¹ * KjkExt * Mk.solenoidalProjectorComplex)) ∧
    (Mj.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk - KjkExt) *
        Mk.solenoidalProjectorComplex -
      (-(Mj.starProjectorComplex * Gj⁻¹ * KjkExt * Mk.solenoidalProjectorComplex)) =
        (1 / 2 : ℂ) • (Mj.starProjectorComplex * Gj⁻¹ * Gjk * Mk.solenoidalProjectorComplex)) ∧
    ((1 / 2 : ℂ) • (Mj.starProjectorComplex * Gj⁻¹ * Gjk * Mk.solenoidalProjectorComplex) =
      Mj.starProjectorComplex * Gj⁻¹ * Kjk0 * Mk.solenoidalProjectorComplex) := by
  have hsplit : Mj.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk - Kjk0) *
        Mk.solenoidalProjectorComplex =
      (1 / 2 : ℂ) • (Mj.starProjectorComplex * Gj⁻¹ * Gjk * Mk.solenoidalProjectorComplex) -
        Mj.starProjectorComplex * Gj⁻¹ * Kjk0 * Mk.solenoidalProjectorComplex := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨?_, ?_, sub_eq_zero.mp (hsplit.symm.trans hdis)⟩
  · have hsub : (1 / 2 : ℂ) • Gjk - (Kjk0 + KjkExt) =
        ((1 / 2 : ℂ) • Gjk - Kjk0) - KjkExt := by abel
    rw [hsub, Matrix.mul_sub, Matrix.sub_mul, hdis, zero_sub]
  · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]; abel

/-- Under invertibility `IsUnit Gj`, the algebraic Gram inverse structure
(`IsBlockAntiUpperTri3` of $\widetilde{D}_j^\top G_j D_j$), and continuous multitrace static
cancellation `HasStaticMFMTCancellation` on dual-loop test vs.
harmonic/local-loop trial pairs (blocks `(2, 1)` and `(2, 2)`), the discrete multitrace
cancellation identity  holds and enforces joint static--identity
removal over separate extraction. -/
theorem mtOffDiag_joint_vs_separate_of_cancellation (Mj Mk : ClosedOrientableSurfaceMesh)
    (f₀j : Mj.F) (v₀j : Mj.V)
    (bHj : Module.Basis (Fin (Module.finrank ℝ Mj.quasiHarmonicSubspace)) ℝ
      Mj.quasiHarmonicSubspace)
    (f₀k : Mk.F) (v₀k : Mk.V)
    (bHk : Module.Basis (Fin (Module.finrank ℝ Mk.quasiHarmonicSubspace)) ℝ
      Mk.quasiHarmonicSubspace)
    {σj σk : Measure Euclid3} (nj : Euclid3 → Euclid3)
    {Gj : Matrix Mj.E Mj.E ℂ} (hGj : IsUnit Gj)
    (hanti : IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex Mj f₀j v₀j bHj)ᵀ * Gj *
        helmholtzBasisComplex Mj f₀j v₀j bHj))
    (gj : Mj.E → Euclid3 → Vec3C) (fk : Mk.E → Euclid3 → Vec3C)
    (KjkExt : Matrix Mj.E Mk.E ℂ)
    (hf : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (gj m x))
      (fk k x)) σj)
    (hK : ∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nj x)) (gj m x))
      (mfieOpStatic σk nj (fk k) x)) σj)
    (hpv : ∀ k, ∀ᵐ x ∂σj, ∃ L, HasCauchyPVAt σk x
      (fun y ↦ crossVec3C (staticGreenGrad x y) (fk k y)) L)
    (hint_on : ∀ k, ∀ᵐ x ∂σj, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IntegrableOn (fun y ↦ crossVec3C (staticGreenGrad x y) (fk k y))
        {y : Euclid3 | ε < ‖x - y‖} σk)
    (hcan : ∀ (a : {f : Mj.F // f ≠ f₀j})
        (b : Fin (Module.finrank ℝ Mk.quasiHarmonicSubspace) ⊕ {v : Mk.V // v ≠ v₀k}),
      HasStaticMFMTCancellation σj σk nj
        (fun x ↦ ∑ l : Mj.E, dualHelmholtzBasisComplex Mj f₀j v₀j bHj l (Sum.inr (Sum.inr a)) •
          gj l x)
        (fun x ↦ ∑ l : Mk.E, helmholtzBasisComplex Mk f₀k v₀k bHk l (Sum.inr b) • fk l x)) :
    let Gjk : Matrix Mj.E Mk.E ℂ := skewGalerkinMatrix σj nj gj fk
    let Kjk0 : Matrix Mj.E Mk.E ℂ :=
      skewGalerkinMatrix σj nj gj (fun l ↦ mfieOpStatic σk nj (fk l))
    (Mj.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk - Kjk0) *
        Mk.solenoidalProjectorComplex = 0) ∧
    (Mj.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk - (Kjk0 + KjkExt)) *
        Mk.solenoidalProjectorComplex =
      -(Mj.starProjectorComplex * Gj⁻¹ * KjkExt * Mk.solenoidalProjectorComplex)) ∧
    (Mj.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk - KjkExt) *
        Mk.solenoidalProjectorComplex -
      (-(Mj.starProjectorComplex * Gj⁻¹ * KjkExt * Mk.solenoidalProjectorComplex)) =
        (1 / 2 : ℂ) • (Mj.starProjectorComplex * Gj⁻¹ * Gjk * Mk.solenoidalProjectorComplex)) ∧
    ((1 / 2 : ℂ) • (Mj.starProjectorComplex * Gj⁻¹ * Gjk * Mk.solenoidalProjectorComplex) =
      Mj.starProjectorComplex * Gj⁻¹ * Kjk0 * Mk.solenoidalProjectorComplex) := by
  intro Gjk Kjk0
  have hdis : Mj.starProjectorComplex * Gj⁻¹ * ((1 / 2 : ℂ) • Gjk - Kjk0) *
      Mk.solenoidalProjectorComplex = 0 :=
    projected_static_block_eq_zero_of_cancellation Mj Mk f₀j v₀j bHj f₀k v₀k bHk nj hGj hanti
      gj fk hf hK hpv hint_on (fun a b ↦ (hasStaticMFMTCancellation_iff σj σk nj _ _).mp (hcan a b))
  exact ⟨hdis, mtOffDiag_joint_vs_separate_mismatch Mj Mk Gj Gjk Kjk0 KjkExt hdis⟩

end MultitraceImplementation

/-! ### Section V.D: Barycentric Refinement Factor and Complexity Analysis -/

section ComplexityAnalysis

/-- Number of triangles in the barycentric refinement of `M`: each triangle splits into `6`
sub-triangles (`§V.D`, line 771). -/
def barycentricRefinementFaces (M : ClosedOrientableSurfaceMesh) : ℕ := 6 * Fintype.card M.F

/-- Definitional expansion of `barycentricRefinementFaces`. -/
lemma barycentricRefinementFaces_def (M : ClosedOrientableSurfaceMesh) :
    barycentricRefinementFaces M = 6 * Fintype.card M.F := by rfl

/-- Exact evaluation of `barycentricRefinementFaces`. -/
@[simp, grind =]
theorem barycentricRefinementFaces_eq (M : ClosedOrientableSurfaceMesh) :
    barycentricRefinementFaces M = 6 * Fintype.card M.F := by rfl

/-- Number of edges in the barycentric refinement of `M`: each original edge splits into `2`
edges and each triangle acquires `6` interior barycentric edges (`§V.D`, line 771). -/
def barycentricRefinementEdges (M : ClosedOrientableSurfaceMesh) : ℕ :=
  2 * Fintype.card M.E + 6 * Fintype.card M.F

/-- Definitional expansion of `barycentricRefinementEdges`. -/
lemma barycentricRefinementEdges_def (M : ClosedOrientableSurfaceMesh) :
    barycentricRefinementEdges M = 2 * Fintype.card M.E + 6 * Fintype.card M.F := by rfl

/-- Exact evaluation of `barycentricRefinementEdges`. -/
@[simp, grind =]
theorem barycentricRefinementEdges_eq (M : ClosedOrientableSurfaceMesh) :
    barycentricRefinementEdges M = 2 * Fintype.card M.E + 6 * Fintype.card M.F := by rfl

/-- Constant-factor `6` edge scaling under barycentric refinement of any closed triangulated
surface mesh (`§V.D`, line 771): `barycentricRefinementEdges M = 6 * Fintype.card M.E`. -/
theorem barycentricRefinementEdges_eq_six_mul (M : ClosedOrientableSurfaceMesh)
    (h : M.IsTriangulated) :
    barycentricRefinementEdges M = 6 * Fintype.card M.E := by
  rw [barycentricRefinementEdges_def]; rw [M.isTriangulated_iff] at h; omega

/-- Concrete constant-factor `6` barycentric refinement counts on `octahedronMesh` and
`torus7Mesh`. -/
theorem barycentricRefinement_octahedron_torus7 :
    (barycentricRefinementEdges octahedronMesh = 6 * Fintype.card octahedronMesh.E ∧
      barycentricRefinementFaces octahedronMesh = 6 * Fintype.card octahedronMesh.F) ∧
    (barycentricRefinementEdges torus7Mesh = 6 * Fintype.card torus7Mesh.E ∧
      barycentricRefinementFaces torus7Mesh = 6 * Fintype.card torus7Mesh.F) :=
  ⟨⟨barycentricRefinementEdges_eq_six_mul octahedronMesh octahedronMesh_isTriangulated,
      barycentricRefinementFaces_eq octahedronMesh⟩,
    ⟨barycentricRefinementEdges_eq_six_mul torus7Mesh torus7Mesh_isTriangulated,
      barycentricRefinementFaces_eq torus7Mesh⟩⟩

/-- A constant factor of `6` leaves asymptotic complexity unchanged (`§V.D`, line 771). -/
theorem isBigO_const_six_mul (f : ℝ → ℝ) :
    (fun N : ℝ ↦ (6 : ℝ) * f N) =O[atTop] f :=
  (Asymptotics.isBigO_refl f atTop).const_mul_left 6

/-- Linear stabilization overhead is strictly dominated by quadratic assembly and dense matrix
application (`§V.D`, lines 773–775): $C_1 N = o(C_2 N^2)$ as $N \to \infty$ for $C_2 \ne 0$. -/
theorem isLittleO_linear_vs_quadratic (C₁ C₂ : ℝ) (hC₂ : C₂ ≠ 0) :
    (fun N : ℝ ↦ C₁ * N) =o[atTop] fun N : ℝ ↦ C₂ * N ^ 2 := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Filter.eventually_ge_atTop (|C₁| / (c * |C₂|) + 1)] with N hN
  have hC2_pos : 0 < c * |C₂| := mul_pos hc (abs_pos.mpr hC₂)
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hbound : |C₁| ≤ c * |C₂| * N := by
    rw [mul_comm (c * |C₂|) N]
    exact (div_le_iff₀ hC2_pos).mp (le_trans (by linarith) hN)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_sq, abs_of_pos hNpos]
  calc |C₁| * N ≤ (c * |C₂| * N) * N := by gcongr
    _ = c * (|C₂| * N ^ 2) := by ring

/-- Linear stabilization overhead is strictly dominated even by quasi-linear
$\mathcal{O}(N \log N)$ complexity (`§V.D`, lines 773–775): $C_1 N = o(C_2 N \log N)$ as
$N \to \infty$ for $C_2 \ne 0$. -/
theorem isLittleO_linear_vs_quasilinear (C₁ C₂ : ℝ) (hC₂ : C₂ ≠ 0) :
    (fun N : ℝ ↦ C₁ * N) =o[atTop] fun N : ℝ ↦ C₂ * (N * Real.log N) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (|C₁| / (c * |C₂|) + 1)] with N hN1 hNlog
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hC2_pos : 0 < c * |C₂| := mul_pos hc (abs_pos.mpr hC₂)
  have hbound : |C₁| ≤ c * |C₂| * Real.log N := by
    rw [mul_comm (c * |C₂|) (Real.log N)]
    exact (div_le_iff₀ hC2_pos).mp (le_trans (by linarith) hNlog)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hNpos,
    abs_of_nonneg (Real.log_nonneg hN1)]
  calc |C₁| * N ≤ (c * |C₂| * Real.log N) * N := by gcongr
    _ = c * (|C₂| * (N * Real.log N)) := by ring

/-- Preservation of quasi-linear $\mathcal{O}(N \log N)$ fast-method complexity under additional
linear-complexity stabilization operations (`§V.D`, lines 773–775):
$C_1 N + C_2 (N \log N) = \mathcal{O}(N \log N)$ as $N \to \infty$. -/
theorem isBigO_quasilinear_add_linear (C₁ C₂ : ℝ) :
    (fun N : ℝ ↦ C₁ * N + C₂ * (N * Real.log N)) =O[atTop] fun N : ℝ ↦ N * Real.log N := by
  have hlin : (fun N : ℝ ↦ C₁ * N) =O[atTop] fun N : ℝ ↦ N * Real.log N := by
    simpa only [one_mul] using (isLittleO_linear_vs_quasilinear C₁ 1 one_ne_zero).isBigO
  exact hlin.add ((Asymptotics.isBigO_refl _ _).const_mul_left C₂)

end ComplexityAnalysis

end Papers.arxiv_2608_08314
