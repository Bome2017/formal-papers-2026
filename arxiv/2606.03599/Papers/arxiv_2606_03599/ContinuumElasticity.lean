module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingkai Zhang, Xing-Long Lyu, Tiexiang Li,
   Wen-Wei Lin, "An Efficient Parity-Blocked Method for Band-Structure Computation of 3D
   Anisotropic Phononic Crystals", arXiv:2606.03599v1, https://arxiv.org/abs/2606.03599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Orthotropic
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2606_03599.Defs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Continuum Anisotropic Elasticity Coordinate Transform and Constitutive Law

Coordinate transform between reduced lattice coordinates and Cartesian coordinates, Bloch
periodicity along primitive lattice translations, canonical Voigt and infinitesimal strain
identifications with `Elasticity` and `Matrix.infinitesimalStrain`, and the fourth-order
constitutive law equivalence.

## Main declarations

- `Papers.arxiv_2606_03599.coordMap`, `Papers.arxiv_2606_03599.partialDeriv`,
  `Papers.arxiv_2606_03599.partialDeriv_comp_coordMap`,
  `Papers.arxiv_2606_03599.grad_cartesian_eq_inv_transpose_grad_reduced`,
  `Papers.arxiv_2606_03599.grad_cartesian_mulVec_eq_inv_transpose`,
  `Papers.arxiv_2606_03599.blochPhaseOfWaveVec`, `Papers.arxiv_2606_03599.IsBlochPeriodic`,
  `Papers.arxiv_2606_03599.blochPlaneWave_isBlochPeriodic`.
- `Papers.arxiv_2606_03599.cauchyStrain`, `Papers.arxiv_2606_03599.voigtStrainVec`,
  `Papers.arxiv_2606_03599.voigtStrainField`, `Papers.arxiv_2606_03599.voigtToTensor`,
  `Papers.arxiv_2606_03599.cauchyStrain_real_eq_infinitesimalStrain`,
  `Papers.arxiv_2606_03599.voigtStrainVec_real_eq`,
  `Papers.arxiv_2606_03599.voigtToTensor_real_eq`,
  `Papers.arxiv_2606_03599.constitutive_fourthOrder_iff_voigt`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 2, Section 3.1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex

/-! ### 1. Coordinate Transform and Bloch Periodicity -/

section CoordinateAndBloch

/-- Affine-linear lattice coordinate map `x = A_lat *ᵥ r`. -/
def coordMap (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3 → ℝ) : Fin 3 → ℝ := A_lat *ᵥ r
lemma coordMap_def (A_lat : Matrix (Fin 3) (Fin 3) ℝ) :
    coordMap A_lat = fun r ↦ A_lat *ᵥ r := by rfl
@[simp] lemma coordMap_apply (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3 → ℝ) :
    coordMap A_lat r = A_lat *ᵥ r := by rfl

/-- Directional partial derivative `∂_{x_m} f(x)` of a complex-valued field on `ℝ³`. -/
noncomputable def partialDeriv (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) (m : Fin 3) : ℂ :=
  fderiv ℝ f x (Pi.single m 1)
lemma partialDeriv_def (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) (m : Fin 3) :
    partialDeriv f x m = fderiv ℝ f x (Pi.single m 1) := by rfl

/-- Complex scalar homogeneity of `partialDeriv`. -/
lemma partialDeriv_const_smul (c : ℂ) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) (m : Fin 3) :
    partialDeriv (fun y ↦ c • f y) x m = c * partialDeriv f x m := by
  rw [partialDeriv_def, show (fun y ↦ c • f y) = c • f from rfl, fderiv_const_smul_field]
  simp [partialDeriv_def]

/-- Complex scalar multiplication homogeneity of `partialDeriv`. -/
lemma partialDeriv_const_mul (c : ℂ) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) (m : Fin 3) :
    partialDeriv (fun y ↦ c * f y) x m = c * partialDeriv f x m := by
  simpa [smul_eq_mul] using partialDeriv_const_smul c f x m

private def coordCLM (A_lat : Matrix (Fin 3) (Fin 3) ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toLinearMap := A_lat.mulVecLin
  cont := by
    rw [show A_lat.mulVecLin.toFun = fun x i ↦ ∑ j : Fin 3, A_lat i j * x j from by
      ext x i; change (A_lat.mulVecLin x) i = _; rw [Matrix.mulVecLin_apply]
      simp [Matrix.mulVec, dotProduct]]
    exact continuous_pi fun i ↦
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)

@[simp] private lemma coordCLM_apply (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3 → ℝ) :
    coordCLM A_lat r = A_lat *ᵥ r := Matrix.mulVecLin_apply A_lat r

/-- Reduced-coordinate partial derivatives expressed via `A_latᵀ`. -/
theorem partialDeriv_comp_coordMap (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    {f : (Fin 3 → ℝ) → ℂ} {r : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f (A_lat *ᵥ r)) (s : Fin 3) :
    partialDeriv (fun y ↦ f (A_lat *ᵥ y)) r s =
      ∑ m : Fin 3, ((A_lat m s : ℝ) : ℂ) * partialDeriv f (A_lat *ᵥ r) m := by
  have hcomp : fderiv ℝ (fun y ↦ f (A_lat *ᵥ y)) r =
      (fderiv ℝ f (A_lat *ᵥ r)).comp (coordCLM A_lat) := by
    have hf' : DifferentiableAt ℝ f (coordCLM A_lat r) := by rwa [coordCLM_apply]
    rw [show (fun y ↦ f (A_lat *ᵥ y)) = f ∘ coordCLM A_lat from
      funext fun y ↦ congrArg f (coordCLM_apply A_lat y).symm,
      fderiv_comp r hf' (coordCLM A_lat).differentiableAt, ContinuousLinearMap.fderiv,
      coordCLM_apply]
  have hsingle : A_lat *ᵥ Pi.single s (1 : ℝ) =
      ∑ m : Fin 3, A_lat m s • Pi.single m (1 : ℝ) := by
    ext m; simp [Matrix.mulVec_apply, Pi.single_apply]
  simp only [partialDeriv_def, hcomp, ContinuousLinearMap.comp_apply, coordCLM_apply]
  rw [hsingle, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, Complex.real_smul]

/-- Cartesian gradient transformation `∇_x = A_lat⁻ᵀ ∇_r` for an invertible lattice matrix. -/
theorem grad_cartesian_eq_inv_transpose_grad_reduced (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : IsUnit A_lat) {f : (Fin 3 → ℝ) → ℂ} {r : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f (A_lat *ᵥ r)) (m : Fin 3) :
    partialDeriv f (A_lat *ᵥ r) m =
      ∑ s : Fin 3, ((A_lat⁻¹ s m : ℝ) : ℂ) * partialDeriv (fun y ↦ f (A_lat *ᵥ y)) r s := by
  have hmul : A_lat * A_lat⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A_lat ((Matrix.isUnit_iff_isUnit_det A_lat).mp hA)
  calc
    partialDeriv f (A_lat *ᵥ r) m
        = ∑ m' : Fin 3, (((A_lat * A_lat⁻¹) m' m : ℝ) : ℂ) *
            partialDeriv f (A_lat *ᵥ r) m' := by simp [hmul, Matrix.one_apply, apply_ite]
    _ = ∑ m' : Fin 3, (∑ s : Fin 3, ((A_lat⁻¹ s m : ℝ) : ℂ) * ((A_lat m' s : ℝ) : ℂ)) *
          partialDeriv f (A_lat *ᵥ r) m' :=
          Finset.sum_congr rfl fun m' _ ↦ by
            simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
            congr 1; exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ s : Fin 3, ((A_lat⁻¹ s m : ℝ) : ℂ) *
          ∑ m' : Fin 3, ((A_lat m' s : ℝ) : ℂ) * partialDeriv f (A_lat *ᵥ r) m' := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    _ = ∑ s : Fin 3, ((A_lat⁻¹ s m : ℝ) : ℂ) * partialDeriv (fun y ↦ f (A_lat *ᵥ y)) r s :=
          Finset.sum_congr rfl fun s _ ↦ by rw [partialDeriv_comp_coordMap A_lat hf s]

/-- Matrix-vector form `∇_x f = A_lat⁻ᵀ ∇_r (f ∘ A_lat)` of the Cartesian gradient transform. -/
theorem grad_cartesian_mulVec_eq_inv_transpose (A_lat : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : IsUnit A_lat) {f : (Fin 3 → ℝ) → ℂ} {r : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f (A_lat *ᵥ r)) :
    (fun m ↦ partialDeriv f (A_lat *ᵥ r) m) =
      ((A_lat⁻¹)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ
        (fun s ↦ partialDeriv (fun y ↦ f (A_lat *ᵥ y)) r s) := by
  ext m; simpa [Matrix.mulVec,
    dotProduct] using grad_cartesian_eq_inv_transpose_grad_reduced A_lat hA hf m

/-- Bloch boundary phase vector `φ_ℓ = 2π κ_ℓ = q · a_ℓ`. -/
def blochPhaseOfWaveVec (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun ℓ ↦ q ⬝ᵥ A_lat.col ℓ
lemma blochPhaseOfWaveVec_def (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ) :
    blochPhaseOfWaveVec A_lat q = fun ℓ ↦ q ⬝ᵥ A_lat.col ℓ := by rfl
@[simp] lemma blochPhaseOfWaveVec_apply (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ)
    (ℓ : Fin 3) : blochPhaseOfWaveVec A_lat q ℓ = q ⬝ᵥ A_lat.col ℓ := by rfl

/-- Continuum Bloch periodicity `f(x + a_s) = exp(I * φ_s) • f(x)`. -/
def IsBlochPeriodic (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (φ : Fin 3 → ℝ)
    {E : Type*} [SMul ℂ E] (f : (Fin 3 → ℝ) → E) : Prop :=
  ∀ (r : Fin 3 → ℝ) (s : Fin 3),
    f (A_lat *ᵥ (r + Pi.single s 1)) = Complex.exp (Complex.I * φ s) • f (A_lat *ᵥ r)
lemma isBlochPeriodic_def (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (φ : Fin 3 → ℝ)
    {E : Type*} [SMul ℂ E] (f : (Fin 3 → ℝ) → E) :
    IsBlochPeriodic A_lat φ f ↔
      ∀ (r : Fin 3 → ℝ) (s : Fin 3),
        f (A_lat *ᵥ (r + Pi.single s 1)) = Complex.exp (Complex.I * φ s) • f (A_lat *ᵥ r) := by rfl

/-- Plane waves `x ↦ exp(I * (q · x)) • a` are Bloch periodic with phase `blochPhaseOfWaveVec`. -/
theorem blochPlaneWave_isBlochPeriodic (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ)
    {E : Type*} [MulAction ℂ E] (a : E) :
    IsBlochPeriodic A_lat (blochPhaseOfWaveVec A_lat q)
      (fun x ↦ Complex.exp (Complex.I * ((q ⬝ᵥ x : ℝ) : ℂ)) • a) := by
  intro r s; dsimp only
  have hcol : A_lat *ᵥ Pi.single s (1 : ℝ) = A_lat.col s := by
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [Matrix.mulVec_add, dotProduct_add, hcol, ← blochPhaseOfWaveVec_apply A_lat q s,
    Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm (Complex.exp _), mul_smul]

end CoordinateAndBloch

/-! ### 2. Canonical Voigt Strain, Cauchy Strain, and Fourth-Order Constitutive Law -/

section VoigtConstitutive

/-- Symmetric Cauchy infinitesimal strain tensor component `(1/2)(∂_{x_j} u_i + ∂_{x_i} u_j)`. -/
noncomputable def cauchyStrain (u : (Fin 3 → ℝ) → (Fin 3 → ℂ)) (x : Fin 3 → ℝ)
    (i j : Fin 3) : ℂ :=
  (1 / 2 : ℂ) * (partialDeriv (fun y ↦ u y i) x j + partialDeriv (fun y ↦ u y j) x i)
lemma cauchyStrain_def (u : (Fin 3 → ℝ) → (Fin 3 → ℂ)) (x : Fin 3 → ℝ) (i j : Fin 3) :
    cauchyStrain u x i j =
      (1 / 2 : ℂ) * (partialDeriv (fun y ↦ u y i) x j + partialDeriv (fun y ↦ u y j) x i) := by rfl

/-- Engineering-shear Voigt strain vector `[ε₁₁, ε₂₂, ε₃₃, 2ε₂₃, 2ε₁₃, 2ε₁₂]ᵀ`. -/
def voigtStrainVec (ε : Fin 3 → Fin 3 → ℂ) : Fin 6 → ℂ :=
  ![ε 0 0, ε 1 1, ε 2 2, 2 * ε 1 2, 2 * ε 0 2, 2 * ε 0 1]
lemma voigtStrainVec_def (ε : Fin 3 → Fin 3 → ℂ) :
    voigtStrainVec ε = ![ε 0 0, ε 1 1, ε 2 2, 2 * ε 1 2, 2 * ε 0 2, 2 * ε 0 1] := by rfl

/-- Voigt strain vector field `ε̃(u)(x)` evaluated from `cauchyStrain`. -/
noncomputable def voigtStrainField (u : (Fin 3 → ℝ) → (Fin 3 → ℂ)) (x : Fin 3 → ℝ) :
    Fin 6 → ℂ := voigtStrainVec (cauchyStrain u x)
lemma voigtStrainField_def (u : (Fin 3 → ℝ) → (Fin 3 → ℂ)) (x : Fin 3 → ℝ) :
    voigtStrainField u x = voigtStrainVec (cauchyStrain u x) := by rfl

/-- Symmetric `3 × 3` stress tensor reconstructed from a `[11, 22, 33, 23, 13, 12]` Voigt vector. -/
def voigtToTensor (t : Fin 6 → ℂ) : Fin 3 → Fin 3 → ℂ :=
  ![![t 0, t 5, t 4], ![t 5, t 1, t 3], ![t 4, t 3, t 2]]
lemma voigtToTensor_def (t : Fin 6 → ℂ) :
    voigtToTensor t = ![![t 0, t 5, t 4], ![t 5, t 1, t 3], ![t 4, t 3, t 2]] := by rfl

/-- Real displacement Cauchy strain agrees with `Matrix.infinitesimalStrain` of the Jacobian. -/
theorem cauchyStrain_real_eq_infinitesimalStrain
    {u : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (i j : Fin 3) :
    cauchyStrain (fun y k ↦ ((u y k : ℝ) : ℂ)) x i j =
      ((Matrix.infinitesimalStrain
        (Matrix.of fun a b ↦ fderiv ℝ (fun y ↦ u y a) x (Pi.single b 1)) i j : ℝ) : ℂ) := by
  have hp : ∀ a b : Fin 3, partialDeriv (fun y ↦ ((u y a : ℝ) : ℂ)) x b =
      ((fderiv ℝ (fun y ↦ u y a) x (Pi.single b 1) : ℝ) : ℂ) := fun a b ↦ by
    rw [partialDeriv_def, show (fun y ↦ ((u y a : ℝ) : ℂ)) = Complex.ofRealCLM ∘ (fun y ↦ u y a)
      from rfl, fderiv_comp x Complex.ofRealCLM.differentiableAt ((differentiableAt_pi.mp hu) a),
      Complex.ofRealCLM.fderiv, ContinuousLinearMap.comp_apply]; rfl
  simp only [cauchyStrain_def, Matrix.infinitesimalStrain_apply, Matrix.of_apply, hp,
    Complex.ofReal_mul, Complex.ofReal_add]; norm_num

/-- Engineering-shear `voigtStrainVec` agrees with `Elasticity.voigtMult * Elasticity.voigtVec`. -/
theorem voigtStrainVec_real_eq (ε : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 6) :
    voigtStrainVec (fun i j ↦ ((ε i j : ℝ) : ℂ)) a =
      ((Elasticity.voigtMult a * Elasticity.voigtVec ε a : ℝ) : ℂ) := by
  fin_cases a <;> simp [voigtStrainVec_def, Elasticity.voigtMult_def]

/-- Tensor reconstruction `voigtToTensor` agrees with `Elasticity.voigtToMatrix`. -/
theorem voigtToTensor_real_eq (t : Fin 6 → ℝ) (i j : Fin 3) :
    voigtToTensor (fun a ↦ ((t a : ℝ) : ℂ)) i j =
      ((Elasticity.voigtToMatrix t i j : ℝ) : ℂ) := by
  fin_cases i <;> fin_cases j <;> simp [voigtToTensor_def, Elasticity.voigtToMatrix_def]

/-- Equivalence between the fourth-order Hooke constitutive law `τ_{ij} = ∑_{k,l} W_{ijkl} ε_{kl}`
and the `6 × 6` Voigt matrix law `voigtVec τ =
  voigtMatrixOfTensor W *ᵥ (voigtMult · * voigtVec ε ·)`. -/
theorem constitutive_fourthOrder_iff_voigt
    (W : Elasticity.FourthOrderTensor (Fin 3)) (hW : Elasticity.HasMinorSymm W)
    {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm)
    {τ : Matrix (Fin 3) (Fin 3) ℝ} (hτ : τ.IsSymm) :
    (∀ i j, τ i j = ∑ k : Fin 3, ∑ l : Fin 3, W i j k l * ε k l) ↔
      Elasticity.voigtVec τ =
        Elasticity.voigtMatrixOfTensor W *ᵥ
          (fun a ↦ Elasticity.voigtMult a * Elasticity.voigtVec ε a) := by
  have happ : (∀ i j, τ i j = ∑ k : Fin 3, ∑ l : Fin 3, W i j k l * ε k l) ↔
      τ = Elasticity.applyMatrix W ε := by
    simp_rw [← Elasticity.applyMatrix_apply]
    exact ⟨fun h ↦ Matrix.ext h, fun h i j ↦ congrFun (congrFun h i) j⟩
  rw [happ]; refine ⟨fun h ↦ ?_, fun hv ↦ ?_⟩
  · subst h; ext a; rw [Elasticity.voigtVec_applyMatrix hW hε a, Matrix.mulVec, dotProduct]
  · have hv' : Elasticity.voigtVec τ = Elasticity.voigtVec (Elasticity.applyMatrix W ε) := by
      ext a; rw [congrFun hv a, Elasticity.voigtVec_applyMatrix hW hε a, Matrix.mulVec, dotProduct]
    calc
      τ = Elasticity.voigtToMatrix (Elasticity.voigtVec τ) :=
            (Elasticity.voigtToMatrix_voigtVec hτ).symm
      _ = Elasticity.voigtToMatrix (Elasticity.voigtVec (Elasticity.applyMatrix W ε)) :=
            congrArg Elasticity.voigtToMatrix hv'
      _ = Elasticity.applyMatrix W ε :=
            Elasticity.voigtToMatrix_voigtVec (Elasticity.applyMatrix_isSymm hW ε)

end VoigtConstitutive

end Papers.arxiv_2606_03599
