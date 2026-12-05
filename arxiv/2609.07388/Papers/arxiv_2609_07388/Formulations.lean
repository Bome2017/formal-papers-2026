module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morten Jakobsen, Jakob Seierstad Stokke,
   Kundan Kumar, Florin Adrian Radu, "Frequency Domain Biot--Allard Equations for Isotropic and
   Anisotropic Poroelastic Media: Two-field formulations and iterative splitting",
   arXiv:2609.07388, https://arxiv.org/abs/2609.07388. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Frequency-Domain Biot–Allard Formulations and Constitutive Relations

Classical differential-operator representations, anisotropic poroelastic constitutive relations,
and frequency-domain three-field, two-field, and block-operator formulation equivalences under
standard Lean axioms.

## Main declarations
- `Papers.arxiv_2609_07388.spatialPartial`, `spatialGrad`, `spatialDiv`, `spatialTensorDiv`,
  `smallStrainTensor`, `fourthOrderContract`, `matrixDoubleContract`, `relativeFluidDisp`,
  `bulkDensity`, `voigtBulkModulus`, `biotModulus`, `biotEffectiveStress`,
  `biotEffectiveStress_isotropic`, `uncontracted_eq_alpha_ne_isotropic_biotEffectiveStress`,
  `poroelasticStress`.
- `Papers.arxiv_2609_07388.SatisfiesBiotThreeField`, `darcyRelativeDisp`,
  `effectiveDensityTensor`, `SatisfiesDisplacementPressure`, `SatisfiesVelocityPressureRate`,
  `strongBlockA11`–`strongBlockA22`, `satisfiesBiotThreeField_iff_displacementPressure`,
  `satisfiesDisplacementPressure_iff_velocityPressureRate`,
  `satisfiesVelocityPressureRate_iff_displacementPressure`,
  `satisfiesVelocityPressureRate_iff_blockSystem`.

## Source correspondence
- `SplittingarXivV2.tex` (`arXiv:2609.07388`), Section 2.1–2.3 & Section 3.2 (lines 339–597):
  `eq:solid_momentum_mod`, `eq:fluid_momentum_mod`, `eq:mass_balance_mod`, `eq_alpha`,
  `eq:w_expression`, `displacement_eq`, `def_rho_eff`, `pressure_eq`, `eq:vpr_velocity`,
  `eq:vpr_pressure`, `eq:block-operators-vpr`.

## Formalization Notes
- In `SplittingarXivV2.tex` line 397 (`eq_alpha`), uncontracted $\delta_{ij}-K_s^{-1}C^{(m)}_{ijkl}$
  depends on $(k, l)$ and fails to equal $(1 - K^*/K_s)\delta_{ij}$ on 3D isotropic media with
  $K_s > 0$ and $\mu_m > 0$ (`uncontracted_eq_alpha_ne_isotropic_biotEffectiveStress`); it is
  formalized in contracted Carcione form $\delta_{ij} - (3 K_s)^{-1}\sum_k C^{(m)}_{ijkk}$
  (`biotEffectiveStress`), recovering $(1 - K^*/K_s)\delta_{ij}$ (`biotEffectiveStress_isotropic`).
-/

public section
namespace Papers.arxiv_2609_07388
open scoped BigOperators

local notation "Pt" d:max => EuclideanSpace ℝ (Fin d)
local notation "Scal" d:max => EuclideanSpace ℝ (Fin d) → ℂ
local notation "Vec" d:max => EuclideanSpace ℝ (Fin d) → Fin d → ℂ
local notation "Mat" d:max => Matrix (Fin d) (Fin d) ℂ
local notation "Tens4" d:max => Fin d → Fin d → Fin d → Fin d → ℂ
local notation "ebasis" j:max => EuclideanSpace.single j (1 : ℝ)
local notation "iω" ω:max => Complex.I * (ω : ℂ)

/-! ### Classical Spatial Differential Operators and Constitutive Relations -/
section Constitutive
variable {d : ℕ}

/-- Coordinate partial derivative $\partial_j f(x)$ of a complex scalar field on $\mathbb{R}^d$. -/
noncomputable def spatialPartial (j : Fin d) (f : Scal d) (x : Pt d) : ℂ := fderiv ℝ f x (ebasis j)
theorem spatialPartial_def (j : Fin d) (f : Scal d) :
    spatialPartial j f = fun x ↦ fderiv ℝ f x (ebasis j) := by rfl
@[simp] theorem spatialPartial_apply (j : Fin d) (f x) :
    spatialPartial j f x = fderiv ℝ f x (ebasis j) := by rfl
/-- Constant complex scalar factors commute unconditionally with `spatialPartial`. -/
theorem spatialPartial_const_mul (j : Fin d) (c : ℂ) (f : Scal d) (x : Pt d) :
    spatialPartial j (fun y ↦ c * f y) x = c * spatialPartial j f x := by
  by_cases hc : c = 0; · subst hc; simp [spatialPartial]
  by_cases hf : DifferentiableAt ℝ f x; · simp [spatialPartial, fderiv_const_mul hf]
  have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := fun h ↦
    hf ((funext fun y ↦ inv_mul_cancel_left₀ hc (f y)) ▸ h.const_mul c⁻¹)
  simp [spatialPartial, fderiv_zero_of_not_differentiableAt hf,
    fderiv_zero_of_not_differentiableAt hcf]
/-- Additivity of `spatialPartial` for differentiable scalar fields. -/
theorem spatialPartial_add (j : Fin d) {f g : Scal d} {x : Pt d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialPartial j (fun y ↦ f y + g y) x = spatialPartial j f x + spatialPartial j g x := by
  change fderiv ℝ (f + g) x (ebasis j) = _; rw [fderiv_add hf hg]; rfl
/-- Linearity under subtraction of `spatialPartial` for differentiable scalar fields. -/
theorem spatialPartial_sub (j : Fin d) {f g : Scal d} {x : Pt d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialPartial j (fun y ↦ f y - g y) x = spatialPartial j f x - spatialPartial j g x := by
  change fderiv ℝ (f - g) x (ebasis j) = _; rw [fderiv_sub hf hg]; rfl
/-- Spatial gradient $\nabla p(x) \in \mathbb{C}^d$ of a complex scalar field. -/
noncomputable def spatialGrad (p : Scal d) (x : Pt d) (j : Fin d) : ℂ := spatialPartial j p x
theorem spatialGrad_def (p : Scal d) : spatialGrad p = fun x j ↦ spatialPartial j p x := by rfl
@[simp] theorem spatialGrad_apply (p : Scal d) (x j) : spatialGrad p x j = spatialPartial j p x :=
  by rfl
/-- Complex scalar homogeneity of `spatialGrad`. -/
theorem spatialGrad_const_mul (c : ℂ) (p : Scal d) (x j) :
    spatialGrad (fun y ↦ c * p y) x j = c * spatialGrad p x j := spatialPartial_const_mul j c p x
/-- Spatial divergence $\nabla \cdot \mathbf{w}(x) = \sum_{j} \partial_j w_j(x)$. -/
noncomputable def spatialDiv (w : Vec d) (x : Pt d) : ℂ := ∑ j, spatialPartial j (fun y ↦ w y j) x
theorem spatialDiv_def (w : Vec d) :
    spatialDiv w = fun x ↦ ∑ j, spatialPartial j (fun y ↦ w y j) x := by rfl
@[simp] theorem spatialDiv_apply (w : Vec d) (x) :
    spatialDiv w x = ∑ j, spatialPartial j (fun y ↦ w y j) x := by rfl
/-- Complex scalar homogeneity of `spatialDiv`. -/
theorem spatialDiv_const_mul (c : ℂ) (w : Vec d) (x : Pt d) :
    spatialDiv (fun y j ↦ c * w y j) x = c * spatialDiv w x := by
  simp_rw [spatialDiv_apply, spatialPartial_const_mul, ← Finset.mul_sum]
/-- Row-wise spatial divergence $(\nabla \cdot \boldsymbol{\sigma})_i(x)$ of a tensor field. -/
noncomputable def spatialTensorDiv (S : Pt d → Mat d) (x : Pt d) (i : Fin d) : ℂ :=
  ∑ j, spatialPartial j (fun y ↦ S y i j) x
theorem spatialTensorDiv_def (S : Pt d → Mat d) :
    spatialTensorDiv S = fun x i ↦ ∑ j, spatialPartial j (fun y ↦ S y i j) x := by rfl
@[simp] theorem spatialTensorDiv_apply (S : Pt d → Mat d) (x i) :
    spatialTensorDiv S x i = ∑ j, spatialPartial j (fun y ↦ S y i j) x := by rfl
/-- Complex scalar homogeneity of `spatialTensorDiv`. -/
theorem spatialTensorDiv_const_smul (c : ℂ) (S : Pt d → Mat d) (x : Pt d) (i : Fin d) :
    spatialTensorDiv (fun y ↦ c • S y) x i = c * spatialTensorDiv S x i := by
  simp_rw [spatialTensorDiv_apply, Matrix.smul_apply, smul_eq_mul, spatialPartial_const_mul,
    ← Finset.mul_sum]
/-- Linearized small-strain tensor $\varepsilon_{ij}$ of a displacement field. -/
noncomputable def smallStrainTensor (u : Vec d) (x : Pt d) : Mat d := Matrix.of fun i j ↦
  (2 : ℂ)⁻¹ * (spatialPartial j (fun y ↦ u y i) x + spatialPartial i (fun y ↦ u y j) x)
theorem smallStrainTensor_def (u : Vec d) : smallStrainTensor u = fun x ↦ Matrix.of fun i j ↦
    (2 : ℂ)⁻¹ * (spatialPartial j (fun y ↦ u y i) x + spatialPartial i (fun y ↦ u y j) x) := by rfl
@[simp] theorem smallStrainTensor_apply (u : Vec d) (x i j) : smallStrainTensor u x i j =
    (2 : ℂ)⁻¹ * (spatialPartial j (fun y ↦ u y i) x + spatialPartial i (fun y ↦ u y j) x) := by rfl
/-- Symmetry of the linearized small-strain tensor $\boldsymbol{\varepsilon}(\mathbf{u})(x)$. -/
theorem smallStrainTensor_isSymm (u : Vec d) (x : Pt d) : (smallStrainTensor u x).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, add_comm]
/-- Complex scalar homogeneity of `smallStrainTensor`. -/
theorem smallStrainTensor_const_mul (c : ℂ) (u : Vec d) (x : Pt d) :
    smallStrainTensor (fun y i ↦ c * u y i) x = c • smallStrainTensor u x := by
  ext i j; simp only [smallStrainTensor_apply, spatialPartial_const_mul, Matrix.smul_apply,
    smul_eq_mul]; ring
/-- Additivity of `smallStrainTensor` for differentiable displacement fields. -/
theorem smallStrainTensor_add {u v : Vec d} {x : Pt d}
    (hu : ∀ i, DifferentiableAt ℝ (fun y ↦ u y i) x)
    (hv : ∀ i, DifferentiableAt ℝ (fun y ↦ v y i) x) :
    smallStrainTensor (fun y i ↦ u y i + v y i) x =
      smallStrainTensor u x + smallStrainTensor v x := by
  ext i j; simp only [smallStrainTensor_apply, Matrix.add_apply, spatialPartial_add _ (hu _) (hv _)]
  ring
/-- Fourth-order tensor double contraction $(\mathbf{C} : \mathbf{E})_{ij}$. -/
def fourthOrderContract (C : Tens4 d) (E : Mat d) : Mat d :=
  Matrix.of fun i j ↦ ∑ k, ∑ l, C i j k l * E k l
theorem fourthOrderContract_def (C : Tens4 d) :
    fourthOrderContract C = fun E ↦ Matrix.of fun i j ↦ ∑ k, ∑ l, C i j k l * E k l := by rfl
@[simp] theorem fourthOrderContract_apply (C : Tens4 d) (E i j) :
    fourthOrderContract C E i j = ∑ k, ∑ l, C i j k l * E k l := by rfl
private theorem fourthOrderContract_smul (C : Tens4 d) (c : ℂ) (E : Mat d) :
    fourthOrderContract C (c • E) = c • fourthOrderContract C E := by
  ext i j; simp only [fourthOrderContract_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
/-- Matrix double contraction $\mathbf{A} : \mathbf{E} = \sum_{i,j} A_{ij} E_{ij}$. -/
def matrixDoubleContract (A E : Mat d) : ℂ := ∑ i, ∑ j, A i j * E i j
theorem matrixDoubleContract_def (A : Mat d) :
    matrixDoubleContract A = fun E ↦ ∑ i, ∑ j, A i j * E i j := by rfl
@[simp] theorem matrixDoubleContract_apply (A E : Mat d) :
    matrixDoubleContract A E = ∑ i, ∑ j, A i j * E i j := by rfl
/-- Right scalar homogeneity of `matrixDoubleContract`. -/
theorem matrixDoubleContract_smul_right (A : Mat d) (c : ℂ) (E : Mat d) :
    matrixDoubleContract A (c • E) = c * matrixDoubleContract A E := by
  simp only [matrixDoubleContract_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- Contracting any symmetric matrix against $\nabla \mathbf{u}$ agrees with contracting against
$\boldsymbol{\varepsilon}(\mathbf{u})$. -/
theorem matrixDoubleContract_vecGrad_eq_smallStrain {A : Mat d} (hA : A.IsSymm) (u : Vec d)
    (x : Pt d) : matrixDoubleContract A (Matrix.of fun i j ↦ spatialPartial j (fun y ↦ u y i) x) =
      matrixDoubleContract A (smallStrainTensor u x) := by
  have hswap : ∑ i, ∑ j, A i j * spatialPartial i (fun y ↦ u y j) x =
      ∑ i, ∑ j, A i j * spatialPartial j (fun y ↦ u y i) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hA.apply i j]
  simp only [matrixDoubleContract_apply, smallStrainTensor_apply, Matrix.of_apply]
  have hsplit : ∑ i, ∑ j, A i j * ((2 : ℂ)⁻¹ *
        (spatialPartial j (fun y ↦ u y i) x + spatialPartial i (fun y ↦ u y j) x)) =
      (2 : ℂ)⁻¹ * ((∑ i, ∑ j, A i j * spatialPartial j (fun y ↦ u y i) x) +
        ∑ i, ∑ j, A i j * spatialPartial i (fun y ↦ u y j) x) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, hswap]; ring
/-- Relative fluid–solid displacement $\mathbf{w}(x) = \phi(x)(\mathbf{U}(x) - \mathbf{u}(x))$. -/
def relativeFluidDisp (φ : Pt d → ℝ) (U u : Vec d) (x : Pt d) (i : Fin d) : ℂ :=
  (φ x : ℂ) * (U x i - u x i)
theorem relativeFluidDisp_def (φ : Pt d → ℝ) (U u : Vec d) :
    relativeFluidDisp φ U u = fun x i ↦ (φ x : ℂ) * (U x i - u x i) := by rfl
@[simp] theorem relativeFluidDisp_apply (φ : Pt d → ℝ) (U u : Vec d) (x i) :
    relativeFluidDisp φ U u x i = (φ x : ℂ) * (U x i - u x i) := by rfl
/-- Fluid-saturated bulk density $\rho = (1 - \phi)\rho_s + \phi\rho_f$. -/
def bulkDensity (φ ρ_s ρ_f : ℝ) : ℝ := (1 - φ) * ρ_s + φ * ρ_f
theorem bulkDensity_def (φ ρ_s ρ_f : ℝ) : bulkDensity φ ρ_s ρ_f = (1 - φ) * ρ_s + φ * ρ_f := by rfl
/-- Positivity of `bulkDensity` for porosity $\phi \in [0, 1]$ and positive phase densities. -/
theorem bulkDensity_pos {φ ρ_s ρ_f : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (hρs : 0 < ρ_s) (hρf : 0 < ρ_f) : 0 < bulkDensity φ ρ_s ρ_f := by
  rw [bulkDensity_def]; rcases eq_or_lt_of_le hφ0 with rfl | hφ_pos; · linarith
  linarith [mul_nonneg (sub_nonneg.mpr hφ1) hρs.le, mul_pos hφ_pos hρf]
/-- Voigt-average bulk modulus $K^* = \frac{1}{9} \sum_{i,j=1}^3 C^{(m)}_{iijj}$. -/
noncomputable def voigtBulkModulus (C_m : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) : ℝ :=
  (1 / 9 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, C_m i i j j
theorem voigtBulkModulus_def (C_m) :
    voigtBulkModulus C_m = (1 / 9 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, C_m i i j j := by rfl
/-- Anisotropic Biot fluid-storage modulus $M = K_s / ((1 - K^*/K_s) - \phi(1 - K_s/K_f))$. -/
noncomputable def biotModulus (K_s K_f K_star φ : ℝ) : ℝ :=
  K_s / ((1 - K_star / K_s) - φ * (1 - K_s / K_f))
theorem biotModulus_def (K_s K_f K_star φ : ℝ) :
    biotModulus K_s K_f K_star φ = K_s / ((1 - K_star / K_s) - φ * (1 - K_s / K_f)) := by rfl
/-- Positivity of `biotModulus` under $0 < K_f$, $0 < K_s$, $0 \le \phi$, $K^* < (1 - \phi)K_s$. -/
theorem biotModulus_pos {K_s K_f K_star φ : ℝ} (hKf : 0 < K_f) (hKs : 0 < K_s)
    (hφ : 0 ≤ φ) (hKstar : K_star < (1 - φ) * K_s) : 0 < biotModulus K_s K_f K_star φ := by
  rw [biotModulus_def]
  exact div_pos hKs (by linarith [(div_lt_iff₀ hKs).mpr hKstar, mul_nonneg hφ (div_pos hKs hKf).le])
/-- Biot effective stress tensor $\alpha_{ij}=\delta_{ij}-\frac{1}{3 K_s}\sum_k C^{(m)}_{ijkk}$. -/
noncomputable def biotEffectiveStress (K_s : ℝ)
    (C_m : Fin d → Fin d → Fin d → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) - (1 / (3 * K_s)) * ∑ k, C_m i j k k
theorem biotEffectiveStress_def (K_s : ℝ) (C_m : Fin d → Fin d → Fin d → Fin d → ℝ) :
    biotEffectiveStress K_s C_m = Matrix.of fun i j ↦
      (if i = j then 1 else 0) - (1 / (3 * K_s)) * ∑ k, C_m i j k k := by rfl
@[simp] theorem biotEffectiveStress_apply (K_s : ℝ) (C_m : Fin d → Fin d → Fin d → Fin d → ℝ)
    (i j) : biotEffectiveStress K_s C_m i j =
      (if i = j then 1 else 0) - (1 / (3 * K_s)) * ∑ k, C_m i j k k := by rfl
/-- Minor symmetry $C^{(m)}_{ijkl} = C^{(m)}_{jikl}$ implies symmetry of `biotEffectiveStress`. -/
theorem biotEffectiveStress_isSymm (K_s : ℝ) (C_m : Fin d → Fin d → Fin d → Fin d → ℝ)
    (hminor : ∀ i j k l, C_m i j k l = C_m j i k l) : (biotEffectiveStress K_s C_m).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, biotEffectiveStress_apply]
  have hdelta : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simp [h, eq_comm]
  rw [hdelta, Finset.sum_congr rfl fun k _ ↦ hminor j i k k]
/-- Isotropic skeleton contraction reduces `biotEffectiveStress` to $(1 - K^*/K_s)\mathbf{I}$. -/
theorem biotEffectiveStress_isotropic {K_s K_star : ℝ} (hKs : K_s ≠ 0)
    (C_m : Fin d → Fin d → Fin d → Fin d → ℝ)
    (hiso : ∀ i j, (∑ k, C_m i j k k) = 3 * K_star * (if i = j then 1 else 0)) :
    biotEffectiveStress K_s C_m = (1 - K_star / K_s) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j; rw [biotEffectiveStress_apply, hiso i j, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]; by_cases h : i = j
  · simp [h]; field_simp [hKs]
  · simp [h]
/-- For any 3D isotropic drained stiffness tensor with $K_s > 0$ and $\mu_m > 0$, the uncontracted
expression $\delta_{ij} - K_s^{-1} C^{(m)}_{ijkl}$ depends on $(k, l)$ at $(i, j) = (0, 0)$ and
differs from the isotropic effective stress $(1 - K^*/K_s)\delta_{ij}$ at both $(k, l) = (0, 0)$
and $(k, l) = (1, 1)$, whereas `biotEffectiveStress` recovers $(1 - K^*/K_s)\mathbf{I}$. -/
theorem uncontracted_eq_alpha_ne_isotropic_biotEffectiveStress {K_s lam_m μ_m : ℝ}
    (hKs : 0 < K_s) (hμ : 0 < μ_m) :
    let δ : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 1 else 0
    let C_m : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k l ↦
      lam_m * δ i j * δ k l + μ_m * (δ i k * δ j l + δ i l * δ j k)
    let K_star : ℝ := voigtBulkModulus C_m
    biotEffectiveStress K_s C_m = (1 - K_star / K_s) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      δ 0 0 - K_s⁻¹ * C_m 0 0 0 0 ≠ δ 0 0 - K_s⁻¹ * C_m 0 0 1 1 ∧
      δ 0 0 - K_s⁻¹ * C_m 0 0 0 0 ≠ (1 - K_star / K_s) * δ 0 0 ∧
      δ 0 0 - K_s⁻¹ * C_m 0 0 1 1 ≠ (1 - K_star / K_s) * δ 0 0 := by
  intro δ C_m K_star
  have hKstar : K_star = lam_m + 2 / 3 * μ_m := by
    simp only [K_star, voigtBulkModulus_def, Fin.sum_univ_three, C_m, δ]; norm_num; ring
  have hiso : ∀ i j, (∑ k, C_m i j k k) = 3 * K_star * (if i = j then 1 else 0) := by
    intro i j; rw [Fin.sum_univ_three, hKstar]
    fin_cases i <;> fin_cases j <;> simp [C_m, δ] <;> ring
  have hKs_ne : K_s ≠ 0 := hKs.ne'
  refine ⟨biotEffectiveStress_isotropic hKs_ne C_m hiso, ?_, ?_, ?_⟩
  · intro h; have h' := congr_arg (K_s * ·) h
    simp only [C_m, δ, ↓reduceIte, Fin.isValue, zero_ne_one] at h'; field_simp [hKs_ne] at h'
    linarith
  · intro h; have h' := congr_arg (K_s * ·) h; rw [hKstar] at h'
    simp only [C_m, δ, ↓reduceIte] at h'; field_simp [hKs_ne] at h'; linarith
  · intro h; have h' := congr_arg (K_s * ·) h; rw [hKstar] at h'
    simp only [C_m, δ, ↓reduceIte, Fin.isValue, zero_ne_one] at h'; field_simp [hKs_ne] at h'
    linarith
/-- Total poroelastic stress tensor field. -/
noncomputable def poroelasticStress (C : Pt d → Tens4 d) (α : Pt d → Mat d)
    (u : Vec d) (p : Scal d) (x : Pt d) : Mat d :=
  fourthOrderContract (C x) (smallStrainTensor u x) - (p x) • α x
theorem poroelasticStress_def (C : Pt d → Tens4 d) (α u p) : poroelasticStress C α u p =
    fun x ↦ fourthOrderContract (C x) (smallStrainTensor u x) - (p x) • α x := by rfl
@[simp] theorem poroelasticStress_apply (C : Pt d → Tens4 d) (α u p x i j) :
    poroelasticStress C α u p x i j =
      fourthOrderContract (C x) (smallStrainTensor u x) i j - p x * α x i j := by
  simp [poroelasticStress]
end Constitutive

/-! ### Frequency-Domain Three-Field, Two-Field, and Block-Operator Formulations -/
section FrequencyDomain
variable {d : ℕ} (ω : ℝ) (ρ : Pt d → ℝ) (ρ_f : ℝ) (C : Pt d → Tens4 d) (α B : Pt d → Mat d)
  (M : Scal d) (f fDot : Vec d) (q : Scal d) (u w v : Vec d) (p pDot : Scal d) (U : Set (Pt d))

/-- Frequency-domain three-field $(\mathbf{u}, \mathbf{w}, p)$ dynamic Biot system on $U$. -/
def SatisfiesBiotThreeField : Prop := ∀ x ∈ U,
  (∀ i, spatialTensorDiv (poroelasticStress C α u p) x i +
    (ω : ℂ) ^ 2 * ((ρ x : ℂ) * u x i + (ρ_f : ℂ) * w x i) + f x i = 0) ∧
  (∀ i, iω ω * w x i + ∑ j, B x i j * (spatialGrad p x j - (ω : ℂ) ^ 2 * (ρ_f : ℂ) * u x j) = 0) ∧
  (iω ω * (p x / M x + matrixDoubleContract (α x) (smallStrainTensor u x) + spatialDiv w x) -
    q x = 0)
@[simp] theorem satisfiesBiotThreeField_iff : SatisfiesBiotThreeField ω ρ ρ_f C α B M f q u w p U ↔
    ∀ x ∈ U, (∀ i, spatialTensorDiv (poroelasticStress C α u p) x i +
        (ω : ℂ) ^ 2 * ((ρ x : ℂ) * u x i + (ρ_f : ℂ) * w x i) + f x i = 0) ∧
      (∀ i, iω ω * w x i +
        ∑ j, B x i j * (spatialGrad p x j - (ω : ℂ) ^ 2 * (ρ_f : ℂ) * u x j) = 0) ∧
      (iω ω * (p x / M x + matrixDoubleContract (α x) (smallStrainTensor u x) + spatialDiv w x) -
        q x = 0) := by rfl
/-- Eliminated relative fluid displacement from the dynamic Darcy law. -/
noncomputable def darcyRelativeDisp (x : Pt d) (i : Fin d) : ℂ :=
  (Complex.I / (ω : ℂ)) * ∑ j, B x i j * (spatialGrad p x j - (ω : ℂ) ^ 2 * (ρ_f : ℂ) * u x j)
theorem darcyRelativeDisp_def : darcyRelativeDisp ω ρ_f B u p = fun x i ↦ (Complex.I / (ω : ℂ)) *
    ∑ j, B x i j * (spatialGrad p x j - (ω : ℂ) ^ 2 * (ρ_f : ℂ) * u x j) := by rfl
@[simp] theorem darcyRelativeDisp_apply (x : Pt d) (i : Fin d) :
    darcyRelativeDisp ω ρ_f B u p x i = (Complex.I / (ω : ℂ)) *
      ∑ j, B x i j * (spatialGrad p x j - (ω : ℂ) ^ 2 * (ρ_f : ℂ) * u x j) := by rfl
/-- Effective mass density tensor field $\rho(x)\mathbf{I} - i\omega\rho_f^2\mathbf{B}(x)$. -/
def effectiveDensityTensor (x : Pt d) : Mat d :=
  (ρ x : ℂ) • (1 : Mat d) - (iω ω * (ρ_f : ℂ) ^ 2) • B x
theorem effectiveDensityTensor_def : effectiveDensityTensor ω ρ ρ_f B = fun x ↦
    (ρ x : ℂ) • (1 : Mat d) - (iω ω * (ρ_f : ℂ) ^ 2) • B x := by rfl
@[simp] theorem effectiveDensityTensor_apply (x : Pt d) (i j : Fin d) :
    effectiveDensityTensor ω ρ ρ_f B x i j =
      (if i = j then (ρ x : ℂ) else 0) - iω ω * (ρ_f : ℂ) ^ 2 * B x i j := by
  simp [effectiveDensityTensor, Matrix.one_apply]
/-- Two-field displacement–pressure $(\mathbf{u}, p)$ frequency-domain Biot–Allard system on $U$. -/
def SatisfiesDisplacementPressure : Prop := ∀ x ∈ U,
  (∀ i, (ω : ℂ) ^ 2 * (∑ j, effectiveDensityTensor ω ρ ρ_f B x i j * u x j) +
    spatialTensorDiv (fun y ↦ fourthOrderContract (C y) (smallStrainTensor u y)) x i +
    (-spatialTensorDiv (fun y ↦ (p y) • α y) x i +
      iω ω * (ρ_f : ℂ) * ∑ j, B x i j * spatialGrad p x j) + f x i = 0) ∧
  (iω ω * (p x / M x) - spatialDiv (fun y i ↦ ∑ j, B y i j * spatialGrad p y j) x +
    (iω ω * matrixDoubleContract (α x) (smallStrainTensor u x) +
      (ω : ℂ) ^ 2 * (ρ_f : ℂ) * spatialDiv (fun y i ↦ ∑ j, B y i j * u y j) x) - q x = 0)
@[simp] theorem satisfiesDisplacementPressure_iff :
    SatisfiesDisplacementPressure ω ρ ρ_f C α B M f q u p U ↔ ∀ x ∈ U,
      (∀ i, (ω : ℂ) ^ 2 * (∑ j, effectiveDensityTensor ω ρ ρ_f B x i j * u x j) +
        spatialTensorDiv (fun y ↦ fourthOrderContract (C y) (smallStrainTensor u y)) x i +
        (-spatialTensorDiv (fun y ↦ (p y) • α y) x i +
          iω ω * (ρ_f : ℂ) * ∑ j, B x i j * spatialGrad p x j) + f x i = 0) ∧
      (iω ω * (p x / M x) - spatialDiv (fun y i ↦ ∑ j, B y i j * spatialGrad p y j) x +
        (iω ω * matrixDoubleContract (α x) (smallStrainTensor u x) +
          (ω : ℂ) ^ 2 * (ρ_f : ℂ) * spatialDiv (fun y i ↦ ∑ j, B y i j * u y j) x) - q x = 0) :=
  by rfl
/-- Strong elastic–inertial block operator $\mathcal{A}_{11}(\omega)\mathbf{v}$. -/
noncomputable def strongBlockA11 (x : Pt d) (i : Fin d) : ℂ :=
  -(ω : ℂ) ^ 2 * (∑ j, effectiveDensityTensor ω ρ ρ_f B x i j * v x j) -
    spatialTensorDiv (fun y ↦ fourthOrderContract (C y) (smallStrainTensor v y)) x i
theorem strongBlockA11_def : strongBlockA11 ω ρ ρ_f C B v = fun x i ↦
    -(ω : ℂ) ^ 2 * (∑ j, effectiveDensityTensor ω ρ ρ_f B x i j * v x j) -
      spatialTensorDiv (fun y ↦ fourthOrderContract (C y) (smallStrainTensor v y)) x i := by rfl
@[simp] theorem strongBlockA11_apply (x : Pt d) (i : Fin d) : strongBlockA11 ω ρ ρ_f C B v x i =
    -(ω : ℂ) ^ 2 * (∑ j, effectiveDensityTensor ω ρ ρ_f B x i j * v x j) -
      spatialTensorDiv (fun y ↦ fourthOrderContract (C y) (smallStrainTensor v y)) x i := by rfl
/-- Strong pressure-to-momentum coupling operator $\mathcal{A}_{12}(\omega)\dot{p}$. -/
noncomputable def strongBlockA12 (x : Pt d) (i : Fin d) : ℂ :=
  spatialTensorDiv (fun y ↦ (pDot y) • α y) x i -
    iω ω * (ρ_f : ℂ) * ∑ j, B x i j * spatialGrad pDot x j
theorem strongBlockA12_def : strongBlockA12 ω ρ_f α B pDot = fun x i ↦
    spatialTensorDiv (fun y ↦ (pDot y) • α y) x i -
      iω ω * (ρ_f : ℂ) * ∑ j, B x i j * spatialGrad pDot x j := by rfl
@[simp] theorem strongBlockA12_apply (x : Pt d) (i : Fin d) : strongBlockA12 ω ρ_f α B pDot x i =
    spatialTensorDiv (fun y ↦ (pDot y) • α y) x i -
      iω ω * (ρ_f : ℂ) * ∑ j, B x i j * spatialGrad pDot x j := by rfl
/-- Strong velocity-to-mass coupling operator $\mathcal{A}_{21}(\omega)\mathbf{v}$. -/
noncomputable def strongBlockA21 (x : Pt d) : ℂ :=
  matrixDoubleContract (α x) (smallStrainTensor v x) -
    iω ω * (ρ_f : ℂ) * spatialDiv (fun y i ↦ ∑ j, B y i j * v y j) x
theorem strongBlockA21_def : strongBlockA21 ω ρ_f α B v = fun x ↦
    matrixDoubleContract (α x) (smallStrainTensor v x) -
      iω ω * (ρ_f : ℂ) * spatialDiv (fun y i ↦ ∑ j, B y i j * v y j) x := by rfl
@[simp] theorem strongBlockA21_apply (x : Pt d) : strongBlockA21 ω ρ_f α B v x =
    matrixDoubleContract (α x) (smallStrainTensor v x) -
      iω ω * (ρ_f : ℂ) * spatialDiv (fun y i ↦ ∑ j, B y i j * v y j) x := by rfl
/-- Strong storage–diffusion block operator $\mathcal{A}_{22}(\omega)\dot{p}$. -/
noncomputable def strongBlockA22 (x : Pt d) : ℂ :=
  pDot x / M x - (iω ω)⁻¹ * spatialDiv (fun y i ↦ ∑ j, B y i j * spatialGrad pDot y j) x
theorem strongBlockA22_def : strongBlockA22 ω B M pDot = fun x ↦
    pDot x / M x - (iω ω)⁻¹ * spatialDiv (fun y i ↦ ∑ j, B y i j * spatialGrad pDot y j) x := by rfl
@[simp] theorem strongBlockA22_apply (x : Pt d) : strongBlockA22 ω B M pDot x =
    pDot x / M x - (iω ω)⁻¹ * spatialDiv (fun y i ↦ ∑ j, B y i j * spatialGrad pDot y j) x := by rfl
/-- Two-field velocity–pressure-rate $(\mathbf{v}, \dot{p})$ frequency-domain system on $U$. -/
def SatisfiesVelocityPressureRate : Prop := ∀ x ∈ U,
  (∀ i, (ω : ℂ) ^ 2 * (∑ j, effectiveDensityTensor ω ρ ρ_f B x i j * v x j) +
    spatialTensorDiv (fun y ↦ fourthOrderContract (C y) (smallStrainTensor v y)) x i +
    (-spatialTensorDiv (fun y ↦ (pDot y) • α y) x i +
      iω ω * (ρ_f : ℂ) * ∑ j, B x i j * spatialGrad pDot x j) + fDot x i = 0) ∧
  (pDot x / M x - (iω ω)⁻¹ * spatialDiv (fun y i ↦ ∑ j, B y i j * spatialGrad pDot y j) x +
    (matrixDoubleContract (α x) (smallStrainTensor v x) -
      iω ω * (ρ_f : ℂ) * spatialDiv (fun y i ↦ ∑ j, B y i j * v y j) x) - q x = 0)
@[simp] theorem satisfiesVelocityPressureRate_iff :
    SatisfiesVelocityPressureRate ω ρ ρ_f C α B M fDot q v pDot U ↔ ∀ x ∈ U,
      (∀ i, (ω : ℂ) ^ 2 * (∑ j, effectiveDensityTensor ω ρ ρ_f B x i j * v x j) +
        spatialTensorDiv (fun y ↦ fourthOrderContract (C y) (smallStrainTensor v y)) x i +
        (-spatialTensorDiv (fun y ↦ (pDot y) • α y) x i +
          iω ω * (ρ_f : ℂ) * ∑ j, B x i j * spatialGrad pDot x j) + fDot x i = 0) ∧
      (pDot x / M x - (iω ω)⁻¹ * spatialDiv (fun y i ↦ ∑ j, B y i j * spatialGrad pDot y j) x +
        (matrixDoubleContract (α x) (smallStrainTensor v x) -
          iω ω * (ρ_f : ℂ) * spatialDiv (fun y i ↦ ∑ j, B y i j * v y j) x) - q x = 0) := by rfl
/-- Equivalence between `SatisfiesVelocityPressureRate` and the strong $2 \times 2$ block system. -/
theorem satisfiesVelocityPressureRate_iff_blockSystem :
    SatisfiesVelocityPressureRate ω ρ ρ_f C α B M fDot q v pDot U ↔ ∀ x ∈ U,
      (∀ i, strongBlockA11 ω ρ ρ_f C B v x i + strongBlockA12 ω ρ_f α B pDot x i = fDot x i) ∧
      (strongBlockA21 ω ρ_f α B v x + strongBlockA22 ω B M pDot x = q x) := by
  refine forall₂_congr fun x _ ↦ and_congr (forall_congr' fun i ↦ ?_) ?_
  · simp only [strongBlockA11_apply, strongBlockA12_apply]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  · simp only [strongBlockA21_apply, strongBlockA22_apply]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
end FrequencyDomain

section FrequencyEquivalences
variable {d : ℕ} {ω : ℝ} {ρ : Pt d → ℝ} {ρ_f : ℝ} {C : Pt d → Tens4 d} {α B : Pt d → Mat d}
  {M : Scal d}

/-- Pointwise equivalence between the dynamic Darcy law and `darcyRelativeDisp` ($\omega\neq 0$). -/
theorem darcyLaw_iff_eq_darcyRelativeDisp (hω : ω ≠ 0) (u w : Vec d) (p : Scal d) (x : Pt d) :
    (∀ i, iω ω * w x i +
        ∑ j, B x i j * (spatialGrad p x j - (ω : ℂ) ^ 2 * (ρ_f : ℂ) * u x j) = 0) ↔
      w x = darcyRelativeDisp ω ρ_f B u p x := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hiω : iω ω ≠ 0 := mul_ne_zero Complex.I_ne_zero hωc
  constructor
  · intro h; ext i; rw [darcyRelativeDisp_apply]; apply mul_left_cancel₀ hiω
    rw [eq_neg_of_add_eq_zero_left (h i)]; field_simp [hωc]; simp [Complex.I_sq]
  · intro hw i; rw [congr_fun hw i, darcyRelativeDisp_apply]; field_simp [hωc]; simp [Complex.I_sq]
/-- Exact equivalence between the three-field $(\mathbf{u}, \mathbf{w}, p)$ Biot system and the
two-field $(\mathbf{u}, p)$ Biot–Allard system on any open domain $U$ when $\omega \neq 0$. -/
theorem satisfiesBiotThreeField_iff_displacementPressure (hω : ω ≠ 0) {f u w : Vec d}
    {q p : Scal d} {U : Set (Pt d)} (hU : IsOpen U)
    (hCε : ∀ x ∈ U, ∀ i j,
      DifferentiableAt ℝ (fun y ↦ fourthOrderContract (C y) (smallStrainTensor u y) i j) x)
    (hpα : ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun y ↦ p y * α y i j) x)
    (hBp : ∀ x ∈ U, ∀ i, DifferentiableAt ℝ (fun y ↦ ∑ j, B y i j * spatialGrad p y j) x)
    (hBu : ∀ x ∈ U, ∀ i, DifferentiableAt ℝ (fun y ↦ ∑ j, B y i j * u y j) x) :
    SatisfiesBiotThreeField ω ρ ρ_f C α B M f q u w p U ↔
      (∀ x ∈ U, w x = darcyRelativeDisp ω ρ_f B u p x) ∧
        SatisfiesDisplacementPressure ω ρ ρ_f C α B M f q u p U := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hstress : ∀ x ∈ U, ∀ i, spatialTensorDiv (poroelasticStress C α u p) x i =
      spatialTensorDiv (fun y ↦ fourthOrderContract (C y) (smallStrainTensor u y)) x i -
        spatialTensorDiv (fun y ↦ (p y) • α y) x i := fun x hx i ↦ by
    simp only [spatialTensorDiv_apply, poroelasticStress_apply, Matrix.smul_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ spatialPartial_sub j (hCε x hx i j) (hpα x hx i j)
  have hBsplit : ∀ y i, ∑ j, B y i j * (spatialGrad p y j - (ω : ℂ) ^ 2 * (ρ_f : ℂ) * u y j) =
      (∑ j, B y i j * spatialGrad p y j) - ((ω : ℂ) ^ 2 * (ρ_f : ℂ)) * ∑ j, B y i j * u y j :=
    fun y i ↦ by simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
                 exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdarcy_div : ∀ x ∈ U, iω ω * spatialDiv (darcyRelativeDisp ω ρ_f B u p) x =
      -spatialDiv (fun y i ↦ ∑ j, B y i j * spatialGrad p y j) x +
        (ω : ℂ) ^ 2 * (ρ_f : ℂ) * spatialDiv (fun y i ↦ ∑ j, B y i j * u y j) x := fun x hx ↦ by
    have hrew : darcyRelativeDisp ω ρ_f B u p = fun y i ↦ (Complex.I / (ω : ℂ)) *
        ((∑ j, B y i j * spatialGrad p y j) - ((ω : ℂ) ^ 2 * (ρ_f : ℂ)) * ∑ j, B y i j * u y j) :=
      by ext y i; rw [darcyRelativeDisp_apply, hBsplit]
    rw [hrew, spatialDiv_const_mul]
    have hsub : spatialDiv (fun y i ↦ (∑ j, B y i j * spatialGrad p y j) -
          ((ω : ℂ) ^ 2 * (ρ_f : ℂ)) * ∑ j, B y i j * u y j) x =
        spatialDiv (fun y i ↦ ∑ j, B y i j * spatialGrad p y j) x -
          ((ω : ℂ) ^ 2 * (ρ_f : ℂ)) * spatialDiv (fun y i ↦ ∑ j, B y i j * u y j) x := by
      simp only [spatialDiv_apply]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [spatialPartial_sub i (hBp x hx i) ((hBu x hx i).const_mul _), spatialPartial_const_mul]
    rw [hsub]; field_simp [hωc]; simp only [Complex.I_sq]; ring
  have hrho_elim : ∀ x i, (ω : ℂ) ^ 2 *
        ((ρ x : ℂ) * u x i + (ρ_f : ℂ) * darcyRelativeDisp ω ρ_f B u p x i) =
      (ω : ℂ) ^ 2 * (∑ j, effectiveDensityTensor ω ρ ρ_f B x i j * u x j) +
        iω ω * (ρ_f : ℂ) * ∑ j, B x i j * spatialGrad p x j := fun x i ↦ by
    rw [darcyRelativeDisp_apply, hBsplit]
    have hrho : ∑ j, effectiveDensityTensor ω ρ ρ_f B x i j * u x j =
        (ρ x : ℂ) * u x i - iω ω * (ρ_f : ℂ) ^ 2 * ∑ j, B x i j * u x j := by
      simp only [effectiveDensityTensor_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; · simp [ite_mul]
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrho]; field_simp [hωc]; ring
  have hdiv_loc : ∀ (hw : ∀ x ∈ U, w x = darcyRelativeDisp ω ρ_f B u p x),
      ∀ x ∈ U, spatialDiv w x = spatialDiv (darcyRelativeDisp ω ρ_f B u p) x := fun hw x hx ↦ by
    simp only [spatialDiv_apply, spatialPartial_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hev : (fun y ↦ w y j) =ᶠ[nhds x] (fun y ↦ darcyRelativeDisp ω ρ_f B u p y j) := by
      filter_upwards [hU.mem_nhds hx] with y hy using congr_fun (hw y hy) j
    rw [hev.fderiv_eq]
  constructor
  · intro h3
    have hw : ∀ x ∈ U, w x = darcyRelativeDisp ω ρ_f B u p x := fun x hx ↦
      (darcyLaw_iff_eq_darcyRelativeDisp hω u w p x).mp (h3 x hx).2.1
    refine ⟨hw, fun x hx ↦ ⟨fun i ↦ ?_, ?_⟩⟩
    · have hs := (h3 x hx).1 i; rw [congr_fun (hw x hx) i] at hs
      linear_combination hs - hstress x hx i - hrho_elim x i
    · have hm := (h3 x hx).2.2; rw [hdiv_loc hw x hx] at hm; linear_combination hm - hdarcy_div x hx
  · rintro ⟨hw, h2⟩ x hx
    refine ⟨fun i ↦ ?_, (darcyLaw_iff_eq_darcyRelativeDisp hω u w p x).mpr (hw x hx), ?_⟩
    · rw [congr_fun (hw x hx) i]; linear_combination (h2 x hx).1 i + hstress x hx i + hrho_elim x i
    · rw [hdiv_loc hw x hx]; linear_combination (h2 x hx).2 + hdarcy_div x hx
private theorem spatialDiv_matMul_const_mul (c : ℂ) (g : Vec d) (x : Pt d) :
    spatialDiv (fun y i ↦ ∑ j, B y i j * (c * g y j)) x =
      c * spatialDiv (fun y i ↦ ∑ j, B y i j * g y j) x := by
  have h1 : (fun y i ↦ ∑ j, B y i j * (c * g y j)) = fun y i ↦ c * ∑ j, B y i j * g y j := by
    ext y i; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, spatialDiv_const_mul]
/-- Equivalence between `SatisfiesDisplacementPressure` and `SatisfiesVelocityPressureRate` under
$(i\omega)$ scaling for $\omega \neq 0$. -/
theorem satisfiesDisplacementPressure_iff_velocityPressureRate (hω : ω ≠ 0) (f u : Vec d)
    (q p : Scal d) (U : Set (Pt d)) : SatisfiesDisplacementPressure ω ρ ρ_f C α B M f q u p U ↔
      SatisfiesVelocityPressureRate ω ρ ρ_f C α B M (fun x i ↦ iω ω * f x i) q
        (fun x i ↦ iω ω * u x i) (fun x ↦ iω ω * p x) U := by
  have hiω : iω ω ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  refine forall₂_congr fun x _ ↦ and_congr (forall_congr' fun i ↦ ?_) ?_
  · have hα : (fun y ↦ (iω ω * p y) • α y) = fun y ↦ (iω ω) • ((p y) • α y) := by
      ext y k l; simp [mul_assoc]
    simp_rw [smallStrainTensor_const_mul, fourthOrderContract_smul, spatialTensorDiv_const_smul,
      hα, spatialTensorDiv_const_smul, spatialGrad_const_mul]
    have hs1 : ∑ j, effectiveDensityTensor ω ρ ρ_f B x i j * (iω ω * u x j) =
        iω ω * ∑ j, effectiveDensityTensor ω ρ ρ_f B x i j * u x j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hs2 : ∑ j, B x i j * (iω ω * spatialGrad p x j) =
        iω ω * ∑ j, B x i j * spatialGrad p x j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs1, hs2]; exact ⟨fun h ↦ by linear_combination (iω ω) * h,
      fun h ↦ mul_left_cancel₀ hiω (by rw [mul_zero]; linear_combination h)⟩
  · simp_rw [spatialGrad_const_mul]
    rw [spatialDiv_matMul_const_mul, spatialDiv_matMul_const_mul, smallStrainTensor_const_mul,
      matrixDoubleContract_smul_right, mul_div_assoc, inv_mul_cancel_left₀ hiω]
    have hiω2 : iω ω * (ρ_f : ℂ) * (iω ω * spatialDiv (fun y i ↦ ∑ j, B y i j * u y j) x) =
        -((ω : ℂ) ^ 2 * (ρ_f : ℂ) * spatialDiv (fun y i ↦ ∑ j, B y i j * u y j) x) := by
      rw [show iω ω * (ρ_f : ℂ) * (iω ω * spatialDiv (fun y i ↦ ∑ j, B y i j * u y j) x) =
        Complex.I ^ 2 * (ω : ℂ) ^ 2 * (ρ_f : ℂ) * spatialDiv (fun y i ↦ ∑ j, B y i j * u y j) x
        by ring]; simp [Complex.I_sq]
    rw [hiω2]; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
/-- Inverse equivalence expressing `SatisfiesVelocityPressureRate` via $(i\omega)^{-1}$ scaling. -/
theorem satisfiesVelocityPressureRate_iff_displacementPressure (hω : ω ≠ 0) (fDot v : Vec d)
    (q pDot : Scal d) (U : Set (Pt d)) :
    SatisfiesVelocityPressureRate ω ρ ρ_f C α B M fDot q v pDot U ↔
      SatisfiesDisplacementPressure ω ρ ρ_f C α B M (fun x i ↦ (iω ω)⁻¹ * fDot x i) q
        (fun x i ↦ (iω ω)⁻¹ * v x i) (fun x ↦ (iω ω)⁻¹ * pDot x) U := by
  have hiω : iω ω ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  rw [satisfiesDisplacementPressure_iff_velocityPressureRate hω]
  simp only [mul_inv_cancel_left₀ hiω]
end FrequencyEquivalences
end Papers.arxiv_2609_07388
