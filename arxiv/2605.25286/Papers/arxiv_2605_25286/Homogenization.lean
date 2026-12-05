module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aagashram Neelakandan, Karsten Albe,
   Bernhard Eidel, "Atomistic-Continuum Coupling by Homogenization", arXiv:2605.25286 (v1),
   https://arxiv.org/abs/2605.25286v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25286.VariationalForm
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Box

/-!
# Hill--Mandel Macro-Homogeneity and Cauchy--Piola Equivalence on Periodic RVE Boxes

Formalization of first-order computational homogenization, Hill--Mandel stress-power equivalence,
and volume-averaged Cauchy-to-Piola--Kirchhoff stress transfer on periodic representative volume
element (RVE) boxes from A. Neelakandan, K. Albe, and B. Eidel, *Atomistic-Continuum Coupling by
Homogenization* (`arXiv:2605.25286v1`), Section 1, Subsection 2.1, and Section 5 (Remark 3), under
standard Lean axioms:

1. **RVE box volume averaging, coordinate Jacobian, row-wise divergence, and periodic boundary
   conditions**: `rveBoxVolume`, `rveBoxAvg`, `rveBoxAvg_matrix_apply`, `jacobianMat`,
   `boxDivMat`, periodic fluctuation predicate `IsBoxPeriodic`, periodic normal traction balance
   `HasPeriodicBoxTraction`, and spatial Cauchy volume average `rveSpatialCauchyAvg`.
2. **Vanishing boundary virtual power, kinematic gradient averaging, and Hill--Mandel
   macro-homogeneity**: vanishing boundary traction-fluctuation virtual power
   (`boxBoundarySum_traction_power_eq_zero`), zero volume average of periodic fluctuation
   gradients (`rveBoxAvg_grad_periodic_eq_zero`), macroscopic deformation-gradient consistency
   (`rveBoxAvg_affine_add_periodic`), and Hill--Mandel macro-homogeneity under periodic boundary
   conditions (`hill_mandel_of_pbc`).
3. **Equivalence of spatial Cauchy and material Piola--Kirchhoff volume averages and 3D periodic
   witness**: equivalence of spatial Cauchy volume averaging and material PK1/PK2 volume averaging
   under periodic boundary conditions (`souzaNeto_feijoo_cauchy_pk1_pbc`), together with an
   explicit non-constant sinusoidal periodic 3D RVE witness on `[0, 1]³`
   (`sinusoidalFluctuation3D`, `exists_sinusoidal_pbc_rve_witness_unitCube3`).

## Main declarations

- `rveBoxVolume`, `rveBoxAvg`, `matrix_setIntegral_apply`, `rveBoxAvg_matrix_apply`,
  `jacobianMat`, `boxDivMat`, `IsBoxPeriodic`, `HasPeriodicBoxTraction`, `rveSpatialCauchyAvg`.
- `boxBoundarySum_traction_power_eq_zero`, `rveBoxAvg_grad_periodic_eq_zero`,
  `rveBoxAvg_affine_add_periodic`, `hill_mandel_of_pbc`, `souzaNeto_feijoo_cauchy_pk1_pbc`.
- `sinusoidalFluctuation3D`, `sinusoidalFluctuation3D_ne_zero`,
  `isBoxPeriodic_sinusoidalFluctuation3D`, `exists_sinusoidal_pbc_rve_witness_unitCube3`.

## Source correspondence

- `antrag_text.tex` (`arXiv:2605.25286v1`):
  - Section 1, `\label{equation:hill_mandel}` (lines 34--39): `hill_mandel_of_pbc`.
  - Subsection 2.1,
    `\label{eq:S-from-sigma}` (lines 147--169) and Section 5, Remark 3 (line 458), establishing
    the volume-averaging stress equivalence cited to E. A. de Souza Neto and G. R. Feijóo,
    *On the equivalence between spatial and material volume averaging of stress in large strain
    multi-scale solid constitutive models*, Mech. Mater. 40 (2008), 803--811 (Theorem 3.1):
    `rveBoxVolume`, `rveBoxAvg`, `IsBoxPeriodic`, `HasPeriodicBoxTraction`,
    `rveSpatialCauchyAvg`, `boxBoundarySum_traction_power_eq_zero`,
    `rveBoxAvg_grad_periodic_eq_zero`, `rveBoxAvg_affine_add_periodic`, `hill_mandel_of_pbc`,
    `souzaNeto_feijoo_cauchy_pk1_pbc`, `sinusoidalFluctuation3D`,
    `exists_sinusoidal_pbc_rve_witness_unitCube3`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_25286

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

/-- Elementwise extended seminormed additive monoid structure on matrices for Bochner
integrability on periodic RVE boxes. -/
@[instance_reducible]
local instance instMatrixESeminormedAddCommMonoid {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] : ESeminormedAddCommMonoid (Matrix m n α) :=
  @SeminormedAddCommGroup.toESeminormedAddCommMonoid (Matrix m n α) Matrix.seminormedAddCommGroup

/-- Continuity of the elementwise extended norm on matrices for Bochner integrability on periodic
RVE boxes. -/
@[instance_reducible]
local instance instMatrixContinuousENorm {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] : ContinuousENorm (Matrix m n α) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n α)
    Matrix.seminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n α)
      Matrix.seminormedAddCommGroup.toSeminormedAddGroup)

section PeriodicRVEHomogenization
section BoxDefinitions

/-- Reference volume `∏ i, (b i - a i)` of an axis-aligned RVE box `Set.Icc a b` in
`Fin (n + 1) → ℝ`. -/
def rveBoxVolume {n : ℕ} (a b : Fin (n + 1) → ℝ) : ℝ := ∏ i : Fin (n + 1), (b i - a i)

theorem rveBoxVolume_def {n : ℕ} (a b : Fin (n + 1) → ℝ) :
    rveBoxVolume a b = ∏ i : Fin (n + 1), (b i - a i) := by rfl

@[grind =] theorem rveBoxVolume_apply {n : ℕ} (a b : Fin (n + 1) → ℝ) :
    rveBoxVolume a b = ∏ i : Fin (n + 1), (b i - a i) := by rfl

@[simp, grind =] theorem rveBoxVolume_zero_one (n : ℕ) :
    rveBoxVolume (0 : Fin (n + 1) → ℝ) 1 = 1 := by simp [rveBoxVolume_def]

/-- When `a i < b i` in every coordinate, `0 < rveBoxVolume a b`. -/
theorem rveBoxVolume_pos {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i < b i) :
    0 < rveBoxVolume a b := Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)

/-- When `a ≤ b`, `(volume (Set.Icc a b)).toReal` equals `rveBoxVolume a b`. -/
theorem volume_Icc_toReal_eq_rveBoxVolume {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b) :
    (volume (Set.Icc a b)).toReal = rveBoxVolume a b := Real.volume_Icc_pi_toReal hab

/-- Material volume average `(rveBoxVolume a b)⁻¹ • ∫ x in Set.Icc a b, f x` over
`Set.Icc a b`. -/
def rveBoxAvg {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : Fin (n + 1) → ℝ) (f : (Fin (n + 1) → ℝ) → E) : E :=
  (rveBoxVolume a b)⁻¹ • ∫ x in Set.Icc a b, f x

theorem rveBoxAvg_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : Fin (n + 1) → ℝ) (f : (Fin (n + 1) → ℝ) → E) :
    rveBoxAvg a b f = (rveBoxVolume a b)⁻¹ • ∫ x in Set.Icc a b, f x := by rfl

@[grind =] theorem rveBoxAvg_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : Fin (n + 1) → ℝ) (f : (Fin (n + 1) → ℝ) → E) :
    rveBoxAvg a b f = (rveBoxVolume a b)⁻¹ • ∫ x in Set.Icc a b, f x := by rfl

/-- On a non-degenerate box `∀ i, a i < b i`, the volume average of a constant `c` is `c`. -/
theorem rveBoxAvg_const {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i < b i) (c : E) :
    rveBoxAvg a b (fun _ ↦ c) = c := by
  have hpos := rveBoxVolume_pos hab
  rw [rveBoxAvg_def, setIntegral_const, Measure.real_def,
    volume_Icc_toReal_eq_rveBoxVolume fun i ↦ (hab i).le, smul_smul, inv_mul_cancel₀ hpos.ne',
    one_smul]

theorem rveBoxAvg_add {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Fin (n + 1) → ℝ} {f g : (Fin (n + 1) → ℝ) → E}
    (hf : IntegrableOn f (Set.Icc a b)) (hg : IntegrableOn g (Set.Icc a b)) :
    rveBoxAvg a b (fun x ↦ f x + g x) = rveBoxAvg a b f + rveBoxAvg a b g := by
  rw [rveBoxAvg_def, rveBoxAvg_def, rveBoxAvg_def, integral_add hf hg, smul_add]

theorem rveBoxAvg_congr_openBox {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Fin (n + 1) → ℝ} {f g : (Fin (n + 1) → ℝ) → E}
    (hfg : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), f x = g x) :
    rveBoxAvg a b f = rveBoxAvg a b g := by
  rw [rveBoxAvg_def, rveBoxAvg_def]; congr 1
  rw [MeasureTheory.volume_pi, ← setIntegral_congr_set Measure.univ_pi_Ioo_ae_eq_Icc,
    ← setIntegral_congr_set Measure.univ_pi_Ioo_ae_eq_Icc]
  exact setIntegral_congr_fun (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet hfg

private def matEntryCLM (m k : Type*) (i : m) (j : k) : Matrix m k ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

/-- Entrywise evaluation of Bochner matrix integrals:
`(∫ x in s, M x) i j = ∫ x in s, M x i j`. -/
theorem matrix_setIntegral_apply {m k : Type*} [Fintype m] [Fintype k]
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {M : X → Matrix m k ℝ} {s : Set X} (hM : IntegrableOn M s μ) (i : m) (j : k) :
    (∫ x in s, M x ∂μ) i j = ∫ x in s, M x i j ∂μ :=
  ((matEntryCLM m k i j).integral_comp_comm hM).symm

/-- Entrywise evaluation of `rveBoxAvg` for integrable matrix-valued fields. -/
theorem rveBoxAvg_matrix_apply {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    (a b : Fin (n + 1) → ℝ) {M : (Fin (n + 1) → ℝ) → Matrix m k ℝ}
    (hM : IntegrableOn M (Set.Icc a b)) (i : m) (j : k) :
    rveBoxAvg a b M i j = rveBoxAvg a b (fun x ↦ M x i j) := by
  simp only [rveBoxAvg_def, Matrix.smul_apply, smul_eq_mul, matrix_setIntegral_apply hM]

/-- Coordinate Jacobian matrix `(∂v_i / ∂x_j)(x) = fderiv ℝ v x (Pi.single j 1) i` on `Fin d → ℝ`.
-/
def jacobianMat {d : ℕ} (v : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ fderiv ℝ v x (Pi.single j 1) i

theorem jacobianMat_def {d : ℕ} (v : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    jacobianMat v x = Matrix.of fun i j ↦ fderiv ℝ v x (Pi.single j 1) i := by rfl

@[simp, grind =] theorem jacobianMat_apply {d : ℕ} (v : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) (i j : Fin d) : jacobianMat v x i j = fderiv ℝ v x (Pi.single j 1) i := by rfl

@[simp, grind =] theorem jacobianMat_mulVec {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) : jacobianMat (fun y ↦ F.mulVec y) x = F := by
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := (Matrix.mulVecLin F).toContinuousLinearMap
  have hfd : HasFDerivAt (fun y : Fin d → ℝ ↦ F.mulVec y) L x := L.hasFDerivAt
  ext i j; simp [jacobianMat_apply, hfd.fderiv, L]

/-- Jacobian matrix of `y ↦ F.mulVec y + w y` at `x` where `w` is differentiable. -/
theorem jacobianMat_mulVec_add {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    {w : (Fin d → ℝ) → (Fin d → ℝ)} {x : Fin d → ℝ} (hw : DifferentiableAt ℝ w x) :
    jacobianMat (fun y ↦ F.mulVec y + w y) x = F + jacobianMat w x := by
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := (Matrix.mulVecLin F).toContinuousLinearMap
  have hfd : HasFDerivAt (fun y : Fin d → ℝ ↦ F.mulVec y + w y) (L + fderiv ℝ w x) x :=
    L.hasFDerivAt.add hw.hasFDerivAt
  ext i j; simp [jacobianMat_apply, hfd.fderiv, L]

/-- Row-wise divergence `(boxDivMat P x) i = ∑ j, ∂_{x_j} P_{ij}(x)` on `Fin d → ℝ`. -/
def boxDivMat {d : ℕ} (P : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ P y i j) x (Pi.single j 1)

theorem boxDivMat_def {d : ℕ} (P : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    boxDivMat P x = fun i ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ P y i j) x (Pi.single j 1) := by rfl

@[simp, grind =] theorem boxDivMat_apply {d : ℕ} (P : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) (i : Fin d) :
    boxDivMat P x i = ∑ j : Fin d, fderiv ℝ (fun y ↦ P y i j) x (Pi.single j 1) := by rfl

/-- Periodic boundary condition predicate on an RVE box `Set.Icc a b`. -/
def IsBoxPeriodic {n : ℕ} {α : Type*} (a b : Fin (n + 1) → ℝ)
    (g : (Fin (n + 1) → ℝ) → α) : Prop :=
  ∀ i : Fin (n + 1), ∀ y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    g (i.insertNth (b i) y) = g (i.insertNth (a i) y)

theorem isBoxPeriodic_def {n : ℕ} {α : Type*} (a b : Fin (n + 1) → ℝ)
    (g : (Fin (n + 1) → ℝ) → α) :
    IsBoxPeriodic a b g = ∀ i : Fin (n + 1), ∀ y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      g (i.insertNth (b i) y) = g (i.insertNth (a i) y) := by rfl

@[simp, grind =] theorem isBoxPeriodic_iff {n : ℕ} {α : Type*} {a b : Fin (n + 1) → ℝ}
    {g : (Fin (n + 1) → ℝ) → α} :
    IsBoxPeriodic a b g ↔ ∀ i : Fin (n + 1), ∀ y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      g (i.insertNth (b i) y) = g (i.insertNth (a i) y) := by rfl

/-- Constant fields satisfy periodic boundary conditions on any box `Set.Icc a b`. -/
theorem isBoxPeriodic_const {n : ℕ} {α : Type*} (a b : Fin (n + 1) → ℝ) (c : α) :
    IsBoxPeriodic a b (fun _ ↦ c) := fun _ _ _ ↦ rfl

theorem IsBoxPeriodic.comp {n : ℕ} {α β : Type*} {a b : Fin (n + 1) → ℝ}
    {g : (Fin (n + 1) → ℝ) → α} (hg : IsBoxPeriodic a b g) (h : α → β) :
    IsBoxPeriodic a b (h ∘ g) := fun i y hy ↦ congrArg h (hg i y hy)

/-- Periodic normal traction balance on opposite faces of `Set.Icc a b` (outward tractions
`P · (±e_j)` are anti-periodic). -/
def HasPeriodicBoxTraction {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (P : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  ∀ j : Fin (n + 1), ∀ y ∈ Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
    (P (j.insertNth (b j) y)).mulVec (Pi.single j 1) =
      (P (j.insertNth (a j) y)).mulVec (Pi.single j 1)

theorem hasPeriodicBoxTraction_def {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (P : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    HasPeriodicBoxTraction a b P =
      ∀ j : Fin (n + 1), ∀ y ∈ Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
        (P (j.insertNth (b j) y)).mulVec (Pi.single j 1) =
          (P (j.insertNth (a j) y)).mulVec (Pi.single j 1) := by rfl

@[simp, grind =] theorem hasPeriodicBoxTraction_iff {n : ℕ} {a b : Fin (n + 1) → ℝ}
    {P : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} :
    HasPeriodicBoxTraction a b P ↔
      ∀ j : Fin (n + 1), ∀ y ∈ Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
        (P (j.insertNth (b j) y)).mulVec (Pi.single j 1) =
          (P (j.insertNth (a j) y)).mulVec (Pi.single j 1) := by rfl

/-- Box periodicity of `P` implies periodic normal tractions. -/
theorem IsBoxPeriodic.hasPeriodicBoxTraction {n : ℕ} {a b : Fin (n + 1) → ℝ}
    {P : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hP : IsBoxPeriodic a b P) : HasPeriodicBoxTraction a b P := fun j y hy ↦ by rw [hP j y hy]

/-- Spatial-volume-averaged Cauchy stress `(det F * V₀)⁻¹ • ∫_{ℬ₀} det(∇φ_ε) σ_ε dV₀`. -/
def rveSpatialCauchyAvg {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (φ_ε : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ))
    (σ_ε : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (F.det * rveBoxVolume a b)⁻¹ • ∫ x in Set.Icc a b, (jacobianMat φ_ε x).det • σ_ε x

theorem rveSpatialCauchyAvg_def {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (φ_ε : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ))
    (σ_ε : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    rveSpatialCauchyAvg a b F φ_ε σ_ε =
      (F.det * rveBoxVolume a b)⁻¹ • ∫ x in Set.Icc a b, (jacobianMat φ_ε x).det • σ_ε x := by rfl

@[grind =] theorem rveSpatialCauchyAvg_apply {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (φ_ε : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ))
    (σ_ε : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin (n + 1)) :
    rveSpatialCauchyAvg a b F φ_ε σ_ε i j =
      (F.det * rveBoxVolume a b)⁻¹ *
        (∫ x in Set.Icc a b, (jacobianMat φ_ε x).det • σ_ε x) i j := by rfl
end BoxDefinitions

section HomogenizationTheorems
variable {n : ℕ}

/-- Under periodic normal tractions and periodic fluctuation `w`, the boundary virtual power flux
`TauCeti.boxBoundarySum` of `j ↦ (x ↦ ∑ i, P_ε x i j * w x i)` over `Set.Icc a b` vanishes. -/
theorem boxBoundarySum_traction_power_eq_zero {a b : Fin (n + 1) → ℝ}
    {P_ε : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {w : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hP_trac : HasPeriodicBoxTraction a b P_ε) (hw_per : IsBoxPeriodic a b w) :
    TauCeti.boxBoundarySum a b (fun j x ↦ ∑ i : Fin (n + 1), P_ε x i j * w x i) = 0 := by
  rw [TauCeti.boxBoundarySum_def]
  refine Finset.sum_eq_zero fun j _ ↦ sub_eq_zero.mpr <|
    setIntegral_congr_fun measurableSet_Icc fun y hy ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hPi : P_ε (j.insertNth (b j) y) i j = P_ε (j.insertNth (a j) y) i j := by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (hP_trac j y hy) i
  rw [hPi, hw_per j y hy]

/-- Kinematic gradient averaging under periodic boundary conditions: every partial derivative
integral vanishes and `rveBoxAvg a b (jacobianMat w) = 0`. -/
theorem rveBoxAvg_grad_periodic_eq_zero {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    {w : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} (hw_cont : ContinuousOn w (Set.Icc a b))
    (hw_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ w x)
    (hw_int : IntegrableOn (jacobianMat w) (Set.Icc a b)) (hw_per : IsBoxPeriodic a b w) :
    (∀ i j : Fin (n + 1), ∫ x in Set.Icc a b, fderiv ℝ w x (Pi.single j 1) i = 0) ∧
      (∫ x in Set.Icc a b, jacobianMat w x) = 0 ∧
      rveBoxAvg a b (jacobianMat w) = 0 := by
  have hentry : ∀ i j : Fin (n + 1), ∫ x in Set.Icc a b, fderiv ℝ w x (Pi.single j 1) i = 0 := by
    intro i j
    let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun k x ↦ if k = j then w x i else 0
    let f' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
      fun k x ↦ if k = j then (ContinuousLinearMap.proj i).comp (fderiv ℝ w x) else 0
    have hc : ∀ k, ContinuousOn (f k) (Set.Icc a b) := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj
        exact ((continuous_apply i).comp_continuousOn hw_cont).congr fun x _ ↦ by simp [f]
      · simpa [f, hkj] using continuousOn_const
    have hd : ∀ x ∈ (Set.pi Set.univ fun k ↦ Set.Ioo (a k) (b k)) \ ∅,
        ∀ k, HasFDerivAt (f k) (f' k x) x := fun x hx k ↦ by
      by_cases hkj : k = j
      · subst hkj
        have hcomp : HasFDerivAt (fun y ↦ w y i)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).comp
              (fderiv ℝ w x)) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).hasFDerivAt.comp
            x (hw_diff x hx.1).hasFDerivAt
        simpa [f, f'] using hcomp
      · simpa [f, f', hkj] using hasFDerivAt_const (0 : ℝ) x
    have hsum_eq : (fun x ↦ ∑ k : Fin (n + 1), f' k x (Pi.single k 1)) =
        fun x ↦ jacobianMat w x i j := funext fun x ↦ by
      simp only [f']; rw [Finset.sum_eq_single j]
      · simp [jacobianMat_apply]
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hi : IntegrableOn (fun x ↦ ∑ k : Fin (n + 1), f' k x (Pi.single k 1)) (Set.Icc a b) := by
      rw [hsum_eq]; exact (matEntryCLM (Fin (n + 1)) (Fin (n + 1)) i j).integrable_comp hw_int
    have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hab f f'
      ∅ countable_empty hc hd hi
    rw [hsum_eq] at hdiv; simp only [jacobianMat_apply] at hdiv; rw [hdiv]
    refine Finset.sum_eq_zero fun k _ ↦ sub_eq_zero.mpr <|
      setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp [f, hw_per k y hy]
    · simp [f, hkj]
  have hint_zero : (∫ x in Set.Icc a b, jacobianMat w x) = 0 := by
    ext i j; rw [matrix_setIntegral_apply hw_int]; simpa [jacobianMat_apply] using hentry i j
  exact ⟨hentry, hint_zero, by rw [rveBoxAvg_def, hint_zero, smul_zero]⟩

/-- Kinematic volume averaging of `φ_ε(x) = F.mulVec x + w x` on `∀ i, a i < b i`:
`rveBoxAvg a b (jacobianMat φ_ε) = F`. -/
theorem rveBoxAvg_affine_add_periodic {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i < b i)
    (F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) {w : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hw_cont : ContinuousOn w (Set.Icc a b))
    (hw_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ w x)
    (hw_int : IntegrableOn (jacobianMat w) (Set.Icc a b)) (hw_per : IsBoxPeriodic a b w) :
    rveBoxAvg a b (jacobianMat (fun x ↦ F.mulVec x + w x)) = F := by
  have hcongr := rveBoxAvg_congr_openBox (a := a) (b := b)
    fun x hx ↦ jacobianMat_mulVec_add F (hw_diff x hx)
  have hint_const : IntegrableOn (fun _ : Fin (n + 1) → ℝ ↦ F) (Set.Icc a b) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  rw [hcongr, rveBoxAvg_add hint_const hw_int, rveBoxAvg_const hab F,
    (rveBoxAvg_grad_periodic_eq_zero (fun i ↦ (hab i).le) hw_cont hw_diff hw_int hw_per).2.2,
    add_zero]

private theorem setIntegral_tensorColon_grad_periodic_eq_zero {a b : Fin (n + 1) → ℝ}
    (hab : a ≤ b) {P_ε : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {w : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} (hP_cont : ContinuousOn P_ε (Set.Icc a b))
    (hP_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ P_ε x)
    (hP_div : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), boxDivMat P_ε x = 0)
    (hP_trac : HasPeriodicBoxTraction a b P_ε) (hw_cont : ContinuousOn w (Set.Icc a b))
    (hw_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ w x)
    (hw_int : IntegrableOn (jacobianMat w) (Set.Icc a b)) (hw_per : IsBoxPeriodic a b w) :
    IntegrableOn (fun x ↦ tensorColon (P_ε x) (jacobianMat w x)) (Set.Icc a b) ∧
      (∫ x in Set.Icc a b, tensorColon (P_ε x) (jacobianMat w x)) = 0 := by
  let U : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)
  have hU_meas : MeasurableSet U := (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet
  let q : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun j x ↦ ∑ i : Fin (n + 1), P_ε x i j * w x i
  let q' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun j x ↦
    ∑ i : Fin (n + 1), (P_ε x i j • ((ContinuousLinearMap.proj i).comp (fderiv ℝ w x)) +
      w x i • fderiv ℝ (fun y ↦ P_ε y i j) x)
  have hq_cont : ∀ j, ContinuousOn (q j) (Set.Icc a b) := fun j ↦
    continuousOn_finsetSum _ fun i _ ↦
      ((continuous_apply j).comp_continuousOn
          ((continuous_apply i).comp_continuousOn hP_cont)).mul
        ((continuous_apply i).comp_continuousOn hw_cont)
  have hq_diff : ∀ x ∈ U \ ∅, ∀ j, HasFDerivAt (q j) (q' j x) x := fun x hx j ↦ by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hPij := ((matEntryCLM (Fin (n + 1)) (Fin (n + 1)) i j).differentiableAt.comp x
      (hP_diff x hx.1)).hasFDerivAt
    have hw_i := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
      i).hasFDerivAt.comp x (hw_diff x hx.1).hasFDerivAt
    exact hPij.mul hw_i
  have hdiv_U : ∀ x ∈ U,
      (∑ j : Fin (n + 1), q' j x (Pi.single j 1)) = tensorColon (P_ε x) (jacobianMat w x) := by
    intro x hx
    simp only [q', sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have hdiv0 : ∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
        w x i * fderiv ℝ (fun y ↦ P_ε y i j) x (Pi.single j 1) = 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.mul_sum]
      have hi0 : boxDivMat P_ε x i = 0 := congrFun (hP_div x hx) i
      rw [boxDivMat_apply] at hi0; rw [hi0, mul_zero]
    rw [hdiv0, add_zero, tensorColon_apply]; simp [jacobianMat_apply]
  have hint_colon :
      IntegrableOn (fun x ↦ tensorColon (P_ε x) (jacobianMat w x)) (Set.Icc a b) := by
    simp only [tensorColon_apply]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    have hPij_cont : ContinuousOn (fun x ↦ P_ε x i j) (Set.Icc a b) :=
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hP_cont)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hPij_cont
    exact ((matEntryCLM (Fin (n + 1)) (Fin (n + 1)) i j).integrable_comp hw_int).bdd_mul
      (hPij_cont.aestronglyMeasurable measurableSet_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ hC x hx)
  have hae_U : (fun x ↦ ∑ j : Fin (n + 1), q' j x (Pi.single j 1)) =ᵐ[
      volume.restrict (Set.Icc a b)] fun x ↦ tensorColon (P_ε x) (jacobianMat w x) := by
    rw [MeasureTheory.volume_pi, ← Measure.restrict_congr_set Measure.univ_pi_Ioo_ae_eq_Icc]
    exact (ae_restrict_mem hU_meas).mono fun x hx ↦ hdiv_U x hx
  have hgg := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hab q q'
    ∅ countable_empty hq_cont hq_diff (hint_colon.congr_fun_ae hae_U.symm)
  have hbdy := boxBoundarySum_traction_power_eq_zero hP_trac hw_per
  rw [TauCeti.boxBoundarySum_def] at hbdy
  exact ⟨hint_colon, (integral_congr_ae hae_U).symm.trans (hgg.trans hbdy)⟩

/-- Hill--Mandel macro-homogeneity theorem under periodic boundary conditions: on a non-degenerate
RVE box `Set.Icc a b`, if `P_ε` is divergence-free with periodic normal tractions, then for
`v_ε(x) = Fdot.mulVec x + w x` with periodic `w`,
`⟨P_ε : ∇v_ε⟩₀ = ⟨P_ε⟩₀ : Fdot = ⟨P_ε⟩₀ : ⟨∇v_ε⟩₀`. -/
theorem hill_mandel_of_pbc {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i < b i)
    {P_ε : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (Fdot : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) {w : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hP_cont : ContinuousOn P_ε (Set.Icc a b))
    (hP_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ P_ε x)
    (hP_div : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), boxDivMat P_ε x = 0)
    (hP_trac : HasPeriodicBoxTraction a b P_ε) (hw_cont : ContinuousOn w (Set.Icc a b))
    (hw_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ w x)
    (hw_int : IntegrableOn (jacobianMat w) (Set.Icc a b)) (hw_per : IsBoxPeriodic a b w) :
    let v_ε := fun x ↦ Fdot.mulVec x + w x
    rveBoxAvg a b (fun x ↦ tensorColon (P_ε x) (jacobianMat v_ε x)) =
        tensorColon (rveBoxAvg a b P_ε) Fdot ∧
      rveBoxAvg a b (fun x ↦ tensorColon (P_ε x) (jacobianMat v_ε x)) =
        tensorColon (rveBoxAvg a b P_ε) (rveBoxAvg a b (jacobianMat v_ε)) := by
  dsimp only
  let v_ε := fun x ↦ Fdot.mulVec x + w x
  obtain ⟨hint_fluc, hzero_fluc⟩ := setIntegral_tensorColon_grad_periodic_eq_zero
    (fun i ↦ (hab i).le) hP_cont hP_diff hP_div hP_trac hw_cont hw_diff hw_int hw_per
  have hcongr : rveBoxAvg a b (fun x ↦ tensorColon (P_ε x) (jacobianMat v_ε x)) =
      rveBoxAvg a b (fun x ↦ tensorColon (P_ε x) Fdot + tensorColon (P_ε x) (jacobianMat w x)) :=
    rveBoxAvg_congr_openBox fun x hx ↦ by
      rw [jacobianMat_mulVec_add Fdot (hw_diff x hx), tensorColon_add_right]
  have hint_P : IntegrableOn P_ε (Set.Icc a b) := hP_cont.integrableOn_compact isCompact_Icc
  have hcont_m : ContinuousOn (fun x ↦ tensorColon (P_ε x) Fdot) (Set.Icc a b) := by
    simp only [tensorColon_apply]
    exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      (((continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hP_cont)).mul continuousOn_const)
  have hint_macro : IntegrableOn (fun x ↦ tensorColon (P_ε x) Fdot) (Set.Icc a b) :=
    hcont_m.integrableOn_compact isCompact_Icc
  have havg_fluc : rveBoxAvg a b (fun x ↦ tensorColon (P_ε x) (jacobianMat w x)) = 0 := by
    rw [rveBoxAvg_def, hzero_fluc, smul_zero]
  have havg_macro : rveBoxAvg a b (fun x ↦ tensorColon (P_ε x) Fdot) =
      tensorColon (rveBoxAvg a b P_ε) Fdot := by
    rw [rveBoxAvg_def, tensorColon_apply]
    simp only [rveBoxAvg_matrix_apply _ _ hint_P, rveBoxAvg_def, smul_eq_mul]
    have hint_ij : ∀ i j, IntegrableOn (fun x ↦ P_ε x i j * Fdot i j) (Set.Icc a b) := fun i j ↦
      (((continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hP_cont)).mul
        continuousOn_const).integrableOn_compact isCompact_Icc
    have hsum1 : (∫ x in Set.Icc a b, tensorColon (P_ε x) Fdot) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (∫ x in Set.Icc a b, P_ε x i j) * Fdot i j := by
      simp only [tensorColon_apply]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
      exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const (Fdot i j) _
    rw [hsum1, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(matrix_setIntegral_apply hint_P i j).symm]
    change (rveBoxVolume a b)⁻¹ * ((∫ x in Set.Icc a b, P_ε x) i j * Fdot i j) =
      (rveBoxVolume a b)⁻¹ * (∫ x in Set.Icc a b, P_ε x) i j * Fdot i j
    ring
  have hmain : rveBoxAvg a b (fun x ↦ tensorColon (P_ε x) (jacobianMat v_ε x)) =
      tensorColon (rveBoxAvg a b P_ε) Fdot := by
    rw [hcongr, rveBoxAvg_add hint_macro hint_fluc, havg_macro, havg_fluc, add_zero]
  exact ⟨hmain,
    by rw [hmain, rveBoxAvg_affine_add_periodic hab Fdot hw_cont hw_diff hw_int hw_per]⟩

/-- Equivalence of spatial Cauchy volume averaging and material Piola--Kirchhoff volume averaging
under periodic boundary conditions on a non-degenerate RVE box `Set.Icc a b` with `0 < det F`:
1) `∫_{Icc a b} det(∇φ_ε) σ_ε = (∫_{Icc a b} P_ε) * Fᵀ`;
2) `σ_macro = (det F)⁻¹ • (P_macro * Fᵀ)`; and
3) `F⁻¹ * P_macro = det F • (F⁻¹ * σ_macro * (F⁻¹)ᵀ)`. -/
theorem souzaNeto_feijoo_cauchy_pk1_pbc {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i < b i)
    {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hF : 0 < F.det)
    {P_ε σ_ε : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {u_tilde : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} (hP_cont : ContinuousOn P_ε (Set.Icc a b))
    (hP_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ P_ε x)
    (hP_div : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), boxDivMat P_ε x = 0)
    (hP_trac : HasPeriodicBoxTraction a b P_ε) (hu_cont : ContinuousOn u_tilde (Set.Icc a b))
    (hu_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ u_tilde x)
    (hu_int : IntegrableOn (jacobianMat u_tilde) (Set.Icc a b))
    (hu_per : IsBoxPeriodic a b u_tilde)
    (hpiola : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      (jacobianMat (fun y ↦ F.mulVec y + u_tilde y) x).det • σ_ε x =
        P_ε x * (jacobianMat (fun y ↦ F.mulVec y + u_tilde y) x)ᵀ) :
    let φ_ε := fun y ↦ F.mulVec y + u_tilde y
    let P_macro := rveBoxAvg a b P_ε
    let σ_macro := rveSpatialCauchyAvg a b F φ_ε σ_ε
    (∫ x in Set.Icc a b, (jacobianMat φ_ε x).det • σ_ε x) =
        (∫ x in Set.Icc a b, P_ε x) * Fᵀ ∧
      σ_macro = F.det⁻¹ • (P_macro * Fᵀ) ∧
      F⁻¹ * P_macro = F.det • (F⁻¹ * σ_macro * (F⁻¹)ᵀ) := by
  dsimp only
  let φ_ε := fun y ↦ F.mulVec y + u_tilde y
  let U : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)
  have hU_meas : MeasurableSet U := (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet
  have hfluc_entry : ∀ i k : Fin (n + 1),
      IntegrableOn (fun x ↦ (P_ε x * (jacobianMat u_tilde x)ᵀ) i k) (Set.Icc a b) ∧
        (∫ x in Set.Icc a b, (P_ε x * (jacobianMat u_tilde x)ᵀ) i k) = 0 := fun i k ↦ by
    let w_ik : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x ↦ Pi.single i (u_tilde x k)
    let singleCLM := ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ ℝ) i
    let projK := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) k
    have hw_eq : w_ik = fun x ↦ singleCLM (projK (u_tilde x)) := by
      ext x m; simp [w_ik, singleCLM, projK, Pi.single_apply]
    have hwk_cont : ContinuousOn w_ik (Set.Icc a b) :=
      hw_eq ▸ singleCLM.continuous.comp_continuousOn (projK.continuous.comp_continuousOn hu_cont)
    have hwk_diff : ∀ x ∈ U, DifferentiableAt ℝ w_ik x := fun x hx ↦
      hw_eq ▸ (singleCLM.comp projK).differentiableAt.comp x (hu_diff x hx)
    have hjac_wk : ∀ x ∈ U, ∀ a' l : Fin (n + 1),
        jacobianMat w_ik x a' l = if a' = i then jacobianMat u_tilde x k l else 0 := by
      intro x hx a' l
      have hfd : HasFDerivAt w_ik ((singleCLM.comp projK).comp (fderiv ℝ u_tilde x)) x :=
        hw_eq ▸ (singleCLM.comp projK).hasFDerivAt.comp x (hu_diff x hx).hasFDerivAt
      simp [jacobianMat_apply, hfd.fderiv, singleCLM, projK, Pi.single_apply, eq_comm]
    have hwk_int : IntegrableOn (jacobianMat w_ik) (Set.Icc a b) :=
      Integrable.of_eval fun a' ↦ Integrable.of_eval fun l ↦ by
        have hae : (fun x ↦ jacobianMat w_ik x a' l) =ᵐ[volume.restrict (Set.Icc a b)]
            fun x ↦ if a' = i then jacobianMat u_tilde x k l else 0 := by
          rw [MeasureTheory.volume_pi, ← Measure.restrict_congr_set Measure.univ_pi_Ioo_ae_eq_Icc]
          exact (ae_restrict_mem hU_meas).mono fun x hx ↦ hjac_wk x hx a' l
        refine Integrable.congr ?_ hae.symm
        by_cases ha' : a' = i
        · simp only [ha', ↓reduceIte]
          exact (matEntryCLM (Fin (n + 1)) (Fin (n + 1)) k l).integrable_comp hu_int
        · simp [ha']
    have hwk_per : IsBoxPeriodic a b w_ik := fun m y hy ↦ by simp [w_ik, hu_per m y hy]
    obtain ⟨hint_c, hzero_c⟩ := setIntegral_tensorColon_grad_periodic_eq_zero
      (fun m ↦ (hab m).le) hP_cont hP_diff hP_div hP_trac hwk_cont hwk_diff hwk_int hwk_per
    have hae_colon : (fun x ↦ tensorColon (P_ε x) (jacobianMat w_ik x)) =ᵐ[
        volume.restrict (Set.Icc a b)] fun x ↦ (P_ε x * (jacobianMat u_tilde x)ᵀ) i k := by
      rw [MeasureTheory.volume_pi, ← Measure.restrict_congr_set Measure.univ_pi_Ioo_ae_eq_Icc]
      refine (ae_restrict_mem hU_meas).mono fun x hx ↦ ?_
      simp only [tensorColon_apply, hjac_wk x hx, mul_ite, mul_zero, Matrix.mul_apply,
        Matrix.transpose_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro a' _ ha'; simp [ha']
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    exact ⟨hint_c.congr_fun_ae hae_colon, (integral_congr_ae hae_colon.symm).trans hzero_c⟩
  have hint_fluc_mat : IntegrableOn (fun x ↦ P_ε x * (jacobianMat u_tilde x)ᵀ) (Set.Icc a b) :=
    Integrable.of_eval fun i ↦ Integrable.of_eval fun k ↦ (hfluc_entry i k).1
  have hzero_fluc_mat : (∫ x in Set.Icc a b, P_ε x * (jacobianMat u_tilde x)ᵀ) = 0 := by
    ext i k; rw [matrix_setIntegral_apply hint_fluc_mat]; exact (hfluc_entry i k).2
  have hcont_PF : ContinuousOn (fun x ↦ P_ε x * Fᵀ) (Set.Icc a b) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun k ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuousOn_finsetSum _ fun l _ ↦
        ((continuous_apply l).comp_continuousOn
          ((continuous_apply i).comp_continuousOn hP_cont)).mul continuousOn_const
  have hint_PF : IntegrableOn (fun x ↦ P_ε x * Fᵀ) (Set.Icc a b) :=
    hcont_PF.integrableOn_compact isCompact_Icc
  have hae_piola : (fun x ↦ (jacobianMat φ_ε x).det • σ_ε x) =ᵐ[volume.restrict (Set.Icc a b)]
      fun x ↦ P_ε x * Fᵀ + P_ε x * (jacobianMat u_tilde x)ᵀ := by
    rw [MeasureTheory.volume_pi, ← Measure.restrict_congr_set Measure.univ_pi_Ioo_ae_eq_Icc]
    refine (ae_restrict_mem hU_meas).mono fun x hx ↦ ?_
    dsimp only
    rw [hpiola x hx, jacobianMat_mulVec_add F (hu_diff x hx), Matrix.transpose_add, mul_add]
  have hint_P : IntegrableOn P_ε (Set.Icc a b) := hP_cont.integrableOn_compact isCompact_Icc
  have hint_PF_eq : (∫ x in Set.Icc a b, P_ε x * Fᵀ) = (∫ x in Set.Icc a b, P_ε x) * Fᵀ := by
    ext i k; rw [matrix_setIntegral_apply hint_PF, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hint_il : ∀ l, IntegrableOn (fun x ↦ P_ε x i l * F k l) (Set.Icc a b) := fun l ↦
      (((continuous_apply l).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hP_cont)).mul
        continuousOn_const).integrableOn_compact isCompact_Icc
    rw [integral_finsetSum _ fun l _ ↦ hint_il l]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [integral_mul_const, matrix_setIntegral_apply hint_P]
  have hpart1 : (∫ x in Set.Icc a b, (jacobianMat φ_ε x).det • σ_ε x) =
      (∫ x in Set.Icc a b, P_ε x) * Fᵀ := by
    rw [integral_congr_ae hae_piola, integral_add hint_PF hint_fluc_mat, hzero_fluc_mat,
      add_zero, hint_PF_eq]
  have hpart2 : rveSpatialCauchyAvg a b F φ_ε σ_ε = F.det⁻¹ • (rveBoxAvg a b P_ε * Fᵀ) := by
    rw [rveSpatialCauchyAvg_def, hpart1, rveBoxAvg_def, mul_inv, smul_mul_assoc, smul_smul]
  have hpart3 : F⁻¹ * rveBoxAvg a b P_ε =
      F.det • (F⁻¹ * rveSpatialCauchyAvg a b F φ_ε σ_ε * (F⁻¹)ᵀ) := by
    have hF_inv : F⁻¹ * F = 1 := Matrix.nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hF.ne')
    have hFt_inv : Fᵀ * (F⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hF_inv, Matrix.transpose_one]
    rw [hpart2, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
      mul_inv_cancel₀ hF.ne', one_smul, Matrix.mul_assoc, Matrix.mul_assoc, hFt_inv,
      Matrix.mul_one]
  exact ⟨hpart1, hpart2, hpart3⟩
end HomogenizationTheorems

section SinusoidalUnitCubeWitness

/-- Smooth, non-constant, `[0, 1]³`-periodic displacement fluctuation
`x ↦ Pi.single 0 ((4 π)⁻¹ * sin(2 π x₀))` with `|∂₀ u₀| ≤ 1 / 2`. -/
def sinusoidalFluctuation3D (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Pi.single 0 ((4 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * x 0))

theorem sinusoidalFluctuation3D_def (x : Fin 3 → ℝ) :
    sinusoidalFluctuation3D x =
      Pi.single 0 ((4 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * x 0)) := by rfl

@[simp, grind =] theorem sinusoidalFluctuation3D_apply_zero (x : Fin 3 → ℝ) :
    sinusoidalFluctuation3D x 0 = (4 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * x 0) := by
  simp [sinusoidalFluctuation3D_def]

/-- `sinusoidalFluctuation3D` is non-zero on `[0, 1]³`. -/
theorem sinusoidalFluctuation3D_ne_zero : sinusoidalFluctuation3D ≠ 0 := fun h0 ↦ by
  have hval := congrFun (congrFun h0 (fun _ ↦ (1 / 4 : ℝ))) 0
  simp only [sinusoidalFluctuation3D_apply_zero, Pi.zero_apply] at hval
  rw [show (2 : ℝ) * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    mul_one] at hval
  exact (inv_pos.mpr (by positivity : (0 : ℝ) < 4 * Real.pi)).ne' hval

/-- `sinusoidalFluctuation3D` satisfies `IsBoxPeriodic 0 1` on `[0, 1]³`. -/
theorem isBoxPeriodic_sinusoidalFluctuation3D :
    IsBoxPeriodic (0 : Fin 3 → ℝ) 1 sinusoidalFluctuation3D := fun i y _ ↦ by
  ext k; fin_cases i <;> fin_cases k <;>
    simp [sinusoidalFluctuation3D_def, Fin.insertNth_apply_below]

/-- Non-vacuity witness on `[0, 1]³`: uniaxial stretch `F` (`det F = 2`), non-zero periodic
fluctuation `sinusoidalFluctuation3D`, non-constant divergence-free periodic `P_ε`, and
orientation-preserving `σ_ε` (`det(∇φ_ε) ≥ 3 / 2 > 0`) jointly satisfying kinematic gradient
averaging, Hill--Mandel macro-homogeneity, and Cauchy-to-PK1/PK2 volume-averaging equivalence. -/
theorem exists_sinusoidal_pbc_rve_witness_unitCube3 :
    let a : Fin 3 → ℝ := 0
    let b : Fin 3 → ℝ := 1
    let F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]
    ∃ P_ε σ_ε : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
      sinusoidalFluctuation3D ≠ 0 ∧ IsBoxPeriodic a b sinusoidalFluctuation3D ∧ 0 < F.det ∧
      (∃ x₁ ∈ Set.Icc a b, ∃ x₂ ∈ Set.Icc a b, P_ε x₁ ≠ P_ε x₂) ∧
      (∀ x, 3 / 2 ≤ (jacobianMat (fun y ↦ F.mulVec y + sinusoidalFluctuation3D y) x).det) ∧
      rveBoxAvg a b (jacobianMat (fun y ↦ F.mulVec y + sinusoidalFluctuation3D y)) = F ∧
      rveBoxAvg a b (fun x ↦ tensorColon (P_ε x)
          (jacobianMat (fun y ↦ F.mulVec y + sinusoidalFluctuation3D y) x)) =
        tensorColon (rveBoxAvg a b P_ε) F ∧
      rveSpatialCauchyAvg a b F (fun y ↦ F.mulVec y + sinusoidalFluctuation3D y) σ_ε =
        F.det⁻¹ • (rveBoxAvg a b P_ε * Fᵀ) ∧
      F⁻¹ * rveBoxAvg a b P_ε =
        F.det • (F⁻¹ * rveSpatialCauchyAvg a b F
          (fun y ↦ F.mulVec y + sinusoidalFluctuation3D y) σ_ε * (F⁻¹)ᵀ) := by
  dsimp only
  set a : Fin 3 → ℝ := 0; set b : Fin 3 → ℝ := 1
  set F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]
  have hab : ∀ i : Fin 3, a i < b i := fun _ ↦ zero_lt_one
  have hFpos : 0 < F.det := by simp [F, Matrix.det_diagonal, Fin.prod_univ_three]
  let P_ε : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x ↦ Matrix.diagonal ![3 + Real.cos (2 * Real.pi * x 1), 1, 1]
  let φ_ε : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ F.mulVec y + sinusoidalFluctuation3D y
  let σ_ε : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x ↦ (jacobianMat φ_ε x).det⁻¹ • (P_ε x * (jacobianMat φ_ε x)ᵀ)
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) sinusoidalFluctuation3D := contDiff_pi.mpr fun k ↦ by
    fin_cases k
    · simp only [sinusoidalFluctuation3D_def, Fin.zero_eta, Pi.single_eq_same]
      exact contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0)))
    · simp only [sinusoidalFluctuation3D_def, Fin.mk_one,
        Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0)]; exact contDiff_const
    · simp only [sinusoidalFluctuation3D_def, Fin.reduceFinMk,
        Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)]; exact contDiff_const
  have hjac_u : ∀ x : Fin 3 → ℝ, jacobianMat sinusoidalFluctuation3D x =
      Matrix.diagonal ![(1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0), 0, 0] := fun x ↦ by
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)
    have h0_fd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (4 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * y 0))
        (((1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0)) • p0) x := by
      have hlin : HasFDerivAt (fun y : Fin 3 → ℝ ↦ 2 * Real.pi * y 0) ((2 * Real.pi) • p0) x :=
        (p0.hasFDerivAt (x := x)).const_mul (2 * Real.pi)
      have hsin := (Real.hasDerivAt_sin (2 * Real.pi * x 0)).comp_hasFDerivAt x hlin
      refine (hsin.const_mul (4 * Real.pi)⁻¹).congr_fderiv ?_
      ext v; simp [p0, smul_eq_mul]; field_simp [Real.pi_ne_zero]; ring
    have hu_fd : HasFDerivAt sinusoidalFluctuation3D
        ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).comp
          (((1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0)) • p0)) x :=
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).hasFDerivAt.comp x h0_fd
    ext i j; rw [jacobianMat_apply, hu_fd.fderiv]; fin_cases i <;> fin_cases j <;> simp [p0]
  have hjac_u_cont : Continuous (jacobianMat sinusoidalFluctuation3D) :=
    continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ by
      simp_rw [hjac_u]; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
          (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
          (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1)] <;> fun_prop
  have hu_int : IntegrableOn (jacobianMat sinusoidalFluctuation3D) (Set.Icc a b) :=
    hjac_u_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hJ_ge : ∀ x : Fin 3 → ℝ, 3 / 2 ≤ (jacobianMat φ_ε x).det := fun x ↦ by
    rw [jacobianMat_mulVec_add F (hu_smooth.differentiable (by simp) x), hjac_u x]
    have hdiag : F + Matrix.diagonal ![(1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0), 0, 0] =
        Matrix.diagonal ![2 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0), 1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [F]
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one]
    linarith [Real.neg_one_le_cos (2 * Real.pi * x 0)]
  have hP_smooth : ContDiff ℝ (⊤ : ℕ∞) P_ε :=
    contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [P_ε, Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
          (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
          (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1)]
      · exact contDiff_const.add (Real.contDiff_cos.comp
          (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1)))
      all_goals exact contDiff_const
  have hP_div : ∀ x, boxDivMat P_ε x = 0 := fun x ↦ by
    ext i; rw [boxDivMat_apply, Fin.sum_univ_three]; fin_cases i
    · let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)
      have h00 : fderiv ℝ (fun y : Fin 3 → ℝ ↦ P_ε y 0 0) x (Pi.single 0 1) = 0 := by
        have hlin : HasFDerivAt (fun y : Fin 3 → ℝ ↦ 2 * Real.pi * y 1) ((2 * Real.pi) • p1) x :=
          (p1.hasFDerivAt (x := x)).const_mul (2 * Real.pi)
        have hcos :=
          ((Real.hasDerivAt_cos (2 * Real.pi * x 1)).comp_hasFDerivAt x hlin).const_add 3
        have hfn : (fun y : Fin 3 → ℝ ↦ P_ε y 0 0) =
            fun y ↦ 3 + (Real.cos ∘ fun z : Fin 3 → ℝ ↦ 2 * Real.pi * z 1) y := by
          ext y; simp [P_ε]
        rw [hfn, hcos.fderiv]; simp [p1]
      have h01 : (fun y : Fin 3 → ℝ ↦ P_ε y 0 1) = fun _ ↦ 0 := by ext y; simp [P_ε]
      have h02 : (fun y : Fin 3 → ℝ ↦ P_ε y 0 2) = fun _ ↦ 0 := by ext y; simp [P_ε]
      simp [h00, h01, h02]
    · have h10 : (fun y : Fin 3 → ℝ ↦ P_ε y 1 0) = fun _ ↦ 0 := by ext y; simp [P_ε]
      have h11 : (fun y : Fin 3 → ℝ ↦ P_ε y 1 1) = fun _ ↦ 1 := by ext y; simp [P_ε]
      have h12 : (fun y : Fin 3 → ℝ ↦ P_ε y 1 2) = fun _ ↦ 0 := by ext y; simp [P_ε]
      simp [h10, h11, h12]
    · have h20 : (fun y : Fin 3 → ℝ ↦ P_ε y 2 0) = fun _ ↦ 0 := by ext y; simp [P_ε]
      have h21 : (fun y : Fin 3 → ℝ ↦ P_ε y 2 1) = fun _ ↦ 0 := by ext y; simp [P_ε]
      have h22 : (fun y : Fin 3 → ℝ ↦ P_ε y 2 2) = fun _ ↦ 1 := by ext y; simp [P_ε]
      simp [h20, h21, h22]
  have hP_per : IsBoxPeriodic a b P_ε := fun i y _ ↦ by
    ext r s; fin_cases i <;> fin_cases r <;> fin_cases s <;>
      simp [P_ε, a, b, Fin.insertNth_apply_below]
  have hP_nonconst : ∃ x₁ ∈ Set.Icc a b, ∃ x₂ ∈ Set.Icc a b, P_ε x₁ ≠ P_ε x₂ := by
    refine ⟨0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ (1 / 2 : ℝ),
      ⟨fun _ ↦ by norm_num [a], fun _ ↦ by norm_num [b]⟩, fun heq ↦ ?_⟩
    have h00 := congrFun (congrFun heq 0) 0
    simp only [P_ε, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Pi.zero_apply, mul_zero,
      Real.cos_zero, show (2 : ℝ) * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi] at h00
    norm_num at h00
  have hpiola : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      (jacobianMat φ_ε x).det • σ_ε x = P_ε x * (jacobianMat φ_ε x)ᵀ := fun x _ ↦ by
    have hpos_x : 0 < (jacobianMat φ_ε x).det := by linarith [hJ_ge x]
    simp [σ_ε, smul_smul, mul_inv_cancel₀ hpos_x.ne']
  have hgrad := rveBoxAvg_affine_add_periodic hab F
    hu_smooth.continuous.continuousOn (fun x _ ↦ hu_smooth.differentiable (by simp) x)
    hu_int isBoxPeriodic_sinusoidalFluctuation3D
  have hhm := (hill_mandel_of_pbc hab F
    hP_smooth.continuous.continuousOn (fun x _ ↦ hP_smooth.differentiable (by simp) x)
    (fun x _ ↦ hP_div x) hP_per.hasPeriodicBoxTraction
    hu_smooth.continuous.continuousOn (fun x _ ↦ hu_smooth.differentiable (by simp) x)
    hu_int isBoxPeriodic_sinusoidalFluctuation3D).1
  have hsnf := souzaNeto_feijoo_cauchy_pk1_pbc hab hFpos
    hP_smooth.continuous.continuousOn (fun x _ ↦ hP_smooth.differentiable (by simp) x)
    (fun x _ ↦ hP_div x) hP_per.hasPeriodicBoxTraction
    hu_smooth.continuous.continuousOn (fun x _ ↦ hu_smooth.differentiable (by simp) x)
    hu_int isBoxPeriodic_sinusoidalFluctuation3D hpiola
  exact ⟨P_ε, σ_ε, sinusoidalFluctuation3D_ne_zero, isBoxPeriodic_sinusoidalFluctuation3D,
    hFpos, hP_nonconst, hJ_ge, hgrad, hhm, hsnf.2.1, hsnf.2.2⟩
end SinusoidalUnitCubeWitness
end PeriodicRVEHomogenization

end Papers.arxiv_2605_25286
end
