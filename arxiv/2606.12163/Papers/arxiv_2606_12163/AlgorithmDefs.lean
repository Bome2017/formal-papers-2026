module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brayan M. Shali, Henk J. van Waarde,
   "Kernel-based identification of nonlinear port-Hamiltonian systems", arXiv:2606.12163,
   https://arxiv.org/abs/2606.12163. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12163.Defs
public import PaperLib.Optimization.Conic.PsdConvex
public import PaperLib.Optimization.NonlinearProgramming.MonotoneFixedPoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Data.Matrix.Block

/-!
# Algorithm Parameter Space, Biaffine LMI Maps, and Compact Block Definitions (§5)

Definitions and lightweight algebraic/linearity interfaces for Section 5 of Shali and van Waarde
(`arXiv:2606.12163`):

1. Hilbert parameter space `Theta N n` (`WithLp 2` norm matching `‖p‖² + ‖M‖_F² + ‖c‖² + ‖v‖²`),
   constructors/projections (`mkTheta`, `thetaP`, `thetaM`, `thetaC`, `thetaV`), and continuous
   linear projections (`thetaP_clm`, `thetaM_clm`, `thetaC_clm`, `thetaV_clm`).
2. Biaffine matrix inequality building blocks (`lmiX`, `lmiY`, `lmiZ`, `lmiA`, `lmiB`,
   `lmiA_fderiv`, `lmiAk`) and quadratic objective `objF`.
3. Compact block-diagonal maps (`BlockIdx`, `blockA`, `blockB`, `blockA_fderiv`, `blockD`),
   feasible/subproblem/sublevel sets (`subproblemSet`, `feasibleSet`, `sublevelSet`), and strong
   convexity parameter `rhoF`.
-/

public noncomputable section

namespace Papers.arxiv_2606_12163

open scoped InnerProductSpace Matrix MatrixOrder Topology

section AlgorithmDefs

/-- Hilbert parameter space `Θ = ℝ^N × ℝ^{nN×nN} × ℝ^{nN} × ℝ^{nN}` equipped with the `ℓ²`
product norm (`‖θ‖² = ‖p‖² + ‖M‖_F² + ‖c‖² + ‖v‖²`). -/
abbrev Theta (N n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin N) ×
    WithLp 2 (EuclideanSpace ℝ ((Fin N × Fin n) × (Fin N × Fin n)) ×
      WithLp 2 (EuclideanSpace ℝ (Fin N × Fin n) ×
        EuclideanSpace ℝ (Fin N × Fin n))))

/-- Construct `θ ∈ Theta N n` from `(p, M, c, v)`. -/
def mkTheta {N n : ℕ} (p : Fin N → ℝ)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c v : Fin N × Fin n → ℝ) : Theta N n :=
  WithLp.toLp 2 (WithLp.toLp 2 p,
    WithLp.toLp 2 (WithLp.toLp 2 M.vec,
      WithLp.toLp 2 (WithLp.toLp 2 c, WithLp.toLp 2 v)))

/-- Extract `p ∈ ℝ^N` from `θ : Theta N n`. -/
def thetaP {N n : ℕ} (θ : Theta N n) : Fin N → ℝ :=
  θ.ofLp.1.ofLp

/-- Extract `M ∈ ℝ^{nN×nN}` from `θ : Theta N n`. -/
def thetaM {N n : ℕ} (θ : Theta N n) : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  Matrix.of fun i j ↦ θ.ofLp.2.ofLp.1.ofLp (j, i)

/-- Extract `c ∈ ℝ^{nN}` from `θ : Theta N n`. -/
def thetaC {N n : ℕ} (θ : Theta N n) : Fin N × Fin n → ℝ :=
  θ.ofLp.2.ofLp.2.ofLp.1.ofLp

/-- Extract `v ∈ ℝ^{nN}` from `θ : Theta N n`. -/
def thetaV {N n : ℕ} (θ : Theta N n) : Fin N × Fin n → ℝ :=
  θ.ofLp.2.ofLp.2.ofLp.2.ofLp

@[simp]
theorem thetaP_mkTheta {N n : ℕ} (p : Fin N → ℝ)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c v : Fin N × Fin n → ℝ) :
    thetaP (mkTheta p M c v) = p := by
  rfl

@[simp]
theorem thetaM_mkTheta {N n : ℕ} (p : Fin N → ℝ)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c v : Fin N × Fin n → ℝ) :
    thetaM (mkTheta p M c v) = M := by
  rfl

@[simp]
theorem thetaC_mkTheta {N n : ℕ} (p : Fin N → ℝ)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c v : Fin N × Fin n → ℝ) :
    thetaC (mkTheta p M c v) = c := by
  rfl

@[simp]
theorem thetaV_mkTheta {N n : ℕ} (p : Fin N → ℝ)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c v : Fin N × Fin n → ℝ) :
    thetaV (mkTheta p M c v) = v := by
  rfl

@[simp]
theorem mkTheta_eta {N n : ℕ} (θ : Theta N n) :
    mkTheta (thetaP θ) (thetaM θ) (thetaC θ) (thetaV θ) = θ := by
  rfl

/-- `thetaP` as a continuous linear map. -/
def thetaP_clm (N n : ℕ) : Theta N n →L[ℝ] (Fin N → ℝ) :=
  (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap.comp
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin N)) _)

/-- `thetaM` as a continuous linear map. -/
def thetaM_clm (N n : ℕ) :
    Theta N n →L[ℝ] Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := thetaM
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- `thetaC` as a continuous linear map. -/
def thetaC_clm (N n : ℕ) : Theta N n →L[ℝ] (Fin N × Fin n → ℝ) :=
  (EuclideanSpace.equiv (Fin N × Fin n) ℝ).toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin N × Fin n)) _).comp
      ((WithLp.sndL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)))

/-- `thetaV` as a continuous linear map. -/
def thetaV_clm (N n : ℕ) : Theta N n →L[ℝ] (Fin N × Fin n → ℝ) :=
  (EuclideanSpace.equiv (Fin N × Fin n) ℝ).toContinuousLinearMap.comp
    ((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin N × Fin n)) _).comp
      ((WithLp.sndL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)))

@[simp]
theorem thetaP_clm_apply {N n : ℕ} (θ : Theta N n) :
    thetaP_clm N n θ = thetaP θ := by
  rfl

@[simp]
theorem thetaM_clm_apply {N n : ℕ} (θ : Theta N n) :
    thetaM_clm N n θ = thetaM θ := by
  rfl

@[simp]
theorem thetaC_clm_apply {N n : ℕ} (θ : Theta N n) :
    thetaC_clm N n θ = thetaC θ := by
  rfl

@[simp]
theorem thetaV_clm_apply {N n : ℕ} (θ : Theta N n) :
    thetaV_clm N n θ = thetaV θ := by
  rfl

@[simp]
theorem thetaP_add {N n : ℕ} (θ₁ θ₂ : Theta N n) :
    thetaP (θ₁ + θ₂) = thetaP θ₁ + thetaP θ₂ :=
  map_add (thetaP_clm N n) θ₁ θ₂

@[simp]
theorem thetaP_sub {N n : ℕ} (θ₁ θ₂ : Theta N n) :
    thetaP (θ₁ - θ₂) = thetaP θ₁ - thetaP θ₂ :=
  map_sub (thetaP_clm N n) θ₁ θ₂

@[simp]
theorem thetaP_smul {N n : ℕ} (r : ℝ) (θ : Theta N n) :
    thetaP (r • θ) = r • thetaP θ :=
  map_smul (thetaP_clm N n) r θ

@[simp]
theorem thetaM_add {N n : ℕ} (θ₁ θ₂ : Theta N n) :
    thetaM (θ₁ + θ₂) = thetaM θ₁ + thetaM θ₂ :=
  map_add (thetaM_clm N n) θ₁ θ₂

@[simp]
theorem thetaM_sub {N n : ℕ} (θ₁ θ₂ : Theta N n) :
    thetaM (θ₁ - θ₂) = thetaM θ₁ - thetaM θ₂ :=
  map_sub (thetaM_clm N n) θ₁ θ₂

@[simp]
theorem thetaM_smul {N n : ℕ} (r : ℝ) (θ : Theta N n) :
    thetaM (r • θ) = r • thetaM θ :=
  map_smul (thetaM_clm N n) r θ

@[simp]
theorem thetaC_add {N n : ℕ} (θ₁ θ₂ : Theta N n) :
    thetaC (θ₁ + θ₂) = thetaC θ₁ + thetaC θ₂ :=
  map_add (thetaC_clm N n) θ₁ θ₂

@[simp]
theorem thetaC_sub {N n : ℕ} (θ₁ θ₂ : Theta N n) :
    thetaC (θ₁ - θ₂) = thetaC θ₁ - thetaC θ₂ :=
  map_sub (thetaC_clm N n) θ₁ θ₂

@[simp]
theorem thetaC_smul {N n : ℕ} (r : ℝ) (θ : Theta N n) :
    thetaC (r • θ) = r • thetaC θ :=
  map_smul (thetaC_clm N n) r θ

@[simp]
theorem thetaV_add {N n : ℕ} (θ₁ θ₂ : Theta N n) :
    thetaV (θ₁ + θ₂) = thetaV θ₁ + thetaV θ₂ :=
  map_add (thetaV_clm N n) θ₁ θ₂

@[simp]
theorem thetaV_sub {N n : ℕ} (θ₁ θ₂ : Theta N n) :
    thetaV (θ₁ - θ₂) = thetaV θ₁ - thetaV θ₂ :=
  map_sub (thetaV_clm N n) θ₁ θ₂

@[simp]
theorem thetaV_smul {N n : ℕ} (r : ℝ) (θ : Theta N n) :
    thetaV (r • θ) = r • thetaV θ :=
  map_smul (thetaV_clm N n) r θ

/-- Exact Hilbert norm-squared expansion `‖θ‖² = p⬝p + tr(Mᵀ M) + c⬝c + v⬝v`. -/
theorem norm_sq_theta {N n : ℕ} (θ : Theta N n) :
    ‖θ‖ ^ 2 =
      (thetaP θ ⬝ᵥ thetaP θ) +
      ((thetaM θ)ᵀ * thetaM θ).trace +
      (thetaC θ ⬝ᵥ thetaC θ) +
      (thetaV θ ⬝ᵥ thetaV θ) := by
  have hp : ‖θ.ofLp.1‖ ^ 2 = thetaP θ ⬝ᵥ thetaP θ := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [thetaP, dotProduct, sq]
  have hm : ‖θ.ofLp.2.ofLp.1‖ ^ 2 = ((thetaM θ)ᵀ * thetaM θ).trace := by
    rw [PiLp.norm_sq_eq_of_L2, ← Matrix.vec_dotProduct_vec]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [dotProduct, sq]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rfl
  have hc : ‖θ.ofLp.2.ofLp.2.ofLp.1‖ ^ 2 = thetaC θ ⬝ᵥ thetaC θ := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [thetaC, dotProduct, sq]
  have hv : ‖θ.ofLp.2.ofLp.2.ofLp.2‖ ^ 2 = thetaV θ ⬝ᵥ thetaV θ := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [thetaV, dotProduct, sq]
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  change ‖θ.ofLp.1‖ ^ 2 +
      (‖θ.ofLp.2.ofLp.1‖ ^ 2 + (‖θ.ofLp.2.ofLp.2.ofLp.1‖ ^ 2 + ‖θ.ofLp.2.ofLp.2.ofLp.2‖ ^ 2)) = _
  rw [hp, hm, hc, hv]
  ring

/-- `X_i(M) = fromBlocks (F_i Mᵀ F_iᵀ) 0 0 0` (equation `(21)`). -/
def lmiX {N n : ℕ} (F : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (blockRow F i * Mᵀ * (blockRow F i)ᵀ) 0 0 0

/-- Definitional unfolding of `lmiX`. -/
theorem lmiX_def {N n : ℕ} (F : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :
    lmiX F i M = Matrix.fromBlocks (blockRow F i * Mᵀ * (blockRow F i)ᵀ) 0 0 0 := by
  rfl

/-- Additivity of `lmiX` in `M`. -/
@[simp]
theorem lmiX_add {N n : ℕ} (F : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (M₁ M₂ : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :
    lmiX F i (M₁ + M₂) = lmiX F i M₁ + lmiX F i M₂ := by
  simp only [lmiX_def, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.fromBlocks_add, add_zero]

/-- Scalar homogeneity of `lmiX` in `M`. -/
@[simp]
theorem lmiX_smul {N n : ℕ} (F : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (r : ℝ) (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :
    lmiX F i (r • M) = r • lmiX F i M := by
  simp only [lmiX_def, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.fromBlocks_smul, smul_zero]

/-- `Y_i(c) = fromBlocks 0 (replicateCol (Fin 1) (H_i c)) 0 0` (equation `(22)`). -/
def lmiY {N n : ℕ} (H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (c : Fin N × Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 0 (Matrix.replicateCol (Fin 1) (blockRow H i *ᵥ c)) 0 0

/-- Definitional unfolding of `lmiY`. -/
theorem lmiY_def {N n : ℕ} (H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (c : Fin N × Fin n → ℝ) :
    lmiY H i c =
      Matrix.fromBlocks 0 (Matrix.replicateCol (Fin 1) (blockRow H i *ᵥ c)) 0 0 := by
  rfl

/-- Additivity of `lmiY` in `c`. -/
@[simp]
theorem lmiY_add {N n : ℕ} (H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (c₁ c₂ : Fin N × Fin n → ℝ) :
    lmiY H i (c₁ + c₂) = lmiY H i c₁ + lmiY H i c₂ := by
  simp only [lmiY_def, Matrix.mulVec_add, Matrix.replicateCol_add, Matrix.fromBlocks_add,
    add_zero]

/-- Scalar homogeneity of `lmiY` in `c`. -/
@[simp]
theorem lmiY_smul {N n : ℕ} (H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (r : ℝ) (c : Fin N × Fin n → ℝ) :
    lmiY H i (r • c) = r • lmiY H i c := by
  simp only [lmiY_def, Matrix.mulVec_smul, Matrix.replicateCol_smul, Matrix.fromBlocks_smul,
    smul_zero]

/-- `Z_i(v) = fromBlocks 0 (ẋ_i - u_i G_i v) (ẋ_i - u_i G_i v)ᵀ 0` (equation `(23)`). -/
def lmiZ {N n : ℕ} (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (i : Fin N) (v : Fin N × Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 0
    (Matrix.replicateCol (Fin 1) ((xDot i).ofLp - u i • (blockRow G i *ᵥ v)))
    (Matrix.replicateRow (Fin 1) ((xDot i).ofLp - u i • (blockRow G i *ᵥ v)))
    0

/-- Definitional unfolding of `lmiZ`. -/
theorem lmiZ_def {N n : ℕ} (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (i : Fin N) (v : Fin N × Fin n → ℝ) :
    lmiZ G xDot u i v = Matrix.fromBlocks 0
      (Matrix.replicateCol (Fin 1) ((xDot i).ofLp - u i • (blockRow G i *ᵥ v)))
      (Matrix.replicateRow (Fin 1) ((xDot i).ofLp - u i • (blockRow G i *ᵥ v)))
      0 := by
  rfl

/-- `A_i(M, c) = X_i(M)ᵀ X_i(M) + Y_i(c)ᵀ Y_i(c)` (equation `(26)`). -/
def lmiA {N n : ℕ} (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c : Fin N × Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  (lmiX F i M)ᵀ * lmiX F i M + (lmiY H i c)ᵀ * lmiY H i c

/-- Definitional unfolding of `lmiA`. -/
theorem lmiA_def {N n : ℕ} (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c : Fin N × Fin n → ℝ) :
    lmiA F H i M c = (lmiX F i M)ᵀ * lmiX F i M + (lmiY H i c)ᵀ * lmiY H i c := by
  rfl

/-- `B_i(M, c) = (X_i(M) - Y_i(c))ᵀ (X_i(M) - Y_i(c))` (equation `(27)`). -/
def lmiB {N n : ℕ} (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c : Fin N × Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  (lmiX F i M - lmiY H i c)ᵀ * (lmiX F i M - lmiY H i c)

/-- Definitional unfolding of `lmiB`. -/
theorem lmiB_def {N n : ℕ} (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c : Fin N × Fin n → ℝ) :
    lmiB F H i M c = (lmiX F i M - lmiY H i c)ᵀ * (lmiX F i M - lmiY H i c) := by
  rfl

/-- Fréchet derivative of `A_i` at `(M₀, c₀)` evaluated in direction `(dM, dc)`. -/
def lmiA_fderiv {N n : ℕ} (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (M₀ : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c₀ : Fin N × Fin n → ℝ)
    (dM : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (dc : Fin N × Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  (lmiX F i dM)ᵀ * lmiX F i M₀ + (lmiX F i M₀)ᵀ * lmiX F i dM +
    (lmiY H i dc)ᵀ * lmiY H i c₀ + (lmiY H i c₀)ᵀ * lmiY H i dc

/-- Definitional unfolding of `lmiA_fderiv`. -/
theorem lmiA_fderiv_def {N n : ℕ} (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (M₀ : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c₀ : Fin N × Fin n → ℝ)
    (dM : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (dc : Fin N × Fin n → ℝ) :
    lmiA_fderiv F H i M₀ c₀ dM dc =
      (lmiX F i dM)ᵀ * lmiX F i M₀ + (lmiX F i M₀)ᵀ * lmiX F i dM +
        (lmiY H i dc)ᵀ * lmiY H i c₀ + (lmiY H i c₀)ᵀ * lmiY H i dc := by
  rfl

private lemma lmiA_fderiv_add {N n : ℕ} (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (M₀ : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c₀ : Fin N × Fin n → ℝ)
    (dM₁ dM₂ : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (dc₁ dc₂ : Fin N × Fin n → ℝ) :
    lmiA_fderiv F H i M₀ c₀ (dM₁ + dM₂) (dc₁ + dc₂) =
      lmiA_fderiv F H i M₀ c₀ dM₁ dc₁ + lmiA_fderiv F H i M₀ c₀ dM₂ dc₂ := by
  simp only [lmiA_fderiv_def, lmiX_add, lmiY_add, Matrix.transpose_add, Matrix.add_mul,
    Matrix.mul_add]
  abel

private lemma lmiA_fderiv_smul {N n : ℕ} (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (M₀ : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c₀ : Fin N × Fin n → ℝ)
    (r : ℝ) (dM : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (dc : Fin N × Fin n → ℝ) :
    lmiA_fderiv F H i M₀ c₀ (r • dM) (r • dc) =
      r • lmiA_fderiv F H i M₀ c₀ dM dc := by
  simp only [lmiA_fderiv_def, lmiX_smul, lmiY_smul, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_add]

/-- First-order linearization `A_i^k(M, c) = -A_i(M₀, c₀) + ∂A_i(M₀, c₀)(M, c)` (eq. `(30)`). -/
def lmiAk {N n : ℕ} (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (M₀ : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c₀ : Fin N × Fin n → ℝ)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c : Fin N × Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  -lmiA F H i M₀ c₀ + lmiA_fderiv F H i M₀ c₀ M c

/-- Definitional unfolding of `lmiAk`. -/
theorem lmiAk_def {N n : ℕ} (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (i : Fin N) (M₀ : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c₀ : Fin N × Fin n → ℝ)
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (c : Fin N × Fin n → ℝ) :
    lmiAk F H i M₀ c₀ M c = -lmiA F H i M₀ c₀ + lmiA_fderiv F H i M₀ c₀ M c := by
  rfl

/-- Objective function `f(p, M, c, v) = pᵀ p + α tr(F M F Mᵀ) + β cᵀ H c + γ vᵀ G v`
(equation `(29)`). -/
def objF {N n : ℕ} (α β γ : ℝ)
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (θ : Theta N n) : ℝ :=
  thetaP θ ⬝ᵥ thetaP θ +
    α * (F * thetaM θ * F * (thetaM θ)ᵀ).trace +
    β * (thetaC θ ⬝ᵥ (H *ᵥ thetaC θ)) +
    γ * (thetaV θ ⬝ᵥ (G *ᵥ thetaV θ))

/-- Definitional unfolding of `objF`. -/
theorem objF_def {N n : ℕ} (α β γ : ℝ)
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (θ : Theta N n) :
    objF α β γ F H G θ =
      thetaP θ ⬝ᵥ thetaP θ +
        α * (F * thetaM θ * F * (thetaM θ)ᵀ).trace +
        β * (thetaC θ ⬝ᵥ (H *ᵥ thetaC θ)) +
        γ * (thetaV θ ⬝ᵥ (G *ᵥ thetaV θ)) := by
  rfl

/-- Matrix index type for the compact block-diagonal constraints of size `(n + 1)N + nN`. -/
abbrev BlockIdx (N n : ℕ) : Type :=
  ((Fin n ⊕ Fin 1) × Fin N) ⊕ (Fin N × Fin n)

/-- Compact block-diagonal concave constraint map `A(θ)` in problem `(35)`. -/
def blockA {N n : ℕ}
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (θ : Theta N n) : Matrix (BlockIdx N n) (BlockIdx N n) ℝ :=
  Matrix.fromBlocks
    (Matrix.blockDiagonal fun i : Fin N ↦
      lmiA F H i (thetaM θ) (thetaC θ) + lmiZ G xDot u i (thetaV θ) + thetaP θ i • 1)
    0 0 (thetaM θ + (thetaM θ)ᵀ)

/-- Definitional unfolding of `blockA`. -/
theorem blockA_def {N n : ℕ}
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (θ : Theta N n) :
    blockA F H G xDot u θ = Matrix.fromBlocks
      (Matrix.blockDiagonal fun i : Fin N ↦
        lmiA F H i (thetaM θ) (thetaC θ) + lmiZ G xDot u i (thetaV θ) + thetaP θ i • 1)
      0 0 (thetaM θ + (thetaM θ)ᵀ) := by
  rfl

/-- Compact block-diagonal convex constraint map `B(θ)` in problem `(35)`. -/
def blockB {N n : ℕ}
    (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (θ : Theta N n) :
    Matrix (BlockIdx N n) (BlockIdx N n) ℝ :=
  Matrix.fromBlocks
    (Matrix.blockDiagonal fun i : Fin N ↦ lmiB F H i (thetaM θ) (thetaC θ))
    0 0 0

/-- Definitional unfolding of `blockB`. -/
theorem blockB_def {N n : ℕ}
    (F H : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (θ : Theta N n) :
    blockB F H θ = Matrix.fromBlocks
      (Matrix.blockDiagonal fun i : Fin N ↦ lmiB F H i (thetaM θ) (thetaC θ))
      0 0 0 := by
  rfl

private lemma blockDiagonal_add {ι κ R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (f g : ι → Matrix κ κ R) :
    Matrix.blockDiagonal (fun i ↦ f i + g i) =
      Matrix.blockDiagonal f + Matrix.blockDiagonal g := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : i = j <;> simp [Matrix.blockDiagonal_apply, h]

private lemma blockDiagonal_smul {ι κ R : Type*} [DecidableEq ι] [Semiring R]
    (r : R) (f : ι → Matrix κ κ R) :
    Matrix.blockDiagonal (fun i ↦ r • f i) = r • Matrix.blockDiagonal f := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : i = j <;> simp [Matrix.blockDiagonal_apply, h]

private def lmiZ_linBlock {N n : ℕ}
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (u : Fin N → ℝ)
    (i : Fin N) (v : Fin N × Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 0
    (Matrix.replicateCol (Fin 1) (-(u i • (blockRow G i *ᵥ v))))
    (Matrix.replicateRow (Fin 1) (-(u i • (blockRow G i *ᵥ v))))
    0

private lemma lmiZ_linBlock_add {N n : ℕ}
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (u : Fin N → ℝ)
    (i : Fin N) (v₁ v₂ : Fin N × Fin n → ℝ) :
    lmiZ_linBlock G u i (v₁ + v₂) = lmiZ_linBlock G u i v₁ + lmiZ_linBlock G u i v₂ := by
  simp only [lmiZ_linBlock, Matrix.mulVec_add, smul_add, neg_add,
    Matrix.replicateCol_add, Matrix.replicateRow_add, Matrix.fromBlocks_add, add_zero]

private lemma lmiZ_linBlock_smul {N n : ℕ}
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (u : Fin N → ℝ)
    (i : Fin N) (r : ℝ) (v : Fin N × Fin n → ℝ) :
    lmiZ_linBlock G u i (r • v) = r • lmiZ_linBlock G u i v := by
  simp only [lmiZ_linBlock, Matrix.mulVec_smul, smul_comm (u i) r, ← smul_neg,
    Matrix.replicateCol_smul, Matrix.replicateRow_smul, Matrix.fromBlocks_smul, smul_zero]

/-- Directional derivative `∂A(θ)(d)` of the block-diagonal map `blockA` as a continuous
linear map. -/
def blockA_fderiv {N n : ℕ}
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (u : Fin N → ℝ) (θ : Theta N n) :
    Theta N n →L[ℝ] Matrix (BlockIdx N n) (BlockIdx N n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦ Matrix.fromBlocks
        (Matrix.blockDiagonal fun i : Fin N ↦
          lmiA_fderiv F H i (thetaM θ) (thetaC θ) (thetaM d) (thetaC d) +
            lmiZ_linBlock G u i (thetaV d) + thetaP d i • 1)
        0 0 (thetaM d + (thetaM d)ᵀ)
      map_add' := fun d₁ d₂ ↦ by
        simp only [thetaM_add, thetaC_add, thetaV_add, thetaP_add, Pi.add_apply, add_smul,
          lmiA_fderiv_add, lmiZ_linBlock_add, Matrix.transpose_add]
        have hdiag : (Matrix.blockDiagonal fun i : Fin N ↦
            lmiA_fderiv F H i (thetaM θ) (thetaC θ) (thetaM d₁) (thetaC d₁) +
              lmiA_fderiv F H i (thetaM θ) (thetaC θ) (thetaM d₂) (thetaC d₂) +
              (lmiZ_linBlock G u i (thetaV d₁) + lmiZ_linBlock G u i (thetaV d₂)) +
              (thetaP d₁ i • 1 + thetaP d₂ i • 1)) =
            Matrix.blockDiagonal (fun i : Fin N ↦
              lmiA_fderiv F H i (thetaM θ) (thetaC θ) (thetaM d₁) (thetaC d₁) +
                lmiZ_linBlock G u i (thetaV d₁) + thetaP d₁ i • 1) +
            Matrix.blockDiagonal (fun i : Fin N ↦
              lmiA_fderiv F H i (thetaM θ) (thetaC θ) (thetaM d₂) (thetaC d₂) +
                lmiZ_linBlock G u i (thetaV d₂) + thetaP d₂ i • 1) := by
          rw [← blockDiagonal_add]
          congr 1; funext i; abel
        rw [hdiag, show thetaM d₁ + thetaM d₂ + ((thetaM d₁)ᵀ + (thetaM d₂)ᵀ) =
          (thetaM d₁ + (thetaM d₁)ᵀ) + (thetaM d₂ + (thetaM d₂)ᵀ) by abel]
        simp only [Matrix.fromBlocks_add, zero_add]
      map_smul' := fun r d ↦ by
        simp only [thetaM_smul, thetaC_smul, thetaV_smul, thetaP_smul, Pi.smul_apply, smul_eq_mul,
          mul_smul, lmiA_fderiv_smul, lmiZ_linBlock_smul, Matrix.transpose_smul, RingHom.id_apply]
        have hdiag : (Matrix.blockDiagonal fun i : Fin N ↦
            r • lmiA_fderiv F H i (thetaM θ) (thetaC θ) (thetaM d) (thetaC d) +
              r • lmiZ_linBlock G u i (thetaV d) + r • (thetaP d i • 1)) =
            r • Matrix.blockDiagonal fun i : Fin N ↦
              lmiA_fderiv F H i (thetaM θ) (thetaC θ) (thetaM d) (thetaC d) +
                lmiZ_linBlock G u i (thetaV d) + thetaP d i • 1 := by
          rw [← blockDiagonal_smul]
          congr 1; funext i; simp only [smul_add]
        rw [hdiag, show r • thetaM d + r • (thetaM d)ᵀ = r • (thetaM d + (thetaM d)ᵀ) by
          simp only [smul_add]]
        simp only [Matrix.fromBlocks_smul, smul_zero] }

/-- Explicit evaluation of `blockA_fderiv`. -/
theorem blockA_fderiv_apply {N n : ℕ}
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (u : Fin N → ℝ) (θ d : Theta N n) :
    blockA_fderiv F H G u θ d = Matrix.fromBlocks
      (Matrix.blockDiagonal fun i : Fin N ↦
        lmiA_fderiv F H i (thetaM θ) (thetaC θ) (thetaM d) (thetaC d) +
          Matrix.fromBlocks 0
            (Matrix.replicateCol (Fin 1) (-(u i • (blockRow G i *ᵥ thetaV d))))
            (Matrix.replicateRow (Fin 1) (-(u i • (blockRow G i *ᵥ thetaV d))))
            0 +
          thetaP d i • 1)
      0 0 (thetaM d + (thetaM d)ᵀ) := by
  rfl

/-- Linearized constraint residual map `D(ϑ, θ) = B(ϑ) - A(θ) - ∂A(θ)(ϑ - θ)` (eq. `(43)`). -/
def blockD {N n : ℕ}
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (ϑ θ : Theta N n) : Matrix (BlockIdx N n) (BlockIdx N n) ℝ :=
  blockB F H ϑ - blockA F H G xDot u θ - blockA_fderiv F H G u θ (ϑ - θ)

/-- Definitional unfolding of `blockD`. -/
theorem blockD_def {N n : ℕ}
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (ϑ θ : Theta N n) :
    blockD F H G xDot u ϑ θ =
      blockB F H ϑ - blockA F H G xDot u θ - blockA_fderiv F H G u θ (ϑ - θ) := by
  rfl

/-- Feasible set `C(θ) = {ϑ | D(ϑ, θ) ≤ 0}` of the convexified subproblem at `θ`. -/
def subproblemSet {N n : ℕ}
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (θ : Theta N n) : Set (Theta N n) :=
  {ϑ | blockD F H G xDot u ϑ θ ≤ 0}

/-- Membership characterization for `subproblemSet`. -/
@[simp]
theorem mem_subproblemSet_iff {N n : ℕ}
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    {xDot : Fin N → EuclideanSpace ℝ (Fin n)} {u : Fin N → ℝ} {θ ϑ : Theta N n} :
    ϑ ∈ subproblemSet F H G xDot u θ ↔ blockD F H G xDot u ϑ θ ≤ 0 :=
  Iff.rfl

/-- Feasible set `{θ | B(θ) - A(θ) ≤ 0}` of problem `(35)`. -/
def feasibleSet {N n : ℕ}
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ) : Set (Theta N n) :=
  {θ | blockB F H θ - blockA F H G xDot u θ ≤ 0}

/-- Membership characterization for `feasibleSet`. -/
@[simp]
theorem mem_feasibleSet_iff {N n : ℕ}
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    {xDot : Fin N → EuclideanSpace ℝ (Fin n)} {u : Fin N → ℝ} {θ : Theta N n} :
    θ ∈ feasibleSet F H G xDot u ↔ blockB F H θ - blockA F H G xDot u θ ≤ 0 :=
  Iff.rfl

/-- Compact invariant feasible sublevel set `Θ̄ = {θ ∈ feasibleSet | f(θ) ≤ f(θ⁰)}`
(equation `(36)`). -/
def sublevelSet {N n : ℕ} (α β γ : ℝ)
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    (θ₀ : Theta N n) : Set (Theta N n) :=
  {θ | θ ∈ subproblemSet F H G xDot u θ ∧ objF α β γ F H G θ ≤ objF α β γ F H G θ₀}

/-- Membership characterization for `sublevelSet`. -/
@[simp]
theorem mem_sublevelSet_iff {N n : ℕ} {α β γ : ℝ}
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    {xDot : Fin N → EuclideanSpace ℝ (Fin n)} {u : Fin N → ℝ} {θ₀ θ : Theta N n} :
    θ ∈ sublevelSet α β γ F H G xDot u θ₀ ↔
      θ ∈ subproblemSet F H G xDot u θ ∧ objF α β γ F H G θ ≤ objF α β γ F H G θ₀ :=
  Iff.rfl

/-- Strong convexity parameter `ρ_f = min(1, α λ_min(F)², β λ_min(H), γ λ_min(G))`
(equation `(34)`). -/
def rhoF {N n : ℕ} (α β γ : ℝ)
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (hF : F.IsHermitian) (hH : H.IsHermitian) (hG : G.IsHermitian) : ℝ :=
  min 1 (min (α * lambdaMin F hF ^ 2) (min (β * lambdaMin H hH) (γ * lambdaMin G hG)))

/-- Definitional unfolding of `rhoF`. -/
theorem rhoF_def {N n : ℕ} (α β γ : ℝ)
    (F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (hF : F.IsHermitian) (hH : H.IsHermitian) (hG : G.IsHermitian) :
    rhoF α β γ F H G hF hH hG =
      min 1 (min (α * lambdaMin F hF ^ 2) (min (β * lambdaMin H hH) (γ * lambdaMin G hG))) := by
  rfl

/-- Positivity of `rhoF` when `α, β, γ > 0` and `F, H, G` are positive definite. -/
theorem rhoF_pos {N n : ℕ} [NeZero N] [NeZero n] {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {F H G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    (hF : F.PosDef) (hH : H.PosDef) (hG : G.PosDef) :
    0 < rhoF α β γ F H G hF.isHermitian hH.isHermitian hG.isHermitian := by
  rw [rhoF_def]
  have hf := lambdaMin_pos_of_posDef hF
  have hh := lambdaMin_pos_of_posDef hH
  have hg := lambdaMin_pos_of_posDef hG
  positivity

end AlgorithmDefs

end Papers.arxiv_2606_12163
