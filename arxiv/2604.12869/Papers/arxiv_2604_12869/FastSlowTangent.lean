module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Consonni, Luca Magri, "Precursors
   of extreme events and critical transitions", arXiv:2604.12869 (v1),
   https://arxiv.org/abs/2604.12869v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Fast-Slow Dynamical Systems and Tangent Space Splitting

This module formalizes the fast-slow singular perturbation formulation and tangent space
decomposition from Section VI of Riccardo Consonni and Luca Magri, *Precursors of extreme events
and critical transitions* (`arXiv:2604.12869v1`).

## Main declarations

- `IsSlowTimeSolution`, `IsFastTimeSolution`, `criticalManifold`: slow-time and fast-time
  differential equations and the singular critical manifold $C_0 = \{f(x, y; 0) = 0\}$.
- `slowTime_iff_fastTime`: equivalence between slow-time solutions $\tau \mapsto (x(\tau), y(\tau))$
  and fast-time solutions $t \mapsto (x(\varepsilon t), y(\varepsilon t))$ for $\varepsilon \neq 0$.
- `reducedSlowMatrix`, `reducedSlow_variational`, `liftSlowVec`, `liftSlowLinear`: reduced slow
  variational matrix $-C A^{-1} B + D$ and linear lift $w \mapsto (-A^{-1} B w, w)$ onto the
  tangent space of the critical manifold.
- `fastSubsysJacobian`, `det_smul_sub_fastSubsysJacobian`: block-triangular fast-subsystem
  Jacobian $J_f = \begin{bmatrix} A & B \\ 0 & 0 \end{bmatrix}$ and its characteristic polynomial
  factorization $\det(\eta I_{m+n} - J_f) = \det(\eta I_m - A)\,\eta^n$.
- `embedFastLinear`, `fastEigenspace`, `fastSubsysJacobian_embedFast`, `fast_eigenvector_iff`:
  embedding of fast perturbations $v \mapsto (v, 0)$ and preservation of eigenvectors.
- `slowEigenspace`, `fastSubsysJacobian_liftSlow_eq_zero`, `slowEigenspace_eq_ker`: identification
  of the slow eigenspace $E_s$ with $\ker(J_f)$ when $A$ is invertible.
- `isCompl_fastEigenspace_slowEigenspace`, `pos_angle_fast_slow`: direct-sum splitting
  $\mathbb{R}^{m+n} = E_f \oplus E_s$ and strictly positive principal angle between nonzero fast
  and slow tangent vectors.

## Source correspondence

- `\label{fast-slow-t}`: `IsSlowTimeSolution`
- `\label{fast-slow-tau}`: `IsFastTimeSolution`
- `\label{slow-subsystem}`, `\label{fast-subsystem}`: `criticalManifold`, `slowTime_iff_fastTime`,
  `isFastTimeSolution_const_zero_iff_mem_criticalManifold`
- `\label{slow-tangent_dynamics}`, `\label{slow_eogenspace}`: `reducedSlowMatrix`,
  `reducedSlow_variational`, `liftSlowVec`, `liftSlowLinear`
- `\label{fast-slow jacobian}`, `\label{fast kernel}`:
  `fastSubsysJacobian`, `det_smul_sub_fastSubsysJacobian`, `fastSubsysJacobian_embedFast`,
  `fast_eigenvector_iff`, `fastSubsysJacobian_liftSlow_eq_zero`, `slowEigenspace_eq_ker`,
  `isCompl_fastEigenspace_slowEigenspace`, `pos_angle_fast_slow`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_12869

open scoped Matrix

/-! ### Fast-Slow ODE Systems and Time Rescaling -/

/-- A trajectory `(x, y)` parametrized by slow time `τ` solves the fast-slow system with
time-scale parameter `ε` if `dx/dτ = ε⁻¹ • f (x τ) (y τ) ε` and `dy/dτ = g (x τ) (y τ) ε`
everywhere. -/
def IsSlowTimeSolution {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ε : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ τ : ℝ, HasDerivAt x (ε⁻¹ • f (x τ) (y τ) ε) τ ∧ HasDerivAt y (g (x τ) (y τ) ε) τ

@[simp, grind =]
theorem isSlowTimeSolution_iff {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ε : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsSlowTimeSolution f g ε x y ↔
      ∀ τ : ℝ, HasDerivAt x (ε⁻¹ • f (x τ) (y τ) ε) τ ∧ HasDerivAt y (g (x τ) (y τ) ε) τ :=
  Iff.rfl

/-- A trajectory `(X, Y)` parametrized by fast time `t` solves the fast-time singularly perturbed
system with parameter `ε` if `dX/dt = f (X t) (Y t) ε` and `dY/dt = ε • g (X t) (Y t) ε`
everywhere. -/
def IsFastTimeSolution {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ε : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin m)) (Y : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t : ℝ, HasDerivAt X (f (X t) (Y t) ε) t ∧ HasDerivAt Y (ε • g (X t) (Y t) ε) t

@[simp, grind =]
theorem isFastTimeSolution_iff {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ε : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin m)) (Y : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsFastTimeSolution f g ε X Y ↔
      ∀ t : ℝ, HasDerivAt X (f (X t) (Y t) ε) t ∧ HasDerivAt Y (ε • g (X t) (Y t) ε) t :=
  Iff.rfl

/-- The critical manifold `C₀ = {(x, y) | f x y 0 = 0}` of the singular limit `ε = 0`. -/
def criticalManifold {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
  {p | f p.1 p.2 0 = 0}

@[simp, grind =]
theorem mem_criticalManifold_iff {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    p ∈ criticalManifold f ↔ f p.1 p.2 0 = 0 :=
  Iff.rfl

/-- Constant trajectories are equilibria of the singular-limit fast subsystem (`ε = 0`) if and only
if the state lies on the critical manifold. -/
theorem isFastTimeSolution_const_zero_iff_mem_criticalManifold {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    IsFastTimeSolution f g 0 (fun _ ↦ p.1) (fun _ ↦ p.2) ↔ p ∈ criticalManifold f := by
  simp only [isFastTimeSolution_iff, zero_smul, mem_criticalManifold_iff]
  constructor
  · intro h
    exact (h 0).1.unique (hasDerivAt_const 0 p.1)
  · intro hp t
    exact ⟨hp ▸ hasDerivAt_const t p.1, hasDerivAt_const t p.2⟩

/-- For `ε ≠ 0`, `(x, y)` solves the slow-time fast-slow system if and only if the time-rescaled
trajectory `t ↦ (x (ε * t), y (ε * t))` solves the fast-time system. -/
theorem slowTime_iff_fastTime {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : ε ≠ 0)
    (x : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsSlowTimeSolution f g ε x y ↔
      IsFastTimeSolution f g ε (fun t ↦ x (ε * t)) (fun t ↦ y (ε * t)) := by
  constructor
  · intro h t
    have hscale : HasDerivAt (fun s : ℝ ↦ ε * s) ε t := by
      simpa using (hasDerivAt_id t).const_mul ε
    obtain ⟨hx, hy⟩ := h (ε * t)
    refine ⟨?_, ?_⟩
    · have hcomp := hx.scomp t hscale
      have hsmul : ε • (ε⁻¹ • f (x (ε * t)) (y (ε * t)) ε) = f (x (ε * t)) (y (ε * t)) ε := by
        rw [smul_smul, mul_inv_cancel₀ hε, one_smul]
      rwa [hsmul] at hcomp
    · exact hy.scomp t hscale
  · intro h τ
    have hscale : HasDerivAt (fun s : ℝ ↦ ε⁻¹ * s) ε⁻¹ τ := by
      simpa using (hasDerivAt_id τ).const_mul ε⁻¹
    obtain ⟨hX, hY⟩ := h (ε⁻¹ * τ)
    have hcancel : ∀ s : ℝ, ε * (ε⁻¹ * s) = s := fun s ↦ mul_inv_cancel_left₀ hε s
    refine ⟨?_, ?_⟩
    · have hcomp : HasDerivAt (fun s : ℝ ↦ x (ε * (ε⁻¹ * s)))
          (ε⁻¹ • f (x (ε * (ε⁻¹ * τ))) (y (ε * (ε⁻¹ * τ))) ε) τ := hX.scomp τ hscale
      simpa only [hcancel] using hcomp
    · have hcomp : HasDerivAt (fun s : ℝ ↦ y (ε * (ε⁻¹ * s)))
          (ε⁻¹ • (ε • g (x (ε * (ε⁻¹ * τ))) (y (ε * (ε⁻¹ * τ))) ε)) τ := hY.scomp τ hscale
      have hsmul : ε⁻¹ • (ε • g (x τ) (y τ) ε) = g (x τ) (y τ) ε := by
        rw [smul_smul, inv_mul_cancel₀ hε, one_smul]
      simpa only [hcancel, hsmul] using hcomp

/-! ### Slow Tangent Space and Reduced Slow Variational Matrix -/

/-- The reduced slow variational matrix `-C * A⁻¹ * B + D` governing tangent perturbations
along the critical manifold, where `A = ∇_x f`, `B = ∇_y f`, `C = ∇_x g`, and `D = ∇_y g`. -/
noncomputable def reducedSlowMatrix {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  -C * A⁻¹ * B + D

theorem reducedSlowMatrix_def {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    reducedSlowMatrix A B C D = -C * A⁻¹ * B + D :=
  rfl

/-- Elimination of fast tangent perturbations `δx` from the linearized differential-algebraic
slow subsystem `A *ᵥ δx + B *ᵥ δy = 0` and `δydot = C *ᵥ δx + D *ᵥ δy`. -/
theorem reducedSlow_variational {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A)
    (B : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    {δx : Fin m → ℝ} {δy δydot : Fin n → ℝ}
    (h1 : A *ᵥ δx + B *ᵥ δy = 0) (h2 : δydot = C *ᵥ δx + D *ᵥ δy) :
    δx = -(A⁻¹ * B) *ᵥ δy ∧ δydot = reducedSlowMatrix A B C D *ᵥ δy := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAx : A *ᵥ δx = -(B *ᵥ δy) := eq_neg_of_add_eq_zero_left h1
  have hδx : δx = -(A⁻¹ * B) *ᵥ δy := by
    calc
      δx = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ δx := (Matrix.one_mulVec δx).symm
      _ = (A⁻¹ * A) *ᵥ δx := by rw [Matrix.nonsing_inv_mul A hAdet]
      _ = A⁻¹ *ᵥ (A *ᵥ δx) := (Matrix.mulVec_mulVec δx A⁻¹ A).symm
      _ = A⁻¹ *ᵥ (-(B *ᵥ δy)) := by rw [hAx]
      _ = -(A⁻¹ *ᵥ (B *ᵥ δy)) := Matrix.mulVec_neg (B *ᵥ δy) A⁻¹
      _ = -((A⁻¹ * B) *ᵥ δy) := by rw [Matrix.mulVec_mulVec]
      _ = -(A⁻¹ * B) *ᵥ δy := (Matrix.neg_mulVec δy (A⁻¹ * B)).symm
  refine ⟨hδx, ?_⟩
  calc
    δydot = C *ᵥ (-(A⁻¹ * B) *ᵥ δy) + D *ᵥ δy := by rw [h2, hδx]
    _ = C *ᵥ (-((A⁻¹ * B) *ᵥ δy)) + D *ᵥ δy := by rw [Matrix.neg_mulVec]
    _ = -(C *ᵥ ((A⁻¹ * B) *ᵥ δy)) + D *ᵥ δy := by rw [Matrix.mulVec_neg]
    _ = -((C * (A⁻¹ * B)) *ᵥ δy) + D *ᵥ δy := by rw [Matrix.mulVec_mulVec]
    _ = (-C * A⁻¹ * B) *ᵥ δy + D *ᵥ δy := by
          rw [← Matrix.mul_assoc, ← Matrix.neg_mulVec, Matrix.neg_mul, Matrix.neg_mul]
    _ = reducedSlowMatrix A B C D *ᵥ δy := by
          rw [reducedSlowMatrix_def, Matrix.add_mulVec]

/-- Lift of a slow-variable perturbation `w ∈ ℝ^n` to the full phase space `ℝ^(m ⊕ n)` tangent
to the critical manifold: `w ↦ (-A⁻¹ B w, w)`. -/
noncomputable def liftSlowVec {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
  (WithLp.equiv 2 (Fin m ⊕ Fin n → ℝ)).symm
    (Sum.elim (-((A⁻¹ * B) *ᵥ w.ofLp)) w.ofLp)

@[simp, grind =]
theorem liftSlowVec_ofLp_inl {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (liftSlowVec A B w).ofLp (Sum.inl i) = (-((A⁻¹ * B) *ᵥ w.ofLp)) i := by
  simp [liftSlowVec]

@[simp, grind =]
theorem liftSlowVec_ofLp_inr {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (liftSlowVec A B w).ofLp (Sum.inr j) = w.ofLp j := by
  simp [liftSlowVec]

/-- Linear map lifting slow perturbations `w ∈ ℝ^n` to the slow tangent space in `ℝ^(m ⊕ n)`. -/
noncomputable def liftSlowLinear {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin n) where
  toFun := liftSlowVec A B
  map_add' w₁ w₂ := by
    ext x
    cases x with
    | inl i => simp [Matrix.mulVec_add, add_comm]
    | inr j => simp
  map_smul' c w := by
    ext x
    cases x with
    | inl i => simp [Matrix.mulVec_smul]
    | inr j => simp

@[simp, grind =]
theorem liftSlowLinear_apply {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    liftSlowLinear A B w = liftSlowVec A B w :=
  rfl

/-- The slow tangent lift `liftSlowLinear A B` is injective because projecting onto the slow
coordinates recovers `w`. -/
theorem liftSlowLinear_injective {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    Function.Injective (liftSlowLinear A B) := by
  intro w₁ w₂ h
  ext j
  have hj := congr_arg (fun z : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦ z.ofLp (Sum.inr j)) h
  simpa using hj

/-! ### Fast-Subsystem Block-Triangular Jacobian and Eigenspace Splitting -/

/-- Block-triangular Jacobian `J_f = [[A, B], [0, 0]]` of the singular-limit fast subsystem. -/
def fastSubsysJacobian {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks A B 0 0

theorem fastSubsysJacobian_def {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    fastSubsysJacobian A B = Matrix.fromBlocks A B 0 0 :=
  rfl

/-- Characteristic polynomial factorization of the block-triangular fast-subsystem Jacobian:
`det (η I - J_f) = det (η I - A) * η ^ n`. -/
theorem det_smul_sub_fastSubsysJacobian {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) :
    Matrix.det (η • (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) - fastSubsysJacobian A B) =
      Matrix.det (η • (1 : Matrix (Fin m) (Fin m) ℝ) - A) * η ^ n := by
  have hblock :
      η • (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) - fastSubsysJacobian A B =
        Matrix.fromBlocks (η • (1 : Matrix (Fin m) (Fin m) ℝ) - A) (-B) 0
          (η • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [fastSubsysJacobian_def, Matrix.one_apply]
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one,
    Fintype.card_fin, mul_one]

/-- Linear embedding `v ↦ (v, 0)` of fast-variable perturbations into `ℝ^(m ⊕ n)`. -/
def embedFastLinear (m n : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin n) where
  toFun v := (WithLp.equiv 2 (Fin m ⊕ Fin n → ℝ)).symm (Sum.elim v.ofLp 0)
  map_add' v₁ v₂ := by
    ext x
    cases x <;> simp
  map_smul' c v := by
    ext x
    cases x <;> simp

@[simp, grind =]
theorem embedFastLinear_ofLp_inl (m n : ℕ) (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (embedFastLinear m n v).ofLp (Sum.inl i) = v.ofLp i := by
  simp [embedFastLinear]

@[simp, grind =]
theorem embedFastLinear_ofLp_inr (m n : ℕ) (v : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    (embedFastLinear m n v).ofLp (Sum.inr j) = 0 := by
  simp [embedFastLinear]

/-- The fast embedding `embedFastLinear m n` is injective. -/
theorem embedFastLinear_injective (m n : ℕ) : Function.Injective (embedFastLinear m n) := by
  intro v₁ v₂ h
  ext i
  have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦ z.ofLp (Sum.inl i)) h
  simpa using hi

/-- The fast eigenspace `E_f = ℝ^m × {0}` inside `ℝ^(m ⊕ n)`. -/
def fastEigenspace (m n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin m ⊕ Fin n)) :=
  LinearMap.range (embedFastLinear m n)

/-- Action of the fast-subsystem Jacobian `J_f` on embedded fast perturbations `(v, 0)`:
`J_f (v, 0) = (A v, 0)`. -/
theorem fastSubsysJacobian_embedFast {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (fastSubsysJacobian A B).toEuclideanLin (embedFastLinear m n v) =
      embedFastLinear m n (A.toEuclideanLin v) := by
  ext x
  cases x with
  | inl i =>
      have hcomp : ((embedFastLinear m n v).ofLp ∘ Sum.inl) = v.ofLp := by
        ext k; simp
      have hcomp0 : ((embedFastLinear m n v).ofLp ∘ Sum.inr) = 0 := by
        ext k; simp
      simp [fastSubsysJacobian_def, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec, hcomp, hcomp0]
  | inr j =>
      simp [fastSubsysJacobian_def, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]

/-- `(v, 0)` is an eigenvector of `J_f` with eigenvalue `η` if and only if `v` is an eigenvector of
`A` with eigenvalue `η`. -/
theorem fast_eigenvector_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    (fastSubsysJacobian A B).toEuclideanLin (embedFastLinear m n v) =
        η • embedFastLinear m n v ↔
      A.toEuclideanLin v = η • v := by
  rw [fastSubsysJacobian_embedFast, ← (embedFastLinear m n).map_smul η v]
  exact (embedFastLinear_injective m n).eq_iff

/-- The fast eigenspace `E_f` has dimension `m`. -/
theorem finrank_fastEigenspace (m n : ℕ) : Module.finrank ℝ (fastEigenspace m n) = m := by
  rw [fastEigenspace, LinearMap.finrank_range_of_inj (embedFastLinear_injective m n),
    finrank_euclideanSpace_fin]

/-- The slow eigenspace `E_s = range (liftSlowLinear A B)` inside `ℝ^(m ⊕ n)`. -/
noncomputable def slowEigenspace {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m ⊕ Fin n)) :=
  LinearMap.range (liftSlowLinear A B)

/-- Every lifted slow vector `(-A⁻¹ B w, w)` lies in the kernel of `J_f` when `A` is invertible. -/
theorem fastSubsysJacobian_liftSlow_eq_zero {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A)
    (B : Matrix (Fin m) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    (fastSubsysJacobian A B).toEuclideanLin (liftSlowVec A B w) = 0 := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hmul : A *ᵥ (-((A⁻¹ * B) *ᵥ w.ofLp)) + B *ᵥ w.ofLp = 0 := by
    calc
      A *ᵥ (-((A⁻¹ * B) *ᵥ w.ofLp)) + B *ᵥ w.ofLp
          = -(A *ᵥ ((A⁻¹ * B) *ᵥ w.ofLp)) + B *ᵥ w.ofLp := by rw [Matrix.mulVec_neg]
      _ = -((A * (A⁻¹ * B)) *ᵥ w.ofLp) + B *ᵥ w.ofLp := by rw [Matrix.mulVec_mulVec]
      _ = -(((A * A⁻¹) * B) *ᵥ w.ofLp) + B *ᵥ w.ofLp := by rw [Matrix.mul_assoc]
      _ = -(B *ᵥ w.ofLp) + B *ᵥ w.ofLp := by rw [Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul]
      _ = 0 := neg_add_cancel _
  have hcomp_inl : ((liftSlowVec A B w).ofLp ∘ Sum.inl) = -((A⁻¹ * B) *ᵥ w.ofLp) := by
    ext i; simp
  have hcomp_inr : ((liftSlowVec A B w).ofLp ∘ Sum.inr) = w.ofLp := by
    ext j; simp
  ext x
  cases x with
  | inl i =>
      have hi := congr_fun hmul i
      simpa [fastSubsysJacobian_def, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec,
        hcomp_inl, hcomp_inr] using hi
  | inr j =>
      simp [fastSubsysJacobian_def, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]

/-- Under normal hyperbolicity (`IsUnit A`), the slow eigenspace `E_s` coincides with the kernel
of the fast-subsystem Jacobian `J_f`. -/
theorem slowEigenspace_eq_ker {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A) (B : Matrix (Fin m) (Fin n) ℝ) :
    slowEigenspace A B = LinearMap.ker (fastSubsysJacobian A B).toEuclideanLin := by
  apply le_antisymm
  · rintro z ⟨w, rfl⟩
    exact fastSubsysJacobian_liftSlow_eq_zero hA B w
  · intro z hz
    rw [LinearMap.mem_ker] at hz
    let δx : Fin m → ℝ := fun i ↦ z.ofLp (Sum.inl i)
    let δy : EuclideanSpace ℝ (Fin n) :=
      (WithLp.equiv 2 (Fin n → ℝ)).symm (fun j ↦ z.ofLp (Sum.inr j))
    have hcomp_inl : (z.ofLp ∘ Sum.inl) = δx := rfl
    have hcomp_inr : (z.ofLp ∘ Sum.inr) = δy.ofLp := by
      ext j; simp [δy]
    have h1 : A *ᵥ δx + B *ᵥ δy.ofLp = 0 := by
      ext i
      have hi := congr_arg (fun u : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦ u.ofLp (Sum.inl i)) hz
      simpa [fastSubsysJacobian_def, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec,
        hcomp_inl, hcomp_inr] using hi
    have hδx := (reducedSlow_variational hA B (0 : Matrix (Fin n) (Fin m) ℝ)
      (0 : Matrix (Fin n) (Fin n) ℝ) (δydot := 0) h1 (by simp)).1
    refine ⟨δy, ?_⟩
    ext x
    cases x with
    | inl i =>
        have hi := congr_fun hδx i
        rw [Matrix.neg_mulVec] at hi
        simp only [liftSlowLinear_apply, liftSlowVec_ofLp_inl]
        exact hi.symm
    | inr j =>
        simp [δy]

/-- The slow eigenspace `E_s` has dimension `n`. -/
theorem finrank_slowEigenspace {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    Module.finrank ℝ (slowEigenspace A B) = n := by
  rw [slowEigenspace, LinearMap.finrank_range_of_inj (liftSlowLinear_injective A B),
    finrank_euclideanSpace_fin]

/-! ### Direct-Sum Splitting and Transversality -/

/-- Every vector in `ℝ^(m ⊕ n)` decomposes as the sum of an embedded fast perturbation `(v, 0)`
and a lifted slow perturbation `(-A⁻¹ B w, w)`. -/
theorem eq_embedFast_add_liftSlow {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    ∃ (v : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)),
      z = embedFastLinear m n v + liftSlowLinear A B w := by
  let w : EuclideanSpace ℝ (Fin n) :=
    (WithLp.equiv 2 (Fin n → ℝ)).symm (fun j ↦ z.ofLp (Sum.inr j))
  let v : EuclideanSpace ℝ (Fin m) :=
    (WithLp.equiv 2 (Fin m → ℝ)).symm (fun i ↦ z.ofLp (Sum.inl i) + ((A⁻¹ * B) *ᵥ w.ofLp) i)
  refine ⟨v, w, ?_⟩
  ext x
  cases x with
  | inl i =>
      simp [v, w]
  | inr j =>
      simp [v, w]

/-- The fast eigenspace `E_f` and slow eigenspace `E_s` are complementary subspaces of
`ℝ^(m ⊕ n)`. -/
theorem isCompl_fastEigenspace_slowEigenspace {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    IsCompl (fastEigenspace m n) (slowEigenspace A B) := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff_inf_le]
    rintro z ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    have hw_zero : w = 0 := by
      ext j
      have hj := congr_arg (fun u : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦ u.ofLp (Sum.inr j))
        (hv.trans hw.symm)
      simpa using hj.symm
    rw [← hw, hw_zero, map_zero, Submodule.mem_bot]
  · rw [codisjoint_iff_le_sup]
    intro z _
    obtain ⟨v, w, rfl⟩ := eq_embedFast_add_liftSlow A B z
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨w, rfl⟩

private lemma angle_eq_zero_iff_of_ne_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {u v : V} (hu : u ≠ 0) :
    InnerProductGeometry.angle u v = 0 ↔ ∃ r : ℝ, 0 < r ∧ v = r • u :=
  ⟨fun h ↦ (InnerProductGeometry.angle_eq_zero_iff.mp h).2,
   fun h ↦ InnerProductGeometry.angle_eq_zero_iff.mpr ⟨hu, h⟩⟩

/-- Any nonzero fast tangent vector `u ∈ E_f` and nonzero slow tangent vector `v ∈ E_s` form a
strictly positive angle (transversality of fast and slow subspaces). -/
theorem pos_angle_fast_slow {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    {u v : EuclideanSpace ℝ (Fin m ⊕ Fin n)}
    (hu : u ∈ fastEigenspace m n) (hv : v ∈ slowEigenspace A B)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) :
    0 < InnerProductGeometry.angle u v := by
  refine lt_of_le_of_ne (InnerProductGeometry.angle_nonneg u v) (Ne.symm ?_)
  intro hangle
  rw [angle_eq_zero_iff_of_ne_zero hu₀] at hangle
  obtain ⟨r, _, hru⟩ := hangle
  have hv_fast : v ∈ fastEigenspace m n := hru ▸ (fastEigenspace m n).smul_mem r hu
  have hv_bot : v ∈ fastEigenspace m n ⊓ slowEigenspace A B := ⟨hv_fast, hv⟩
  rw [(isCompl_fastEigenspace_slowEigenspace A B).inf_eq_bot, Submodule.mem_bot] at hv_bot
  exact hv₀ hv_bot

end Papers.arxiv_2604_12869
