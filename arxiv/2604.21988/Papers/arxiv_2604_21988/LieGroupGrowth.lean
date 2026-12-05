module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Liu, Kaushik Bhattacharya, "Local
   growth laws determine global shape of molluscan shells", arXiv:2604.21988 (v1),
   https://arxiv.org/abs/2604.21988. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Conformal Lie Group Representation of Molluscan Shell Growth

This module formalizes the global conformal Lie group kinematics of molluscan shell morphogenesis
from Section 2 and Section 3 (eqs. (1)–(4) and eq. (10)) of Huan Liu and Kaushik Bhattacharya,
*Local growth laws determine global shape of molluscan shells* (`arXiv:2604.21988v1`).

## Main declarations

- `crossMatrix`, `crossLinear`: skew-symmetric operator $W = w \times (\cdot)$ on $\mathbb{R}^3$.
- `growthGenerator`, `growthAct`: Lie algebra generator $A = \log\lambda\, I + W$ (eq. (1)).
- `rotMatrix`, `rotAct`, `rotMatrix_eq_rodrigues`: one-parameter rotation group
  $R(t) = \exp(tW) \in \mathrm{SO}(3)$ and Rodrigues' rotation formula (eq. (3)).
- `conformalGrowthMatrix`, `conformalGrowthAct`: conformal Lie group
  $\mathcal{G} = \{\lambda^t R(t) : t \in \mathbb{R}\}$ and its conformal action (eq. (4)).
- `lieShellSurface`, `hasDerivAt_lieShellSurface_fst`: global shell surface
  $y(t,x) = \lambda^t R(t) y_0(x)$ solving $\partial_t y = A y$ (eqs. (2)–(3)).
- `hasDerivAt_lieShellSurface_rescaled`, `gompertzRescaling`: time reparametrization invariance
  $A_{\mathrm{new}} = \dot{f}(t) A$ and Gompertz growth rescaling (eq. (10)).
- `spirulidaeShell`, `patellidaeShell`: canonical Table 1 shell parameterizations.
-/

public section

open Filter Matrix Set Topology WithLp
open scoped EuclideanSpace Matrix Norms.Operator RealInnerProductSpace

namespace Papers.arxiv_2604_21988

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma inner_eq_dot (u v : ℝ³) : ⟪u, v⟫ = ofLp u ⬝ᵥ ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma matrix_eq_of_mulVec_ofLp {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ z : ℝ³, A *ᵥ ofLp z = B *ᵥ ofLp z) : A = B := by
  ext i j
  have hj := congrFun (h (EuclideanSpace.basisFun (Fin 3) ℝ j)) i
  have hbasis : ofLp (EuclideanSpace.basisFun (Fin 3) ℝ j) = Pi.single j (1 : ℝ) := by
    ext k
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply, eq_comm]
  simpa [hbasis, Matrix.mulVec_single] using hj

/-! ### 1. Skew-symmetric cross-product operator (`\ref{lie_algebra}`, eq. 1) -/

/-- The $3 \times 3$ skew-symmetric matrix $W = \mathbf{w} \times (\cdot)$ representing the
infinitesimal rotation about axis $\mathbf{w} \in \mathbb{R}^3$. -/
def crossMatrix (w : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, -(ofLp w 2), ofLp w 1],
    ![ofLp w 2, 0, -(ofLp w 0)],
    ![-(ofLp w 1), ofLp w 0, 0]]

/-- Definitional unfolding of `crossMatrix`. -/
theorem crossMatrix_def (w : ℝ³) :
    crossMatrix w =
      ![![0, -(ofLp w 2), ofLp w 1],
        ![ofLp w 2, 0, -(ofLp w 0)],
        ![-(ofLp w 1), ofLp w 0, 0]] := by rfl

/-- `crossMatrix` vanishes at the zero axis. -/
@[simp]
theorem crossMatrix_zero : crossMatrix 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [crossMatrix_def]

/-- Skew-symmetry of the cross-product matrix: $W^{\mathsf{T}} = -W$. -/
theorem crossMatrix_transpose (w : ℝ³) : (crossMatrix w)ᵀ = -crossMatrix w := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp [crossMatrix_def]

/-- The linear endomorphism $z \mapsto w \times z$ on $\mathbb{R}^3$. -/
def crossLinear (w : ℝ³) : ℝ³ →ₗ[ℝ] ℝ³ where
  toFun z := toLp 2 (ofLp w ⨯₃ ofLp z)
  map_add' x y := by
    have h := InnerProductGeometry.cross3_add_right w x y
    simpa only [InnerProductGeometry.cross3_def] using h
  map_smul' c x := by
    have h := InnerProductGeometry.cross3_smul_right c w x
    simpa only [InnerProductGeometry.cross3_def, RingHom.id_apply] using h

/-- Definitional unfolding of `crossLinear`. -/
theorem crossLinear_def (w : ℝ³) :
    (crossLinear w : ℝ³ → ℝ³) = fun z ↦ toLp 2 (ofLp w ⨯₃ ofLp z) := by rfl

/-- Pointwise evaluation of `crossLinear`. -/
@[simp]
theorem crossLinear_apply (w z : ℝ³) : crossLinear w z = toLp 2 (ofLp w ⨯₃ ofLp z) := by rfl

/-- Identification of `crossLinear w z` with `InnerProductGeometry.cross3 w z`. -/
theorem crossLinear_eq_cross3 (w z : ℝ³) :
    crossLinear w z = InnerProductGeometry.cross3 w z := by
  rw [crossLinear_apply, InnerProductGeometry.cross3_def]

/-- Matrix-vector action of `crossMatrix w` agrees with `crossLinear w`. -/
theorem crossMatrix_mulVec_ofLp (w z : ℝ³) :
    crossMatrix w *ᵥ ofLp z = ofLp (crossLinear w z) := by
  ext i
  fin_cases i <;> simp [crossMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    crossProduct] <;> ring

/-- Every vector is annihilated by its own cross-product operator. -/
theorem crossLinear_self (w : ℝ³) : crossLinear w w = 0 := by
  rw [crossLinear_eq_cross3, InnerProductGeometry.cross3_self]

/-- Orthogonality of $w \times z$ to $z$. -/
theorem inner_crossLinear_left (w z : ℝ³) : ⟪crossLinear w z, z⟫ = 0 := by
  rw [crossLinear_eq_cross3, InnerProductGeometry.inner_cross3_right_self]

/-- Jacobi / Lie-bracket identity $[W_u, W_v] z = W_{u \times v} z$. -/
theorem crossLinear_lie_bracket (u v z : ℝ³) :
    crossLinear u (crossLinear v z) - crossLinear v (crossLinear u z) =
      crossLinear (crossLinear u v) z := by
  simp only [crossLinear_eq_cross3]
  rw [InnerProductGeometry.cross3_cross3_right, InnerProductGeometry.cross3_cross3_right,
    InnerProductGeometry.cross3_cross3_left, real_inner_comm v u]
  abel

/-- Matrix commutator identity $[W_u, W_v] = W_{u \times v}$ in $\mathfrak{so}(3)$. -/
theorem crossMatrix_lie_bracket (u v : ℝ³) :
    crossMatrix u * crossMatrix v - crossMatrix v * crossMatrix u =
      crossMatrix (crossLinear u v) := by
  refine matrix_eq_of_mulVec_ofLp fun z ↦ ?_
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    crossMatrix_mulVec_ofLp, crossMatrix_mulVec_ofLp, crossMatrix_mulVec_ofLp,
    crossMatrix_mulVec_ofLp, crossMatrix_mulVec_ofLp, ← ofLp_sub, crossLinear_lie_bracket]

/-! ### 2. Conformal Lie algebra generator `A = log λ I + W` (`\ref{lie_algebra}`, eq. 1) -/

/-- The conformal Lie algebra matrix generator $\mathbf{A} = \log \lambda\, \mathbf{I} + \mathbf{W}$
from eq. (1). -/
def growthGenerator (lam : ℝ) (w : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.log lam • 1 + crossMatrix w

/-- Definitional unfolding of `growthGenerator`. -/
theorem growthGenerator_def (lam : ℝ) (w : ℝ³) :
    growthGenerator lam w = Real.log lam • 1 + crossMatrix w := by rfl

/-- Infinitesimal action $z \mapsto (\log \lambda)\, z + w \times z$ of the conformal Lie algebra
generator on $\mathbb{R}^3$. -/
def growthAct (lam : ℝ) (w : ℝ³) (z : ℝ³) : ℝ³ :=
  Real.log lam • z + crossLinear w z

/-- Definitional unfolding of `growthAct`. -/
theorem growthAct_def (lam : ℝ) (w : ℝ³) (z : ℝ³) :
    growthAct lam w z = Real.log lam • z + crossLinear w z := by rfl

/-- Matrix-vector action of `growthGenerator lam w` agrees with `growthAct lam w`. -/
theorem growthGenerator_mulVec_ofLp (lam : ℝ) (w z : ℝ³) :
    growthGenerator lam w *ᵥ ofLp z = ofLp (growthAct lam w z) := by
  rw [growthGenerator_def, add_mulVec, smul_mulVec, one_mulVec, crossMatrix_mulVec_ofLp,
    growthAct_def, ofLp_add, ofLp_smul]

/-! ### 3. One-parameter rotation group `R(t) = exp(tW)` (`\ref{seashell}`, eq. 3) -/

/-- The rotation matrix $\mathbf{R}(t) = \exp(t\mathbf{W})$ generated by $\mathbf{W}$. -/
def rotMatrix (w : ℝ³) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (t • crossMatrix w)

/-- Definitional unfolding of `rotMatrix`. -/
theorem rotMatrix_def (w : ℝ³) (t : ℝ) :
    rotMatrix w t = NormedSpace.exp (t • crossMatrix w) := by rfl

/-- At $t = 0$, the rotation matrix is the identity. -/
@[simp]
theorem rotMatrix_zero (w : ℝ³) : rotMatrix w 0 = 1 := by
  rw [rotMatrix_def, zero_smul, NormedSpace.exp_zero]

/-- For the zero axis $\mathbf{w} = 0$, the rotation matrix is identically the identity. -/
@[simp]
theorem rotMatrix_zero_axis (t : ℝ) : rotMatrix 0 t = 1 := by
  rw [rotMatrix_def, crossMatrix_zero, smul_zero, NormedSpace.exp_zero]

/-- One-parameter group composition law $\mathbf{R}(s + t) = \mathbf{R}(s)\mathbf{R}(t)$. -/
theorem rotMatrix_add (w : ℝ³) (s t : ℝ) :
    rotMatrix w (s + t) = rotMatrix w s * rotMatrix w t := by
  rw [rotMatrix_def, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left s).smul_right t)

/-- Transpose of $\mathbf{R}(t)$ equals $\mathbf{R}(-t)$. -/
theorem rotMatrix_transpose (w : ℝ³) (t : ℝ) : (rotMatrix w t)ᵀ = rotMatrix w (-t) := by
  rw [rotMatrix_def, ← Matrix.exp_transpose, transpose_smul, crossMatrix_transpose, smul_neg,
    ← neg_smul, rotMatrix_def]

/-- Orthogonality $\mathbf{R}(t)^{\mathsf{T}} \mathbf{R}(t) = \mathbf{I}$. -/
theorem rotMatrix_transpose_mul_self (w : ℝ³) (t : ℝ) :
    (rotMatrix w t)ᵀ * rotMatrix w t = 1 := by
  rw [rotMatrix_transpose, ← rotMatrix_add, neg_add_cancel, rotMatrix_zero]

/-- Orthogonality $\mathbf{R}(t) \mathbf{R}(t)^{\mathsf{T}} = \mathbf{I}$. -/
theorem rotMatrix_mul_transpose_self (w : ℝ³) (t : ℝ) :
    rotMatrix w t * (rotMatrix w t)ᵀ = 1 := by
  rw [rotMatrix_transpose, ← rotMatrix_add, add_neg_cancel, rotMatrix_zero]

/-- $\mathbf{R}(t)$ commutes with its infinitesimal generator $\mathbf{W}$. -/
theorem rotMatrix_commute_crossMatrix (w : ℝ³) (t : ℝ) :
    Commute (rotMatrix w t) (crossMatrix w) := by
  rw [rotMatrix_def]
  exact (((Commute.refl (crossMatrix w)).smul_left t)).exp_left

/-- Derivative of the rotation curve $\frac{d}{dt}\mathbf{R}(t) = \mathbf{R}(t)\mathbf{W}$. -/
theorem hasDerivAt_rotMatrix (w : ℝ³) (t : ℝ) :
    HasDerivAt (rotMatrix w) (rotMatrix w t * crossMatrix w) t :=
  hasDerivAt_exp_smul_const (crossMatrix w) t

/-- Left-multiplied derivative $\frac{d}{dt}\mathbf{R}(t) = \mathbf{W}\mathbf{R}(t)$. -/
theorem hasDerivAt_rotMatrix' (w : ℝ³) (t : ℝ) :
    HasDerivAt (rotMatrix w) (crossMatrix w * rotMatrix w t) t :=
  hasDerivAt_exp_smul_const' (crossMatrix w) t

/-- Orientation preservation $\det \mathbf{R}(t) = 1$ for all $t \in \mathbb{R}$. -/
theorem rotMatrix_det (w : ℝ³) (t : ℝ) : (rotMatrix w t).det = 1 := by
  have hsq : ∀ s : ℝ, (rotMatrix w s).det ^ 2 = 1 := fun s ↦ by
    simpa [Matrix.det_mul, Matrix.det_transpose, sq] using
      congrArg Matrix.det (rotMatrix_transpose_mul_self w s)
  have hd : Differentiable ℝ (rotMatrix w) := fun s ↦ (hasDerivAt_rotMatrix w s).differentiableAt
  have hcont : Continuous (fun s : ℝ ↦ (rotMatrix w s).det) := Continuous.matrix_det hd.continuous
  have h0 : (rotMatrix w 0).det = 1 := by simp
  rcases sq_eq_one_iff.mp (hsq t) with hpos | hneg
  · exact hpos
  · exfalso
    have hmem : (0 : ℝ) ∈ Set.Icc (rotMatrix w t).det (rotMatrix w 0).det :=
      ⟨by linarith, by linarith⟩
    obtain ⟨s, _, hs⟩ : ∃ s ∈ Set.Icc (min 0 t) (max 0 t), (rotMatrix w s).det = 0 := by
      rcases le_total 0 t with ht | ht
      · simpa [min_eq_left ht, max_eq_right ht] using
          intermediate_value_Icc' ht hcont.continuousOn hmem
      · simpa [min_eq_right ht, max_eq_left ht] using
          intermediate_value_Icc ht hcont.continuousOn hmem
    have := hsq s; rw [hs] at this; norm_num at this

private lemma inner_rotMatrix_mulVec (w : ℝ³) (t : ℝ) (x y : ℝ³) :
    ⟪toLp 2 (rotMatrix w t *ᵥ ofLp x), toLp 2 (rotMatrix w t *ᵥ ofLp y)⟫ = ⟪x, y⟫ := by
  rw [inner_eq_dot, inner_eq_dot, ofLp_toLp, ofLp_toLp, Matrix.dotProduct_mulVec,
    ← Matrix.transpose_transpose (rotMatrix w t), Matrix.vecMul_transpose,
    Matrix.transpose_transpose, Matrix.mulVec_mulVec, rotMatrix_transpose_mul_self, one_mulVec]

/-- The linear isometry equivalence $\mathbf{R}(t) : \mathbb{R}^3 \simeq_{\mathrm{li}} \mathbb{R}^3$
induced by `rotMatrix w t`. -/
def rotAct (w : ℝ³) (t : ℝ) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toFun z := toLp 2 (rotMatrix w t *ᵥ ofLp z)
  map_add' x y := by rw [ofLp_add, Matrix.mulVec_add, toLp_add]
  map_smul' c x := by rw [RingHom.id_apply, ofLp_smul, Matrix.mulVec_smul, toLp_smul]
  invFun z := toLp 2 ((rotMatrix w t)ᵀ *ᵥ ofLp z)
  left_inv z := by simp [Matrix.mulVec_mulVec, rotMatrix_transpose_mul_self]
  right_inv z := by simp [Matrix.mulVec_mulVec, rotMatrix_mul_transpose_self]
  norm_map' z := by
    have h := inner_rotMatrix_mulVec w t z z
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Pointwise evaluation of `rotAct`. -/
@[simp]
theorem rotAct_apply (w : ℝ³) (t : ℝ) (z : ℝ³) :
    rotAct w t z = toLp 2 (rotMatrix w t *ᵥ ofLp z) := by rfl

/-- Underlying coordinate vector of `rotAct w t z`. -/
theorem ofLp_rotAct (w : ℝ³) (t : ℝ) (z : ℝ³) :
    ofLp (rotAct w t z) = rotMatrix w t *ᵥ ofLp z := by rfl

/-- At $t = 0$, `rotAct w 0` is the identity. -/
theorem rotAct_zero (w : ℝ³) (z : ℝ³) : rotAct w 0 z = z := by ext i; simp

/-- For the zero axis $\mathbf{w} = 0$, `rotAct 0 t` is the identity. -/
theorem rotAct_zero_axis (t : ℝ) (z : ℝ³) : rotAct 0 t z = z := by ext i; simp

/-- One-parameter group composition for `rotAct`. -/
theorem rotAct_add (w : ℝ³) (s t : ℝ) (z : ℝ³) :
    rotAct w (s + t) z = rotAct w s (rotAct w t z) := by
  ext i; simp [rotMatrix_add, Matrix.mulVec_mulVec]

/-- `rotAct w t` preserves the Euclidean inner product. -/
theorem inner_rotAct (w : ℝ³) (t : ℝ) (x y : ℝ³) : ⟪rotAct w t x, rotAct w t y⟫ = ⟪x, y⟫ :=
  inner_rotMatrix_mulVec w t x y

/-- `rotAct w t` belongs to the special orthogonal group `TauCeti.specialOrthogonalGroup ℝ³`. -/
theorem rotAct_mem_specialOrthogonalGroup (w : ℝ³) (t : ℝ) :
    Unitary.linearIsometryEquiv.symm (rotAct w t) ∈ TauCeti.specialOrthogonalGroup ℝ³ := by
  rw [TauCeti.mem_specialOrthogonalGroup_iff, ContinuousLinearMap.det]
  have hlin :
      ((Unitary.linearIsometryEquiv.symm (rotAct w t) : ℝ³ →L[ℝ] ℝ³) : ℝ³ →ₗ[ℝ] ℝ³) =
        (rotAct w t).toLinearMap := by ext x i; simp
  rw [hlin]
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hmat : LinearMap.toMatrix e e (rotAct w t).toLinearMap = rotMatrix w t := by
    ext i j; simp [e, LinearMap.toMatrix_apply]
  rw [← LinearMap.det_toMatrix e, hmat, rotMatrix_det]

/-- Time derivative of `t ↦ rotAct w t z` is `crossLinear w (rotAct w t z)`. -/
theorem hasDerivAt_rotAct (w : ℝ³) (z : ℝ³) (t : ℝ) :
    HasDerivAt (fun s ↦ rotAct w s z) (crossLinear w (rotAct w t z)) t := by
  let L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ³ :=
    { toFun := fun M ↦ toLp 2 (M *ᵥ ofLp z)
      map_add' := fun A B ↦ by rw [add_mulVec, toLp_add]
      map_smul' := fun c A ↦ by rw [RingHom.id_apply, smul_mulVec, toLp_smul] }
  have hL : HasDerivAt (fun s ↦ L.toContinuousLinearMap (rotMatrix w s))
      (L.toContinuousLinearMap (crossMatrix w * rotMatrix w t)) t :=
    L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_rotMatrix' w t)
  refine hL.congr_deriv ?_
  ext i
  change ((crossMatrix w * rotMatrix w t) *ᵥ ofLp z) i = ofLp (crossLinear w (rotAct w t z)) i
  rw [← crossMatrix_mulVec_ofLp, ofLp_rotAct, Matrix.mulVec_mulVec]

/-- Minimal polynomial identity $W^3 = -W$ for a unit rotation axis $\|w\| = 1$. -/
theorem crossMatrix_pow_three_of_norm_eq_one {w : ℝ³} (hw : ‖w‖ = 1) :
    (crossMatrix w) ^ 3 = -crossMatrix w := by
  have hw_inner : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have hvec : ∀ z : ℝ³, crossLinear w (crossLinear w (crossLinear w z)) = -crossLinear w z := by
    intro z
    simp only [crossLinear_eq_cross3]
    rw [InnerProductGeometry.cross3_cross3_right, hw_inner, one_smul,
      InnerProductGeometry.inner_self_cross3, zero_smul, zero_sub]
  refine matrix_eq_of_mulVec_ofLp fun z ↦ ?_
  rw [pow_three, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    crossMatrix_mulVec_ofLp, crossMatrix_mulVec_ofLp, crossMatrix_mulVec_ofLp,
    ← ofLp_neg, hvec]

/-- **Rodrigues' rotation formula**: when $\|w\| = 1$, $\exp(tW) = I + \sin t\, W +
(1 - \cos t) W^2$, showing that $\mathbf{R}(t)$ is rotation through angle $t$ about $w$. -/
theorem rotMatrix_eq_rodrigues {w : ℝ³} (hw : ‖w‖ = 1) (t : ℝ) :
    rotMatrix w t =
      1 + Real.sin t • crossMatrix w + (1 - Real.cos t) • (crossMatrix w) ^ 2 := by
  let W := crossMatrix w
  have hW3 : W ^ 3 = -W := crossMatrix_pow_three_of_norm_eq_one hw
  let g : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s ↦ 1 + Real.sin s • W + (1 - Real.cos s) • W ^ 2
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (W * g s) s := by
    intro s
    have hc : HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u) (Real.sin s) s := by
      simpa using (Real.hasDerivAt_cos s).const_sub (1 : ℝ)
    refine (((hasDerivAt_const s (1 : Matrix (Fin 3) (Fin 3) ℝ)).add
      ((Real.hasDerivAt_sin s).smul_const W)).add (hc.smul_const (W ^ 2))).congr_deriv ?_
    have hW3' : W * W ^ 2 = -W := by rw [← pow_succ', hW3]
    simp only [g, mul_add, mul_one, Algebra.mul_smul_comm, ← sq, hW3', smul_neg]
    module
  let h : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ rotMatrix w (-s) * g s
  have hh_deriv : ∀ s : ℝ, HasDerivAt h 0 s := fun s ↦ by
    have hneg := HasDerivAt.scomp s (hasDerivAt_rotMatrix w (-s)) (hasDerivAt_neg s)
    refine (hneg.mul (hg_deriv s)).congr_deriv ?_; simp [W, mul_assoc]
  have hh_const : h t = h 0 := by
    refine (convex_univ).is_const_of_fderivWithin_eq_zero
      (fun s _ ↦ (hh_deriv s).differentiableAt.differentiableWithinAt) (fun s _ ↦ ?_)
      (Set.mem_univ t) (Set.mem_univ 0)
    rw [fderivWithin_univ]; ext; simp [(hh_deriv s).deriv]
  have hh0 : h 0 = 1 := by simp [h, g]
  rw [hh0] at hh_const
  calc rotMatrix w t = rotMatrix w t * (rotMatrix w (-t) * g t) := by
        change rotMatrix w t = rotMatrix w t * h t; rw [hh_const, mul_one]
    _ = (rotMatrix w t * rotMatrix w (-t)) * g t := (mul_assoc _ _ _).symm
    _ = g t := by rw [← rotMatrix_add, add_neg_cancel, rotMatrix_zero, one_mul]

/-! ### 4. Conformal Lie group `\mathcal{G} = \{ \lambda^t R(t) : t \in \mathbb{R} \}` (eq. 4) -/

/-- Matrix representation $\lambda^t \mathbf{R}(t)$ of an element of the conformal Lie group
$\mathcal{G}$ (eq. (4)). -/
def conformalGrowthMatrix (lam : ℝ) (w : ℝ³) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (lam ^ t) • rotMatrix w t

/-- Definitional unfolding of `conformalGrowthMatrix`. -/
theorem conformalGrowthMatrix_def (lam : ℝ) (w : ℝ³) (t : ℝ) :
    conformalGrowthMatrix lam w t = (lam ^ t) • rotMatrix w t := by rfl

/-- Group action $\lambda^t \mathbf{R}(t) z$ of the conformal Lie group $\mathcal{G}$ on
$\mathbb{R}^3$ (eq. (4)). -/
def conformalGrowthAct (lam : ℝ) (w : ℝ³) (t : ℝ) (z : ℝ³) : ℝ³ :=
  (lam ^ t) • rotAct w t z

/-- Definitional unfolding of `conformalGrowthAct`. -/
theorem conformalGrowthAct_def (lam : ℝ) (w : ℝ³) (t : ℝ) (z : ℝ³) :
    conformalGrowthAct lam w t z = (lam ^ t) • rotAct w t z := by rfl

/-- Identity element $t = 0$ acts trivially on $\mathbb{R}^3$. -/
@[simp]
theorem conformalGrowthAct_zero (lam : ℝ) (w : ℝ³) (z : ℝ³) :
    conformalGrowthAct lam w 0 z = z := by simp [conformalGrowthAct_def]

/-- One-parameter group action law for $\lambda > 0$:
$\lambda^{s+t}\mathbf{R}(s+t)z = \lambda^s\mathbf{R}(s)(\lambda^t\mathbf{R}(t)z)$. -/
theorem conformalGrowthAct_add {lam : ℝ} (hlam : 0 < lam) (w : ℝ³) (s t : ℝ) (z : ℝ³) :
    conformalGrowthAct lam w (s + t) z =
      conformalGrowthAct lam w s (conformalGrowthAct lam w t z) := by
  simp only [conformalGrowthAct_def, Real.rpow_add hlam, rotAct_add, map_smul, mul_smul]

/-- **Conformality** of the group action $\mathcal{G}$: inner products scale uniformly by
$\lambda^{2t}$ for $\lambda > 0$. -/
theorem inner_conformalGrowthAct {lam : ℝ} (hlam : 0 < lam) (w : ℝ³) (t : ℝ) (x y : ℝ³) :
    ⟪conformalGrowthAct lam w t x, conformalGrowthAct lam w t y⟫ = lam ^ (2 * t) * ⟪x, y⟫ := by
  simp only [conformalGrowthAct_def, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, inner_rotAct]
  rw [← mul_assoc, ← Real.rpow_add hlam, two_mul]

/-- Euclidean norms scale by $\lambda^t$ under `conformalGrowthAct lam w t` for $\lambda > 0$. -/
theorem norm_conformalGrowthAct {lam : ℝ} (hlam : 0 < lam) (w : ℝ³) (t : ℝ) (z : ℝ³) :
    ‖conformalGrowthAct lam w t z‖ = lam ^ t * ‖z‖ := by
  rw [conformalGrowthAct_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le t),
    LinearIsometryEquiv.norm_map]

/-- Time derivative of the conformal group orbit $t \mapsto \lambda^t \mathbf{R}(t) z$ equals
$\mathbf{A}(\lambda^t \mathbf{R}(t) z)$ for $\lambda > 0$ (eqs. (1)–(3)). -/
theorem hasDerivAt_conformalGrowthAct {lam : ℝ} (hlam : 0 < lam) (w : ℝ³) (z : ℝ³) (t : ℝ) :
    HasDerivAt (fun s ↦ conformalGrowthAct lam w s z)
      (growthAct lam w (conformalGrowthAct lam w t z)) t := by
  have hrpow : HasDerivAt (fun s : ℝ ↦ lam ^ s) (lam ^ t * Real.log lam) t :=
    (Real.hasStrictDerivAt_const_rpow hlam t).hasDerivAt
  refine (hrpow.smul (hasDerivAt_rotAct w z t)).congr_deriv ?_
  rw [growthAct_def, conformalGrowthAct_def, map_smul, smul_smul,
    mul_comm (lam ^ t) (Real.log lam), add_comm]

/-! ### 5. Global shell surface `y(t,x) = λ^t R(t) y_0(x)` & evolution PDE (eqs. 2–3) -/

/-- The global shell surface $\mathbf{y}(t, x) = \lambda^t \mathbf{R}(t) \mathbf{y}_0(x)$
parametrized by $(t, x) \in \mathbb{R}^2$ (eq. (3)). -/
def lieShellSurface (lam : ℝ) (w : ℝ³) (y0 : ℝ → ℝ³) (p : ℝ²) : ℝ³ :=
  conformalGrowthAct lam w (p 0) (y0 (p 1))

/-- Definitional unfolding of `lieShellSurface`. -/
theorem lieShellSurface_def (lam : ℝ) (w : ℝ³) (y0 : ℝ → ℝ³) (p : ℝ²) :
    lieShellSurface lam w y0 p = conformalGrowthAct lam w (p 0) (y0 (p 1)) := by rfl

/-- Evaluation of `lieShellSurface` on $(t, x) \in \mathbb{R}^2$. -/
@[simp]
theorem lieShellSurface_apply (lam : ℝ) (w : ℝ³) (y0 : ℝ → ℝ³) (t x : ℝ) :
    lieShellSurface lam w y0 (toLp 2 ![t, x]) = conformalGrowthAct lam w t (y0 x) := by rfl

/-- Initial condition $\mathbf{y}(0, x) = \mathbf{y}_0(x)$ at $t = 0$. -/
theorem lieShellSurface_zero (lam : ℝ) (w : ℝ³) (y0 : ℝ → ℝ³) (x : ℝ) :
    lieShellSurface lam w y0 (toLp 2 ![0, x]) = y0 x := by simp

/-- Evolution PDE $\frac{\partial \mathbf{y}(t, x)}{\partial t} = \mathbf{A}\mathbf{y}(t, x)$
for $\lambda > 0$ (eq. (2)). -/
theorem hasDerivAt_lieShellSurface_fst {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    (y0 : ℝ → ℝ³) (t x : ℝ) :
    HasDerivAt (fun s ↦ lieShellSurface lam w y0 (toLp 2 ![s, x]))
      (growthAct lam w (lieShellSurface lam w y0 (toLp 2 ![t, x]))) t :=
  hasDerivAt_conformalGrowthAct hlam w (y0 x) t

/-- Lateral tangent $\frac{\partial \mathbf{y}(t, x)}{\partial x} =
\lambda^t \mathbf{R}(t) \mathbf{y}_0'(x)$ along the growing aperture edge. -/
theorem hasDerivAt_lieShellSurface_snd (lam : ℝ) (w : ℝ³) {y0 : ℝ → ℝ³} {y0' : ℝ³} {x : ℝ}
    (hy0 : HasDerivAt y0 y0' x) (t : ℝ) :
    HasDerivAt (fun x' ↦ lieShellSurface lam w y0 (toLp 2 ![t, x']))
      (conformalGrowthAct lam w t y0') x := by
  let L : ℝ³ →ₗ[ℝ] ℝ³ := (lam ^ t) • (rotAct w t).toLinearMap
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hy0

/-! ### 6. Time reparametrization invariance & Gompertz law (eq. 10) -/

/-- **Time reparametrization invariance**: under $t \mapsto f(t)$, the reparametrized shell
surface $\tilde{\mathbf{y}}(t, x) = \lambda^{f(t)} \mathbf{R}(f(t)) \mathbf{y}_0(x)$ satisfies
$\partial_t \tilde{\mathbf{y}} = \dot{f}(t) \mathbf{A} \tilde{\mathbf{y}}$ with rescaled Lie
algebra generator $\mathbf{A}_{\mathrm{new}} = \dot{f}(t) \mathbf{A}$. -/
theorem hasDerivAt_lieShellSurface_rescaled {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    (y0 : ℝ → ℝ³) {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) (x : ℝ) :
    HasDerivAt (fun s ↦ lieShellSurface lam w y0 (toLp 2 ![f s, x]))
      (f' • growthAct lam w (lieShellSurface lam w y0 (toLp 2 ![f t, x]))) t := by
  have hcomp := HasDerivAt.scomp t (hasDerivAt_lieShellSurface_fst hlam w y0 (f t) x) hf
  simpa [Function.comp_def, smul_comm] using hcomp

/-- Gompertz temporal rescaling function $f(t) = -\frac{c}{\log \lambda} \lambda^{-t}$ producing
the exponentially decelerating growth rate $\dot{f}(t) = c / \lambda^t$ in eq. (10). -/
def gompertzRescaling (lam c t : ℝ) : ℝ :=
  -(c / Real.log lam) * lam ^ (-t)

/-- Definitional unfolding of `gompertzRescaling`. -/
theorem gompertzRescaling_def (lam c t : ℝ) :
    gompertzRescaling lam c t = -(c / Real.log lam) * lam ^ (-t) := by rfl

/-- Time derivative $\dot{f}(t) = c / \lambda^t$ of the Gompertz rescaling for $\lambda > 0$,
$\lambda \neq 1$. -/
theorem hasDerivAt_gompertzRescaling {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1) (c t : ℝ) :
    HasDerivAt (gompertzRescaling lam c) (c / lam ^ t) t := by
  have hlog : Real.log lam ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hlam hlam1
  have hrpow : HasDerivAt (fun s : ℝ ↦ lam ^ (-s)) (-(lam ^ (-t) * Real.log lam)) t := by
    have hc := HasDerivAt.comp t
      (Real.hasStrictDerivAt_const_rpow hlam (-t)).hasDerivAt (hasDerivAt_neg t)
    simpa [Function.comp_def] using hc
  refine (hrpow.const_mul (-(c / Real.log lam))).congr_deriv ?_
  rw [Real.rpow_neg hlam.le]
  field_simp [hlog]

/-- Reparametrized evolution PDE under Gompertz growth rescaling (eq. (10)):
$\partial_t \mathbf{y}(f(t), x) = \frac{c}{\lambda^t} \mathbf{A} \mathbf{y}(f(t), x)$. -/
theorem hasDerivAt_lieShellSurface_gompertz {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1)
    (w : ℝ³) (y0 : ℝ → ℝ³) (c t x : ℝ) :
    HasDerivAt (fun s ↦ lieShellSurface lam w y0 (toLp 2 ![gompertzRescaling lam c s, x]))
      ((c / lam ^ t) •
        growthAct lam w (lieShellSurface lam w y0 (toLp 2 ![gompertzRescaling lam c t, x]))) t :=
  hasDerivAt_lieShellSurface_rescaled hlam w y0 (hasDerivAt_gompertzRescaling hlam hlam1 c t) x

/-! ### 7. Canonical Table 1 (`tab:param`) shell family instantiations -/

/-- Canonical Table 1 rotation axis $\mathbf{w} = (0, 1, 0) \in \mathbb{R}^3$. -/
def tableRotationAxis : ℝ³ := toLp 2 ![0, 1, 0]

/-- Definitional unfolding of `tableRotationAxis`. -/
theorem tableRotationAxis_def : tableRotationAxis = toLp 2 ![0, 1, 0] := by rfl

/-- `tableRotationAxis` is a unit vector in $\mathbb{R}^3$, so `rotMatrix_eq_rodrigues`
applies to all Table 1 non-degenerate families. -/
theorem norm_tableRotationAxis : ‖tableRotationAxis‖ = 1 := by
  have h : ‖tableRotationAxis‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
    simp [tableRotationAxis_def, dotProduct, Fin.sum_univ_three]
  exact (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg tableRotationAxis])

/-- Initial seed aperture $\mathbf{y}_0(x) = (\sin x - 2.1)\hat{\mathbf{e}}_1 +
\cos x\,\hat{\mathbf{e}}_2 + 0.5\hat{\mathbf{e}}_3$ for *Spirulidae* (Table 1). -/
def spirulidaeSeed (x : ℝ) : ℝ³ := toLp 2 ![Real.sin x - 2.1, Real.cos x, 0.5]

/-- Definitional unfolding of `spirulidaeSeed`. -/
theorem spirulidaeSeed_def (x : ℝ) :
    spirulidaeSeed x = toLp 2 ![Real.sin x - 2.1, Real.cos x, 0.5] := by rfl

/-- Global shell surface for *Spirulidae* ($\lambda = 1.2$, $\mathbf{w} = (0, 1, 0)$, Table 1). -/
def spirulidaeShell (p : ℝ²) : ℝ³ := lieShellSurface 1.2 tableRotationAxis spirulidaeSeed p

/-- Definitional unfolding of `spirulidaeShell`. -/
theorem spirulidaeShell_def (p : ℝ²) :
    spirulidaeShell p = lieShellSurface 1.2 tableRotationAxis spirulidaeSeed p := by rfl

/-- *Spirulidae* starts at `spirulidaeSeed` at $t = 0$. -/
@[simp]
theorem spirulidaeShell_zero_time (x : ℝ) :
    spirulidaeShell (toLp 2 ![0, x]) = spirulidaeSeed x := by
  simp [spirulidaeShell_def]

/-- *Spirulidae* satisfies the global growth evolution PDE
$\partial_t \mathbf{y} = \mathbf{A}\mathbf{y}$. -/
theorem hasDerivAt_spirulidaeShell_fst (t x : ℝ) :
    HasDerivAt (fun s ↦ spirulidaeShell (toLp 2 ![s, x]))
      (growthAct 1.2 tableRotationAxis (spirulidaeShell (toLp 2 ![t, x]))) t :=
  hasDerivAt_lieShellSurface_fst (by norm_num) tableRotationAxis spirulidaeSeed t x

/-- Initial seed aperture $\mathbf{y}_0(x) = \sin x\,\hat{\mathbf{e}}_1 +
1.25 \cos x\,\hat{\mathbf{e}}_2 + (0.03 \sin 20x - 1.4)\hat{\mathbf{e}}_3$ for *Patellidae*
(Table 1). -/
def patellidaeSeed (x : ℝ) : ℝ³ :=
  toLp 2 ![Real.sin x, 1.25 * Real.cos x, 0.03 * Real.sin (20 * x) - 1.4]

/-- Definitional unfolding of `patellidaeSeed`. -/
theorem patellidaeSeed_def (x : ℝ) :
    patellidaeSeed x =
      toLp 2 ![Real.sin x, 1.25 * Real.cos x, 0.03 * Real.sin (20 * x) - 1.4] := by rfl

/-- Global shell surface for *Patellidae* ($\lambda = 1.1$, $\mathbf{w} = 0$, Table 1). -/
def patellidaeShell (p : ℝ²) : ℝ³ := lieShellSurface 1.1 0 patellidaeSeed p

/-- Definitional unfolding of `patellidaeShell`. -/
theorem patellidaeShell_def (p : ℝ²) :
    patellidaeShell p = lieShellSurface 1.1 0 patellidaeSeed p := by rfl

/-- Footnote 1 of Table 1: for *Patellidae* ($\mathbf{w} = 0$), the shell surface degenerates to
pure radial dilation $\mathbf{y}(t, x) = \lambda^t \mathbf{y}_0(x)$. -/
theorem patellidaeShell_eq_pure_dilation (t x : ℝ) :
    patellidaeShell (toLp 2 ![t, x]) = ((1.1 : ℝ) ^ t) • patellidaeSeed x := by
  simp [patellidaeShell_def, conformalGrowthAct_def]

end

end Papers.arxiv_2604_21988
