module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily Ilin, Jingwei Hu, "A Neural
   Score-Based Particle Method for the Vlasov-Maxwell-Landau System", arXiv:2603.25832 (v1),
   https://arxiv.org/abs/2603.25832v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

/-!
# Landau Collision Kernel, 3D Cross Product, and Degree-1 B-Spline Hat Kernel

Foundational finite-dimensional linear algebra, Euclidean vector calculus, and spatial kernel
primitives for the Vlasov--Maxwell--Landau (VML) system and its particle-in-cell (PIC)
discretization on $\mathbb{R}^d$:
1. The 3D Euclidean cross product on `EuclideanSpace ℝ (Fin 3)` used in the Lorentz force
   $E + v \times B$ and Maxwell curl identities, including cyclic inner-product invariance.
2. The Landau orthogonal projection matrix $\Pi(z) = I_d - z z^\top / \|z\|^2$ (with $\Pi(0) = 0$)
   and the Landau collision kernel $A(z) = \|z\|^{\gamma + 2} \Pi(z)$ acting on
   `EuclideanSpace ℝ (Fin d)`, together with evenness, symmetry, linearity, radial annihilation
   $A(z) z = 0$, positive semidefiniteness $\langle y, A(z) y \rangle \ge 0$, and the exact
   null-space characterization $\langle y, A(z) y \rangle = 0 \iff y \in \mathbb{R} z$ for
   $z \neq 0$.
3. The degree-1 B-spline hat kernel $\psi_\eta(x) = \eta^{-1} \max(1 - |x|/\eta, 0)$ used for
   spatial localization of binary particle collisions and PIC grid deposition/interpolation.

## Main declarations
* `cross3`, `cross3_def`, `cross3_apply_zero`, `cross3_apply_one`, `cross3_apply_two`,
  `cross3_self`, `cross3_anticomm`, `cross3_zero_left`, `cross3_zero_right`,
  `inner_cross3_left`, `inner_cross3_right`, `inner_cross3_swap`
* `landauProjMatrix`, `landauProjMatrix_def`, `landauProjMatrix_zero`, `landauProjMatrix_neg`,
  `landauProjMatrix_transpose`, `landauProjMatrix_mulVec_self`, `landauProjMatrix_mul_self`
* `landauKernelMatrix`, `landauKernelMatrix_def`, `landauKernelMatrix_zero`,
  `landauKernelMatrix_neg`, `landauKernelMatrix_transpose`
* `landauKernelApply`, `landauKernelApply_def`, `landauKernelApply_eq`,
  `landauKernelApply_neg`, `landauKernelApply_zero_left`, `landauKernelApply_zero_right`,
  `landauKernelApply_self`, `landauKernelApply_add`, `landauKernelApply_smul`,
  `landauKernelApply_sub`, `inner_landauKernelApply_symm`, `inner_landauKernelApply_self_left`,
  `inner_landauKernelApply_self_right`, `inner_landauKernelApply_eq`,
  `inner_landauKernelApply_nonneg`, `inner_landauKernelApply_eq_zero_iff`,
  `landauKernelApply_eq_zero_iff`
* `hatKernel`, `hatKernel_def`, `hatKernel_nonneg`, `hatKernel_neg`, `hatKernel_zero`,
  `hatKernel_eq_zero_of_le`, `hatKernel_pos_iff`, `hatKernel_le_inv`, `hatKernel_anti_abs`,
  `hatKernel_sub_symm`

## Source correspondence
* Reference: V. Ilin and J. Hu, `arXiv:2603.25832v1`, `sections/background-method.tex`.
* `\eqref{eq:vlasov}` — 3D Euclidean cross product `cross3` in the Lorentz force $E + v \times B$.
* `\eqref{eq:landau}` — Landau projection matrix `landauProjMatrix`, Landau collision kernel
  matrix `landauKernelMatrix`, and vector action `landauKernelApply`.
* `\eqref{eq:zA_zero}` — radial annihilation `landauKernelApply_self`,
  `inner_landauKernelApply_self_left`, `inner_landauKernelApply_self_right`, symmetry
  `inner_landauKernelApply_symm`, positive semidefiniteness `inner_landauKernelApply_nonneg`,
  and exact null-space characterization `inner_landauKernelApply_eq_zero_iff`.
* `\eqref{eq:hat_kernel}` — degree-1 B-spline hat kernel `hatKernel` and its nonnegativity,
  symmetry, peak value, support vanishing, and positivity characterization.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2603_25832

open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### 1. Three-dimensional Euclidean cross product -/

section CrossProduct

/-- Euclidean 3D cross product $a \times b$ on `EuclideanSpace ℝ (Fin 3)`, wrapping
`TauCeti.PDE.crossProduct3D`. -/
def cross3 (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  PaperLib.PDE.crossProduct3D a b

/-- Definitional unfolding of `cross3`. -/
lemma cross3_def (a b : EuclideanSpace ℝ (Fin 3)) :
    cross3 a b = PaperLib.PDE.crossProduct3D a b := rfl

/-- Zeroth coordinate $(a \times b)_0 = a_1 b_2 - a_2 b_1$ of `cross3`. -/
@[simp] lemma cross3_apply_zero (a b : EuclideanSpace ℝ (Fin 3)) :
    cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := by
  simp [cross3_def, PaperLib.PDE.crossProduct3D_def, crossProduct]

/-- First coordinate $(a \times b)_1 = a_2 b_0 - a_0 b_2$ of `cross3`. -/
@[simp] lemma cross3_apply_one (a b : EuclideanSpace ℝ (Fin 3)) :
    cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := by
  simp [cross3_def, PaperLib.PDE.crossProduct3D_def, crossProduct]

/-- Second coordinate $(a \times b)_2 = a_0 b_1 - a_1 b_0$ of `cross3`. -/
@[simp] lemma cross3_apply_two (a b : EuclideanSpace ℝ (Fin 3)) :
    cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [cross3_def, PaperLib.PDE.crossProduct3D_def, crossProduct]

/-- Self cross product vanishes: $a \times a = 0$. -/
@[simp] lemma cross3_self (a : EuclideanSpace ℝ (Fin 3)) : cross3 a a = 0 := by
  ext i; fin_cases i <;> simp <;> ring

/-- Antisymmetry of the 3D cross product: $-(a \times b) = b \times a$. -/
lemma cross3_anticomm (a b : EuclideanSpace ℝ (Fin 3)) : -cross3 a b = cross3 b a := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left zero identity $0 \times b = 0$ for `cross3`. -/
@[simp] lemma cross3_zero_left (b : EuclideanSpace ℝ (Fin 3)) : cross3 0 b = 0 := by
  ext i; fin_cases i <;> simp

/-- Right zero identity $a \times 0 = 0$ for `cross3`. -/
@[simp] lemma cross3_zero_right (a : EuclideanSpace ℝ (Fin 3)) : cross3 a 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Left additivity $(a_1 + a_2) \times b = a_1 \times b + a_2 \times b$ for `cross3`. -/
lemma cross3_add_left (a₁ a₂ b : EuclideanSpace ℝ (Fin 3)) :
    cross3 (a₁ + a₂) b = cross3 a₁ b + cross3 a₂ b := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right additivity $a \times (b_1 + b_2) = a \times b_1 + a \times b_2$ for `cross3`. -/
lemma cross3_add_right (a b₁ b₂ : EuclideanSpace ℝ (Fin 3)) :
    cross3 a (b₁ + b₂) = cross3 a b₁ + cross3 a b₂ := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left scalar multiplication $(c \cdot a) \times b = c \cdot (a \times b)$ for `cross3`. -/
lemma cross3_smul_left (c : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    cross3 (c • a) b = c • cross3 a b := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right scalar multiplication $a \times (c \cdot b) = c \cdot (a \times b)$ for `cross3`. -/
lemma cross3_smul_right (c : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    cross3 a (c • b) = c • cross3 a b := by
  ext i; fin_cases i <;> simp <;> ring

/-- Orthogonality of $a \times b$ to its first argument: $\langle a, a \times b \rangle = 0$. -/
@[simp] lemma inner_cross3_left (a b : EuclideanSpace ℝ (Fin 3)) : ⟪a, cross3 a b⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, cross3_apply_zero, cross3_apply_one,
    cross3_apply_two]
  ring

/-- Orthogonality of $a \times b$ to its second argument: $\langle b, a \times b \rangle = 0$. -/
@[simp] lemma inner_cross3_right (a b : EuclideanSpace ℝ (Fin 3)) : ⟪b, cross3 a b⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, cross3_apply_zero, cross3_apply_one,
    cross3_apply_two]
  ring

/-- Scalar triple product cyclic swap
$\langle v \times B, b \rangle = \langle v, B \times b \rangle$ used in Vlasov--Maxwell
polynomial matching. -/
lemma inner_cross3_swap (v B b : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 v B, b⟫_ℝ = ⟪v, cross3 B b⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, cross3_apply_zero, cross3_apply_one,
    cross3_apply_two]
  ring

end CrossProduct

/-! ### 2. Landau projection matrix and collision kernel -/

section LandauKernel

/-- Orthogonal projection matrix $\Pi(z) = I_d - \|z\|^{-2} z z^\top$ onto the hyperplane
orthogonal to $z \in \mathbb{R}^d$, extended by $\Pi(0) = 0$. -/
def landauProjMatrix {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  if z = 0 then 0 else
    (1 : Matrix (Fin d) (Fin d) ℝ) -
      (‖z‖ ^ 2)⁻¹ • Matrix.vecMulVec (WithLp.ofLp z) (WithLp.ofLp z)

/-- Definitional unfolding of `landauProjMatrix`. -/
lemma landauProjMatrix_def {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    landauProjMatrix z =
      if z = 0 then 0 else
        (1 : Matrix (Fin d) (Fin d) ℝ) -
          (‖z‖ ^ 2)⁻¹ • Matrix.vecMulVec (WithLp.ofLp z) (WithLp.ofLp z) := rfl

/-- Evaluation of `landauProjMatrix` at the zero vector. -/
@[simp] lemma landauProjMatrix_zero {d : ℕ} :
    landauProjMatrix (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [landauProjMatrix]

/-- Explicit matrix formula for `landauProjMatrix z` when $z \neq 0$. -/
lemma landauProjMatrix_of_ne_zero {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    landauProjMatrix z =
      (1 : Matrix (Fin d) (Fin d) ℝ) -
        (‖z‖ ^ 2)⁻¹ • Matrix.vecMulVec (WithLp.ofLp z) (WithLp.ofLp z) := by
  simp [landauProjMatrix, hz]

/-- Entrywise formula for `landauProjMatrix z`. -/
lemma landauProjMatrix_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    landauProjMatrix z i j =
      if z = 0 then 0 else (if i = j then 1 else 0) - (‖z‖ ^ 2)⁻¹ * (z i * z j) := by
  by_cases hz : z = 0
  · subst hz; simp
  · simp [landauProjMatrix_of_ne_zero hz, hz, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- Evenness of the Landau projection matrix: $\Pi(-z) = \Pi(z)$. -/
@[simp] lemma landauProjMatrix_neg {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    landauProjMatrix (-z) = landauProjMatrix z := by
  ext i j
  rw [landauProjMatrix_apply, landauProjMatrix_apply]
  by_cases hz : z = 0
  · subst hz; simp
  · have hneg : -z ≠ 0 := neg_ne_zero.mpr hz
    simp only [hneg, hz, ↓reduceIte, norm_neg, PiLp.neg_apply, neg_mul_neg]

/-- Symmetry of the Landau projection matrix: $\Pi(z)^\top = \Pi(z)$. -/
@[simp] lemma landauProjMatrix_transpose {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    (landauProjMatrix z)ᵀ = landauProjMatrix z := by
  ext i j
  rw [Matrix.transpose_apply, landauProjMatrix_apply, landauProjMatrix_apply]
  by_cases hz : z = 0
  · subst hz; simp
  · simp only [hz, ↓reduceIte, eq_comm, mul_comm (z j) (z i)]

/-- Right annihilation $\Pi(z) z = 0$ of the Landau projection matrix. -/
lemma landauProjMatrix_mulVec_self {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    landauProjMatrix z *ᵥ WithLp.ofLp z = 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  by_cases hz : z = 0
  · subst hz; simp
  · have hnorm_ne : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    have hsum_sq : ∑ j : Fin d, z j * z j = ‖z‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    simp only [landauProjMatrix_apply, hz, ↓reduceIte, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, Pi.zero_apply]
    have hpull : ∑ j : Fin d, (‖z‖ ^ 2)⁻¹ * (z i * z j) * z j =
        (‖z‖ ^ 2)⁻¹ * z i * ∑ j : Fin d, z j * z j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull, hsum_sq, mul_assoc ((‖z‖ ^ 2)⁻¹), mul_comm (z i), ← mul_assoc ((‖z‖ ^ 2)⁻¹),
      inv_mul_cancel₀ hnorm_ne, one_mul, sub_self]

/-- Idempotence $\Pi(z)^2 = \Pi(z)$ of the Landau projection matrix. -/
lemma landauProjMatrix_mul_self {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    landauProjMatrix z * landauProjMatrix z = landauProjMatrix z := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hz : z = 0
  · subst hz; simp
  · have hmul : ∑ k : Fin d, landauProjMatrix z i k * z k = 0 :=
      congr_fun (landauProjMatrix_mulVec_self z) i
    have hsec : ∀ k : Fin d, landauProjMatrix z k j =
        (if k = j then 1 else 0) - (‖z‖ ^ 2)⁻¹ * (z k * z j) := fun k ↦ by
      simp [landauProjMatrix_apply, hz]
    simp only [hsec, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpull : ∑ k : Fin d, landauProjMatrix z i k * ((‖z‖ ^ 2)⁻¹ * (z k * z j)) =
        (‖z‖ ^ 2)⁻¹ * z j * ∑ k : Fin d, landauProjMatrix z i k * z k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpull, hmul, mul_zero, sub_zero]

/-- Landau collision kernel matrix $A(z) = \|z\|^{\gamma + 2} \Pi(z)$ on
`EuclideanSpace ℝ (Fin d)` for interaction exponent $\gamma \in \mathbb{R}$. -/
def landauKernelMatrix {d : ℕ} (γ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (‖z‖ ^ (γ + 2)) • landauProjMatrix z

/-- Definitional unfolding of `landauKernelMatrix`. -/
lemma landauKernelMatrix_def {d : ℕ} (γ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    landauKernelMatrix γ z = (‖z‖ ^ (γ + 2)) • landauProjMatrix z := rfl

/-- Evaluation of `landauKernelMatrix` at $z = 0$. -/
@[simp] lemma landauKernelMatrix_zero {d : ℕ} (γ : ℝ) :
    landauKernelMatrix γ (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [landauKernelMatrix]

/-- Evenness of the Landau collision kernel matrix: $A(-z) = A(z)$. -/
@[simp] lemma landauKernelMatrix_neg {d : ℕ} (γ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    landauKernelMatrix γ (-z) = landauKernelMatrix γ z := by
  simp [landauKernelMatrix]

/-- Symmetry of the Landau collision kernel matrix: $A(z)^\top = A(z)$. -/
@[simp] lemma landauKernelMatrix_transpose {d : ℕ} (γ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    (landauKernelMatrix γ z)ᵀ = landauKernelMatrix γ z := by
  simp [landauKernelMatrix, Matrix.transpose_smul]

/-- Action $y \mapsto A(z) y$ of the Landau collision kernel matrix on
`EuclideanSpace ℝ (Fin d)`. -/
def landauKernelApply {d : ℕ} (γ : ℝ) (z y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (landauKernelMatrix γ z *ᵥ WithLp.ofLp y)

/-- Definitional unfolding of `landauKernelApply`. -/
lemma landauKernelApply_def {d : ℕ} (γ : ℝ) (z y : EuclideanSpace ℝ (Fin d)) :
    landauKernelApply γ z y = WithLp.toLp 2 (landauKernelMatrix γ z *ᵥ WithLp.ofLp y) := rfl

/-- Coordinate-free orthogonal-projection formula
$A(z) y = \|z\|^{\gamma + 2} (y - (\langle y, z \rangle / \|z\|^2) z)$ for $z \neq 0$,
and $0$ when $z = 0$. -/
lemma landauKernelApply_eq {d : ℕ} (γ : ℝ) (z y : EuclideanSpace ℝ (Fin d)) :
    landauKernelApply γ z y =
      if z = 0 then 0 else (‖z‖ ^ (γ + 2)) • (y - (⟪y, z⟫_ℝ / ‖z‖ ^ 2) • z) := by
  by_cases hz : z = 0
  · subst hz; simp [landauKernelApply]
  · simp only [hz, ↓reduceIte]
    ext i
    rw [landauKernelApply_def, landauKernelMatrix_def, Matrix.smul_mulVec]
    change (‖z‖ ^ (γ + 2)) * (landauProjMatrix z *ᵥ WithLp.ofLp y) i =
      (‖z‖ ^ (γ + 2)) * (y i - (⟪y, z⟫_ℝ / ‖z‖ ^ 2) * z i)
    congr 1
    rw [Matrix.mulVec, dotProduct]
    have hinner : ∑ j : Fin d, y j * z j = ⟪y, z⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    simp only [landauProjMatrix_apply, hz, ↓reduceIte, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ]
    have hpull : ∑ j : Fin d, (‖z‖ ^ 2)⁻¹ * (z i * z j) * y j =
        (⟪y, z⟫_ℝ / ‖z‖ ^ 2) * z i := by
      rw [← hinner, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull]

/-- Evenness in the relative velocity argument: $A(-z) y = A(z) y$. -/
@[simp] lemma landauKernelApply_neg {d : ℕ} (γ : ℝ) (z y : EuclideanSpace ℝ (Fin d)) :
    landauKernelApply γ (-z) y = landauKernelApply γ z y := by
  simp [landauKernelApply]

/-- Vanishing at $z = 0$: $A(0) y = 0$. -/
@[simp] lemma landauKernelApply_zero_left {d : ℕ} (γ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    landauKernelApply γ 0 y = 0 := by
  simp [landauKernelApply]

/-- Vanishing at $y = 0$: $A(z) 0 = 0$. -/
@[simp] lemma landauKernelApply_zero_right {d : ℕ} (γ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    landauKernelApply γ z 0 = 0 := by
  simp [landauKernelApply]

/-- Radial annihilation $A(z) z = 0$ of the Landau collision kernel. -/
@[simp] lemma landauKernelApply_self {d : ℕ} (γ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    landauKernelApply γ z z = 0 := by
  ext i
  rw [landauKernelApply_def, landauKernelMatrix_def, Matrix.smul_mulVec,
    landauProjMatrix_mulVec_self, smul_zero]
  rfl

/-- Additivity of $y \mapsto A(z) y$. -/
lemma landauKernelApply_add {d : ℕ} (γ : ℝ) (z y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    landauKernelApply γ z (y₁ + y₂) = landauKernelApply γ z y₁ + landauKernelApply γ z y₂ := by
  ext i
  rw [landauKernelApply_def, landauKernelApply_def, landauKernelApply_def]
  change (landauKernelMatrix γ z *ᵥ (WithLp.ofLp y₁ + WithLp.ofLp y₂)) i =
    (landauKernelMatrix γ z *ᵥ WithLp.ofLp y₁) i + (landauKernelMatrix γ z *ᵥ WithLp.ofLp y₂) i
  rw [Matrix.mulVec_add, Pi.add_apply]

/-- Scalar homogeneity of $y \mapsto A(z) y$. -/
lemma landauKernelApply_smul {d : ℕ} (γ : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (c : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    landauKernelApply γ z (c • y) = c • landauKernelApply γ z y := by
  ext i
  rw [landauKernelApply_def, landauKernelApply_def]
  change (landauKernelMatrix γ z *ᵥ (c • WithLp.ofLp y)) i =
    c * (landauKernelMatrix γ z *ᵥ WithLp.ofLp y) i
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Subtractivity of $y \mapsto A(z) y$. -/
lemma landauKernelApply_sub {d : ℕ} (γ : ℝ) (z y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    landauKernelApply γ z (y₁ - y₂) = landauKernelApply γ z y₁ - landauKernelApply γ z y₂ := by
  rw [sub_eq_add_neg, landauKernelApply_add,
    show -y₂ = (-1 : ℝ) • y₂ by simp, landauKernelApply_smul, neg_one_smul, ← sub_eq_add_neg]

/-- Symmetry of the bilinear form $\langle u, A(z) y \rangle = \langle y, A(z) u \rangle$. -/
lemma inner_landauKernelApply_symm {d : ℕ} (γ : ℝ) (z u y : EuclideanSpace ℝ (Fin d)) :
    ⟪u, landauKernelApply γ z y⟫_ℝ = ⟪y, landauKernelApply γ z u⟫_ℝ := by
  rw [landauKernelApply_eq, landauKernelApply_eq]
  by_cases hz : z = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte, inner_smul_right, inner_sub_right, real_inner_comm u y,
      real_inner_comm z y, real_inner_comm z u]
    ring

/-- Left radial orthogonality $\langle z, A(z) y \rangle = 0$. -/
@[simp] lemma inner_landauKernelApply_self_left {d : ℕ} (γ : ℝ)
    (z y : EuclideanSpace ℝ (Fin d)) :
    ⟪z, landauKernelApply γ z y⟫_ℝ = 0 := by
  rw [inner_landauKernelApply_symm, landauKernelApply_self, inner_zero_right]

/-- Right radial orthogonality $\langle y, A(z) z \rangle = 0$. -/
lemma inner_landauKernelApply_self_right {d : ℕ} (γ : ℝ)
    (z y : EuclideanSpace ℝ (Fin d)) :
    ⟪y, landauKernelApply γ z z⟫_ℝ = 0 := by
  rw [landauKernelApply_self, inner_zero_right]

/-- Explicit quadratic form identity
$\langle y, A(z) y \rangle = \|z\|^{\gamma + 2} (\|y\|^2 - \langle y, z \rangle^2 / \|z\|^2)$
for $z \neq 0$, and $0$ for $z = 0$. -/
lemma inner_landauKernelApply_eq {d : ℕ} (γ : ℝ) (z y : EuclideanSpace ℝ (Fin d)) :
    ⟪y, landauKernelApply γ z y⟫_ℝ =
      if z = 0 then 0 else ‖z‖ ^ (γ + 2) * (‖y‖ ^ 2 - ⟪y, z⟫_ℝ ^ 2 / ‖z‖ ^ 2) := by
  rw [landauKernelApply_eq]
  by_cases hz : z = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
    ring

private lemma norm_sq_sub_proj_eq {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖y - (⟪y, z⟫_ℝ / ‖z‖ ^ 2) • z‖ ^ 2 = ‖y‖ ^ 2 - ⟪y, z⟫_ℝ ^ 2 / ‖z‖ ^ 2 := by
  have hnorm_ne : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm z y]
  simp only [conj_trivial]
  field_simp [hnorm_ne]
  ring

/-- Positive semidefiniteness of the Landau collision kernel:
$\langle y, A(z) y \rangle \ge 0$ for all $z, y \in \mathbb{R}^d$. -/
lemma inner_landauKernelApply_nonneg {d : ℕ} (γ : ℝ) (z y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪y, landauKernelApply γ z y⟫_ℝ := by
  rw [inner_landauKernelApply_eq]
  by_cases hz : z = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte, ← norm_sq_sub_proj_eq hz y]
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) (sq_nonneg _)

/-- Exact null-space characterization for the Landau quadratic form when $z \neq 0$:
$\langle y, A(z) y \rangle = 0$ if and only if $y$ is a scalar multiple of $z$. -/
lemma inner_landauKernelApply_eq_zero_iff {d : ℕ} {γ : ℝ}
    {z y : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    ⟪y, landauKernelApply γ z y⟫_ℝ = 0 ↔ ∃ c : ℝ, y = c • z := by
  constructor
  · intro h0
    rw [inner_landauKernelApply_eq] at h0
    simp only [hz, ↓reduceIte, ← norm_sq_sub_proj_eq hz y, mul_eq_zero] at h0
    have hrpow_pos : 0 < ‖z‖ ^ (γ + 2) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _
    rcases h0 with hrpow_zero | hsq_zero
    · exact absurd hrpow_zero hrpow_pos.ne'
    · refine ⟨⟪y, z⟫_ℝ / ‖z‖ ^ 2, ?_⟩
      have hnorm0 : ‖y - (⟪y, z⟫_ℝ / ‖z‖ ^ 2) • z‖ = 0 := sq_eq_zero_iff.mp hsq_zero
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro ⟨c, rfl⟩
    rw [landauKernelApply_smul, landauKernelApply_self, smul_zero, inner_zero_right]

/-- Exact kernel characterization for the linear operator $y \mapsto A(z) y$ when $z \neq 0$:
$A(z) y = 0$ if and only if $y \in \mathbb{R} z$. -/
lemma landauKernelApply_eq_zero_iff {d : ℕ} {γ : ℝ}
    {z y : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    landauKernelApply γ z y = 0 ↔ ∃ c : ℝ, y = c • z := by
  constructor
  · intro h0
    rw [← inner_landauKernelApply_eq_zero_iff hz, h0, inner_zero_right]
  · rintro ⟨c, rfl⟩
    rw [landauKernelApply_smul, landauKernelApply_self, smul_zero]

end LandauKernel

/-! ### 3. Degree-1 B-spline hat kernel -/

section HatKernel

/-- Degree-1 B-spline hat kernel $\psi_\eta(x) = \eta^{-1} \max(1 - |x| / \eta, 0)$ with
bandwidth $\eta > 0$ used for spatial localization and PIC deposition/interpolation. -/
def hatKernel (η x : ℝ) : ℝ :=
  η⁻¹ * max (1 - |x| / η) 0

/-- Definitional unfolding of `hatKernel`. -/
lemma hatKernel_def (η x : ℝ) : hatKernel η x = η⁻¹ * max (1 - |x| / η) 0 := rfl

/-- Nonnegativity of `hatKernel η x` for any $\eta \ge 0$. -/
lemma hatKernel_nonneg {η : ℝ} (hη : 0 ≤ η) (x : ℝ) : 0 ≤ hatKernel η x :=
  mul_nonneg (inv_nonneg.mpr hη) (le_max_right _ 0)

/-- Evenness of `hatKernel`: $\psi_\eta(-x) = \psi_\eta(x)$. -/
@[simp] lemma hatKernel_neg (η x : ℝ) : hatKernel η (-x) = hatKernel η x := by
  simp [hatKernel, abs_neg]

/-- Spatial translation symmetry $\psi_\eta(x - y) = \psi_\eta(y - x)$. -/
lemma hatKernel_sub_symm (η x y : ℝ) : hatKernel η (x - y) = hatKernel η (y - x) := by
  rw [← hatKernel_neg, neg_sub]

/-- Peak value $\psi_\eta(0) = \eta^{-1}$ at the origin for any $\eta \in \mathbb{R}$. -/
lemma hatKernel_zero (η : ℝ) : hatKernel η 0 = η⁻¹ := by
  simp [hatKernel]

/-- Compact-support vanishing: $\psi_\eta(x) = 0$ whenever $|x| \ge \eta > 0$. -/
lemma hatKernel_eq_zero_of_le {η x : ℝ} (hη : 0 < η) (hx : η ≤ |x|) : hatKernel η x = 0 := by
  have hle : 1 - |x| / η ≤ 0 := sub_nonpos.mpr ((one_le_div hη).mpr hx)
  simp [hatKernel, max_eq_right hle]

/-- Strict positivity characterization $\psi_\eta(x) > 0 \iff |x| < \eta$ for $\eta > 0$. -/
lemma hatKernel_pos_iff {η x : ℝ} (hη : 0 < η) : 0 < hatKernel η x ↔ |x| < η := by
  rw [hatKernel_def, mul_pos_iff_of_pos_left (inv_pos.mpr hη), lt_max_iff]
  constructor
  · rintro (hpos | hzero)
    · exact (div_lt_one hη).mp (sub_pos.mp hpos)
    · exact absurd hzero (lt_irrefl 0)
  · intro hlt
    exact Or.inl (sub_pos.mpr ((div_lt_one hη).mpr hlt))

/-- Upper bound $\psi_\eta(x) \le \eta^{-1}$ for $\eta > 0$. -/
lemma hatKernel_le_inv {η : ℝ} (hη : 0 < η) (x : ℝ) : hatKernel η x ≤ η⁻¹ := by
  rw [hatKernel_def]
  have hle : max (1 - |x| / η) 0 ≤ 1 :=
    max_le (sub_le_self 1 (div_nonneg (abs_nonneg x) hη.le)) zero_le_one
  simpa using mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hη.le)

/-- Radial monotonicity: $|x| \le |y|$ implies $\psi_\eta(y) \le \psi_\eta(x)$ for $\eta > 0$. -/
lemma hatKernel_anti_abs {η x y : ℝ} (hη : 0 < η) (hxy : |x| ≤ |y|) :
    hatKernel η y ≤ hatKernel η x := by
  rw [hatKernel_def, hatKernel_def]
  refine mul_le_mul_of_nonneg_left (max_le_max_right 0 ?_) (inv_nonneg.mpr hη.le)
  exact sub_le_sub_left (div_le_div_of_nonneg_right hxy hη.le) 1

end HatKernel

end Papers.arxiv_2603_25832
