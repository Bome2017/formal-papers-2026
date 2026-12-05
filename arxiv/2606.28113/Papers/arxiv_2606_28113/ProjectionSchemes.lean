module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Miao, Changjian Xie,
   "Improved Energy Stable Symmetric Gauss-Seidel Projection Method for Micromagnetics
   Simulations", arXiv:2606.28113 (v1), https://arxiv.org/abs/2606.28113.
   Original paper copyright (c) 2026 Yingxi Miao and Changjian Xie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.BoxNeumannLaplacian
public import Papers.arxiv_2606_28113.Model

import Mathlib.Algebra.Order.Star.Real

/-!
# Gauss–Seidel and Symmetric Gauss–Seidel Projection Methods (`arXiv:2606.28113` §§3.1–3.2)

Formalization of the discrete 1D/3D Neumann Laplacians, the implicit Helmholtz resolvent, and the
three-step Gauss–Seidel projection method (GSPM) and symmetric Gauss–Seidel projection method
(SGSPM) from Sections 3.1–3.2 of Yingxi Miao and Changjian Xie,
*Improved Energy Stable Symmetric Gauss-Seidel Projection Method for Micromagnetics Simulations*
(`arXiv:2606.28113v1`).

## Main declarations

- **Discrete Neumann Laplacians & Helmholtz resolvent**:
  `Papers.arxiv_2606_28113.discreteLaplacian1D`,
  `Papers.arxiv_2606_28113.discreteLaplacian3D`, `Papers.arxiv_2606_28113.helmholtzOp`,
  `Papers.arxiv_2606_28113.posDef_helmholtzOp`,
  `Papers.arxiv_2606_28113.isUnit_helmholtzOp`,
  `Papers.arxiv_2606_28113.isUnit_helmholtzOp_1D`,
  `Papers.arxiv_2606_28113.isUnit_helmholtzOp_3D`,
  `Papers.arxiv_2606_28113.helmholtzSolve`,
  `Papers.arxiv_2606_28113.helmholtzOp_mulVec_helmholtzSolve`,
  `Papers.arxiv_2606_28113.helmholtzSolve_eq_add_smul_lap`.
- **Three-step GSPM and SGSPM algorithms (`§§3.1–3.2`)**:
  `Papers.arxiv_2606_28113.anisotropyExplicitField`,
  `Papers.arxiv_2606_28113.projS2Grid`,
  `Papers.arxiv_2606_28113.vec3Norm_projS2Grid_eq_one`,
  `Papers.arxiv_2606_28113.gspmStep1`, `Papers.arxiv_2606_28113.heatFlowStep`,
  `Papers.arxiv_2606_28113.heatFlowStep_eq_update`,
  `Papers.arxiv_2606_28113.gspmFullStep`,
  `Papers.arxiv_2606_28113.vec3Norm_gspmFullStep_eq_one`,
  `Papers.arxiv_2606_28113.sgspmBackwardSweep`, `Papers.arxiv_2606_28113.sgspmStep1`,
  `Papers.arxiv_2606_28113.sgspmBackwardSweep_last_eq`,
  `Papers.arxiv_2606_28113.sgspmFullStep`,
  `Papers.arxiv_2606_28113.vec3Norm_sgspmFullStep_eq_one`.

## Source correspondence

Corresponds to `draft1_simulation_v1.tex`:
- Section 3.1 (`lines 361–420`): GSPM three steps (`\eqref{eq:step1_update}`,
  `\eqref{eq:heat_flow_f}`, `\eqref{eq:heat_flow_update}`, `\eqref{eq:projection}`).
- Section 3.2 (`lines 460–530`): SGSPM three steps (`sgspmBackwardSweep`, `sgspmStep1`,
  `sgspmFullStep`).

## Formalization Notes

None. (See `Papers/arxiv_2606_28113/BlockMatrixTheory.lean` and `README.md#formalization-notes` for
the Section 4
`\eqref{SGS-matrix}` upper-triangular sign note.)
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2606_28113

/-! ### 1. Discrete Neumann Laplacians and Implicit Helmholtz Resolvent -/

section DiscreteLaplacians

/-- Analytic discrete 1D homogeneous Neumann Laplacian `Δ_h = -(1/h^2) L_N` on `Fin N`. -/
noncomputable def discreteLaplacian1D (N : ℕ) (h : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  -Matrix.neumannLaplacian1DScaled N h

theorem discreteLaplacian1D_def (N : ℕ) (h : ℝ) :
    discreteLaplacian1D N h = -Matrix.neumannLaplacian1DScaled N h :=
  rfl

/-- Analytic discrete 3D homogeneous Neumann Laplacian `Δ_h = -L_{3D}` on
`Fin Nx × Fin Ny × Fin Nz`. -/
noncomputable def discreteLaplacian3D (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    Matrix (Fin Nx × Fin Ny × Fin Nz) (Fin Nx × Fin Ny × Fin Nz) ℝ :=
  -Matrix.neumannLaplacian3D Nx Ny Nz hx hy hz

theorem discreteLaplacian3D_def (Nx Ny Nz : ℕ) (hx hy hz : ℝ) :
    discreteLaplacian3D Nx Ny Nz hx hy hz = -Matrix.neumannLaplacian3D Nx Ny Nz hx hy hz :=
  rfl

/-- Implicit Helmholtz operator `I - c Δ_h = I + c L`, where `L = -Δ_h` is positive
semidefinite. -/
def helmholtzOp {ι : Type*} [DecidableEq ι] (L : Matrix ι ι ℝ) (c : ℝ) :
    Matrix ι ι ℝ :=
  1 + c • L

theorem helmholtzOp_def {ι : Type*} [DecidableEq ι] (L : Matrix ι ι ℝ) (c : ℝ) :
    helmholtzOp L c = 1 + c • L :=
  rfl

/-- Equivalence `helmholtzOp L c = 1 - c • (-L)` aligning `1 + c L` with `(I - ε Δt Δ_h)`. -/
theorem helmholtzOp_eq_one_sub_smul_neg {ι : Type*} [DecidableEq ι]
    (L : Matrix ι ι ℝ) (c : ℝ) :
    helmholtzOp L c = 1 - c • (-L) := by
  rw [helmholtzOp_def, smul_neg, sub_neg_eq_add]

/-- When `L` is positive semidefinite and `0 ≤ c`, `helmholtzOp L c` is symmetric positive
definite. -/
theorem posDef_helmholtzOp {ι : Type*} [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (helmholtzOp L c).PosDef :=
  Matrix.PosDef.one.add_posSemidef (hL.smul hc)

/-- When `L` is positive semidefinite and `0 ≤ c`, `helmholtzOp L c` is invertible. -/
theorem isUnit_helmholtzOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (helmholtzOp L c) :=
  (posDef_helmholtzOp hL hc).isUnit

/-- 1D Neumann Helmholtz invertibility for `0 ≤ ε` and `0 ≤ dt`. -/
theorem isUnit_helmholtzOp_1D (N : ℕ) (h : ℝ) {ε dt : ℝ} (hε : 0 ≤ ε) (hdt : 0 ≤ dt) :
    IsUnit (helmholtzOp (Matrix.neumannLaplacian1DScaled N h) (ε * dt)) :=
  isUnit_helmholtzOp (Matrix.posSemidef_neumannLaplacian1DScaled N h) (mul_nonneg hε hdt)

/-- 3D Neumann Helmholtz invertibility for `0 ≤ ε` and `0 ≤ dt`. -/
theorem isUnit_helmholtzOp_3D (Nx Ny Nz : ℕ) (hx hy hz : ℝ) {ε dt : ℝ}
    (hε : 0 ≤ ε) (hdt : 0 ≤ dt) :
    IsUnit (helmholtzOp (Matrix.neumannLaplacian3D Nx Ny Nz hx hy hz) (ε * dt)) :=
  isUnit_helmholtzOp (Matrix.posSemidef_neumannLaplacian3D Nx Ny Nz hx hy hz)
    (mul_nonneg hε hdt)

/-- Implicit heat-equation solve `(I - c Δ_h)⁻¹ *ᵥ rhs` with `L = -Δ_h`. -/
noncomputable def helmholtzSolve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (c : ℝ) (rhs : ι → ℝ) : ι → ℝ :=
  (helmholtzOp L c)⁻¹ *ᵥ rhs

theorem helmholtzSolve_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (c : ℝ) (rhs : ι → ℝ) :
    helmholtzSolve L c rhs = (helmholtzOp L c)⁻¹ *ᵥ rhs :=
  rfl

/-- Exact Helmholtz system characterization: `(1 - c • (-L)) *ᵥ (helmholtzSolve L c rhs) = rhs`
whenever `L.PosSemidef` and `0 ≤ c`. -/
theorem helmholtzOp_mulVec_helmholtzSolve {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (rhs : ι → ℝ) :
    helmholtzOp L c *ᵥ helmholtzSolve L c rhs = rhs := by
  have hdet : IsUnit (helmholtzOp L c).det :=
    (helmholtzOp L c).isUnit_iff_isUnit_det.mp (isUnit_helmholtzOp hL hc)
  rw [helmholtzSolve_def, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

/-- Fundamental increment identity for `(I - ε Δt Δ_h)⁻¹ (m + Δt f)`:
letting `g := helmholtzSolve L (ε * dt) (m + dt • f)` with `Δ_h = -L`, we have
`g = m + dt • (ε • (Δ_h *ᵥ g) + f)`. -/
theorem helmholtzSolve_eq_add_smul_lap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {ε dt : ℝ} (hε : 0 ≤ ε) (hdt : 0 ≤ dt)
    (m f : ι → ℝ) :
    let g := helmholtzSolve L (ε * dt) (m + dt • f)
    g = m + dt • (ε • ((-L) *ᵥ g) + f) := by
  intro g
  have hmul := helmholtzOp_mulVec_helmholtzSolve hL (mul_nonneg hε hdt) (m + dt • f)
  change helmholtzOp L (ε * dt) *ᵥ g = m + dt • f at hmul
  rw [helmholtzOp_def, add_mulVec, one_mulVec, smul_mulVec] at hmul
  have heq : g = m + dt • f - (ε * dt) • (L *ᵥ g) := eq_sub_of_add_eq hmul
  conv_lhs => rw [heq]
  ext p
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mulVec, Pi.neg_apply]
  ring

end DiscreteLaplacians

/-! ### 2. Three-Step GSPM and SGSPM Schemes (`§§3.1–3.2`) -/

section PointwiseOps

variable {ι : Type*}

/-- Non-exchange effective field `-Q (m_2 e_2 + m_3 e_3) + h_s + h_e`. -/
def anisotropyExplicitField (Q : ℝ) (h_s h_e m : Fin 3 → ι → ℝ) : Fin 3 → ι → ℝ :=
  fun i p ↦ -(Q * (if i = 0 then 0 else m i p)) + h_s i p + h_e i p

theorem anisotropyExplicitField_def (Q : ℝ) (h_s h_e m : Fin 3 → ι → ℝ) :
    anisotropyExplicitField Q h_s h_e m =
      fun i p ↦ -(Q * (if i = 0 then 0 else m i p)) + h_s i p + h_e i p := rfl

theorem anisotropyExplicitField_apply (Q : ℝ) (h_s h_e m : Fin 3 → ι → ℝ) (i : Fin 3) (p : ι) :
    anisotropyExplicitField Q h_s h_e m i p =
      -(Q * (if i = 0 then 0 else m i p)) + h_s i p + h_e i p :=
  rfl

/-- Pointwise projection onto the unit sphere $S^2$:
`projS2Grid m i p = (vec3Norm (fun j ↦ m j p))⁻¹ * m i p`. -/
noncomputable def projS2Grid (m : Fin 3 → ι → ℝ) : Fin 3 → ι → ℝ :=
  fun i p ↦ (vec3Norm (fun j ↦ m j p))⁻¹ * m i p

theorem projS2Grid_def (m : Fin 3 → ι → ℝ) :
    projS2Grid m = fun i p ↦ (vec3Norm (fun j ↦ m j p))⁻¹ * m i p := rfl

theorem projS2Grid_apply (m : Fin 3 → ι → ℝ) (i : Fin 3) (p : ι) :
    projS2Grid m i p = (vec3Norm (fun j ↦ m j p))⁻¹ * m i p :=
  rfl

/-- Step 3 unit-norm preservation: at every node `p` where `m` is nonzero, `projS2Grid m` has
exact Euclidean norm `1`. -/
theorem vec3Norm_projS2Grid_eq_one (m : Fin 3 → ι → ℝ) (p : ι)
    (hne : (fun j ↦ m j p) ≠ 0) :
    vec3Norm (fun i ↦ projS2Grid m i p) = 1 := by
  let v : Fin 3 → ℝ := fun j ↦ m j p
  have hnorm_pos : vec3Norm v ≠ 0 := fun h0 ↦ hne ((vec3Norm_eq_zero v).mp h0)
  rw [vec3Norm_eq_one_iff, vec3NormSq_eq_sum]
  simp only [projS2Grid_apply]
  have hvsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = vec3Norm v ^ 2 := by
    rw [vec3Norm_sq, vec3NormSq_eq_sum]
  calc
    ((vec3Norm v)⁻¹ * m 0 p) ^ 2 + ((vec3Norm v)⁻¹ * m 1 p) ^ 2 +
        ((vec3Norm v)⁻¹ * m 2 p) ^ 2
        = (vec3Norm v)⁻¹ ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by simp only [v]; ring
    _ = (vec3Norm v)⁻¹ ^ 2 * (vec3Norm v ^ 2) := by rw [hvsq]
    _ = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hnorm_pos)]

end PointwiseOps

section Schemes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Forward Gauss–Seidel step of the projection scheme, producing `(m_1^*, m_2^*, m_3^*)` from
`(m_1^n, m_2^n, m_3^n)` and `(f_n, f_star)`. -/
noncomputable def gspmStep1 (L : Matrix ι ι ℝ) (ε dt : ℝ)
    (f_n f_star m_n : Fin 3 → ι → ℝ) : Fin 3 → ι → ℝ :=
  let g1n := helmholtzSolve L (ε * dt) (m_n 1 + dt • f_n 1)
  let g2n := helmholtzSolve L (ε * dt) (m_n 2 + dt • f_n 2)
  let m0s := m_n 0 + (g1n * m_n 2 - g2n * m_n 1)
  let g0s := helmholtzSolve L (ε * dt) (m0s + dt • f_star 0)
  let m1s := m_n 1 + (g2n * m0s - g0s * m_n 2)
  let g1s := helmholtzSolve L (ε * dt) (m1s + dt • f_star 1)
  let m2s := m_n 2 + (g0s * m1s - g1s * m0s)
  ![m0s, m1s, m2s]

theorem gspmStep1_def (L : Matrix ι ι ℝ) (ε dt : ℝ) (f_n f_star m_n : Fin 3 → ι → ℝ) :
    gspmStep1 L ε dt f_n f_star m_n =
      let g1n := helmholtzSolve L (ε * dt) (m_n 1 + dt • f_n 1)
      let g2n := helmholtzSolve L (ε * dt) (m_n 2 + dt • f_n 2)
      let m0s := m_n 0 + (g1n * m_n 2 - g2n * m_n 1)
      let g0s := helmholtzSolve L (ε * dt) (m0s + dt • f_star 0)
      let m1s := m_n 1 + (g2n * m0s - g0s * m_n 2)
      let g1s := helmholtzSolve L (ε * dt) (m1s + dt • f_star 1)
      ![m0s, m1s, m_n 2 + (g0s * m1s - g1s * m0s)] := rfl

/-- Component 1 formula of `gspmStep1`. -/
theorem gspmStep1_apply_0 (L : Matrix ι ι ℝ) (ε dt : ℝ)
    (f_n f_star m_n : Fin 3 → ι → ℝ) :
    let g1n := helmholtzSolve L (ε * dt) (m_n 1 + dt • f_n 1)
    let g2n := helmholtzSolve L (ε * dt) (m_n 2 + dt • f_n 2)
    gspmStep1 L ε dt f_n f_star m_n 0 = m_n 0 + (g1n * m_n 2 - g2n * m_n 1) :=
  rfl

/-- Component 2 formula of `gspmStep1`. -/
theorem gspmStep1_apply_1 (L : Matrix ι ι ℝ) (ε dt : ℝ)
    (f_n f_star m_n : Fin 3 → ι → ℝ) :
    let m_star := gspmStep1 L ε dt f_n f_star m_n
    let g2n := helmholtzSolve L (ε * dt) (m_n 2 + dt • f_n 2)
    let g0s := helmholtzSolve L (ε * dt) (m_star 0 + dt • f_star 0)
    m_star 1 = m_n 1 + (g2n * m_star 0 - g0s * m_n 2) :=
  rfl

/-- Component 3 formula of `gspmStep1`. -/
theorem gspmStep1_apply_2 (L : Matrix ι ι ℝ) (ε dt : ℝ)
    (f_n f_star m_n : Fin 3 → ι → ℝ) :
    let m_star := gspmStep1 L ε dt f_n f_star m_n
    let g0s := helmholtzSolve L (ε * dt) (m_star 0 + dt • f_star 0)
    let g1s := helmholtzSolve L (ε * dt) (m_star 1 + dt • f_star 1)
    m_star 2 = m_n 2 + (g0s * m_star 1 - g1s * m_star 0) :=
  rfl

/-- Unconstrained implicit heat-flow update:
`(I - α ε Δt Δ_h) m_i^{out} = m_i^{in} + α Δt f_i`. -/
noncomputable def heatFlowStep (L : Matrix ι ι ℝ) (α ε dt : ℝ)
    (f_in m_in : Fin 3 → ι → ℝ) : Fin 3 → ι → ℝ :=
  fun i ↦ helmholtzSolve L (α * ε * dt) (m_in i + (α * dt) • f_in i)

theorem heatFlowStep_def (L : Matrix ι ι ℝ) (α ε dt : ℝ) (f_in m_in : Fin 3 → ι → ℝ) :
    heatFlowStep L α ε dt f_in m_in =
      fun i ↦ helmholtzSolve L (α * ε * dt) (m_in i + (α * dt) • f_in i) := rfl

theorem heatFlowStep_apply (L : Matrix ι ι ℝ) (α ε dt : ℝ)
    (f_in m_in : Fin 3 → ι → ℝ) (i : Fin 3) :
    heatFlowStep L α ε dt f_in m_in i =
      helmholtzSolve L (α * ε * dt) (m_in i + (α * dt) • f_in i) :=
  rfl

/-- Implicit heat-flow update identity: when `L.PosSemidef`, `0 ≤ ε`, and `0 ≤ α * dt`,
`m_out i = m_in i + α * dt • (ε • ((-L) *ᵥ m_out i) + f_in i)`. -/
theorem heatFlowStep_eq_update {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {α ε dt : ℝ}
    (hε : 0 ≤ ε) (hαdt : 0 ≤ α * dt) (f_in m_in : Fin 3 → ι → ℝ) (i : Fin 3) :
    let m_out := heatFlowStep L α ε dt f_in m_in
    m_out i = m_in i + (α * dt) • (ε • ((-L) *ᵥ m_out i) + f_in i) := by
  intro m_out
  have h1 := helmholtzSolve_eq_add_smul_lap hL hε hαdt (m_in i) (f_in i)
  have hassoc : ε * (α * dt) = α * ε * dt := by ring
  dsimp only [m_out]
  rw [heatFlowStep_apply]
  simpa only [hassoc] using h1

/-- Full three-step Gauss–Seidel projection time step, returning
`(m_star, m_star_star, m_next)`. -/
noncomputable def gspmFullStep (L : Matrix ι ι ℝ) (ε dt α Q : ℝ)
    (h_s_n h_s_star h_e m_n : Fin 3 → ι → ℝ) :
    (Fin 3 → ι → ℝ) × (Fin 3 → ι → ℝ) × (Fin 3 → ι → ℝ) :=
  let f_n := anisotropyExplicitField Q h_s_n h_e m_n
  let g1n := helmholtzSolve L (ε * dt) (m_n 1 + dt • f_n 1)
  let g2n := helmholtzSolve L (ε * dt) (m_n 2 + dt • f_n 2)
  let m0s := m_n 0 + (g1n * m_n 2 - g2n * m_n 1)
  let f0s := h_s_star 0 + h_e 0
  let g0s := helmholtzSolve L (ε * dt) (m0s + dt • f0s)
  let m1s := m_n 1 + (g2n * m0s - g0s * m_n 2)
  let f1s := -(Q • m1s) + h_s_star 1 + h_e 1
  let g1s := helmholtzSolve L (ε * dt) (m1s + dt • f1s)
  let m2s := m_n 2 + (g0s * m1s - g1s * m0s)
  let m_star : Fin 3 → ι → ℝ := ![m0s, m1s, m2s]
  let f_star := anisotropyExplicitField Q h_s_star h_e m_star
  let m_ss := heatFlowStep L α ε dt f_star m_star
  (m_star, m_ss, projS2Grid m_ss)

theorem gspmFullStep_def (L : Matrix ι ι ℝ) (ε dt α Q : ℝ)
    (h_s_n h_s_star h_e m_n : Fin 3 → ι → ℝ) :
    gspmFullStep L ε dt α Q h_s_n h_s_star h_e m_n =
      let f_n := anisotropyExplicitField Q h_s_n h_e m_n
      let g1n := helmholtzSolve L (ε * dt) (m_n 1 + dt • f_n 1)
      let g2n := helmholtzSolve L (ε * dt) (m_n 2 + dt • f_n 2)
      let m0s := m_n 0 + (g1n * m_n 2 - g2n * m_n 1)
      let g0s := helmholtzSolve L (ε * dt) (m0s + dt • (h_s_star 0 + h_e 0))
      let m1s := m_n 1 + (g2n * m0s - g0s * m_n 2)
      let g1s := helmholtzSolve L (ε * dt) (m1s + dt • (-(Q • m1s) + h_s_star 1 + h_e 1))
      let m_star : Fin 3 → ι → ℝ := ![m0s, m1s, m_n 2 + (g0s * m1s - g1s * m0s)]
      let m_ss := heatFlowStep L α ε dt (anisotropyExplicitField Q h_s_star h_e m_star) m_star
      (m_star, m_ss, projS2Grid m_ss) := rfl

/-- Step 3 of `gspmFullStep` preserves unit norm at every node where `m^{**}` is nonzero. -/
theorem vec3Norm_gspmFullStep_eq_one (L : Matrix ι ι ℝ) (ε dt α Q : ℝ)
    (h_s_n h_s_star h_e m_n : Fin 3 → ι → ℝ) (p : ι)
    (hne : (fun j ↦ (gspmFullStep L ε dt α Q h_s_n h_s_star h_e m_n).2.1 j p) ≠ 0) :
    vec3Norm (fun i ↦ (gspmFullStep L ε dt α Q h_s_n h_s_star h_e m_n).2.2 i p) = 1 :=
  vec3Norm_projS2Grid_eq_one _ p hne

/-- Backward Gauss–Seidel sweep of SGSPM Step 1, producing `(m_1^{**}, m_2^{**}, m_3^{**})` from
`m_n`, `m_star`, `f_star`, and `f_star2`. -/
noncomputable def sgspmBackwardSweep (L : Matrix ι ι ℝ) (ε dt : ℝ)
    (f_star f_star2 m_n m_star : Fin 3 → ι → ℝ) : Fin 3 → ι → ℝ :=
  let g0s := helmholtzSolve L (ε * dt) (m_star 0 + dt • f_star 0)
  let g1s := helmholtzSolve L (ε * dt) (m_star 1 + dt • f_star 1)
  let m2ss := m_n 2 + (g0s * m_star 1 - g1s * m_star 0)
  let g2ss := helmholtzSolve L (ε * dt) (m2ss + dt • f_star2 2)
  let m1ss := m_n 1 + (g2ss * m_star 0 - g0s * m2ss)
  let g1ss := helmholtzSolve L (ε * dt) (m1ss + dt • f_star2 1)
  let m0ss := m_n 0 + (g1ss * m2ss - g2ss * m1ss)
  ![m0ss, m1ss, m2ss]

theorem sgspmBackwardSweep_def (L : Matrix ι ι ℝ) (ε dt : ℝ)
    (f_star f_star2 m_n m_star : Fin 3 → ι → ℝ) :
    sgspmBackwardSweep L ε dt f_star f_star2 m_n m_star =
      let g0s := helmholtzSolve L (ε * dt) (m_star 0 + dt • f_star 0)
      let g1s := helmholtzSolve L (ε * dt) (m_star 1 + dt • f_star 1)
      let m2ss := m_n 2 + (g0s * m_star 1 - g1s * m_star 0)
      let g2ss := helmholtzSolve L (ε * dt) (m2ss + dt • f_star2 2)
      let m1ss := m_n 1 + (g2ss * m_star 0 - g0s * m2ss)
      let g1ss := helmholtzSolve L (ε * dt) (m1ss + dt • f_star2 1)
      ![m_n 0 + (g1ss * m2ss - g2ss * m1ss), m1ss, m2ss] := rfl

/-- Full Step 1 of SGSPM (forward GS sweep followed by backward GS sweep). -/
noncomputable def sgspmStep1 (L : Matrix ι ι ℝ) (ε dt : ℝ)
    (f_n f_star f_star2 m_n : Fin 3 → ι → ℝ) : Fin 3 → ι → ℝ :=
  sgspmBackwardSweep L ε dt f_star f_star2 m_n (gspmStep1 L ε dt f_n f_star m_n)

theorem sgspmStep1_def (L : Matrix ι ι ℝ) (ε dt : ℝ) (f_n f_star f_star2 m_n : Fin 3 → ι → ℝ) :
    sgspmStep1 L ε dt f_n f_star f_star2 m_n =
      sgspmBackwardSweep L ε dt f_star f_star2 m_n (gspmStep1 L ε dt f_n f_star m_n) := rfl

/-- Component 3 formula of `sgspmBackwardSweep`. -/
theorem sgspmBackwardSweep_apply_2 (L : Matrix ι ι ℝ) (ε dt : ℝ)
    (f_star f_star2 m_n m_star : Fin 3 → ι → ℝ) :
    let g0s := helmholtzSolve L (ε * dt) (m_star 0 + dt • f_star 0)
    let g1s := helmholtzSolve L (ε * dt) (m_star 1 + dt • f_star 1)
    sgspmBackwardSweep L ε dt f_star f_star2 m_n m_star 2 =
      m_n 2 + (g0s * m_star 1 - g1s * m_star 0) :=
  rfl

/-- Component 2 formula of `sgspmBackwardSweep`. -/
theorem sgspmBackwardSweep_apply_1 (L : Matrix ι ι ℝ) (ε dt : ℝ)
    (f_star f_star2 m_n m_star : Fin 3 → ι → ℝ) :
    let m_ss := sgspmBackwardSweep L ε dt f_star f_star2 m_n m_star
    let g0s := helmholtzSolve L (ε * dt) (m_star 0 + dt • f_star 0)
    let g2ss := helmholtzSolve L (ε * dt) (m_ss 2 + dt • f_star2 2)
    m_ss 1 = m_n 1 + (g2ss * m_star 0 - g0s * m_ss 2) :=
  rfl

/-- Component 1 formula of `sgspmBackwardSweep`. -/
theorem sgspmBackwardSweep_apply_0 (L : Matrix ι ι ℝ) (ε dt : ℝ)
    (f_star f_star2 m_n m_star : Fin 3 → ι → ℝ) :
    let m_ss := sgspmBackwardSweep L ε dt f_star f_star2 m_n m_star
    let g1ss := helmholtzSolve L (ε * dt) (m_ss 1 + dt • f_star2 1)
    let g2ss := helmholtzSolve L (ε * dt) (m_ss 2 + dt • f_star2 2)
    m_ss 0 = m_n 0 + (g1ss * m_ss 2 - g2ss * m_ss 1) :=
  rfl

/-- In `sgspmStep1`, the final component `m_3^{**}` coincides identically with `m_3^*`. -/
theorem sgspmBackwardSweep_last_eq (L : Matrix ι ι ℝ) (ε dt : ℝ)
    (f_n f_star f_star2 m_n : Fin 3 → ι → ℝ) :
    sgspmStep1 L ε dt f_n f_star f_star2 m_n 2 = gspmStep1 L ε dt f_n f_star m_n 2 :=
  rfl

/-- Full three-step symmetric Gauss–Seidel projection time step, returning
`(m_star, m_star_star, m_star_star_star, m_next)`. -/
noncomputable def sgspmFullStep (L : Matrix ι ι ℝ) (ε dt α Q : ℝ)
    (h_s_n h_s_star h_s_star2 h_e m_n : Fin 3 → ι → ℝ) :
    (Fin 3 → ι → ℝ) × (Fin 3 → ι → ℝ) × (Fin 3 → ι → ℝ) × (Fin 3 → ι → ℝ) :=
  let f_n := anisotropyExplicitField Q h_s_n h_e m_n
  let g1n := helmholtzSolve L (ε * dt) (m_n 1 + dt • f_n 1)
  let g2n := helmholtzSolve L (ε * dt) (m_n 2 + dt • f_n 2)
  let m0s := m_n 0 + (g1n * m_n 2 - g2n * m_n 1)
  let f0s := h_s_star 0 + h_e 0
  let g0s := helmholtzSolve L (ε * dt) (m0s + dt • f0s)
  let m1s := m_n 1 + (g2n * m0s - g0s * m_n 2)
  let f1s := -(Q • m1s) + h_s_star 1 + h_e 1
  let g1s := helmholtzSolve L (ε * dt) (m1s + dt • f1s)
  let m2s := m_n 2 + (g0s * m1s - g1s * m0s)
  let m_star : Fin 3 → ι → ℝ := ![m0s, m1s, m2s]
  let m2ss := m_n 2 + (g0s * m1s - g1s * m0s)
  let f2ss := -(Q • m2ss) + h_s_star2 2 + h_e 2
  let g2ss := helmholtzSolve L (ε * dt) (m2ss + dt • f2ss)
  let m1ss := m_n 1 + (g2ss * m0s - g0s * m2ss)
  let f1ss := -(Q • m1ss) + h_s_star2 1 + h_e 1
  let g1ss := helmholtzSolve L (ε * dt) (m1ss + dt • f1ss)
  let m0ss := m_n 0 + (g1ss * m2ss - g2ss * m1ss)
  let m_ss : Fin 3 → ι → ℝ := ![m0ss, m1ss, m2ss]
  let f_ss := anisotropyExplicitField Q h_s_star2 h_e m_ss
  let m_sss := heatFlowStep L α ε dt f_ss m_ss
  (m_star, m_ss, m_sss, projS2Grid m_sss)

theorem sgspmFullStep_def (L : Matrix ι ι ℝ) (ε dt α Q : ℝ)
    (h_s_n h_s_star h_s_star2 h_e m_n : Fin 3 → ι → ℝ) :
    sgspmFullStep L ε dt α Q h_s_n h_s_star h_s_star2 h_e m_n =
      let f_n := anisotropyExplicitField Q h_s_n h_e m_n
      let g1n := helmholtzSolve L (ε * dt) (m_n 1 + dt • f_n 1)
      let g2n := helmholtzSolve L (ε * dt) (m_n 2 + dt • f_n 2)
      let m0s := m_n 0 + (g1n * m_n 2 - g2n * m_n 1)
      let g0s := helmholtzSolve L (ε * dt) (m0s + dt • (h_s_star 0 + h_e 0))
      let m1s := m_n 1 + (g2n * m0s - g0s * m_n 2)
      let g1s := helmholtzSolve L (ε * dt) (m1s + dt • (-(Q • m1s) + h_s_star 1 + h_e 1))
      let m2s := m_n 2 + (g0s * m1s - g1s * m0s)
      let g2ss := helmholtzSolve L (ε * dt) (m2s + dt • (-(Q • m2s) + h_s_star2 2 + h_e 2))
      let m1ss := m_n 1 + (g2ss * m0s - g0s * m2s)
      let g1ss := helmholtzSolve L (ε * dt) (m1ss + dt • (-(Q • m1ss) + h_s_star2 1 + h_e 1))
      let m_ss : Fin 3 → ι → ℝ := ![m_n 0 + (g1ss * m2s - g2ss * m1ss), m1ss, m2s]
      let m_sss := heatFlowStep L α ε dt (anisotropyExplicitField Q h_s_star2 h_e m_ss) m_ss
      (![m0s, m1s, m2s], m_ss, m_sss, projS2Grid m_sss) := rfl

/-- Step 3 of `sgspmFullStep` preserves unit norm at every node where `m^{***}` is nonzero. -/
theorem vec3Norm_sgspmFullStep_eq_one (L : Matrix ι ι ℝ) (ε dt α Q : ℝ)
    (h_s_n h_s_star h_s_star2 h_e m_n : Fin 3 → ι → ℝ) (p : ι)
    (hne : (fun j ↦ (sgspmFullStep L ε dt α Q h_s_n h_s_star h_s_star2 h_e m_n).2.2.1 j p) ≠ 0) :
    vec3Norm
      (fun i ↦ (sgspmFullStep L ε dt α Q h_s_n h_s_star h_s_star2 h_e m_n).2.2.2 i p) = 1 :=
  vec3Norm_projS2Grid_eq_one _ p hne

end Schemes

end Papers.arxiv_2606_28113
