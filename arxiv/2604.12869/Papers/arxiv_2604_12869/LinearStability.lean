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

public import Papers.arxiv_2604_12869.CLVEquation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear Stability of CLV Equilibria and the Projected CLV Operator (PCLO)

This module formalizes Section V.B (`\ref{subsection::linear_stability}`) of Consonni and Magri
(`arXiv:2604.12869v1`), developed under standard Lean axioms:

1. **Projected CLV Operator (PCLO)**: the real linear operator
   `pclo J v δu = (I - v vᵀ) J δu - ⟪v, J v⟫ δu` (Eq. (11))
   and its complexification `pcloComplex J v` on `EuclideanSpace ℂ (Fin d)`.
2. **Fréchet Linearization on `T_v S^{d-1} = vᗮ`**: the full Fréchet derivative
   `clvRhsLinearization J v` of `clvRhs J` at `v`, proving `HasFDerivAt (clvRhs J) ... v` and
   showing that along any unit eigenvector `v` (`J v = μ • v`), `clvRhsLinearization J v` restricts
   to `pclo J v` on the tangent hyperplane `vᗮ`.
3. **Tangent-Space Invariance and Degeneracy**: `pclo J v` preserves `vᗮ`, annihilates the
   projected self-mode `orthProjVec v v = 0`, and acts as `-μ • v` along the radial normal `v`.
4. **Proposition 4 (`\label{eigenvalue_PCLO}` — PCLO Spectrum)**: for any unit real eigenvector
   `v_i` with eigenvalue `μ_i` and any complex (or real) eigenvector `v_j` of `J` with eigenvalue
   `σ_j`, the projected vector `(I - v_i v_iᵀ) v_j` is an eigenvector of `pcloComplex J v_i` with
   eigenvalue `σ_j - μ_i`, and is nonzero whenever `v_j ≠ 0` and `σ_j ≠ μ_i`.
5. **Spectral-Gap Linear Stability Criterion**: a simple real unit eigenvector `v_i` is linearly
   asymptotically stable on `T_{v_i} S^{d-1}` when `σ_j.re < μ_i` for every non-dominant mode
   (`(σ_j - μ_i).re < 0`), while degenerate real eigenspaces (`g > 1`) carry neutral zero modes
   along `T_{v_i}(E ∩ S^{d-1})`.
-/

@[expose] public section

namespace Papers.arxiv_2604_12869

open scoped InnerProductSpace

/-! ### Real Projected CLV Operator (PCLO) -/

/-- The real projected CLV operator (PCLO) associated with a Jacobian matrix `J` and state `v`,
defined by `L_v(δu) = (I - v vᵀ) J δu - ⟪v, J v⟫ δu` (Eq. (11)). -/
noncomputable def pclo {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun δu := orthProjVec v (Matrix.toEuclideanLin J δu) -
    ⟪v, Matrix.toEuclideanLin J v⟫_ℝ • δu
  map_add' δu₁ δu₂ := by
    simp only [map_add, orthProjVec_add, smul_add]
    module
  map_smul' c δu := by
    simp only [map_smul, orthProjVec_smul, RingHom.id_apply, smul_sub, smul_comm c]

@[simp]
theorem pclo_apply {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (v δu : EuclideanSpace ℝ (Fin d)) :
    pclo J v δu =
      orthProjVec v (Matrix.toEuclideanLin J δu) - ⟪v, Matrix.toEuclideanLin J v⟫_ℝ • δu :=
  rfl

/-- Expanded coordinate-free form `L_v(δu) = J δu - ⟪v, J δu⟫ v - ⟪v, J v⟫ δu` of Eq. (11). -/
theorem pclo_expanded {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (v δu : EuclideanSpace ℝ (Fin d)) :
    pclo J v δu =
      Matrix.toEuclideanLin J δu - ⟪v, Matrix.toEuclideanLin J δu⟫_ℝ • v -
        ⟪v, Matrix.toEuclideanLin J v⟫_ℝ • δu :=
  rfl

/-- On the unit sphere `‖v‖ = 1`, `pclo J v δu = (I - v vᵀ) J δu - ile J v • δu`. -/
theorem pclo_eq_sub_ile_smul {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (δu : EuclideanSpace ℝ (Fin d)) :
    pclo J v δu = orthProjVec v (Matrix.toEuclideanLin J δu) - ile J v • δu := by
  rw [pclo_apply, ile_of_norm_eq_one J hv, real_inner_comm]

/-- Around a unit real eigenvector `v` (`J v = μ • v`), `pclo J v δu = (I - v vᵀ) J δu - μ • δu`. -/
theorem pclo_eq_sub_eigenvalue_smul {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {μ : ℝ}
    (hJv : Matrix.toEuclideanLin J v = μ • v) (δu : EuclideanSpace ℝ (Fin d)) :
    pclo J v δu = orthProjVec v (Matrix.toEuclideanLin J δu) - μ • δu := by
  have hμ : ⟪v, Matrix.toEuclideanLin J v⟫_ℝ = μ := by
    rw [hJv, inner_smul_right, real_inner_self_eq_norm_sq, hv]
    ring
  rw [pclo_apply, hμ]

/-- Continuous linear map version of the real PCLO `pclo J v`. -/
noncomputable def pcloCLM {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (pclo J v).toContinuousLinearMap

@[simp]
theorem pcloCLM_apply {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (v δu : EuclideanSpace ℝ (Fin d)) :
    pcloCLM J v δu = pclo J v δu :=
  rfl

/-! ### Complex Embedding, Orthogonal Projection, and Complexified PCLO -/

/-- Canonical embedding of a real Euclidean vector `v : EuclideanSpace ℝ (Fin d)` into
`EuclideanSpace ℂ (Fin d)` via entrywise coercion `ℝ → ℂ`. -/
noncomputable def embedRealToComplex {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (v.ofLp i : ℂ))

@[simp]
theorem embedRealToComplex_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (embedRealToComplex v).ofLp i = (v.ofLp i : ℂ) :=
  rfl

@[simp]
theorem embedRealToComplex_zero {d : ℕ} :
    embedRealToComplex (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i
  simp

theorem embedRealToComplex_add {d : ℕ} (u w : EuclideanSpace ℝ (Fin d)) :
    embedRealToComplex (u + w) = embedRealToComplex u + embedRealToComplex w := by
  ext i
  simp

theorem embedRealToComplex_sub {d : ℕ} (u w : EuclideanSpace ℝ (Fin d)) :
    embedRealToComplex (u - w) = embedRealToComplex u - embedRealToComplex w := by
  ext i
  simp

theorem embedRealToComplex_smul {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    embedRealToComplex (c • v) = (c : ℂ) • embedRealToComplex v := by
  ext i
  simp

/-- The complex inner product of two real-embedded vectors coincides with the coerced real inner
product `⟪u, w⟫_ℝ`. -/
theorem inner_embedRealToComplex {d : ℕ} (u w : EuclideanSpace ℝ (Fin d)) :
    ⟪embedRealToComplex u, embedRealToComplex w⟫_ℂ = (⟪u, w⟫_ℝ : ℂ) := by
  simp only [PiLp.inner_apply, embedRealToComplex_apply, RCLike.inner_apply, Complex.conj_ofReal,
    RCLike.conj_to_real, Complex.ofReal_sum, Complex.ofReal_mul]

theorem inner_embedRealToComplex_self_of_norm_eq_one {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ⟪embedRealToComplex v, embedRealToComplex v⟫_ℂ = 1 := by
  rw [inner_embedRealToComplex, real_inner_self_eq_norm_sq, hv]
  simp

theorem embedRealToComplex_injective {d : ℕ} :
    Function.Injective (@embedRealToComplex d) := by
  intro u w h
  ext i
  exact Complex.ofReal_injective (congrFun (congrArg WithLp.ofLp h) i)

/-- Action of the complexified real matrix `J.map (algebraMap ℝ ℂ)` commutes with
`embedRealToComplex`. -/
theorem toEuclideanLin_complex_embedRealToComplex {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) (embedRealToComplex v) =
      embedRealToComplex (Matrix.toEuclideanLin J v) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Orthogonal projection `(I - v vᵀ) w = w - ⟪v, w⟫_ℂ v` onto `vᗮ` in `EuclideanSpace ℂ (Fin d)`
along a real unit vector `v`. -/
noncomputable def orthProjComplex {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  w - ⟪embedRealToComplex v, w⟫_ℂ • embedRealToComplex v

theorem orthProjComplex_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℂ (Fin d)) :
    orthProjComplex v w = w - ⟪embedRealToComplex v, w⟫_ℂ • embedRealToComplex v :=
  rfl

@[simp]
theorem orthProjComplex_zero_right {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    orthProjComplex v 0 = 0 := by
  simp [orthProjComplex]

theorem orthProjComplex_add {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (w₁ w₂ : EuclideanSpace ℂ (Fin d)) :
    orthProjComplex v (w₁ + w₂) = orthProjComplex v w₁ + orthProjComplex v w₂ := by
  simp only [orthProjComplex, inner_add_right, add_smul]
  module

theorem orthProjComplex_sub {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (w₁ w₂ : EuclideanSpace ℂ (Fin d)) :
    orthProjComplex v (w₁ - w₂) = orthProjComplex v w₁ - orthProjComplex v w₂ := by
  simp only [orthProjComplex, inner_sub_right, sub_smul]
  module

theorem orthProjComplex_smul {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (c : ℂ)
    (w : EuclideanSpace ℂ (Fin d)) :
    orthProjComplex v (c • w) = c • orthProjComplex v w := by
  simp only [orthProjComplex, inner_smul_right, smul_sub, smul_smul]

@[simp]
theorem orthProjComplex_embedRealToComplex_self {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    orthProjComplex v (embedRealToComplex v) = 0 := by
  rw [orthProjComplex_def, inner_embedRealToComplex_self_of_norm_eq_one hv, one_smul, sub_self]

@[simp]
theorem inner_embedRealToComplex_orthProjComplex {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (w : EuclideanSpace ℂ (Fin d)) :
    ⟪embedRealToComplex v, orthProjComplex v w⟫_ℂ = 0 := by
  rw [orthProjComplex_def, inner_sub_right, inner_smul_right,
    inner_embedRealToComplex_self_of_norm_eq_one hv, mul_one, sub_self]

theorem orthProjComplex_idempotent {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (w : EuclideanSpace ℂ (Fin d)) :
    orthProjComplex v (orthProjComplex v w) = orthProjComplex v w := by
  rw [orthProjComplex_def, inner_embedRealToComplex_orthProjComplex hv, zero_smul, sub_zero]

theorem orthProjComplex_embedRealToComplex {d : ℕ}
    (v w : EuclideanSpace ℝ (Fin d)) :
    orthProjComplex v (embedRealToComplex w) = embedRealToComplex (orthProjVec v w) := by
  rw [orthProjComplex_def, inner_embedRealToComplex, orthProjVec_def,
    embedRealToComplex_sub, embedRealToComplex_smul]

/-- Complexified projected CLV operator (PCLO) acting on `EuclideanSpace ℂ (Fin d)`, used to
analyze complex eigenvalues and eigenvectors of the real Jacobian `J`. -/
noncomputable def pcloComplex {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d) where
  toFun δu := orthProjComplex v (Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) δu) -
    (⟪v, Matrix.toEuclideanLin J v⟫_ℝ : ℂ) • δu
  map_add' δu₁ δu₂ := by
    simp only [map_add, orthProjComplex_add, smul_add]
    module
  map_smul' c δu := by
    simp only [map_smul, orthProjComplex_smul, RingHom.id_apply, smul_sub, smul_comm c]

@[simp]
theorem pcloComplex_apply {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (δu : EuclideanSpace ℂ (Fin d)) :
    pcloComplex J v δu =
      orthProjComplex v (Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) δu) -
        (⟪v, Matrix.toEuclideanLin J v⟫_ℝ : ℂ) • δu :=
  rfl

theorem pcloComplex_eq_sub_eigenvalue_smul {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {μ : ℝ}
    (hJv : Matrix.toEuclideanLin J v = μ • v) (δu : EuclideanSpace ℂ (Fin d)) :
    pcloComplex J v δu =
      orthProjComplex v (Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) δu) - (μ : ℂ) • δu := by
  have hμ : ⟪v, Matrix.toEuclideanLin J v⟫_ℝ = μ := by
    rw [hJv, inner_smul_right, real_inner_self_eq_norm_sq, hv]
    ring
  rw [pcloComplex_apply, hμ]

/-- `pcloComplex` restricts to `pclo` on real-embedded perturbation vectors. -/
theorem pcloComplex_embedRealToComplex {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (v δu : EuclideanSpace ℝ (Fin d)) :
    pcloComplex J v (embedRealToComplex δu) = embedRealToComplex (pclo J v δu) := by
  rw [pcloComplex_apply, toEuclideanLin_complex_embedRealToComplex,
    orthProjComplex_embedRealToComplex, pclo_apply, embedRealToComplex_sub,
    embedRealToComplex_smul]

/-! ### Fréchet Linearization of `clvRhs J` on `T_v S^{d-1} = vᗮ` -/

/-- The full Fréchet derivative of the nonlinear CLV vector field
`clvRhs J u = J u - ⟪u, J u⟫ u` at `v : EuclideanSpace ℝ (Fin d)`. -/
noncomputable def clvRhsLinearization {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) J
  L - (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (L v) +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).comp L).smulRight v -
    ⟪v, L v⟫_ℝ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))

@[simp]
theorem clvRhsLinearization_apply {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (v δu : EuclideanSpace ℝ (Fin d)) :
    clvRhsLinearization J v δu =
      Matrix.toEuclideanLin J δu -
        (⟪δu, Matrix.toEuclideanLin J v⟫_ℝ + ⟪v, Matrix.toEuclideanLin J δu⟫_ℝ) • v -
        ⟪v, Matrix.toEuclideanLin J v⟫_ℝ • δu := by
  simp only [clvRhsLinearization, sub_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.toDual_apply_apply]
  have hL : ∀ w, (Matrix.toEuclideanCLM (𝕜 := ℝ) J) w = Matrix.toEuclideanLin J w := by
    intro w
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    rfl
  simp only [hL, real_inner_comm (Matrix.toEuclideanLin J v) δu]

/-- Fréchet differentiability of `clvRhs J` at any `v` with derivative `clvRhsLinearization J v`. -/
theorem hasFDerivAt_clvRhs {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (clvRhs J) (clvRhsLinearization J v) v := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) J
  have hL : HasFDerivAt (fun u ↦ L u) L v := L.hasFDerivAt
  have hid : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ u)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) v := hasFDerivAt_id v
  have hinner : HasFDerivAt (fun u ↦ ⟪u, L u⟫_ℝ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).comp L +
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (L v)) v := by
    refine (hid.inner (𝕜 := ℝ) hL).congr_fderiv ?_
    ext δu
    simp [fderivInnerCLM_apply, real_inner_comm]
  have hsmul : HasFDerivAt (fun u ↦ ⟪u, L u⟫_ℝ • u)
      (⟪v, L v⟫_ℝ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).comp L +
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (L v)).smulRight v) v :=
    hinner.smul hid
  have hfn : (fun u ↦ L u - ⟪u, L u⟫_ℝ • u) = clvRhs J := by
    ext u
    have hLu : L u = Matrix.toEuclideanLin J u := by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      rfl
    simp [clvRhs_def, hLu]
  rw [← hfn]
  refine (hL.sub hsmul).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun δu ↦ ?_
  simp only [clvRhsLinearization, L, sub_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.id_apply]
  module

/-- **Derivation of Eq. (11)**: along a real eigenvector `v` (`J v = μ • v`), for any tangent
perturbation `δu ∈ T_v S^{d-1} = vᗮ` (`⟪v, δu⟫_ℝ = 0`), the Fréchet linearization of `clvRhs J`
coincides with the projected CLV operator `pclo J v`. -/
theorem clvRhsLinearization_eq_pclo_of_orth {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v δu : EuclideanSpace ℝ (Fin d)} {μ : ℝ}
    (hJv : Matrix.toEuclideanLin J v = μ • v) (horth : ⟪v, δu⟫_ℝ = 0) :
    clvRhsLinearization J v δu = pclo J v δu := by
  have hδuJv : ⟪δu, Matrix.toEuclideanLin J v⟫_ℝ = 0 := by
    rw [hJv, inner_smul_right, real_inner_comm, horth, mul_zero]
  rw [clvRhsLinearization_apply, pclo_expanded, hδuJv, zero_add]

/-! ### Tangent-Space Invariance and Degeneracy on `ℝ^d` -/

/-- Along a unit real eigenvector `v` (`J v = μ • v`), the radial normal `v` is an eigenvector of
`pclo J v` with eigenvalue `-μ`. -/
theorem pclo_self_eq_neg_eig_smul {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {μ : ℝ}
    (hJv : Matrix.toEuclideanLin J v = μ • v) :
    pclo J v v = -μ • v := by
  rw [pclo_eq_sub_eigenvalue_smul J hv hJv, hJv, orthProjVec_smul, orthProjVec_self hv,
    smul_zero, zero_sub, neg_smul]

/-- The projected self-mode `orthProjVec v v = 0` vanishes under `pclo J v`, yielding the trivial
zero column/eigenvalue in Eq. (13) and explaining why `pclo J v` is singular on `ℝ^d`. -/
theorem pclo_orthProjVec_self_eq_zero {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    pclo J v (orthProjVec v v) = 0 := by
  rw [orthProjVec_self hv, map_zero]

/-- For any unit vector `v`, `pclo J v` maps the tangent hyperplane `vᗮ` into itself. -/
theorem inner_pclo_self_eq_zero {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v δu : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (horth : ⟪v, δu⟫_ℝ = 0) :
    ⟪v, pclo J v δu⟫_ℝ = 0 := by
  rw [pclo_apply, inner_sub_right, inner_self_orthProjVec hv, inner_smul_right, horth,
    mul_zero, sub_zero]

/-- Complexified tangent-space invariance: `pcloComplex J v` preserves `{δu | ⟪v, δu⟫_ℂ = 0}`. -/
theorem inner_embedRealToComplex_pcloComplex_eq_zero {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {δu : EuclideanSpace ℂ (Fin d)}
    (horth : ⟪embedRealToComplex v, δu⟫_ℂ = 0) :
    ⟪embedRealToComplex v, pcloComplex J v δu⟫_ℂ = 0 := by
  rw [pcloComplex_apply, inner_sub_right, inner_embedRealToComplex_orthProjComplex hv,
    inner_smul_right, horth, mul_zero, sub_zero]

/-- Flow invariance of the tangent space `T_v S^{d-1} = vᗮ` under the linearized ODE
`d(δu)/dt = pclo J v (δu t)`: if `⟪v, δu t₀⟫_ℝ = 0` and `‖v‖ = 1`, then `⟪v, δu t⟫_ℝ = 0` for
all `t : ℝ`. -/
theorem inner_eq_zero_of_hasDerivAt_pclo {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {δu : ℝ → EuclideanSpace ℝ (Fin d)}
    (hδu : ∀ t : ℝ, HasDerivAt δu (pclo J v (δu t)) t)
    {t₀ : ℝ} (ht₀ : ⟪v, δu t₀⟫_ℝ = 0) (t : ℝ) :
    ⟪v, δu t⟫_ℝ = 0 := by
  let α : ℝ := ⟪v, Matrix.toEuclideanLin J v⟫_ℝ
  let φ : ℝ → ℝ := fun s ↦ ⟪v, δu s⟫_ℝ
  have hφ : ∀ s : ℝ, HasDerivAt φ (-α * φ s) s := by
    intro s
    have h1 : HasDerivAt φ ⟪v, pclo J v (δu s)⟫_ℝ s := by
      simpa using (hasDerivAt_const s v).inner (𝕜 := ℝ) (hδu s)
    have hval : ⟪v, pclo J v (δu s)⟫_ℝ = -α * φ s := by
      rw [pclo_apply, inner_sub_right, inner_self_orthProjVec hv, inner_smul_right]
      simp only [α, φ]
      ring
    rwa [hval] at h1
  let h : ℝ → ℝ := fun s ↦ φ s * Real.exp (α * s)
  have hh : ∀ s : ℝ, HasDerivAt h 0 s := by
    intro s
    have hexp : HasDerivAt (fun τ ↦ Real.exp (α * τ)) (Real.exp (α * s) * α) s := by
      simpa using ((hasDerivAt_id s).const_mul α).exp
    have hmul := (hφ s).mul hexp
    have hzero : (-α * φ s) * Real.exp (α * s) + φ s * (Real.exp (α * s) * α) = 0 := by
      ring
    rwa [hzero] at hmul
  have hconst : h t = h t₀ :=
    is_const_of_deriv_eq_zero (fun s ↦ (hh s).differentiableAt) (fun s ↦ (hh s).deriv) t t₀
  have ht₀_zero : h t₀ = 0 := by
    simp [h, φ, ht₀]
  rw [ht₀_zero] at hconst
  exact (mul_eq_zero.mp hconst).resolve_right (Real.exp_pos (α * t)).ne'

/-! ### Proposition 4: Eigenvectors and Eigenvalues of the PCLO -/

/-- Intertwining identity (Eq. (12)) between `pclo J v_i` and `orthProjVec v_i` when `v_i` is a
unit real eigenvector of `J` with eigenvalue `μ_i`:
`L_{v_i} (I - v_i v_iᵀ) w = (I - v_i v_iᵀ) (J - μ_i I) w`. -/
theorem pclo_orthProjVec_eq {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v_i : EuclideanSpace ℝ (Fin d)} (hv_i : ‖v_i‖ = 1) {μ_i : ℝ}
    (hJv_i : Matrix.toEuclideanLin J v_i = μ_i • v_i) (w : EuclideanSpace ℝ (Fin d)) :
    pclo J v_i (orthProjVec v_i w) =
      orthProjVec v_i (Matrix.toEuclideanLin J w - μ_i • w) := by
  have hJproj : Matrix.toEuclideanLin J (orthProjVec v_i w) =
      Matrix.toEuclideanLin J w - (⟪v_i, w⟫_ℝ * μ_i) • v_i := by
    rw [orthProjVec_def, map_sub, map_smul, hJv_i, smul_smul]
  rw [pclo_eq_sub_eigenvalue_smul J hv_i hJv_i, hJproj, orthProjVec_sub, orthProjVec_smul,
    orthProjVec_self hv_i, smul_zero, sub_zero, orthProjVec_sub, orthProjVec_smul]

/-- **Proposition 4 (Real Case)**: for a unit real eigenvector `v_i` (`J v_i = μ_i • v_i`) and
any real eigenvector `v_j` (`J v_j = μ_j • v_j`), the projected vector `(I - v_i v_iᵀ) v_j` is an
eigenvector of `pclo J v_i` with eigenvalue `μ_j - μ_i`. -/
theorem prop4_pclo_eigenvector_real {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v_i v_j : EuclideanSpace ℝ (Fin d)} (hv_i : ‖v_i‖ = 1) {μ_i μ_j : ℝ}
    (hJv_i : Matrix.toEuclideanLin J v_i = μ_i • v_i)
    (hJv_j : Matrix.toEuclideanLin J v_j = μ_j • v_j) :
    pclo J v_i (orthProjVec v_i v_j) = (μ_j - μ_i) • orthProjVec v_i v_j := by
  rw [pclo_orthProjVec_eq J hv_i hJv_i, hJv_j, ← sub_smul, orthProjVec_smul]

/-- Complex intertwining identity between `pcloComplex J v_i` and `orthProjComplex v_i` when
`v_i` is a unit real eigenvector of `J` with eigenvalue `μ_i`. -/
theorem pcloComplex_orthProjComplex_eq {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v_i : EuclideanSpace ℝ (Fin d)} (hv_i : ‖v_i‖ = 1) {μ_i : ℝ}
    (hJv_i : Matrix.toEuclideanLin J v_i = μ_i • v_i) (w : EuclideanSpace ℂ (Fin d)) :
    pcloComplex J v_i (orthProjComplex v_i w) =
      orthProjComplex v_i (Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) w - (μ_i : ℂ) • w) := by
  have hJv_iC : Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) (embedRealToComplex v_i) =
      (μ_i : ℂ) • embedRealToComplex v_i := by
    rw [toEuclideanLin_complex_embedRealToComplex, hJv_i, embedRealToComplex_smul]
  have hJproj : Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) (orthProjComplex v_i w) =
      Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) w -
        (⟪embedRealToComplex v_i, w⟫_ℂ * (μ_i : ℂ)) • embedRealToComplex v_i := by
    rw [orthProjComplex_def, map_sub, map_smul, hJv_iC, smul_smul]
  rw [pcloComplex_eq_sub_eigenvalue_smul J hv_i hJv_i, hJproj, orthProjComplex_sub,
    orthProjComplex_smul, orthProjComplex_embedRealToComplex_self hv_i, smul_zero, sub_zero,
    orthProjComplex_sub, orthProjComplex_smul]

/-- **Proposition 4 (`\label{eigenvalue_PCLO}`, General Complex Case)**: for a unit real
eigenvector `v_i` (`J v_i = μ_i • v_i`) and any complex eigenvector `v_j` of `J` with eigenvalue
`σ_j : ℂ`, the projected vector `(I - v_i v_iᵀ) v_j` is an eigenvector of `pcloComplex J v_i`
with eigenvalue `σ_j - μ_i`. -/
theorem prop4_pclo_eigenvector_complex {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v_i : EuclideanSpace ℝ (Fin d)} (hv_i : ‖v_i‖ = 1) {μ_i : ℝ}
    (hJv_i : Matrix.toEuclideanLin J v_i = μ_i • v_i)
    {v_j : EuclideanSpace ℂ (Fin d)} {σ_j : ℂ}
    (hJv_j : Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) v_j = σ_j • v_j) :
    pcloComplex J v_i (orthProjComplex v_i v_j) =
      (σ_j - (μ_i : ℂ)) • orthProjComplex v_i v_j := by
  rw [pcloComplex_orthProjComplex_eq J hv_i hJv_i, hJv_j, ← sub_smul, orthProjComplex_smul]

/-- Non-vanishing of projected real eigenvectors: if `v_j ≠ 0` has real eigenvalue `μ_j ≠ μ_i`,
then `orthProjVec v_i v_j ≠ 0` is a genuine nontrivial eigenvector of `pclo J v_i`. -/
theorem prop4_pclo_projected_eigenvector_real_ne_zero {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v_i v_j : EuclideanSpace ℝ (Fin d)} {μ_i μ_j : ℝ}
    (hJv_i : Matrix.toEuclideanLin J v_i = μ_i • v_i)
    (hJv_j : Matrix.toEuclideanLin J v_j = μ_j • v_j)
    (hv_j : v_j ≠ 0) (hμ : μ_j ≠ μ_i) :
    orthProjVec v_i v_j ≠ 0 := by
  intro hzero
  have hv_j_eq : v_j = ⟪v_i, v_j⟫_ℝ • v_i := sub_eq_zero.mp hzero
  have h1 : Matrix.toEuclideanLin J v_j = μ_j • v_j := hJv_j
  have h2 : Matrix.toEuclideanLin J v_j = μ_i • v_j := by
    conv_lhs => rw [hv_j_eq]
    rw [map_smul, hJv_i, smul_comm, ← hv_j_eq]
  have hdiff : (μ_j - μ_i) • v_j = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  rcases smul_eq_zero.mp hdiff with hμ0 | hv0
  · exact hμ (sub_eq_zero.mp hμ0)
  · exact hv_j hv0

/-- Non-vanishing of projected complex eigenvectors: if `v_j ≠ 0` is a complex eigenvector of `J`
with eigenvalue `σ_j ≠ (μ_i : ℂ)`, then `orthProjComplex v_i v_j ≠ 0` is a genuine nontrivial
eigenvector of `pcloComplex J v_i` with eigenvalue `σ_j - (μ_i : ℂ)`. -/
theorem prop4_pclo_projected_eigenvector_ne_zero {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v_i : EuclideanSpace ℝ (Fin d)} {μ_i : ℝ}
    (hJv_i : Matrix.toEuclideanLin J v_i = μ_i • v_i)
    {v_j : EuclideanSpace ℂ (Fin d)} {σ_j : ℂ}
    (hJv_j : Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) v_j = σ_j • v_j)
    (hv_j : v_j ≠ 0) (hσ : σ_j ≠ (μ_i : ℂ)) :
    orthProjComplex v_i v_j ≠ 0 := by
  intro hzero
  have hv_j_eq : v_j = ⟪embedRealToComplex v_i, v_j⟫_ℂ • embedRealToComplex v_i :=
    sub_eq_zero.mp hzero
  have hJv_iC : Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) (embedRealToComplex v_i) =
      (μ_i : ℂ) • embedRealToComplex v_i := by
    rw [toEuclideanLin_complex_embedRealToComplex, hJv_i, embedRealToComplex_smul]
  have h2 : Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) v_j = (μ_i : ℂ) • v_j := by
    conv_lhs => rw [hv_j_eq]
    rw [map_smul, hJv_iC, smul_comm, ← hv_j_eq]
  have hdiff : (σ_j - (μ_i : ℂ)) • v_j = 0 := by
    rw [sub_smul, ← hJv_j, ← h2, sub_self]
  rcases smul_eq_zero.mp hdiff with hσ0 | hv0
  · exact hσ (sub_eq_zero.mp hσ0)
  · exact hv_j hv0

/-! ### Spectral-Gap Linear Stability Criterion -/

/-- **Complex PCLO Eigenmode Evolution**: along a projected complex eigenmode
`w = orthProjComplex v_i v_j`, the trajectory `δu(t) = exp((σ_j - μ_i) t) • w` solves the
linearized complex PCLO equation `d(δu)/dt = pcloComplex J v_i (δu t)` with Euclidean norm
`exp((σ_j.re - μ_i) t) * ‖w‖`. -/
theorem hasDerivAt_pcloComplex_eigenmode {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v_i : EuclideanSpace ℝ (Fin d)} (hv_i : ‖v_i‖ = 1) {μ_i : ℝ}
    (hJv_i : Matrix.toEuclideanLin J v_i = μ_i • v_i)
    {v_j : EuclideanSpace ℂ (Fin d)} {σ_j : ℂ}
    (hJv_j : Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) v_j = σ_j • v_j) (t : ℝ) :
    let w := orthProjComplex v_i v_j
    let δu : ℝ → EuclideanSpace ℂ (Fin d) :=
      fun s ↦ Complex.exp ((σ_j - (μ_i : ℂ)) * (s : ℂ)) • w
    HasDerivAt δu (pcloComplex J v_i (δu t)) t ∧
      ‖δu t‖ = Real.exp ((σ_j.re - μ_i) * t) * ‖w‖ := by
  dsimp only
  set w := orthProjComplex v_i v_j
  refine ⟨?_, ?_⟩
  · have harg : HasDerivAt (fun s : ℝ ↦ (σ_j - (μ_i : ℂ)) * (s : ℂ))
        ((σ_j - (μ_i : ℂ)) * 1) t :=
      (hasDerivAt_id t).ofReal_comp.const_mul (σ_j - (μ_i : ℂ))
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp ((σ_j - (μ_i : ℂ)) * (s : ℂ)))
        (Complex.exp ((σ_j - (μ_i : ℂ)) * (t : ℂ)) * (σ_j - (μ_i : ℂ))) t := by
      simpa using harg.cexp
    have hsmul : HasDerivAt
        (fun s : ℝ ↦ Complex.exp ((σ_j - (μ_i : ℂ)) * (s : ℂ)) • w)
        ((Complex.exp ((σ_j - (μ_i : ℂ)) * (t : ℂ)) * (σ_j - (μ_i : ℂ))) • w) t :=
      hexp.smul_const w
    have hval : pcloComplex J v_i (Complex.exp ((σ_j - (μ_i : ℂ)) * (t : ℂ)) • w) =
        (Complex.exp ((σ_j - (μ_i : ℂ)) * (t : ℂ)) * (σ_j - (μ_i : ℂ))) • w := by
      rw [map_smul, prop4_pclo_eigenvector_complex J hv_i hJv_i hJv_j, smul_smul]
    rwa [hval]
  · rw [norm_smul, Complex.norm_exp]
    simp [sub_mul]

/-- **Spectral-Gap Linear Stability Criterion**: when the real eigenvalue `μ_i` strictly
dominates `σ_j.re` (`σ_j.re < μ_i`), the projected eigenmode perturbation
`δu(t) = exp((σ_j - μ_i) t) • orthProjComplex v_i v_j` decays exponentially to `0` as
`t → ∞`. -/
theorem tendsto_zero_pcloComplex_eigenmode_of_re_lt {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v_i : EuclideanSpace ℝ (Fin d)} (hv_i : ‖v_i‖ = 1) {μ_i : ℝ}
    (hJv_i : Matrix.toEuclideanLin J v_i = μ_i • v_i)
    {v_j : EuclideanSpace ℂ (Fin d)} {σ_j : ℂ}
    (hJv_j : Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) v_j = σ_j • v_j)
    (hdom : σ_j.re < μ_i) :
    Filter.Tendsto
      (fun t : ℝ ↦ Complex.exp ((σ_j - (μ_i : ℂ)) * (t : ℂ)) • orthProjComplex v_i v_j)
      Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun t : ℝ ↦
      ‖Complex.exp ((σ_j - (μ_i : ℂ)) * (t : ℂ)) • orthProjComplex v_i v_j‖) =
      fun t : ℝ ↦ Real.exp ((σ_j.re - μ_i) * t) * ‖orthProjComplex v_i v_j‖ := by
    ext t
    exact (hasDerivAt_pcloComplex_eigenmode J hv_i hJv_i hJv_j t).2
  rw [hnorm]
  have hlin : Filter.Tendsto (fun t : ℝ ↦ (σ_j.re - μ_i) * t) Filter.atTop Filter.atBot :=
    Filter.tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hdom)
  simpa using (Real.tendsto_exp_atBot.comp hlin).mul_const ‖orthProjComplex v_i v_j‖

/-- **Linear Instability of Subdominant Eigenvectors**: if another nonzero mode `v_j` has an
eigenvalue `σ_j` with `μ_i < σ_j.re`, then the projected perturbation
`δu(t) = exp((σ_j - μ_i) t) • orthProjComplex v_i v_j` grows strictly in norm for all `t > 0`,
so `v_i` is linearly unstable on `T_{v_i} S^{d-1}`. -/
theorem norm_pcloComplex_eigenmode_gt_of_re_gt {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v_i : EuclideanSpace ℝ (Fin d)} (hv_i : ‖v_i‖ = 1) {μ_i : ℝ}
    (hJv_i : Matrix.toEuclideanLin J v_i = μ_i • v_i)
    {v_j : EuclideanSpace ℂ (Fin d)} {σ_j : ℂ}
    (hJv_j : Matrix.toEuclideanLin (J.map (algebraMap ℝ ℂ)) v_j = σ_j • v_j)
    (hv_j : v_j ≠ 0) (hgt : μ_i < σ_j.re) {t : ℝ} (ht : 0 < t) :
    ‖orthProjComplex v_i v_j‖ <
      ‖Complex.exp ((σ_j - (μ_i : ℂ)) * (t : ℂ)) • orthProjComplex v_i v_j‖ := by
  have hσ : σ_j ≠ (μ_i : ℂ) := by
    intro heq
    rw [heq, Complex.ofReal_re] at hgt
    exact lt_irrefl _ hgt
  have hw_ne : orthProjComplex v_i v_j ≠ 0 :=
    prop4_pclo_projected_eigenvector_ne_zero J hJv_i hJv_j hv_j hσ
  have hw_pos : 0 < ‖orthProjComplex v_i v_j‖ := norm_pos_iff.mpr hw_ne
  rw [(hasDerivAt_pcloComplex_eigenmode J hv_i hJv_i hJv_j t).2]
  have hexp_gt : 1 < Real.exp ((σ_j.re - μ_i) * t) :=
    Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hgt) ht)
  nlinarith

/-- **Degenerate Eigenspace Neutral Mode (`g > 1`)**: when two non-collinear real eigenvectors
`v_i` and `v_j` share the same eigenvalue `μ_i`, the projected tangent direction
`orthProjVec v_i v_j` is nonzero and lies in the kernel of `pclo J v_i` (zero spectral gap along
the fixed-point equator `E ∩ S^{d-1}`). -/
theorem pclo_degenerate_neutral_eigenvalue {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v_i v_j : EuclideanSpace ℝ (Fin d)} (hv_i : ‖v_i‖ = 1) {μ_i : ℝ}
    (hJv_i : Matrix.toEuclideanLin J v_i = μ_i • v_i)
    (hJv_j : Matrix.toEuclideanLin J v_j = μ_i • v_j)
    (hnot_colin : ¬ ∃ c : ℝ, v_j = c • v_i) :
    orthProjVec v_i v_j ≠ 0 ∧ pclo J v_i (orthProjVec v_i v_j) = 0 := by
  refine ⟨?_, ?_⟩
  · intro hzero
    exact hnot_colin ⟨⟪v_i, v_j⟫_ℝ, sub_eq_zero.mp hzero⟩
  · rw [prop4_pclo_eigenvector_real J hv_i hJv_i hJv_j, sub_self, zero_smul]

/-- **Exponential Modal Decay Dictated by the Spectral Gap**: along the real projected eigenmode
`w = orthProjVec v_i v_j`, the trajectory `δu(t) = exp((μ_j - μ_i) t) • w` solves the linearized
CLV equation `d(δu)/dt = pclo J v_i (δu t)` with norm `exp((μ_j - μ_i) t) * ‖w‖`. -/
theorem hasDerivAt_pclo_eigenmode {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {v_i v_j : EuclideanSpace ℝ (Fin d)} (hv_i : ‖v_i‖ = 1) {μ_i μ_j : ℝ}
    (hJv_i : Matrix.toEuclideanLin J v_i = μ_i • v_i)
    (hJv_j : Matrix.toEuclideanLin J v_j = μ_j • v_j) (t : ℝ) :
    let w := orthProjVec v_i v_j
    let δu : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ Real.exp ((μ_j - μ_i) * s) • w
    HasDerivAt δu (pclo J v_i (δu t)) t ∧ ‖δu t‖ = Real.exp ((μ_j - μ_i) * t) * ‖w‖ := by
  dsimp only
  set w := orthProjVec v_i v_j
  refine ⟨?_, ?_⟩
  · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((μ_j - μ_i) * s))
        (Real.exp ((μ_j - μ_i) * t) * (μ_j - μ_i)) t := by
      simpa using ((hasDerivAt_id t).const_mul (μ_j - μ_i)).exp
    have hsmul : HasDerivAt (fun s : ℝ ↦ Real.exp ((μ_j - μ_i) * s) • w)
        ((Real.exp ((μ_j - μ_i) * t) * (μ_j - μ_i)) • w) t :=
      hexp.smul_const w
    have hval : pclo J v_i (Real.exp ((μ_j - μ_i) * t) • w) =
        (Real.exp ((μ_j - μ_i) * t) * (μ_j - μ_i)) • w := by
      rw [map_smul, prop4_pclo_eigenvector_real J hv_i hJv_i hJv_j, smul_smul]
    rwa [hval]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

end Papers.arxiv_2604_12869
