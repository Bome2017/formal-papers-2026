module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bachmayr, Sebastian Krämer, Max
   Pfeffer, "Low-rank eigenvalue solvers for block-sparse matrix product states",
   arXiv:2604.16118v1, https://arxiv.org/abs/2604.16118. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Rayleigh Quotient Perturbation and Angle Bounds

Formalization of Appendices A.2 and A.3 (`sec:rayqup` and `sec:anglebound`) of
Markus Bachmayr, Sebastian Krämer, and Max Pfeffer, *Low-rank eigenvalue solvers for
block-sparse matrix product states* (`arXiv:2604.16118v1`).

All results are established on a general real inner product space `V` with a symmetric linear
operator `B : V →ₗ[ℝ] V`, without assuming `FiniteDimensional ℝ V`.

## Main declarations

* `rayleighMu`, `resNorm`, `acuteAngle`, `projOp`: Rayleigh quotient, normalized residual,
  acute vector angle in `[0, π / 2]`, and projected operator onto a subspace admitting an
  orthogonal projection.
* `exists_ritzBasis_twoDim`, `rayleighMu_mem_Icc_twoDim`, `temple_eq_twoDim`: two-dimensional
  Ritz eigenbasis and the two-dimensional Temple equality (`lem:temple`).
* `rayleighMu_twoDim_signed`, `rayleighMu_sub_twoDim_le`, `erratum_prop_X_unsigned_eq_false`:
  exact signed two-dimensional Rayleigh-quotient rotation identity, sharp unsigned inequality
  repairing `prop:X`, and a concrete counterexample on `ℝ²` refuting the unsigned equality.
* `arccot`, `pertAuxF`, `pertBoundG`, `pertBoundG_eq_max`, `continuousOn_pertBoundG`,
  `pertBoundG_mono_alpha`, `pertBoundG_mono_s`, `pertBoundG_mono_t`: monotonicity and
  continuity of the auxiliary perturbation function (`lem:gfun`).
* `rayleighMu_perturbation_bound`, `rayleighMu_perturbation_bound_sharp`: Rayleigh quotient
  perturbation lower bound (`thm:pertbound`) and its sharpness on invariant 2D subspaces.
* `sin_sq_acuteAngle_le_of_rayleighMu`, `sin_sq_acuteAngle_le_of_mul_le`: sine-squared angle
  bounds in terms of the Rayleigh quotient (`sinbound`).
* `qLowerBound`, `rayleighMu_div_ge_qLowerBound`, `rayleighMu_div_ge_qLowerBound_of_le_div_sqrt`,
  `sin_sq_le_inv_one_add_of_rayleighMu_ge`: residual-based Rayleigh quotient lower bound
  (`qbound`) and sufficient Rayleigh-quotient condition (`gammacoresp`).

## Source correspondence (`BKPsqpinvit.tex`, `arXiv:2604.16118v1`)

* `lem:temple` (L2184–2195): `temple_eq_twoDim`
* `prop:X` (L2197–2260): `rayleighMu_twoDim_signed`, `rayleighMu_sub_twoDim_le`,
  `erratum_prop_X_unsigned_eq_false`
* `lem:gfun` (L2274–2294): `pertBoundG_eq_max`, `continuousOn_pertBoundG`,
  `pertBoundG_mono_alpha`, `pertBoundG_mono_s`, `pertBoundG_mono_t`, `pertAuxF_le_pertBoundG`
* `thm:pertbound` & sharpness remark (L2128–2148, L2311–2333):
  `rayleighMu_perturbation_bound`, `rayleighMu_perturbation_bound_sharp`
* `sinbound` (L2343–2360): `sin_sq_acuteAngle_le_of_rayleighMu`, `sin_sq_acuteAngle_le_of_mul_le`
* `qbound` & `gammacoresp` (L2363–2419): `rayleighMu_div_ge_qLowerBound`,
  `rayleighMu_div_ge_qLowerBound_of_le_div_sqrt`, `sin_sq_le_inv_one_add_of_rayleighMu_ge`

## Formalization Notes

* Lemma `prop:X` (`BKPsqpinvit.tex`, L2197–2206, `arXiv:2604.16118v1`) states an equality for
  the unsigned angle `β = ∠(v, p)` that corresponds only to rotation toward the lower Ritz
  eigenvector; rotating toward the upper Ritz eigenvector requires the opposite sign.
  `erratum_prop_X_unsigned_eq_false` gives a counterexample on `EuclideanSpace ℝ (Fin 2)` with
  `B = diag(2, 0)`, `v = (1, 1)`, `p = (1, 0)`; `rayleighMu_twoDim_signed` and
  `rayleighMu_sub_twoDim_le` provide the exact signed identity and the sharp unsigned bound
  used to prove `thm:pertbound`.
-/

namespace Papers.arxiv_2604_16118

open scoped InnerProductSpace

public section

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### 1. Rayleigh quotient, residual, acute angle, and projected operator -/

/-- The Rayleigh quotient `μ(v) = ⟪B v, v⟫ / ⟪v, v⟫` of a linear operator `B` at `v`. -/
def rayleighMu (B : V →ₗ[ℝ] V) (v : V) : ℝ :=
  ⟪B v, v⟫_ℝ / ⟪v, v⟫_ℝ

theorem rayleighMu_def (B : V →ₗ[ℝ] V) (v : V) :
    rayleighMu B v = ⟪B v, v⟫_ℝ / ⟪v, v⟫_ℝ := by rfl

theorem rayleighMu_smul (B : V →ₗ[ℝ] V) {c : ℝ} (hc : c ≠ 0) (v : V) :
    rayleighMu B (c • v) = rayleighMu B v := by
  have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
  rw [rayleighMu_def, rayleighMu_def, map_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_assoc,
    mul_div_mul_left _ _ hc2]

@[simp]
theorem rayleighMu_neg (B : V →ₗ[ℝ] V) (v : V) :
    rayleighMu B (-v) = rayleighMu B v := by
  simpa using rayleighMu_smul B (by norm_num : (-1 : ℝ) ≠ 0) v

theorem rayleighMu_eq_inner_of_norm_eq_one (B : V →ₗ[ℝ] V) {v : V} (hv : ‖v‖ = 1) :
    rayleighMu B v = ⟪B v, v⟫_ℝ := by
  rw [rayleighMu_def, real_inner_self_eq_norm_sq, hv, one_pow, div_one]

theorem rayleighMu_mul_norm_sq (B : V →ₗ[ℝ] V) {v : V} (hv : v ≠ 0) :
    rayleighMu B v * ‖v‖ ^ 2 = ⟪B v, v⟫_ℝ := by
  rw [rayleighMu_def, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity)]

theorem rayleighMu_eq_of_apply_eq_smul (B : V →ₗ[ℝ] V) {μ : ℝ} {v : V}
    (hv : v ≠ 0) (hBv : B v = μ • v) :
    rayleighMu B v = μ := by
  rw [rayleighMu_def, hBv, real_inner_smul_left,
    mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hv)]

/-- The normalized residual `ϱ(v) = ‖B v - μ(v) v‖ / ‖v‖` of a linear operator `B` at `v`. -/
def resNorm (B : V →ₗ[ℝ] V) (v : V) : ℝ :=
  ‖B v - rayleighMu B v • v‖ / ‖v‖

theorem resNorm_def (B : V →ₗ[ℝ] V) (v : V) :
    resNorm B v = ‖B v - rayleighMu B v • v‖ / ‖v‖ := by rfl

theorem resNorm_nonneg (B : V →ₗ[ℝ] V) (v : V) : 0 ≤ resNorm B v :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem resNorm_smul (B : V →ₗ[ℝ] V) {c : ℝ} (hc : c ≠ 0) (v : V) :
    resNorm B (c • v) = resNorm B v := by
  rw [resNorm_def, resNorm_def, rayleighMu_smul B hc, map_smul, smul_comm, ← smul_sub,
    norm_smul, norm_smul, Real.norm_eq_abs, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

@[simp]
theorem resNorm_neg (B : V →ₗ[ℝ] V) (v : V) : resNorm B (-v) = resNorm B v := by
  simpa using resNorm_smul B (by norm_num : (-1 : ℝ) ≠ 0) v

theorem resNorm_eq_norm_of_norm_eq_one (B : V →ₗ[ℝ] V) {v : V} (hv : ‖v‖ = 1) :
    resNorm B v = ‖B v - rayleighMu B v • v‖ := by
  rw [resNorm_def, hv, div_one]

/-- For a unit vector `v`, the squared normalized residual satisfies
`ϱ(v)² = ‖B v‖² - μ(v)²`. -/
theorem resNorm_sq_eq (B : V →ₗ[ℝ] V) {v : V} (hv : ‖v‖ = 1) :
    resNorm B v ^ 2 = ‖B v‖ ^ 2 - rayleighMu B v ^ 2 := by
  rw [resNorm_eq_norm_of_norm_eq_one B hv, norm_sub_sq_real, real_inner_smul_right,
    ← rayleighMu_eq_inner_of_norm_eq_one B hv, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
  ring

theorem resNorm_eq_zero_of_apply_eq_smul (B : V →ₗ[ℝ] V) {μ : ℝ} {v : V}
    (hv : v ≠ 0) (hBv : B v = μ • v) :
    resNorm B v = 0 := by
  rw [resNorm_def, rayleighMu_eq_of_apply_eq_smul B hv hBv, hBv, sub_self, norm_zero, zero_div]

/-- The acute angle `∠(u, v) = arccos(|⟪u, v⟫| / (‖u‖ * ‖v‖)) ∈ [0, π / 2]` between two vectors
in a real inner product space. -/
def acuteAngle (u v : V) : ℝ :=
  Real.arccos (|⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖))

theorem acuteAngle_def (u v : V) :
    acuteAngle u v = Real.arccos (|⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖)) := by rfl

private theorem abs_inner_div_norm_mul_norm_mem_Icc (u v : V) :
    |⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ?_⟩
  have h1 := abs_real_inner_div_norm_mul_norm_le_one u v
  rwa [abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))] at h1

theorem acuteAngle_nonneg (u v : V) : 0 ≤ acuteAngle u v :=
  Real.arccos_nonneg _

theorem acuteAngle_le_pi_div_two (u v : V) : acuteAngle u v ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (abs_inner_div_norm_mul_norm_mem_Icc u v).1

theorem cos_acuteAngle (u v : V) :
    Real.cos (acuteAngle u v) = |⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖) := by
  have h := abs_inner_div_norm_mul_norm_mem_Icc u v
  exact Real.cos_arccos (by linarith [h.1]) h.2

theorem cos_acuteAngle_nonneg (u v : V) : 0 ≤ Real.cos (acuteAngle u v) := by
  rw [cos_acuteAngle]
  exact (abs_inner_div_norm_mul_norm_mem_Icc u v).1

theorem sin_acuteAngle_nonneg (u v : V) : 0 ≤ Real.sin (acuteAngle u v) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (acuteAngle_nonneg u v)
    (le_trans (acuteAngle_le_pi_div_two u v) (by linarith [Real.pi_pos]))

theorem sin_sq_acuteAngle (u v : V) :
    Real.sin (acuteAngle u v) ^ 2 = 1 - (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) ^ 2 := by
  have hsq := Real.sin_sq_add_cos_sq (acuteAngle u v)
  rw [cos_acuteAngle, div_pow, sq_abs, ← div_pow] at hsq
  linarith

theorem acuteAngle_comm (u v : V) : acuteAngle u v = acuteAngle v u := by
  rw [acuteAngle_def, acuteAngle_def, real_inner_comm, mul_comm]

theorem acuteAngle_eq_angle_of_inner_nonneg {u v : V} (h : 0 ≤ ⟪u, v⟫_ℝ) :
    acuteAngle u v = InnerProductGeometry.angle u v := by
  rw [acuteAngle_def, InnerProductGeometry.angle, abs_of_nonneg h]

theorem acuteAngle_smul_left {c : ℝ} (hc : c ≠ 0) (u v : V) :
    acuteAngle (c • u) v = acuteAngle u v := by
  rw [acuteAngle_def, acuteAngle_def, real_inner_smul_left, abs_mul, norm_smul, Real.norm_eq_abs,
    mul_assoc, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

theorem acuteAngle_smul_right {c : ℝ} (hc : c ≠ 0) (u v : V) :
    acuteAngle u (c • v) = acuteAngle u v := by
  rw [acuteAngle_comm, acuteAngle_smul_left hc, acuteAngle_comm]

@[simp]
theorem acuteAngle_neg_left (u v : V) : acuteAngle (-u) v = acuteAngle u v := by
  simpa using acuteAngle_smul_left (by norm_num : (-1 : ℝ) ≠ 0) u v

@[simp]
theorem acuteAngle_neg_right (u v : V) : acuteAngle u (-v) = acuteAngle u v := by
  simpa using acuteAngle_smul_right (by norm_num : (-1 : ℝ) ≠ 0) u v

@[simp]
theorem acuteAngle_self {u : V} (hu : u ≠ 0) : acuteAngle u u = 0 := by
  rw [acuteAngle_def, real_inner_self_eq_norm_mul_norm,
    abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg u)),
    div_self (mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hu)), Real.arccos_one]

theorem sin_acuteAngle_eq_sin_angle (u v : V) :
    Real.sin (acuteAngle u v) = Real.sin (InnerProductGeometry.angle u v) := by
  have h1 := sin_acuteAngle_nonneg u v
  have h2 := InnerProductGeometry.sin_angle_nonneg u v
  have hsq : Real.sin (acuteAngle u v) ^ 2 = Real.sin (InnerProductGeometry.angle u v) ^ 2 := by
    rw [sin_sq_acuteAngle]
    have hc := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)
    rw [InnerProductGeometry.cos_angle] at hc
    linarith
  nlinarith

/-- The orthogonally projected operator `B_𝒳 = P_𝒳 B P_𝒳ᵀ : 𝒳 →ₗ[ℝ] 𝒳` on a subspace `𝒳`
admitting an orthogonal projection. -/
def projOp (B : V →ₗ[ℝ] V) (𝒳 : Submodule ℝ V) [𝒳.HasOrthogonalProjection] : 𝒳 →ₗ[ℝ] 𝒳 :=
  𝒳.orthogonalProjectionOnto.toLinearMap.comp (B.comp 𝒳.subtype)

@[simp]
theorem projOp_apply (B : V →ₗ[ℝ] V) (𝒳 : Submodule ℝ V) [𝒳.HasOrthogonalProjection] (x : 𝒳) :
    projOp B 𝒳 x = 𝒳.orthogonalProjectionOnto (B x) := by rfl

theorem inner_projOp (B : V →ₗ[ℝ] V) (𝒳 : Submodule ℝ V) [𝒳.HasOrthogonalProjection]
    (x y : 𝒳) :
    ⟪projOp B 𝒳 x, y⟫_ℝ = ⟪B x, y⟫_ℝ := by
  change ⟪(𝒳.orthogonalProjectionOnto (B x) : V), (y : V)⟫_ℝ = ⟪B x, (y : V)⟫_ℝ
  have h := 𝒳.starProjection_inner_eq_zero (B x) (y : V) y.2
  rw [inner_sub_left, sub_eq_zero, Submodule.starProjection_apply] at h
  exact h.symm

/-- If `B` is symmetric on `V`, then its projection `projOp B 𝒳` is symmetric on `𝒳`. -/
theorem isSymmetric_projOp {B : V →ₗ[ℝ] V} (hB : B.IsSymmetric) (𝒳 : Submodule ℝ V)
    [𝒳.HasOrthogonalProjection] :
    (projOp B 𝒳).IsSymmetric := by
  intro x y
  calc ⟪projOp B 𝒳 x, y⟫_ℝ = ⟪B x, y⟫_ℝ := inner_projOp B 𝒳 x y
    _ = ⟪x.1, B y.1⟫_ℝ := hB x y
    _ = ⟪B y.1, x.1⟫_ℝ := real_inner_comm _ _
    _ = ⟪projOp B 𝒳 y, x⟫_ℝ := (inner_projOp B 𝒳 y x).symm
    _ = ⟪x, projOp B 𝒳 y⟫_ℝ := real_inner_comm _ _

theorem rayleighMu_projOp (B : V →ₗ[ℝ] V) (𝒳 : Submodule ℝ V) [𝒳.HasOrthogonalProjection]
    (x : 𝒳) :
    rayleighMu (projOp B 𝒳) x = rayleighMu B x.1 := by
  rw [rayleighMu_def, rayleighMu_def, inner_projOp]
  rfl

/-- Orthogonal projection onto `𝒳` does not increase the normalized residual of `x ∈ 𝒳`. -/
theorem resNorm_projOp_le (B : V →ₗ[ℝ] V) (𝒳 : Submodule ℝ V) [𝒳.HasOrthogonalProjection]
    (x : 𝒳) :
    resNorm (projOp B 𝒳) x ≤ resNorm B x.1 := by
  rw [resNorm_def, resNorm_def, rayleighMu_projOp]
  have hdiff : projOp B 𝒳 x - rayleighMu B x.1 • x =
      𝒳.orthogonalProjectionOnto (B x.1 - rayleighMu B x.1 • x.1) := by
    rw [map_sub, map_smul, 𝒳.orthogonalProjectionOnto_mem_subspace_eq_self x, projOp_apply]
  rw [hdiff]
  have hnorm : ‖𝒳.orthogonalProjectionOnto (B x.1 - rayleighMu B x.1 • x.1)‖ ≤
      ‖B x.1 - rayleighMu B x.1 • x.1‖ := by
    calc ‖𝒳.orthogonalProjectionOnto (B x.1 - rayleighMu B x.1 • x.1)‖
        ≤ ‖𝒳.orthogonalProjectionOnto‖ * ‖B x.1 - rayleighMu B x.1 • x.1‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖B x.1 - rayleighMu B x.1 • x.1‖ :=
          mul_le_mul_of_nonneg_right 𝒳.orthogonalProjectionOnto_norm_le (norm_nonneg _)
      _ = ‖B x.1 - rayleighMu B x.1 • x.1‖ := one_mul _
  exact div_le_div_of_nonneg_right hnorm (norm_nonneg _)

/-! ### 2. Two-dimensional Ritz decomposition and Temple equality (`lem:temple`) -/

private theorem twoDim_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {e₁ e₂ : E}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) (x : E) :
    x = ⟪e₁, x⟫_ℝ • e₁ + ⟪e₂, x⟫_ℝ • e₂ := by
  have hfd : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let f : Fin 2 → E := ![e₁, e₂]
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f, he₁, he₂, horth, real_inner_comm]
  let b0 : Module.Basis (Fin 2) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank hf.linearIndependent (by simp [hdim])
  have hb0 : Orthonormal ℝ b0 := by rwa [coe_basisOfLinearIndependentOfCardEqFinrank]
  let b : OrthonormalBasis (Fin 2) ℝ E := b0.toOrthonormalBasis hb0
  have hsum := (b.sum_repr' x).symm
  rw [Fin.sum_univ_two] at hsum
  simpa [b, b0, f] using hsum

private theorem norm_sq_add_smul_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e₁ e₂ : E}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) (c₁ c₂ : ℝ) :
    ‖c₁ • e₁ + c₂ • e₂‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right, horth]
  ring

private theorem inner_add_smul_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e₁ e₂ : E}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) (a₁ a₂ b₁ b₂ : ℝ) :
    ⟪a₁ • e₁ + a₂ • e₂, b₁ • e₁ + b₂ • e₂⟫_ℝ = a₁ * b₁ + a₂ * b₂ := by
  have horth' : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  rw [inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    he₁, he₂, horth, horth']
  ring

private theorem twoDim_projOp_coords {B : V →ₗ[ℝ] V} {𝒳 : Submodule ℝ V}
    [𝒳.HasOrthogonalProjection] (hdim : Module.finrank ℝ 𝒳 = 2)
    {a b : ℝ} {e₁ e₂ : 𝒳} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0)
    (hBe₁ : projOp B 𝒳 e₁ = a • e₁) (hBe₂ : projOp B 𝒳 e₂ = b • e₂) (x : 𝒳) :
    ‖x‖ ^ 2 = ⟪e₁, x⟫_ℝ ^ 2 + ⟪e₂, x⟫_ℝ ^ 2 ∧
      projOp B 𝒳 x = (a * ⟪e₁, x⟫_ℝ) • e₁ + (b * ⟪e₂, x⟫_ℝ) • e₂ ∧
      ⟪B x.1, x.1⟫_ℝ = a * ⟪e₁, x⟫_ℝ ^ 2 + b * ⟪e₂, x⟫_ℝ ^ 2 := by
  have hxdec := twoDim_decomp hdim he₁ he₂ horth x
  have hnorm : ‖x‖ ^ 2 = ⟪e₁, x⟫_ℝ ^ 2 + ⟪e₂, x⟫_ℝ ^ 2 := by
    conv_lhs => rw [hxdec]
    exact norm_sq_add_smul_orthonormal he₁ he₂ horth _ _
  have hBx : projOp B 𝒳 x = (a * ⟪e₁, x⟫_ℝ) • e₁ + (b * ⟪e₂, x⟫_ℝ) • e₂ := by
    conv_lhs => rw [hxdec]
    rw [map_add, map_smul, map_smul, hBe₁, hBe₂, smul_smul, smul_smul, mul_comm _ a, mul_comm _ b]
  have hnum : ⟪B x.1, x.1⟫_ℝ = a * ⟪e₁, x⟫_ℝ ^ 2 + b * ⟪e₂, x⟫_ℝ ^ 2 := by
    calc ⟪B x.1, x.1⟫_ℝ = ⟪projOp B 𝒳 x, x⟫_ℝ := (inner_projOp B 𝒳 x x).symm
      _ = ⟪(a * ⟪e₁, x⟫_ℝ) • e₁ + (b * ⟪e₂, x⟫_ℝ) • e₂, ⟪e₁, x⟫_ℝ • e₁ + ⟪e₂, x⟫_ℝ • e₂⟫_ℝ :=
          congrArg₂ (⟪·, ·⟫_ℝ) hBx hxdec
      _ = a * ⟪e₁, x⟫_ℝ ^ 2 + b * ⟪e₂, x⟫_ℝ ^ 2 := by
          rw [inner_add_smul_orthonormal he₁ he₂ horth]; ring
  exact ⟨hnorm, hBx, hnum⟩

/-- Existence of an orthonormal Ritz eigenbasis `(e₁, e₂)` with eigenvalues `a ≥ b` for the
projection of a symmetric operator `B` onto any two-dimensional subspace `𝒳`. -/
theorem exists_ritzBasis_twoDim {B : V →ₗ[ℝ] V} (hB : B.IsSymmetric)
    (𝒳 : Submodule ℝ V) [𝒳.HasOrthogonalProjection] (hdim : Module.finrank ℝ 𝒳 = 2) :
    ∃ (a b : ℝ) (e₁ e₂ : 𝒳), b ≤ a ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧
      projOp B 𝒳 e₁ = a • e₁ ∧ projOp B 𝒳 e₂ = b • e₂ := by
  have hfd : FiniteDimensional ℝ 𝒳 := Module.finite_of_finrank_pos (by omega)
  have hBX := isSymmetric_projOp hB 𝒳
  let eb := hBX.eigenvectorBasis hdim
  let ev := hBX.eigenvalues hdim
  refine ⟨ev 0, ev 1, eb 0, eb 1, hBX.eigenvalues_antitone hdim (by decide : (0 : Fin 2) ≤ 1),
    eb.orthonormal.1 0, eb.orthonormal.1 1, eb.orthonormal.2 (by decide), ?_, ?_⟩
  · simp [eb, ev]
  · simp [eb, ev]

/-- On a two-dimensional subspace `𝒳` with Ritz values `a ≥ b`, the Rayleigh quotient of every
nonzero `x ∈ 𝒳` lies in `[b, a]`. -/
theorem rayleighMu_mem_Icc_twoDim {B : V →ₗ[ℝ] V} {𝒳 : Submodule ℝ V}
    [𝒳.HasOrthogonalProjection] (hdim : Module.finrank ℝ 𝒳 = 2)
    {a b : ℝ} {e₁ e₂ : 𝒳} (hba : b ≤ a)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0)
    (hBe₁ : projOp B 𝒳 e₁ = a • e₁) (hBe₂ : projOp B 𝒳 e₂ = b • e₂)
    {x : 𝒳} (hx : x ≠ 0) :
    b ≤ rayleighMu B x.1 ∧ rayleighMu B x.1 ≤ a := by
  obtain ⟨hnorm, _, hnum⟩ := twoDim_projOp_coords hdim he₁ he₂ horth hBe₁ hBe₂ x
  have hpos : 0 < ⟪e₁, x⟫_ℝ ^ 2 + ⟪e₂, x⟫_ℝ ^ 2 := by
    have : 0 < ‖x‖ ^ 2 := by positivity
    linarith
  rw [rayleighMu_def, real_inner_self_eq_norm_sq, show ‖x.1‖ = ‖x‖ from rfl, hnum, hnorm]
  exact ⟨(le_div_iff₀ hpos).mpr (by nlinarith [sq_nonneg ⟪e₁, x⟫_ℝ, sq_nonneg ⟪e₂, x⟫_ℝ]),
    (div_le_iff₀ hpos).mpr (by nlinarith [sq_nonneg ⟪e₁, x⟫_ℝ, sq_nonneg ⟪e₂, x⟫_ℝ])⟩

/-- Two-dimensional Temple equality (`lem:temple`): for a two-dimensional subspace `𝒳` with
Ritz eigenbasis `(e₁, e₂)` and Ritz values `a, b`, every nonzero `x ∈ 𝒳` satisfies
`ϱ_𝒳(x)² = (a - μ(x)) * (μ(x) - b)`. -/
theorem temple_eq_twoDim {B : V →ₗ[ℝ] V} {𝒳 : Submodule ℝ V}
    [𝒳.HasOrthogonalProjection] (hdim : Module.finrank ℝ 𝒳 = 2)
    {a b : ℝ} {e₁ e₂ : 𝒳}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0)
    (hBe₁ : projOp B 𝒳 e₁ = a • e₁) (hBe₂ : projOp B 𝒳 e₂ = b • e₂)
    {x : 𝒳} (hx : x ≠ 0) :
    resNorm (projOp B 𝒳) x ^ 2 = (a - rayleighMu B x.1) * (rayleighMu B x.1 - b) := by
  obtain ⟨hnorm, hBx, hnum⟩ := twoDim_projOp_coords hdim he₁ he₂ horth hBe₁ hBe₂ x
  have hxdec := twoDim_decomp hdim he₁ he₂ horth x
  set c₁ := ⟪e₁, x⟫_ℝ; set c₂ := ⟪e₂, x⟫_ℝ; set μ := rayleighMu B x.1
  have hμ : μ = (a * c₁ ^ 2 + b * c₂ ^ 2) / (c₁ ^ 2 + c₂ ^ 2) := by
    rw [show μ = rayleighMu B x.1 from rfl, rayleighMu_def, real_inner_self_eq_norm_sq,
      show ‖x.1‖ = ‖x‖ from rfl, hnum, hnorm]
  have hres : projOp B 𝒳 x - μ • x = ((a - μ) * c₁) • e₁ + ((b - μ) * c₂) • e₂ := by
    rw [hBx]; conv_lhs => rw [hxdec]
    rw [smul_add, smul_smul, smul_smul]; module
  have hpos : c₁ ^ 2 + c₂ ^ 2 ≠ 0 := by
    have : 0 < ‖x‖ ^ 2 := by positivity
    exact ne_of_gt (by linarith)
  rw [resNorm_def, rayleighMu_projOp, div_pow, hres, norm_sq_add_smul_orthonormal he₁ he₂ horth,
    hnorm]
  change (((a - μ) * c₁) ^ 2 + ((b - μ) * c₂) ^ 2) / (c₁ ^ 2 + c₂ ^ 2) = (a - μ) * (μ - b)
  rw [hμ]; field_simp; ring

/-! ### 3. Two-dimensional Rayleigh quotient rotation identity (`prop:X`) and erratum -/

/-- Exact signed two-dimensional Rayleigh quotient rotation identity (repaired `prop:X`):
for nonzero `v, p` in a two-dimensional subspace `𝒳` with Ritz values `a ≥ b`, there exists a
sign `σ ∈ {1, -1}` such that
`μ(p) - b = (√(μ(v) - b) cos ∠(v, p) + σ √(a - μ(v)) sin ∠(v, p))²`. -/
theorem rayleighMu_twoDim_signed {B : V →ₗ[ℝ] V} {𝒳 : Submodule ℝ V}
    [𝒳.HasOrthogonalProjection] (hdim : Module.finrank ℝ 𝒳 = 2)
    {a b : ℝ} {e₁ e₂ : 𝒳} (hba : b ≤ a)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0)
    (hBe₁ : projOp B 𝒳 e₁ = a • e₁) (hBe₂ : projOp B 𝒳 e₂ = b • e₂)
    {v p : 𝒳} (hv : v ≠ 0) (hp : p ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      rayleighMu B p.1 - b =
        (Real.sqrt (rayleighMu B v.1 - b) * Real.cos (acuteAngle v.1 p.1) +
          σ * Real.sqrt (a - rayleighMu B v.1) * Real.sin (acuteAngle v.1 p.1)) ^ 2 := by
  set u : 𝒳 := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let s₁ : ℝ := if 0 ≤ ⟪e₁, u⟫_ℝ then 1 else -1
  let s₂ : ℝ := if 0 ≤ ⟪e₂, u⟫_ℝ then 1 else -1
  set f₁ : 𝒳 := s₁ • e₁; set f₂ : 𝒳 := s₂ • e₂
  have hf₁ : ‖f₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, he₁, mul_one]
    by_cases h : 0 ≤ ⟪e₁, u⟫_ℝ <;> simp only [s₁, h, ↓reduceIte] <;> norm_num
  have hf₂ : ‖f₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, he₂, mul_one]
    by_cases h : 0 ≤ ⟪e₂, u⟫_ℝ <;> simp only [s₂, h, ↓reduceIte] <;> norm_num
  have hforth : ⟪f₁, f₂⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]
  have hBf₁ : projOp B 𝒳 f₁ = a • f₁ := by rw [map_smul, hBe₁, smul_comm]
  have hBf₂ : projOp B 𝒳 f₂ = b • f₂ := by rw [map_smul, hBe₂, smul_comm]
  set a₁ := ⟪f₁, u⟫_ℝ; set a₂ := ⟪f₂, u⟫_ℝ
  have ha₁_nn : 0 ≤ a₁ := by
    change 0 ≤ ⟪s₁ • e₁, u⟫_ℝ
    rw [real_inner_smul_left]
    by_cases h : 0 ≤ ⟪e₁, u⟫_ℝ <;> simp only [s₁, h, ↓reduceIte] <;> linarith
  have ha₂_nn : 0 ≤ a₂ := by
    change 0 ≤ ⟪s₂ • e₂, u⟫_ℝ
    rw [real_inner_smul_left]
    by_cases h : 0 ≤ ⟪e₂, u⟫_ℝ <;> simp only [s₂, h, ↓reduceIte] <;> linarith
  have hu_dec := twoDim_decomp hdim hf₁ hf₂ hforth u
  obtain ⟨ha_sq', _, hBu_num⟩ := twoDim_projOp_coords hdim hf₁ hf₂ hforth hBf₁ hBf₂ u
  have ha_sq : a₁ ^ 2 + a₂ ^ 2 = 1 := by rw [← ha_sq', hu_norm, one_pow]
  have hκ_eq : rayleighMu B v.1 = a * a₁ ^ 2 + b * a₂ ^ 2 := by
    rw [← rayleighMu_smul B (inv_ne_zero (norm_ne_zero_iff.mpr hv)) v.1,
      show ‖v‖⁻¹ • v.1 = u.1 from rfl,
      rayleighMu_eq_inner_of_norm_eq_one B (show ‖u.1‖ = 1 from hu_norm)]
    exact hBu_num
  have hsq1 : Real.sqrt (a - b) * a₁ = Real.sqrt (rayleighMu B v.1 - b) := by
    have h1 : (Real.sqrt (a - b) * a₁) ^ 2 = rayleighMu B v.1 - b := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hba), hκ_eq]; linear_combination -b * ha_sq
    rw [← h1, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) ha₁_nn)]
  have hsq2 : Real.sqrt (a - b) * a₂ = Real.sqrt (a - rayleighMu B v.1) := by
    have h2 : (Real.sqrt (a - b) * a₂) ^ 2 = a - rayleighMu B v.1 := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hba), hκ_eq]; linear_combination a * ha_sq
    rw [← h2, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) ha₂_nn)]
  let sp : ℝ := if 0 ≤ ⟪u, p⟫_ℝ then 1 else -1
  have hsp_abs : |sp| = 1 := by
    change |if 0 ≤ ⟪u, p⟫_ℝ then (1 : ℝ) else -1| = 1; split_ifs <;> norm_num
  have hsp_ne : sp * ‖p‖⁻¹ ≠ 0 :=
    mul_ne_zero (by intro h; rw [h, abs_zero] at hsp_abs; norm_num at hsp_abs)
      (inv_ne_zero (norm_ne_zero_iff.mpr hp))
  set q : 𝒳 := (sp * ‖p‖⁻¹) • p
  have hq_norm : ‖q‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (norm_nonneg p),
      hsp_abs, one_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
  have huq_nn : 0 ≤ ⟪u, q⟫_ℝ := by
    change 0 ≤ ⟪u, (sp * ‖p‖⁻¹) • p⟫_ℝ; rw [real_inner_smul_right]
    have hinv : 0 ≤ ‖p‖⁻¹ := inv_nonneg.mpr (norm_nonneg p)
    have hmul : 0 ≤ sp * ⟪u, p⟫_ℝ := by
      by_cases h : 0 ≤ ⟪u, p⟫_ℝ <;> simp only [sp, h, ↓reduceIte] <;> linarith
    nlinarith
  have hcos : ⟪u, q⟫_ℝ = Real.cos (acuteAngle v.1 p.1) := by
    have hang : acuteAngle u.1 q.1 = acuteAngle v.1 p.1 := by
      change acuteAngle (‖v‖⁻¹ • v.1) ((sp * ‖p‖⁻¹) • p.1) = acuteAngle v.1 p.1
      rw [acuteAngle_smul_left (inv_ne_zero (norm_ne_zero_iff.mpr hv)),
        acuteAngle_smul_right hsp_ne]
    rw [← hang, cos_acuteAngle, show ‖u.1‖ = 1 from hu_norm, show ‖q.1‖ = 1 from hq_norm,
      mul_one, div_one, abs_of_nonneg (show 0 ≤ ⟪u.1, q.1⟫_ℝ from huq_nn)]
    rfl
  set uperp : 𝒳 := (-a₂) • f₁ + a₁ • f₂
  have huperp_norm : ‖uperp‖ = 1 := by
    have hsq : ‖uperp‖ ^ 2 = 1 := by
      rw [norm_sq_add_smul_orthonormal hf₁ hf₂ hforth]; linarith [ha_sq]
    nlinarith [norm_nonneg uperp]
  have hu_orth : ⟪u, uperp⟫_ℝ = 0 := by
    rw [hu_dec, inner_add_smul_orthonormal hf₁ hf₂ hforth]; ring
  have hq_dec := twoDim_decomp hdim hu_norm huperp_norm hu_orth q
  have hsin_sq : ⟪uperp, q⟫_ℝ ^ 2 = Real.sin (acuteAngle v.1 p.1) ^ 2 := by
    have h1 := norm_sq_add_smul_orthonormal hu_norm huperp_norm hu_orth ⟪u, q⟫_ℝ ⟪uperp, q⟫_ℝ
    rw [← hq_dec, hq_norm, one_pow, hcos] at h1
    linarith [Real.sin_sq_add_cos_sq (acuteAngle v.1 p.1)]
  obtain ⟨σ, hσ, hsin⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ⟪uperp, q⟫_ℝ = -σ * Real.sin (acuteAngle v.1 p.1) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  refine ⟨σ, hσ, ?_⟩
  have hf₁u : ⟪f₁, u⟫_ℝ = a₁ := rfl
  have hf₁uperp : ⟪f₁, uperp⟫_ℝ = -a₂ := by
    change ⟪f₁, (-a₂) • f₁ + a₁ • f₂⟫_ℝ = -a₂
    rw [inner_add_right, real_inner_smul_right f₁ f₁ (-a₂), real_inner_smul_right f₁ f₂ a₁,
      real_inner_self_eq_norm_sq, hf₁, hforth]; ring
  have hp₁ : ⟪f₁, q⟫_ℝ = a₁ * Real.cos (acuteAngle v.1 p.1) +
      σ * a₂ * Real.sin (acuteAngle v.1 p.1) := by
    calc ⟪f₁, q⟫_ℝ = ⟪f₁, ⟪u, q⟫_ℝ • u + ⟪uperp, q⟫_ℝ • uperp⟫_ℝ := by rw [← hq_dec]
      _ = ⟪u, q⟫_ℝ * ⟪f₁, u⟫_ℝ + ⟪uperp, q⟫_ℝ * ⟪f₁, uperp⟫_ℝ := by
          rw [inner_add_right, real_inner_smul_right f₁ u ⟪u, q⟫_ℝ,
            real_inner_smul_right f₁ uperp ⟪uperp, q⟫_ℝ]
      _ = a₁ * Real.cos (acuteAngle v.1 p.1) + σ * a₂ * Real.sin (acuteAngle v.1 p.1) := by
          rw [hcos, hsin, hf₁u, hf₁uperp]; ring
  obtain ⟨hq_sq', _, hBq_num⟩ := twoDim_projOp_coords hdim hf₁ hf₂ hforth hBf₁ hBf₂ q
  have hq_sq : ⟪f₁, q⟫_ℝ ^ 2 + ⟪f₂, q⟫_ℝ ^ 2 = 1 := by rw [← hq_sq', hq_norm, one_pow]
  have hμp_eq : rayleighMu B p.1 - b = (a - b) * ⟪f₁, q⟫_ℝ ^ 2 := by
    have hμq : rayleighMu B p.1 = a * ⟪f₁, q⟫_ℝ ^ 2 + b * ⟪f₂, q⟫_ℝ ^ 2 := by
      rw [← rayleighMu_smul B hsp_ne p.1, show (sp * ‖p‖⁻¹) • p.1 = q.1 from rfl,
        rayleighMu_eq_inner_of_norm_eq_one B (show ‖q.1‖ = 1 from hq_norm), hBq_num]
    rw [hμq]
    have hqb : b * ⟪f₁, q⟫_ℝ ^ 2 + b * ⟪f₂, q⟫_ℝ ^ 2 = b := by
      calc b * ⟪f₁, q⟫_ℝ ^ 2 + b * ⟪f₂, q⟫_ℝ ^ 2
          = b * (⟪f₁, q⟫_ℝ ^ 2 + ⟪f₂, q⟫_ℝ ^ 2) := by ring
        _ = b := by rw [hq_sq, mul_one]
    linarith
  rw [hμp_eq, hp₁, ← Real.sq_sqrt (sub_nonneg.mpr hba), ← mul_pow, mul_add]
  have hterm1 : Real.sqrt (a - b) * (a₁ * Real.cos (acuteAngle v.1 p.1)) =
      Real.sqrt (rayleighMu B v.1 - b) * Real.cos (acuteAngle v.1 p.1) := by
    rw [← mul_assoc, hsq1]
  have hterm2 : Real.sqrt (a - b) * (σ * a₂ * Real.sin (acuteAngle v.1 p.1)) =
      σ * Real.sqrt (a - rayleighMu B v.1) * Real.sin (acuteAngle v.1 p.1) := by
    rw [← hsq2]; ring
  rw [hterm1, hterm2]

/-- Sharp unsigned two-dimensional Rayleigh quotient drop inequality (repaired `prop:X`):
for nonzero `v, p` in a two-dimensional subspace `𝒳` with Ritz values `a ≥ b`,
`μ(v) - μ(p) ≤ μ(v) - b - (√(μ(v) - b) cos ∠(v, p) - √(a - μ(v)) sin ∠(v, p))²`. -/
theorem rayleighMu_sub_twoDim_le {B : V →ₗ[ℝ] V} {𝒳 : Submodule ℝ V}
    [𝒳.HasOrthogonalProjection] (hdim : Module.finrank ℝ 𝒳 = 2)
    {a b : ℝ} {e₁ e₂ : 𝒳} (hba : b ≤ a)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0)
    (hBe₁ : projOp B 𝒳 e₁ = a • e₁) (hBe₂ : projOp B 𝒳 e₂ = b • e₂)
    {v p : 𝒳} (hv : v ≠ 0) (hp : p ≠ 0) :
    rayleighMu B v.1 - rayleighMu B p.1 ≤
      rayleighMu B v.1 - b -
        (Real.sqrt (rayleighMu B v.1 - b) * Real.cos (acuteAngle v.1 p.1) -
          Real.sqrt (a - rayleighMu B v.1) * Real.sin (acuteAngle v.1 p.1)) ^ 2 := by
  obtain ⟨σ, hσ, heq⟩ := rayleighMu_twoDim_signed hdim hba he₁ he₂ horth hBe₁ hBe₂ hv hp
  have hX : 0 ≤ Real.sqrt (rayleighMu B v.1 - b) * Real.cos (acuteAngle v.1 p.1) :=
    mul_nonneg (Real.sqrt_nonneg _) (cos_acuteAngle_nonneg v.1 p.1)
  have hY : 0 ≤ Real.sqrt (a - rayleighMu B v.1) * Real.sin (acuteAngle v.1 p.1) :=
    mul_nonneg (Real.sqrt_nonneg _) (sin_acuteAngle_nonneg v.1 p.1)
  rcases hσ with rfl | rfl <;> nlinarith

/-- Erratum counterexample to the unsigned equality in Lemma `prop:X` (`BKPsqpinvit.tex`,
L2197–2206, `arXiv:2604.16118v1`): on `ℝ²` with SPD `B = diag(3, 1)`, `v = (1, 1)`, and
`p = (1, 0)`, every hypothesis holds (`a = 3 > 1 = b > 0`, `μ(v) = 2 > b`, `∠(v, p) = π / 4`),
yet `μ(v) - μ(p) = -1 ≠ 1 = μ(v) - b - (√(μ(v) - b) cos β - √(a - μ(v)) sin β)²`. -/
theorem erratum_prop_X_unsigned_eq_false :
    let B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Matrix.toEuclideanLin (Matrix.diagonal ![3, 1])
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    B.IsSymmetric ∧ (∀ z ≠ 0, 0 < ⟪B z, z⟫_ℝ) ∧
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧
      B e₁ = (3 : ℝ) • e₁ ∧ B e₂ = (1 : ℝ) • e₂ ∧
      v ≠ 0 ∧ p ≠ 0 ∧
      rayleighMu B v = 2 ∧ rayleighMu B p = 3 ∧ acuteAngle v p = Real.pi / 4 ∧
      rayleighMu B v - rayleighMu B p ≠
        rayleighMu B v - 1 -
          (Real.sqrt (rayleighMu B v - 1) * Real.cos (acuteAngle v p) -
            Real.sqrt (3 - rayleighMu B v) * Real.sin (acuteAngle v p)) ^ 2 := by
  intro B e₁ e₂ v p
  have hBe₁ : B e₁ = (3 : ℝ) • e₁ := by
    ext i; fin_cases i <;>
      simp [B, e₁, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hBe₂ : B e₂ = (1 : ℝ) • e₂ := by
    ext i; fin_cases i <;>
      simp [B, e₂, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hBv : B v = WithLp.toLp 2 ![3, 1] := by
    ext i; fin_cases i <;>
      simp [B, v, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hBsymm : B.IsSymmetric := fun x y ↦ by
    simp [B, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]; ring
  have hBpos : ∀ z ≠ 0, 0 < ⟪B z, z⟫_ℝ := fun z hz ↦ by
    have hinner : ⟪B z, z⟫_ℝ = 3 * z 0 ^ 2 + z 1 ^ 2 := by
      simp [B, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]; ring
    have hnorm : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]; simp; ring
    rw [hinner]
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hz), sq_nonneg (z 0)]
  have he₁_norm : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₁, Fin.sum_univ_two]
  have he₂_norm : ‖e₂‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₂, Fin.sum_univ_two]
  have he_orth : ⟪e₁, e₂⟫_ℝ = 0 := by
    simp [e₁, e₂, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num [v] at h0
  have hp_ne : p ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num [p] at h0
  have hv_norm : ‖v‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]; simp [v, Fin.sum_univ_two]; norm_num
  have hμv : rayleighMu B v = 2 := by
    rw [rayleighMu_def, hBv, real_inner_self_eq_norm_sq, hv_norm, Real.sq_sqrt (by norm_num)]
    simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    norm_num
  have hμp : rayleighMu B p = 3 := rayleighMu_eq_of_apply_eq_smul B hp_ne hBe₁
  have hang : acuteAngle v p = Real.pi / 4 := by
    have hvp : ⟪v, p⟫_ℝ = 1 := by
      simp [v, p, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hrat : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [acuteAngle_def, hv_norm, he₁_norm, mul_one, hvp, abs_one, hrat, ← Real.cos_pi_div_four,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  refine ⟨hBsymm, hBpos, he₁_norm, he₂_norm, he_orth, hBe₁, hBe₂, hv_ne, hp_ne, hμv, hμp, hang, ?_⟩
  rw [hμv, hμp, hang, Real.cos_pi_div_four, Real.sin_pi_div_four]; norm_num

/-! ### 4. Auxiliary perturbation function (`lem:gfun`) -/

/-- The principal arccotangent `arccot(x) = π / 2 - arctan(x) ∈ (0, π)`. -/
def arccot (x : ℝ) : ℝ :=
  Real.pi / 2 - Real.arctan x

theorem arccot_def (x : ℝ) : arccot x = Real.pi / 2 - Real.arctan x := by rfl

theorem arccot_pos (x : ℝ) : 0 < arccot x := by
  rw [arccot_def]; linarith [Real.arctan_lt_pi_div_two x]

theorem arccot_lt_pi (x : ℝ) : arccot x < Real.pi := by
  rw [arccot_def]; linarith [Real.neg_pi_div_two_lt_arctan x]

theorem arccot_le_pi_div_two_of_nonneg {x : ℝ} (hx : 0 ≤ x) : arccot x ≤ Real.pi / 2 := by
  rw [arccot_def]; linarith [Real.arctan_nonneg.mpr hx]

/-- Exact trigonometric identity `cos α - x sin α = √(1 + x²) sin(arccot x - α)`. -/
theorem cos_sub_mul_sin_eq_sqrt_mul_sin_arccot_sub (x α : ℝ) :
    Real.cos α - x * Real.sin α = Real.sqrt (1 + x ^ 2) * Real.sin (arccot x - α) := by
  rw [arccot_def, Real.sin_sub, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
    Real.cos_arctan, Real.sin_arctan]
  have hpos : Real.sqrt (1 + x ^ 2) ≠ 0 := by positivity
  field_simp

theorem cos_sub_mul_sin_eq_zero_at_arccot (x : ℝ) :
    Real.cos (arccot x) - x * Real.sin (arccot x) = 0 := by
  rw [cos_sub_mul_sin_eq_sqrt_mul_sin_arccot_sub, sub_self, Real.sin_zero, mul_zero]

theorem cos_sub_mul_sin_pos_of_lt_arccot {x α : ℝ} (hα : 0 ≤ α) (hlt : α < arccot x) :
    0 < Real.cos α - x * Real.sin α := by
  rw [cos_sub_mul_sin_eq_sqrt_mul_sin_arccot_sub]
  exact mul_pos (by positivity)
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [arccot_lt_pi x]))

/-- Auxiliary function `f(s, t, α) = s - s (cos α - (t / s) sin α)²` from `lem:gfun`. -/
def pertAuxF (s t α : ℝ) : ℝ :=
  s - s * (Real.cos α - (t / s) * Real.sin α) ^ 2

theorem pertAuxF_def (s t α : ℝ) :
    pertAuxF s t α = s - s * (Real.cos α - (t / s) * Real.sin α) ^ 2 := by rfl

/-- Monotone perturbation bound function `g(s, t, α)` from `lem:gfun`. -/
def pertBoundG (s t α : ℝ) : ℝ :=
  if α < arccot (t / s) then pertAuxF s t α else s

theorem pertBoundG_def (s t α : ℝ) :
    pertBoundG s t α = if α < arccot (t / s) then pertAuxF s t α else s := by rfl

theorem pertBoundG_eq_pertAuxF_min (s t α : ℝ) :
    pertBoundG s t α = pertAuxF s t (min α (arccot (t / s))) := by
  rw [pertBoundG_def]
  split_ifs with h
  · rw [min_eq_left (le_of_lt h)]
  · rw [min_eq_right (le_of_not_gt h), pertAuxF_def, cos_sub_mul_sin_eq_zero_at_arccot]; ring

/-- For `α ∈ [0, π / 2]`, `pertBoundG s t α` agrees with the truncated expression
`s - s * (max (cos α - (t / s) sin α) 0)²`. -/
theorem pertBoundG_eq_max (s t : ℝ) {α : ℝ} (hα : α ∈ Set.Icc 0 (Real.pi / 2)) :
    pertBoundG s t α = s - s * (max (Real.cos α - (t / s) * Real.sin α) 0) ^ 2 := by
  rw [pertBoundG_def]
  split_ifs with hlt
  · rw [pertAuxF_def, max_eq_left (le_of_lt (cos_sub_mul_sin_pos_of_lt_arccot hα.1 hlt))]
  · have hnonpos : Real.cos α - (t / s) * Real.sin α ≤ 0 := by
      rw [cos_sub_mul_sin_eq_sqrt_mul_sin_arccot_sub]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) ?_
      have hsin : 0 ≤ Real.sin (-(arccot (t / s) - α)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [le_of_not_gt hlt])
          (by linarith [arccot_pos (t / s), hα.2, Real.pi_pos])
      rw [Real.sin_neg] at hsin
      linarith
    rw [max_eq_right hnonpos]; ring

/-- `pertBoundG` is continuous on `{(s, t, α) | 0 < s ∧ 0 ≤ t ∧ 0 ≤ α}` (`lem:gfun`). -/
theorem continuousOn_pertBoundG :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ pertBoundG p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2} := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ pertBoundG p.1 p.2.1 p.2.2) =
      (fun p : ℝ × ℝ × ℝ ↦
        p.1 - p.1 * (Real.cos (min p.2.2 (Real.pi / 2 - Real.arctan (p.2.1 / p.1))) -
          (p.2.1 / p.1) * Real.sin (min p.2.2 (Real.pi / 2 - Real.arctan (p.2.1 / p.1)))) ^ 2) := by
    ext p; rw [pertBoundG_eq_pertAuxF_min, pertAuxF_def, arccot_def]
  rw [heq]
  set S : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2}
  have hdiv : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.2.1 / p.1) S :=
    (continuous_fst.comp continuous_snd).continuousOn.div continuous_fst.continuousOn
      fun p hp ↦ ne_of_gt hp.1
  have hmin : ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦ min p.2.2 (Real.pi / 2 - Real.arctan (p.2.1 / p.1))) S :=
    continuous_min.comp_continuousOn ((continuous_snd.comp continuous_snd).continuousOn.prodMk
      (continuousOn_const.sub (Real.continuous_arctan.comp_continuousOn hdiv)))
  exact continuous_fst.continuousOn.sub (continuous_fst.continuousOn.mul
    (((Real.continuous_cos.comp_continuousOn hmin).sub
      (hdiv.mul (Real.continuous_sin.comp_continuousOn hmin))).pow 2))

theorem pertAuxF_le_pertBoundG {s t α : ℝ} (hs : 0 < s) :
    pertAuxF s t α ≤ pertBoundG s t α := by
  rw [pertBoundG_def]
  split_ifs
  · exact le_rfl
  · rw [pertAuxF_def]; nlinarith [sq_nonneg (Real.cos α - (t / s) * Real.sin α)]

private theorem pertBoundG_le_self {s t α : ℝ} (hs : 0 < s) : pertBoundG s t α ≤ s := by
  rw [pertBoundG_def]
  split_ifs
  · rw [pertAuxF_def]; nlinarith [sq_nonneg (Real.cos α - (t / s) * Real.sin α)]
  · exact le_rfl

/-- `pertBoundG` is monotonically non-decreasing in `α ≥ 0` (`lem:gfun`). -/
theorem pertBoundG_mono_alpha {s t α₁ α₂ : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) :
    pertBoundG s t α₁ ≤ pertBoundG s t α₂ := by
  by_cases h2 : α₂ < arccot (t / s)
  · have h1 : α₁ < arccot (t / s) := lt_of_le_of_lt hα h2
    simp only [pertBoundG_def, h1, h2, ↓reduceIte, pertAuxF_def]
    have hac := arccot_le_pi_div_two_of_nonneg (div_nonneg ht (le_of_lt hs))
    have hsin_le : Real.sin (arccot (t / s) - α₂) ≤ Real.sin (arccot (t / s) - α₁) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    have hdiff_le : Real.cos α₂ - (t / s) * Real.sin α₂ ≤ Real.cos α₁ - (t / s) * Real.sin α₁ := by
      rw [cos_sub_mul_sin_eq_sqrt_mul_sin_arccot_sub, cos_sub_mul_sin_eq_sqrt_mul_sin_arccot_sub]
      exact mul_le_mul_of_nonneg_left hsin_le (Real.sqrt_nonneg _)
    have hdiff2_nn := le_of_lt (cos_sub_mul_sin_pos_of_lt_arccot (le_trans hα₁ hα) h2)
    have hsq : (Real.cos α₂ - (t / s) * Real.sin α₂) ^ 2 ≤
        (Real.cos α₁ - (t / s) * Real.sin α₁) ^ 2 := by nlinarith
    nlinarith
  · simp only [pertBoundG_def (α := α₂), h2, ↓reduceIte]
    exact pertBoundG_le_self hs

theorem pertBoundG_nonneg {s t α : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hα : 0 ≤ α) :
    0 ≤ pertBoundG s t α := by
  have h0 : pertBoundG s t 0 = 0 := by
    simp only [pertBoundG_def, arccot_pos (t / s), ↓reduceIte, pertAuxF_def, Real.cos_zero,
      Real.sin_zero]
    ring
  rw [← h0]
  exact pertBoundG_mono_alpha hs ht le_rfl hα

/-- `pertBoundG` is monotonically non-decreasing in `t ≥ 0` (`lem:gfun`). -/
theorem pertBoundG_mono_t {s t₁ t₂ α : ℝ} (hs : 0 < s) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂)
    (hα : 0 ≤ α) :
    pertBoundG s t₁ α ≤ pertBoundG s t₂ α := by
  by_cases h2 : α < arccot (t₂ / s)
  · have harc : arccot (t₂ / s) ≤ arccot (t₁ / s) := by
      rw [arccot_def, arccot_def]
      linarith [Real.arctan_mono (div_le_div_of_nonneg_right ht (le_of_lt hs))]
    have h1 : α < arccot (t₁ / s) := lt_of_lt_of_le h2 harc
    simp only [pertBoundG_def, h1, h2, ↓reduceIte, pertAuxF_def]
    have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα (le_trans (le_of_lt h1)
      (le_trans (arccot_le_pi_div_two_of_nonneg (div_nonneg ht₁ (le_of_lt hs)))
        (by linarith [Real.pi_pos])))
    have hpos2 := le_of_lt (cos_sub_mul_sin_pos_of_lt_arccot hα h2)
    have hle : Real.cos α - (t₂ / s) * Real.sin α ≤ Real.cos α - (t₁ / s) * Real.sin α := by
      have := div_le_div_of_nonneg_right ht (le_of_lt hs); nlinarith
    have hsq : (Real.cos α - (t₂ / s) * Real.sin α) ^ 2 ≤
        (Real.cos α - (t₁ / s) * Real.sin α) ^ 2 := by nlinarith
    nlinarith
  · simp only [pertBoundG_def (t := t₂), h2, ↓reduceIte]
    exact pertBoundG_le_self hs

private theorem pertAuxF_mono_s {s₁ s₂ t α : ℝ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) :
    pertAuxF s₁ t α ≤ pertAuxF s₂ t α := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs
  have hdiff : pertAuxF s₂ t α - pertAuxF s₁ t α =
      (s₂ - s₁) * (1 + t ^ 2 / (s₁ * s₂)) * Real.sin α ^ 2 := by
    rw [pertAuxF_def, pertAuxF_def]
    have htrig : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
    field_simp
    have h1 : (s₂ * Real.cos α - t * Real.sin α) ^ 2 =
        s₂ ^ 2 * Real.cos α ^ 2 - 2 * s₂ * t * Real.cos α * Real.sin α + t ^ 2 * Real.sin α ^ 2 :=
      by ring
    have h2 : (Real.cos α * s₁ - t * Real.sin α) ^ 2 =
        s₁ ^ 2 * Real.cos α ^ 2 - 2 * s₁ * t * Real.cos α * Real.sin α + t ^ 2 * Real.sin α ^ 2 :=
      by ring
    rw [h1, h2, htrig]; ring
  have hnn : 0 ≤ (s₂ - s₁) * (1 + t ^ 2 / (s₁ * s₂)) * Real.sin α ^ 2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) (by positivity)) (sq_nonneg _)
  linarith

/-- `pertBoundG` is monotonically non-decreasing in `s > 0` (`lem:gfun`). -/
theorem pertBoundG_mono_s {s₁ s₂ t α : ℝ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) (ht : 0 ≤ t) :
    pertBoundG s₁ t α ≤ pertBoundG s₂ t α := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs
  have harc : arccot (t / s₁) ≤ arccot (t / s₂) := by
    rw [arccot_def, arccot_def]
    linarith [Real.arctan_mono (div_le_div_of_nonneg_left ht hs₁ hs)]
  by_cases h1 : α < arccot (t / s₁)
  · have h2 : α < arccot (t / s₂) := lt_of_lt_of_le h1 harc
    simp only [pertBoundG_def, h1, h2, ↓reduceIte]
    exact pertAuxF_mono_s hs₁ hs
  · by_cases h2 : α < arccot (t / s₂)
    · simp only [pertBoundG_def, h1, h2, ↓reduceIte]
      have hmid1 : s₁ = pertAuxF s₁ t (arccot (t / s₁)) := by
        rw [pertAuxF_def, cos_sub_mul_sin_eq_zero_at_arccot]; ring
      have hmid2 := pertAuxF_mono_s (t := t) (α := arccot (t / s₁)) hs₁ hs
      have hmid3 : pertAuxF s₂ t (arccot (t / s₁)) ≤ pertAuxF s₂ t α := by
        have hlt : arccot (t / s₁) < arccot (t / s₂) := lt_of_le_of_lt (le_of_not_gt h1) h2
        have hstep := pertBoundG_mono_alpha hs₂ ht (le_of_lt (arccot_pos _)) (le_of_not_gt h1)
        simpa only [pertBoundG_def, hlt, h2, ↓reduceIte] using hstep
      linarith
    · simp only [pertBoundG_def, h1, h2, ↓reduceIte]
      exact hs

/-! ### 5. Rayleigh quotient perturbation bound (`thm:pertbound`) and sharpness -/

private theorem finrank_span_pair_of_not_smul {v p : V} (hv : v ≠ 0)
    (hdep : ∀ c : ℝ, p ≠ c • v) :
    Module.finrank ℝ (Submodule.span ℝ ({v, p} : Set V)) = 2 := by
  have hli : LinearIndependent ℝ ![v, p] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      apply hdep (-(g 0 / g 1))
      have hpeq : g 1 • p = (-g 0) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
      have := congrArg ((g 1)⁻¹ • ·) hpeq
      simp only [smul_smul, inv_mul_cancel₀ h1, one_smul] at this
      rw [this]; congr 1; ring
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right hv
    intro i; fin_cases i <;> assumption
  have hrange : Set.range ![v, p] = ({v, p} : Set V) := by ext x; simp [or_comm]
  rw [← hrange, finrank_span_eq_card hli]; simp

/-- Rayleigh quotient perturbation bound (`thm:pertbound`): for a symmetric linear operator `B`
bounded below by `L`, nonzero vectors `v, p` with `L < μ(v)` and acute angle `∠(v, p) ≤ α` for
`α ∈ [0, π / 2]`,
`(μ(p) - L) / (μ(v) - L) ≥ (max (cos α - (ϱ(v) / (μ(v) - L)) sin α) 0)²`. -/
theorem rayleighMu_perturbation_bound {B : V →ₗ[ℝ] V} (hB : B.IsSymmetric)
    {L : ℝ} (hL : ∀ x : V, x ≠ 0 → L ≤ rayleighMu B x)
    {v p : V} (hv : v ≠ 0) (hp : p ≠ 0) (hLv : L < rayleighMu B v)
    {α : ℝ} (hα : α ∈ Set.Icc 0 (Real.pi / 2)) (hangle : acuteAngle v p ≤ α) :
    (max (Real.cos α - (resNorm B v / (rayleighMu B v - L)) * Real.sin α) 0) ^ 2 ≤
      (rayleighMu B p - L) / (rayleighMu B v - L) := by
  set κ := rayleighMu B v; set s := κ - L
  have hs : 0 < s := sub_pos.mpr hLv
  have hkey : κ - rayleighMu B p ≤ pertBoundG s (resNorm B v) α := by
    by_cases hdep : ∃ c : ℝ, p = c • v
    · obtain ⟨c, rfl⟩ := hdep
      have hc : c ≠ 0 := fun hc0 ↦ by rw [hc0, zero_smul] at hp; exact hp rfl
      rw [rayleighMu_smul B hc, sub_self]
      exact pertBoundG_nonneg hs (resNorm_nonneg B v) hα.1
    · push Not at hdep
      set 𝒳 : Submodule ℝ V := Submodule.span ℝ ({v, p} : Set V)
      have hdim : Module.finrank ℝ 𝒳 = 2 := finrank_span_pair_of_not_smul hv hdep
      have hfd : FiniteDimensional ℝ 𝒳 := Module.finite_of_finrank_pos (by omega)
      obtain ⟨a, b, e₁, e₂, hba, he₁, he₂, horth, hBe₁, hBe₂⟩ :=
        exists_ritzBasis_twoDim hB 𝒳 hdim
      let v' : 𝒳 := ⟨v, Submodule.subset_span (by simp)⟩
      let p' : 𝒳 := ⟨p, Submodule.subset_span (by simp)⟩
      have hv' : v' ≠ 0 := fun h ↦ hv (congrArg Subtype.val h)
      have hp' : p' ≠ 0 := fun h ↦ hp (congrArg Subtype.val h)
      have hb_ge_L : L ≤ b := by
        have he₂_ne : e₂.1 ≠ 0 := fun h ↦ by
          have : ‖e₂‖ = 0 := by rw [show ‖e₂‖ = ‖e₂.1‖ from rfl, h, norm_zero]
          linarith
        have hμe₂ : rayleighMu B e₂.1 = b := by
          rw [← rayleighMu_projOp B 𝒳 e₂,
            rayleighMu_eq_of_apply_eq_smul (projOp B 𝒳) (fun h ↦ he₂_ne (congrArg Subtype.val h))
              hBe₂]
        simpa [hμe₂] using hL e₂.1 he₂_ne
      have hκ_mem := rayleighMu_mem_Icc_twoDim hdim hba he₁ he₂ horth hBe₁ hBe₂ hv'
      have hp_mem := rayleighMu_mem_Icc_twoDim hdim hba he₁ he₂ horth hBe₁ hBe₂ hp'
      by_cases hκb : κ = b
      · exact le_trans (by linarith [hp_mem.1]) (pertBoundG_nonneg hs (resNorm_nonneg B v) hα.1)
      · have hκb_pos : 0 < κ - b := sub_pos.mpr (lt_of_le_of_ne hκ_mem.1 (Ne.symm hκb))
        have htemple := temple_eq_twoDim hdim he₁ he₂ horth hBe₁ hBe₂ hv'
        set rX := resNorm (projOp B 𝒳) v'
        have hrX_nn : 0 ≤ rX := resNorm_nonneg _ _
        have hsqrt_eq : Real.sqrt (a - κ) = Real.sqrt (κ - b) * (rX / (κ - b)) := by
          have hsq : (Real.sqrt (κ - b) * (rX / (κ - b))) ^ 2 = a - κ := by
            rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hκb_pos), htemple]
            field_simp [ne_of_gt hκb_pos]
            change (a - κ) * (κ - b) = (κ - b) * (a - κ); ring
          rw [← hsq, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
            (div_nonneg hrX_nn (le_of_lt hκb_pos)))]
        have haux_eq : κ - b - (Real.sqrt (κ - b) * Real.cos (acuteAngle v p) -
            Real.sqrt (a - κ) * Real.sin (acuteAngle v p)) ^ 2 =
            pertAuxF (κ - b) rX (acuteAngle v p) := by
          rw [pertAuxF_def, hsqrt_eq, mul_assoc, ← mul_sub, mul_pow,
            Real.sq_sqrt (le_of_lt hκb_pos)]
        calc κ - rayleighMu B p
            ≤ κ - b - (Real.sqrt (κ - b) * Real.cos (acuteAngle v p) -
                Real.sqrt (a - κ) * Real.sin (acuteAngle v p)) ^ 2 :=
              rayleighMu_sub_twoDim_le hdim hba he₁ he₂ horth hBe₁ hBe₂ hv' hp'
          _ = pertAuxF (κ - b) rX (acuteAngle v p) := haux_eq
          _ ≤ pertBoundG (κ - b) rX (acuteAngle v p) := pertAuxF_le_pertBoundG hκb_pos
          _ ≤ pertBoundG s rX (acuteAngle v p) :=
              pertBoundG_mono_s hκb_pos (by linarith) hrX_nn
          _ ≤ pertBoundG s (resNorm B v) (acuteAngle v p) :=
              pertBoundG_mono_t hs hrX_nn (resNorm_projOp_le B 𝒳 v') (acuteAngle_nonneg v p)
          _ ≤ pertBoundG s (resNorm B v) α :=
              pertBoundG_mono_alpha hs (resNorm_nonneg B v) (acuteAngle_nonneg v p) hangle
  rw [pertBoundG_eq_max s (resNorm B v) hα] at hkey
  rw [le_div_iff₀ hs]; linarith

/-- Sharpness of `thm:pertbound` (Remark following `thm:pertbound`, `BKPsqpinvit.tex` L2143–2148):
if `e₁, e₂` are orthonormal eigenvectors of `B` with eigenvalues `μ_* > L`, then for every
target Rayleigh quotient `κ ∈ (L, μ_*]` and every angle bound `α ∈ [0, π / 2]`, there exist
nonzero vectors `v, p ∈ span {e₁, e₂}` with `μ(v) = κ` and `∠(v, p) ≤ α` attaining exact
equality in `rayleighMu_perturbation_bound`. -/
theorem rayleighMu_perturbation_bound_sharp {B : V →ₗ[ℝ] V} {L μs : ℝ} {e₁ e₂ : V}
    (hLμ : L < μs) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0)
    (hBe₁ : B e₁ = μs • e₁) (hBe₂ : B e₂ = L • e₂)
    {κ α : ℝ} (hκ : κ ∈ Set.Ioc L μs) (hα : α ∈ Set.Icc 0 (Real.pi / 2)) :
    ∃ v ∈ Submodule.span ℝ ({e₁, e₂} : Set V),
      ∃ p ∈ Submodule.span ℝ ({e₁, e₂} : Set V),
        v ≠ 0 ∧ p ≠ 0 ∧ rayleighMu B v = κ ∧ acuteAngle v p ≤ α ∧
        (rayleighMu B p - L) / (rayleighMu B v - L) =
          (max (Real.cos α - (resNorm B v / (rayleighMu B v - L)) * Real.sin α) 0) ^ 2 := by
  have hΔ : 0 < μs - L := sub_pos.mpr hLμ
  have hκL : 0 < κ - L := sub_pos.mpr hκ.1
  have hμκ : 0 ≤ μs - κ := sub_nonneg.mpr hκ.2
  set a₁ := Real.sqrt ((κ - L) / (μs - L)); set a₂ := Real.sqrt ((μs - κ) / (μs - L))
  have ha₁_pos : 0 < a₁ := Real.sqrt_pos.mpr (div_pos hκL hΔ)
  have ha₂_nn : 0 ≤ a₂ := Real.sqrt_nonneg _
  have ha₁_sq : a₁ ^ 2 = (κ - L) / (μs - L) :=
    Real.sq_sqrt (div_nonneg (le_of_lt hκL) (le_of_lt hΔ))
  have ha₂_sq : a₂ ^ 2 = (μs - κ) / (μs - L) := Real.sq_sqrt (div_nonneg hμκ (le_of_lt hΔ))
  have ha_sq : a₁ ^ 2 + a₂ ^ 2 = 1 := by rw [ha₁_sq, ha₂_sq]; field_simp; ring
  have hmem : ∀ c₁ c₂ : ℝ, c₁ • e₁ + c₂ • e₂ ∈ Submodule.span ℝ ({e₁, e₂} : Set V) := fun c₁ c₂ ↦
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hBlin : ∀ c₁ c₂ : ℝ, B (c₁ • e₁ + c₂ • e₂) = (μs * c₁) • e₁ + (L * c₂) • e₂ :=
    fun c₁ c₂ ↦ by
      rw [map_add, map_smul, map_smul, hBe₁, hBe₂, smul_smul, smul_smul,
        mul_comm c₁ μs, mul_comm c₂ L]
  set v : V := a₁ • e₁ + a₂ • e₂
  have hv_norm : ‖v‖ = 1 := by
    have : ‖v‖ ^ 2 = 1 := by rw [norm_sq_add_smul_orthonormal he₁ he₂ horth, ha_sq]
    nlinarith [norm_nonneg v]
  have hv_ne : v ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv_norm; norm_num at hv_norm
  have hμv : rayleighMu B v = κ := by
    rw [rayleighMu_eq_inner_of_norm_eq_one B hv_norm, hBlin,
      inner_add_smul_orthonormal he₁ he₂ horth]
    have : μs * a₁ * a₁ + L * a₂ * a₂ = μs * a₁ ^ 2 + L * a₂ ^ 2 := by ring
    rw [this, ha₁_sq, ha₂_sq]; field_simp; ring
  have hres_ratio : resNorm B v / (κ - L) = a₂ / a₁ := by
    have hres_sq : resNorm B v ^ 2 = (μs - κ) * (κ - L) := by
      rw [resNorm_sq_eq B hv_norm, hμv, hBlin, norm_sq_add_smul_orthonormal he₁ he₂ horth]
      have : (μs * a₁) ^ 2 + (L * a₂) ^ 2 = μs ^ 2 * a₁ ^ 2 + L ^ 2 * a₂ ^ 2 := by ring
      rw [this, ha₁_sq, ha₂_sq]; field_simp; ring
    have hsq : (resNorm B v / (κ - L)) ^ 2 = (a₂ / a₁) ^ 2 := by
      rw [div_pow, div_pow, hres_sq, ha₁_sq, ha₂_sq]; field_simp [ne_of_gt hκL, ne_of_gt hΔ]
    nlinarith [div_nonneg (resNorm_nonneg B v) (le_of_lt hκL), div_nonneg ha₂_nn (le_of_lt ha₁_pos)]
  by_cases hαlt : α < arccot (a₂ / a₁)
  · set b₁ := a₁ * Real.cos α - a₂ * Real.sin α; set b₂ := a₂ * Real.cos α + a₁ * Real.sin α
    set p : V := b₁ • e₁ + b₂ • e₂
    have hb_sq : b₁ ^ 2 + b₂ ^ 2 = 1 := by
      dsimp [b₁, b₂]; nlinarith [ha_sq, Real.sin_sq_add_cos_sq α]
    have hp_norm : ‖p‖ = 1 := by
      have : ‖p‖ ^ 2 = 1 := by rw [norm_sq_add_smul_orthonormal he₁ he₂ horth, hb_sq]
      nlinarith [norm_nonneg p]
    have hp_ne : p ≠ 0 := fun h ↦ by rw [h, norm_zero] at hp_norm; norm_num at hp_norm
    have hang : acuteAngle v p = α := by
      have hvp : ⟪v, p⟫_ℝ = Real.cos α := by
        rw [inner_add_smul_orthonormal he₁ he₂ horth]; dsimp [b₁, b₂]
        linear_combination Real.cos α * ha_sq
      rw [acuteAngle_def, hvp, hv_norm, hp_norm, mul_one, div_one,
        abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩),
        Real.arccos_cos hα.1 (le_trans hα.2 (by linarith [Real.pi_pos]))]
    have hμp : rayleighMu B p - L = (μs - L) * b₁ ^ 2 := by
      rw [rayleighMu_eq_inner_of_norm_eq_one B hp_norm, hBlin,
        inner_add_smul_orthonormal he₁ he₂ horth]; linear_combination L * hb_sq
    refine ⟨v, hmem a₁ a₂, p, hmem b₁ b₂, hv_ne, hp_ne, hμv, le_of_eq hang, ?_⟩
    rw [hμv, hres_ratio, max_eq_left (le_of_lt (cos_sub_mul_sin_pos_of_lt_arccot hα.1 hαlt)), hμp]
    have hb₁_eq : b₁ = a₁ * (Real.cos α - (a₂ / a₁) * Real.sin α) := by
      dsimp [b₁]; field_simp [ne_of_gt ha₁_pos]
    rw [hb₁_eq, mul_pow, ha₁_sq]; field_simp [ne_of_gt hκL, ne_of_gt hΔ]
  · have he₂_ne : e₂ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₂; norm_num at he₂
    refine ⟨v, hmem a₁ a₂, e₂, Submodule.subset_span (by simp), hv_ne, he₂_ne, hμv, ?_, ?_⟩
    · have hve₂ : ⟪v, e₂⟫_ℝ = a₂ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth,
          real_inner_self_eq_norm_sq, he₂]; ring
      have hcos_arc : Real.cos (arccot (a₂ / a₁)) = a₂ := by
        rw [arccot_def, Real.cos_pi_div_two_sub, Real.sin_arctan]
        have hsqrt : Real.sqrt (1 + (a₂ / a₁) ^ 2) = a₁⁻¹ := by
          have h1 : 1 + (a₂ / a₁) ^ 2 = (a₁⁻¹) ^ 2 := by
            field_simp [ne_of_gt ha₁_pos]; linarith [ha_sq]
          rw [h1, Real.sqrt_sq (inv_nonneg.mpr (le_of_lt ha₁_pos))]
        rw [hsqrt]; field_simp [ne_of_gt ha₁_pos]
      rw [acuteAngle_def, hve₂, hv_norm, he₂, mul_one, div_one, abs_of_nonneg ha₂_nn, ← hcos_arc,
        Real.arccos_cos (le_of_lt (arccot_pos _))
          (le_trans (arccot_le_pi_div_two_of_nonneg (div_nonneg ha₂_nn (le_of_lt ha₁_pos)))
            (by linarith [Real.pi_pos]))]
      exact le_of_not_gt hαlt
    · have hnonpos : Real.cos α - (a₂ / a₁) * Real.sin α ≤ 0 := by
        rw [cos_sub_mul_sin_eq_sqrt_mul_sin_arccot_sub]
        refine mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) ?_
        have hsin : 0 ≤ Real.sin (-(arccot (a₂ / a₁) - α)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [le_of_not_gt hαlt])
            (by linarith [arccot_pos (a₂ / a₁), hα.2, Real.pi_pos])
        rw [Real.sin_neg] at hsin; linarith
      rw [rayleighMu_eq_of_apply_eq_smul B he₂_ne hBe₂, hμv, hres_ratio, max_eq_right hnonpos]
      ring

/-! ### 6. Sine-squared angle bounds (`sinbound`) -/

private theorem sin_sq_eq_orth_comp_div {v₁ x : V} (hv₁ : v₁ ≠ 0) (hx : x ≠ 0) :
    let e₁ : V := ‖v₁‖⁻¹ • v₁
    let c : ℝ := ⟪e₁, x⟫_ℝ
    let w : V := x - c • e₁
    ‖e₁‖ = 1 ∧ ⟪e₁, w⟫_ℝ = 0 ∧ ⟪v₁, w⟫_ℝ = 0 ∧ ‖x‖ ^ 2 = c ^ 2 + ‖w‖ ^ 2 ∧
      Real.sin (acuteAngle v₁ x) ^ 2 = ‖w‖ ^ 2 / ‖x‖ ^ 2 := by
  intro e₁ c w
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁)]
  have he₁w : ⟪e₁, w⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm]; ring
  have hv₁w : ⟪v₁, w⟫_ℝ = 0 := by
    have : v₁ = ‖v₁‖ • e₁ := by simp [e₁, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv₁)]
    rw [this, real_inner_smul_left, he₁w, mul_zero]
  have hnorm_sq : ‖x‖ ^ 2 = c ^ 2 + ‖w‖ ^ 2 := by
    have hx_eq : x = c • e₁ + w := by simp [w]
    conv_lhs => rw [hx_eq]
    rw [norm_add_sq_real, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, he₁w]; ring
  have hsin : Real.sin (acuteAngle v₁ x) ^ 2 = ‖w‖ ^ 2 / ‖x‖ ^ 2 := by
    rw [sin_sq_acuteAngle]
    have hc_eq : c = ⟪v₁, x⟫_ℝ / ‖v₁‖ := by simp only [c, e₁, real_inner_smul_left, div_eq_inv_mul]
    have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hv0 : ‖v₁‖ ≠ 0 := norm_ne_zero_iff.mpr hv₁
    have hw_sq : ‖w‖ ^ 2 = ‖x‖ ^ 2 - c ^ 2 := by linarith
    rw [hw_sq, hc_eq]; field_simp
  exact ⟨he₁_norm, he₁w, hv₁w, hnorm_sq, hsin⟩

/-- Sine-squared angle bound in terms of the Rayleigh quotient (`sinbound`, first display):
if `v₁ ≠ 0` is an eigenvector of symmetric `B` with eigenvalue `μ₁ > 0`, `⟪B w, w⟫ ≤ μ₂ ⟪w, w⟫`
for all `w ⊥ v₁`, and `μ₂ ≤ γ μ₁` with `γ ∈ [0, 1)`, then every `x ≠ 0` satisfies
`sin² ∠(v₁, x) ≤ (1 - μ(x) / μ₁) / (1 - γ)`. -/
theorem sin_sq_acuteAngle_le_of_rayleighMu {B : V →ₗ[ℝ] V} (hB : B.IsSymmetric)
    {μ₁ μ₂ γ : ℝ} (hμ₁ : 0 < μ₁) {v₁ : V} (hv₁ : v₁ ≠ 0) (hev₁ : B v₁ = μ₁ • v₁)
    (hspec : ∀ w : V, ⟪v₁, w⟫_ℝ = 0 → ⟪B w, w⟫_ℝ ≤ μ₂ * ⟪w, w⟫_ℝ)
    (hγ : γ ∈ Set.Ico 0 1) (hμ₂ : μ₂ ≤ γ * μ₁) {x : V} (hx : x ≠ 0) :
    Real.sin (acuteAngle v₁ x) ^ 2 ≤ (1 - rayleighMu B x / μ₁) / (1 - γ) := by
  set e₁ : V := ‖v₁‖⁻¹ • v₁; set c : ℝ := ⟪e₁, x⟫_ℝ; set w : V := x - c • e₁
  obtain ⟨he₁_norm, he₁w, hv₁w, hnorm_sq, hsin_eq⟩ := sin_sq_eq_orth_comp_div hv₁ hx
  have hBe₁ : B e₁ = μ₁ • e₁ := by rw [map_smul, hev₁, smul_comm]
  have hBxx : ⟪B x, x⟫_ℝ = μ₁ * c ^ 2 + ⟪B w, w⟫_ℝ := by
    have hx_eq : x = c • e₁ + w := by simp [w]
    conv_lhs => rw [hx_eq]
    rw [map_add, map_smul, hBe₁, inner_add_left, inner_add_right, inner_add_right]
    have h1 : ⟪c • (μ₁ • e₁), w⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_left, he₁w, mul_zero, mul_zero]
    have h2 : ⟪B w, c • e₁⟫_ℝ = 0 := by
      rw [hB w (c • e₁), map_smul, hBe₁, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm, he₁w, mul_zero, mul_zero]
    rw [h1, h2, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he₁_norm]; ring
  have hBww : ⟪B w, w⟫_ℝ ≤ γ * μ₁ * ‖w‖ ^ 2 := by
    calc ⟪B w, w⟫_ℝ ≤ μ₂ * ⟪w, w⟫_ℝ := hspec w hv₁w
      _ = μ₂ * ‖w‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
      _ ≤ (γ * μ₁) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hμ₂ (sq_nonneg _)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hx_pos : 0 < ‖x‖ ^ 2 := by positivity
  rw [hsin_eq, le_div_iff₀ h1γ, rayleighMu_def, real_inner_self_eq_norm_sq, hBxx]
  have hdiv_le : (μ₁ * c ^ 2 + ⟪B w, w⟫_ℝ) / ‖x‖ ^ 2 / μ₁ ≤
      1 - (1 - γ) * (‖w‖ ^ 2 / ‖x‖ ^ 2) := by
    rw [div_div, div_le_iff₀ (mul_pos hx_pos hμ₁)]
    have hmul : (1 - (1 - γ) * (‖w‖ ^ 2 / ‖x‖ ^ 2)) * (‖x‖ ^ 2 * μ₁) =
        μ₁ * (‖x‖ ^ 2 - (1 - γ) * ‖w‖ ^ 2) := by field_simp [ne_of_gt hx_pos]
    nlinarith [hBww, hnorm_sq]
  linarith

/-- Specialization of `sinbound` for a lower bound `q * μ₁ ≤ μ(x)` (second display of
`sinbound`). -/
theorem sin_sq_acuteAngle_le_of_mul_le {B : V →ₗ[ℝ] V} (hB : B.IsSymmetric)
    {μ₁ μ₂ γ q : ℝ} (hμ₁ : 0 < μ₁) {v₁ : V} (hv₁ : v₁ ≠ 0) (hev₁ : B v₁ = μ₁ • v₁)
    (hspec : ∀ w : V, ⟪v₁, w⟫_ℝ = 0 → ⟪B w, w⟫_ℝ ≤ μ₂ * ⟪w, w⟫_ℝ)
    (hγ : γ ∈ Set.Ico 0 1) (hμ₂ : μ₂ ≤ γ * μ₁) {x : V} (hx : x ≠ 0)
    (hq : q * μ₁ ≤ rayleighMu B x) :
    Real.sin (acuteAngle v₁ x) ^ 2 ≤ (1 - q) / (1 - γ) := by
  have h1 := sin_sq_acuteAngle_le_of_rayleighMu hB hμ₁ hv₁ hev₁ hspec hγ hμ₂ hx
  have hq' : q ≤ rayleighMu B x / μ₁ := (le_div_iff₀ hμ₁).mpr hq
  exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr (le_of_lt hγ.2)))

/-! ### 7. Residual-based Rayleigh quotient bound (`qbound`) and `gammacoresp` -/

/-- The lower-bound function
`q(γ, τ) = (γ + 1 + √((γ - 1)² - 4 γ τ²)) / (2 (τ² + 1))` from `qbound`. -/
def qLowerBound (γ τ : ℝ) : ℝ :=
  (γ + 1 + Real.sqrt ((γ - 1) ^ 2 - 4 * γ * τ ^ 2)) / (2 * (τ ^ 2 + 1))

theorem qLowerBound_def (γ τ : ℝ) :
    qLowerBound γ τ = (γ + 1 + Real.sqrt ((γ - 1) ^ 2 - 4 * γ * τ ^ 2)) / (2 * (τ ^ 2 + 1)) := by
  rfl

/-- `qLowerBound s t` satisfies the defining quadratic equation
`(1 - z)(z - s) = t² z²` whenever the discriminant `(s - 1)² - 4 s t² ≥ 0`. -/
theorem qLowerBound_quad_eq {s t : ℝ} (hdisc : 4 * s * t ^ 2 ≤ (1 - s) ^ 2) :
    (1 - qLowerBound s t) * (qLowerBound s t - s) = t ^ 2 * qLowerBound s t ^ 2 := by
  set r := Real.sqrt ((s - 1) ^ 2 - 4 * s * t ^ 2)
  have hr_sq : r ^ 2 = (s - 1) ^ 2 - 4 * s * t ^ 2 := Real.sq_sqrt (by linarith)
  have hden : 2 * (t ^ 2 + 1) ≠ 0 := by positivity
  rw [qLowerBound_def]
  change (1 - (s + 1 + r) / (2 * (t ^ 2 + 1))) * ((s + 1 + r) / (2 * (t ^ 2 + 1)) - s) =
    t ^ 2 * ((s + 1 + r) / (2 * (t ^ 2 + 1))) ^ 2
  field_simp
  linear_combination -(t ^ 2 + 1) * hr_sq

/-- For `s ∈ [0, 1)`, `qLowerBound s t ≤ 1`. -/
theorem qLowerBound_le_one {s t : ℝ} (hs : s ∈ Set.Ico 0 1) :
    qLowerBound s t ≤ 1 := by
  rw [qLowerBound_def, div_le_iff₀ (by positivity)]
  have hsqrt : Real.sqrt ((s - 1) ^ 2 - 4 * s * t ^ 2) ≤ 1 - s := by
    have h1 : (s - 1) ^ 2 - 4 * s * t ^ 2 ≤ (1 - s) ^ 2 := by nlinarith [hs.1, sq_nonneg t]
    exact le_trans (Real.sqrt_le_sqrt h1) (by rw [Real.sqrt_sq (by linarith [hs.2])])
  nlinarith [sq_nonneg t]

private theorem le_qLowerBound_of_quad_nonpos {s t z : ℝ}
    (hdisc : 4 * s * t ^ 2 ≤ (1 - s) ^ 2)
    (hP : (t ^ 2 + 1) * z ^ 2 - (s + 1) * z + s ≤ 0) :
    z ≤ qLowerBound s t := by
  set r := Real.sqrt ((s - 1) ^ 2 - 4 * s * t ^ 2)
  have hr_sq : r ^ 2 = (s - 1) ^ 2 - 4 * s * t ^ 2 := Real.sq_sqrt (by linarith)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hfact : (2 * (t ^ 2 + 1) * z - (s + 1)) ^ 2 ≤ r ^ 2 := by
    have : (2 * (t ^ 2 + 1) * z - (s + 1)) ^ 2 - r ^ 2 =
        4 * (t ^ 2 + 1) * ((t ^ 2 + 1) * z ^ 2 - (s + 1) * z + s) := by rw [hr_sq]; ring
    nlinarith [sq_nonneg t]
  have hlin : 2 * (t ^ 2 + 1) * z - (s + 1) ≤ r := by nlinarith
  rw [qLowerBound_def, le_div_iff₀ (by positivity)]
  linarith

/-- Uniqueness characterization of `qLowerBound`: for `s ∈ [0, 1)` with nonnegative discriminant,
any positive solution `z` to `(1 - z)(z - s) = t² z²` satisfying `2 s / (s + 1) ≤ z` equals
`qLowerBound s t`. -/
theorem eq_qLowerBound_of_quad_eq {s t z : ℝ} (hs : s ∈ Set.Ico 0 1)
    (hdisc : 4 * s * t ^ 2 ≤ (1 - s) ^ 2) (hz_pos : 0 < z)
    (hz_ge : 2 * s / (s + 1) ≤ z) (hquad : (1 - z) * (z - s) = t ^ 2 * z ^ 2) :
    z = qLowerBound s t := by
  set r := Real.sqrt ((s - 1) ^ 2 - 4 * s * t ^ 2)
  have hr_sq : r ^ 2 = (s - 1) ^ 2 - 4 * s * t ^ 2 := Real.sq_sqrt (by linarith)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hfact : (2 * (t ^ 2 + 1) * z - (s + 1)) ^ 2 = r ^ 2 := by
    linear_combination -4 * (t ^ 2 + 1) * hquad - hr_sq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hfact with hplus | hminus
  · rw [qLowerBound_def, eq_div_iff (by positivity)]; linarith
  · by_cases hr0 : r = 0
    · rw [qLowerBound_def, eq_div_iff (by positivity)]; linarith
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
      by_cases hs0 : s = 0
      · have hr1 : r = 1 := by
          have : r ^ 2 = 1 := by rw [hr_sq, hs0]; ring
          nlinarith
        have : 0 < 2 * (t ^ 2 + 1) * z := by positivity
        linarith
      · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        have h1s : 0 < s + 1 := by linarith [hs.1]
        have hP0 : (t ^ 2 + 1) * (2 * s / (s + 1)) ^ 2 - (s + 1) * (2 * s / (s + 1)) + s < 0 := by
          have hid : (t ^ 2 + 1) * (2 * s / (s + 1)) ^ 2 - (s + 1) * (2 * s / (s + 1)) + s =
              -(s * r ^ 2) / (s + 1) ^ 2 := by
            field_simp [ne_of_gt h1s]; rw [hr_sq]; ring
          rw [hid]
          exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hr_pos]) (sq_pos_of_pos h1s)
        have hlt_sq : (2 * (t ^ 2 + 1) * (2 * s / (s + 1)) - (s + 1)) ^ 2 < r ^ 2 := by
          have hid2 : (2 * (t ^ 2 + 1) * (2 * s / (s + 1)) - (s + 1)) ^ 2 - r ^ 2 =
              4 * (t ^ 2 + 1) *
                ((t ^ 2 + 1) * (2 * s / (s + 1)) ^ 2 - (s + 1) * (2 * s / (s + 1)) + s) := by
            rw [hr_sq]; ring
          nlinarith [sq_nonneg t]
        have hmul_le : 2 * (t ^ 2 + 1) * (2 * s / (s + 1)) ≤ 2 * (t ^ 2 + 1) * z :=
          mul_le_mul_of_nonneg_left hz_ge (by positivity)
        nlinarith

/-- `qLowerBound` is monotonically non-increasing in its second argument `t ≥ 0`. -/
theorem qLowerBound_antitone_right {s t₁ t₂ : ℝ} (hs : s ∈ Set.Ico 0 1)
    (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) (hdisc : 4 * s * t₂ ^ 2 ≤ (1 - s) ^ 2) :
    qLowerBound s t₂ ≤ qLowerBound s t₁ := by
  have ht_sq : 0 ≤ t₂ ^ 2 - t₁ ^ 2 := by nlinarith
  have hdisc1 : 4 * s * t₁ ^ 2 ≤ (1 - s) ^ 2 := by nlinarith [hs.1]
  have hq2 := qLowerBound_quad_eq hdisc
  apply le_qLowerBound_of_quad_nonpos hdisc1
  have : (t₁ ^ 2 + 1) * qLowerBound s t₂ ^ 2 - (s + 1) * qLowerBound s t₂ + s =
      -(t₂ ^ 2 - t₁ ^ 2) * qLowerBound s t₂ ^ 2 := by linarith
  rw [this]; nlinarith [sq_nonneg (qLowerBound s t₂)]

/-- `qLowerBound` is monotonically non-increasing in its first argument `s ∈ [0, 1)`. -/
theorem qLowerBound_antitone_left {s₁ s₂ t : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ < 1)
    (hdisc : 4 * s₂ * t ^ 2 ≤ (1 - s₂) ^ 2) :
    qLowerBound s₂ t ≤ qLowerBound s₁ t := by
  have hdisc1 : 4 * s₁ * t ^ 2 ≤ (1 - s₁) ^ 2 := by
    have h1 : 4 * s₁ * t ^ 2 ≤ 4 * s₂ * t ^ 2 := by nlinarith [sq_nonneg t]
    have h2 : (1 - s₂) ^ 2 ≤ (1 - s₁) ^ 2 := by nlinarith
    linarith
  have hq2 := qLowerBound_quad_eq hdisc
  have hle1 : qLowerBound s₂ t ≤ 1 := qLowerBound_le_one ⟨le_trans hs₁ hs, hs₂⟩
  apply le_qLowerBound_of_quad_nonpos hdisc1
  have : (t ^ 2 + 1) * qLowerBound s₂ t ^ 2 - (s₁ + 1) * qLowerBound s₂ t + s₁ =
      -(s₂ - s₁) * (1 - qLowerBound s₂ t) := by linarith
  rw [this]; nlinarith

/-- Residual-based Rayleigh quotient lower bound (`qbound`): under the spectral assumptions of
`sinbound` together with positive semidefiniteness of `B`, if `x ≠ 0` satisfies `0 < μ(x)`,
`4 γ (ϱ(x) / μ(x))² ≤ (1 - γ)²`, and `sin² ∠(v₁, x) ≤ 1 / (1 + γ)`, then
`qLowerBound γ (ϱ(x) / μ(x)) ≤ μ(x) / μ₁`. -/
theorem rayleighMu_div_ge_qLowerBound {B : V →ₗ[ℝ] V} (hB : B.IsSymmetric)
    (hBpos : ∀ w : V, 0 ≤ ⟪B w, w⟫_ℝ)
    {μ₁ μ₂ γ : ℝ} (hμ₁ : 0 < μ₁) {v₁ : V} (hv₁ : v₁ ≠ 0) (hev₁ : B v₁ = μ₁ • v₁)
    (hspec : ∀ w : V, ⟪v₁, w⟫_ℝ = 0 → ⟪B w, w⟫_ℝ ≤ μ₂ * ⟪w, w⟫_ℝ)
    (hγ : γ ∈ Set.Ico 0 1) (hμ₂ : μ₂ ≤ γ * μ₁)
    {x : V} (hx : x ≠ 0) (hμx : 0 < rayleighMu B x)
    (hτ : 4 * γ * (resNorm B x / rayleighMu B x) ^ 2 ≤ (1 - γ) ^ 2)
    (hsin : Real.sin (acuteAngle v₁ x) ^ 2 ≤ 1 / (1 + γ)) :
    qLowerBound γ (resNorm B x / rayleighMu B x) ≤ rayleighMu B x / μ₁ := by
  set τ := resNorm B x / rayleighMu B x
  by_cases hdep : ∃ c : ℝ, x = c • v₁
  · obtain ⟨c, rfl⟩ := hdep
    have hc : c ≠ 0 := fun hc0 ↦ by rw [hc0, zero_smul] at hx; exact hx rfl
    rw [rayleighMu_smul B hc, rayleighMu_eq_of_apply_eq_smul B hv₁ hev₁, div_self (ne_of_gt hμ₁)]
    exact qLowerBound_le_one hγ
  · push Not at hdep
    set 𝒳 : Submodule ℝ V := Submodule.span ℝ ({v₁, x} : Set V)
    have hdim : Module.finrank ℝ 𝒳 = 2 := finrank_span_pair_of_not_smul hv₁ hdep
    have hfd : FiniteDimensional ℝ 𝒳 := Module.finite_of_finrank_pos (by omega)
    have hv₁_mem : v₁ ∈ 𝒳 := Submodule.subset_span (by simp)
    have hx_mem : x ∈ 𝒳 := Submodule.subset_span (by simp)
    set e₁v : V := ‖v₁‖⁻¹ • v₁; set c : ℝ := ⟪e₁v, x⟫_ℝ; set w : V := x - c • e₁v
    obtain ⟨he₁v_norm, he₁w, hv₁w, hnorm_sq, hsin_w⟩ := sin_sq_eq_orth_comp_div hv₁ hx
    have he₁v_mem : e₁v ∈ 𝒳 := Submodule.smul_mem _ _ hv₁_mem
    have hw_mem : w ∈ 𝒳 := Submodule.sub_mem _ hx_mem (Submodule.smul_mem _ _ he₁v_mem)
    have hw_ne : w ≠ 0 := fun hw0 ↦ hdep (c * ‖v₁‖⁻¹) <| by
      simpa [e₁v, smul_smul] using sub_eq_zero.mp hw0
    set e₂v : V := ‖w‖⁻¹ • w
    have he₂v_mem : e₂v ∈ 𝒳 := Submodule.smul_mem _ _ hw_mem
    have he₂v_norm : ‖e₂v‖ = 1 := by
      simp [e₂v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have hev_orth : ⟪e₁v, e₂v⟫_ℝ = 0 := by rw [real_inner_smul_right, he₁w, mul_zero]
    have hv₁e₂ : ⟪v₁, e₂v⟫_ℝ = 0 := by rw [real_inner_smul_right, hv₁w, mul_zero]
    let e₁ : 𝒳 := ⟨e₁v, he₁v_mem⟩; let e₂ : 𝒳 := ⟨e₂v, he₂v_mem⟩; let x' : 𝒳 := ⟨x, hx_mem⟩
    have hx' : x' ≠ 0 := fun h ↦ hx (congrArg Subtype.val h)
    have hBe₁ : projOp B 𝒳 e₁ = μ₁ • e₁ := by
      apply Subtype.ext
      change (𝒳.orthogonalProjectionOnto (B e₁v) : V) = μ₁ • e₁v
      rw [show B e₁v = μ₁ • e₁v by rw [map_smul, hev₁, smul_comm]]
      have hmem : μ₁ • e₁v ∈ 𝒳 := Submodule.smul_mem _ _ he₁v_mem
      exact congrArg Subtype.val
        (𝒳.orthogonalProjectionOnto_mem_subspace_eq_self ⟨μ₁ • e₁v, hmem⟩)
    set b : ℝ := ⟪B e₂v, e₂v⟫_ℝ
    have hBe₂ : projOp B 𝒳 e₂ = b • e₂ := by
      have hdec := twoDim_decomp hdim (show ‖e₁‖ = 1 from he₁v_norm)
        (show ‖e₂‖ = 1 from he₂v_norm) (show ⟪e₁, e₂⟫_ℝ = 0 from hev_orth) (projOp B 𝒳 e₂)
      have h1 : ⟪e₁, projOp B 𝒳 e₂⟫_ℝ = 0 := by
        rw [← isSymmetric_projOp hB 𝒳 e₁ e₂, hBe₁, real_inner_smul_left,
          show ⟪e₁, e₂⟫_ℝ = 0 from hev_orth, mul_zero]
      have h2 : ⟪e₂, projOp B 𝒳 e₂⟫_ℝ = b := by rw [real_inner_comm, inner_projOp]
      rw [h1, h2, zero_smul, zero_add] at hdec; exact hdec
    have hb_le : b ≤ μ₂ := by
      simpa [real_inner_self_eq_norm_sq, he₂v_norm] using hspec e₂v hv₁e₂
    set q₀ := rayleighMu B x / μ₁; set γ₀ := b / μ₁
    set τX := resNorm (projOp B 𝒳) x' / rayleighMu B x
    have hγ₀_nn : 0 ≤ γ₀ := div_nonneg (hBpos e₂v) (le_of_lt hμ₁)
    have hγ₀_le : γ₀ ≤ γ := (div_le_iff₀ hμ₁).mpr (le_trans hb_le hμ₂)
    have hγ₀_lt : γ₀ < 1 := lt_of_le_of_lt hγ₀_le hγ.2
    have hτX_nn : 0 ≤ τX := div_nonneg (resNorm_nonneg _ _) (le_of_lt hμx)
    have hτX_le : τX ≤ τ := div_le_div_of_nonneg_right (resNorm_projOp_le B 𝒳 x') (le_of_lt hμx)
    have hdisc_mid : 4 * γ₀ * τ ^ 2 ≤ (1 - γ₀) ^ 2 := by
      have h1 : 4 * γ₀ * τ ^ 2 ≤ 4 * γ * τ ^ 2 := by nlinarith [sq_nonneg τ]
      have h2 : (1 - γ) ^ 2 ≤ (1 - γ₀) ^ 2 := by nlinarith [hγ.2]
      linarith
    have hdisc0 : 4 * γ₀ * τX ^ 2 ≤ (1 - γ₀) ^ 2 := by
      have hsq : τX ^ 2 ≤ τ ^ 2 := by nlinarith
      nlinarith [hγ₀_nn]
    have hquad0 : (1 - q₀) * (q₀ - γ₀) = τX ^ 2 * q₀ ^ 2 := by
      have htemple := temple_eq_twoDim hdim (show ‖e₁‖ = 1 from he₁v_norm)
        (show ‖e₂‖ = 1 from he₂v_norm) (show ⟪e₁, e₂⟫_ℝ = 0 from hev_orth) hBe₁ hBe₂ hx'
      change (1 - rayleighMu B x / μ₁) * (rayleighMu B x / μ₁ - b / μ₁) =
        (resNorm (projOp B 𝒳) x' / rayleighMu B x) ^ 2 * (rayleighMu B x / μ₁) ^ 2
      have hne1 : μ₁ ≠ 0 := ne_of_gt hμ₁; have hne2 : rayleighMu B x ≠ 0 := ne_of_gt hμx
      field_simp; linarith
    have hsin_eq : Real.sin (acuteAngle v₁ x) ^ 2 = (1 - q₀) / (1 - γ₀) := by
      have hx'_dec : x' = c • e₁ + ‖w‖ • e₂ := Subtype.ext <| by
        change x = c • e₁v + ‖w‖ • (‖w‖⁻¹ • w)
        rw [show ‖w‖ • (‖w‖⁻¹ • w) = w by
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), one_smul]]
        simp [w]
      have hBxx : ⟪B x, x⟫_ℝ = μ₁ * c ^ 2 + b * ‖w‖ ^ 2 := by
        rw [← inner_projOp B 𝒳 x' x']
        have hBx' : projOp B 𝒳 x' = (μ₁ * c) • e₁ + (b * ‖w‖) • e₂ := by
          rw [hx'_dec, map_add, map_smul, map_smul, hBe₁, hBe₂, smul_smul, smul_smul,
            mul_comm c μ₁, mul_comm ‖w‖ b]
        rw [hBx', hx'_dec, inner_add_smul_orthonormal (show ‖e₁‖ = 1 from he₁v_norm)
          (show ‖e₂‖ = 1 from he₂v_norm) (show ⟪e₁, e₂⟫_ℝ = 0 from hev_orth)]; ring
      rw [hsin_w]
      change ‖w‖ ^ 2 / ‖x‖ ^ 2 = (1 - rayleighMu B x / μ₁) / (1 - b / μ₁)
      rw [rayleighMu_def, real_inner_self_eq_norm_sq, hBxx]
      have hμb : μ₁ - b ≠ 0 := by
        have hlt : b < μ₁ := (div_lt_one hμ₁).mp hγ₀_lt
        linarith
      have h1γ₀ : 1 - b / μ₁ ≠ 0 := ne_of_gt (sub_pos.mpr hγ₀_lt)
      have hμ₁_ne : μ₁ ≠ 0 := ne_of_gt hμ₁; have hx_ne : ‖x‖ ^ 2 ≠ 0 := by positivity
      change ‖x‖ ^ 2 = c ^ 2 + ‖w‖ ^ 2 at hnorm_sq
      rw [hnorm_sq]; field_simp [hμb]; ring
    have hq₀_ge : 2 * γ₀ / (γ₀ + 1) ≤ q₀ := by
      have h1γ₀_pos : 0 < 1 - γ₀ := sub_pos.mpr hγ₀_lt
      have hq₀_eq : q₀ = 1 - Real.sin (acuteAngle v₁ x) ^ 2 * (1 - γ₀) := by
        linarith [(eq_div_iff (ne_of_gt h1γ₀_pos)).mp hsin_eq]
      have hsin0 : Real.sin (acuteAngle v₁ x) ^ 2 ≤ 1 / (1 + γ₀) :=
        le_trans hsin (one_div_le_one_div_of_le (by linarith) (by linarith))
      have hmul := mul_le_mul_of_nonneg_right hsin0 (le_of_lt h1γ₀_pos)
      have hident : 1 - 1 / (1 + γ₀) * (1 - γ₀) = 2 * γ₀ / (γ₀ + 1) := by
        have hpos : γ₀ + 1 ≠ 0 := by linarith
        field_simp; ring
      linarith
    calc qLowerBound γ τ
        ≤ qLowerBound γ₀ τ := qLowerBound_antitone_left hγ₀_nn hγ₀_le hγ.2 hτ
      _ ≤ qLowerBound γ₀ τX :=
          qLowerBound_antitone_right ⟨hγ₀_nn, hγ₀_lt⟩ hτX_nn hτX_le hdisc_mid
      _ = q₀ := (eq_qLowerBound_of_quad_eq ⟨hγ₀_nn, hγ₀_lt⟩ hdisc0 (div_pos hμx hμ₁) hq₀_ge
          hquad0).symm

/-- Verbatim `qassumptions` form of `qbound` for `γ ∈ (0, 1)` and
`ϱ(x) / μ(x) ≤ (1 - γ) / (2 √γ)`. -/
theorem rayleighMu_div_ge_qLowerBound_of_le_div_sqrt {B : V →ₗ[ℝ] V} (hB : B.IsSymmetric)
    (hBpos : ∀ w : V, 0 ≤ ⟪B w, w⟫_ℝ)
    {μ₁ μ₂ γ : ℝ} (hμ₁ : 0 < μ₁) {v₁ : V} (hv₁ : v₁ ≠ 0) (hev₁ : B v₁ = μ₁ • v₁)
    (hspec : ∀ w : V, ⟪v₁, w⟫_ℝ = 0 → ⟪B w, w⟫_ℝ ≤ μ₂ * ⟪w, w⟫_ℝ)
    (hγ : γ ∈ Set.Ioo 0 1) (hμ₂ : μ₂ ≤ γ * μ₁)
    {x : V} (hx : x ≠ 0) (hμx : 0 < rayleighMu B x)
    (hτ : resNorm B x / rayleighMu B x ≤ (1 - γ) / (2 * Real.sqrt γ))
    (hsin : Real.sin (acuteAngle v₁ x) ^ 2 ≤ 1 / (1 + γ)) :
    qLowerBound γ (resNorm B x / rayleighMu B x) ≤ rayleighMu B x / μ₁ := by
  have hsq : 4 * γ * (resNorm B x / rayleighMu B x) ^ 2 ≤ (1 - γ) ^ 2 := by
    have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ.1
    have hmul : 2 * Real.sqrt γ * (resNorm B x / rayleighMu B x) ≤ 1 - γ := by
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt γ)).mp hτ]
    have hnn : 0 ≤ 2 * Real.sqrt γ * (resNorm B x / rayleighMu B x) :=
      mul_nonneg (by positivity) (div_nonneg (resNorm_nonneg B x) (le_of_lt hμx))
    have hid : (2 * Real.sqrt γ * (resNorm B x / rayleighMu B x)) ^ 2 =
        4 * γ * (resNorm B x / rayleighMu B x) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hγ.1)]; ring
    nlinarith
  exact rayleighMu_div_ge_qLowerBound hB hBpos hμ₁ hv₁ hev₁ hspec ⟨le_of_lt hγ.1, hγ.2⟩ hμ₂
    hx hμx hsq hsin

/-- Sufficient Rayleigh quotient condition (`gammacoresp`, `BKPsqpinvit.tex` L2413):
`2 γ / (γ + 1) ≤ μ(x) / μ₁` implies the angle hypothesis `sin² ∠(v₁, x) ≤ 1 / (1 + γ)` of
`qbound`. -/
theorem sin_sq_le_inv_one_add_of_rayleighMu_ge {B : V →ₗ[ℝ] V} (hB : B.IsSymmetric)
    {μ₁ μ₂ γ : ℝ} (hμ₁ : 0 < μ₁) {v₁ : V} (hv₁ : v₁ ≠ 0) (hev₁ : B v₁ = μ₁ • v₁)
    (hspec : ∀ w : V, ⟪v₁, w⟫_ℝ = 0 → ⟪B w, w⟫_ℝ ≤ μ₂ * ⟪w, w⟫_ℝ)
    (hγ : γ ∈ Set.Ico 0 1) (hμ₂ : μ₂ ≤ γ * μ₁) {x : V} (hx : x ≠ 0)
    (hge : 2 * γ / (γ + 1) ≤ rayleighMu B x / μ₁) :
    Real.sin (acuteAngle v₁ x) ^ 2 ≤ 1 / (1 + γ) := by
  have h1 := sin_sq_acuteAngle_le_of_rayleighMu hB hμ₁ hv₁ hev₁ hspec hγ hμ₂ hx
  have h2 : (1 - rayleighMu B x / μ₁) / (1 - γ) ≤ (1 - 2 * γ / (γ + 1)) / (1 - γ) :=
    div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr (le_of_lt hγ.2))
  have h3 : (1 - 2 * γ / (γ + 1)) / (1 - γ) = 1 / (1 + γ) := by
    have hne1 : 1 - γ ≠ 0 := ne_of_gt (sub_pos.mpr hγ.2)
    have hne2 : γ + 1 ≠ 0 := by linarith [hγ.1]
    have hne3 : 1 + γ ≠ 0 := by linarith [hγ.1]
    field_simp; ring
  linarith

end

end

end Papers.arxiv_2604_16118
