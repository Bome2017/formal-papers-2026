module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, Carmela Marangi,
   "Turing-region preservation in matrix-oriented splitting methods for reaction-diffusion
   systems", arXiv:2606.23211, https://arxiv.org/abs/2606.23211. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_23211.TensorDiscretization

/-!
# Scalar Diffusive Factors, Reaction Jacobians, and Modal Amplification Matrices

Scalar diffusive damping factors `b_x^{\mathcal D}(μ)` (`\eqref{eq:diffusion_factors}`), diagonal
diffusive matrices `B_{h_t}^{\mathcal D}(μ)`, all five linearized reaction Jacobian classes
`A_{h_t}^{\mathcal S}` (Table `\ref{tab:reaction_jacobians}`), their traces and determinants, and
the unified modal amplification factorization `G_{h_t}^{D-S}(μ) = B_{h_t}^D(μ) A_{h_t}^S`
(`lem:general_modal_matrix`) (`arXiv:2606.23211`, Section `\ref{sec:discrete_turing}`).

## Main declarations

* `diffFactor`, `diffFactor_def`, `diffFactor_pos_and_le_one`, `diffMatrix`, `diffMatrix_def`.
* `reactionJacobian`, `reactionJacobian_def`, `reactionJacobian_poisson_eq`,
  `reactionJacobian_at_zero`, `reactionJacobian_det`, `reactionJacobian_trace`.
* `modalAmpMatrix`, `modalAmpMatrix_eq_diff_mul_reaction`,
  `modalAmpMatrix_zero_eq_reactionJacobian`, `modalAmpMatrix_apply`, `lem_general_modal_matrix`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2606.23211`):
  `\label{sec:discrete_turing}` (`\label{lem:general_modal_matrix}`,
  `\eqref{eq:diffusion_factors}`, Table `\ref{tab:reaction_jacobians}`).

## Formalization Notes

None (under the standard nondegeneracy assumptions `1 - h_t f_u ≠ 0` for `SE/PE` and
`1 - h_t g_v ≠ 0` for `ASE/APE`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23211

open Matrix

/-! ### 1. Diffusive Damping Factors and Modal Diffusion Matrices -/

/-- Scalar diffusive damping factor `b_x^{\mathcal D}(μ)` (`\eqref{eq:diffusion_factors}`). -/
def diffFactor (d : DiffusionScheme) (h_t D μ : ℝ) : ℝ :=
  match d with
  | .ie => 1 / (1 + h_t * D * μ)
  | .ex => Real.exp (-h_t * D * μ)

/-- Definitional unfolding of `diffFactor`. -/
theorem diffFactor_def (d : DiffusionScheme) (h_t D μ : ℝ) :
    diffFactor d h_t D μ = match d with
      | .ie => 1 / (1 + h_t * D * μ)
      | .ex => Real.exp (-h_t * D * μ) := rfl

@[simp, grind =] theorem diffFactor_ie (h_t D μ : ℝ) :
    diffFactor .ie h_t D μ = 1 / (1 + h_t * D * μ) := rfl
@[simp, grind =] theorem diffFactor_ex (h_t D μ : ℝ) :
    diffFactor .ex h_t D μ = Real.exp (-h_t * D * μ) := rfl
@[simp, grind =] theorem diffFactor_zero (d : DiffusionScheme) (h_t D : ℝ) :
    diffFactor d h_t D 0 = 1 := by cases d <;> simp

/-- Positivity and `[0, 1]` damping bound for `diffFactor` when `h_t ≥ 0`, `D ≥ 0`, `μ ≥ 0`. -/
theorem diffFactor_pos_and_le_one (d : DiffusionScheme) {h_t D μ : ℝ}
    (hh : 0 ≤ h_t) (hD : 0 ≤ D) (hμ : 0 ≤ μ) :
    0 < diffFactor d h_t D μ ∧ diffFactor d h_t D μ ≤ 1 := by
  have hprod : 0 ≤ h_t * D * μ := mul_nonneg (mul_nonneg hh hD) hμ
  cases d with
  | ie =>
    rw [diffFactor_ie]
    exact ⟨div_pos zero_lt_one (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  | ex =>
    rw [diffFactor_ex]
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩

/-- Diagonal diffusive damping matrix `B_{h_t}^{\mathcal D}(μ) = diag(b_u^{\mathcal D}(μ),
b_v^{\mathcal D}(μ))`. -/
def diffMatrix (d : DiffusionScheme) (h_t Dᵤ Dᵥ μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![diffFactor d h_t Dᵤ μ, diffFactor d h_t Dᵥ μ]

/-- Definitional unfolding of `diffMatrix`. -/
theorem diffMatrix_def (d : DiffusionScheme) (h_t Dᵤ Dᵥ μ : ℝ) :
    diffMatrix d h_t Dᵤ Dᵥ μ =
      Matrix.diagonal ![diffFactor d h_t Dᵤ μ, diffFactor d h_t Dᵥ μ] := rfl

@[simp, grind =] theorem diffMatrix_zero_zero (d : DiffusionScheme) (h_t Dᵤ Dᵥ μ : ℝ) :
    diffMatrix d h_t Dᵤ Dᵥ μ 0 0 = diffFactor d h_t Dᵤ μ := by simp [diffMatrix_def]
@[simp, grind =] theorem diffMatrix_zero_one (d : DiffusionScheme) (h_t Dᵤ Dᵥ μ : ℝ) :
    diffMatrix d h_t Dᵤ Dᵥ μ 0 1 = 0 := by simp [diffMatrix_def]
@[simp, grind =] theorem diffMatrix_one_zero (d : DiffusionScheme) (h_t Dᵤ Dᵥ μ : ℝ) :
    diffMatrix d h_t Dᵤ Dᵥ μ 1 0 = 0 := by simp [diffMatrix_def]
@[simp, grind =] theorem diffMatrix_one_one (d : DiffusionScheme) (h_t Dᵤ Dᵥ μ : ℝ) :
    diffMatrix d h_t Dᵤ Dᵥ μ 1 1 = diffFactor d h_t Dᵥ μ := by simp [diffMatrix_def]
@[simp, grind =] theorem diffMatrix_at_zero (d : DiffusionScheme) (h_t Dᵤ Dᵥ : ℝ) :
    diffMatrix d h_t Dᵤ Dᵥ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-! ### 2. Reaction Jacobians and Modal Amplification Matrix `G_{h_t}^{D-S}(μ)` -/

/-- Linearized reaction amplification matrix `A_{h_t}^{\mathcal S}` from Table
`\ref{tab:reaction_jacobians}`, indexed by `ReactionScheme`. -/
def reactionJacobian (s : ReactionScheme) (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s_f := 1 - h_t * fᵤ
  let s_g := 1 - h_t * gᵥ
  match s.reactionClass with
  | .ee => Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 + h_t * fᵤ else h_t * fᵥ)
      else (if j = 0 then h_t * gᵤ else 1 + h_t * gᵥ)
  | .ase => Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then 1 + h_t * fᵤ + h_t ^ 2 * fᵥ * gᵤ / s_g else h_t * fᵥ / s_g)
      else (if j = 0 then h_t * gᵤ / s_g else 1 / s_g)
  | .se => Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 / s_f else h_t * fᵥ / s_f)
      else (if j = 0 then h_t * gᵤ / s_f else 1 + h_t * gᵥ + h_t ^ 2 * gᵤ * fᵥ / s_f)
  | .evse => Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 + h_t * fᵤ else h_t * fᵥ)
      else (if j = 0 then h_t * gᵤ * (1 + h_t * fᵤ) else 1 + h_t * gᵥ + h_t ^ 2 * gᵤ * fᵥ)
  | .evase => Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then 1 + h_t * fᵤ + h_t ^ 2 * fᵥ * gᵤ else h_t * fᵥ * (1 + h_t * gᵥ))
      else (if j = 0 then h_t * gᵤ else 1 + h_t * gᵥ)

/-- Definitional unfolding of `reactionJacobian`. -/
theorem reactionJacobian_def (s : ReactionScheme) (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ =
      let s_f := 1 - h_t * fᵤ
      let s_g := 1 - h_t * gᵥ
      match s.reactionClass with
      | .ee => Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then 1 + h_t * fᵤ else h_t * fᵥ)
          else (if j = 0 then h_t * gᵤ else 1 + h_t * gᵥ)
      | .ase => Matrix.of fun i j ↦
          if i = 0 then
            (if j = 0 then 1 + h_t * fᵤ + h_t ^ 2 * fᵥ * gᵤ / s_g else h_t * fᵥ / s_g)
          else (if j = 0 then h_t * gᵤ / s_g else 1 / s_g)
      | .se => Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then 1 / s_f else h_t * fᵥ / s_f)
          else (if j = 0 then h_t * gᵤ / s_f else 1 + h_t * gᵥ + h_t ^ 2 * gᵤ * fᵥ / s_f)
      | .evse => Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then 1 + h_t * fᵤ else h_t * fᵥ)
          else (if j = 0 then h_t * gᵤ * (1 + h_t * fᵤ) else 1 + h_t * gᵥ + h_t ^ 2 * gᵤ * fᵥ)
      | .evase => Matrix.of fun i j ↦
          if i = 0 then
            (if j = 0 then 1 + h_t * fᵤ + h_t ^ 2 * fᵥ * gᵤ else h_t * fᵥ * (1 + h_t * gᵥ))
          else (if j = 0 then h_t * gᵤ else 1 + h_t * gᵥ) := rfl

/-- Poisson-type reaction Jacobians coincide with their symplectic counterparts. -/
theorem reactionJacobian_poisson_eq (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .pe h_t fᵤ fᵥ gᵤ gᵥ = reactionJacobian .se h_t fᵤ fᵥ gᵤ gᵥ ∧
      reactionJacobian .ape h_t fᵤ fᵥ gᵤ gᵥ = reactionJacobian .ase h_t fᵤ fᵥ gᵤ gᵥ ∧
      reactionJacobian .evpe h_t fᵤ fᵥ gᵤ gᵥ = reactionJacobian .evse h_t fᵤ fᵥ gᵤ gᵥ ∧
      reactionJacobian .evape h_t fᵤ fᵥ gᵤ gᵥ = reactionJacobian .evase h_t fᵤ fᵥ gᵤ gᵥ :=
  ⟨rfl, rfl, rfl, rfl⟩

@[simp, grind =] theorem reactionJacobian_pe_eq (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .pe h_t fᵤ fᵥ gᵤ gᵥ = reactionJacobian .se h_t fᵤ fᵥ gᵤ gᵥ := rfl
@[simp, grind =] theorem reactionJacobian_ape_eq (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .ape h_t fᵤ fᵥ gᵤ gᵥ = reactionJacobian .ase h_t fᵤ fᵥ gᵤ gᵥ := rfl
@[simp, grind =] theorem reactionJacobian_evpe_eq (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .evpe h_t fᵤ fᵥ gᵤ gᵥ = reactionJacobian .evse h_t fᵤ fᵥ gᵤ gᵥ := rfl
@[simp, grind =] theorem reactionJacobian_evape_eq (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .evape h_t fᵤ fᵥ gᵤ gᵥ = reactionJacobian .evase h_t fᵤ fᵥ gᵤ gᵥ := rfl

@[simp, grind =] theorem reactionJacobian_ee_zero_zero (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .ee h_t fᵤ fᵥ gᵤ gᵥ 0 0 = 1 + h_t * fᵤ := rfl
@[simp, grind =] theorem reactionJacobian_ee_zero_one (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .ee h_t fᵤ fᵥ gᵤ gᵥ 0 1 = h_t * fᵥ := rfl
@[simp, grind =] theorem reactionJacobian_ee_one_zero (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .ee h_t fᵤ fᵥ gᵤ gᵥ 1 0 = h_t * gᵤ := rfl
@[simp, grind =] theorem reactionJacobian_ee_one_one (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .ee h_t fᵤ fᵥ gᵤ gᵥ 1 1 = 1 + h_t * gᵥ := rfl

@[simp, grind =] theorem reactionJacobian_ase_zero_zero (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .ase h_t fᵤ fᵥ gᵤ gᵥ 0 0 =
      1 + h_t * fᵤ + h_t ^ 2 * fᵥ * gᵤ / (1 - h_t * gᵥ) := rfl
@[simp, grind =] theorem reactionJacobian_ase_zero_one (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .ase h_t fᵤ fᵥ gᵤ gᵥ 0 1 = h_t * fᵥ / (1 - h_t * gᵥ) := rfl
@[simp, grind =] theorem reactionJacobian_ase_one_zero (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .ase h_t fᵤ fᵥ gᵤ gᵥ 1 0 = h_t * gᵤ / (1 - h_t * gᵥ) := rfl
@[simp, grind =] theorem reactionJacobian_ase_one_one (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .ase h_t fᵤ fᵥ gᵤ gᵥ 1 1 = 1 / (1 - h_t * gᵥ) := rfl

@[simp, grind =] theorem reactionJacobian_se_zero_zero (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .se h_t fᵤ fᵥ gᵤ gᵥ 0 0 = 1 / (1 - h_t * fᵤ) := rfl
@[simp, grind =] theorem reactionJacobian_se_zero_one (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .se h_t fᵤ fᵥ gᵤ gᵥ 0 1 = h_t * fᵥ / (1 - h_t * fᵤ) := rfl
@[simp, grind =] theorem reactionJacobian_se_one_zero (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .se h_t fᵤ fᵥ gᵤ gᵥ 1 0 = h_t * gᵤ / (1 - h_t * fᵤ) := rfl
@[simp, grind =] theorem reactionJacobian_se_one_one (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .se h_t fᵤ fᵥ gᵤ gᵥ 1 1 =
      1 + h_t * gᵥ + h_t ^ 2 * gᵤ * fᵥ / (1 - h_t * fᵤ) := rfl

@[simp, grind =] theorem reactionJacobian_evse_zero_zero (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .evse h_t fᵤ fᵥ gᵤ gᵥ 0 0 = 1 + h_t * fᵤ := rfl
@[simp, grind =] theorem reactionJacobian_evse_zero_one (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .evse h_t fᵤ fᵥ gᵤ gᵥ 0 1 = h_t * fᵥ := rfl
@[simp, grind =] theorem reactionJacobian_evse_one_zero (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .evse h_t fᵤ fᵥ gᵤ gᵥ 1 0 = h_t * gᵤ * (1 + h_t * fᵤ) := rfl
@[simp, grind =] theorem reactionJacobian_evse_one_one (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .evse h_t fᵤ fᵥ gᵤ gᵥ 1 1 = 1 + h_t * gᵥ + h_t ^ 2 * gᵤ * fᵥ := rfl

@[simp, grind =] theorem reactionJacobian_evase_zero_zero (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .evase h_t fᵤ fᵥ gᵤ gᵥ 0 0 = 1 + h_t * fᵤ + h_t ^ 2 * fᵥ * gᵤ := rfl
@[simp, grind =] theorem reactionJacobian_evase_zero_one (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .evase h_t fᵤ fᵥ gᵤ gᵥ 0 1 = h_t * fᵥ * (1 + h_t * gᵥ) := rfl
@[simp, grind =] theorem reactionJacobian_evase_one_zero (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .evase h_t fᵤ fᵥ gᵤ gᵥ 1 0 = h_t * gᵤ := rfl
@[simp, grind =] theorem reactionJacobian_evase_one_one (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian .evase h_t fᵤ fᵥ gᵤ gᵥ 1 1 = 1 + h_t * gᵥ := rfl

/-- Every linearized reaction Jacobian reduces to `1` at `h_t = 0`. -/
@[simp, grind =] theorem reactionJacobian_at_zero (s : ReactionScheme) (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionJacobian s 0 fᵤ fᵥ gᵤ gᵥ = 1 := by
  cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [reactionJacobian_def]

/-- Determinant formulas for `reactionJacobian` across all five classes. -/
theorem reactionJacobian_det (s : ReactionScheme) (h_t fᵤ fᵥ gᵤ gᵥ : ℝ)
    (hsf : s.reactionClass = .se → 1 - h_t * fᵤ ≠ 0)
    (hsg : s.reactionClass = .ase → 1 - h_t * gᵥ ≠ 0) :
    (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ).det =
      match s.reactionClass with
      | .ee => 1 + h_t * (fᵤ + gᵥ) + h_t ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ)
      | .ase => (1 + h_t * fᵤ) / (1 - h_t * gᵥ)
      | .se => (1 + h_t * gᵥ) / (1 - h_t * fᵤ)
      | .evse => (1 + h_t * fᵤ) * (1 + h_t * gᵥ)
      | .evase => (1 + h_t * fᵤ) * (1 + h_t * gᵥ) := by
  cases s with
  | ee => simp [Matrix.det_fin_two]; ring
  | se => have h := hsf rfl; simp [Matrix.det_fin_two]; field_simp; ring
  | evse => simp [Matrix.det_fin_two]; ring
  | ase => have h := hsg rfl; simp [Matrix.det_fin_two]; field_simp; ring
  | evase => simp [Matrix.det_fin_two]; ring
  | pe => have h := hsf rfl; simp [Matrix.det_fin_two]; field_simp; ring
  | evpe => simp [Matrix.det_fin_two]; ring
  | ape => have h := hsg rfl; simp [Matrix.det_fin_two]; field_simp; ring
  | evape => simp [Matrix.det_fin_two]; ring

/-- Trace formulas for `reactionJacobian` across all five classes. -/
theorem reactionJacobian_trace (s : ReactionScheme) (h_t fᵤ fᵥ gᵤ gᵥ : ℝ)
    (hsf : s.reactionClass = .se → 1 - h_t * fᵤ ≠ 0)
    (hsg : s.reactionClass = .ase → 1 - h_t * gᵥ ≠ 0) :
    (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ).trace =
      match s.reactionClass with
      | .ee => 2 + h_t * (fᵤ + gᵥ)
      | .ase => (2 + h_t * (fᵤ - gᵥ) - h_t ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ)) / (1 - h_t * gᵥ)
      | .se => (2 + h_t * (gᵥ - fᵤ) - h_t ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ)) / (1 - h_t * fᵤ)
      | .evse => 2 + h_t * (fᵤ + gᵥ) + h_t ^ 2 * fᵥ * gᵤ
      | .evase => 2 + h_t * (fᵤ + gᵥ) + h_t ^ 2 * fᵥ * gᵤ := by
  cases s with
  | ee => simp [Matrix.trace_fin_two]; ring
  | se => have h := hsf rfl; simp [Matrix.trace_fin_two]; field_simp; ring
  | evse => simp [Matrix.trace_fin_two]; ring
  | ase => have h := hsg rfl; simp [Matrix.trace_fin_two]; field_simp; ring
  | evase => simp [Matrix.trace_fin_two]; ring
  | pe => have h := hsf rfl; simp [Matrix.trace_fin_two]; field_simp; ring
  | evpe => simp [Matrix.trace_fin_two]; ring
  | ape => have h := hsg rfl; simp [Matrix.trace_fin_two]; field_simp; ring
  | evape => simp [Matrix.trace_fin_two]; ring

@[simp, grind =] theorem reactionJacobian_ee_det (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    (reactionJacobian .ee h_t fᵤ fᵥ gᵤ gᵥ).det =
      1 + h_t * (fᵤ + gᵥ) + h_t ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ) :=
  reactionJacobian_det .ee h_t fᵤ fᵥ gᵤ gᵥ (by simp) (by simp)

@[simp, grind =] theorem reactionJacobian_evse_det (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    (reactionJacobian .evse h_t fᵤ fᵥ gᵤ gᵥ).det = (1 + h_t * fᵤ) * (1 + h_t * gᵥ) :=
  reactionJacobian_det .evse h_t fᵤ fᵥ gᵤ gᵥ (by simp) (by simp)

@[simp, grind =] theorem reactionJacobian_evase_det (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    (reactionJacobian .evase h_t fᵤ fᵥ gᵤ gᵥ).det = (1 + h_t * fᵤ) * (1 + h_t * gᵥ) :=
  reactionJacobian_det .evase h_t fᵤ fᵥ gᵤ gᵥ (by simp) (by simp)

theorem reactionJacobian_ase_det {h_t fᵤ fᵥ gᵤ gᵥ : ℝ} (hsg : 1 - h_t * gᵥ ≠ 0) :
    (reactionJacobian .ase h_t fᵤ fᵥ gᵤ gᵥ).det = (1 + h_t * fᵤ) / (1 - h_t * gᵥ) :=
  reactionJacobian_det .ase h_t fᵤ fᵥ gᵤ gᵥ (by simp) (fun _ ↦ hsg)

theorem reactionJacobian_se_det {h_t fᵤ fᵥ gᵤ gᵥ : ℝ} (hsf : 1 - h_t * fᵤ ≠ 0) :
    (reactionJacobian .se h_t fᵤ fᵥ gᵤ gᵥ).det = (1 + h_t * gᵥ) / (1 - h_t * fᵤ) :=
  reactionJacobian_det .se h_t fᵤ fᵥ gᵤ gᵥ (fun _ ↦ hsf) (by simp)

@[simp, grind =] theorem reactionJacobian_ee_trace (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    (reactionJacobian .ee h_t fᵤ fᵥ gᵤ gᵥ).trace = 2 + h_t * (fᵤ + gᵥ) :=
  reactionJacobian_trace .ee h_t fᵤ fᵥ gᵤ gᵥ (by simp) (by simp)

@[simp, grind =] theorem reactionJacobian_evse_trace (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    (reactionJacobian .evse h_t fᵤ fᵥ gᵤ gᵥ).trace =
      2 + h_t * (fᵤ + gᵥ) + h_t ^ 2 * fᵥ * gᵤ :=
  reactionJacobian_trace .evse h_t fᵤ fᵥ gᵤ gᵥ (by simp) (by simp)

@[simp, grind =] theorem reactionJacobian_evase_trace (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    (reactionJacobian .evase h_t fᵤ fᵥ gᵤ gᵥ).trace =
      2 + h_t * (fᵤ + gᵥ) + h_t ^ 2 * fᵥ * gᵤ :=
  reactionJacobian_trace .evase h_t fᵤ fᵥ gᵤ gᵥ (by simp) (by simp)

theorem reactionJacobian_ase_trace {h_t fᵤ fᵥ gᵤ gᵥ : ℝ} (hsg : 1 - h_t * gᵥ ≠ 0) :
    (reactionJacobian .ase h_t fᵤ fᵥ gᵤ gᵥ).trace =
      (2 + h_t * (fᵤ - gᵥ) - h_t ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ)) / (1 - h_t * gᵥ) :=
  reactionJacobian_trace .ase h_t fᵤ fᵥ gᵤ gᵥ (by simp) (fun _ ↦ hsg)

theorem reactionJacobian_se_trace {h_t fᵤ fᵥ gᵤ gᵥ : ℝ} (hsf : 1 - h_t * fᵤ ≠ 0) :
    (reactionJacobian .se h_t fᵤ fᵥ gᵤ gᵥ).trace =
      (2 + h_t * (gᵥ - fᵤ) - h_t ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ)) / (1 - h_t * fᵤ) :=
  reactionJacobian_trace .se h_t fᵤ fᵥ gᵤ gᵥ (fun _ ↦ hsf) (by simp)

/-- Fully discrete `2 × 2` modal amplification matrix
`G_{h_t}^{\mathcal D-\mathcal S}(\mu) = B_{h_t}^{\mathcal D}(\mu) * A_{h_t}^{\mathcal S}`
(`lem:general_modal_matrix`). -/
def modalAmpMatrix (d : DiffusionScheme) (s : ReactionScheme)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diffMatrix d h_t Dᵤ Dᵥ μ * reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ

/-- Definitional factorization `G_{h_t}^{D-S}(μ) = B_{h_t}^D(μ) A_{h_t}^S`. -/
theorem modalAmpMatrix_eq_diff_mul_reaction (d : DiffusionScheme) (s : ReactionScheme)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      diffMatrix d h_t Dᵤ Dᵥ μ * reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ := rfl

/-- At the homogeneous mode `μ = 0`, `G_{h_t}^{D-S}(0) = A_{h_t}^S`. -/
@[simp, grind =] theorem modalAmpMatrix_zero_eq_reactionJacobian (d : DiffusionScheme)
    (s : ReactionScheme) (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ 0 = reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ := by
  rw [modalAmpMatrix_eq_diff_mul_reaction, diffMatrix_at_zero, Matrix.one_mul]

/-- Entry formula `(G(μ)) 0 j = b_u^D(μ) * (A^S 0 j)` and `(G(μ)) 1 j = b_v^D(μ) * (A^S 1 j)`.
-/
theorem modalAmpMatrix_apply (d : DiffusionScheme) (s : ReactionScheme)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) (i j : Fin 2) :
    modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ i j =
      (if i = 0 then diffFactor d h_t Dᵤ μ else diffFactor d h_t Dᵥ μ) *
        reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ i j := by
  rw [modalAmpMatrix_eq_diff_mul_reaction, diffMatrix_def, Matrix.diagonal_mul]
  fin_cases i <;> simp

/-- **Lemma `lem:general_modal_matrix`**: For any tensor eigenmode `(vₓ, vᵧ)` (`μ = -(λₓ + λᵧ)`),
composing a linearized reaction step `z₁ = A^S *ᵥ z` on `(z 0 • tensorMode, z 1 • tensorMode)`
with either the implicit Euler Sylvester diffusion step (`IE`) or the exact diffusive matrix flow
(`EX`) produces `(G_{h_t}^{D-S}(μ) *ᵥ z)` as the next modal amplitudes. -/
theorem lem_general_modal_matrix {Nx Ny : Type*} [Fintype Nx] [DecidableEq Nx]
    [Fintype Ny] [DecidableEq Ny]
    {Tₓ : Matrix Nx Nx ℝ} {Tᵧ : Matrix Ny Ny ℝ} {vₓ : Nx → ℝ} {vᵧ : Ny → ℝ} {lamX lamY : ℝ}
    (hx : Tₓ *ᵥ vₓ = lamX • vₓ) (hy : Tᵧᵀ *ᵥ vᵧ = lamY • vᵧ) (hne : tensorMode vₓ vᵧ ≠ 0)
    (d : DiffusionScheme) (s : ReactionScheme) (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ)
    (hDu : 0 ≤ Dᵤ) (hDv : 0 ≤ Dᵥ) (hh : 0 ≤ h_t) (hμ : 0 ≤ -(lamX + lamY))
    (z z_next : Fin 2 → ℝ) :
    let μ := -(lamX + lamY)
    let z_react := reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ *ᵥ z
    (match d with
      | .ie =>
        IsIEDiffStep (Dᵤ • Tₓ) (Dᵤ • Tᵧ) h_t (z_react 0 • tensorMode vₓ vᵧ)
          (z_next 0 • tensorMode vₓ vᵧ) ∧
        IsIEDiffStep (Dᵥ • Tₓ) (Dᵥ • Tᵧ) h_t (z_react 1 • tensorMode vₓ vᵧ)
          (z_next 1 • tensorMode vₓ vᵧ)
      | .ex =>
        z_next 0 • tensorMode vₓ vᵧ =
          exactDiffFlow (Dᵤ • Tₓ) (Dᵤ • Tᵧ) h_t (z_react 0 • tensorMode vₓ vᵧ) ∧
        z_next 1 • tensorMode vₓ vᵧ =
          exactDiffFlow (Dᵥ • Tₓ) (Dᵥ • Tᵧ) h_t (z_react 1 • tensorMode vₓ vᵧ)) ↔
      z_next = modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ *ᵥ z := by
  dsimp only
  set μ := -(lamX + lamY)
  set z_react := reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ *ᵥ z
  have hmuleq : (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ *ᵥ z) =
      diffMatrix d h_t Dᵤ Dᵥ μ *ᵥ z_react := by
    rw [modalAmpMatrix_eq_diff_mul_reaction, Matrix.mulVec_mulVec]
  rw [hmuleq]
  have hdiag0 : (diffMatrix d h_t Dᵤ Dᵥ μ *ᵥ z_react) 0 = diffFactor d h_t Dᵤ μ * z_react 0 := by
    rw [diffMatrix_def, Matrix.mulVec_diagonal]; simp
  have hdiag1 : (diffMatrix d h_t Dᵤ Dᵥ μ *ᵥ z_react) 1 = diffFactor d h_t Dᵥ μ * z_react 1 := by
    rw [diffMatrix_def, Matrix.mulVec_diagonal]; simp
  have hinj : ∀ a b : ℝ, a • tensorMode vₓ vᵧ = b • tensorMode vₓ vᵧ → a = b := by
    intro a b hab
    by_contra hne_ab
    exact hne ((smul_eq_zero.mp (by rw [sub_smul, hab, sub_self])).resolve_left
      (sub_ne_zero.mpr hne_ab))
  cases d with
  | ie =>
    rw [isIEDiffStep_tensor hx hy Dᵤ h_t (z_react 0) (z_next 0) hne,
      isIEDiffStep_tensor hx hy Dᵥ h_t (z_react 1) (z_next 1) hne]
    have hpu : 1 + h_t * Dᵤ * μ ≠ 0 := by linarith [mul_nonneg (mul_nonneg hh hDu) hμ]
    have hpv : 1 + h_t * Dᵥ * μ ≠ 0 := by linarith [mul_nonneg (mul_nonneg hh hDv) hμ]
    rw [funext_iff, Fin.forall_fin_two, hdiag0, hdiag1, diffFactor_ie, diffFactor_ie]
    constructor
    · rintro ⟨hu, hv⟩
      exact ⟨by field_simp [hpu]; linarith, by field_simp [hpv]; linarith⟩
    · rintro ⟨hu, hv⟩
      exact ⟨by rw [hu]; field_simp [hpu]; dsimp only [μ]; ring,
        by rw [hv]; field_simp [hpv]; dsimp only [μ]; ring⟩
  | ex =>
    rw [exactDiffFlow_tensor hx hy Dᵤ h_t (z_react 0),
      exactDiffFlow_tensor hx hy Dᵥ h_t (z_react 1)]
    rw [funext_iff, Fin.forall_fin_two, hdiag0, hdiag1, diffFactor_ex, diffFactor_ex]
    have heq (D : ℝ) :
        Real.exp (-h_t * D * -(lamX + lamY)) = Real.exp (-(h_t * D * μ)) := by
      dsimp only [μ]; congr 1; ring
    constructor
    · rintro ⟨hu, hv⟩
      exact ⟨(hinj _ _ hu).trans (by rw [heq Dᵤ]), (hinj _ _ hv).trans (by rw [heq Dᵥ])⟩
    · rintro ⟨hu, hv⟩
      exact ⟨by rw [hu, heq Dᵤ], by rw [hv, heq Dᵥ]⟩

end Papers.arxiv_2606_23211
