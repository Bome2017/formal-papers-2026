module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Schrotshamer, Bernd Kolar, Markus
   Schöberl, "Testing Backward-Flatness of Nonlinear Discrete-Time Systems", arXiv:2602.08385,
   https://arxiv.org/abs/2602.08385. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08385.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Jacobian Submatrices and Rank Conditions for Difference-Flat Parameterizations

Formalization of Section 4.2 of Schrotshamer, Kolar, and Schöberl (2026), establishing the
rank equality between the highest-shift Jacobian blocks `\partial_{y_{[R_2 - 1]}} F_x` and
`\partial_{y_{[R_2]}} F_u` of a difference-flat parameterization (Proposition 1) and the full-rank
and submaximal-rank properties for forward-flat and backward-flat systems (Corollary 2).

## Main declarations

- **Slice Jacobians of the flat parameterization**:
  `jacSliceFx`, `jacSliceFu`, `jacSliceG`, along with basis-application and rank-injectivity
  characterizations.
- **Proposition 1**:
  `fderiv_jacSliceFx_top_eq_comp_jacSliceFu_top`, `rank_jacSliceFx_top_eq_rank_jacSliceFu_top`,
  `rank_jacSliceFx_top_eq_rank_jacSliceFu_top_at_eq`.
- **Corollary 2**:
  `rank_jacSliceG_zero_ge_rank_jacSliceFx_zero`, `cor_flatness_rank_forward_eq_m`,
  `cor_flatness_rank_forward_eq_m_at_eq`, `cor_flatness_rank_forward_lt_m`,
  `rank_jacSliceFx_bottom_eq_rank_jacSliceG_bottom`, `cor_flatness_rank_backward_eq_m`,
  `cor_flatness_rank_backward_eq_m_at_eq`.

## Source correspondence

- `main.tex` (`arXiv:2602.08385v1`, Section 4.2):
  - `\label{eq:Jacobian_ext}`: `jacSliceFx`, `jacSliceFu`, `jacSliceG`.
  - `\label{prop:Jacobi_R2}`: `rank_jacSliceFx_top_eq_rank_jacSliceFu_top`,
    `rank_jacSliceFx_top_eq_rank_jacSliceFu_top_at_eq`.
  - `\label{cor:flatness_rank}`: `cor_flatness_rank_forward_eq_m`,
    `cor_flatness_rank_forward_lt_m`, `rank_jacSliceFx_bottom_eq_rank_jacSliceG_bottom`,
    `cor_flatness_rank_backward_eq_m`.

## Formalization Notes

- See `Papers.arxiv_2602_08385.RankCounterexamples` for the explicit `1`-input and `2`-input
  counterexamples (`forwardFlat_rank_top_eq_m_counterexample*`,
  `backwardFlat_rank_bottom_eq_m_counterexample*`), standard-Lean-axioms universal refutations of
  the unqualified `< m` bound in Corollary 2 (`not_cor_flatness_rank_forward_lt_m`,
  `not_cor_flatness_rank_backward_lt_m`), and the joint standing-hypothesis non-vacuity witness
  (`standing_hypotheses_nonvacuous_witness`).
-/

public section

namespace Papers.arxiv_2602_08385

open Filter Function Matrix Set Topology

/-! ### 1. Linear-Algebraic Rank and Kernel Helpers -/

section LinearRankHelpers

/-- Matrix rank of `(Fin p → ℝ) →ₗ[ℝ] (Fin q → ℝ)` in standard bases equals its range dimension. -/
theorem rank_toMatrix_pi_basisFun {p q : ℕ} (L : (Fin p → ℝ) →ₗ[ℝ] (Fin q → ℝ)) :
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin p)) (Pi.basisFun ℝ (Fin q)) L).rank =
      Module.finrank ℝ (LinearMap.range L) := by
  rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℝ (Fin q)) (Pi.basisFun ℝ (Fin p)),
    Matrix.toLin_toMatrix]

/-- A linear map `(Fin p → ℝ) →ₗ[ℝ] (Fin q → ℝ)` has matrix rank `p` iff it is injective. -/
theorem rank_toMatrix_pi_basisFun_eq_iff_injective {p q : ℕ}
    (L : (Fin p → ℝ) →ₗ[ℝ] (Fin q → ℝ)) :
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin p)) (Pi.basisFun ℝ (Fin q)) L).rank = p ↔
      Function.Injective L := by
  rw [rank_toMatrix_pi_basisFun, ← LinearMap.ker_eq_bot (f := L)]
  have hdim := LinearMap.finrank_range_add_finrank_ker L; rw [Module.finrank_fin_fun ℝ] at hdim
  exact ⟨fun hr ↦ Submodule.finrank_eq_zero.mp (by omega),
    fun hk ↦ by rw [hk, finrank_bot ℝ (Fin p → ℝ)] at hdim; omega⟩

/-- A linear map `(Fin p → ℝ) →ₗ[ℝ] (Fin q → ℝ)` has matrix rank `< p` iff it is not injective. -/
theorem rank_toMatrix_pi_basisFun_lt_iff_not_injective {p q : ℕ}
    (L : (Fin p → ℝ) →ₗ[ℝ] (Fin q → ℝ)) :
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin p)) (Pi.basisFun ℝ (Fin q)) L).rank < p ↔
      ¬ Function.Injective L := by
  have hle :
      (LinearMap.toMatrix (Pi.basisFun ℝ (Fin p)) (Pi.basisFun ℝ (Fin q)) L).rank ≤ p := by
    rw [rank_toMatrix_pi_basisFun]
    simpa [Module.finrank_fin_fun ℝ] using LinearMap.finrank_range_le L
  rw [← rank_toMatrix_pi_basisFun_eq_iff_injective L]; omega

/-- Left-composing a linear map with an injective linear map preserves range dimension. -/
theorem finrank_range_comp_of_injective {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module ℝ M₁] [FiniteDimensional ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] [AddCommGroup M₃] [Module ℝ M₃]
    (L₁ : M₁ →ₗ[ℝ] M₂) {L₂ : M₂ →ₗ[ℝ] M₃} (hL₂ : Function.Injective L₂) :
    Module.finrank ℝ (LinearMap.range (L₂.comp L₁)) = Module.finrank ℝ (LinearMap.range L₁) := by
  have hker : LinearMap.ker (L₂.comp L₁) = LinearMap.ker L₁ := by
    ext x; simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    exact ⟨fun h ↦ hL₂ (h.trans (map_zero L₂).symm), fun h ↦ by rw [h, map_zero]⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (L₂.comp L₁)
  have h2 := LinearMap.finrank_range_add_finrank_ker L₁; rw [hker] at h1; omega

/-- Inclusion of kernels `ker L₂ ≤ ker L₁` implies `finrank (range L₁) ≤ finrank (range L₂)`. -/
theorem finrank_range_le_of_ker_le {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module ℝ M₁] [FiniteDimensional ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] [AddCommGroup M₃] [Module ℝ M₃]
    (L₁ : M₁ →ₗ[ℝ] M₂) (L₂ : M₁ →ₗ[ℝ] M₃) (hker : LinearMap.ker L₂ ≤ LinearMap.ker L₁) :
    Module.finrank ℝ (LinearMap.range L₁) ≤ Module.finrank ℝ (LinearMap.range L₂) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker L₁
  have h2 := LinearMap.finrank_range_add_finrank_ker L₂
  have hkle := Submodule.finrank_mono hker; omega

end LinearRankHelpers

/-! ### 2. Submatrix Jacobians of the Flat Parameterization -/

section ParameterizationJacobians

/-- Partial Jacobian matrix `\partial_{y_{[k]}} F_x(w)` of `F_x` wrt time slice `k`. -/
noncomputable def jacSliceFx {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1))
    (k : Fin m → ℤ) (hkA : ∀ j, -(R₁ j : ℤ) ≤ k j) (hkB : ∀ j, k j ≤ (R₂ j : ℤ) - 1) :
    Matrix (Fin n) (Fin m) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin n))
    ((fderiv ℝ F.Fx w).comp
      (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) k hkA hkB) :
      (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))

theorem jacSliceFx_def {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1))
    (k : Fin m → ℤ) (hkA : ∀ j, -(R₁ j : ℤ) ≤ k j) (hkB : ∀ j, k j ≤ (R₂ j : ℤ) - 1) :
    jacSliceFx F w k hkA hkB = LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin n))
      ((fderiv ℝ F.Fx w).comp (sliceInject (fun j ↦ -(R₁ j : ℤ))
        (fun j ↦ (R₂ j : ℤ) - 1) k hkA hkB) : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by rfl

@[simp] theorem jacSliceFx_apply {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1))
    (k : Fin m → ℤ) (hkA : ∀ j, -(R₁ j : ℤ) ≤ k j) (hkB : ∀ j, k j ≤ (R₂ j : ℤ) - 1)
    (i : Fin n) (j : Fin m) :
    jacSliceFx F w k hkA hkB i j = fderiv ℝ F.Fx w
      (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) k hkA hkB (Pi.single j 1)) i := by
  rw [jacSliceFx_def, LinearMap.toMatrix_apply]; simp

/-- Partial Jacobian matrix `\partial_{y_{[k]}} F_u(w)` of `F_u` wrt time slice `k`. -/
noncomputable def jacSliceFu {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)))
    (k : Fin m → ℤ) (hkA : ∀ j, -(R₁ j : ℤ) ≤ k j) (hkB : ∀ j, k j ≤ (R₂ j : ℤ)) :
    Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m))
    ((fderiv ℝ F.Fu w).comp (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) k hkA hkB) :
      (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))

theorem jacSliceFu_def {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)))
    (k : Fin m → ℤ) (hkA : ∀ j, -(R₁ j : ℤ) ≤ k j) (hkB : ∀ j, k j ≤ (R₂ j : ℤ)) :
    jacSliceFu F w k hkA hkB = LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m))
      ((fderiv ℝ F.Fu w).comp (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) k hkA hkB) :
        (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := by rfl

@[simp] theorem jacSliceFu_apply {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)))
    (k : Fin m → ℤ) (hkA : ∀ j, -(R₁ j : ℤ) ≤ k j) (hkB : ∀ j, k j ≤ (R₂ j : ℤ)) (i j : Fin m) :
    jacSliceFu F w k hkA hkB i j = fderiv ℝ F.Fu w
      (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) k hkA hkB (Pi.single j 1)) i := by
  rw [jacSliceFu_def, LinearMap.toMatrix_apply]; simp

/-- Partial Jacobian `\partial_{y_{[k]}} (g \circ (F_x \circ \mathrm{proj}, F_u))(w)`. -/
noncomputable def jacSliceG {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)))
    (k : Fin m → ℤ) (hkA : ∀ j, -(R₁ j : ℤ) ≤ k j) (hkB : ∀ j, k j ≤ (R₂ j : ℤ)) :
    Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m))
    ((fderiv ℝ (fun w' ↦
        E.g (F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w')) (F.Fu w')) w).comp
      (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) k hkA hkB) :
      (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))

theorem jacSliceG_def {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)))
    (k : Fin m → ℤ) (hkA : ∀ j, -(R₁ j : ℤ) ≤ k j) (hkB : ∀ j, k j ≤ (R₂ j : ℤ)) :
    jacSliceG F w k hkA hkB = LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m))
      ((fderiv ℝ (fun w' ↦
          E.g (F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w')) (F.Fu w')) w).comp
        (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) k hkA hkB) :
        (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := by rfl

@[simp] theorem jacSliceG_apply {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)))
    (k : Fin m → ℤ) (hkA : ∀ j, -(R₁ j : ℤ) ≤ k j) (hkB : ∀ j, k j ≤ (R₂ j : ℤ)) (i j : Fin m) :
    jacSliceG F w k hkA hkB i j = fderiv ℝ (fun w' ↦
        E.g (F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w')) (F.Fu w')) w
      (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) k hkA hkB (Pi.single j 1)) i := by
  rw [jacSliceG_def, LinearMap.toMatrix_apply]; simp

theorem rank_jacSliceFx_eq_finrank_range {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1))
    (k : Fin m → ℤ) (hkA : ∀ j, -(R₁ j : ℤ) ≤ k j) (hkB : ∀ j, k j ≤ (R₂ j : ℤ) - 1) :
    (jacSliceFx F w k hkA hkB).rank = Module.finrank ℝ (LinearMap.range (((fderiv ℝ F.Fx w).comp
      (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) k hkA hkB)) :
        (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))) := rank_toMatrix_pi_basisFun _

theorem rank_jacSliceFu_eq_finrank_range {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)))
    (k : Fin m → ℤ) (hkA : ∀ j, -(R₁ j : ℤ) ≤ k j) (hkB : ∀ j, k j ≤ (R₂ j : ℤ)) :
    (jacSliceFu F w k hkA hkB).rank = Module.finrank ℝ (LinearMap.range (((fderiv ℝ F.Fu w).comp
      (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) k hkA hkB)) :
        (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))) := rank_toMatrix_pi_basisFun _

theorem rank_jacSliceG_eq_finrank_range {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)))
    (k : Fin m → ℤ) (hkA : ∀ j, -(R₁ j : ℤ) ≤ k j) (hkB : ∀ j, k j ≤ (R₂ j : ℤ)) :
    (jacSliceG F w k hkA hkB).rank = Module.finrank ℝ (LinearMap.range (((fderiv ℝ (fun w' ↦
        E.g (F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w')) (F.Fu w')) w).comp
      (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) k hkA hkB)) :
        (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))) := rank_toMatrix_pi_basisFun _

end ParameterizationJacobians

/-! ### 3. Local Trajectory Embedding and Shift-Jet Differential Identities -/

section LocalShiftIdentities

/-- Extends a finite-window shift-jet vector `w : ShiftJet m A B` to a bi-infinite trajectory
`ℤ → Fin m → ℝ` equal to `y₀` outside `[A j, B j]`. -/
noncomputable def extendJetToTraj {m : ℕ} {A B : Fin m → ℤ} (y₀ : Fin m → ℝ)
    (w : ShiftJet m A B) (t : ℤ) (j : Fin m) : ℝ :=
  if h : t ∈ Set.Icc (A j) (B j) then w ⟨j, t, h⟩ else y₀ j

theorem extendJetToTraj_def {m : ℕ} {A B : Fin m → ℤ} (y₀ : Fin m → ℝ)
    (w : ShiftJet m A B) :
    extendJetToTraj y₀ w =
      fun t j ↦ if h : t ∈ Set.Icc (A j) (B j) then w ⟨j, t, h⟩ else y₀ j := by rfl

@[simp] theorem extendJetToTraj_apply {m : ℕ} {A B : Fin m → ℤ} (y₀ : Fin m → ℝ)
    (w : ShiftJet m A B) (t : ℤ) (j : Fin m) :
    extendJetToTraj y₀ w t j =
      if h : t ∈ Set.Icc (A j) (B j) then w ⟨j, t, h⟩ else y₀ j := by rfl

theorem trajJet_extendJetToTraj_zero {m : ℕ} {A B : Fin m → ℤ} (y₀ : Fin m → ℝ)
    (w : ShiftJet m A B) : trajJet (extendJetToTraj y₀ w) A B 0 = w := by
  ext ⟨j, s, hs⟩; simp [hs]

theorem extendJetToTraj_eq_const {m : ℕ} {A B : Fin m → ℤ} (y₀ : Fin m → ℝ) :
    extendJetToTraj y₀ (trajJet (fun _ ↦ y₀) A B 0) = fun _ ↦ y₀ := by
  ext t j; simp only [extendJetToTraj_apply]; split_ifs <;> simp

theorem continuous_trajJet_extendJetToTraj {m : ℕ} {A B A' B' : Fin m → ℤ}
    (y₀ : Fin m → ℝ) (t : ℤ) :
    Continuous (fun w : ShiftJet m A B ↦ trajJet (extendJetToTraj y₀ w) A' B' t) := by
  refine continuous_pi fun idx ↦ ?_; simp only [trajJet_apply, extendJetToTraj_apply]
  split_ifs with h <;> [exact continuous_apply _; exact continuous_const]

/-- Around the equilibrium flat-output jet `y₀_fu`, there is an open neighborhood `W ⊆ F.flatNbhd`
such that extending any `w ∈ W` by `F.eqOutput` outside `[-R₁, R₂]` produces a bi-infinite
trajectory whose jets lie in `F.flatNbhd` at every integer time step `t`. -/
theorem FlatRepresentation.exists_flatNbhd_embed {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) :
    ∃ W : Set (ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ))),
      IsOpen W ∧ W ⊆ F.flatNbhd ∧
      trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0 ∈ W ∧
      ∀ w ∈ W, ∀ t : ℤ,
        trajJet (extendJetToTraj F.eqOutput w)
          (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) t ∈ F.flatNbhd := by
  classical
  let A : Fin m → ℤ := fun j ↦ -(R₁ j : ℤ); let B : Fin m → ℤ := fun j ↦ (R₂ j : ℤ)
  let y₀_fu : ShiftJet m A B := trajJet (fun _ ↦ F.eqOutput) A B 0
  have hy₀_mem : y₀_fu ∈ F.flatNbhd := by
    have h := F.eq_consistent.1
    simpa [y₀_fu, ← Dynamics.DiscreteTime.FlatRepresentation.eqOutput_def F] using h
  let M : ℤ := (Finset.univ.sup fun j : Fin m ↦ R₁ j + R₂ j : ℕ) + 2
  let S : Finset ℤ := Finset.Icc (-M) M
  let U_t : ℤ → Set (ShiftJet m A B) := fun t ↦
    (fun w : ShiftJet m A B ↦ trajJet (extendJetToTraj F.eqOutput w) A B t) ⁻¹' F.flatNbhd
  refine ⟨⋂ t ∈ S, U_t t, ?_, ?_, ?_, ?_⟩
  · exact isOpen_biInter_finset fun t _ ↦
      F.isOpen_flatNbhd.preimage (continuous_trajJet_extendJetToTraj F.eqOutput t)
  · intro w hw
    have h0S : (0 : ℤ) ∈ S := by rw [Finset.mem_Icc]; dsimp only [M]; omega
    simpa [U_t, trajJet_extendJetToTraj_zero] using Set.mem_iInter₂.mp hw 0 h0S
  · refine Set.mem_iInter₂.mpr fun t _ ↦ ?_
    change trajJet (extendJetToTraj F.eqOutput y₀_fu) A B t ∈ F.flatNbhd
    rw [extendJetToTraj_eq_const, trajJet_const_eq F.eqOutput A B t 0]; exact hy₀_mem
  · intro w hw t
    by_cases htS : t ∈ S
    · exact Set.mem_iInter₂.mp hw t htS
    · have hjet_eq : trajJet (extendJetToTraj F.eqOutput w) A B t = y₀_fu := by
        refine funext fun ⟨j, s, hs⟩ ↦ ?_
        have hle := Finset.le_sup (f := fun j' : Fin m ↦ R₁ j' + R₂ j') (Finset.mem_univ j)
        have hnot_mem : t + s ∉ Set.Icc (A j) (B j) := by
          rw [Finset.mem_Icc] at htS; rw [Set.mem_Icc]
          obtain ⟨hs1, hs2⟩ := hs; dsimp only [A, B, M] at hs1 hs2 htS ⊢; omega
        dsimp only [y₀_fu]
        rw [trajJet_apply, trajJet_apply, extendJetToTraj_apply,
          dite_eq_right_iff.mpr fun h ↦ absurd h hnot_mem]
      rw [hjet_eq]; exact hy₀_mem

/-- Projects a flat-output jet on `[-R₁, R₂]` onto the state-jet window `[-R₁, R₂ - 1]`. -/
noncomputable def shiftJetProjFxFromFu {m : ℕ} (R₁ R₂ : Fin m → ℕ) :
    ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) →L[ℝ]
      ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) :=
  shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega)

theorem shiftJetProjFxFromFu_def {m : ℕ} (R₁ R₂ : Fin m → ℕ) :
    shiftJetProjFxFromFu R₁ R₂ = shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) := by rfl

@[simp] theorem shiftJetProjFxFromFu_apply {m : ℕ} (R₁ R₂ : Fin m → ℕ)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)))
    (j : Fin m) (s : ℤ) (hs : s ∈ Set.Icc (-(R₁ j : ℤ)) ((R₂ j : ℤ) - 1)) :
    shiftJetProjFxFromFu R₁ R₂ w ⟨j, s, hs⟩ =
      w ⟨j, s, hs.1, le_trans hs.2 (by dsimp only; omega)⟩ := by
  rw [shiftJetProjFxFromFu_def, shiftJetProj_apply]

/-- Projects a flat-output jet on `[-R₁, R₂]` to `[-R₁, (R₂ - 1) + 1]` and applies forward shift. -/
noncomputable def shiftJetStepFromFu {m : ℕ} (R₁ R₂ : Fin m → ℕ) :
    ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) →L[ℝ]
      ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) :=
  (shiftJetStep (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1)).comp
    (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega))

theorem shiftJetStepFromFu_def {m : ℕ} (R₁ R₂ : Fin m → ℕ) :
    shiftJetStepFromFu R₁ R₂ =
      (shiftJetStep (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1)).comp
        (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega)) := by rfl

@[simp] theorem shiftJetStepFromFu_apply {m : ℕ} (R₁ R₂ : Fin m → ℕ)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)))
    (j : Fin m) (s : ℤ) (hs : s ∈ Set.Icc (-(R₁ j : ℤ)) ((R₂ j : ℤ) - 1)) :
    shiftJetStepFromFu R₁ R₂ w ⟨j, s, hs⟩ =
      w ⟨j, s + 1, ⟨by have := hs.1; dsimp only at this ⊢; omega,
        by have := hs.2; dsimp only at this ⊢; omega⟩⟩ := by
  rw [shiftJetStepFromFu_def, ContinuousLinearMap.comp_apply, shiftJetStep_apply,
    shiftJetProj_apply]

private theorem FlatRepresentation.embed_step_eq {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) {y : ℤ → Fin m → ℝ}
    (hy : ∀ t : ℤ, trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) t ∈ F.flatNbhd)
    (w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)))
    (hw0 : trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0 = w) :
    (F.Fx (shiftJetProjFxFromFu R₁ R₂ w), F.Fu w) ∈ E.domain ∧
    shiftJetProjFxFromFu R₁ R₂ w ∈ F.fxNbhd ∧ shiftJetStepFromFu R₁ R₂ w ∈ F.fxNbhd ∧
    F.Fx (shiftJetStepFromFu R₁ R₂ w) = E.f (F.Fx (shiftJetProjFxFromFu R₁ R₂ w)) (F.Fu w) := by
  obtain ⟨htraj, _, _⟩ := F.flat_to_traj_biinfinite y hy
  rw [Dynamics.DiscreteTime.isExtendedTrajectory_iff] at htraj
  obtain ⟨hdom0, hstep0, _⟩ := htraj 0
  have hfx0 : Dynamics.DiscreteTime.trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) 0 =
      shiftJetProjFxFromFu R₁ R₂ w := by
    rw [← hw0]; exact (shiftJetProj_trajJet y (fun _ ↦ le_rfl) (fun j ↦ by omega) 0).symm
  have hfx1 : Dynamics.DiscreteTime.trajJet y (fun j ↦ -(R₁ j : ℤ))
      (fun j ↦ (R₂ j : ℤ) - 1) (0 + 1) = shiftJetStepFromFu R₁ R₂ w := by
    have hst : Dynamics.DiscreteTime.trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1)
        (0 + 1) = shiftJetStep (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1)
          (Dynamics.DiscreteTime.trajJet y (fun j ↦ -(R₁ j : ℤ))
            (fun j ↦ ((R₂ j : ℤ) - 1) + 1) 0) :=
      (shiftJetStep_trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) 0).symm
    rw [hst, ← hw0]
    exact congrArg (shiftJetStep (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1))
      (shiftJetProj_trajJet y (fun _ ↦ le_rfl) (fun j ↦ by omega) 0).symm
  have hfu0 : Dynamics.DiscreteTime.trajJet y (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0 = w :=
    hw0
  have hfx1_mem : shiftJetStepFromFu R₁ R₂ w ∈ F.fxNbhd := by
    have hproj1 := (F.flatNbhd_compat (trajJet y _ _ 1) (hy 1)).1
    have hproj_eq : shiftJetProj (A := fun j ↦ -(R₁ j : ℤ)) (B := fun j ↦ (R₂ j : ℤ))
        (A' := fun j ↦ -(R₁ j : ℤ)) (B' := fun j ↦ (R₂ j : ℤ) - 1)
        (fun _ ↦ le_rfl) (fun j ↦ by omega) (trajJet y _ _ 1) = shiftJetStepFromFu R₁ R₂ w := by
      rw [shiftJetProj_trajJet]; exact hfx1
    rwa [hproj_eq] at hproj1
  refine ⟨?_, (F.flatNbhd_compat w (hw0 ▸ hy 0)).1, hfx1_mem, ?_⟩
  · rwa [hfx0, hfu0] at hdom0
  · rwa [hfx1, hfx0, hfu0] at hstep0

private theorem FlatRepresentation.exists_fderiv_step_eq {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) :
    ∃ W : Set (ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ))),
      IsOpen W ∧ W ⊆ F.flatNbhd ∧
      trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0 ∈ W ∧
      ∀ w ∈ W, (F.Fx (shiftJetProjFxFromFu R₁ R₂ w), F.Fu w) ∈ E.domain ∧
        (fderiv ℝ F.Fx (shiftJetStepFromFu R₁ R₂ w)).comp (shiftJetStepFromFu R₁ R₂) =
        (fderiv ℝ E.f.uncurry (F.Fx (shiftJetProjFxFromFu R₁ R₂ w), F.Fu w)).comp
          (((fderiv ℝ F.Fx (shiftJetProjFxFromFu R₁ R₂ w)).comp
            (shiftJetProjFxFromFu R₁ R₂)).prod (fderiv ℝ F.Fu w)) := by
  obtain ⟨W, hW_open, hW_sub, hy₀_W, hW_embed⟩ := F.exists_flatNbhd_embed
  refine ⟨W, hW_open, hW_sub, hy₀_W, fun w hw ↦ ?_⟩
  obtain ⟨hdom, hfx_mem, hnext_mem, _⟩ :=
    F.embed_step_eq (hW_embed w hw) w (trajJet_extendJetToTraj_zero F.eqOutput w)
  have hev : (fun w' ↦ E.f (F.Fx (shiftJetProjFxFromFu R₁ R₂ w')) (F.Fu w')) =ᶠ[𝓝 w]
      (fun w' ↦ F.Fx (shiftJetStepFromFu R₁ R₂ w')) := by
    filter_upwards [hW_open.mem_nhds hw] with w' hw'
    exact (F.embed_step_eq (hW_embed w' hw') w'
      (trajJet_extendJetToTraj_zero F.eqOutput w')).2.2.2.symm
  have hFx_next_diff : DifferentiableAt ℝ F.Fx (shiftJetStepFromFu R₁ R₂ w) :=
    (F.contDiffOn_Fx.contDiffAt (F.isOpen_fxNbhd.mem_nhds hnext_mem)).differentiableAt (by simp)
  have hFx_diff : DifferentiableAt ℝ F.Fx (shiftJetProjFxFromFu R₁ R₂ w) :=
    (F.contDiffOn_Fx.contDiffAt (F.isOpen_fxNbhd.mem_nhds hfx_mem)).differentiableAt (by simp)
  have hFu_diff : DifferentiableAt ℝ F.Fu w :=
    (F.contDiffOn_Fu.contDiffAt (F.isOpen_flatNbhd.mem_nhds (hW_sub hw))).differentiableAt (by simp)
  have hf_diff : DifferentiableAt ℝ E.f.uncurry (F.Fx (shiftJetProjFxFromFu R₁ R₂ w), F.Fu w) :=
    (E.contDiffOn_f.contDiffAt (E.isOpen_domain.mem_nhds hdom)).differentiableAt (by simp)
  have hLHS : HasFDerivAt (fun w' ↦ F.Fx (shiftJetStepFromFu R₁ R₂ w'))
      ((fderiv ℝ F.Fx (shiftJetStepFromFu R₁ R₂ w)).comp (shiftJetStepFromFu R₁ R₂)) w :=
    hFx_next_diff.hasFDerivAt.comp w (shiftJetStepFromFu R₁ R₂).hasFDerivAt
  have hRHS : HasFDerivAt (fun w' ↦ E.f (F.Fx (shiftJetProjFxFromFu R₁ R₂ w')) (F.Fu w'))
      ((fderiv ℝ E.f.uncurry (F.Fx (shiftJetProjFxFromFu R₁ R₂ w), F.Fu w)).comp
        (((fderiv ℝ F.Fx (shiftJetProjFxFromFu R₁ R₂ w)).comp
          (shiftJetProjFxFromFu R₁ R₂)).prod (fderiv ℝ F.Fu w))) w := by
    change HasFDerivAt (fun w' ↦ E.f.uncurry (F.Fx (shiftJetProjFxFromFu R₁ R₂ w'), F.Fu w')) _ w
    exact hf_diff.hasFDerivAt.comp w
      ((hFx_diff.hasFDerivAt.comp w (shiftJetProjFxFromFu R₁ R₂).hasFDerivAt).prodMk
        hFu_diff.hasFDerivAt)
  exact ⟨hdom, (hLHS.congr_of_eventuallyEq hev).unique hRHS⟩

end LocalShiftIdentities

/-! ### 4. Proposition 1 -/

section Proposition1

/-- **Proposition 1, differential chain-rule identity**:
`\partial_{y_{[R_2 - 1]}} F_x(w^+) = D_u f(x, u) \circ \partial_{y_{[R_2]}} F_u(w)`. -/
theorem fderiv_jacSliceFx_top_eq_comp_jacSliceFu_top {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) :
    ∃ W : Set (ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ))),
      IsOpen W ∧ W ⊆ F.flatNbhd ∧
      trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0 ∈ W ∧
      ∀ w ∈ W, let x := F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w); let u := F.Fu w
        (fderiv ℝ F.Fx (shiftJetStepFromFu R₁ R₂ w)).comp
          (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1)
            (fun j ↦ (R₂ j : ℤ) - 1) (fun j ↦ by have := F.one_le_shift_order j; omega)
            (fun _ ↦ le_rfl)) =
        (fderiv ℝ (fun u' ↦ E.f x u') u).comp ((fderiv ℝ F.Fu w).comp
          (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) (fun j ↦ (R₂ j : ℤ))
            (fun j ↦ by have := F.one_le_shift_order j; omega) (fun _ ↦ le_rfl))) := by
  have hR := F.one_le_shift_order; let A : Fin m → ℤ := fun j ↦ -(R₁ j : ℤ)
  let B_fx : Fin m → ℤ := fun j ↦ (R₂ j : ℤ) - 1; let B_fu : Fin m → ℤ := fun j ↦ (R₂ j : ℤ)
  have hABfx : ∀ j, A j ≤ B_fx j := fun j ↦ by have := hR j; dsimp only [A, B_fx]; omega
  have hABfu : ∀ j, A j ≤ B_fu j := fun j ↦ by have := hR j; dsimp only [A, B_fu]; omega
  have hABfx1 : ∀ j, A j ≤ B_fx j + 1 := fun j ↦ by have := hR j; dsimp only [A, B_fx]; omega
  let π_fx : ShiftJet m A B_fu →L[ℝ] ShiftJet m A B_fx :=
    shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [B_fx, B_fu]; omega)
  let π_step : ShiftJet m A B_fu →L[ℝ] ShiftJet m A (fun j ↦ B_fx j + 1) :=
    shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [B_fx, B_fu]; omega)
  obtain ⟨W, hW_open, hW_sub, hy₀_W, hstep⟩ := F.exists_fderiv_step_eq
  refine ⟨W, hW_open, hW_sub, hy₀_W, fun w hw ↦ ?_⟩; intro x u
  let w_next := shiftJetStep A B_fx (π_step w)
  let L_step : ShiftJet m A B_fu →L[ℝ] ShiftJet m A B_fx := (shiftJetStep A B_fx).comp π_step
  obtain ⟨hdom, hderiv_eq⟩ := hstep w hw
  have hf_diff : DifferentiableAt ℝ E.f.uncurry (x, u) :=
    (E.contDiffOn_f.contDiffAt (E.isOpen_domain.mem_nhds hdom)).differentiableAt (by simp)
  let inj_top := sliceInject A B_fu B_fu hABfu (fun _ ↦ le_rfl)
  have hcomp_inj := congrArg (fun M ↦ M.comp inj_top) hderiv_eq
  have hL_step_inj : L_step.comp inj_top = sliceInject A B_fx B_fx hABfx (fun _ ↦ le_rfl) := by
    have hπ_inj : π_step.comp inj_top =
        sliceInject A (fun j ↦ B_fx j + 1) (fun j ↦ B_fx j + 1) hABfx1 (fun _ ↦ le_rfl) := by
      ext v ⟨j, s, hs⟩; by_cases hEq : s = B_fx j + 1
      · simp [B_fx, B_fu, π_step, inj_top, sliceInject_apply, hEq]
      · have hNe : s ≠ B_fu j := by dsimp only [B_fx, B_fu] at hEq ⊢; omega
        simp [B_fx, B_fu, π_step, inj_top, sliceInject_apply, hNe]
    calc L_step.comp inj_top = (shiftJetStep A B_fx).comp (π_step.comp inj_top) :=
          ContinuousLinearMap.comp_assoc _ _ _
      _ = (shiftJetStep A B_fx).comp
            (sliceInject A (fun j ↦ B_fx j + 1) (fun j ↦ B_fx j + 1) hABfx1 (fun _ ↦ le_rfl)) := by
          rw [hπ_inj]
      _ = sliceInject A B_fx B_fx hABfx (fun _ ↦ le_rfl) :=
          shiftJetStep_comp_sliceInject_top A B_fx hABfx hABfx1
  have hπ_fx_inj : π_fx.comp inj_top = 0 :=
    shiftJetProj_comp_sliceInject_eq_zero _ _ _ _ fun j ↦ Or.inr (by dsimp only [B_fx, B_fu]; omega)
  have hfu_partial : HasFDerivAt (fun u' ↦ E.f x u')
      ((fderiv ℝ E.f.uncurry (x, u)).comp
        ((0 : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin m → ℝ)))) u := by
    change HasFDerivAt (fun u' ↦ E.f.uncurry (x, id u')) _ u
    exact hf_diff.hasFDerivAt.comp u ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id u))
  change (fderiv ℝ F.Fx w_next).comp (sliceInject A B_fx B_fx hABfx (fun _ ↦ le_rfl)) =
    (fderiv ℝ (fun u' ↦ E.f x u') u).comp
      ((fderiv ℝ F.Fu w).comp (sliceInject A B_fu B_fu hABfu (fun _ ↦ le_rfl)))
  ext v i; have h1i := congrFun (DFunLike.congr_fun hcomp_inj v) i
  have hLHS_v : ((fderiv ℝ F.Fx w_next).comp L_step).comp inj_top v i =
      (fderiv ℝ F.Fx w_next) (sliceInject A B_fx B_fx hABfx (fun _ ↦ le_rfl) v) i := by
    change (fderiv ℝ F.Fx w_next) ((L_step.comp inj_top) v) i = _; rw [hL_step_inj]
  have hRHS_v : (((fderiv ℝ E.f.uncurry (x, u)).comp
      (((fderiv ℝ F.Fx (π_fx w)).comp π_fx).prod (fderiv ℝ F.Fu w))).comp inj_top) v i =
      (fderiv ℝ (fun u' ↦ E.f x u') u) ((fderiv ℝ F.Fu w) (inj_top v)) i := by
    rw [hfu_partial.fderiv]
    have hz : ((fderiv ℝ F.Fx (π_fx w)).comp π_fx).comp inj_top v = 0 := by
      change (fderiv ℝ F.Fx (π_fx w)) ((π_fx.comp inj_top) v) = 0; rw [hπ_fx_inj]; simp
    change (fderiv ℝ E.f.uncurry (x, u))
      (((fderiv ℝ F.Fx (π_fx w)).comp π_fx).comp inj_top v, (fderiv ℝ F.Fu w) (inj_top v)) i = _
    rw [hz]; rfl
  exact hLHS_v.symm.trans (h1i.trans hRHS_v)

/-- **Proposition 1, neighborhood rank equality**:
`\partial_{y_{[R_2 - 1]}} F_x` and `\partial_{y_{[R_2]}} F_u` have equal rank near equilibrium. -/
theorem rank_jacSliceFx_top_eq_rank_jacSliceFu_top {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) :
    ∃ W : Set (ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ))),
      IsOpen W ∧ W ⊆ F.flatNbhd ∧
      trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0 ∈ W ∧
      ∀ w ∈ W,
        (jacSliceFx F (shiftJetStepFromFu R₁ R₂ w) (fun j ↦ (R₂ j : ℤ) - 1)
          (fun j ↦ by have := F.one_le_shift_order j; omega) (fun _ ↦ le_rfl)).rank =
        (jacSliceFu F w (fun j ↦ (R₂ j : ℤ))
          (fun j ↦ by have := F.one_le_shift_order j; omega) (fun _ ↦ le_rfl)).rank := by
  have hR := F.one_le_shift_order
  obtain ⟨W, hW_open, hW_sub, hy₀_W, hW_embed⟩ := F.exists_flatNbhd_embed
  obtain ⟨W', hW'_open, _, hy₀_W', hchain⟩ := fderiv_jacSliceFx_top_eq_comp_jacSliceFu_top F
  refine ⟨W ∩ W', hW_open.inter hW'_open, Set.inter_subset_left.trans hW_sub, ⟨hy₀_W, hy₀_W'⟩,
    fun w hw ↦ ?_⟩
  obtain ⟨hdom, _, _, _⟩ :=
    F.embed_step_eq (hW_embed w hw.1) w (trajJet_extendJetToTraj_zero F.eqOutput w)
  let x := F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w); let u := F.Fu w
  have hf_diff : DifferentiableAt ℝ E.f.uncurry (x, u) :=
    (E.contDiffOn_f.contDiffAt (E.isOpen_domain.mem_nhds hdom)).differentiableAt (by simp)
  have hfu_diff : DifferentiableAt ℝ (fun u' ↦ E.f x u') u :=
    hf_diff.comp u ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id u) |>.differentiableAt)
  have hfu_inj : Function.Injective (fderiv ℝ (fun u' ↦ E.f x u') u) :=
    (rank_jacU_eq_m_iff_injective hfu_diff).mp (E.rank_jacU x u hdom)
  rw [rank_jacSliceFx_eq_finrank_range, rank_jacSliceFu_eq_finrank_range]
  have hlin_eq : (((fderiv ℝ F.Fx (shiftJetStepFromFu R₁ R₂ w)).comp
        (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1)
          (fun j ↦ (R₂ j : ℤ) - 1) (fun j ↦ by have := hR j; omega) (fun _ ↦ le_rfl))) :
        (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      (fderiv ℝ (fun u' ↦ E.f x u') u : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
        (((fderiv ℝ F.Fu w).comp (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ))
          (fun j ↦ (R₂ j : ℤ)) (fun j ↦ by have := hR j; omega) (fun _ ↦ le_rfl))) :
          (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :=
            LinearMap.ext fun v ↦ DFunLike.congr_fun (hchain w hw.2) v
  rw [hlin_eq]; exact finrank_range_comp_of_injective _ hfu_inj

/-- **Proposition 1 at equilibrium**. -/
theorem rank_jacSliceFx_top_eq_rank_jacSliceFu_top_at_eq {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂) :
    (jacSliceFx F (trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) 0)
      (fun j ↦ (R₂ j : ℤ) - 1) (fun j ↦ by have := F.one_le_shift_order j; omega)
      (fun _ ↦ le_rfl)).rank =
    (jacSliceFu F (trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0)
      (fun j ↦ (R₂ j : ℤ)) (fun j ↦ by have := F.one_le_shift_order j; omega)
      (fun _ ↦ le_rfl)).rank := by
  obtain ⟨W, _, _, hy₀_W, hrank⟩ := rank_jacSliceFx_top_eq_rank_jacSliceFu_top F; have h :=
    hrank _ hy₀_W
  have hstep_eq : shiftJetStep (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1)
      (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega)
        (trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0)) =
      trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ) - 1) 0 := by
    rw [shiftJetProj_trajJet, shiftJetStep_trajJet, trajJet_const_eq F.eqOutput _ _ (0 + 1) 0]
  simp only [shiftJetStepFromFu, ContinuousLinearMap.comp_apply] at h; rwa [hstep_eq] at h

end Proposition1

/-! ### 5. Corollary 2 -/

section Corollary2

private theorem ker_jacSlice_le_of_step_zero {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    {w : ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ))} (hw_mem : w ∈ F.flatNbhd)
    (hdom : (F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w), F.Fu w) ∈ E.domain)
    (k : Fin m → ℤ) (hkA : ∀ j, -(R₁ j : ℤ) ≤ k j) (hkB : ∀ j, k j ≤ (R₂ j : ℤ))
    (hstep_zero :
      (fderiv ℝ E.f.uncurry
        (F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w), F.Fu w)).comp
        (((fderiv ℝ F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w)).comp
            ((shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega)).comp
              (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) k hkA hkB))).prod
          ((fderiv ℝ F.Fu w).comp
            (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) k hkA hkB))) = 0) :
    ∀ v : Fin m → ℝ,
      fderiv ℝ (fun w' ↦
          E.g (F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w')) (F.Fu w')) w
        (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) k hkA hkB v) = 0 →
      fderiv ℝ F.Fx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w)
        ((shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega))
          (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) k hkA hkB v)) = 0 ∧
      fderiv ℝ F.Fu w
        (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ (R₂ j : ℤ)) k hkA hkB v) = 0 := by
  let A : Fin m → ℤ := fun j ↦ -(R₁ j : ℤ); let B_fx : Fin m → ℤ := fun j ↦ (R₂ j : ℤ) - 1
  let B_fu : Fin m → ℤ := fun j ↦ (R₂ j : ℤ)
  let π_fx : ShiftJet m A B_fu →L[ℝ] ShiftJet m A B_fx :=
    shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [B_fx, B_fu]; omega)
  let x := F.Fx (π_fx w); let u := F.Fu w
  have hFx_diff : DifferentiableAt ℝ F.Fx (π_fx w) :=
    (F.contDiffOn_Fx.contDiffAt
      (F.isOpen_fxNbhd.mem_nhds (F.flatNbhd_compat w hw_mem).1)).differentiableAt (by simp)
  have hFu_diff : DifferentiableAt ℝ F.Fu w :=
    (F.contDiffOn_Fu.contDiffAt (F.isOpen_flatNbhd.mem_nhds hw_mem)).differentiableAt (by simp)
  have hf_diff : DifferentiableAt ℝ E.f.uncurry (x, u) :=
    (E.contDiffOn_f.contDiffAt (E.isOpen_domain.mem_nhds hdom)).differentiableAt (by simp)
  have hg_diff : DifferentiableAt ℝ E.g.uncurry (x, u) :=
    (E.contDiffOn_g.contDiffAt (E.isOpen_domain.mem_nhds hdom)).differentiableAt (by simp)
  have hg_chain : HasFDerivAt (fun w' : ShiftJet m A B_fu ↦ E.g (F.Fx (π_fx w')) (F.Fu w'))
      ((fderiv ℝ E.g.uncurry (x, u)).comp
        (((fderiv ℝ F.Fx (π_fx w)).comp π_fx).prod (fderiv ℝ F.Fu w))) w := by
    change HasFDerivAt (fun w' ↦ E.g.uncurry (F.Fx (π_fx w'), F.Fu w')) _ w
    exact hg_diff.hasFDerivAt.comp w
      ((hFx_diff.hasFDerivAt.comp w π_fx.hasFDerivAt).prodMk hFu_diff.hasFDerivAt)
  let H : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ)) :=
    fun p ↦ (E.f p.1 p.2, E.g p.1 p.2)
  let Ψ : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ)) :=
    fun q ↦ (E.ψx q.1 q.2, E.ψu q.1 q.2)
  have hH_diff : DifferentiableAt ℝ H (x, u) :=
    ((E.contDiffOn_f.prodMk E.contDiffOn_g).contDiffAt
      (E.isOpen_domain.mem_nhds hdom)).differentiableAt (by simp)
  have hΨ_diff : DifferentiableAt ℝ Ψ (E.f x u, E.g x u) :=
    ((E.contDiffOn_ψx.prodMk E.contDiffOn_ψu).contDiffAt
      (E.isOpen_codomain.mem_nhds (E.maps_into x u hdom))).differentiableAt (by simp)
  have hΨH : Ψ ∘ H =ᶠ[𝓝 (x, u)] id := by
    filter_upwards [E.isOpen_domain.mem_nhds hdom] with p hp
    exact Prod.ext (E.left_inv p.1 p.2 hp).1 (E.left_inv p.1 p.2 hp).2
  have hcomp_id : (fderiv ℝ Ψ (E.f x u, E.g x u)).comp (fderiv ℝ H (x, u)) =
      ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin m → ℝ)) := by
    have h1 : HasFDerivAt (Ψ ∘ H)
        ((fderiv ℝ Ψ (E.f x u, E.g x u)).comp (fderiv ℝ H (x, u))) (x, u) := by
      change HasFDerivAt (Ψ ∘ H) ((fderiv ℝ Ψ (H (x, u))).comp (fderiv ℝ H (x, u))) (x, u)
      exact hΨ_diff.hasFDerivAt.comp (x, u) hH_diff.hasFDerivAt
    exact h1.unique ((hasFDerivAt_id (x, u)).congr_of_eventuallyEq hΨH)
  have hH_fderiv : fderiv ℝ H (x, u) =
      (fderiv ℝ E.f.uncurry (x, u)).prod (fderiv ℝ E.g.uncurry (x, u)) :=
    (hf_diff.hasFDerivAt.prodMk hg_diff.hasFDerivAt).fderiv
  intro v hv
  let dx := fderiv ℝ F.Fx (π_fx w) (π_fx (sliceInject A B_fu k hkA hkB v))
  let du := fderiv ℝ F.Fu w (sliceInject A B_fu k hkA hkB v)
  have hfst : fderiv ℝ E.f.uncurry (x, u) (dx, du) = 0 := DFunLike.congr_fun hstep_zero v
  have hsnd : fderiv ℝ E.g.uncurry (x, u) (dx, du) = 0 := by rw [hg_chain.fderiv] at hv; exact hv
  have hH0 : fderiv ℝ H (x, u) (dx, du) = 0 := by rw [hH_fderiv]; exact Prod.ext hfst hsnd
  have hdxdu : (dx, du) = (0, 0) := by
    have h := DFunLike.congr_fun hcomp_id (dx, du)
    change fderiv ℝ Ψ (E.f x u, E.g x u) (fderiv ℝ H (x, u) (dx, du)) = (dx, du) at h
    rw [hH0, map_zero] at h; exact h.symm
  exact ⟨(Prod.ext_iff.mp hdxdu).1, (Prod.ext_iff.mp hdxdu).2⟩

/-- For any forward-flat representation (`Q₁ = 0, R₁ = 0`), the `y_{[0]}`-Jacobian
of `\zeta = g(F_x, F_u)` has rank at least that of `\partial_{y_{[0]}} F_x` throughout a
neighborhood of equilibrium. -/
theorem rank_jacSliceG_zero_ge_rank_jacSliceFx_zero {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₂ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ 0 Q₂ 0 R₂) :
    ∃ W : Set (ShiftJet m (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ))),
      IsOpen W ∧ W ⊆ F.flatNbhd ∧
      trajJet (fun _ ↦ F.eqOutput)
        (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0 ∈ W ∧
      ∀ w ∈ W,
        (jacSliceFx F (shiftJetProjFxFromFu 0 R₂ w) 0 (fun j ↦ by simp)
          (fun j ↦ by have := F.one_le_R2_of_forward j; simp; omega)).rank ≤
        (jacSliceG F w 0 (fun j ↦ by simp) (fun j ↦ by simp)).rank := by
  have hR₂ := F.one_le_R2_of_forward
  let A : Fin m → ℤ := fun j ↦ -((0 : Fin m → ℕ) j : ℤ)
  let B_fx : Fin m → ℤ := fun j ↦ (R₂ j : ℤ) - 1; let B_fu : Fin m → ℤ := fun j ↦ (R₂ j : ℤ)
  let π_fx : ShiftJet m A B_fu →L[ℝ] ShiftJet m A B_fx :=
    shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [B_fx, B_fu]; omega)
  obtain ⟨W, hW_open, hW_sub, hy₀_W, hstep⟩ := F.exists_fderiv_step_eq
  refine ⟨W, hW_open, hW_sub, hy₀_W, fun w hw ↦ ?_⟩
  let π_step : ShiftJet m A B_fu →L[ℝ] ShiftJet m A (fun j ↦ B_fx j + 1) :=
    shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [B_fx, B_fu]; omega)
  let w_next := shiftJetStep A B_fx (π_step w)
  let L_step : ShiftJet m A B_fu →L[ℝ] ShiftJet m A B_fx := (shiftJetStep A B_fx).comp π_step
  obtain ⟨hdom, hderiv_eq⟩ := hstep w hw
  let inj_zero := sliceInject A B_fu 0 (fun j ↦ by dsimp only [A]; simp)
    (fun j ↦ by have := hR₂ j; dsimp only [B_fu]; simp only [Pi.zero_apply]; omega)
  have hstep_zero : L_step.comp inj_zero = 0 := by
    ext v ⟨j, s, hs⟩; have hs1 : -((0 : Fin m → ℕ) j : ℤ) ≤ s := hs.1
    simp only [Pi.zero_apply, Nat.cast_zero, neg_zero] at hs1
    have hne : s + 1 ≠ (0 : Fin m → ℤ) j := by simp; omega
    dsimp only [L_step, ContinuousLinearMap.comp_apply]
    rw [shiftJetStep_apply A B_fx (π_step (inj_zero v)) j s hs,
      shiftJetProj_apply (A := A) (B := B_fu) (A' := A) (B' := fun j ↦ B_fx j + 1)
        (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [B_fx, B_fu]; omega) (inj_zero v) j (s + 1)
        ⟨by simp only [A, Pi.zero_apply, Nat.cast_zero, neg_zero]; omega,
          by have := hs.2; dsimp only [B_fx, B_fu] at this ⊢; omega⟩]
    exact sliceInject_apply_ne A B_fu 0 (fun j ↦ by dsimp only [A]; simp)
      (fun j ↦ by have := hR₂ j; dsimp only [B_fu]; simp only [Pi.zero_apply]; omega) v
      ⟨by simp only [A, Pi.zero_apply, Nat.cast_zero, neg_zero]; omega,
        by have := hs.2; dsimp only [B_fx, B_fu] at this ⊢; omega⟩ hne
  have hcomp_zero : (fderiv ℝ E.f.uncurry (F.Fx (π_fx w), F.Fu w)).comp
      (((fderiv ℝ F.Fx (π_fx w)).comp (π_fx.comp inj_zero)).prod
        ((fderiv ℝ F.Fu w).comp inj_zero)) = 0 := by
    have h := congrArg (fun M ↦ M.comp inj_zero) hderiv_eq
    have hL0 : ((fderiv ℝ F.Fx w_next).comp L_step).comp inj_zero = 0 := by
      rw [ContinuousLinearMap.comp_assoc, hstep_zero, ContinuousLinearMap.comp_zero]
    change ((fderiv ℝ F.Fx w_next).comp L_step).comp inj_zero = _ at h; rw [hL0] at h; exact h.symm
  have hker_step := ker_jacSlice_le_of_step_zero F (hW_sub hw) hdom 0
    (fun j ↦ by simp) (fun j ↦ by simp) hcomp_zero
  have hπ_inj_eq : π_fx.comp inj_zero = sliceInject A B_fx 0 (fun j ↦ by dsimp only [A]; simp)
      (fun j ↦ by have := hR₂ j; dsimp only [B_fx]; simp only [Pi.zero_apply]; omega) := by
    ext v ⟨j, s, hs⟩; simp [π_fx, inj_zero, sliceInject_apply]
  rw [rank_jacSliceFx_eq_finrank_range, rank_jacSliceG_eq_finrank_range]
  refine finrank_range_le_of_ker_le _ _ fun v hv ↦ ?_; rw [LinearMap.mem_ker] at hv ⊢
  have hvx := (hker_step v hv).1
  change (fderiv ℝ F.Fx (π_fx w)) ((π_fx.comp inj_zero) v) = 0 at hvx; rwa [hπ_inj_eq] at hvx

private theorem differentiableAt_proj_flatOutput {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ Q₂ R₁ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ Q₂ R₁ R₂)
    {ζ_jet : ShiftJet m (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1)}
    (hζ : ζ_jet ∈ jetCylinder F.extNbhd)
    {x : Fin n → ℝ} (hx : x ∈ F.stateNbhd) {u : Fin m → ℝ} (hu : u ∈ F.inputNbhd)
    {u_jet : ShiftJet m (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ))}
    (hu_jet : u_jet ∈ jetCylinder F.inputNbhd) :
    DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ F.φ ζ_jet p.1 p.2 u_jet) (x, u) := by
  have hopen : IsOpen
      ((jetCylinder (A := fun j ↦ -(Q₁ j : ℤ)) (B := fun _ ↦ -1) F.extNbhd) ×ˢ
        (F.stateNbhd ×ˢ F.inputNbhd) ×ˢ
        (jetCylinder (A := fun _ ↦ 1) (B := fun j ↦ (Q₂ j : ℤ)) F.inputNbhd)) :=
    (isOpen_jetCylinder F.isOpen_extNbhd).prod
      ((F.isOpen_stateNbhd.prod F.isOpen_inputNbhd).prod (isOpen_jetCylinder F.isOpen_inputNbhd))
  have hmem : (ζ_jet, (x, u), u_jet) ∈
      (jetCylinder (A := fun j ↦ -(Q₁ j : ℤ)) (B := fun _ ↦ -1) F.extNbhd) ×ˢ
        (F.stateNbhd ×ˢ F.inputNbhd) ×ˢ
        (jetCylinder (A := fun _ ↦ 1) (B := fun j ↦ (Q₂ j : ℤ)) F.inputNbhd) :=
    ⟨hζ, ⟨hx, hu⟩, by simpa using hu_jet⟩
  have hφ_at := (F.contDiffOn_φ.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  exact hφ_at.comp (x, u) (((hasFDerivAt_const (𝕜 := ℝ) ζ_jet (x, u)).prodMk
    ((hasFDerivAt_id (x, u)).prodMk (hasFDerivAt_const (𝕜 := ℝ) u_jet (x, u)))).differentiableAt)

private theorem hasFDerivAt_comp_add_sliceInject {m : ℕ} {A B k : Fin m → ℤ}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : ShiftJet m A B → E'} {w : ShiftJet m A B} (hf : DifferentiableAt ℝ f w)
    (hkA : ∀ j, A j ≤ k j) (hkB : ∀ j, k j ≤ B j) :
    HasFDerivAt (fun h : Fin m → ℝ ↦ f (w + sliceInject A B k hkA hkB h))
      ((fderiv ℝ f w).comp (sliceInject A B k hkA hkB)) 0 := by
  have h1 : HasFDerivAt (fun h ↦ w +
    sliceInject A B k hkA hkB h) (sliceInject A B k hkA hkB) 0 := by
    simpa using (sliceInject A B k hkA hkB).hasFDerivAt.const_add w
  have h0 : HasFDerivAt f (fderiv ℝ f w) (w + sliceInject A B k hkA hkB 0) := by
    simpa using hf.hasFDerivAt
  exact h0.comp 0 h1

private theorem eq_zero_of_fderiv_prod_zero_fst {n m : ℕ} {E : ExtendedPlant n m}
    {x : Fin n → ℝ} {u : Fin m → ℝ} (hdom : (x, u) ∈ E.domain) {du : Fin m → ℝ}
    (h0 : fderiv ℝ E.f.uncurry (x, u) (0, du) = 0) : du = 0 := by
  have hf : DifferentiableAt ℝ E.f.uncurry (x, u) :=
    (E.contDiffOn_f.contDiffAt (E.isOpen_domain.mem_nhds hdom)).differentiableAt (by simp)
  have hfu_diff : DifferentiableAt ℝ (fun u' ↦ E.f x u') u :=
    hf.comp u ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id u) |>.differentiableAt)
  have hfu_inj : Function.Injective (fderiv ℝ (fun u' ↦ E.f x u') u) :=
    (rank_jacU_eq_m_iff_injective hfu_diff).mp (E.rank_jacU x u hdom)
  have hp : HasFDerivAt (fun u' ↦ E.f x u') ((fderiv ℝ E.f.uncurry (x, u)).comp
      ((0 : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin m → ℝ)))) u := by
    change HasFDerivAt (fun u' ↦ E.f.uncurry (x, id u')) _ u
    exact hf.hasFDerivAt.comp u ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id u))
  exact hfu_inj (by
    rw [hp.fderiv, ContinuousLinearMap.comp_apply]; exact h0.trans (map_zero _).symm)

private theorem trajJet_extendJetToTraj_add_sliceInject_zero {m : ℕ} {A B A' B' : Fin m → ℤ}
    (y₀ : Fin m → ℝ) (w : ShiftJet m A B)
    (h0A : ∀ j, A j ≤ 0) (h0B : ∀ j, 0 ≤ B j) (h : Fin m → ℝ)
    {t : ℤ} (hne : ∀ j s, s ∈ Set.Icc (A' j) (B' j) → t + s ≠ 0) :
    trajJet (extendJetToTraj y₀ (w + sliceInject A B 0 h0A h0B h)) A' B' t =
      trajJet (extendJetToTraj y₀ w) A' B' t := by
  ext ⟨j, s, hs⟩; simp only [trajJet_apply, extendJetToTraj]; split_ifs with hcond
  · simp only [Pi.add_apply]; rw [sliceInject_apply_ne _ _ _ _ _ _ hcond (hne j s hs), add_zero]
  · rfl

private theorem extendJetToTraj_add_sliceInject_zero_apply_zero {m : ℕ} {A B : Fin m → ℤ}
    (y₀ : Fin m → ℝ) (w : ShiftJet m A B) (h0A : ∀ j, A j ≤ 0) (h0B : ∀ j, 0 ≤ B j)
    (h : Fin m → ℝ) :
    extendJetToTraj y₀ (w + sliceInject A B 0 h0A h0B h) 0 =
      (fun j ↦ w ⟨j, 0, h0A j, h0B j⟩) + h := by
  ext j; dsimp only [extendJetToTraj]; split_ifs with hcond
  · simp [sliceInject_apply]
  · exact absurd ⟨h0A j, h0B j⟩ hcond

/-- **Corollary 2(i), full-rank identity at `y_{[0]}`**:
For any forward-flat representation (`Q₁ = 0, R₁ = 0`), both `\partial_{y_{[0]}} F_x` and
`\partial_{y_{[0]}} g(F_x, F_u)` have full rank `m` throughout an open neighborhood of the
equilibrium flat-output jet. -/
theorem cor_flatness_rank_forward_eq_m {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₂ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ 0 Q₂ 0 R₂) :
    ∃ W : Set (ShiftJet m (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ))),
      IsOpen W ∧ W ⊆ F.flatNbhd ∧
      trajJet (fun _ ↦ F.eqOutput)
        (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0 ∈ W ∧
      ∀ w ∈ W,
        (jacSliceFx F (shiftJetProjFxFromFu 0 R₂ w) 0 (fun j ↦ by simp)
          (fun j ↦ by have := F.one_le_R2_of_forward j; simp; omega)).rank = m ∧
        (jacSliceG F w 0 (fun j ↦ by simp) (fun j ↦ by simp)).rank = m := by
  have hR₂ := F.one_le_R2_of_forward
  let A : Fin m → ℤ := fun j ↦ -((0 : Fin m → ℕ) j : ℤ)
  let B_fx : Fin m → ℤ := fun j ↦ (R₂ j : ℤ) - 1; let B_fu : Fin m → ℤ := fun j ↦ (R₂ j : ℤ)
  let π_fx : ShiftJet m A B_fu →L[ℝ] ShiftJet m A B_fx :=
    shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [B_fx, B_fu]; omega)
  obtain ⟨W₁, hW₁_open, hW₁_sub, hy₀_W₁, hW₁_embed⟩ := F.exists_flatNbhd_embed
  obtain ⟨W₂, hW₂_open, _, hy₀_W₂, hG_ge⟩ := rank_jacSliceG_zero_ge_rank_jacSliceFx_zero F
  refine ⟨W₁ ∩ W₂, hW₁_open.inter hW₂_open, Set.inter_subset_left.trans hW₁_sub,
    ⟨hy₀_W₁, hy₀_W₂⟩, fun w hw ↦ ?_⟩
  have h0A : ∀ j, A j ≤ 0 := fun j ↦ by dsimp only [A]; simp
  have h0Bfx : ∀ j, 0 ≤ B_fx j := fun j ↦ by have := hR₂ j; dsimp only [B_fx]; omega
  have h0Bfu : ∀ j, 0 ≤ B_fu j := fun j ↦ by have := hR₂ j; dsimp only [B_fu]; omega
  let inj_fx := sliceInject A B_fx 0 h0A h0Bfx; let inj_fu := sliceInject A B_fu 0 h0A h0Bfu
  have hfx_mem : π_fx w ∈ F.fxNbhd := (F.flatNbhd_compat w (hW₁_sub hw.1)).1
  have hfu_mem : F.Fu w ∈ F.inputNbhd := (F.flatNbhd_compat w (hW₁_sub hw.1)).2
  have htraj0 := F.flat_to_traj_biinfinite (extendJetToTraj F.eqOutput w) (hW₁_embed w hw.1)
  have hFx_diff : DifferentiableAt ℝ F.Fx (π_fx w) :=
    (F.contDiffOn_Fx.contDiffAt (F.isOpen_fxNbhd.mem_nhds hfx_mem)).differentiableAt (by simp)
  have hFu_diff : DifferentiableAt ℝ F.Fu w :=
    (F.contDiffOn_Fu.contDiffAt
      (F.isOpen_flatNbhd.mem_nhds (hW₁_sub hw.1))).differentiableAt (by simp)
  have hy_fu0 : ∀ h, trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fu 0 = w + inj_fu h :=
    fun h ↦ trajJet_extendJetToTraj_zero F.eqOutput (w + inj_fu h)
  have hy_fx0 :
      ∀ h, trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fx 0 = π_fx w + inj_fx h :=
    fun h ↦ by
      rw [← shiftJetProj_trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) (A := A) (B := B_fu)
          (A' := A) (B' := B_fx) (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [B_fx, B_fu]; omega) 0,
        hy_fu0 h]
      ext ⟨j, s, hs⟩; simp [π_fx, inj_fu, inj_fx, sliceInject_apply]
  have hdom : (F.Fx (π_fx w), F.Fu w) ∈ E.domain := by
    have h0 := (Dynamics.DiscreteTime.isExtendedTrajectory_iff _ _ _ _).mp htraj0.1 0
    have hfx0 : trajJet (extendJetToTraj F.eqOutput w) A B_fx 0 = π_fx w := by simpa using hy_fx0 0
    have hfu0 := trajJet_extendJetToTraj_zero F.eqOutput w
    have h0' : (F.Fx (trajJet (extendJetToTraj F.eqOutput w) A B_fx 0),
        F.Fu (trajJet (extendJetToTraj F.eqOutput w) A B_fu 0)) ∈ E.domain := h0.1
    rw [hfx0, hfu0] at h0'; exact h0'
  have hf_diff : DifferentiableAt ℝ E.f.uncurry (F.Fx (π_fx w), F.Fu w) :=
    (E.contDiffOn_f.contDiffAt (E.isOpen_domain.mem_nhds hdom)).differentiableAt (by simp)
  have hnhds_0 : ∀ᶠ h : Fin m → ℝ in 𝓝 0, w + inj_fu h ∈ W₁ :=
    (hW₁_open.preimage (continuous_const.add inj_fu.continuous)).mem_nhds (by simpa using hw.1)
  have hFx_pert := hasFDerivAt_comp_add_sliceInject hFx_diff h0A h0Bfx
  have hFu_pert := hasFDerivAt_comp_add_sliceInject hFu_diff h0A h0Bfu
  have hev_step :
      (fun h : Fin m → ℝ ↦ E.f (F.Fx (π_fx w + inj_fx h)) (F.Fu (w + inj_fu h))) =ᶠ[𝓝 0]
      fun _ ↦ F.Fx (trajJet (extendJetToTraj F.eqOutput w) A B_fx (0 + 1)) := by
    filter_upwards [hnhds_0] with h hh
    have htraj := (Dynamics.DiscreteTime.isExtendedTrajectory_iff _ _ _ _).mp
      (F.flat_to_traj_biinfinite (extendJetToTraj F.eqOutput (w + inj_fu h))
        (hW₁_embed (w + inj_fu h) hh)).1 0
    have hfx1 := trajJet_extendJetToTraj_add_sliceInject_zero (A' := A) (B' := B_fx)
      F.eqOutput w h0A h0Bfu h (t := 0 + 1) fun j s hs ↦ by
        have := hs.1; dsimp only [A] at this
        simp only [Pi.zero_apply, Nat.cast_zero, neg_zero] at this; omega
    have hstep : F.Fx (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fx (0 + 1)) =
        E.f (F.Fx (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fx 0))
          (F.Fu (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fu 0)) := htraj.2.1
    rw [hy_fx0 h, hy_fu0 h, hfx1] at hstep; exact hstep.symm
  have hstep_deriv :
      (fderiv ℝ E.f.uncurry (F.Fx (π_fx w), F.Fu w)).comp
        (((fderiv ℝ F.Fx (π_fx w)).comp inj_fx).prod ((fderiv ℝ F.Fu w).comp inj_fu)) = 0 := by
    have hf0 : HasFDerivAt E.f.uncurry (fderiv ℝ E.f.uncurry (F.Fx (π_fx w), F.Fu w))
        (F.Fx (π_fx w + inj_fx 0), F.Fu (w + inj_fu 0)) := by simpa using hf_diff.hasFDerivAt
    exact ((hf0.comp 0 (hFx_pert.prodMk hFu_pert)).congr_of_eventuallyEq
      hev_step.symm).unique (hasFDerivAt_const _ 0)
  let ζ₀_f := trajJet (fun _ ↦ E.g x₀ u₀) (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1) 0
  let u_tail := trajJet (fun t ↦ F.Fu (trajJet (extendJetToTraj F.eqOutput w) A B_fu t))
    (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) 0
  let ψ : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ) := fun p ↦ F.φ ζ₀_f p.1 p.2 u_tail
  have hψ_diff : DifferentiableAt ℝ ψ (F.Fx (π_fx w), F.Fu w) :=
    differentiableAt_proj_flatOutput F (trajJet_mem_jetCylinder (fun _ ↦ F.g_mem_extNbhd) 0)
      (F.Fx_mem_stateNbhd _ hfx_mem) hfu_mem
      (trajJet_mem_jetCylinder (fun t ↦ (htraj0.2.1 t).2.1) 0)
  have hev_out :
      (fun h : Fin m → ℝ ↦ ψ (F.Fx (π_fx w + inj_fx h), F.Fu (w + inj_fu h))) =ᶠ[𝓝 0]
      (fun h : Fin m → ℝ ↦ (fun j ↦ w ⟨j, 0, h0A j, h0Bfu j⟩) + h) := by
    filter_upwards [hnhds_0] with h hh
    have hinv : F.φ (trajJet (fun t ↦ E.g
        (F.Fx (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fx t))
        (F.Fu (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fu t)))
        (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1) 0)
        (F.Fx (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fx 0))
        (F.Fu (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fu 0))
        (trajJet (fun t ↦ F.Fu (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fu t))
          (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) 0) =
        extendJetToTraj F.eqOutput (w + inj_fu h) 0 :=
      F.flat_to_output 0 (extendJetToTraj F.eqOutput (w + inj_fu h))
        (fun s _ _ ↦ hW₁_embed (w + inj_fu h) hh s)
    have hζ_eq :
        trajJet (fun t ↦ E.g (F.Fx (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fx t))
            (F.Fu (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fu t)))
          (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun _ ↦ -1) 0 = ζ₀_f := by
      ext ⟨j, s, hs⟩; have hs1 := hs.1; have hs2 : s ≤ -1 := hs.2
      simp only [Pi.zero_apply, Nat.cast_zero, neg_zero] at hs1; omega
    have hu_tail_eq :
        trajJet (fun t ↦ F.Fu (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fu t))
          (fun _ ↦ 1) (fun j ↦ (Q₂ j : ℤ)) 0 = u_tail := by
      ext ⟨j, s, hs⟩; simp only [trajJet_apply, u_tail]
      rw [trajJet_extendJetToTraj_add_sliceInject_zero (A' := A) (B' := B_fu) F.eqOutput w
        h0A h0Bfu h (t := 0 + s) fun j' s' hs' ↦ by
          have h1 : (1 : ℤ) ≤ s := hs.1; have h2 := hs'.1; dsimp only [A] at h2
          simp only [Pi.zero_apply, Nat.cast_zero, neg_zero] at h2; omega]
    have hy0 := extendJetToTraj_add_sliceInject_zero_apply_zero F.eqOutput w h0A h0Bfu h
    rw [hζ_eq, hy_fx0 h, hy_fu0 h, hu_tail_eq, hy0] at hinv; exact hinv
  have hcomp_id :
      (fderiv ℝ ψ (F.Fx (π_fx w), F.Fu w)).comp
        (((fderiv ℝ F.Fx (π_fx w)).comp inj_fx).prod ((fderiv ℝ F.Fu w).comp inj_fu)) =
      ContinuousLinearMap.id ℝ (Fin m → ℝ) := by
    have hψ0 : HasFDerivAt ψ (fderiv ℝ ψ (F.Fx (π_fx w), F.Fu w))
        (F.Fx (π_fx w + inj_fx 0), F.Fu (w + inj_fu 0)) := by simpa using hψ_diff.hasFDerivAt
    exact ((hψ0.comp 0 (hFx_pert.prodMk hFu_pert)).congr_of_eventuallyEq
      hev_out.symm).unique ((hasFDerivAt_id (0 : Fin m → ℝ)).const_add _)
  have hinj : Function.Injective
      (((fderiv ℝ F.Fx (π_fx w)).comp inj_fx) : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
    intro v₁ v₂ hv; suffices hsub : v₁ - v₂ = 0 from sub_eq_zero.mp hsub
    let v := v₁ - v₂
    have hvx : (fderiv ℝ F.Fx (π_fx w)) (inj_fx v) = 0 := by
      change ((fderiv ℝ F.Fx (π_fx w)).comp inj_fx) (v₁ - v₂) =
        0; rw [map_sub]; exact sub_eq_zero.mpr hv
    have h0 := DFunLike.congr_fun hstep_deriv v
    change (fderiv ℝ E.f.uncurry (F.Fx (π_fx w), F.Fu w))
      ((fderiv ℝ F.Fx (π_fx w)) (inj_fx v), (fderiv ℝ F.Fu w) (inj_fu v)) = 0 at h0
    rw [hvx] at h0; have hvu := eq_zero_of_fderiv_prod_zero_fst hdom h0
    have hid := DFunLike.congr_fun hcomp_id v
    change (fderiv ℝ ψ (F.Fx (π_fx w), F.Fu w))
      ((fderiv ℝ F.Fx (π_fx w)) (inj_fx v), (fderiv ℝ F.Fu w) (inj_fu v)) = v at hid
    have hz : ((0 : Fin n → ℝ), (0 : Fin m → ℝ)) = 0 := rfl; rw [hvx, hvu, hz, map_zero] at hid
    exact hid.symm
  have hrankFx : (jacSliceFx F (π_fx w) 0 (fun j ↦ by simp) h0Bfx).rank = m :=
    (rank_toMatrix_pi_basisFun_eq_iff_injective _).mpr hinj
  have hrankG_le : (jacSliceG F w 0 (fun j ↦ by simp) (fun j ↦ by simp)).rank ≤ m := by
    simpa using (jacSliceG F w 0 (fun j ↦ by simp) (fun j ↦ by simp)).rank_le_height
  have hrankG_ge := hG_ge w hw.2
  dsimp only [shiftJetProjFxFromFu] at hrankG_ge ⊢; rw [hrankFx] at hrankG_ge; exact ⟨hrankFx,
    by omega⟩

/-- **Corollary 2(i) at equilibrium**:
`\mathrm{rank}(\partial_{y_{[0]}} F_x) = \mathrm{rank}(\partial_{y_{[0]}} g(F_x, F_u)) = m`. -/
theorem cor_flatness_rank_forward_eq_m_at_eq {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₂ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ 0 Q₂ 0 R₂) :
    (jacSliceFx F (trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -((0 : Fin m → ℕ) j : ℤ))
      (fun j ↦ (R₂ j : ℤ) - 1) 0) 0 (fun j ↦ by simp)
      (fun j ↦ by have := F.one_le_R2_of_forward j; simp; omega)).rank = m ∧
    (jacSliceG F (trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -((0 : Fin m → ℕ) j : ℤ))
      (fun j ↦ (R₂ j : ℤ)) 0) 0 (fun j ↦ by simp) (fun j ↦ by simp)).rank = m := by
  obtain ⟨W, _, _, hy₀_W, hrank⟩ := cor_flatness_rank_forward_eq_m F; have h := hrank _ hy₀_W
  have hproj : shiftJetProj (A := fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (B := fun j ↦ (R₂ j : ℤ))
      (A' := fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (B' := fun j ↦ (R₂ j : ℤ) - 1)
      (fun _ ↦ le_rfl) (fun j ↦ by omega) (trajJet (fun _ ↦ F.eqOutput)
        (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0) =
      trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -((0 : Fin m → ℕ) j : ℤ))
        (fun j ↦ (R₂ j : ℤ) - 1) 0 := shiftJetProj_trajJet _ _ _ 0
  dsimp only [shiftJetProjFxFromFu] at h; rwa [hproj] at h

/-- **Corollary 2(i), sharp `< m` condition at `y_{[R_2]}`**. -/
theorem cor_flatness_rank_forward_lt_m {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₂ R₂ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ 0 Q₂ 0 R₂) :
    ∃ W : Set (ShiftJet m (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ))),
      IsOpen W ∧ W ⊆ F.flatNbhd ∧ trajJet (fun _ ↦ F.eqOutput)
        (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ)) 0 ∈ W ∧
      ∀ w ∈ W, (jacSliceFx F (shiftJetStepFromFu 0 R₂ w) (fun j ↦ (R₂ j : ℤ) - 1)
          (fun j ↦ by have := F.one_le_R2_of_forward j; simp; omega) (fun _ ↦ le_rfl)).rank =
        (jacSliceFu F w (fun j ↦ (R₂ j : ℤ)) (fun j ↦ by simp) (fun _ ↦ le_rfl)).rank ∧
        ((jacSliceFu F w (fun j ↦ (R₂ j : ℤ)) (fun j ↦ by simp) (fun _ ↦ le_rfl)).rank < m ↔
          ¬ Function.Injective ((fderiv ℝ F.Fu w).comp
            (sliceInject (fun j ↦ -((0 : Fin m → ℕ) j : ℤ)) (fun j ↦ (R₂ j : ℤ))
              (fun j ↦ (R₂ j : ℤ)) (fun j ↦ by simp) (fun _ ↦ le_rfl)))) := by
  obtain ⟨W, hW_open, hW_sub, hy₀_W, hrank⟩ := rank_jacSliceFx_top_eq_rank_jacSliceFu_top F
  exact ⟨W, hW_open, hW_sub, hy₀_W,
    fun w hw ↦ ⟨hrank w hw, rank_toMatrix_pi_basisFun_lt_iff_not_injective _⟩⟩

/-- **Corollary 2(ii), exact rank equality and sharp `< m`
condition at `y_{[-R_1]}`**. -/
theorem rank_jacSliceFx_bottom_eq_rank_jacSliceG_bottom {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ R₁ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ 0 R₁ 0) :
    ∃ W : Set (ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ ((0 : Fin m → ℕ) j : ℤ))),
      IsOpen W ∧ W ⊆ F.flatNbhd ∧ trajJet (fun _ ↦ F.eqOutput)
        (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ ((0 : Fin m → ℕ) j : ℤ)) 0 ∈ W ∧
      ∀ w ∈ W,
        (jacSliceFx F (shiftJetProjFxFromFu R₁ 0 w) (fun j ↦ -(R₁ j : ℤ)) (fun _ ↦ le_rfl)
          (fun j ↦ by simp; have := F.one_le_R1_of_backward j; omega)).rank =
        (jacSliceG F w (fun j ↦ -(R₁ j : ℤ)) (fun _ ↦ le_rfl) (fun j ↦ by simp)).rank ∧
        ((jacSliceFx F (shiftJetProjFxFromFu R₁ 0 w) (fun j ↦ -(R₁ j : ℤ)) (fun _ ↦ le_rfl)
          (fun j ↦ by simp; have := F.one_le_R1_of_backward j; omega)).rank < m ↔
          ¬ Function.Injective ((fderiv ℝ F.Fx (shiftJetProjFxFromFu R₁ 0 w)).comp
            (sliceInject (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ ((0 : Fin m → ℕ) j : ℤ) - 1)
              (fun j ↦ -(R₁ j : ℤ)) (fun _ ↦ le_rfl)
              (fun j ↦ by simp; have := F.one_le_R1_of_backward j; omega)))) := by
  have hR₁ := F.one_le_R1_of_backward; let A : Fin m → ℤ := fun j ↦ -(R₁ j : ℤ)
  let B_fx : Fin m → ℤ := fun j ↦ ((0 : Fin m → ℕ) j : ℤ) - 1
  let B_fu : Fin m → ℤ := fun j ↦ ((0 : Fin m → ℕ) j : ℤ)
  let π_fx : ShiftJet m A B_fu →L[ℝ] ShiftJet m A B_fx :=
    shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [B_fx, B_fu]; omega)
  obtain ⟨W, hW_open, hW_sub, hy₀_W, hstep⟩ := F.exists_fderiv_step_eq
  refine ⟨W, hW_open, hW_sub, hy₀_W, fun w hw ↦ ?_⟩
  let π_step : ShiftJet m A B_fu →L[ℝ] ShiftJet m A (fun j ↦ B_fx j + 1) :=
    shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [B_fx, B_fu]; omega)
  let w_next := shiftJetStep A B_fx (π_step w); let x := F.Fx (π_fx w); let u := F.Fu w
  let L_step : ShiftJet m A B_fu →L[ℝ] ShiftJet m A B_fx := (shiftJetStep A B_fx).comp π_step
  obtain ⟨hdom, hderiv_eq⟩ := hstep w hw
  let inj_bot := sliceInject A B_fu A (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [A, B_fu]; simp)
  have hstep_zero : L_step.comp inj_bot = 0 := by
    ext v ⟨j, s, hs⟩; have hs1 : -(R₁ j : ℤ) ≤ s := hs.1
    have hne : s + 1 ≠ -(R₁ j : ℤ) := by omega
    dsimp only [L_step, ContinuousLinearMap.comp_apply]
    rw [shiftJetStep_apply A B_fx (π_step (inj_bot v)) j s hs,
      shiftJetProj_apply (A := A) (B := B_fu) (A' := A) (B' := fun j ↦ B_fx j + 1)
        (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [B_fx, B_fu]; omega) (inj_bot v) j (s + 1)
        ⟨le_trans hs1 (by omega), by have := hs.2; dsimp only [B_fx, B_fu] at this ⊢; omega⟩]
    exact sliceInject_apply_ne A B_fu A (fun _ ↦ le_rfl)
      (fun j ↦ by dsimp only [A, B_fu]; simp) v
      ⟨le_trans hs1 (by omega), by have := hs.2; dsimp only [B_fx, B_fu] at this ⊢; omega⟩ hne
  have hcomp_zero : (fderiv ℝ E.f.uncurry (x, u)).comp
      (((fderiv ℝ F.Fx (π_fx w)).comp (π_fx.comp inj_bot)).prod
        ((fderiv ℝ F.Fu w).comp inj_bot)) = 0 := by
    have h := congrArg (fun M ↦ M.comp inj_bot) hderiv_eq
    have hL0 : ((fderiv ℝ F.Fx w_next).comp L_step).comp inj_bot = 0 := by
      rw [ContinuousLinearMap.comp_assoc, hstep_zero, ContinuousLinearMap.comp_zero]
    change ((fderiv ℝ F.Fx w_next).comp L_step).comp inj_bot = _ at h; rw [hL0] at h; exact h.symm
  have hker_step := ker_jacSlice_le_of_step_zero F (hW_sub hw) hdom A
    (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [A, B_fu]; simp) hcomp_zero
  have hABfx : ∀ j, A j ≤ B_fx j := fun j ↦ by dsimp only [A, B_fx]; simp; have := hR₁ j; omega
  have hπ_inj_eq : π_fx.comp inj_bot = sliceInject A B_fx A (fun _ ↦ le_rfl) hABfx := by
    ext v ⟨j, s, hs⟩; simp [π_fx, inj_bot, sliceInject_apply]
  have hFx_diff : DifferentiableAt ℝ F.Fx (π_fx w) :=
    (F.contDiffOn_Fx.contDiffAt
      (F.isOpen_fxNbhd.mem_nhds (F.flatNbhd_compat w (hW_sub hw)).1)).differentiableAt (by simp)
  have hFu_diff : DifferentiableAt ℝ F.Fu w :=
    (F.contDiffOn_Fu.contDiffAt (F.isOpen_flatNbhd.mem_nhds (hW_sub hw))).differentiableAt (by simp)
  have hg_diff : DifferentiableAt ℝ E.g.uncurry (x, u) :=
    (E.contDiffOn_g.contDiffAt (E.isOpen_domain.mem_nhds hdom)).differentiableAt (by simp)
  have hg_chain : HasFDerivAt (fun w' : ShiftJet m A B_fu ↦ E.g (F.Fx (π_fx w')) (F.Fu w'))
      ((fderiv ℝ E.g.uncurry (x, u)).comp
        (((fderiv ℝ F.Fx (π_fx w)).comp π_fx).prod (fderiv ℝ F.Fu w))) w := by
    change HasFDerivAt (fun w' ↦ E.g.uncurry (F.Fx (π_fx w'), F.Fu w')) _ w
    exact hg_diff.hasFDerivAt.comp w
      ((hFx_diff.hasFDerivAt.comp w π_fx.hasFDerivAt).prodMk hFu_diff.hasFDerivAt)
  have hker_eq :
      LinearMap.ker (((fderiv ℝ F.Fx (π_fx w)).comp
        (sliceInject A B_fx A (fun _ ↦ le_rfl) hABfx)) : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      LinearMap.ker (((fderiv ℝ (fun w' ↦
          E.g (F.Fx (π_fx w')) (F.Fu w')) w).comp inj_bot) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := by
    ext v; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply]
    constructor
    · intro hvx
      have hvx' : (fderiv ℝ F.Fx (π_fx w)) (π_fx (inj_bot v)) = 0 := by
        change (fderiv ℝ F.Fx (π_fx w)) ((π_fx.comp inj_bot) v) = 0; rw [hπ_inj_eq]; exact hvx
      have h0 := DFunLike.congr_fun hcomp_zero v
      change (fderiv ℝ E.f.uncurry (x, u))
        ((fderiv ℝ F.Fx (π_fx w)) (π_fx (inj_bot v)), (fderiv ℝ F.Fu w) (inj_bot v)) = 0 at h0
      rw [hvx'] at h0; have hvu := eq_zero_of_fderiv_prod_zero_fst hdom h0; rw [hg_chain.fderiv]
      change (fderiv ℝ E.g.uncurry (x, u))
        ((fderiv ℝ F.Fx (π_fx w)) (π_fx (inj_bot v)), (fderiv ℝ F.Fu w) (inj_bot v)) = 0
      rw [hvx', hvu]; exact map_zero _
    · intro hvg
      have hvx' := (hker_step v hvg).1
      change (fderiv ℝ F.Fx (π_fx w)) ((π_fx.comp inj_bot) v) = 0 at hvx'; rwa [hπ_inj_eq] at hvx'
  have h1 := LinearMap.finrank_range_add_finrank_ker (((fderiv ℝ F.Fx (π_fx w)).comp
    (sliceInject A B_fx A (fun _ ↦ le_rfl) hABfx)) : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  have h2 := LinearMap.finrank_range_add_finrank_ker (((fderiv ℝ (fun w' ↦
    E.g (F.Fx (π_fx w')) (F.Fu w')) w).comp inj_bot) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
  rw [hker_eq] at h1; refine ⟨?_, rank_toMatrix_pi_basisFun_lt_iff_not_injective _⟩
  rw [rank_jacSliceFx_eq_finrank_range, rank_jacSliceG_eq_finrank_range]
  have hsum : Module.finrank ℝ (LinearMap.range (((fderiv ℝ F.Fx (π_fx w)).comp
      (sliceInject A B_fx A (fun _ ↦ le_rfl) hABfx)) : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))) =
    Module.finrank ℝ (LinearMap.range (((fderiv ℝ (fun w' ↦
      E.g (F.Fx (π_fx w')) (F.Fu w')) w).comp inj_bot) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))) := by
    omega
  exact hsum

/-- **Corollary 2(ii)**:
Both `\partial_{y_{[0]}} F_u` and `\partial_{y_{[-1]}} F_x` have full rank `m` near equilibrium. -/
theorem cor_flatness_rank_backward_eq_m {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ R₁ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ 0 R₁ 0) :
    ∃ W : Set (ShiftJet m (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ ((0 : Fin m → ℕ) j : ℤ))),
      IsOpen W ∧ W ⊆ F.flatNbhd ∧ trajJet (fun _ ↦ F.eqOutput)
        (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ ((0 : Fin m → ℕ) j : ℤ)) 0 ∈ W ∧
      ∀ w ∈ W, (jacSliceFu F w 0 (fun j ↦ by simp) (fun j ↦ by simp)).rank = m ∧
        (jacSliceFx F (shiftJetStepFromFu R₁ 0 w) (fun _ ↦ -1)
          (fun j ↦ by simp; have := F.one_le_R1_of_backward j; omega)
          (fun j ↦ by simp)).rank = m := by
  have hR₁ := F.one_le_R1_of_backward; let A : Fin m → ℤ := fun j ↦ -(R₁ j : ℤ)
  let B_fx : Fin m → ℤ := fun j ↦ ((0 : Fin m → ℕ) j : ℤ) - 1
  let B_fu : Fin m → ℤ := fun j ↦ ((0 : Fin m → ℕ) j : ℤ)
  obtain ⟨W₁, hW₁_open, hW₁_sub, hy₀_W₁, hW₁_embed⟩ := F.exists_flatNbhd_embed
  obtain ⟨W₂, hW₂_open, _, hy₀_W₂, htop_eq⟩ := rank_jacSliceFx_top_eq_rank_jacSliceFu_top F
  refine ⟨W₁ ∩ W₂, hW₁_open.inter hW₂_open, Set.inter_subset_left.trans hW₁_sub,
    ⟨hy₀_W₁, hy₀_W₂⟩, fun w hw ↦ ?_⟩
  let π_fx : ShiftJet m A B_fu →L[ℝ] ShiftJet m A B_fx :=
    shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [B_fx, B_fu]; omega)
  have h0A : ∀ j, A j ≤ 0 := fun j ↦ by dsimp only [A]; simp
  have h0Bfu : ∀ j, 0 ≤ B_fu j := fun j ↦ by dsimp only [B_fu]; simp
  let inj_fu := sliceInject A B_fu 0 h0A h0Bfu
  have hfx_mem : π_fx w ∈ F.fxNbhd := (F.flatNbhd_compat w (hW₁_sub hw.1)).1
  have hfu_mem : F.Fu w ∈ F.inputNbhd := (F.flatNbhd_compat w (hW₁_sub hw.1)).2
  have htraj0 := F.flat_to_traj_biinfinite (extendJetToTraj F.eqOutput w) (hW₁_embed w hw.1)
  let ζ₀_head := trajJet (fun t ↦ E.g (F.Fx (trajJet (extendJetToTraj F.eqOutput w) A B_fx t))
    (F.Fu (trajJet (extendJetToTraj F.eqOutput w) A B_fu t))) (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) 0
  let u₀_tail := trajJet (fun _ ↦ u₀) (fun _ ↦ 1) (fun j ↦ ((0 : Fin m → ℕ) j : ℤ)) 0
  let ψ : (Fin m → ℝ) → (Fin m → ℝ) := fun u ↦ F.φ ζ₀_head (F.Fx (π_fx w)) u u₀_tail
  have hψ_diff : DifferentiableAt ℝ ψ (F.Fu w) :=
    (differentiableAt_proj_flatOutput F (trajJet_mem_jetCylinder (fun t ↦ (htraj0.2.1 t).2.2) 0)
      (F.Fx_mem_stateNbhd _ hfx_mem) hfu_mem
      (trajJet_mem_jetCylinder (fun _ ↦ F.u₀_mem_inputNbhd) 0)).comp (F.Fu w)
      ((hasFDerivAt_const (F.Fx (π_fx w)) _).prodMk (hasFDerivAt_id (F.Fu w))).differentiableAt
  have hFu_diff : DifferentiableAt ℝ F.Fu w :=
    (F.contDiffOn_Fu.contDiffAt
      (F.isOpen_flatNbhd.mem_nhds (hW₁_sub hw.1))).differentiableAt (by simp)
  have hev_h : (fun h : Fin m → ℝ ↦ ψ (F.Fu (w + inj_fu h))) =ᶠ[𝓝 (0 : Fin m → ℝ)]
      (fun h : Fin m → ℝ ↦ (fun j ↦ w ⟨j, 0, h0A j, h0Bfu j⟩) + h) := by
    have hcont_h : Continuous (fun h : Fin m → ℝ ↦ w + inj_fu h) :=
      continuous_const.add inj_fu.continuous
    filter_upwards [(hW₁_open.preimage hcont_h).mem_nhds (by simpa using hw.1)] with h hh
    have hinv : F.φ (trajJet (fun t ↦ E.g
        (F.Fx (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fx t))
        (F.Fu (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fu t)))
        (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) 0)
        (F.Fx (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fx 0))
        (F.Fu (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fu 0))
        (trajJet (fun t ↦ F.Fu (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fu t))
          (fun _ ↦ 1) (fun j ↦ ((0 : Fin m → ℕ) j : ℤ)) 0) =
        extendJetToTraj F.eqOutput (w + inj_fu h) 0 :=
      F.flat_to_output 0 (extendJetToTraj F.eqOutput (w + inj_fu h))
        (fun s _ _ ↦ hW₁_embed (w + inj_fu h) hh s)
    have hπ_eq : trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fx 0 = π_fx w := by
      ext ⟨j, s, hs⟩
      have h0 := congrFun (trajJet_extendJetToTraj_zero F.eqOutput (w + inj_fu h))
        ⟨j, s, hs.1, le_trans hs.2 (by dsimp only [B_fx, B_fu]; omega)⟩
      have hne : s ≠ (0 : Fin m → ℤ) j := by
        have := hs.2; dsimp only [B_fx] at this
        simp only [Pi.zero_apply, Nat.cast_zero, zero_sub] at this ⊢; omega
      have hinj0 : inj_fu h ⟨j, s, hs.1, le_trans hs.2 (by dsimp only [B_fx, B_fu]; omega)⟩ = 0 :=
        sliceInject_apply_ne _ _ _ _ _ _ _ hne
      simp only [trajJet_apply, Pi.add_apply] at h0; rw [hinj0, add_zero] at h0; rw [trajJet_apply]
      change _ = (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by dsimp only [B_fx, B_fu]; omega) w)
        ⟨j, s, hs⟩
      rw [shiftJetProj_apply]; exact h0
    have hfu_eq := trajJet_extendJetToTraj_zero F.eqOutput (w + inj_fu h)
    have hζ_eq :
        trajJet (fun t ↦ E.g (F.Fx (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fx t))
            (F.Fu (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fu t)))
          (fun j ↦ -(Q₁ j : ℤ)) (fun _ ↦ -1) 0 = ζ₀_head := by
      ext ⟨j, s, hs⟩; have hs2 : s ≤ -1 := hs.2
      have hfx_t := trajJet_extendJetToTraj_add_sliceInject_zero (A' := A) (B' := B_fx)
        F.eqOutput w h0A h0Bfu h (t := 0 + s) fun j' s' hs' ↦ by
          have hs'2 := hs'.2; dsimp only [B_fx] at hs'2
          simp only [Pi.zero_apply, Nat.cast_zero, zero_sub] at hs'2; omega
      have hfu_t := trajJet_extendJetToTraj_add_sliceInject_zero (A' := A) (B' := B_fu)
        F.eqOutput w h0A h0Bfu h (t := 0 + s) fun j' s' hs' ↦ by
          have hs'2 := hs'.2; dsimp only [B_fu] at hs'2
          simp only [Pi.zero_apply, Nat.cast_zero] at hs'2; omega
      simp only [trajJet_apply, ζ₀_head]; rw [hfx_t, hfu_t]
    have hu_tail_eq :
        trajJet (fun t ↦ F.Fu (trajJet (extendJetToTraj F.eqOutput (w + inj_fu h)) A B_fu t))
          (fun _ ↦ 1) (fun j ↦ ((0 : Fin m → ℕ) j : ℤ)) 0 = u₀_tail := by
      ext ⟨j, s, hs⟩; have hs1 : (1 : ℤ) ≤ s := hs.1; have hs2 := hs.2
      simp only [Pi.zero_apply, Nat.cast_zero] at hs2; omega
    have hy0_eq := extendJetToTraj_add_sliceInject_zero_apply_zero F.eqOutput w h0A h0Bfu h
    rw [hζ_eq, hπ_eq, hfu_eq, hu_tail_eq, hy0_eq] at hinv; exact hinv
  have hLHS : HasFDerivAt (fun h : Fin m → ℝ ↦ ψ (F.Fu (w + inj_fu h)))
      ((fderiv ℝ ψ (F.Fu w)).comp ((fderiv ℝ F.Fu w).comp inj_fu)) 0 := by
    have hψ0 : HasFDerivAt ψ (fderiv ℝ ψ (F.Fu w)) (F.Fu (w + inj_fu 0)) := by
      simpa using hψ_diff.hasFDerivAt
    exact hψ0.comp 0 (hasFDerivAt_comp_add_sliceInject hFu_diff h0A h0Bfu)
  have hcomp_id := (hLHS.congr_of_eventuallyEq hev_h.symm).unique
    ((hasFDerivAt_id (0 : Fin m → ℝ)).const_add (fun j ↦ w ⟨j, 0, h0A j, h0Bfu j⟩))
  have hinj : Function.Injective
      (((fderiv ℝ F.Fu w).comp inj_fu) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := by
    intro v₁ v₂ hv
    have h1 := DFunLike.congr_fun hcomp_id v₁; have h2 := DFunLike.congr_fun hcomp_id v₂
    change (fderiv ℝ ψ (F.Fu w)) (((fderiv ℝ F.Fu w).comp inj_fu) v₁) = v₁ at h1
    change (fderiv ℝ ψ (F.Fu w)) (((fderiv ℝ F.Fu w).comp inj_fu) v₂) = v₂ at h2
    exact h1.symm.trans ((congrArg (fderiv ℝ ψ (F.Fu w)) hv).trans h2)
  have hrankFu : (jacSliceFu F w 0 (fun j ↦ by simp) (fun j ↦ by simp)).rank = m :=
    (rank_toMatrix_pi_basisFun_eq_iff_injective _).mpr hinj
  have htop := htop_eq w hw.2
  have htop_cast : (jacSliceFx F (shiftJetStepFromFu R₁ 0 w) (fun _ ↦ -1)
      (fun j ↦ by simp; have := hR₁ j; omega) (fun j ↦ by simp)).rank =
    (jacSliceFu F w 0 (fun j ↦ by simp) (fun j ↦ by simp)).rank := by
    simp only [Pi.zero_apply] at htop; exact htop
  exact ⟨hrankFu, htop_cast.trans hrankFu⟩

/-- **Corollary 2(ii) at equilibrium**. -/
theorem cor_flatness_rank_backward_eq_m_at_eq {n m : ℕ} {E : ExtendedPlant n m}
    {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} {Q₁ R₁ : Fin m → ℕ}
    (F : FlatRepresentation E x₀ u₀ Q₁ 0 R₁ 0) :
    (jacSliceFu F (trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -(R₁ j : ℤ))
      (fun j ↦ ((0 : Fin m → ℕ) j : ℤ)) 0) 0 (fun j ↦ by simp) (fun j ↦ by simp)).rank = m ∧
    (jacSliceFx F (trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -(R₁ j : ℤ))
      (fun j ↦ ((0 : Fin m → ℕ) j : ℤ) - 1) 0) (fun _ ↦ -1)
      (fun j ↦ by simp; have := F.one_le_R1_of_backward j; omega)
      (fun j ↦ by simp)).rank = m := by
  obtain ⟨W, _, _, hy₀_W, hrank⟩ := cor_flatness_rank_backward_eq_m F; have h := hrank _ hy₀_W
  have hstep_eq : shiftJetStep (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ ((0 : Fin m → ℕ) j : ℤ) - 1)
      (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by simp) (trajJet (fun _ ↦ F.eqOutput)
        (fun j ↦ -(R₁ j : ℤ)) (fun j ↦ ((0 : Fin m → ℕ) j : ℤ)) 0)) =
      trajJet (fun _ ↦ F.eqOutput) (fun j ↦ -(R₁ j : ℤ))
        (fun j ↦ ((0 : Fin m → ℕ) j : ℤ) - 1) 0 := by
    rw [shiftJetProj_trajJet, shiftJetStep_trajJet, trajJet_const_eq F.eqOutput _ _ (0 + 1) 0]
  simp only [shiftJetStepFromFu, ContinuousLinearMap.comp_apply] at h; rwa [hstep_eq] at h

end Corollary2

end Papers.arxiv_2602_08385
