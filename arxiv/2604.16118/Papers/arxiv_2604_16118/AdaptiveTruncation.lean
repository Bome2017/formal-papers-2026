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

public import Papers.arxiv_2604_16118.PinvitConvergence
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Optimal Step Size and Adaptive Truncation for Inexact PINVIT

Formalization of Remark `omegamin` (Section 4.2) and Section 4.3 (`truncdetail`: Lemma
`lem:truncr`, adaptive residual summation and termination, and Lemma `DeltaAcond`) of Markus
Bachmayr, Sebastian Krämer, and Max Pfeffer, *Low-rank eigenvalue solvers for block-sparse matrix
product states* (`arXiv:2604.16118v1`).

All results are established under standard Lean axioms on a general real inner product space (or
normed space for the adaptive residual summation bounds).

## Main declarations

* `reducedStiffMat`, `reducedMassMat`, `reduced_eigenproblem_iff`, `omegamin_optimal_step`,
  `erratum_omegamin_formula_false`: 2×2 reduced eigenproblem characterization (`omegamin`),
  corrected step-size formula, and counterexample to the inverted norm ratio in `BKPsqpinvit.tex`.
* `truncr_sufficient_for_enumcond`, `relRes_le_of_resApprox`, `sin_acuteAngle_le_of_norm_sub_le`,
  `rayleighLambda_div_ge_of_aNorm_sub_le`, `trunciter_sufficient_for_modqcond`: Lemma
  `lem:truncr`, relative residual estimates, forward Rayleigh-quotient perturbation bound, and
  Lemma `DeltaAcond`.
* `truncated_sum_error_le`, `adaptive_res_tol_sum_le`, `initial_eta_res_bound`,
  `res_accept_bounds`, `adaptive_res_loop_terminates`: adaptive residual summation, proportional
  tolerance allocation, acceptance bounds, and finite termination.

## Source correspondence

Corresponds to `BKPsqpinvit.tex` (`arXiv:2604.16118v1`):
* Section 4.2 (`omegamin`, L1141–1155): `reducedStiffMat`, `reducedMassMat`,
  `reduced_eigenproblem_iff`, `omegamin_optimal_step`, `erratum_omegamin_formula_false`.
* Section 4.3 (`truncdetail`, `lem:truncr`, `DeltaAcond`, L1158–1255):
  `truncr_sufficient_for_enumcond`, `relRes_le_of_resApprox`, `trunciter_sufficient_for_modqcond`,
  `truncated_sum_error_le`, `adaptive_res_tol_sum_le`, `res_accept_bounds`,
  `adaptive_res_loop_terminates`.

## Formalization Notes

* Remark `omegamin` (`BKPsqpinvit.tex`, L1151, `arXiv:2604.16118v1`) prints
  `ω_* = - (‖S res(x)‖ v₂) / (‖S x‖ v₁)`, inverting the norm ratio; the true optimal step size
  matching `v₁ z₁ + v₂ z₂` is `ω_* = - (‖S x‖ v₂) / (‖S res(x)‖ v₁)`. `omegamin_optimal_step`
  proves the corrected formula and `erratum_omegamin_formula_false` refutes the printed formula
  on `EuclideanSpace ℝ (Fin 2)`.
-/

namespace Papers.arxiv_2604_16118

open scoped InnerProductSpace Matrix

public section

noncomputable section

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### 1. Reduced 2×2 generalized eigenproblem (`omegamin`) and erratum counterexample -/

/-- Reduced 2×2 stiffness matrix `(⟪H z_i, z_j⟫)_{i,j}` for the 2D Rayleigh-Ritz subspace. -/
def reducedStiffMat (H : V →ₗ[ℝ] V) (z₁ z₂ : V) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![⟪H z₁, z₁⟫_ℝ, ⟪H z₁, z₂⟫_ℝ; ⟪H z₁, z₂⟫_ℝ, ⟪H z₂, z₂⟫_ℝ]
theorem reducedStiffMat_def (H : V →ₗ[ℝ] V) (z₁ z₂ : V) :
    reducedStiffMat H z₁ z₂ =
      !![⟪H z₁, z₁⟫_ℝ, ⟪H z₁, z₂⟫_ℝ; ⟪H z₁, z₂⟫_ℝ, ⟪H z₂, z₂⟫_ℝ] := by rfl

/-- Reduced 2×2 mass (Gram) matrix `(⟪z_i, z_j⟫)_{i,j}` for normalized basis vectors. -/
def reducedMassMat (z₁ z₂ : V) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ), ⟪z₁, z₂⟫_ℝ; ⟪z₁, z₂⟫_ℝ, (1 : ℝ)]
theorem reducedMassMat_def (z₁ z₂ : V) :
    reducedMassMat z₁ z₂ = !![(1 : ℝ), ⟪z₁, z₂⟫_ℝ; ⟪z₁, z₂⟫_ℝ, (1 : ℝ)] := by rfl

/-- Exact diagonal entries and 2×2 reduced generalized eigenvalue equivalence on `span {x, r}`. -/
theorem reduced_eigenproblem_iff {H S : V →ₗ[ℝ] V}
    (hHs : H.IsSymmetric) (hSs : S.IsSymmetric) (hSp : ∀ u ≠ 0, 0 < ⟪S u, u⟫_ℝ)
    {x r : V} (hx : x ≠ 0) (hr : r ≠ 0) (v : Fin 2 → ℝ) (lam : ℝ) :
    let A := S.comp (H.comp S); let E := S.comp S
    let z₁ := ‖S x‖⁻¹ • S x; let z₂ := ‖S r‖⁻¹ • S r
    let u := (v 0 / ‖S x‖) • x + (v 1 / ‖S r‖) • r
    ⟪H z₁, z₁⟫_ℝ = rayleighLambda A E x ∧ ⟪H z₂, z₂⟫_ℝ = rayleighLambda A E r ∧
      (reducedStiffMat H z₁ z₂ *ᵥ v = lam • (reducedMassMat z₁ z₂ *ᵥ v) ↔
        ∀ w ∈ Submodule.span ℝ ({x, r} : Set V), ⟪A u, w⟫_ℝ = lam * ⟪E u, w⟫_ℝ) := by
  intro A E z₁ z₂ u
  have hSx_ne : S x ≠ 0 := fun h ↦ lt_irrefl 0 (by simpa [h] using hSp x hx)
  have hSr_ne : S r ≠ 0 := fun h ↦ lt_irrefl 0 (by simpa [h] using hSp r hr)
  have hnx : 0 < ‖S x‖ := norm_pos_iff.mpr hSx_ne; have hnr : 0 < ‖S r‖ := norm_pos_iff.mpr hSr_ne
  have hdiag : ∀ w : V, S w ≠ 0 →
      ⟪H (‖S w‖⁻¹ • S w), ‖S w‖⁻¹ • S w⟫_ℝ = rayleighLambda A E w := fun w hSw ↦ by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, rayleighLambda_def,
      show ⟪A w, w⟫_ℝ = ⟪H (S w), S w⟫_ℝ from hSs (H (S w)) w,
      show ⟪E w, w⟫_ℝ = ‖S w‖ ^ 2 by
        rw [show ⟪E w, w⟫_ℝ = ⟪S w, S w⟫_ℝ from hSs (S w) w, real_inner_self_eq_norm_sq]]
    field_simp [norm_ne_zero_iff.mpr hSw]
  have hSu : S u = v 0 • z₁ + v 1 • z₂ := by
    simp only [u, z₁, z₂, map_add, map_smul, smul_smul, div_eq_mul_inv]
  have hA_z : ∀ w : V, ‖S w‖⁻¹ * ⟪A u, w⟫_ℝ = ⟪H (v 0 • z₁ + v 1 • z₂), ‖S w‖⁻¹ • S w⟫_ℝ :=
    fun w ↦ by rw [show ⟪A u, w⟫_ℝ = ⟪H (S u), S w⟫_ℝ from hSs (H (S u)) w, hSu,
      real_inner_smul_right]
  have hE_z : ∀ w : V, ‖S w‖⁻¹ * ⟪E u, w⟫_ℝ = ⟪v 0 • z₁ + v 1 • z₂, ‖S w‖⁻¹ • S w⟫_ℝ :=
    fun w ↦ by rw [show ⟪E u, w⟫_ℝ = ⟪S u, S w⟫_ℝ from hSs (S u) w, hSu, real_inner_smul_right]
  have hunit : ∀ w : V, 0 < ‖S w‖ → ⟪‖S w‖⁻¹ • S w, ‖S w‖⁻¹ • S w⟫_ℝ = 1 := fun w hnw ↦ by
    rw [real_inner_self_eq_norm_sq,
      show ‖‖S w‖⁻¹ • S w‖ = 1 by simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hnw)], one_pow]
  have hrow0 : (reducedStiffMat H z₁ z₂ *ᵥ v) 0 = (lam • (reducedMassMat z₁ z₂ *ᵥ v)) 0 ↔
      ⟪A u, x⟫_ℝ = lam * ⟪E u, x⟫_ℝ := by
    rw [show (reducedStiffMat H z₁ z₂ *ᵥ v) 0 = ‖S x‖⁻¹ * ⟪A u, x⟫_ℝ by
        rw [hA_z x, reducedStiffMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one, map_add, map_smul, inner_add_left,
          real_inner_smul_left]
        rw [hHs z₂ z₁, real_inner_comm z₂ (H z₁), show ‖S x‖⁻¹ • S x = z₁ from rfl]; ring,
      show (lam • (reducedMassMat z₁ z₂ *ᵥ v)) 0 = ‖S x‖⁻¹ * (lam * ⟪E u, x⟫_ℝ) by
        rw [mul_left_comm, hE_z x, reducedMassMat_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one, inner_add_left, real_inner_smul_left]
        rw [hunit x hnx, real_inner_comm z₂ z₁, show ‖S x‖⁻¹ • S x = z₁ from rfl]; ring,
      mul_right_inj' (inv_ne_zero (ne_of_gt hnx))]
  have hrow1 : (reducedStiffMat H z₁ z₂ *ᵥ v) 1 = (lam • (reducedMassMat z₁ z₂ *ᵥ v)) 1 ↔
      ⟪A u, r⟫_ℝ = lam * ⟪E u, r⟫_ℝ := by
    rw [show (reducedStiffMat H z₁ z₂ *ᵥ v) 1 = ‖S r‖⁻¹ * ⟪A u, r⟫_ℝ by
        rw [hA_z r, reducedStiffMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one, map_add, map_smul, inner_add_left,
          real_inner_smul_left]
        rw [show ‖S r‖⁻¹ • S r = z₂ from rfl]; ring,
      show (lam • (reducedMassMat z₁ z₂ *ᵥ v)) 1 = ‖S r‖⁻¹ * (lam * ⟪E u, r⟫_ℝ) by
        rw [mul_left_comm, hE_z r, reducedMassMat_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one, inner_add_left, real_inner_smul_left]
        rw [hunit r hnr, show ‖S r‖⁻¹ • S r = z₂ from rfl]; ring,
      mul_right_inj' (inv_ne_zero (ne_of_gt hnr))]
  refine ⟨hdiag x hSx_ne, hdiag r hSr_ne, ⟨fun heq w hw ↦ ?_, fun hall ↦ ?_⟩⟩
  · obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hw
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, hrow0.mp (congrFun heq 0),
      hrow1.mp (congrFun heq 1)]; ring
  · ext i; fin_cases i
    · exact hrow0.mpr (hall x (Submodule.subset_span (by simp)))
    · exact hrow1.mpr (hall r (Submodule.subset_span (by simp)))

/-- Corrected optimal step-size formula: for a 2×2 eigenvector `v` with `v 0 ≠ 0`, setting
`ω_* = - (‖S x‖ * v 1) / (‖S r‖ * v 0)` gives
`S (x - ω_* • r) = (‖S x‖ / v 0) • (v 0 • z₁ + v 1 • z₂)` and `λ(x - ω_* • r) = lam`. -/
theorem omegamin_optimal_step {H S : V →ₗ[ℝ] V}
    (hHs : H.IsSymmetric) (hSs : S.IsSymmetric) (hSp : ∀ u ≠ 0, 0 < ⟪S u, u⟫_ℝ)
    {x r : V} (hx : x ≠ 0) (hr : r ≠ 0) {v : Fin 2 → ℝ} (hv0 : v 0 ≠ 0) {lam : ℝ}
    (heig : reducedStiffMat H (‖S x‖⁻¹ • S x) (‖S r‖⁻¹ • S r) *ᵥ v =
      lam • (reducedMassMat (‖S x‖⁻¹ • S x) (‖S r‖⁻¹ • S r) *ᵥ v))
    (hstep_ne : x - (-(‖S x‖ * v 1) / (‖S r‖ * v 0)) • r ≠ 0) :
    let A := S.comp (H.comp S); let E := S.comp S
    let z₁ := ‖S x‖⁻¹ • S x; let z₂ := ‖S r‖⁻¹ • S r
    let ω_star := -(‖S x‖ * v 1) / (‖S r‖ * v 0)
    S (x - ω_star • r) = (‖S x‖ / v 0) • (v 0 • z₁ + v 1 • z₂) ∧
      rayleighLambda A E (x - ω_star • r) = lam := by
  intro A E z₁ z₂ ω_star
  have hnx : ‖S x‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h ↦ lt_irrefl 0 (by simpa [h] using hSp x hx))
  have hnr : ‖S r‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h ↦ lt_irrefl 0 (by simpa [h] using hSp r hr))
  let u := (v 0 / ‖S x‖) • x + (v 1 / ‖S r‖) • r
  have hscale : x - ω_star • r = (‖S x‖ / v 0) • u := by
    simp only [u, ω_star, smul_add, smul_smul]
    rw [show (‖S x‖ / v 0) * (v 0 / ‖S x‖) = 1 by field_simp [hnx, hv0], one_smul,
      show (‖S x‖ / v 0) * (v 1 / ‖S r‖) = -(-(‖S x‖ * v 1) / (‖S r‖ * v 0)) by
        field_simp [hnx, hnr, hv0], neg_smul, sub_eq_add_neg]
  refine ⟨by rw [hscale, map_smul]; congr 1
             simp only [u, z₁, z₂, map_add, map_smul, smul_smul, div_eq_mul_inv], ?_⟩
  have hAu := (reduced_eigenproblem_iff hHs hSs hSp hx hr v lam).2.2.mp heig u
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  have hu_ne : u ≠ 0 := fun h0 ↦ hstep_ne (by rw [hscale, h0, smul_zero])
  have hEu_pos : 0 < ⟪E u, u⟫_ℝ := by
    rw [show ⟪E u, u⟫_ℝ = ⟪S u, S u⟫_ℝ from hSs (S u) u, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun h ↦ lt_irrefl 0 (by simpa [h] using hSp u hu_ne)))
  rw [hscale, rayleighLambda_smul A E (div_ne_zero hnx hv0), rayleighLambda_def, hAu,
    mul_div_cancel_right₀ _ (ne_of_gt hEu_pos)]

/-- Counterexample showing that inverting the norm ratio in the optimal step-size formula
(`ω_paper = -(‖S r‖ v₁) / (‖S x‖ v₀)`) does not recover the lower Ritz eigenvalue on
`EuclideanSpace ℝ (Fin 2)` with `H = diag(1, 4)`, `S = I`, `x = (1, 1)`, and `r = resVec H I x`. -/
theorem erratum_omegamin_formula_false :
    let H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Matrix.toEuclideanLin (Matrix.diagonal ![1, 4])
    let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let r : EuclideanSpace ℝ (Fin 2) := resVec H S x
    let z₁ := ‖S x‖⁻¹ • S x; let z₂ := ‖S r‖⁻¹ • S r; let v : Fin 2 → ℝ := ![1, -1]
    let ω_true := -(‖S x‖ * v 1) / (‖S r‖ * v 0); let ω_paper := -(‖S r‖ * v 1) / (‖S x‖ * v 0)
    H.IsSymmetric ∧ (∀ u ≠ 0, 0 < ⟪H u, u⟫_ℝ) ∧ x ≠ 0 ∧ r ≠ 0 ∧
      reducedStiffMat H z₁ z₂ *ᵥ v = (1 : ℝ) • (reducedMassMat z₁ z₂ *ᵥ v) ∧
      ω_true = 2 / 3 ∧ ω_paper = 3 / 2 ∧
      rayleighLambda H S (x - ω_true • r) = 1 ∧
      rayleighLambda H S (x - ω_paper • r) = 269 / 194 ∧
      rayleighLambda H S (x - ω_paper • r) ≠ 1 := by
  intro H S x r z₁ z₂ v ω_true ω_paper
  have hinner_eq : ∀ a b : EuclideanSpace ℝ (Fin 2), ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := fun a b ↦
    by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
  have hH_inner : ∀ a b : EuclideanSpace ℝ (Fin 2), ⟪H a, b⟫_ℝ = a 0 * b 0 + 4 * a 1 * b 1 :=
    fun a b ↦ by
      simp [H, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]; ring
  have hHs : H.IsSymmetric := fun a b ↦ by rw [hH_inner, real_inner_comm, hH_inner]; ring
  have hHp : ∀ u ≠ 0, 0 < ⟪H u, u⟫_ℝ := fun u hu ↦ by
    rw [hH_inner]
    have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h; push Not at h; exact hu (by ext i; fin_cases i <;> simp [h])
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u 0)]
  have hx_ne : x ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h; norm_num [x] at h0
  have hlamx : rayleighLambda H S x = 5 / 2 := by
    rw [rayleighLambda_def, hH_inner, show S x = x from rfl, hinner_eq]; norm_num [x]
  have hr_eq : r = WithLp.toLp 2 ![-3 / 2, 3 / 2] := by
    ext i; fin_cases i <;>
      simp [r, resVec_def, hlamx, H, S, x, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;> norm_num
  have hr_ne : r ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h; rw [hr_eq] at h0; norm_num at h0
  have hnx : ‖S x‖ = Real.sqrt 2 := by
    rw [show S x = x from rfl, EuclideanSpace.norm_eq]; simp [x, Fin.sum_univ_two]; norm_num
  have hnr : ‖S r‖ = (3 / 2 : ℝ) * Real.sqrt 2 := by
    rw [show S r = r from rfl, hr_eq, EuclideanSpace.norm_eq,
      show (3 / 2 : ℝ) * Real.sqrt 2 = Real.sqrt ((3 / 2) ^ 2 * 2) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    congr 1; simp [Fin.sum_univ_two]; norm_num
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2_mul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hωt : ω_true = 2 / 3 := by dsimp [ω_true, v]; rw [hnx, hnr]; field_simp [hsq2]
  have hωp : ω_paper = 3 / 2 := by dsimp [ω_paper, v]; rw [hnx, hnr]; field_simp [hsq2]
  have hHz1z1 : ⟪H z₁, z₁⟫_ℝ = 5 / 2 := by
    dsimp [z₁]; rw [map_smul, real_inner_smul_left, real_inner_smul_right, hnx,
      show S x = x from rfl, hH_inner]; simp only [x]; norm_num; field_simp [hsq2]; nlinarith
  have hHz2z2 : ⟪H z₂, z₂⟫_ℝ = 5 / 2 := by
    dsimp [z₂]; rw [map_smul, real_inner_smul_left, real_inner_smul_right, hnr,
      show S r = r from rfl, hr_eq, hH_inner]; norm_num; field_simp [hsq2]; nlinarith
  have hz1z2 : ⟪z₁, z₂⟫_ℝ = 0 := by
    dsimp [z₁, z₂]; rw [real_inner_smul_left, real_inner_smul_right, show S x = x from rfl,
      show S r = r from rfl, hr_eq, hinner_eq]; simp [x]; ring
  have hHz1z2 : ⟪H z₁, z₂⟫_ℝ = 3 / 2 := by
    dsimp [z₁, z₂]; rw [map_smul, real_inner_smul_left, real_inner_smul_right, hnx, hnr,
      show S x = x from rfl, show S r = r from rfl, hr_eq, hH_inner]
    simp only [x]; norm_num; field_simp [hsq2]; nlinarith
  have heig : reducedStiffMat H z₁ z₂ *ᵥ v = (1 : ℝ) • (reducedMassMat z₁ z₂ *ᵥ v) := by
    ext i; fin_cases i <;>
      simp [reducedStiffMat_def, reducedMassMat_def, hHz1z1, hHz2z2, hz1z2, hHz1z2, v,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hlam_true : rayleighLambda H S (x - ω_true • r) = 1 := by
    rw [show x - ω_true • r = WithLp.toLp 2 ![2, 0] by
        ext i; fin_cases i <;> simp [x, hr_eq, hωt]; norm_num,
      rayleighLambda_def, hH_inner]; simp only [S, LinearMap.id_apply, hinner_eq]; norm_num
  have hlam_paper : rayleighLambda H S (x - ω_paper • r) = 269 / 194 := by
    rw [show x - ω_paper • r = WithLp.toLp 2 ![13 / 4, -5 / 4] by
        ext i; fin_cases i <;> simp [x, hr_eq, hωp] <;> norm_num,
      rayleighLambda_def, hH_inner]; simp only [S, LinearMap.id_apply, hinner_eq]; norm_num
  exact ⟨hHs, hHp, hx_ne, hr_ne, heig, hωt, hωp, hlam_true, hlam_paper,
    by rw [hlam_paper]; norm_num⟩

/-! ### 2. Error-controlled parameter adaptation (`lem:truncr`, `DeltaAcond`) -/

/-- Sufficient residual accuracy bound: under `⟪A z, z⟫ ≤ (1 + c) ‖z‖²` (`c > -1`),
`‖r_η - r(x)‖ ≤ η_res ≤ ζ_res ‖r(x)‖`, and `ζ_res ≤ (1 + c)⁻¹ ε_num`,
`‖(x - r_η) - Ψ(x, 1)‖_A ≤ ε_num ‖r(x)‖_{A⁻¹}`. -/
theorem truncr_sufficient_for_enumcond [FiniteDimensional ℝ V] {A E : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ)
    {c : ℝ} (hc : -1 < c) (hup : ∀ z : V, ⟪A z, z⟫_ℝ ≤ (1 + c) * ‖z‖ ^ 2)
    {x r_η : V} {η_res ζ_res ε_num : ℝ}
    (hres : ‖r_η - resVec A E x‖ ≤ η_res)
    (hη : η_res ≤ ζ_res * ‖resVec A E x‖) (hζ : ζ_res ≤ (1 + c)⁻¹ * ε_num) :
    aNorm A ((x - r_η) - pinvitStep A E x 1) ≤ ε_num * aInvNorm A hAp (resVec A E x) := by
  rw [show (x - r_η) - pinvitStep A E x 1 = -(r_η - resVec A E x) by
    rw [pinvitStep_def, one_smul]; abel, aNorm_neg A]
  by_cases hr0 : resVec A E x = 0
  · rw [norm_eq_zero.mp (le_antisymm (le_trans hres (by simpa [hr0] using hη)) (norm_nonneg _)),
      hr0]; simp [aNorm_def, aInvNorm_def]
  · have h1c : 0 < 1 + c := by linarith
    have hr_pos : 0 < ‖resVec A E x‖ := norm_pos_iff.mpr hr0
    have hstep1 : ‖r_η - resVec A E x‖ ≤ (1 + c)⁻¹ * ε_num * ‖resVec A E x‖ :=
      le_trans hres (le_trans hη (mul_le_mul_of_nonneg_right hζ (le_of_lt hr_pos)))
    have hε_nn : 0 ≤ ε_num := nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) hstep1) hr_pos) (inv_pos.mpr h1c)
    have h1 := le_trans (aNorm_le_of_specEquiv (le_of_lt hc) hup (r_η - resVec A E x))
      (mul_le_mul_of_nonneg_left hstep1 (Real.sqrt_nonneg (1 + c)))
    have h2 : aNorm A (r_η - resVec A E x) ≤
        Real.sqrt (1 + c) * (1 + c)⁻¹ * ε_num *
          (Real.sqrt (1 + c) * aInvNorm A hAp (resVec A E x)) := by
      rw [← mul_assoc, ← mul_assoc] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left
        (norm_le_aInvNorm_of_specEquiv hAs hAp (le_of_lt hc) hup (resVec A E x)) (by positivity))
    rwa [show Real.sqrt (1 + c) * (1 + c)⁻¹ * ε_num *
        (Real.sqrt (1 + c) * aInvNorm A hAp (resVec A E x)) =
        (Real.sqrt (1 + c) * Real.sqrt (1 + c) * (1 + c)⁻¹) *
          (ε_num * aInvNorm A hAp (resVec A E x)) by ring,
      Real.mul_self_sqrt (le_of_lt h1c), mul_inv_cancel₀ (ne_of_gt h1c), one_mul] at h2

/-- Relative residual upper bound from a residual approximation with error `≤ η_res`. -/
theorem relRes_le_of_resApprox [FiniteDimensional ℝ V] {A E : V →ₗ[ℝ] V}
    (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) {c : ℝ} (hc : c < 1)
    (hlow : ∀ z : V, (1 - c) * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ)
    {x r_η : V} {η_res : ℝ} (herr : ‖r_η - resVec A E x‖ ≤ η_res) :
    relRes A E hAp x ≤ (Real.sqrt (1 - c))⁻¹ * (‖resVec A E x‖ / aNorm A x) ∧
      relRes A E hAp x ≤ (Real.sqrt (1 - c))⁻¹ * ((‖r_η‖ + η_res) / aNorm A x) := by
  have h1 : relRes A E hAp x ≤ (Real.sqrt (1 - c))⁻¹ * (‖resVec A E x‖ / aNorm A x) := by
    rw [relRes_def, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (aInvNorm_le_norm_of_specEquiv hAp hc hlow _) (aNorm_nonneg A x)
  have hup : ‖resVec A E x‖ ≤ ‖r_η‖ + η_res := by
    have htri := norm_sub_le r_η (r_η - resVec A E x); rw [sub_sub_cancel] at htri; linarith
  exact ⟨h1, le_trans h1 (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hup (aNorm_nonneg A x)) (inv_nonneg.mpr (Real.sqrt_nonneg _)))⟩

/-- General inner-product-space sine bound: `‖p - u‖ ≤ Δ ‖u‖` (`u, p ≠ 0`, `0 ≤ Δ`) implies
`sin ∠(u, p) ≤ Δ`. -/
theorem sin_acuteAngle_le_of_norm_sub_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {u p : W} (hu : u ≠ 0) (hp : p ≠ 0) {Δ : ℝ} (hΔ : 0 ≤ Δ) (hdist : ‖p - u‖ ≤ Δ * ‖u‖) :
    Real.sin (acuteAngle u p) ≤ Δ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu; have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hsin_sq : Real.sin (acuteAngle u p) ^ 2 ≤ Δ ^ 2 := by
    rw [sin_sq_acuteAngle,
      show 1 - (⟪u, p⟫_ℝ / (‖u‖ * ‖p‖)) ^ 2 =
        (‖u‖ ^ 2 * ‖p‖ ^ 2 - ⟪u, p⟫_ℝ ^ 2) / (‖u‖ ^ 2 * ‖p‖ ^ 2) by
        field_simp [ne_of_gt hu_pos, ne_of_gt hp_pos], div_le_iff₀ (by positivity)]
    have h2 : ‖u‖ ^ 2 * ‖p‖ ^ 2 - ⟪u, p⟫_ℝ ^ 2 ≤ ‖p - u‖ ^ 2 * ‖p‖ ^ 2 := by
      have hid : ‖p - u‖ ^ 2 * ‖p‖ ^ 2 - (‖u‖ ^ 2 * ‖p‖ ^ 2 - ⟪u, p⟫_ℝ ^ 2) =
          (‖p‖ ^ 2 - ⟪u, p⟫_ℝ) ^ 2 := by rw [norm_sub_sq_real, real_inner_comm p u]; ring
      nlinarith [sq_nonneg (‖p‖ ^ 2 - ⟪u, p⟫_ℝ)]
    have h3 : ‖p - u‖ ^ 2 ≤ Δ ^ 2 * ‖u‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hdist 2; rwa [mul_pow] at this
    nlinarith [sq_pos_of_pos hp_pos]
  nlinarith [sin_acuteAngle_nonneg u p]

/-- Forward Rayleigh-quotient perturbation bound via `rayleighMu_perturbation_bound` with `L = 0`
on `AInnerVec A hAs hAp`. -/
theorem rayleighLambda_div_ge_of_aNorm_sub_le [FiniteDimensional ℝ V] {A E : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ)
    (hEs : E.IsSymmetric) (hEp : ∀ x ≠ 0, 0 < ⟪E x, x⟫_ℝ)
    {x_star x' : V} (hx_star : x_star ≠ 0) (hx' : x' ≠ 0)
    {Δ_A : ℝ} (hΔ : Δ_A ∈ Set.Icc (0 : ℝ) 1)
    (hdist : aNorm A (x' - x_star) ≤ Δ_A * aNorm A x_star) :
    (max (Real.sqrt (1 - Δ_A ^ 2) - relRes A E hAp x_star * Δ_A) 0) ^ 2 ≤
      rayleighLambda A E x_star / rayleighLambda A E x' := by
  let B := forwardOpA A E hAs hAp
  let u := aInnerEquiv A hAs hAp x_star; let p := aInnerEquiv A hAs hAp x'
  have hu : u ≠ 0 := fun h ↦ hx_star (by simpa [u] using congrArg AInnerVec.val h)
  have hp : p ≠ 0 := fun h ↦ hx' (by simpa [p] using congrArg AInnerVec.val h)
  have hL : ∀ z : AInnerVec A hAs hAp, z ≠ 0 → 0 ≤ rayleighMu B z := fun z hz ↦ by
    rw [rayleighMu_def, real_inner_self_eq_norm_sq]
    exact div_nonneg (le_of_lt (inner_forwardOpA_pos hAs hAp hEp hz)) (sq_nonneg _)
  have hLv : 0 < rayleighMu B u := by
    rw [rayleighMu_forwardOpA_eq_inv_rayleighLambda]
    exact inv_pos.mpr (rayleighLambda_pos hAp hEp hx_star)
  have hangle : acuteAngle u p ≤ Real.arcsin Δ_A := by
    rw [← Real.arcsin_sin (by linarith [acuteAngle_nonneg u p, Real.pi_pos])
      (acuteAngle_le_pi_div_two u p)]
    exact Real.arcsin_le_arcsin
      (sin_acuteAngle_le_of_norm_sub_le hu hp hΔ.1 (by simpa [u, p, AInnerVec.norm_eq] using hdist))
  have hpert := rayleighMu_perturbation_bound (isSymmetric_forwardOpA hAs hAp hEs) hL hu hp hLv
    ⟨Real.arcsin_nonneg.mpr hΔ.1, Real.arcsin_le_pi_div_two Δ_A⟩ hangle
  rwa [sub_zero, sub_zero, Real.cos_arcsin, Real.sin_arcsin (by linarith [hΔ.1]) hΔ.2,
    resNorm_forwardOpA_div_rayleighMu_eq hAs hAp hEp hx_star,
    rayleighMu_forwardOpA_eq_inv_rayleighLambda, rayleighMu_forwardOpA_eq_inv_rayleighLambda,
    inv_div_inv] at hpert

/-- Sufficient iterate truncation tolerance `η_in` guaranteeing `x' ≠ 0`, the forward Rayleigh-ratio
lower bound, and the relaxed Rayleigh-quotient descent condition. -/
theorem trunciter_sufficient_for_modqcond [FiniteDimensional ℝ V] {A E : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ)
    (hEs : E.IsSymmetric) (hEp : ∀ x ≠ 0, 0 < ⟪E x, x⟫_ℝ)
    {c : ℝ} (hc : -1 < c) (hup : ∀ z : V, ⟪A z, z⟫_ℝ ≤ (1 + c) * ‖z‖ ^ 2)
    {x x_star x' : V} (hx_star : x_star ≠ 0)
    {η_in Δ_A t_eig : ℝ} (ht : t_eig ∈ Set.Ioo (0 : ℝ) 1) (hΔ : 0 < Δ_A)
    (hlam_le : rayleighLambda A E x_star ≤ rayleighLambda A E x)
    (hDeltaA : Real.sqrt (rayleighLambda A E x_star /
        (rayleighLambda A E x_star +
          t_eig * (rayleighLambda A E x - rayleighLambda A E x_star))) ≤
      Real.sqrt (1 - Δ_A ^ 2) - relRes A E hAp x_star * Δ_A)
    (htrunc : ‖x' - x_star‖ ≤ η_in)
    (hη_in : η_in ≤ Δ_A * aNorm A x_star / Real.sqrt (1 + c)) :
    x' ≠ 0 ∧
      (max (Real.sqrt (1 - Δ_A ^ 2) - relRes A E hAp x_star * Δ_A) 0) ^ 2 ≤
        rayleighLambda A E x_star / rayleighLambda A E x' ∧
      rayleighLambda A E x' ≤
        rayleighLambda A E x_star +
          t_eig * (rayleighLambda A E x - rayleighLambda A E x_star) := by
  set lam_s := rayleighLambda A E x_star; set lam_x := rayleighLambda A E x
  set denom := lam_s + t_eig * (lam_x - lam_s)
  have hlams_pos : 0 < lam_s := rayleighLambda_pos hAp hEp hx_star
  have hdenom_pos : 0 < denom := by linarith [mul_nonneg (le_of_lt ht.1) (sub_nonneg.mpr hlam_le)]
  have hrhs_pos : 0 < Real.sqrt (lam_s / denom) := Real.sqrt_pos.mpr (div_pos hlams_pos hdenom_pos)
  have hdiff_pos : 0 < Real.sqrt (1 - Δ_A ^ 2) - relRes A E hAp x_star * Δ_A :=
    lt_of_lt_of_le hrhs_pos hDeltaA
  have hΔ_lt1 : Δ_A < 1 := by
    have hsqrt_pos : 0 < Real.sqrt (1 - Δ_A ^ 2) := by
      linarith [mul_nonneg (relRes_nonneg A E hAp x_star) (le_of_lt hΔ)]
    nlinarith [Real.sqrt_pos.mp hsqrt_pos]
  have hs1c : 0 < Real.sqrt (1 + c) := Real.sqrt_pos.mpr (by linarith)
  have hdistA : aNorm A (x' - x_star) ≤ Δ_A * aNorm A x_star := by
    have h1 := le_trans (aNorm_le_of_specEquiv (le_of_lt hc) hup (x' - x_star))
      (mul_le_mul_of_nonneg_left (le_trans htrunc hη_in) (le_of_lt hs1c))
    rwa [mul_div_cancel₀ _ (ne_of_gt hs1c)] at h1
  have hx' : x' ≠ 0 := fun h0 ↦ by
    rw [h0, zero_sub, aNorm_neg A] at hdistA; nlinarith [aNorm_pos hAp hx_star]
  have hri := rayleighLambda_div_ge_of_aNorm_sub_le hAs hAp hEs hEp hx_star hx'
    ⟨le_of_lt hΔ, le_of_lt hΔ_lt1⟩ hdistA
  refine ⟨hx', hri, ?_⟩
  rw [max_eq_left (le_of_lt hdiff_pos)] at hri
  have hsq : lam_s / denom ≤ (Real.sqrt (1 - Δ_A ^ 2) - relRes A E hAp x_star * Δ_A) ^ 2 := by
    have hpow := pow_le_pow_left₀ (le_of_lt hrhs_pos) hDeltaA 2
    rwa [Real.sq_sqrt (div_nonneg (le_of_lt hlams_pos) (le_of_lt hdenom_pos))] at hpow
  have hdiv : lam_s / denom ≤ lam_s / rayleighLambda A E x' := le_trans hsq hri
  rw [div_le_div_iff₀ hdenom_pos (rayleighLambda_pos hAp hEp hx')] at hdiv; nlinarith

end InnerProduct

section NormedAdaptive

variable {V : Type*} [NormedAddCommGroup V]

/-! ### 3. Adaptive residual summation and finite termination -/

private theorem fin_sum_Ico_succ {α : Type*} [AddCommMonoid α] {J J₀ k : ℕ}
    (hk : J₀ ≤ k) (hkJ : k < J) (f : Fin J → α) :
    ∑ j : Fin J, (if J₀ ≤ j.1 ∧ j.1 < k + 1 then f j else 0) =
      (∑ j : Fin J, (if J₀ ≤ j.1 ∧ j.1 < k then f j else 0)) + f ⟨k, hkJ⟩ := by
  let jk : Fin J := ⟨k, hkJ⟩
  rw [show f jk = ∑ j : Fin J, if j = jk then f j else 0 by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j = jk
  · subst hjk; simp [jk, hk]
  · have : j.1 < k + 1 ↔ j.1 < k := by have : j.1 ≠ k := fun h ↦ hjk (Fin.ext h); omega
    simp only [hjk, ↓reduceIte, add_zero, this]

/-- Error bound for adaptive truncated residual summation with omitted tail, intermediate
truncations, and final truncation. -/
theorem truncated_sum_error_le {J J₀ : ℕ} (hJ₀ : J₀ ≤ J) (s : Fin J → V) (ε : Fin J → ℝ)
    (y : ℕ → V) (r_η : V) {η_res : ℝ} (hy0 : y J₀ = 0)
    (homit : ∑ j : Fin J, (if j.1 < J₀ then ‖s j‖ else 0) ≤ η_res / 3)
    (hstep : ∀ j : Fin J, J₀ ≤ j.1 → ‖y (j.1 + 1) - (y j.1 + s j)‖ ≤ ε j)
    (hεsum : ∑ j : Fin J, (if J₀ ≤ j.1 then ε j else 0) ≤ η_res / 3)
    (hfinal : ‖r_η - y J‖ ≤ η_res / 3) : ‖r_η - ∑ j : Fin J, s j‖ ≤ η_res := by
  let S_Ico : ℕ → V := fun m ↦ ∑ j : Fin J, if J₀ ≤ j.1 ∧ j.1 < m then s j else 0
  let E_Ico : ℕ → ℝ := fun m ↦ ∑ j : Fin J, if J₀ ≤ j.1 ∧ j.1 < m then ε j else 0
  have hind : ∀ m : ℕ, J₀ ≤ m → m ≤ J → ‖y m - S_Ico m‖ ≤ E_Ico m := by
    intro m hm0 hmJ
    induction m, hm0 using Nat.le_induction with
    | base =>
      have h1 : ∀ j : Fin J, ¬(J₀ ≤ j.1 ∧ j.1 < J₀) := fun j h ↦ Nat.not_lt.mpr h.1 h.2
      simp [S_Ico, E_Ico, hy0, h1]
    | succ k hk ih =>
      have hkJ : k < J := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hmJ
      dsimp only [S_Ico, E_Ico] at ih ⊢
      rw [fin_sum_Ico_succ hk hkJ s, fin_sum_Ico_succ hk hkJ ε,
        show y (k + 1) - (S_Ico k + s ⟨k, hkJ⟩) = (y (k + 1) - (y k + s ⟨k, hkJ⟩)) +
          (y k - S_Ico k) by abel]
      linarith [norm_add_le (y (k + 1) - (y k + s ⟨k, hkJ⟩)) (y k - S_Ico k),
        hstep ⟨k, hkJ⟩ hk, ih (le_of_lt hkJ)]
  have hmid : ‖y J - ∑ j : Fin J, if J₀ ≤ j.1 then s j else 0‖ ≤
      ∑ j : Fin J, if J₀ ≤ j.1 then ε j else 0 := by
    simpa [S_Ico, E_Ico, Fin.is_lt] using hind J hJ₀ le_rfl
  let S_lo : V := ∑ j : Fin J, if j.1 < J₀ then s j else 0
  let S_hi : V := ∑ j : Fin J, if J₀ ≤ j.1 then s j else 0
  have hsum_split : ∑ j : Fin J, s j = S_lo + S_hi := by
    dsimp only [S_lo, S_hi]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases h : j.1 < J₀ <;> [simp [h, Nat.not_le.mpr h]; simp [h, Nat.le_of_not_lt h]]
  have hnorm_omit : ‖S_lo‖ ≤ η_res / 3 := le_trans (norm_sum_le _ _) (by
    rwa [show ∑ j : Fin J, ‖if j.1 < J₀ then s j else 0‖ =
      ∑ j : Fin J, if j.1 < J₀ then ‖s j‖ else 0 from
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp])
  rw [show r_η - ∑ j : Fin J, s j = (r_η - y J) + (y J - S_hi) - S_lo by rw [hsum_split]; abel]
  linarith [norm_sub_le ((r_η - y J) + (y J - S_hi)) S_lo, norm_add_le (r_η - y J) (y J - S_hi),
    hfinal, hmid, hεsum, hnorm_omit]

/-- Proportional intermediate tolerance allocation `ε_j = η_res ‖s_j‖ / (3 ∑_{i ≥ J₀} ‖s_i‖)` sums
to at most `η_res / 3`. -/
theorem adaptive_res_tol_sum_le {J J₀ : ℕ} (s : Fin J → V) {η_res : ℝ} (hη : 0 ≤ η_res) :
    let S_rem := ∑ i : Fin J, if J₀ ≤ i.1 then ‖s i‖ else 0
    ∑ j : Fin J, (if J₀ ≤ j.1 then η_res * ‖s j‖ / (3 * S_rem) else 0) ≤ η_res / 3 := by
  intro S_rem
  by_cases hS : S_rem = 0
  · simp [hS]; linarith
  · have hsum_eq : ∑ j : Fin J, (if J₀ ≤ j.1 then η_res * ‖s j‖ / (3 * S_rem) else 0) =
        η_res / (3 * S_rem) * S_rem := by
      conv_rhs => dsimp only [S_rem]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hsum_eq, show η_res / (3 * S_rem) * S_rem = η_res / 3 by field_simp [hS]]

/-- Initial residual tolerance upper bound from the triangle inequality. -/
theorem initial_eta_res_bound {J : ℕ} (s : Fin J → V) {ζ_res : ℝ} (hζ : 0 ≤ ζ_res) :
    let η₀ := (4 / 5 : ℝ) * ζ_res * ∑ j : Fin J, ‖s j‖
    ζ_res * ‖∑ j : Fin J, s j‖ ≤ (5 / 4 : ℝ) * η₀ := by
  intro η₀; rw [show (5 / 4 : ℝ) * η₀ = ζ_res * ∑ j : Fin J, ‖s j‖ by dsimp [η₀]; ring]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hζ

/-- Residual acceptance criterion and two-sided residual norm estimates. -/
theorem res_accept_bounds {r r_η : V} {η_res ζ_res : ℝ} (hζ : 0 < ζ_res)
    (herr : ‖r_η - r‖ ≤ η_res) :
    ‖r_η‖ - η_res ≤ ‖r‖ ∧ ‖r‖ ≤ ‖r_η‖ + η_res ∧
      (η_res ≤ ζ_res * (‖r_η‖ - η_res) ↔ (1 + ζ_res⁻¹) * η_res ≤ ‖r_η‖) ∧
      ((1 + ζ_res⁻¹) * η_res ≤ ‖r_η‖ → η_res ≤ ζ_res * ‖r‖) := by
  have hlow : ‖r_η‖ - η_res ≤ ‖r‖ := by
    have : ‖r_η‖ ≤ ‖r_η - r‖ + ‖r‖ := by simpa using norm_add_le (r_η - r) r
    linarith
  have hup : ‖r‖ ≤ ‖r_η‖ + η_res := by
    have htri := norm_sub_le r_η (r_η - r); rw [sub_sub_cancel] at htri; linarith
  have hiff : η_res ≤ ζ_res * (‖r_η‖ - η_res) ↔ (1 + ζ_res⁻¹) * η_res ≤ ‖r_η‖ := by
    have : (1 + ζ_res⁻¹) * η_res * ζ_res = ζ_res * η_res + η_res := by field_simp [ne_of_gt hζ]
    constructor <;> intro h <;> nlinarith
  exact ⟨hlow, hup, hiff, fun hacc ↦ le_trans (hiff.mpr hacc)
    (mul_le_mul_of_nonneg_left hlow (le_of_lt hζ))⟩

/-- Finite termination of the `(4/5)`-shrinking adaptive residual loop whenever `r ≠ 0`. -/
theorem adaptive_res_loop_terminates {r : V} (hr : r ≠ 0) {η₀ ζ_res : ℝ}
    (hη₀ : 0 < η₀) (hζ : 0 < ζ_res) (r_approx : ℝ → V)
    (happrox : ∀ η : ℝ, 0 < η → ‖r_approx η - r‖ ≤ η) :
    ∃ k : ℕ, (1 + ζ_res⁻¹) * ((4 / 5 : ℝ) ^ k * η₀) ≤ ‖r_approx ((4 / 5 : ℝ) ^ k * η₀)‖ := by
  have hden : 0 < (2 + ζ_res⁻¹) * η₀ := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (norm_pos_iff.mpr hr) hden)
    (by norm_num : (4 / 5 : ℝ) < 1)
  refine ⟨k, ?_⟩
  set η_k := (4 / 5 : ℝ) ^ k * η₀
  have herr := happrox η_k (by positivity)
  have htri := norm_sub_le (r_approx η_k) (r_approx η_k - r); rw [sub_sub_cancel] at htri
  have hmul : (2 + ζ_res⁻¹) * η_k < ‖r‖ := by
    have := (lt_div_iff₀ hden).mp hk; dsimp only [η_k]; linarith
  linarith

end NormedAdaptive

end
end

end Papers.arxiv_2604_16118
