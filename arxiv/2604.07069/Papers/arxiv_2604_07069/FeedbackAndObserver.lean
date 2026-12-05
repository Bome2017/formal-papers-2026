module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Zakwan, Vaibhav Gupta, Alireza
   Karimi, Efe C. Balta, Giancarlo Ferrari-Trecate, "Controller Design for Structured
   State-space Models via Contraction Theory", arXiv:2604.07069 (v1),
   https://arxiv.org/abs/2604.07069. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2604_07069.Defs

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# State-Feedback Controller and State Observer LMIs for Structured State-Space Models

Formalization of the state-feedback controller synthesis (`thm:state_fbk`), the Luenberger-like
state observer design (`thm:observer_design`), their complete LMI proof chains, repaired
incremental-disk stability and contraction guarantees, and exact counterexamples demonstrating why
plain bi-Lipschitzness without the incremental disk condition is insufficient, under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2604.07069».stateFeedbackLMIMatrix`,
  `Papers.«arxiv-2604.07069».StateFeedbackLMIFeasible`,
  `Papers.«arxiv-2604.07069».stateFeedbackGain`:
  the `3 × 3` block state-feedback LMI (`eq:state_fbk_LMI`) and gain `K = X Y⁻¹`.
- `Papers.«arxiv-2604.07069».StateFeedbackLMIFeasible.posDef_uncertain_block`,
  `Papers.«arxiv-2604.07069».StateFeedbackLMIFeasible.posDef_dual_contraction`,
  `Papers.«arxiv-2604.07069».StateFeedbackLMIFeasible.posDef_primal_contraction`,
  `Papers.«arxiv-2604.07069».StateFeedbackLMIFeasible.isContractingOn`,
  `Papers.«arxiv-2604.07069».StateFeedbackLMIFeasible.quad_decay_step`,
  `Papers.«arxiv-2604.07069».StateFeedbackLMIFeasible.exp_stability_origin`:
  intermediate LMI reduction chain, differential contraction in metric `P⁻¹`, one-step quadratic
  Lyapunov decay, and global exponential stability under `IncrementalDiskBound`.
- `Papers.«arxiv-2604.07069».state_fbk_biLipschitz_counterexample_dim1`,
  `Papers.«arxiv-2604.07069».state_fbk_biLipschitz_counterexample_rot2`:
  smooth `(1, 1)`-bi-Lipschitz counterexamples in dimensions 1 and 2 (including an
  orientation-preserving rotation with determinant `+1`) where `StateFeedbackLMIFeasible` holds yet
  closed-loop trajectories diverge exponentially.
- `Papers.«arxiv-2604.07069».observerStep`,
  `Papers.«arxiv-2604.07069».observerTraj`,
  `Papers.«arxiv-2604.07069».observer_correct`:
  Luenberger-like SSM observer (`eq:proposed_observer`) and unconditional observer correctness.
- `Papers.«arxiv-2604.07069».stateObserverLMIMatrix`,
  `Papers.«arxiv-2604.07069».StateObserverLMIFeasible`,
  `Papers.«arxiv-2604.07069».stateObserverGain`,
  `Papers.«arxiv-2604.07069».StateObserverLMIFeasible.posDef_observer_contraction`,
  `Papers.«arxiv-2604.07069».StateObserverLMIFeasible.error_quad_decay_step`,
  `Papers.«arxiv-2604.07069».StateObserverLMIFeasible.exp_error_convergence`,
  `Papers.«arxiv-2604.07069».observer_design_biLipschitz_counterexample_dim1`:
  the `3 × 3` block state-observer LMI (`eq:state_obs_LMI`), gain `L = U⁻¹ V`, differential
  contraction and global exponential convergence of the estimation error in metric `Q` under
  `IncrementalDiskBound`, and a 1D smooth bi-Lipschitz counterexample.

## Source correspondence

- `content/main_results.tex:76-231`: State-feedback controller LMI (`eq:state_fbk_LMI`),
  `thm:state_fbk`, and proof chain (`eq:state_fbk_base_LMI`, `eq:state_fbk_general_LMI`).
- `content/main_results.tex:332-411`: Luenberger-like observer (`eq:proposed_observer`),
  state observer LMI (`eq:state_obs_LMI`), and `thm:observer_design`.
-/

public section

namespace Papers.arxiv_2604_07069

open Matrix
open scoped MatrixOrder Topology ContDiff

/-! ### Private Block-Matrix and Quadratic-Form Helpers -/

section PrivateHelpers

private theorem sumElim_dotProduct_sumElim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a c : ι₁ → ℝ) (b d : ι₂ → ℝ) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

private theorem fromBlocks_quad_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M₁₁ : Matrix ι₁ ι₁ ℝ) (M₁₂ : Matrix ι₁ ι₂ ℝ)
    (M₂₁ : Matrix ι₂ ι₁ ℝ) (M₂₂ : Matrix ι₂ ι₂ ℝ)
    (v₁ : ι₁ → ℝ) (v₂ : ι₂ → ℝ) :
    Sum.elim v₁ v₂ ⬝ᵥ (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ *ᵥ Sum.elim v₁ v₂) =
      v₁ ⬝ᵥ (M₁₁ *ᵥ v₁) + v₁ ⬝ᵥ (M₁₂ *ᵥ v₂) +
        v₂ ⬝ᵥ (M₂₁ *ᵥ v₁) + v₂ ⬝ᵥ (M₂₂ *ᵥ v₂) := by
  rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add]
  ring

private theorem dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, pow_two]

open scoped Matrix.Norms.L2Operator in
private theorem l2OpNorm_mulVec_dot_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {Δ : Matrix ι₁ ι₂ ℝ} (hΔ : ‖Δ‖ ≤ 1) (v : ι₂ → ℝ) :
    (Δ *ᵥ v) ⬝ᵥ (Δ *ᵥ v) ≤ v ⬝ᵥ v := by
  rw [dotProduct_self_eq_norm_sq, dotProduct_self_eq_norm_sq]
  have hbound : ‖WithLp.toLp 2 (Δ *ᵥ v)‖ ≤ ‖Δ‖ * ‖WithLp.toLp 2 v‖ := by
    change ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Δ (WithLp.toLp 2 v)‖ ≤ _
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm _ _
  have hle1 : ‖WithLp.toLp 2 (Δ *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ :=
    hbound.trans (by nlinarith [norm_nonneg (WithLp.toLp 2 v)])
  exact pow_le_pow_left₀ (norm_nonneg _) hle1 2

private theorem dotProduct_self_nonneg_real {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ v := by
  rw [dotProduct_self_eq_norm_sq]
  positivity

private theorem exp_norm_bound_of_quad_decay {ιx : Type*} [Fintype ιx]
    {M : Matrix ιx ιx ℝ} (hM : M.PosDef) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {e : ℕ → EuclideanSpace ℝ ιx}
    (hstep : ∀ k, (e (k + 1)).ofLp ⬝ᵥ (M *ᵥ (e (k + 1)).ofLp) ≤
      (1 - ρ) * ((e k).ofLp ⬝ᵥ (M *ᵥ (e k).ofLp))) :
    ∃ cLo cHi : ℝ, 0 < cLo ∧ cLo ≤ cHi ∧
      ∀ k : ℕ, ‖e k‖ ≤ Real.sqrt (cHi / cLo) * (Real.sqrt (1 - ρ)) ^ k * ‖e 0‖ := by
  obtain ⟨cLo, cHi, hcLo, hcLo_le, hquad⟩ := exists_posDef_quad_bounds hM
  refine ⟨cLo, cHi, hcLo, hcLo_le, fun k ↦ ?_⟩
  have h1ρ : 0 ≤ 1 - ρ := by linarith [hρ.2]
  have hind : ∀ n, (e n).ofLp ⬝ᵥ (M *ᵥ (e n).ofLp) ≤
      (1 - ρ) ^ n * ((e 0).ofLp ⬝ᵥ (M *ᵥ (e 0).ofLp)) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      calc
        (e (m + 1)).ofLp ⬝ᵥ (M *ᵥ (e (m + 1)).ofLp)
          ≤ (1 - ρ) * ((e m).ofLp ⬝ᵥ (M *ᵥ (e m).ofLp)) := hstep m
        _ ≤ (1 - ρ) * ((1 - ρ) ^ m * ((e 0).ofLp ⬝ᵥ (M *ᵥ (e 0).ofLp))) :=
            mul_le_mul_of_nonneg_left ih h1ρ
        _ = (1 - ρ) ^ (m + 1) * ((e 0).ofLp ⬝ᵥ (M *ᵥ (e 0).ofLp)) := by
            rw [pow_succ']
            ring
  have hsq : cLo * ‖e k‖ ^ 2 ≤ (1 - ρ) ^ k * (cHi * ‖e 0‖ ^ 2) :=
    (hquad (e k)).1.trans ((hind k).trans
      (mul_le_mul_of_nonneg_left (hquad (e 0)).2 (pow_nonneg h1ρ k)))
  have hdiv : ‖e k‖ ^ 2 ≤ (cHi / cLo) * (1 - ρ) ^ k * ‖e 0‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hcLo]
    linarith
  have hrhs_eq :
      (Real.sqrt (cHi / cLo) * (Real.sqrt (1 - ρ)) ^ k * ‖e 0‖) ^ 2 =
        (cHi / cLo) * (1 - ρ) ^ k * ‖e 0‖ ^ 2 := by
    have hcHi : 0 ≤ cHi := hcLo.le.trans hcLo_le
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hcHi hcLo.le), ← pow_mul, mul_comm k 2,
      pow_mul, Real.sq_sqrt h1ρ]
  have hsq2 : ‖e k‖ ^ 2 ≤ (Real.sqrt (cHi / cLo) * (Real.sqrt (1 - ρ)) ^ k * ‖e 0‖) ^ 2 := by
    rw [hrhs_eq]
    exact hdiv
  have hrhs_nn : 0 ≤ Real.sqrt (cHi / cLo) * (Real.sqrt (1 - ρ)) ^ k * ‖e 0‖ := by positivity
  nlinarith [norm_nonneg (e k), hrhs_nn, hsq2]

private theorem posDef_diag_three_blocks {ιx ιu : Type*} [Finite ιx] [Finite ιu]
    [DecidableEq ιx] [DecidableEq ιu]
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (fromBlocks (fromBlocks (a • (1 : Matrix ιx ιx ℝ)) 0 0 (b • (1 : Matrix ιx ιx ℝ)))
      (fromRows (0 : Matrix ιx ιu ℝ) (0 : Matrix ιx ιu ℝ))
      (fromCols (0 : Matrix ιu ιx ℝ) (0 : Matrix ιu ιx ℝ))
      (c • (1 : Matrix ιu ιu ℝ))).PosDef := by
  let _instX : Fintype ιx := Fintype.ofFinite ιx
  let _instU : Fintype ιu := Fintype.ofFinite ιu
  have hsymm :
      (fromBlocks (fromBlocks (a • (1 : Matrix ιx ιx ℝ)) 0 0 (b • (1 : Matrix ιx ιx ℝ)))
        (fromRows (0 : Matrix ιx ιu ℝ) (0 : Matrix ιx ιu ℝ))
        (fromCols (0 : Matrix ιu ιx ℝ) (0 : Matrix ιu ιx ℝ))
        (c • (1 : Matrix ιu ιu ℝ))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose, Matrix.transpose_fromCols,
      Matrix.transpose_fromRows]
    simp [Matrix.transpose_smul]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun z hz ↦ ?_
  let z₁ : ιx → ℝ := z ∘ Sum.inl ∘ Sum.inl
  let z₂ : ιx → ℝ := z ∘ Sum.inl ∘ Sum.inr
  let z₃ : ιu → ℝ := z ∘ Sum.inr
  have hz_eq : z = Sum.elim (Sum.elim z₁ z₂) z₃ := by
    ext i
    rcases i with (a | b) | c <;> rfl
  rw [hz_eq, star_trivial, fromBlocks_quad_eq, fromBlocks_quad_eq]
  simp only [Matrix.fromRows_zero, Matrix.fromCols_zero, zero_mulVec, dotProduct_zero,
    smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, add_zero]
  have hnn1 : 0 ≤ z₁ ⬝ᵥ z₁ := dotProduct_self_nonneg_real z₁
  have hnn2 : 0 ≤ z₂ ⬝ᵥ z₂ := dotProduct_self_nonneg_real z₂
  have hnn3 : 0 ≤ z₃ ⬝ᵥ z₃ := dotProduct_self_nonneg_real z₃
  have hne : z₁ ≠ 0 ∨ z₂ ≠ 0 ∨ z₃ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hz
    rw [hz_eq, hall.1, hall.2.1, hall.2.2]
    ext i
    rcases i with (a | b) | c <;> rfl
  rcases hne with h1 | h2 | h3
  · have hp : 0 < z₁ ⬝ᵥ z₁ := by
      rw [dotProduct_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ h1 (congrArg WithLp.ofLp h))
    nlinarith
  · have hp : 0 < z₂ ⬝ᵥ z₂ := by
      rw [dotProduct_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ h2 (congrArg WithLp.ofLp h))
    nlinarith
  · have hp : 0 < z₃ ⬝ᵥ z₃ := by
      rw [dotProduct_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ h3 (congrArg WithLp.ofLp h))
    nlinarith

private theorem scalar_counterexample_blocks_eq {ι : Type*} [Fintype ι] [DecidableEq ι] :
    let A : Matrix ι ι ℝ := (9 / 10 : ℝ) • 1
    let B : Matrix ι ι ℝ := 1
    let P : Matrix ι ι ℝ := (10 : ℝ) • 1
    let Y : Matrix ι ι ℝ := (6 : ℝ) • 1
    let X : Matrix ι ι ℝ := (-(27 / 5) : ℝ) • 1
    (1 - (1 / 10 : ℝ)) • P - (1 : ℝ) • (B * Bᵀ) = (8 : ℝ) • 1 ∧
      A * Y + ((1 + 1) / 2 : ℝ) • (B * X) = 0 ∧
      Yᵀ + Y - P = (2 : ℝ) • 1 ∧
      X * Y⁻¹ = (-(9 / 10) : ℝ) • 1 := by
  intro A B P Y X
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [B, P]
    simp only [Matrix.transpose_one, Matrix.mul_one, one_smul, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · dsimp only [A, B, Y, X]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  · dsimp only [P, Y]
    simp only [Matrix.transpose_smul, Matrix.transpose_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · have hYinv : Y⁻¹ = ((1 / 6 : ℝ) • (1 : Matrix ι ι ℝ)) :=
      Matrix.inv_eq_right_inv (by
        dsimp only [Y]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
        norm_num)
    dsimp only [X]
    rw [hYinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
    norm_num

end PrivateHelpers

/-! ### State-Feedback Controller LMI and Proof Chain -/

section StateFeedback

/-- The `3 × 3` symmetric block LMI matrix of `eq:state_fbk_LMI` (`thm:state_fbk`), with
$\alpha_u = (\nu_u + \mu_u)/2$ and $\beta_u = (\nu_u - \mu_u)/2$:
`(1,1) = (1 - ρ_c) P - σ B Bᵀ`, `(1,2) = A Y + α_u B X`, `(1,3) = 0`,
`(2,2) = Yᵀ + Y - P`, `(2,3) = β_u Xᵀ`, `(3,3) = σ I`. -/
noncomputable def stateFeedbackLMIMatrix {ιx ιu : Type*} [Fintype ιx] [Fintype ιu]
    [DecidableEq ιu] (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (P Y : Matrix ιx ιx ℝ) (X : Matrix ιu ιx ℝ)
    (μ_u ν_u σ ρ_c : ℝ) : Matrix ((ιx ⊕ ιx) ⊕ ιu) ((ιx ⊕ ιx) ⊕ ιu) ℝ :=
  let α_u : ℝ := (ν_u + μ_u) / 2
  let β_u : ℝ := (ν_u - μ_u) / 2
  let M₁₂ : Matrix ιx ιx ℝ := A * Y + α_u • (B * X)
  fromBlocks
    (fromBlocks ((1 - ρ_c) • P - σ • (B * Bᵀ)) M₁₂ M₁₂ᵀ (Yᵀ + Y - P))
    (fromRows (0 : Matrix ιx ιu ℝ) (β_u • Xᵀ))
    (fromCols (0 : Matrix ιu ιx ℝ) (β_u • X))
    (σ • (1 : Matrix ιu ιu ℝ))

/-- Definitional expansion of `stateFeedbackLMIMatrix`. -/
theorem stateFeedbackLMIMatrix_def {ιx ιu : Type*} [Fintype ιx] [Fintype ιu]
    [DecidableEq ιu] (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (P Y : Matrix ιx ιx ℝ) (X : Matrix ιu ιx ℝ)
    (μ_u ν_u σ ρ_c : ℝ) :
    stateFeedbackLMIMatrix A B P Y X μ_u ν_u σ ρ_c =
      let α_u : ℝ := (ν_u + μ_u) / 2
      let β_u : ℝ := (ν_u - μ_u) / 2
      let M₁₂ : Matrix ιx ιx ℝ := A * Y + α_u • (B * X)
      fromBlocks
        (fromBlocks ((1 - ρ_c) • P - σ • (B * Bᵀ)) M₁₂ M₁₂ᵀ (Yᵀ + Y - P))
        (fromRows (0 : Matrix ιx ιu ℝ) (β_u • Xᵀ))
        (fromCols (0 : Matrix ιu ιx ℝ) (β_u • X))
        (σ • (1 : Matrix ιu ιu ℝ)) := by
  rfl

/-- Feasibility of the state-feedback LMI (`thm:state_fbk`, `eq:state_fbk_LMI`):
`P ≻ 0`, `0 < σ`, `ρ_c ∈ (0, 1)`, and `stateFeedbackLMIMatrix A B P Y X μ_u ν_u σ ρ_c ≻ 0`. -/
def StateFeedbackLMIFeasible {ιx ιu : Type*} [Fintype ιx] [Fintype ιu]
    [DecidableEq ιu] (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (P Y : Matrix ιx ιx ℝ) (X : Matrix ιu ιx ℝ)
    (μ_u ν_u σ ρ_c : ℝ) : Prop :=
  P.PosDef ∧ 0 < σ ∧ ρ_c ∈ Set.Ioo (0 : ℝ) 1 ∧
    (stateFeedbackLMIMatrix A B P Y X μ_u ν_u σ ρ_c).PosDef

/-- Definitional expansion of `StateFeedbackLMIFeasible`. -/
theorem stateFeedbackLMIFeasible_def {ιx ιu : Type*} [Fintype ιx] [Fintype ιu]
    [DecidableEq ιu] (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (P Y : Matrix ιx ιx ℝ) (X : Matrix ιu ιx ℝ)
    (μ_u ν_u σ ρ_c : ℝ) :
    StateFeedbackLMIFeasible A B P Y X μ_u ν_u σ ρ_c =
      (P.PosDef ∧ 0 < σ ∧ ρ_c ∈ Set.Ioo (0 : ℝ) 1 ∧
        (stateFeedbackLMIMatrix A B P Y X μ_u ν_u σ ρ_c).PosDef) := by
  rfl

/-- Unfolding equivalence for `StateFeedbackLMIFeasible`. -/
@[simp, grind =]
theorem stateFeedbackLMIFeasible_iff {ιx ιu : Type*} [Fintype ιx] [Fintype ιu]
    [DecidableEq ιu] (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (P Y : Matrix ιx ιx ℝ) (X : Matrix ιu ιx ℝ)
    (μ_u ν_u σ ρ_c : ℝ) :
    StateFeedbackLMIFeasible A B P Y X μ_u ν_u σ ρ_c ↔
      P.PosDef ∧ 0 < σ ∧ ρ_c ∈ Set.Ioo (0 : ℝ) 1 ∧
        (stateFeedbackLMIMatrix A B P Y X μ_u ν_u σ ρ_c).PosDef :=
  Iff.rfl

/-- Stabilizing state-feedback gain `K = X Y⁻¹` extracted from a feasible LMI solution `(Y, X)`. -/
noncomputable def stateFeedbackGain {ιx ιu : Type*} [Fintype ιx] [DecidableEq ιx]
    (Y : Matrix ιx ιx ℝ) (X : Matrix ιu ιx ℝ) : Matrix ιu ιx ℝ :=
  X * Y⁻¹

/-- Definitional formula for `stateFeedbackGain`. -/
theorem stateFeedbackGain_def {ιx ιu : Type*} [Fintype ιx] [DecidableEq ιx]
    (Y : Matrix ιx ιx ℝ) (X : Matrix ιu ιx ℝ) :
    stateFeedbackGain Y X = X * Y⁻¹ := by
  rfl

/-- Any feasible solution of `eq:state_fbk_LMI` has positive-definite `(2,2)` block `Yᵀ + Y - P`,
hence `Y` is invertible (`IsUnit Y`). -/
theorem StateFeedbackLMIFeasible.isUnit_Y {ιx ιu : Type*} [Fintype ιx] [Fintype ιu]
    [DecidableEq ιx] [DecidableEq ιu]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {P Y : Matrix ιx ιx ℝ} {X : Matrix ιu ιx ℝ} {μ_u ν_u σ ρ_c : ℝ}
    (hLMI : StateFeedbackLMIFeasible A B P Y X μ_u ν_u σ ρ_c) :
    IsUnit Y := by
  obtain ⟨hP, _, _, hM⟩ := hLMI
  have hPT : Pᵀ = P := hP.isHermitian.eq
  have hYsymm : (Yᵀ + Y - P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_transpose, hPT]
    abel
  have hYpos : (Yᵀ + Y - P).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hYsymm fun v hv ↦ ?_
    let z : (ιx ⊕ ιx) ⊕ ιu → ℝ := Sum.elim (Sum.elim 0 v) 0
    have hz : z ≠ 0 := fun h0 ↦ hv (by
      ext i
      exact congrFun h0 (Sum.inl (Sum.inr i)))
    have hpos := hM.dotProduct_mulVec_pos hz
    rw [stateFeedbackLMIMatrix_def] at hpos
    dsimp only [z] at hpos
    rw [star_trivial, fromBlocks_quad_eq, fromBlocks_quad_eq] at hpos
    rw [star_trivial]
    simpa only [zero_dotProduct, dotProduct_zero, mulVec_zero, add_zero, zero_add] using hpos
  exact isUnit_of_add_transpose_sub_posDef hP hYpos

/-- Recovery identity `K * Y = X` for the state-feedback gain `K = X Y⁻¹`. -/
theorem StateFeedbackLMIFeasible.gain_mul_Y {ιx ιu : Type*} [Fintype ιx] [Fintype ιu]
    [DecidableEq ιx] [DecidableEq ιu]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {P Y : Matrix ιx ιx ℝ} {X : Matrix ιu ιx ℝ} {μ_u ν_u σ ρ_c : ℝ}
    (hLMI : StateFeedbackLMIFeasible A B P Y X μ_u ν_u σ ρ_c) :
    stateFeedbackGain Y X * Y = X := by
  rw [stateFeedbackGain_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Y).mp hLMI.isUnit_Y), Matrix.mul_one]

open scoped Matrix.Norms.L2Operator in
/-- Intermediate uncertain-LMI step (`content/main_results.tex:173-179`): feasibility of the
`3 × 3` LMI `eq:state_fbk_LMI` implies positive definiteness of the `2 × 2` uncertain LMI for
every `Δ : Matrix ιu ιu ℝ` with `‖Δ‖ ≤ 1`. -/
theorem StateFeedbackLMIFeasible.posDef_uncertain_block {ιx ιu : Type*} [Fintype ιx] [Fintype ιu]
    [DecidableEq ιu]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {P Y : Matrix ιx ιx ℝ} {X : Matrix ιu ιx ℝ} {μ_u ν_u σ ρ_c : ℝ}
    (hLMI : StateFeedbackLMIFeasible A B P Y X μ_u ν_u σ ρ_c)
    {Δ : Matrix ιu ιu ℝ} (hΔ : ‖Δ‖ ≤ 1) :
    let α_u : ℝ := (ν_u + μ_u) / 2
    let β_u : ℝ := (ν_u - μ_u) / 2
    let MΔ : Matrix ιx ιx ℝ := A * Y + B * (α_u • 1 + β_u • Δ) * X
    (fromBlocks ((1 - ρ_c) • P) MΔ MΔᵀ (Yᵀ + Y - P)).PosDef := by
  obtain ⟨hP, hσ, _, hM⟩ := hLMI
  intro α_u β_u MΔ
  have hPT : Pᵀ = P := hP.isHermitian.eq
  have hsymm : (fromBlocks ((1 - ρ_c) • P) MΔ MΔᵀ (Yᵀ + Y - P)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, Matrix.transpose_smul, hPT, Matrix.transpose_transpose]
    congr 1
    rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_transpose, hPT]
    abel
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun w hw ↦ ?_
  let z₁ : ιx → ℝ := w ∘ Sum.inl
  let z₂ : ιx → ℝ := w ∘ Sum.inr
  let z₃ : ιu → ℝ := Δᵀ *ᵥ (Bᵀ *ᵥ z₁)
  let z : (ιx ⊕ ιx) ⊕ ιu → ℝ := Sum.elim (Sum.elim z₁ z₂) z₃
  have hw_eq : w = Sum.elim z₁ z₂ := (Sum.elim_comp_inl_inr w).symm
  have hz : z ≠ 0 := fun h0 ↦ hw (by
    ext i
    cases i with
    | inl a => exact congrFun h0 (Sum.inl (Sum.inl a))
    | inr b => exact congrFun h0 (Sum.inl (Sum.inr b)))
  have hpos := hM.dotProduct_mulVec_pos hz
  rw [stateFeedbackLMIMatrix_def] at hpos
  dsimp only [z] at hpos
  rw [star_trivial, fromBlocks_quad_eq, fromBlocks_quad_eq] at hpos
  have hΔT : ‖Δᵀ‖ ≤ 1 := by simpa only [Matrix.l2_opNorm_transpose] using hΔ
  have hnorm : z₃ ⬝ᵥ z₃ ≤ (Bᵀ *ᵥ z₁) ⬝ᵥ (Bᵀ *ᵥ z₁) := l2OpNorm_mulVec_dot_le hΔT (Bᵀ *ᵥ z₁)
  have hBB : z₁ ⬝ᵥ ((B * Bᵀ) *ᵥ z₁) = (Bᵀ *ᵥ z₁) ⬝ᵥ (Bᵀ *ᵥ z₁) := by
    rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, dotProduct_comm]
  have htriple : (X *ᵥ z₂) ⬝ᵥ z₃ = z₁ ⬝ᵥ ((B * Δ * X) *ᵥ z₂) := by
    dsimp only [z₃]
    calc
      (X *ᵥ z₂) ⬝ᵥ (Δᵀ *ᵥ (Bᵀ *ᵥ z₁))
        = (Bᵀ *ᵥ z₁) ⬝ᵥ (Δ *ᵥ (X *ᵥ z₂)) := by
            rw [dotProduct_transpose_mulVec, dotProduct_comm]
      _ = z₁ ⬝ᵥ (B *ᵥ (Δ *ᵥ (X *ᵥ z₂))) := by
            rw [dotProduct_comm, dotProduct_transpose_mulVec]
      _ = z₁ ⬝ᵥ ((B * Δ * X) *ᵥ z₂) := by
            rw [mulVec_mulVec, mulVec_mulVec]
  have hcross1 : z₂ ⬝ᵥ ((β_u • Xᵀ) *ᵥ z₃) = β_u * (z₁ ⬝ᵥ ((B * Δ * X) *ᵥ z₂)) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mulVec, dotProduct_comm,
      htriple]
  have hcross2 : z₃ ⬝ᵥ ((β_u • X) *ᵥ z₂) = β_u * (z₁ ⬝ᵥ ((B * Δ * X) *ᵥ z₂)) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm, htriple]
  have hMΔ_mul : MΔ = (A * Y + α_u • (B * X)) + β_u • (B * Δ * X) := by
    dsimp only [MΔ]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, add_assoc]
  have h12 : z₁ ⬝ᵥ (MΔ *ᵥ z₂) =
      z₁ ⬝ᵥ ((A * Y + α_u • (B * X)) *ᵥ z₂) + β_u * (z₁ ⬝ᵥ ((B * Δ * X) *ᵥ z₂)) := by
    rw [hMΔ_mul, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h21 : z₂ ⬝ᵥ (MΔᵀ *ᵥ z₁) =
      z₂ ⬝ᵥ ((A * Y + α_u • (B * X))ᵀ *ᵥ z₁) + β_u * (z₁ ⬝ᵥ ((B * Δ * X) *ᵥ z₂)) := by
    rw [dotProduct_transpose_mulVec, h12]
    congr 1
    exact (dotProduct_transpose_mulVec _ z₂ z₁).symm
  have hquad_w : star w ⬝ᵥ (fromBlocks ((1 - ρ_c) • P) MΔ MΔᵀ (Yᵀ + Y - P) *ᵥ w) =
      z₁ ⬝ᵥ (((1 - ρ_c) • P) *ᵥ z₁) + z₁ ⬝ᵥ (MΔ *ᵥ z₂) +
        z₂ ⬝ᵥ (MΔᵀ *ᵥ z₁) + z₂ ⬝ᵥ ((Yᵀ + Y - P) *ᵥ z₂) := by
    rw [hw_eq, star_trivial, fromBlocks_quad_eq]
  have hpos' : 0 < z₁ ⬝ᵥ (((1 - ρ_c) • P) *ᵥ z₁) - σ * ((Bᵀ *ᵥ z₁) ⬝ᵥ (Bᵀ *ᵥ z₁)) +
      z₁ ⬝ᵥ ((A * Y + α_u • (B * X)) *ᵥ z₂) + z₂ ⬝ᵥ ((A * Y + α_u • (B * X))ᵀ *ᵥ z₁) +
      z₂ ⬝ᵥ ((Yᵀ + Y - P) *ᵥ z₂) + 2 * (β_u * (z₁ ⬝ᵥ ((B * Δ * X) *ᵥ z₂))) +
      σ * (z₃ ⬝ᵥ z₃) := by
    simp only [Matrix.fromRows_mulVec, Matrix.fromCols_mulVec_sumElim, zero_mulVec,
      sumElim_dotProduct_sumElim, dotProduct_zero, zero_add] at hpos
    rw [hcross1, hcross2] at hpos
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at hpos
    rw [hBB] at hpos
    simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  rw [hquad_w, h12, h21]
  nlinarith

open scoped Matrix.Norms.L2Operator in
/-- Congruence-transformation step (`content/main_results.tex:143-164`): with `K = X Y⁻¹` and
`A_cl = A + B (α_u I + β_u Δ) K` (`‖Δ‖ ≤ 1`), applying `T = [I  -A_cl]` to the `2 × 2` uncertain
LMI eliminates `Y` identically and yields `(1 - ρ_c) P - A_cl P A_clᵀ ≻ 0`. -/
theorem StateFeedbackLMIFeasible.posDef_dual_contraction {ιx ιu : Type*} [Fintype ιx] [Fintype ιu]
    [DecidableEq ιx] [DecidableEq ιu]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {P Y : Matrix ιx ιx ℝ} {X : Matrix ιu ιx ℝ} {μ_u ν_u σ ρ_c : ℝ}
    (hLMI : StateFeedbackLMIFeasible A B P Y X μ_u ν_u σ ρ_c)
    {Δ : Matrix ιu ιu ℝ} (hΔ : ‖Δ‖ ≤ 1) :
    let α_u : ℝ := (ν_u + μ_u) / 2
    let β_u : ℝ := (ν_u - μ_u) / 2
    let A_cl : Matrix ιx ιx ℝ := A + B * (α_u • 1 + β_u • Δ) * stateFeedbackGain Y X
    ((1 - ρ_c) • P - A_cl * P * A_clᵀ).PosDef := by
  have h2 := hLMI.posDef_uncertain_block hΔ
  have hgain := hLMI.gain_mul_Y
  obtain ⟨hP, _, _, _⟩ := hLMI
  intro α_u β_u A_cl
  dsimp only at h2
  have hPT : Pᵀ = P := hP.isHermitian.eq
  have hMΔ_eq : A * Y + B * (α_u • 1 + β_u • Δ) * X = A_cl * Y := by
    dsimp only [A_cl]
    rw [Matrix.add_mul, Matrix.mul_assoc (B * (α_u • 1 + β_u • Δ)), hgain]
  have hsymm : ((1 - ρ_c) • P - A_cl * P * A_clᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_smul, hPT, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hPT, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  let w : ιx ⊕ ιx → ℝ := Sum.elim v (-(A_clᵀ *ᵥ v))
  have hw : w ≠ 0 := fun h0 ↦ hv (by
    ext i
    exact congrFun h0 (Sum.inl i))
  have hpos := h2.dotProduct_mulVec_pos hw
  dsimp only [w] at hpos
  rw [hMΔ_eq, star_trivial, fromBlocks_quad_eq] at hpos
  let u : ιx → ℝ := A_clᵀ *ᵥ v
  have ht12 : v ⬝ᵥ ((A_cl * Y) *ᵥ (-u)) = -(u ⬝ᵥ (Y *ᵥ u)) := by
    rw [mulVec_neg, dotProduct_neg, ← mulVec_mulVec, ← dotProduct_transpose_mulVec,
      dotProduct_comm]
  have ht21 : (-u) ⬝ᵥ ((A_cl * Y)ᵀ *ᵥ v) = -(u ⬝ᵥ (Y *ᵥ u)) := by
    rw [neg_dotProduct, dotProduct_transpose_mulVec, ← mulVec_mulVec,
      ← dotProduct_transpose_mulVec, dotProduct_comm]
  have ht22 : (-u) ⬝ᵥ ((Yᵀ + Y - P) *ᵥ (-u)) = 2 * (u ⬝ᵥ (Y *ᵥ u)) - u ⬝ᵥ (P *ᵥ u) := by
    rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, sub_mulVec, add_mulVec,
      dotProduct_sub, dotProduct_add]
    have hYt : u ⬝ᵥ (Yᵀ *ᵥ u) = u ⬝ᵥ (Y *ᵥ u) := by
      rw [dotProduct_transpose_mulVec, dotProduct_comm]
    linarith
  have hAPAt : v ⬝ᵥ ((A_cl * P * A_clᵀ) *ᵥ v) = u ⬝ᵥ (P *ᵥ u) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← dotProduct_transpose_mulVec,
      dotProduct_comm]
  rw [star_trivial, sub_mulVec, dotProduct_sub, hAPAt]
  linarith [ht12, ht21, ht22]

open scoped Matrix.Norms.L2Operator in
/-- Primal contraction inequality in the metric `P⁻¹`: from `(1 - ρ_c) P - A_cl P A_clᵀ ≻ 0` and
Schur complement (`posDef_fromBlocks_schur_upper`), deduce
`(1 - ρ_c) P⁻¹ - A_clᵀ P⁻¹ A_cl ≻ 0` for every `‖Δ‖ ≤ 1`. -/
theorem StateFeedbackLMIFeasible.posDef_primal_contraction {ιx ιu : Type*}
    [Fintype ιx] [Fintype ιu] [DecidableEq ιx] [DecidableEq ιu]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {P Y : Matrix ιx ιx ℝ} {X : Matrix ιu ιx ℝ} {μ_u ν_u σ ρ_c : ℝ}
    (hLMI : StateFeedbackLMIFeasible A B P Y X μ_u ν_u σ ρ_c)
    {Δ : Matrix ιu ιu ℝ} (hΔ : ‖Δ‖ ≤ 1) :
    let α_u : ℝ := (ν_u + μ_u) / 2
    let β_u : ℝ := (ν_u - μ_u) / 2
    let A_cl : Matrix ιx ιx ℝ := A + B * (α_u • 1 + β_u • Δ) * stateFeedbackGain Y X
    ((1 - ρ_c) • P⁻¹ - A_clᵀ * P⁻¹ * A_cl).PosDef := by
  have hdual := hLMI.posDef_dual_contraction hΔ
  obtain ⟨hP, _, hρ, _⟩ := hLMI
  intro α_u β_u A_cl
  dsimp only at hdual
  have h2 := posDef_fromBlocks_schur_upper hP hdual
  have h1ρ : 0 < 1 - ρ_c := sub_pos.mpr hρ.2
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hPT : Pᵀ = P := hP.isHermitian.eq
  have hPinvT : (P⁻¹)ᵀ = P⁻¹ := hP.inv.isHermitian.eq
  have hsymm : ((1 - ρ_c) • P⁻¹ - A_clᵀ * P⁻¹ * A_cl).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_smul, hPinvT, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hPinvT, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  let z₁ : ιx → ℝ := -((1 - ρ_c)⁻¹ • (P⁻¹ *ᵥ (A_cl *ᵥ v)))
  let z₂ : ιx → ℝ := P⁻¹ *ᵥ v
  let z : ιx ⊕ ιx → ℝ := Sum.elim z₁ z₂
  have hz₂ : z₂ ≠ 0 := fun h0 ↦ hv (by
    have := congrArg (P *ᵥ ·) h0
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hPdet, one_mulVec, mulVec_zero] at this
    exact this)
  have hz : z ≠ 0 := fun h0 ↦ hz₂ (by
    ext i
    exact congrFun h0 (Sum.inr i))
  have hpos := h2.dotProduct_mulVec_pos hz
  dsimp only [z] at hpos
  rw [star_trivial, fromBlocks_quad_eq] at hpos
  have hPz₁ : P *ᵥ z₁ = -((1 - ρ_c)⁻¹ • (A_cl *ᵥ v)) := by
    dsimp only [z₁]
    rw [mulVec_neg, mulVec_smul, mulVec_mulVec, Matrix.mul_nonsing_inv _ hPdet, one_mulVec]
  have hPz₂ : P *ᵥ z₂ = v := by
    dsimp only [z₂]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hPdet, one_mulVec]
  have hq : (A_cl *ᵥ v) ⬝ᵥ (P⁻¹ *ᵥ (A_cl *ᵥ v)) = v ⬝ᵥ ((A_clᵀ * P⁻¹ * A_cl) *ᵥ v) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
      dotProduct_comm]
  have h11 : z₁ ⬝ᵥ (((1 - ρ_c) • P) *ᵥ z₁) =
      (1 - ρ_c)⁻¹ * (v ⬝ᵥ ((A_clᵀ * P⁻¹ * A_cl) *ᵥ v)) := by
    rw [smul_mulVec, hPz₁, dotProduct_smul, dotProduct_neg, dotProduct_smul]
    dsimp only [z₁]
    rw [neg_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_comm, hq]
    field_simp [h1ρ.ne']
  have h12 : z₁ ⬝ᵥ ((A_cl * P) *ᵥ z₂) =
      -((1 - ρ_c)⁻¹ * (v ⬝ᵥ ((A_clᵀ * P⁻¹ * A_cl) *ᵥ v))) := by
    rw [← mulVec_mulVec, hPz₂]
    dsimp only [z₁]
    rw [neg_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm, hq]
  have h21 : z₂ ⬝ᵥ ((P * A_clᵀ) *ᵥ z₁) =
      -((1 - ρ_c)⁻¹ * (v ⬝ᵥ ((A_clᵀ * P⁻¹ * A_cl) *ᵥ v))) := by
    rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, hPT, hPz₂, dotProduct_comm,
      dotProduct_transpose_mulVec]
    dsimp only [z₁]
    rw [neg_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm, hq]
  have h22 : z₂ ⬝ᵥ (P *ᵥ z₂) = v ⬝ᵥ (P⁻¹ *ᵥ v) := by
    rw [hPz₂, dotProduct_comm]
  have hcomb : 0 < v ⬝ᵥ (P⁻¹ *ᵥ v) - (1 - ρ_c)⁻¹ * (v ⬝ᵥ ((A_clᵀ * P⁻¹ * A_cl) *ᵥ v)) := by
    linarith [hpos, h11, h12, h21, h22]
  have hmul := mul_pos h1ρ hcomb
  rw [mul_sub, mul_inv_cancel_left₀ h1ρ.ne'] at hmul
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  exact hmul

open scoped Matrix.Norms.L2Operator in
/-- Differential contraction (`def:contraction_condition` / `thm:state_fbk`): if `Su` is
differentiable everywhere with `‖fderivMatrix Su u - α_u • 1‖ ≤ β_u`, then the closed-loop system
is globally contracting (`IsContractingOn`) on `Set.univ` with constant metric `M = P⁻¹` and rate
`ρ_c`. -/
theorem StateFeedbackLMIFeasible.isContractingOn {ιx ιu : Type*}
    [Fintype ιx] [Fintype ιu] [DecidableEq ιx] [DecidableEq ιu]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {P Y : Matrix ιx ιx ℝ} {X : Matrix ιu ιx ℝ} {μ_u ν_u σ ρ_c : ℝ}
    (hLMI : StateFeedbackLMIFeasible A B P Y X μ_u ν_u σ ρ_c)
    (hμν : μ_u ≤ ν_u)
    {Su : EuclideanSpace ℝ ιu → EuclideanSpace ℝ ιu}
    (hSu_diff : ∀ u, DifferentiableAt ℝ Su u)
    (hSu_jac : ∀ u, ‖fderivMatrix Su u - ((ν_u + μ_u) / 2) • (1 : Matrix ιu ιu ℝ)‖ ≤
      (ν_u - μ_u) / 2) :
    IsContractingOn (fun x ↦ A.toEuclideanLin x) (fun _ ↦ B)
      (fun x ↦ Su ((stateFeedbackGain Y X).toEuclideanLin x))
      Set.univ (fun _ ↦ P⁻¹) ρ_c := by
  have hP := hLMI.1
  have hρ := hLMI.2.2.1
  let K : Matrix ιu ιx ℝ := stateFeedbackGain Y X
  let α_u : ℝ := (ν_u + μ_u) / 2
  let β_u : ℝ := (ν_u - μ_u) / 2
  have hβ_nn : 0 ≤ β_u := by dsimp only [β_u]; linarith
  rw [isContractingOn_iff]
  refine ⟨isUniformlyBoundedMetric_const hP.inv, hρ, fun x _ ↦ ?_⟩
  have hA_eq :
      fderivMatrix (fun z ↦ A.toEuclideanLin z + B.toEuclideanLin (Su (K.toEuclideanLin x))) x =
        A := by
    have hfd : fderiv ℝ (fun z ↦ A.toEuclideanLin z + B.toEuclideanLin (Su (K.toEuclideanLin x)))
        x = A.toEuclideanLin.toContinuousLinearMap := by
      have h1 : HasFDerivAt (fun z ↦ A.toEuclideanLin z)
          A.toEuclideanLin.toContinuousLinearMap x :=
        A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt
      simpa using (h1.add_const (B.toEuclideanLin (Su (K.toEuclideanLin x)))).fderiv
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_fderivMatrix, hfd]
    rfl
  have hK_eq :
      fderivMatrix (fun z ↦ Su (K.toEuclideanLin z)) x =
        fderivMatrix Su (K.toEuclideanLin x) * K := by
    have hcomp : HasFDerivAt (fun z ↦ Su (K.toEuclideanLin z))
        ((fderiv ℝ Su (K.toEuclideanLin x)).comp K.toEuclideanLin.toContinuousLinearMap) x :=
      (hSu_diff (K.toEuclideanLin x)).hasFDerivAt.comp x
        K.toEuclideanLin.toContinuousLinearMap.hasFDerivAt
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_fderivMatrix, hcomp.fderiv]
    ext v i
    change ((fderiv ℝ Su (K.toEuclideanLin x)) (K.toEuclideanLin v)).ofLp i =
      ((fderivMatrix Su (K.toEuclideanLin x) * K).toEuclideanLin v).ofLp i
    rw [← fderivMatrix_mulVec]
    change (fderivMatrix Su (K.toEuclideanLin x) *ᵥ (K *ᵥ v.ofLp)) i =
      ((fderivMatrix Su (K.toEuclideanLin x) * K) *ᵥ v.ofLp) i
    rw [mulVec_mulVec]
  dsimp only
  rw [hA_eq, hK_eq]
  let J : Matrix ιu ιu ℝ := fderivMatrix Su (K.toEuclideanLin x)
  have hJ_bound : ‖J - α_u • (1 : Matrix ιu ιu ℝ)‖ ≤ β_u := hSu_jac (K.toEuclideanLin x)
  by_cases hβ0 : β_u = 0
  · have hJ0 : J = α_u • (1 : Matrix ιu ιu ℝ) := by
      have hle : ‖J - α_u • (1 : Matrix ιu ιu ℝ)‖ ≤ 0 := by rwa [hβ0] at hJ_bound
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    have hcon := hLMI.posDef_primal_contraction (Δ := (0 : Matrix ιu ιu ℝ)) (by simp)
    dsimp only at hcon
    have hAcl : A + B * (J * K) = A + B * (α_u • 1 + β_u • (0 : Matrix ιu ιu ℝ)) * K := by
      rw [hJ0, smul_zero, add_zero, Matrix.mul_assoc]
    rwa [hAcl]
  · have hβpos : 0 < β_u := lt_of_le_of_ne hβ_nn (Ne.symm hβ0)
    let Δ : Matrix ιu ιu ℝ := β_u⁻¹ • (J - α_u • (1 : Matrix ιu ιu ℝ))
    have hΔ : ‖Δ‖ ≤ 1 := by
      dsimp only [Δ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβpos)]
      exact (inv_mul_le_iff₀ hβpos).mpr (by simpa only [mul_one] using hJ_bound)
    have hcon := hLMI.posDef_primal_contraction hΔ
    dsimp only at hcon
    have hJeq : α_u • (1 : Matrix ιu ιu ℝ) + β_u • Δ = J := by
      dsimp only [Δ]
      rw [smul_smul, mul_inv_cancel₀ hβpos.ne', one_smul, add_sub_cancel]
    have hAcl : A + B * (J * K) = A + B * (α_u • 1 + β_u • Δ) * K := by
      rw [hJeq, Matrix.mul_assoc]
    rwa [hAcl]

/-- One-step quadratic Lyapunov contraction for any pair of states under `IncrementalDiskBound`
(including non-differentiable scaffoldings such as leaky ReLU):
`((Φ x - Φ y)ᵀ P⁻¹ (Φ x - Φ y)) ≤ (1 - ρ_c) ((x - y)ᵀ P⁻¹ (x - y))`. -/
theorem StateFeedbackLMIFeasible.quad_decay_step {ιx ιu ιyBar ιy : Type*}
    [Fintype ιx] [Fintype ιu] [DecidableEq ιx] [DecidableEq ιu]
    {ssm : StructuredStateSpace ιx ιu ιu ιyBar ιy}
    {P Y : Matrix ιx ιx ℝ} {X : Matrix ιu ιx ℝ} {μ_u ν_u σ ρ_c : ℝ}
    (hLMI : StateFeedbackLMIFeasible ssm.A ssm.B P Y X μ_u ν_u σ ρ_c)
    (hμν : μ_u ≤ ν_u)
    (hSu : IncrementalDiskBound ((ν_u + μ_u) / 2) ((ν_u - μ_u) / 2) ssm.Su)
    (x y : EuclideanSpace ℝ ιx) :
    let K : Matrix ιu ιx ℝ := stateFeedbackGain Y X
    let dx : EuclideanSpace ℝ ιx := x - y
    let dx' : EuclideanSpace ℝ ιx := ssm.closedLoopMap K x - ssm.closedLoopMap K y
    dx'.ofLp ⬝ᵥ (P⁻¹ *ᵥ dx'.ofLp) ≤ (1 - ρ_c) * (dx.ofLp ⬝ᵥ (P⁻¹ *ᵥ dx.ofLp)) := by
  intro K dx dx'
  let α_u : ℝ := (ν_u + μ_u) / 2
  let β_u : ℝ := (ν_u - μ_u) / 2
  have hβ_nn : 0 ≤ β_u := by dsimp only [β_u]; linarith
  let u₁ : EuclideanSpace ℝ ιu := K.toEuclideanLin x
  let u₂ : EuclideanSpace ℝ ιu := K.toEuclideanLin y
  let w : EuclideanSpace ℝ ιu := u₁ - u₂
  let r : EuclideanSpace ℝ ιu := (ssm.Su u₁ - ssm.Su u₂) - α_u • w
  have hrw : ‖r‖ ≤ β_u * ‖w‖ := hSu.norm_sub_smul_le u₁ u₂
  obtain ⟨Δ, hΔ, hΔ_eq⟩ := exists_l2OpNorm_le_one_mulVec_eq hβ_nn r w hrw
  let A_cl : Matrix ιx ιx ℝ := ssm.A + ssm.B * (α_u • 1 + β_u • Δ) * K
  have hdx'_eq : dx'.ofLp = A_cl *ᵥ dx.ofLp := by
    have hSu_diff : (ssm.Su u₁ - ssm.Su u₂).ofLp = (α_u • 1 + β_u • Δ) *ᵥ w.ofLp := by
      have hadd : (ssm.Su u₁ - ssm.Su u₂).ofLp = α_u • w.ofLp + r.ofLp := by
        dsimp only [r]
        ext i
        simp
      rw [hadd, ← hΔ_eq]
      simp only [add_mulVec, smul_mulVec, one_mulVec]
    have hw_eq : w.ofLp = K *ᵥ dx.ofLp := by
      dsimp only [w, u₁, u₂, dx]
      rw [← map_sub]
      rfl
    dsimp only [dx', A_cl]
    rw [StructuredStateSpace.closedLoopMap_def, StructuredStateSpace.closedLoopMap_def,
      StructuredStateSpace.stateStep_def, StructuredStateSpace.stateStep_def]
    have hlin : (ssm.A.toEuclideanLin x + ssm.B.toEuclideanLin (ssm.Su u₁)) -
        (ssm.A.toEuclideanLin y + ssm.B.toEuclideanLin (ssm.Su u₂)) =
        ssm.A.toEuclideanLin dx + ssm.B.toEuclideanLin (ssm.Su u₁ - ssm.Su u₂) := by
      dsimp only [dx]
      rw [map_sub, map_sub]
      abel
    change ((ssm.A.toEuclideanLin x + ssm.B.toEuclideanLin (ssm.Su u₁)) -
        (ssm.A.toEuclideanLin y + ssm.B.toEuclideanLin (ssm.Su u₂))).ofLp = _
    rw [hlin]
    change ssm.A *ᵥ dx.ofLp + ssm.B *ᵥ (ssm.Su u₁ - ssm.Su u₂).ofLp = _
    rw [hSu_diff, hw_eq]
    simp only [add_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hcon := hLMI.posDef_primal_contraction hΔ
  dsimp only at hcon
  have hnn := hcon.posSemidef.dotProduct_mulVec_nonneg dx.ofLp
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_nonneg] at hnn
  have hquad_eq : dx'.ofLp ⬝ᵥ (P⁻¹ *ᵥ dx'.ofLp) = dx.ofLp ⬝ᵥ ((A_clᵀ * P⁻¹ * A_cl) *ᵥ dx.ofLp) := by
    rw [hdx'_eq, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_transpose_mulVec, dotProduct_comm]
  rw [hquad_eq]
  exact hnn

/-- Closed-loop state trajectory under linear static state feedback `u_k = K x_k`. -/
noncomputable def closedLoopTraj {ιx ιu ιyBar ιy : Type*}
    [Fintype ιx] [Fintype ιu] [DecidableEq ιx] [DecidableEq ιu]
    (ssm : StructuredStateSpace ιx ιu ιu ιyBar ιy) (K : Matrix ιu ιx ℝ)
    (x₀ : EuclideanSpace ℝ ιx) : ℕ → EuclideanSpace ℝ ιx :=
  Nat.rec x₀ fun _ xk ↦ ssm.closedLoopMap K xk

/-- Initial condition of `closedLoopTraj`. -/
@[simp, grind =]
theorem closedLoopTraj_zero {ιx ιu ιyBar ιy : Type*}
    [Fintype ιx] [Fintype ιu] [DecidableEq ιx] [DecidableEq ιu]
    (ssm : StructuredStateSpace ιx ιu ιu ιyBar ιy) (K : Matrix ιu ιx ℝ)
    (x₀ : EuclideanSpace ℝ ιx) :
    closedLoopTraj ssm K x₀ 0 = x₀ := by
  rfl

/-- One-step recurrence of `closedLoopTraj`. -/
@[simp, grind =]
theorem closedLoopTraj_succ {ιx ιu ιyBar ιy : Type*}
    [Fintype ιx] [Fintype ιu] [DecidableEq ιx] [DecidableEq ιu]
    (ssm : StructuredStateSpace ιx ιu ιu ιyBar ιy) (K : Matrix ιu ιx ℝ)
    (x₀ : EuclideanSpace ℝ ιx) (k : ℕ) :
    closedLoopTraj ssm K x₀ (k + 1) = ssm.closedLoopMap K (closedLoopTraj ssm K x₀ k) := by
  rfl

/-- Repaired Theorem 1 (`thm:state_fbk`) — incremental exponential convergence of any pair of
closed-loop trajectories under `StateFeedbackLMIFeasible` and `IncrementalDiskBound`. -/
theorem StateFeedbackLMIFeasible.exp_incremental_stability {ιx ιu ιyBar ιy : Type*}
    [Fintype ιx] [Fintype ιu] [DecidableEq ιx] [DecidableEq ιu]
    {ssm : StructuredStateSpace ιx ιu ιu ιyBar ιy}
    {P Y : Matrix ιx ιx ℝ} {X : Matrix ιu ιx ℝ} {μ_u ν_u σ ρ_c : ℝ}
    (hLMI : StateFeedbackLMIFeasible ssm.A ssm.B P Y X μ_u ν_u σ ρ_c)
    (hμν : μ_u ≤ ν_u)
    (hSu : IncrementalDiskBound ((ν_u + μ_u) / 2) ((ν_u - μ_u) / 2) ssm.Su)
    (x₀ y₀ : EuclideanSpace ℝ ιx) :
    ∃ cLo cHi : ℝ, 0 < cLo ∧ cLo ≤ cHi ∧
      ∀ k : ℕ,
        ‖closedLoopTraj ssm (stateFeedbackGain Y X) x₀ k -
          closedLoopTraj ssm (stateFeedbackGain Y X) y₀ k‖ ≤
          Real.sqrt (cHi / cLo) * (Real.sqrt (1 - ρ_c)) ^ k * ‖x₀ - y₀‖ := by
  exact exp_norm_bound_of_quad_decay hLMI.1.inv hLMI.2.2.1 fun k ↦
    hLMI.quad_decay_step hμν hSu
      (closedLoopTraj ssm (stateFeedbackGain Y X) x₀ k)
      (closedLoopTraj ssm (stateFeedbackGain Y X) y₀ k)

/-- Repaired Theorem 1 (`thm:state_fbk`) — global exponential stability of the origin when
`Su 0 = 0`, `StateFeedbackLMIFeasible`, and `IncrementalDiskBound` hold. -/
theorem StateFeedbackLMIFeasible.exp_stability_origin {ιx ιu ιyBar ιy : Type*}
    [Fintype ιx] [Fintype ιu] [DecidableEq ιx] [DecidableEq ιu]
    {ssm : StructuredStateSpace ιx ιu ιu ιyBar ιy}
    {P Y : Matrix ιx ιx ℝ} {X : Matrix ιu ιx ℝ} {μ_u ν_u σ ρ_c : ℝ}
    (hLMI : StateFeedbackLMIFeasible ssm.A ssm.B P Y X μ_u ν_u σ ρ_c)
    (hμν : μ_u ≤ ν_u)
    (hSu : IncrementalDiskBound ((ν_u + μ_u) / 2) ((ν_u - μ_u) / 2) ssm.Su)
    (hSu0 : ssm.Su 0 = 0) (x₀ : EuclideanSpace ℝ ιx) :
    ∃ cLo cHi : ℝ, 0 < cLo ∧ cLo ≤ cHi ∧
      ∀ k : ℕ,
        ‖closedLoopTraj ssm (stateFeedbackGain Y X) x₀ k‖ ≤
          Real.sqrt (cHi / cLo) * (Real.sqrt (1 - ρ_c)) ^ k * ‖x₀‖ := by
  have hzero : ∀ k, closedLoopTraj ssm (stateFeedbackGain Y X) 0 k = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [closedLoopTraj_succ, ih, StructuredStateSpace.closedLoopMap_def,
        StructuredStateSpace.stateStep_def]
      simp [hSu0]
  obtain ⟨cLo, cHi, hcLo, hcLo_le, hbound⟩ :=
    hLMI.exp_incremental_stability hμν hSu x₀ 0
  refine ⟨cLo, cHi, hcLo, hcLo_le, fun k ↦ ?_⟩
  simpa only [hzero, sub_zero] using hbound k

end StateFeedback

/-! ### Counterexamples to Literal Theorem 1 (Bi-Lipschitz Without Incremental Disk Bound) -/

section StateFeedbackCounterexamples

/-- Counterexample in dimension 1 to literal `thm:state_fbk`: `A = 0.9 I`, `B = I`,
`μ_u = ν_u = 1` (`α_u = 1, β_u = 0`), `P = 10 I`, `Y = 6 I`, `X = -5.4 I`, `σ = 1`, `ρ_c = 0.1`
satisfy `StateFeedbackLMIFeasible` with `K = -0.9 I`. The smooth `(1, 1)`-bi-Lipschitz reflection
`Su u = -u` fixes `0`, yet every nonzero closed-loop trajectory satisfies
`x_k = (9 / 5) ^ k • x₀` and diverges (`‖x_k‖ → ∞`). -/
theorem state_fbk_biLipschitz_counterexample_dim1 :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (9 / 10 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := (10 : ℝ) • 1
    let Y : Matrix (Fin 1) (Fin 1) ℝ := (6 : ℝ) • 1
    let X : Matrix (Fin 1) (Fin 1) ℝ := (-(27 / 5) : ℝ) • 1
    let Su : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun u ↦ -u
    let ssm : StructuredStateSpace (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
      ⟨A, B, 1, 0, Su, id⟩
    StateFeedbackLMIFeasible A B P Y X 1 1 1 (1 / 10) ∧
      ContDiff ℝ ∞ Su ∧
      BiLipschitzWith (Real.toNNReal (1 : ℝ)⁻¹) (Real.toNNReal (1 : ℝ)) Su ∧
      Su 0 = 0 ∧
      stateFeedbackGain Y X = (-(9 / 10) : ℝ) • 1 ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin 1),
        (∀ k : ℕ, closedLoopTraj ssm (stateFeedbackGain Y X) x₀ k = ((9 / 5 : ℝ) ^ k) • x₀) ∧
        (x₀ ≠ 0 → Filter.Tendsto
          (fun k ↦ ‖closedLoopTraj ssm (stateFeedbackGain Y X) x₀ k‖)
          Filter.atTop Filter.atTop) := by
  intro A B P Y X Su ssm
  obtain ⟨h11, h12, h22, hK⟩ := scalar_counterexample_blocks_eq (ι := Fin 1)
  have hP : P.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 10)
  have hLMI : StateFeedbackLMIFeasible A B P Y X 1 1 1 (1 / 10) := by
    refine ⟨hP, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [stateFeedbackLMIMatrix_def]
    dsimp only [A, B, P, Y, X]
    have hβ : ((1 - 1) / 2 : ℝ) = 0 := by norm_num
    rw [h11, h12, Matrix.transpose_zero, h22, hβ, zero_smul, zero_smul]
    exact posDef_diag_three_blocks (by norm_num) (by norm_num) (by norm_num)
  have hSu_bl : BiLipschitzWith (Real.toNNReal (1 : ℝ)⁻¹) (Real.toNNReal (1 : ℝ)) Su := by
    rw [biLipschitzWith_iff_mul_norm_le zero_lt_one zero_le_one]
    intro u v
    dsimp only [Su]
    rw [show -u - -v = -(u - v) by abel, norm_neg, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hK' : stateFeedbackGain Y X = (-(9 / 10) : ℝ) • 1 := by
    rw [stateFeedbackGain_def]
    exact hK
  refine ⟨hLMI, contDiff_id.neg, hSu_bl, neg_zero, hK', fun x₀ ↦ ?_⟩
  have htraj : ∀ k : ℕ,
      closedLoopTraj ssm (stateFeedbackGain Y X) x₀ k = ((9 / 5 : ℝ) ^ k) • x₀ := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [closedLoopTraj_succ, ih, StructuredStateSpace.closedLoopMap_def,
        StructuredStateSpace.stateStep_def, hK']
      dsimp only [ssm, A, B, Su]
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.add_apply, PiLp.neg_apply,
        PiLp.smul_apply, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, pow_succ']
      ring
  refine ⟨htraj, fun hx₀ ↦ ?_⟩
  have hnorm : (fun k ↦ ‖closedLoopTraj ssm (stateFeedbackGain Y X) x₀ k‖) =
      fun k ↦ (9 / 5 : ℝ) ^ k * ‖x₀‖ := by
    funext k
    rw [htraj k, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num) k)]
  rw [hnorm]
  exact Filter.Tendsto.atTop_mul_const (norm_pos_iff.mpr hx₀)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 9 / 5))

/-- Orientation-preserving 2D counterexample (`det J = +1`) to literal `thm:state_fbk`:
with `A = 0.9 I₂`, `B = I₂`, `μ_u = ν_u = 1`, `P = 10 I₂`, `Y = 6 I₂`, `X = -5.4 I₂`, `σ = 1`,
`ρ_c = 0.1`, `StateFeedbackLMIFeasible` holds, and the `90°` rotation
`R = [[0, -1], [1, 0]]` has `R.det = 1`, is `C^∞`, `(1, 1)`-bi-Lipschitz, and fixes `0`, yet every
nonzero closed-loop trajectory satisfies `‖x_k‖^2 = (81 / 50) ^ k * ‖x₀‖^2` and diverges to `∞`. -/
theorem state_fbk_biLipschitz_counterexample_rot2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (9 / 10 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • 1
    let Y : Matrix (Fin 2) (Fin 2) ℝ := (6 : ℝ) • 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := (-(27 / 5) : ℝ) • 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    let Su : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦ R.toEuclideanLin u
    let ssm : StructuredStateSpace (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
      ⟨A, B, 1, 0, Su, id⟩
    StateFeedbackLMIFeasible A B P Y X 1 1 1 (1 / 10) ∧
      R.det = 1 ∧
      ContDiff ℝ ∞ Su ∧
      BiLipschitzWith (Real.toNNReal (1 : ℝ)⁻¹) (Real.toNNReal (1 : ℝ)) Su ∧
      Su 0 = 0 ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin 2),
        (∀ k : ℕ, ‖closedLoopTraj ssm (stateFeedbackGain Y X) x₀ k‖ ^ 2 =
          (81 / 50 : ℝ) ^ k * ‖x₀‖ ^ 2) ∧
        (x₀ ≠ 0 → Filter.Tendsto
          (fun k ↦ ‖closedLoopTraj ssm (stateFeedbackGain Y X) x₀ k‖)
          Filter.atTop Filter.atTop) := by
  intro A B P Y X R Su ssm
  obtain ⟨h11, h12, h22, hK⟩ := scalar_counterexample_blocks_eq (ι := Fin 2)
  have hP : P.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 10)
  have hLMI : StateFeedbackLMIFeasible A B P Y X 1 1 1 (1 / 10) := by
    refine ⟨hP, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [stateFeedbackLMIMatrix_def]
    dsimp only [A, B, P, Y, X]
    have hβ : ((1 - 1) / 2 : ℝ) = 0 := by norm_num
    rw [h11, h12, Matrix.transpose_zero, h22, hβ, zero_smul, zero_smul]
    exact posDef_diag_three_blocks (by norm_num) (by norm_num) (by norm_num)
  have hRdet : R.det = 1 := by
    dsimp only [R]
    rw [Matrix.det_fin_two]
    norm_num
  have hK' : stateFeedbackGain Y X = (-(9 / 10) : ℝ) • 1 := by
    rw [stateFeedbackGain_def]
    exact hK
  have hR_norm : ∀ u : EuclideanSpace ℝ (Fin 2), ‖Su u‖ = ‖u‖ := by
    intro u
    have hsq : ‖Su u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp only [Su, R]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (Su u), norm_nonneg u, hsq]
  have hSu_bl : BiLipschitzWith (Real.toNNReal (1 : ℝ)⁻¹) (Real.toNNReal (1 : ℝ)) Su := by
    rw [biLipschitzWith_iff_mul_norm_le zero_lt_one zero_le_one]
    intro u v
    have hlin : Su u - Su v = Su (u - v) := (map_sub R.toEuclideanLin u v).symm
    rw [hlin, hR_norm, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hSu_smooth : ContDiff ℝ ∞ Su := R.toEuclideanLin.toContinuousLinearMap.contDiff
  refine ⟨hLMI, hRdet, hSu_smooth, hSu_bl, map_zero R.toEuclideanLin, fun x₀ ↦ ?_⟩
  have hstep_sq : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖ssm.closedLoopMap (stateFeedbackGain Y X) x‖ ^ 2 = (81 / 50 : ℝ) * ‖x‖ ^ 2 := by
    intro x
    rw [StructuredStateSpace.closedLoopMap_def, StructuredStateSpace.stateStep_def, hK',
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [ssm, A, B, Su, R]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.add_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Real.norm_eq_abs, sq_abs,
      Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte]
    ring
  have htraj_sq : ∀ k : ℕ,
      ‖closedLoopTraj ssm (stateFeedbackGain Y X) x₀ k‖ ^ 2 = (81 / 50 : ℝ) ^ k * ‖x₀‖ ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [closedLoopTraj_succ, hstep_sq, ih, pow_succ']
      ring
  refine ⟨htraj_sq, fun hx₀ ↦ ?_⟩
  have hnorm_eq : (fun k ↦ ‖closedLoopTraj ssm (stateFeedbackGain Y X) x₀ k‖) =
      fun k ↦ (Real.sqrt (81 / 50 : ℝ)) ^ k * ‖x₀‖ := by
    funext k
    have hsq := htraj_sq k
    have hrhs_nn : 0 ≤ (Real.sqrt (81 / 50 : ℝ)) ^ k * ‖x₀‖ := by positivity
    have hrhs_sq : ((Real.sqrt (81 / 50 : ℝ)) ^ k * ‖x₀‖) ^ 2 = (81 / 50 : ℝ) ^ k * ‖x₀‖ ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]
    nlinarith [norm_nonneg (closedLoopTraj ssm (stateFeedbackGain Y X) x₀ k), hrhs_nn, hsq, hrhs_sq]
  rw [hnorm_eq]
  have hgt1 : (1 : ℝ) < Real.sqrt (81 / 50 : ℝ) := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  exact Filter.Tendsto.atTop_mul_const (norm_pos_iff.mpr hx₀)
    (tendsto_pow_atTop_atTop_of_one_lt hgt1)

end StateFeedbackCounterexamples

/-! ### Luenberger-Like State Observer, Observer LMI, and Exponential Convergence -/

section StateObserver

/-- One-step update of the Luenberger-like nonlinear SSM observer (`eq:proposed_observer`):
$\hat{x}_{k+1} = A \hat{x}_k + B \mathcal{S}_u(u_k) + L (\hat{y}_k - y_k)$, where
$\hat{y}_k = \mathcal{S}_y(C \hat{x}_k + D \mathcal{S}_u(u_k))$. -/
noncomputable def observerStep {ιx ιu ιuBar ιy : Type*}
    [Fintype ιx] [Fintype ιuBar] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιuBar] [DecidableEq ιy]
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy) (L : Matrix ιx ιy ℝ)
    (xHat : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu)
    (y : EuclideanSpace ℝ ιy) : EuclideanSpace ℝ ιx :=
  ssm.stateStep xHat u + L.toEuclideanLin (ssm.outputAt xHat u - y)

/-- Definitional expansion of `observerStep`. -/
theorem observerStep_def {ιx ιu ιuBar ιy : Type*}
    [Fintype ιx] [Fintype ιuBar] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιuBar] [DecidableEq ιy]
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy) (L : Matrix ιx ιy ℝ)
    (xHat : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu)
    (y : EuclideanSpace ℝ ιy) :
    observerStep ssm L xHat u y =
      ssm.stateStep xHat u + L.toEuclideanLin (ssm.outputAt xHat u - y) := by
  rfl

/-- Discrete-time state-estimate trajectory generated by `observerStep` driven by the input
sequence `u` and measured plant output sequence `y`. -/
noncomputable def observerTraj {ιx ιu ιuBar ιy : Type*}
    [Fintype ιx] [Fintype ιuBar] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιuBar] [DecidableEq ιy]
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy) (L : Matrix ιx ιy ℝ)
    (xHat₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu)
    (y : ℕ → EuclideanSpace ℝ ιy) : ℕ → EuclideanSpace ℝ ιx :=
  Nat.rec xHat₀ fun k xHatk ↦ observerStep ssm L xHatk (u k) (y k)

/-- Initial condition of `observerTraj`. -/
@[simp, grind =]
theorem observerTraj_zero {ιx ιu ιuBar ιy : Type*}
    [Fintype ιx] [Fintype ιuBar] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιuBar] [DecidableEq ιy]
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy) (L : Matrix ιx ιy ℝ)
    (xHat₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu)
    (y : ℕ → EuclideanSpace ℝ ιy) :
    observerTraj ssm L xHat₀ u y 0 = xHat₀ := by
  rfl

/-- One-step recurrence of `observerTraj`. -/
@[simp, grind =]
theorem observerTraj_succ {ιx ιu ιuBar ιy : Type*}
    [Fintype ιx] [Fintype ιuBar] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιuBar] [DecidableEq ιy]
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy) (L : Matrix ιx ιy ℝ)
    (xHat₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu)
    (y : ℕ → EuclideanSpace ℝ ιy) (k : ℕ) :
    observerTraj ssm L xHat₀ u y (k + 1) =
      observerStep ssm L (observerTraj ssm L xHat₀ u y k) (u k) (y k) := by
  rfl

/-- Step 1 of `thm:observer_design` (`content/main_results.tex:360-366`, observer correctness):
for any SSM, any observer gain `L`, and any input sequence `u`, if the observer is initialized at
the true state (`xHat₀ = x₀`), then `xHat_k = x_k` for all `k : ℕ`. -/
theorem observer_correct {ιx ιu ιuBar ιy : Type*}
    [Fintype ιx] [Fintype ιuBar] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιuBar] [DecidableEq ιy]
    (ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy) (L : Matrix ιx ιy ℝ)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) (k : ℕ) :
    observerTraj ssm L x₀ u (ssm.outputTraj x₀ u) k = ssm.stateTraj x₀ u k := by
  induction k with
  | zero => rw [observerTraj_zero, StructuredStateSpace.stateTraj_zero]
  | succ m ih =>
    rw [observerTraj_succ, observerStep_def, ih, StructuredStateSpace.outputTraj_def,
      sub_self, map_zero, add_zero, StructuredStateSpace.stateTraj_succ]

/-- The `3 × 3` symmetric block LMI matrix of `eq:state_obs_LMI` (`thm:observer_design`), with
$\alpha_y = (\nu_y + \mu_y)/2$ and $\beta_y = (\nu_y - \mu_y)/2$:
`(1,1) = (1 - ρ_o) Q - η Cᵀ C`, `(1,2) = (U A + α_y V C)ᵀ`, `(1,3) = 0`,
`(2,2) = U + Uᵀ - Q`, `(2,3) = β_y V`, `(3,3) = η I`. -/
noncomputable def stateObserverLMIMatrix {ιx ιy : Type*} [Fintype ιx] [Fintype ιy]
    [DecidableEq ιy] (A : Matrix ιx ιx ℝ) (C : Matrix ιy ιx ℝ)
    (Q U : Matrix ιx ιx ℝ) (V : Matrix ιx ιy ℝ)
    (μ_y ν_y η ρ_o : ℝ) : Matrix ((ιx ⊕ ιx) ⊕ ιy) ((ιx ⊕ ιx) ⊕ ιy) ℝ :=
  let α_y : ℝ := (ν_y + μ_y) / 2
  let β_y : ℝ := (ν_y - μ_y) / 2
  let M₂₁ : Matrix ιx ιx ℝ := U * A + α_y • (V * C)
  fromBlocks
    (fromBlocks ((1 - ρ_o) • Q - η • (Cᵀ * C)) M₂₁ᵀ M₂₁ (U + Uᵀ - Q))
    (fromRows (0 : Matrix ιx ιy ℝ) (β_y • V))
    (fromCols (0 : Matrix ιy ιx ℝ) (β_y • Vᵀ))
    (η • (1 : Matrix ιy ιy ℝ))

/-- Definitional expansion of `stateObserverLMIMatrix`. -/
theorem stateObserverLMIMatrix_def {ιx ιy : Type*} [Fintype ιx] [Fintype ιy]
    [DecidableEq ιy] (A : Matrix ιx ιx ℝ) (C : Matrix ιy ιx ℝ)
    (Q U : Matrix ιx ιx ℝ) (V : Matrix ιx ιy ℝ)
    (μ_y ν_y η ρ_o : ℝ) :
    stateObserverLMIMatrix A C Q U V μ_y ν_y η ρ_o =
      let α_y : ℝ := (ν_y + μ_y) / 2
      let β_y : ℝ := (ν_y - μ_y) / 2
      let M₂₁ : Matrix ιx ιx ℝ := U * A + α_y • (V * C)
      fromBlocks
        (fromBlocks ((1 - ρ_o) • Q - η • (Cᵀ * C)) M₂₁ᵀ M₂₁ (U + Uᵀ - Q))
        (fromRows (0 : Matrix ιx ιy ℝ) (β_y • V))
        (fromCols (0 : Matrix ιy ιx ℝ) (β_y • Vᵀ))
        (η • (1 : Matrix ιy ιy ℝ)) := by
  rfl

/-- Feasibility of the state-observer LMI (`thm:observer_design`, `eq:state_obs_LMI`):
`Q ≻ 0`, `0 < η`, `ρ_o ∈ (0, 1)`, and `stateObserverLMIMatrix A C Q U V μ_y ν_y η ρ_o ≻ 0`. -/
def StateObserverLMIFeasible {ιx ιy : Type*} [Fintype ιx] [Fintype ιy]
    [DecidableEq ιy] (A : Matrix ιx ιx ℝ) (C : Matrix ιy ιx ℝ)
    (Q U : Matrix ιx ιx ℝ) (V : Matrix ιx ιy ℝ)
    (μ_y ν_y η ρ_o : ℝ) : Prop :=
  Q.PosDef ∧ 0 < η ∧ ρ_o ∈ Set.Ioo (0 : ℝ) 1 ∧
    (stateObserverLMIMatrix A C Q U V μ_y ν_y η ρ_o).PosDef

/-- Definitional expansion of `StateObserverLMIFeasible`. -/
theorem stateObserverLMIFeasible_def {ιx ιy : Type*} [Fintype ιx] [Fintype ιy]
    [DecidableEq ιy] (A : Matrix ιx ιx ℝ) (C : Matrix ιy ιx ℝ)
    (Q U : Matrix ιx ιx ℝ) (V : Matrix ιx ιy ℝ)
    (μ_y ν_y η ρ_o : ℝ) :
    StateObserverLMIFeasible A C Q U V μ_y ν_y η ρ_o =
      (Q.PosDef ∧ 0 < η ∧ ρ_o ∈ Set.Ioo (0 : ℝ) 1 ∧
        (stateObserverLMIMatrix A C Q U V μ_y ν_y η ρ_o).PosDef) := by
  rfl

/-- Unfolding equivalence for `StateObserverLMIFeasible`. -/
@[simp, grind =]
theorem stateObserverLMIFeasible_iff {ιx ιy : Type*} [Fintype ιx] [Fintype ιy]
    [DecidableEq ιy] (A : Matrix ιx ιx ℝ) (C : Matrix ιy ιx ℝ)
    (Q U : Matrix ιx ιx ℝ) (V : Matrix ιx ιy ℝ)
    (μ_y ν_y η ρ_o : ℝ) :
    StateObserverLMIFeasible A C Q U V μ_y ν_y η ρ_o ↔
      Q.PosDef ∧ 0 < η ∧ ρ_o ∈ Set.Ioo (0 : ℝ) 1 ∧
        (stateObserverLMIMatrix A C Q U V μ_y ν_y η ρ_o).PosDef :=
  Iff.rfl

/-- Observer gain `L = U⁻¹ V` extracted from a feasible observer LMI solution `(U, V)`. -/
noncomputable def stateObserverGain {ιx ιy : Type*} [Fintype ιx] [DecidableEq ιx]
    (U : Matrix ιx ιx ℝ) (V : Matrix ιx ιy ℝ) : Matrix ιx ιy ℝ :=
  U⁻¹ * V

/-- Definitional formula for `stateObserverGain`. -/
theorem stateObserverGain_def {ιx ιy : Type*} [Fintype ιx] [DecidableEq ιx]
    (U : Matrix ιx ιx ℝ) (V : Matrix ιx ιy ℝ) :
    stateObserverGain U V = U⁻¹ * V := by
  rfl

/-- Any feasible solution of `eq:state_obs_LMI` has positive-definite `(2,2)` block `U + Uᵀ - Q`,
hence `U` is invertible (`IsUnit U`). -/
theorem StateObserverLMIFeasible.isUnit_U {ιx ιy : Type*} [Fintype ιx] [Fintype ιy]
    [DecidableEq ιx] [DecidableEq ιy]
    {A : Matrix ιx ιx ℝ} {C : Matrix ιy ιx ℝ}
    {Q U : Matrix ιx ιx ℝ} {V : Matrix ιx ιy ℝ} {μ_y ν_y η ρ_o : ℝ}
    (hLMI : StateObserverLMIFeasible A C Q U V μ_y ν_y η ρ_o) :
    IsUnit U := by
  obtain ⟨hQ, _, _, hM⟩ := hLMI
  have hQT : Qᵀ = Q := hQ.isHermitian.eq
  have hUsymm : (Uᵀ + U - Q).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_transpose, hQT]
    abel
  have hUpos : (Uᵀ + U - Q).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hUsymm fun v hv ↦ ?_
    let z : (ιx ⊕ ιx) ⊕ ιy → ℝ := Sum.elim (Sum.elim 0 v) 0
    have hz : z ≠ 0 := fun h0 ↦ hv (by
      ext i
      exact congrFun h0 (Sum.inl (Sum.inr i)))
    have hpos := hM.dotProduct_mulVec_pos hz
    rw [stateObserverLMIMatrix_def] at hpos
    dsimp only [z] at hpos
    rw [star_trivial, fromBlocks_quad_eq, fromBlocks_quad_eq] at hpos
    have hadd : U + Uᵀ - Q = Uᵀ + U - Q := by abel
    rw [hadd] at hpos
    rw [star_trivial]
    simpa only [zero_dotProduct, dotProduct_zero, mulVec_zero, add_zero, zero_add] using hpos
  exact isUnit_of_add_transpose_sub_posDef hQ hUpos

/-- Recovery identity `U * L = V` for the observer gain `L = U⁻¹ V`. -/
theorem StateObserverLMIFeasible.U_mul_gain {ιx ιy : Type*} [Fintype ιx] [Fintype ιy]
    [DecidableEq ιx] [DecidableEq ιy]
    {A : Matrix ιx ιx ℝ} {C : Matrix ιy ιx ℝ}
    {Q U : Matrix ιx ιx ℝ} {V : Matrix ιx ιy ℝ} {μ_y ν_y η ρ_o : ℝ}
    (hLMI : StateObserverLMIFeasible A C Q U V μ_y ν_y η ρ_o) :
    U * stateObserverGain U V = V := by
  rw [stateObserverGain_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det U).mp hLMI.isUnit_U), Matrix.one_mul]

open scoped Matrix.Norms.L2Operator in
/-- Differential contraction of the observer error dynamics (`thm:observer_design`): for every
`Δ : Matrix ιy ιy ℝ` with `‖Δ‖ ≤ 1`, letting `A_obs = A + L (α_y I + β_y Δ) C`, the matrix
`(1 - ρ_o) Q - A_obsᵀ Q A_obs` is positive definite. -/
theorem StateObserverLMIFeasible.posDef_observer_contraction {ιx ιy : Type*}
    [Fintype ιx] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιy]
    {A : Matrix ιx ιx ℝ} {C : Matrix ιy ιx ℝ}
    {Q U : Matrix ιx ιx ℝ} {V : Matrix ιx ιy ℝ} {μ_y ν_y η ρ_o : ℝ}
    (hLMI : StateObserverLMIFeasible A C Q U V μ_y ν_y η ρ_o)
    {Δ : Matrix ιy ιy ℝ} (hΔ : ‖Δ‖ ≤ 1) :
    let α_y : ℝ := (ν_y + μ_y) / 2
    let β_y : ℝ := (ν_y - μ_y) / 2
    let A_obs : Matrix ιx ιx ℝ := A + stateObserverGain U V * (α_y • 1 + β_y • Δ) * C
    ((1 - ρ_o) • Q - A_obsᵀ * Q * A_obs).PosDef := by
  have hUgain := hLMI.U_mul_gain
  obtain ⟨hQ, hη, _, hM⟩ := hLMI
  intro α_y β_y A_obs
  have hQT : Qᵀ = Q := hQ.isHermitian.eq
  have hsymm : ((1 - ρ_o) • Q - A_obsᵀ * Q * A_obs).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_smul, hQT, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hQT, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun e he ↦ ?_
  let u : ιx → ℝ := A_obs *ᵥ e
  let z₃ : ιy → ℝ := Δ *ᵥ (C *ᵥ e)
  let z : (ιx ⊕ ιx) ⊕ ιy → ℝ := Sum.elim (Sum.elim e (-u)) z₃
  have hz : z ≠ 0 := fun h0 ↦ he (by
    ext i
    exact congrFun h0 (Sum.inl (Sum.inl i)))
  have hpos := hM.dotProduct_mulVec_pos hz
  rw [stateObserverLMIMatrix_def] at hpos
  dsimp only [z] at hpos
  rw [star_trivial, fromBlocks_quad_eq, fromBlocks_quad_eq] at hpos
  have hUAobs : U * A_obs = (U * A + α_y • (V * C)) + β_y • (V * Δ * C) := by
    dsimp only [A_obs]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUgain,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, add_assoc]
  have hUAobs_vec : U *ᵥ u = (U * A + α_y • (V * C)) *ᵥ e + (β_y • V) *ᵥ z₃ := by
    dsimp only [u, z₃]
    rw [mulVec_mulVec, hUAobs, add_mulVec, smul_mulVec, smul_mulVec, Matrix.mul_assoc,
      ← mulVec_mulVec, ← mulVec_mulVec]
  have hCC : e ⬝ᵥ ((Cᵀ * C) *ᵥ e) = (C *ᵥ e) ⬝ᵥ (C *ᵥ e) := by
    rw [← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
  have hnorm : z₃ ⬝ᵥ z₃ ≤ (C *ᵥ e) ⬝ᵥ (C *ᵥ e) := l2OpNorm_mulVec_dot_le hΔ (C *ᵥ e)
  have h12 : e ⬝ᵥ ((U * A + α_y • (V * C))ᵀ *ᵥ (-u)) =
      -(u ⬝ᵥ ((U * A + α_y • (V * C)) *ᵥ e)) := by
    rw [mulVec_neg, dotProduct_neg, dotProduct_transpose_mulVec, dotProduct_comm]
  have h21 : (-u) ⬝ᵥ ((U * A + α_y • (V * C)) *ᵥ e) =
      -(u ⬝ᵥ ((U * A + α_y • (V * C)) *ᵥ e)) := by
    rw [neg_dotProduct]
  have h23 : (-u) ⬝ᵥ ((β_y • V) *ᵥ z₃) = -(u ⬝ᵥ ((β_y • V) *ᵥ z₃)) := by
    rw [neg_dotProduct]
  have h32 : z₃ ⬝ᵥ ((β_y • Vᵀ) *ᵥ (-u)) = -(u ⬝ᵥ ((β_y • V) *ᵥ z₃)) := by
    rw [mulVec_neg, dotProduct_neg, smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct_transpose_mulVec, dotProduct_comm]
  have h22 : (-u) ⬝ᵥ ((U + Uᵀ - Q) *ᵥ (-u)) = 2 * (u ⬝ᵥ (U *ᵥ u)) - u ⬝ᵥ (Q *ᵥ u) := by
    rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, sub_mulVec, add_mulVec,
      dotProduct_sub, dotProduct_add]
    have hUt : u ⬝ᵥ (Uᵀ *ᵥ u) = u ⬝ᵥ (U *ᵥ u) := by
      rw [dotProduct_transpose_mulVec, dotProduct_comm]
    linarith
  have hU_cancel : u ⬝ᵥ (U *ᵥ u) =
      u ⬝ᵥ ((U * A + α_y • (V * C)) *ᵥ e) + u ⬝ᵥ ((β_y • V) *ᵥ z₃) := by
    rw [hUAobs_vec, dotProduct_add]
  have hAQ : e ⬝ᵥ ((A_obsᵀ * Q * A_obs) *ᵥ e) = u ⬝ᵥ (Q *ᵥ u) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
      dotProduct_comm]
  simp only [Matrix.fromRows_mulVec, Matrix.fromCols_mulVec_sumElim, zero_mulVec,
    sumElim_dotProduct_sumElim, dotProduct_zero, zero_add] at hpos
  rw [h23, h32, h22] at hpos
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hpos
  rw [hCC, h12, h21] at hpos
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hU_cancel
  rw [star_trivial]
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hAQ]
  nlinarith

/-- One-step quadratic decay of the observer estimation error `e_k = xHat_k - x_k` in the metric
`Q` under `StateObserverLMIFeasible` and `IncrementalDiskBound` (valid for arbitrary inputs `u`
and non-differentiable output scaffoldings `Sy`). -/
theorem StateObserverLMIFeasible.error_quad_decay_step {ιx ιu ιuBar ιy : Type*}
    [Fintype ιx] [Fintype ιuBar] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιuBar] [DecidableEq ιy]
    {ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy}
    {Q U : Matrix ιx ιx ℝ} {V : Matrix ιx ιy ℝ} {μ_y ν_y η ρ_o : ℝ}
    (hLMI : StateObserverLMIFeasible ssm.A ssm.C Q U V μ_y ν_y η ρ_o)
    (hμν : μ_y ≤ ν_y)
    (hSy : IncrementalDiskBound ((ν_y + μ_y) / 2) ((ν_y - μ_y) / 2) ssm.Sy)
    (x xHat : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu) :
    let L : Matrix ιx ιy ℝ := stateObserverGain U V
    let e : EuclideanSpace ℝ ιx := xHat - x
    let e' : EuclideanSpace ℝ ιx :=
      observerStep ssm L xHat u (ssm.outputAt x u) - ssm.stateStep x u
    e'.ofLp ⬝ᵥ (Q *ᵥ e'.ofLp) ≤ (1 - ρ_o) * (e.ofLp ⬝ᵥ (Q *ᵥ e.ofLp)) := by
  intro L e e'
  let α_y : ℝ := (ν_y + μ_y) / 2
  let β_y : ℝ := (ν_y - μ_y) / 2
  have hβ_nn : 0 ≤ β_y := by dsimp only [β_y]; linarith
  let zHat : EuclideanSpace ℝ ιy := ssm.C.toEuclideanLin xHat + ssm.D.toEuclideanLin (ssm.Su u)
  let zTrue : EuclideanSpace ℝ ιy := ssm.C.toEuclideanLin x + ssm.D.toEuclideanLin (ssm.Su u)
  let w : EuclideanSpace ℝ ιy := zHat - zTrue
  let r : EuclideanSpace ℝ ιy := (ssm.Sy zHat - ssm.Sy zTrue) - α_y • w
  have hrw : ‖r‖ ≤ β_y * ‖w‖ := hSy.norm_sub_smul_le zHat zTrue
  obtain ⟨Δ, hΔ, hΔ_eq⟩ := exists_l2OpNorm_le_one_mulVec_eq hβ_nn r w hrw
  let A_obs : Matrix ιx ιx ℝ := ssm.A + L * (α_y • 1 + β_y • Δ) * ssm.C
  have he'_eq : e'.ofLp = A_obs *ᵥ e.ofLp := by
    have hw_eq : w.ofLp = ssm.C *ᵥ e.ofLp := by
      have hw' : w = ssm.C.toEuclideanLin e := by
        dsimp only [w, zHat, zTrue, e]
        rw [map_sub]
        abel
      rw [hw']
      rfl
    have hSy_diff : (ssm.Sy zHat - ssm.Sy zTrue).ofLp = (α_y • 1 + β_y • Δ) *ᵥ w.ofLp := by
      have hadd : (ssm.Sy zHat - ssm.Sy zTrue).ofLp = α_y • w.ofLp + r.ofLp := by
        dsimp only [r]
        ext i
        simp
      rw [hadd, ← hΔ_eq]
      simp only [add_mulVec, smul_mulVec, one_mulVec]
    dsimp only [e', A_obs]
    rw [observerStep_def, StructuredStateSpace.stateStep_def, StructuredStateSpace.stateStep_def,
      StructuredStateSpace.outputAt_def, StructuredStateSpace.outputAt_def]
    have hlin : (ssm.A.toEuclideanLin xHat + ssm.B.toEuclideanLin (ssm.Su u) +
        L.toEuclideanLin (ssm.Sy zHat - ssm.Sy zTrue)) -
        (ssm.A.toEuclideanLin x + ssm.B.toEuclideanLin (ssm.Su u)) =
        ssm.A.toEuclideanLin e + L.toEuclideanLin (ssm.Sy zHat - ssm.Sy zTrue) := by
      dsimp only [e]
      rw [map_sub ssm.A.toEuclideanLin xHat x]
      abel
    change ((ssm.A.toEuclideanLin xHat + ssm.B.toEuclideanLin (ssm.Su u) +
        L.toEuclideanLin (ssm.Sy zHat - ssm.Sy zTrue)) -
        (ssm.A.toEuclideanLin x + ssm.B.toEuclideanLin (ssm.Su u))).ofLp = _
    rw [hlin]
    change ssm.A *ᵥ e.ofLp + L *ᵥ (ssm.Sy zHat - ssm.Sy zTrue).ofLp = _
    rw [hSy_diff, hw_eq]
    simp only [add_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hcon := hLMI.posDef_observer_contraction hΔ
  dsimp only at hcon
  have hnn := hcon.posSemidef.dotProduct_mulVec_nonneg e.ofLp
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_nonneg] at hnn
  have hquad_eq : e'.ofLp ⬝ᵥ (Q *ᵥ e'.ofLp) = e.ofLp ⬝ᵥ ((A_obsᵀ * Q * A_obs) *ᵥ e.ofLp) := by
    rw [he'_eq, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_transpose_mulVec, dotProduct_comm]
  rw [hquad_eq]
  exact hnn

/-- Repaired Theorem 2 (`thm:observer_design`) — global exponential convergence of the
Luenberger-like observer estimation error `‖xHat_k - x_k‖` for arbitrary input sequences `u` under
`StateObserverLMIFeasible` and `IncrementalDiskBound`. -/
theorem StateObserverLMIFeasible.exp_error_convergence {ιx ιu ιuBar ιy : Type*}
    [Fintype ιx] [Fintype ιuBar] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιuBar] [DecidableEq ιy]
    {ssm : StructuredStateSpace ιx ιu ιuBar ιy ιy}
    {Q U : Matrix ιx ιx ℝ} {V : Matrix ιx ιy ℝ} {μ_y ν_y η ρ_o : ℝ}
    (hLMI : StateObserverLMIFeasible ssm.A ssm.C Q U V μ_y ν_y η ρ_o)
    (hμν : μ_y ≤ ν_y)
    (hSy : IncrementalDiskBound ((ν_y + μ_y) / 2) ((ν_y - μ_y) / 2) ssm.Sy)
    (x₀ xHat₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) :
    ∃ qLo qHi : ℝ, 0 < qLo ∧ qLo ≤ qHi ∧
      ∀ k : ℕ,
        ‖observerTraj ssm (stateObserverGain U V) xHat₀ u (ssm.outputTraj x₀ u) k -
          ssm.stateTraj x₀ u k‖ ≤
          Real.sqrt (qHi / qLo) * (Real.sqrt (1 - ρ_o)) ^ k * ‖xHat₀ - x₀‖ := by
  simpa only [observerTraj_zero, StructuredStateSpace.stateTraj_zero] using
    exp_norm_bound_of_quad_decay
      (e := fun k ↦ observerTraj ssm (stateObserverGain U V) xHat₀ u (ssm.outputTraj x₀ u) k -
        ssm.stateTraj x₀ u k)
      hLMI.1 hLMI.2.2.1 fun k ↦ by
        simpa only [observerTraj_succ, StructuredStateSpace.stateTraj_succ,
          StructuredStateSpace.outputTraj_def] using
          hLMI.error_quad_decay_step hμν hSy
            (ssm.stateTraj x₀ u k)
            (observerTraj ssm (stateObserverGain U V) xHat₀ u (ssm.outputTraj x₀ u) k)
            (u k)

end StateObserver

/-! ### Counterexample to Literal Theorem 2 (Observer Without Incremental Disk Bound) -/

section StateObserverCounterexample

/-- Counterexample in dimension 1 to literal `thm:observer_design`: `A = 0.9 I`, `B = 0`, `C = I`,
`D = 0`, `μ_y = ν_y = 1`, `Q = 10 I`, `U = 6 I`, `V = -5.4 I`, `η = 1`, `ρ_o = 0.1` satisfy
`StateObserverLMIFeasible` with `L = -0.9 I`. The smooth `(1, 1)`-bi-Lipschitz output scaffolding
`Sy z = -z` causes the estimation error to satisfy `xHat_k - x_k = (9 / 5) ^ k • (xHat₀ - x₀)`
and diverge exponentially whenever `xHat₀ ≠ x₀`. -/
theorem observer_design_biLipschitz_counterexample_dim1 :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (9 / 10 : ℝ) • 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := (10 : ℝ) • 1
    let U : Matrix (Fin 1) (Fin 1) ℝ := (6 : ℝ) • 1
    let V : Matrix (Fin 1) (Fin 1) ℝ := (-(27 / 5) : ℝ) • 1
    let Sy : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun z ↦ -z
    let ssm : StructuredStateSpace (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
      ⟨A, 0, C, 0, id, Sy⟩
    StateObserverLMIFeasible A C Q U V 1 1 1 (1 / 10) ∧
      ContDiff ℝ ∞ Sy ∧
      BiLipschitzWith (Real.toNNReal (1 : ℝ)⁻¹) (Real.toNNReal (1 : ℝ)) Sy ∧
      stateObserverGain U V = (-(9 / 10) : ℝ) • 1 ∧
      ∀ (x₀ xHat₀ : EuclideanSpace ℝ (Fin 1)) (u : ℕ → EuclideanSpace ℝ (Fin 1)),
        (∀ k : ℕ,
          observerTraj ssm (stateObserverGain U V) xHat₀ u (ssm.outputTraj x₀ u) k -
            ssm.stateTraj x₀ u k = ((9 / 5 : ℝ) ^ k) • (xHat₀ - x₀)) ∧
        (xHat₀ ≠ x₀ → Filter.Tendsto
          (fun k ↦ ‖observerTraj ssm (stateObserverGain U V) xHat₀ u (ssm.outputTraj x₀ u) k -
            ssm.stateTraj x₀ u k‖)
          Filter.atTop Filter.atTop) := by
  intro A C Q U V Sy ssm
  obtain ⟨h11, h21, h22, hL0⟩ := scalar_counterexample_blocks_eq (ι := Fin 1)
  have hQ : Q.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 10)
  have hLMI : StateObserverLMIFeasible A C Q U V 1 1 1 (1 / 10) := by
    refine ⟨hQ, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [stateObserverLMIMatrix_def]
    dsimp only [A, C, Q, U, V]
    have h11' : (1 - (1 / 10 : ℝ)) • ((10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) -
        (1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
        (8 : ℝ) • 1 := by
      simpa only [Matrix.transpose_one, Matrix.mul_one] using h11
    have h21' : ((6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * ((9 / 10 : ℝ) • 1) +
        ((1 + 1) / 2 : ℝ) • (((-(27 / 5) : ℝ) • 1) * (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 0 := by
      simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
      norm_num
    have h22' : ((6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) + ((6 : ℝ) • 1)ᵀ - (10 : ℝ) • 1 =
        (2 : ℝ) • 1 := by
      rw [add_comm ((6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))]
      exact h22
    have hβ : ((1 - 1) / 2 : ℝ) = 0 := by norm_num
    rw [h11', h21', Matrix.transpose_zero, h22', hβ, zero_smul, zero_smul]
    exact posDef_diag_three_blocks (by norm_num) (by norm_num) (by norm_num)
  have hL : stateObserverGain U V = (-(9 / 10) : ℝ) • 1 := by
    rw [stateObserverGain_def]
    have hUinv : U⁻¹ = ((1 / 6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
      Matrix.inv_eq_right_inv (by
        dsimp only [U]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
        norm_num)
    dsimp only [V]
    rw [hUinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
    norm_num
  have hSy_bl : BiLipschitzWith (Real.toNNReal (1 : ℝ)⁻¹) (Real.toNNReal (1 : ℝ)) Sy := by
    rw [biLipschitzWith_iff_mul_norm_le zero_lt_one zero_le_one]
    intro u v
    dsimp only [Sy]
    rw [show -u - -v = -(u - v) by abel, norm_neg, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  refine ⟨hLMI, contDiff_id.neg, hSy_bl, hL, fun x₀ xHat₀ u ↦ ?_⟩
  have herr : ∀ k : ℕ,
      observerTraj ssm (stateObserverGain U V) xHat₀ u (ssm.outputTraj x₀ u) k -
        ssm.stateTraj x₀ u k = ((9 / 5 : ℝ) ^ k) • (xHat₀ - x₀) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [observerTraj_succ, observerStep_def, StructuredStateSpace.stateTraj_succ,
        StructuredStateSpace.stateStep_def, StructuredStateSpace.stateStep_def,
        StructuredStateSpace.outputTraj_def, StructuredStateSpace.outputAt_def,
        StructuredStateSpace.outputAt_def, hL]
      have hstep : ∀ x xHat : EuclideanSpace ℝ (Fin 1),
          (A.toEuclideanLin xHat + (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (u m) +
            ((-(9 / 10) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin
              (Sy (C.toEuclideanLin xHat + (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (u m)) -
              Sy (C.toEuclideanLin x + (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (u m)))) -
          (A.toEuclideanLin x + (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (u m)) =
          (9 / 5 : ℝ) • (xHat - x) := by
        intro x xHat
        ext i
        dsimp only [A, C, Sy]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.add_apply,
          PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_mulVec, one_mulVec, zero_mulVec,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        ring
      have hrec := hstep (ssm.stateTraj x₀ u m)
        (observerTraj ssm (stateObserverGain U V) xHat₀ u (ssm.outputTraj x₀ u) m)
      rw [hL] at hrec
      change (A.toEuclideanLin (observerTraj ssm ((-(9 / 10) : ℝ) • 1) xHat₀ u
            (ssm.outputTraj x₀ u) m) +
          (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (u m) +
          ((-(9 / 10) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin
            (Sy (C.toEuclideanLin (observerTraj ssm ((-(9 / 10) : ℝ) • 1) xHat₀ u
              (ssm.outputTraj x₀ u) m) + (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (u m)) -
            Sy (C.toEuclideanLin (ssm.stateTraj x₀ u m) +
              (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (u m)))) -
        (A.toEuclideanLin (ssm.stateTraj x₀ u m) +
          (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (u m)) = _
      rw [hrec, ← hL, ih, smul_smul, pow_succ']
  refine ⟨herr, fun hne ↦ ?_⟩
  have hnorm : (fun k ↦
      ‖observerTraj ssm (stateObserverGain U V) xHat₀ u (ssm.outputTraj x₀ u) k -
        ssm.stateTraj x₀ u k‖) = fun k ↦ (9 / 5 : ℝ) ^ k * ‖xHat₀ - x₀‖ := by
    funext k
    rw [herr k, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num) k)]
  rw [hnorm]
  exact Filter.Tendsto.atTop_mul_const (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 9 / 5))

end StateObserverCounterexample

end Papers.arxiv_2604_07069
