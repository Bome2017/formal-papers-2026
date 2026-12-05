module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mjalled, Martin Mönnigmann, "Learning
   Control-Affine Reduced-Order Models via Autoencoders", arXiv:2606.05045 (v1),
   https://arxiv.org/abs/2606.05045v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05045.SequenceDynamics
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Input-Output Feedback Linearization of Sequence-Based Control-Affine Latent Dynamics

Structural impossibility of full-state feedback linearization for the extended sequence-based
state space and exact input-output feedback linearization of the latent output dynamics
(`arXiv:2606.05045v1`), proved under standard Lean axioms on canonical `EuclideanSpace`,
`Matrix`, `Matrix.pinv`, and `Dynamics.stateRollout` carriers:

1. **Structural obstructions to full-state feedback linearization**: exact column rank
   `(extendedInputMatrix H BTilde ξ).rank = m` (`rank_extendedInputMatrix`), strict rank
   deficiency `rank < extendedDim H r m` (`rank_extendedInputMatrix_lt_extendedDim`),
   nonexistence of right inverses (`not_exists_right_inv_extendedInputMatrix`), forced joint
   linearity of any full-state linearizing feedback law in `(ξ, v)` via input-history buffer
   injection (`fullState_linearization_forces_linear_feedback`), forced linearity of `aTilde`
   under constant `BTilde` (`fullState_linearization_forces_linear_drift`), and concrete
   nonexistence of full-state feedback linearization for quadratic drift even when `BTilde = 1`
   (`not_exists_fullState_linearization_of_nonlinear_drift`).
2. **Output equation and input-output feedback linearization**: latent output readout
   `extendedOutput`, one-step output equation `extendedOutput_extendedStep`, Moore–Penrose
   feedback linearizing law `extendedFeedbackLinearizingLaw`, general right-inverse
   linearization `extendedOutput_rightInverse_law`, right-inverse rank characterization
   `exists_right_inv_btilde_iff_rank_eq`, and full-row-rank input-output feedback linearization
   `prop_cond_FL_extended`.
3. **Minimum-norm optimality, multi-step closed-loop rollout, input AE, and witness**:
   unique minimum-Euclidean-norm optimality `isLeast_norm_extendedFeedbackLinearizingLaw` and
   `eq_extendedFeedbackLinearizingLaw_of_norm_le`, multi-step closed-loop output equivalence
   with `Matrix.controlTrajectory` (`extendedOutput_closedLoop_rollout_eq_controlTrajectory`),
   input-autoencoder corollary (`extendedOutput_inputAe_feedbackLinearization`), and a joint
   12-dimensional (`H = 2, r = 2, m = 3`) non-degenerate witness
   (`exists_nondegenerate_sequence_io_linearization_witness`).

## Main declarations

- `Papers.arxiv_2606_05045.rank_extendedInputMatrix`,
  `Papers.arxiv_2606_05045.rank_extendedInputMatrix_lt_extendedDim`,
  `Papers.arxiv_2606_05045.not_exists_right_inv_extendedInputMatrix`,
  `Papers.arxiv_2606_05045.fullState_linearization_forces_linear_feedback`,
  `Papers.arxiv_2606_05045.fullState_linearization_forces_linear_drift`,
  `Papers.arxiv_2606_05045.not_exists_fullState_linearization_of_nonlinear_drift`.
- `Papers.arxiv_2606_05045.extendedOutput`,
  `Papers.arxiv_2606_05045.extendedOutput_extendedStep`,
  `Papers.arxiv_2606_05045.extendedFeedbackLinearizingLaw`,
  `Papers.arxiv_2606_05045.extendedOutput_rightInverse_law`,
  `Papers.arxiv_2606_05045.exists_right_inv_btilde_iff_rank_eq`,
  `Papers.arxiv_2606_05045.prop_cond_FL_extended`.
- `Papers.arxiv_2606_05045.isLeast_norm_extendedFeedbackLinearizingLaw`,
  `Papers.arxiv_2606_05045.eq_extendedFeedbackLinearizingLaw_of_norm_le`,
  `Papers.arxiv_2606_05045.extendedOutput_closedLoop_rollout_eq_controlTrajectory`,
  `Papers.arxiv_2606_05045.extendedOutput_inputAe_feedbackLinearization`,
  `Papers.arxiv_2606_05045.exists_nondegenerate_sequence_io_linearization_witness`.

## Source correspondence

In `Mjalled_ControlAffine_ROM.tex` (`arXiv:2606.05045v1`):
- `\label{sec:FL}` (extended sequence-based model discussion):
  `rank_extendedInputMatrix`, `rank_extendedInputMatrix_lt_extendedDim`,
  `not_exists_right_inv_extendedInputMatrix`,
  `fullState_linearization_forces_linear_feedback`,
  `fullState_linearization_forces_linear_drift`,
  `not_exists_fullState_linearization_of_nonlinear_drift`.
- `\label{prop:cond-FL-extended}`,
  `\label{eq:proof-in/out linearization}`:
  `extendedOutput`, `extendedOutput_extendedStep`, `extendedFeedbackLinearizingLaw`,
  `extendedOutput_rightInverse_law`, `exists_right_inv_btilde_iff_rank_eq`,
  `prop_cond_FL_extended`, `isLeast_norm_extendedFeedbackLinearizingLaw`,
  `extendedOutput_closedLoop_rollout_eq_controlTrajectory`,
  `extendedOutput_inputAe_feedbackLinearization`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05045

open PaperLib
open scoped BigOperators RealInnerProductSpace

/-! ### Private matrix-to-Euclidean bridges and full-row-rank pseudoinverse helpers -/

private lemma toEuclideanLin_ofLp {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℝ) (v : EuclideanSpace ℝ (Fin d₂)) :
    (M.toEuclideanLin v).ofLp = M.mulVec v.ofLp := by
  simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_toLp {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℝ) (v : Fin d₂ → ℝ) :
    M.toEuclideanLin (WithLp.toLp 2 v) = WithLp.toLp 2 (M.mulVec v) := by
  simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_mul_apply {d₁ d₂ d₃ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℝ) (N : Matrix (Fin d₂) (Fin d₃) ℝ)
    (v : EuclideanSpace ℝ (Fin d₃)) :
    M.toEuclideanLin (N.toEuclideanLin v) = (M * N).toEuclideanLin v := by
  ext i
  change (M.toEuclideanLin (N.toEuclideanLin v)).ofLp i = ((M * N).toEuclideanLin v).ofLp i
  rw [toEuclideanLin_ofLp, toEuclideanLin_ofLp, toEuclideanLin_ofLp, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
  ext i
  change ((1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v).ofLp i = v.ofLp i
  rw [toEuclideanLin_ofLp, Matrix.one_mulVec]

private lemma inner_toEuclideanLin_left {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℝ)
    (x : EuclideanSpace ℝ (Fin d₂)) (y : EuclideanSpace ℝ (Fin d₁)) :
    ⟪M.toEuclideanLin x, y⟫ = ⟪x, M.conjTranspose.toEuclideanLin y⟫ := by
  simp only [PiLp.inner_apply, toEuclideanLin_ofLp, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, star_trivial, RCLike.inner_apply]
  calc ∑ i : Fin d₁, y.ofLp i * ∑ j : Fin d₂, M i j * x.ofLp j
      = ∑ i : Fin d₁, ∑ j : Fin d₂, y.ofLp i * (M i j * x.ofLp j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ j : Fin d₂, ∑ i : Fin d₁, (M i j * y.ofLp i) * x.ofLp j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ j : Fin d₂, (∑ i : Fin d₁, M i j * y.ofLp i) * x.ofLp j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]

private lemma row_le_col_of_rank_eq {r m : ℕ} {B : Matrix (Fin r) (Fin m) ℝ}
    (hB : B.rank = r) : r ≤ m := by
  have hinj : Function.Injective B.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective B).mp (by simpa using hB)
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := B.vecMulLinear) hinj
  simpa [Module.finrank_fin_fun] using hle

private lemma mul_pinv_eq_one_of_rank_eq {r m : ℕ} {B : Matrix (Fin r) (Fin m) ℝ}
    (hB : B.rank = r) : B * B.pinv = 1 := by
  have hinj : Function.Injective B.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective B).mp (by simpa using hB)
  ext i j
  have hrow : (B * B.pinv) i = (1 : Matrix (Fin r) (Fin r) ℝ) i := by
    apply hinj
    change (B * B.pinv * B) i = ((1 : Matrix (Fin r) (Fin r) ℝ) * B) i
    rw [Matrix.mul_pinv_mul_self, Matrix.one_mul]
  exact congrFun hrow j

private lemma rank_eq_of_mul_eq_one {d₁ d₂ : ℕ}
    {B : Matrix (Fin d₁) (Fin d₂) ℝ} {R : Matrix (Fin d₂) (Fin d₁) ℝ}
    (hBR : B * R = 1) : B.rank = d₁ := by
  have hinj : Function.Injective B.vecMul := by
    intro x y hxy
    have hxy' : Matrix.vecMul x B = Matrix.vecMul y B := hxy
    calc x = Matrix.vecMul x (1 : Matrix (Fin d₁) (Fin d₁) ℝ) := (Matrix.vecMul_one x).symm
      _ = Matrix.vecMul x (B * R) := by rw [hBR]
      _ = Matrix.vecMul (Matrix.vecMul x B) R := (Matrix.vecMul_vecMul x B R).symm
      _ = Matrix.vecMul (Matrix.vecMul y B) R := by rw [hxy']
      _ = Matrix.vecMul y (B * R) := Matrix.vecMul_vecMul y B R
      _ = Matrix.vecMul y (1 : Matrix (Fin d₁) (Fin d₁) ℝ) := by rw [hBR]
      _ = y := Matrix.vecMul_one y
  simpa using (Matrix.rank_eq_card_iff_vecMul_injective B).mpr hinj

/-! ### Structural impossibility of full-state feedback linearization -/

/-- For a nonempty input history (`0 < H`), the extended input matrix
$\boldsymbol{\beta}(\boldsymbol{\xi}) \in \mathbb{R}^{d \times m}$ always has full column rank
$m$ at every extended state `ξ`, irrespective of `BTilde`, due to the identity block inserting
the current control input into the final input-history slot. -/
theorem rank_extendedInputMatrix {H r m : ℕ} (hH : 0 < H)
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    (extendedInputMatrix H BTilde ξ).rank = m := by
  have hinj : Function.Injective (extendedInputMatrix H BTilde ξ).mulVec := by
    intro u₁ u₂ hu
    have hLp :
        (extendedInputMatrix H BTilde ξ).toEuclideanLin (WithLp.toLp 2 u₁) =
          (extendedInputMatrix H BTilde ξ).toEuclideanLin (WithLp.toLp 2 u₂) := by
      rw [toEuclideanLin_toLp, toEuclideanLin_toLp, hu]
    have hlast := congrArg
      (fun w ↦ extractInputHistory H w ⟨H - 1, Nat.sub_lt hH zero_lt_one⟩) hLp
    rw [extractInputHistory_extendedInputMatrix,
      extractInputHistory_extendedInputMatrix] at hlast
    have hH1 : (H - 1) + 1 = H := Nat.sub_add_cancel hH
    simp only [hH1, ↓reduceIte] at hlast
    exact congrArg WithLp.ofLp hlast
  simpa using
    (Matrix.rank_eq_card_iff_mulVec_injective (extendedInputMatrix H BTilde ξ)).mpr hinj

/-- When `0 < H` and `0 < r`, the rank of `extendedInputMatrix H BTilde ξ` is strictly smaller
than the extended state dimension $d = (H + 1)r + Hm$. -/
theorem rank_extendedInputMatrix_lt_extendedDim {H r m : ℕ} (hH : 0 < H) (hr : 0 < r)
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    (extendedInputMatrix H BTilde ξ).rank < extendedDim H r m := by
  rw [rank_extendedInputMatrix hH BTilde ξ, extendedDim_eq]
  have hm : m ≤ H * m := Nat.le_mul_of_pos_left m hH
  have hrpos : 0 < (H + 1) * r := Nat.mul_pos (Nat.succ_pos H) hr
  omega

/-- When `0 < H` and `0 < r`, `extendedInputMatrix H BTilde ξ` never admits a right inverse
$R \in \mathbb{R}^{m \times d}$ satisfying
$\boldsymbol{\beta}(\boldsymbol{\xi}) R = \mathbf{I}_d$, ruling out direct right-inverse
full-state feedback linearization at every extended state `ξ`. -/
theorem not_exists_right_inv_extendedInputMatrix {H r m : ℕ} (hH : 0 < H) (hr : 0 < r)
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    ¬ ∃ R : Matrix (Fin m) (Fin (extendedDim H r m)) ℝ,
      extendedInputMatrix H BTilde ξ * R = 1 := by
  rintro ⟨R, hR⟩
  have hrank := rank_eq_of_mul_eq_one hR
  exact (ne_of_lt (rank_extendedInputMatrix_lt_extendedDim hH hr BTilde ξ)) hrank

/-- Input-history nonlinear-injection obstruction: for `0 < H`, if a state-feedback law `κ`
renders the full extended transition linear in `(ξ, v)` with matrices `(Aext, Bext)`, then `κ`
itself must be jointly `ℝ`-linear in `(ξ, v)`, because `κ ξ v` is copied verbatim into the
final input-history slot of the next extended state. -/
theorem fullState_linearization_forces_linear_feedback {H r m : ℕ} (hH : 0 < H)
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (Aext : Matrix (Fin (extendedDim H r m)) (Fin (extendedDim H r m)) ℝ)
    (Bext : Matrix (Fin (extendedDim H r m)) (Fin m) ℝ)
    (κ : EuclideanSpace ℝ (Fin (extendedDim H r m)) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hlin : ∀ ξ v,
      controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde) ξ (κ ξ v) =
        Aext.toEuclideanLin ξ + Bext.toEuclideanLin v)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin (extendedDim H r m)))
    (v₁ v₂ : EuclideanSpace ℝ (Fin m)) (c₁ c₂ : ℝ) :
    κ (c₁ • ξ₁ + c₂ • ξ₂) (c₁ • v₁ + c₂ • v₂) = c₁ • κ ξ₁ v₁ + c₂ • κ ξ₂ v₂ := by
  let sLast : Fin H := ⟨H - 1, Nat.sub_lt hH zero_lt_one⟩
  have hκ : ∀ ξ v,
      κ ξ v = extractInputHistory H (Aext.toEuclideanLin ξ + Bext.toEuclideanLin v) sLast := by
    intro ξ v
    rw [← hlin ξ v]
    exact (extractInputHistory_last_extendedStep hH aTilde BTilde ξ (κ ξ v)).symm
  rw [hκ, hκ, hκ, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    add_add_add_comm, ← smul_add, ← smul_add,
    extractInputHistory_add, extractInputHistory_smul, extractInputHistory_smul]

/-- Under a constant reduced input matrix `BTilde = fun _ ↦ B₀` and nonempty input history
(`0 < H`), existence of a full-state linearizing feedback law `(Aext, Bext, κ)` forces the
reduced drift map `aTilde` itself to be `ℝ`-linear on the extended state space. -/
theorem fullState_linearization_forces_linear_drift {H r m : ℕ} (hH : 0 < H)
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (B₀ : Matrix (Fin r) (Fin m) ℝ)
    (Aext : Matrix (Fin (extendedDim H r m)) (Fin (extendedDim H r m)) ℝ)
    (Bext : Matrix (Fin (extendedDim H r m)) (Fin m) ℝ)
    (κ : EuclideanSpace ℝ (Fin (extendedDim H r m)) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hlin : ∀ ξ v,
      controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H (fun _ ↦ B₀)) ξ
        (κ ξ v) = Aext.toEuclideanLin ξ + Bext.toEuclideanLin v)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (c₁ c₂ : ℝ) :
    aTilde (c₁ • ξ₁ + c₂ • ξ₂) = c₁ • aTilde ξ₁ + c₂ • aTilde ξ₂ := by
  have ha : ∀ ξ,
      aTilde ξ = extractCurrentState H (Aext.toEuclideanLin ξ) - B₀.toEuclideanLin (κ ξ 0) := by
    intro ξ
    have hcur := congrArg (extractCurrentState H) (hlin ξ 0)
    rw [extractCurrentState_extendedStep, map_zero, add_zero] at hcur
    exact eq_sub_of_add_eq hcur
  have hκ0 : κ (c₁ • ξ₁ + c₂ • ξ₂) 0 = c₁ • κ ξ₁ 0 + c₂ • κ ξ₂ 0 := by
    have h := fullState_linearization_forces_linear_feedback hH aTilde (fun _ ↦ B₀)
      Aext Bext κ hlin ξ₁ ξ₂ 0 0 c₁ c₂
    simpa using h
  rw [ha, ha, ha, hκ0, map_add, map_smul, map_smul,
    extractCurrentState_add, extractCurrentState_smul, extractCurrentState_smul,
    map_add, map_smul, map_smul, smul_sub, smul_sub]
  abel

/-- Concrete impossibility of full-state feedback linearization for a nonlinear sequence-based
drift: for any `0 < H` and `0 < r`, even with full-rank constant reduced input matrix
`BTilde _ = 1` on `m = r`, the quadratic drift `ξ ↦ ((extractCurrentState H ξ i) ^ 2)_i` admits
no feedback law `κ` and matrices `(Aext, Bext)` linearizing the full extended state update. -/
theorem not_exists_fullState_linearization_of_nonlinear_drift {H r : ℕ}
    (hH : 0 < H) (hr : 0 < r) :
    ¬ ∃ (Aext : Matrix (Fin (extendedDim H r r)) (Fin (extendedDim H r r)) ℝ)
        (Bext : Matrix (Fin (extendedDim H r r)) (Fin r) ℝ)
        (κ : EuclideanSpace ℝ (Fin (extendedDim H r r)) →
          EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)),
      ∀ ξ v,
        controlAffineStep
          (extendedDrift H (fun ξ ↦ WithLp.toLp 2 fun i ↦ (extractCurrentState H ξ i) ^ 2))
          (extendedInputMatrix H (fun _ ↦ 1)) ξ (κ ξ v) =
          Aext.toEuclideanLin ξ + Bext.toEuclideanLin v := by
  rintro ⟨Aext, Bext, κ, hlin⟩
  let aQuad : EuclideanSpace ℝ (Fin (extendedDim H r r)) → EuclideanSpace ℝ (Fin r) :=
    fun ξ ↦ WithLp.toLp 2 fun i ↦ (extractCurrentState H ξ i) ^ 2
  let i₀ : Fin r := ⟨0, hr⟩
  let e₁ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun _ ↦ 1
  let ξ₁ : EuclideanSpace ℝ (Fin (extendedDim H r r)) := assembleExtendedState 0 0 e₁
  have hcur : extractCurrentState H ξ₁ = e₁ :=
    extractCurrentState_assembleExtendedState 0 0 e₁
  have hadd := fullState_linearization_forces_linear_drift hH aQuad 1 Aext Bext κ hlin
    ξ₁ ξ₁ 1 1
  have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin r) ↦ w i₀) hadd
  simp only [aQuad, one_smul] at hcoord
  change (extractCurrentState H (ξ₁ + ξ₁) i₀) ^ 2 =
    (extractCurrentState H ξ₁ i₀) ^ 2 + (extractCurrentState H ξ₁ i₀) ^ 2 at hcoord
  rw [extractCurrentState_add, hcur] at hcoord
  change ((1 : ℝ) + 1) ^ 2 = 1 ^ 2 + 1 ^ 2 at hcoord
  norm_num at hcoord

/-! ### Output readout equation and exact input-output feedback linearization -/

/-- Latent output readout $\mathbf{y} = \mathbf{C}\boldsymbol{\xi} \in \mathbb{R}^r$ of the
extended sequence-based model, projecting `ξ` onto its final $r$ current-state coordinates via
`extendedOutputMatrix`. -/
noncomputable def extendedOutput (H : ℕ) {r m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) : EuclideanSpace ℝ (Fin r) :=
  (extendedOutputMatrix H r m).toEuclideanLin ξ

/-- Unapplied definition of `extendedOutput`. -/
theorem extendedOutput_def (H : ℕ) {r m : ℕ} :
    extendedOutput H (r := r) (m := m) =
      fun ξ ↦ (extendedOutputMatrix H r m).toEuclideanLin ξ := by rfl

/-- Pointwise evaluation of `extendedOutput` via `extendedOutputMatrix`. -/
theorem extendedOutput_apply (H : ℕ) {r m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    extendedOutput H ξ = (extendedOutputMatrix H r m).toEuclideanLin ξ := by rfl

/-- `extendedOutput` coincides with `extractCurrentState`. -/
@[simp, grind =]
theorem extendedOutput_eq_extractCurrentState (H : ℕ) {r m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    extendedOutput H ξ = extractCurrentState H ξ := by
  rw [extendedOutput_apply, extendedOutputMatrix_toEuclideanLin]

/-- Output readout of an assembled extended state recovers `zCur`. -/
theorem extendedOutput_assembleExtendedState {H r m : ℕ}
    (zHist : Fin H → EuclideanSpace ℝ (Fin r)) (uHist : Fin H → EuclideanSpace ℝ (Fin m))
    (zCur : EuclideanSpace ℝ (Fin r)) :
    extendedOutput H (assembleExtendedState zHist uHist zCur) = zCur := by
  simp

/-- Output readout of the trajectory window `extendedStateAt H z u k` recovers `z k`. -/
theorem extendedOutput_extendedStateAt (H : ℕ) {r m : ℕ}
    (z : ℕ → EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    extendedOutput H (extendedStateAt H z u k) = z k := by
  simp

/-- `extendedOutput` maps `0` to `0`. -/
theorem extendedOutput_zero (H : ℕ) {r m : ℕ} :
    extendedOutput H (0 : EuclideanSpace ℝ (Fin (extendedDim H r m))) = 0 := by
  simp

/-- `extendedOutput` preserves addition. -/
theorem extendedOutput_add (H : ℕ) {r m : ℕ}
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    extendedOutput H (ξ₁ + ξ₂) = extendedOutput H ξ₁ + extendedOutput H ξ₂ := by
  simp

/-- `extendedOutput` commutes with scalar multiplication. -/
theorem extendedOutput_smul (H : ℕ) {r m : ℕ} (c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    extendedOutput H (c • ξ) = c • extendedOutput H ξ := by
  simp

/-- One-step latent output equation: after one extended control-affine transition step from `ξ`
under input `u`, the output $\mathbf{y}_{k+1} = \mathbf{C}\boldsymbol{\xi}_{k+1}$ equals
$\widetilde{\mathbf{a}}(\boldsymbol{\xi}) +
\widetilde{\mathbf{B}}(\boldsymbol{\xi})\mathbf{u}$. -/
theorem extendedOutput_extendedStep (H : ℕ) {r m : ℕ}
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (u : EuclideanSpace ℝ (Fin m)) :
    extendedOutput H
        (controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde) ξ u) =
      aTilde ξ + (BTilde ξ).toEuclideanLin u := by
  rw [extendedOutput_apply, extendedOutputMatrix_extendedStep]

/-- Sequence-based input-output feedback linearizing control law
$\mathbf{u} = \widetilde{\mathbf{B}}(\boldsymbol{\xi})^+ (\bar{\mathbf{A}}\mathbf{y} +
\bar{\mathbf{B}}\mathbf{v} - \widetilde{\mathbf{a}}(\boldsymbol{\xi}))$ using the Moore–Penrose
pseudoinverse `(BTilde ξ).pinv`. -/
noncomputable def extendedFeedbackLinearizingLaw (H : ℕ) {r m : ℕ}
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (BTilde ξ).pinv.toEuclideanLin
    (Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v - aTilde ξ)

/-- Unapplied definition of `extendedFeedbackLinearizingLaw`. -/
theorem extendedFeedbackLinearizingLaw_def (H : ℕ) {r m : ℕ}
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ) :
    extendedFeedbackLinearizingLaw H aTilde BTilde Abar Bbar =
      fun ξ v ↦ (BTilde ξ).pinv.toEuclideanLin
        (Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v - aTilde ξ) := by
  rfl

/-- Pointwise evaluation of `extendedFeedbackLinearizingLaw`. -/
@[simp, grind =]
theorem extendedFeedbackLinearizingLaw_apply (H : ℕ) {r m : ℕ}
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (v : EuclideanSpace ℝ (Fin m)) :
    extendedFeedbackLinearizingLaw H aTilde BTilde Abar Bbar ξ v =
      (BTilde ξ).pinv.toEuclideanLin
        (Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v - aTilde ξ) := by
  rfl

/-- General right-inverse input-output feedback linearization: for any matrix `BR` satisfying
`BTilde ξ * BR = 1`, applying `BR.toEuclideanLin` to
`Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v - aTilde ξ` yields the exact
linear output update `Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v`. -/
theorem extendedOutput_rightInverse_law (H : ℕ) {r m : ℕ}
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (v : EuclideanSpace ℝ (Fin m))
    {BR : Matrix (Fin m) (Fin r) ℝ} (hBR : BTilde ξ * BR = 1) :
    extendedOutput H
        (controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde) ξ
          (BR.toEuclideanLin
            (Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v - aTilde ξ))) =
      Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v := by
  rw [extendedOutput_extendedStep, toEuclideanLin_mul_apply, hBR, toEuclideanLin_one_apply,
    add_sub_cancel]

/-- Right-inverse rank characterization for the reduced input matrix `BTilde ξ`: a right inverse
`BR` with `BTilde ξ * BR = 1` exists if and only if `(BTilde ξ).rank = r`. -/
theorem exists_right_inv_btilde_iff_rank_eq {H r m : ℕ}
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    (∃ BR : Matrix (Fin m) (Fin r) ℝ, BTilde ξ * BR = 1) ↔ (BTilde ξ).rank = r :=
  ⟨fun ⟨_, hBR⟩ ↦ rank_eq_of_mul_eq_one hBR,
    fun hrank ↦ ⟨(BTilde ξ).pinv, mul_pinv_eq_one_of_rank_eq hrank⟩⟩

/-- Exact input-output feedback linearization of the sequence-based control-affine model: if
`BTilde ξ` has full row rank `r` for all `ξ ∈ D`, then at every `ξ ∈ D` and virtual input `v`,
`r ≤ m`, `(BTilde ξ).pinv` is a right inverse of `BTilde ξ`, and
`extendedFeedbackLinearizingLaw` drives the next output to
`Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v`. -/
theorem prop_cond_FL_extended (H : ℕ) {r m : ℕ}
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    (D : Set (EuclideanSpace ℝ (Fin (extendedDim H r m))))
    (hrank : ∀ ξ ∈ D, (BTilde ξ).rank = r)
    {ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))} (hξ : ξ ∈ D)
    (v : EuclideanSpace ℝ (Fin m)) :
    r ≤ m ∧
      BTilde ξ * (BTilde ξ).pinv = 1 ∧
      extendedOutput H
        (controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde) ξ
          (extendedFeedbackLinearizingLaw H aTilde BTilde Abar Bbar ξ v)) =
        Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v := by
  have hB : (BTilde ξ).rank = r := hrank ξ hξ
  have hpinv : BTilde ξ * (BTilde ξ).pinv = 1 := mul_pinv_eq_one_of_rank_eq hB
  refine ⟨row_le_col_of_rank_eq hB, hpinv, ?_⟩
  rw [extendedFeedbackLinearizingLaw_apply]
  exact extendedOutput_rightInverse_law H aTilde BTilde Abar Bbar ξ v hpinv

/-! ### Minimum-norm optimality, multi-step closed-loop rollout, input AE, and witness -/

private lemma norm_sq_eq_add_norm_sq_sub_pinv {r m : ℕ}
    (B : Matrix (Fin r) (Fin m) ℝ) (w : EuclideanSpace ℝ (Fin r))
    {u : EuclideanSpace ℝ (Fin m)} (hu : B.toEuclideanLin u = w) :
    ‖u‖ ^ 2 = ‖B.pinv.toEuclideanLin w‖ ^ 2 + ‖u - B.pinv.toEuclideanLin w‖ ^ 2 := by
  set uStar := B.pinv.toEuclideanLin w
  have huStar : uStar = (B.pinv * B).toEuclideanLin u := by
    rw [← toEuclideanLin_mul_apply, hu]
  have hHerm : (B.pinv * B).conjTranspose = B.pinv * B := (Matrix.isHermitian_pinv_mul B).eq
  have hIdem : (B.pinv * B) * (B.pinv * B) = B.pinv * B := by
    rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
  have horth : ⟪uStar, u - uStar⟫ = 0 := by
    rw [huStar, inner_toEuclideanLin_left, hHerm, map_sub, toEuclideanLin_mul_apply,
      hIdem, sub_self, inner_zero_right]
  have hdecomp : u = uStar + (u - uStar) := (add_sub_cancel uStar u).symm
  calc ‖u‖ ^ 2 = ‖uStar + (u - uStar)‖ ^ 2 := by rw [← hdecomp]
    _ = ‖uStar‖ ^ 2 + 2 * ⟪uStar, u - uStar⟫ + ‖u - uStar‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖uStar‖ ^ 2 + ‖u - uStar‖ ^ 2 := by rw [horth]; ring

/-- Minimum-Euclidean-norm optimality of `extendedFeedbackLinearizingLaw`: when
`(BTilde ξ).rank = r`, `extendedFeedbackLinearizingLaw H aTilde BTilde Abar Bbar ξ v` achieves
the least Euclidean norm among all control inputs `u` realizing the target linear output update
`Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v`. -/
theorem isLeast_norm_extendedFeedbackLinearizingLaw (H : ℕ) {r m : ℕ}
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (v : EuclideanSpace ℝ (Fin m))
    (hrank : (BTilde ξ).rank = r) :
    IsLeast
      ((fun u : EuclideanSpace ℝ (Fin m) ↦ ‖u‖) ''
        {u | extendedOutput H
          (controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde) ξ u) =
            Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v})
      ‖extendedFeedbackLinearizingLaw H aTilde BTilde Abar Bbar ξ v‖ := by
  set uStar := extendedFeedbackLinearizingLaw H aTilde BTilde Abar Bbar ξ v
  refine ⟨⟨uStar, ?_, rfl⟩, ?_⟩
  · exact (prop_cond_FL_extended H aTilde BTilde Abar Bbar {ξ}
      (fun _ h ↦ h ▸ hrank) rfl v).2.2
  · rintro _ ⟨u, hu, rfl⟩
    change extendedOutput H
        (controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde) ξ u) =
      Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v at hu
    rw [extendedOutput_extendedStep] at hu
    have hBu : (BTilde ξ).toEuclideanLin u =
        Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v - aTilde ξ :=
      eq_sub_of_add_eq' hu
    have hpyth := norm_sq_eq_add_norm_sq_sub_pinv (BTilde ξ) _ hBu
    rw [← extendedFeedbackLinearizingLaw_apply H aTilde BTilde Abar Bbar ξ v] at hpyth
    have hle_sq : ‖uStar‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [hpyth]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have habs := sq_le_sq.mp hle_sq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

/-- Uniqueness of the minimum-norm input-output linearizing control: any control `u` achieving
the desired linear output update with `‖u‖ ≤ ‖extendedFeedbackLinearizingLaw ... ξ v‖` equals
`extendedFeedbackLinearizingLaw H aTilde BTilde Abar Bbar ξ v`. -/
theorem eq_extendedFeedbackLinearizingLaw_of_norm_le (H : ℕ) {r m : ℕ}
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (v u : EuclideanSpace ℝ (Fin m))
    (hu : extendedOutput H
        (controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde) ξ u) =
      Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v)
    (hnorm : ‖u‖ ≤ ‖extendedFeedbackLinearizingLaw H aTilde BTilde Abar Bbar ξ v‖) :
    u = extendedFeedbackLinearizingLaw H aTilde BTilde Abar Bbar ξ v := by
  set uStar := extendedFeedbackLinearizingLaw H aTilde BTilde Abar Bbar ξ v
  rw [extendedOutput_extendedStep] at hu
  have hBu : (BTilde ξ).toEuclideanLin u =
      Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v - aTilde ξ :=
    eq_sub_of_add_eq' hu
  have hpyth := norm_sq_eq_add_norm_sq_sub_pinv (BTilde ξ) _ hBu
  rw [← extendedFeedbackLinearizingLaw_apply H aTilde BTilde Abar Bbar ξ v] at hpyth
  have hsq_le : ‖u‖ ^ 2 ≤ ‖uStar‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hdiff_zero : ‖u - uStar‖ ^ 2 = 0 := by linarith [sq_nonneg ‖u - uStar‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_zero))

/-- Multi-step closed-loop output trajectory equivalence: if `∀ ξ, (BTilde ξ).rank = r`, then
along the closed-loop extended-state rollout driven by `extendedFeedbackLinearizingLaw`, the
output coordinate trajectory equals `Matrix.controlTrajectory Abar Bbar` at every time step
`k : ℕ`. -/
theorem extendedOutput_closedLoop_rollout_eq_controlTrajectory (H : ℕ) {r m : ℕ}
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    (hrank : ∀ ξ, (BTilde ξ).rank = r)
    (ξ₀ : EuclideanSpace ℝ (Fin (extendedDim H r m)))
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    (extendedOutput H
      (Dynamics.stateRollout
        (fun _ ξ vk ↦ controlAffineStep (extendedDrift H aTilde)
          (extendedInputMatrix H BTilde) ξ
          (extendedFeedbackLinearizingLaw H aTilde BTilde Abar Bbar ξ vk))
        ξ₀ v k)).ofLp =
      Matrix.controlTrajectory Abar Bbar (extendedOutput H ξ₀).ofLp (fun t ↦ (v t).ofLp) k := by
  let clStep : ℕ → EuclideanSpace ℝ (Fin (extendedDim H r m)) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (extendedDim H r m)) :=
    fun _ ξ vk ↦ controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde) ξ
      (extendedFeedbackLinearizingLaw H aTilde BTilde Abar Bbar ξ vk)
  let yTraj : ℕ → Fin r → ℝ :=
    fun t ↦ (extendedOutput H (Dynamics.stateRollout clStep ξ₀ v t)).ofLp
  have hy : yTraj =
      Dynamics.stateRollout (fun _ y vk ↦ Abar.mulVec y + Bbar.mulVec vk)
        (extendedOutput H ξ₀).ofLp (fun t ↦ (v t).ofLp) := by
    refine (Dynamics.isStateTrajectory_iff_eq_stateRollout
      (fun _ y vk ↦ Abar.mulVec y + Bbar.mulVec vk)
      (extendedOutput H ξ₀).ofLp (fun t ↦ (v t).ofLp) yTraj).mp ⟨?_, ?_⟩
    · simp [yTraj]
    · intro t
      have hstep := (prop_cond_FL_extended H aTilde BTilde Abar Bbar Set.univ
        (fun ξ _ ↦ hrank ξ) (Set.mem_univ (Dynamics.stateRollout clStep ξ₀ v t)) (v t)).2.2
      simp only [yTraj, Dynamics.stateRollout_succ, clStep]
      rw [hstep]
      ext i
      change ((Abar.toEuclideanLin _ + Bbar.toEuclideanLin _).ofLp) i = _
      rw [PiLp.add_apply, toEuclideanLin_ofLp, toEuclideanLin_ofLp]
      rfl
  rw [Dynamics.stateRollout_linear_eq_controlTrajectory] at hy
  exact congrFun hy k

/-- Input-autoencoder corollary for sequence-based input-output feedback linearization: when
`(BTilde ξ).rank = r` on latent input space $\mathbb{R}^{m'}$ and `(Eu, Du)` reconstructs the
latent linearizing command `u' = extendedFeedbackLinearizingLaw H aTilde BTilde Abar Bbar ξ v`
(`Eu (Du u') = u'`), physical actuation `u = Du u'` encoded through `Eu` achieves exact linear
output dynamics `Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v`. -/
theorem extendedOutput_inputAe_feedbackLinearization (H : ℕ) {r m m' : ℕ}
    (Eu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (Du : EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m))
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m')) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m')) → Matrix (Fin r) (Fin m') ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m') ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m'))) (v : EuclideanSpace ℝ (Fin m'))
    (hrank : (BTilde ξ).rank = r)
    (hEuDu : Eu (Du (extendedFeedbackLinearizingLaw H aTilde BTilde Abar Bbar ξ v)) =
      extendedFeedbackLinearizingLaw H aTilde BTilde Abar Bbar ξ v) :
    extendedOutput H
        (controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde) ξ
          (Eu (Du (extendedFeedbackLinearizingLaw H aTilde BTilde Abar Bbar ξ v)))) =
      Abar.toEuclideanLin (extendedOutput H ξ) + Bbar.toEuclideanLin v := by
  rw [hEuDu]
  exact (prop_cond_FL_extended H aTilde BTilde Abar Bbar {ξ}
    (fun _ h ↦ h ▸ hrank) rfl v).2.2

/-- Joint non-degenerate witness on `H = 2, r = 2, m = 3` (`extendedDim 2 2 3 = 12`): there
exist a genuinely nonlinear history-dependent drift `aTilde`, a state-dependent $2 \times 3$
input matrix map `BTilde`, and nonzero target matrices `(Abar, Bbar)` such that simultaneously
`BTilde ξ` has full row rank `2` everywhere, `extendedFeedbackLinearizingLaw` achieves exact
input-output linearization for all `ξ` and `v`, and `extendedInputMatrix 2 BTilde ξ` admits no
right inverse at any `ξ`. -/
theorem exists_nondegenerate_sequence_io_linearization_witness :
    ∃ (aTilde : EuclideanSpace ℝ (Fin (extendedDim 2 2 3)) → EuclideanSpace ℝ (Fin 2))
      (BTilde : EuclideanSpace ℝ (Fin (extendedDim 2 2 3)) → Matrix (Fin 2) (Fin 3) ℝ)
      (Abar : Matrix (Fin 2) (Fin 2) ℝ) (Bbar : Matrix (Fin 2) (Fin 3) ℝ),
      (∃ ξ₁ ξ₂, aTilde (ξ₁ + ξ₂) ≠ aTilde ξ₁ + aTilde ξ₂) ∧
      (∃ ξ₁ ξ₂, BTilde ξ₁ ≠ BTilde ξ₂) ∧
      (∀ ξ, (BTilde ξ).rank = 2) ∧
      (∀ ξ v,
        extendedOutput 2
          (controlAffineStep (extendedDrift 2 aTilde) (extendedInputMatrix 2 BTilde) ξ
            (extendedFeedbackLinearizingLaw 2 aTilde BTilde Abar Bbar ξ v)) =
          Abar.toEuclideanLin (extendedOutput 2 ξ) + Bbar.toEuclideanLin v) ∧
      (∀ ξ, ¬ ∃ R : Matrix (Fin 3) (Fin (extendedDim 2 2 3)) ℝ,
        extendedInputMatrix 2 BTilde ξ * R = 1) := by
  let aTilde : EuclideanSpace ℝ (Fin (extendedDim 2 2 3)) → EuclideanSpace ℝ (Fin 2) :=
    fun ξ ↦ WithLp.toLp 2 fun i ↦
      (extractCurrentState 2 ξ i) ^ 2 + extractStateHistory 2 ξ 0 i +
        extractInputHistory 2 ξ 0 ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  let BTilde : EuclideanSpace ℝ (Fin (extendedDim 2 2 3)) → Matrix (Fin 2) (Fin 3) ℝ :=
    fun ξ ↦ Matrix.of fun i j ↦ if i.1 = j.1 then 1 + (extractCurrentState 2 ξ i) ^ 2 else 0
  let Abar : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else 0
  let Bbar : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hrank : ∀ ξ, (BTilde ξ).rank = 2 := by
    intro ξ
    apply (exists_right_inv_btilde_iff_rank_eq BTilde ξ).mp
    refine ⟨Matrix.of fun j i ↦
      if j.1 = i.1 then (1 + (extractCurrentState 2 ξ i) ^ 2)⁻¹ else 0, ?_⟩
    ext i₁ i₂
    rw [Matrix.mul_apply]
    let j₀ : Fin 3 := ⟨i₁.1, Nat.lt_succ_of_lt i₁.2⟩
    rw [Finset.sum_eq_single j₀]
    · simp only [BTilde, j₀, Matrix.of_apply, ↓reduceIte, Matrix.one_apply]
      by_cases h12 : i₁ = i₂
      · subst h12
        simp only [↓reduceIte]
        exact mul_inv_cancel₀ (by positivity)
      · have hne : i₁.1 ≠ i₂.1 := fun hv ↦ h12 (Fin.ext hv)
        simp [h12, hne]
    · intro j _ hjne
      have hne : i₁.1 ≠ j.1 := fun hv ↦ hjne (Fin.ext hv.symm)
      simp [BTilde, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 1
  let ξ₁ : EuclideanSpace ℝ (Fin (extendedDim 2 2 3)) :=
    assembleExtendedState (0 : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (0 : Fin 2 → EuclideanSpace ℝ (Fin 3)) e₁
  have hcur₁ : extractCurrentState 2 ξ₁ = e₁ :=
    extractCurrentState_assembleExtendedState _ _ e₁
  have hzh₁ : extractStateHistory 2 ξ₁ 0 = 0 :=
    extractStateHistory_assembleExtendedState _ _ e₁ 0
  have huh₁ : extractInputHistory 2 ξ₁ 0 = 0 :=
    extractInputHistory_assembleExtendedState _ _ e₁ 0
  refine ⟨aTilde, BTilde, Abar, Bbar, ?_, ?_, hrank, ?_, ?_⟩
  · refine ⟨ξ₁, ξ₁, fun heq ↦ ?_⟩
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq
    change (extractCurrentState 2 (ξ₁ + ξ₁) 0) ^ 2 + extractStateHistory 2 (ξ₁ + ξ₁) 0 0 +
        extractInputHistory 2 (ξ₁ + ξ₁) 0 0 =
      ((extractCurrentState 2 ξ₁ 0) ^ 2 + extractStateHistory 2 ξ₁ 0 0 +
          extractInputHistory 2 ξ₁ 0 0) +
        ((extractCurrentState 2 ξ₁ 0) ^ 2 + extractStateHistory 2 ξ₁ 0 0 +
          extractInputHistory 2 ξ₁ 0 0) at h0
    rw [extractCurrentState_add, extractStateHistory_add, extractInputHistory_add,
      hcur₁, hzh₁, huh₁] at h0
    change ((1 : ℝ) + 1) ^ 2 + (0 + 0) + (0 + 0) = (1 ^ 2 + 0 + 0) + (1 ^ 2 + 0 + 0) at h0
    norm_num at h0
  · refine ⟨0, ξ₁, fun heq ↦ ?_⟩
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℝ ↦ M 0 0) heq
    let ξ₀ : EuclideanSpace ℝ (Fin (extendedDim 2 2 3)) := 0
    change (1 + (extractCurrentState 2 ξ₀ 0) ^ 2 : ℝ) =
      1 + (extractCurrentState 2 ξ₁ 0) ^ 2 at h00
    rw [show ξ₀ = 0 from rfl, extractCurrentState_zero, hcur₁] at h00
    change (1 + (0 : ℝ) ^ 2 : ℝ) = 1 + 1 ^ 2 at h00
    norm_num at h00
  · intro ξ v
    exact (prop_cond_FL_extended 2 aTilde BTilde Abar Bbar Set.univ
      (fun w _ ↦ hrank w) (Set.mem_univ ξ) v).2.2
  · intro ξ
    exact not_exists_right_inv_extendedInputMatrix (by decide) (by decide) BTilde ξ

end Papers.arxiv_2606_05045
