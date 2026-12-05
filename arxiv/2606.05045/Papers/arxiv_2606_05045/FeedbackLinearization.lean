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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2606_05045.Defs
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Full-State Feedback Linearization of Control-Affine Latent Dynamics

Full-state feedback linearization theory, right-pseudoinverse characterizations, minimum-norm
optimality, overactuated non-uniqueness, underactuated impossibility, input-autoencoder
compatibility, and non-degenerate nonlinear witnesses for discrete-time control-affine
reduced-order models (`arXiv:2606.05045v1`), proved under standard Lean axioms on canonical
`EuclideanSpace`, `Matrix`, `Matrix.pinv`, `Dynamics.stateRollout`, and
`Matrix.controlTrajectory` carriers:

1. **Right pseudoinverses and Moore–Penrose formulas**: equivalence between existence of a
   right inverse `B * R = 1` and full row rank `B.rank = r`, dimension bound `r ≤ m`,
   impossibility of a right inverse when `m < r`, closed-form Moore–Penrose identity
   `B.pinv = Bᵀ * (B * Bᵀ)⁻¹` with `IsUnit (B * Bᵀ)` under full row rank, and reduction to the
   standard matrix inverse `B⁻¹` in the square nonsingular case `r = m`.
2. **Full-state feedback linearization**: linearizing control law `feedbackLinearizingLaw`,
   general right-inverse substitution `controlAffineStep_rightInverse_law`, domain-localized
   full-state feedback linearization `prop_cond_FL`, and multi-step closed-loop trajectory
   equivalence with `Matrix.controlTrajectory`.
3. **Minimum-norm optimality, non-uniqueness, underactuation, and input autoencoders**:
   Pythagorean norm decomposition `norm_sq_eq_feedbackLinearizingLaw_add`, unique minimum
   Euclidean-norm optimality `isLeast_norm_feedbackLinearizingLaw` and
   `eq_feedbackLinearizingLaw_iff_norm_eq`, non-uniqueness when `r < m`
   (`exists_ne_feedbackLinearizingLaw_of_lt`), range-dimension bound and impossibility of
   arbitrary-target linearization when `m < r` (`not_forall_exists_linearizing_input_of_lt`),
   input-autoencoder feedback linearization (`controlAffineInputAe_feedbackLinearization`), and
   a concrete nonlinear `2 × 3` witness
   (`exists_nondegenerate_fullState_feedbackLinearization_witness`).

## Main declarations

- `Papers.arxiv_2606_05045.mul_pinv_eq_one_of_rank_eq`,
  `Papers.arxiv_2606_05045.exists_right_inv_iff_rank_eq`,
  `Papers.arxiv_2606_05045.rank_eq_imp_le`,
  `Papers.arxiv_2606_05045.not_exists_right_inv_of_lt`,
  `Papers.arxiv_2606_05045.pinv_eq_transpose_mul_inv_of_rank_eq`,
  `Papers.arxiv_2606_05045.pinv_eq_inv_of_rank_eq`.
- `Papers.arxiv_2606_05045.feedbackLinearizingLaw`,
  `Papers.arxiv_2606_05045.controlAffineStep_rightInverse_law`,
  `Papers.arxiv_2606_05045.prop_cond_FL`,
  `Papers.arxiv_2606_05045.closedLoop_rollout_eq_controlTrajectory_on`,
  `Papers.arxiv_2606_05045.closedLoop_rollout_eq_controlTrajectory`.
- `Papers.arxiv_2606_05045.norm_sq_eq_feedbackLinearizingLaw_add`,
  `Papers.arxiv_2606_05045.isLeast_norm_feedbackLinearizingLaw`,
  `Papers.arxiv_2606_05045.eq_feedbackLinearizingLaw_iff_norm_eq`,
  `Papers.arxiv_2606_05045.exists_ne_feedbackLinearizingLaw_of_lt`,
  `Papers.arxiv_2606_05045.finrank_range_inputMatrix_le`,
  `Papers.arxiv_2606_05045.not_forall_exists_linearizing_input_of_lt`,
  `Papers.arxiv_2606_05045.controlAffineInputAe_feedbackLinearization`,
  `Papers.arxiv_2606_05045.exists_nondegenerate_fullState_feedbackLinearization_witness`.

## Source correspondence

In `Mjalled_ControlAffine_ROM.tex` (`arXiv:2606.05045v1`):
- `\label{sec:FL}`,
  `\label{eq:linearizing-law}`: `feedbackLinearizingLaw`, `controlAffineStep_rightInverse_law`,
  `mul_pinv_eq_one_of_rank_eq`, `exists_right_inv_iff_rank_eq`, `rank_eq_imp_le`,
  `prop_cond_FL`, `closedLoop_rollout_eq_controlTrajectory_on`,
  `closedLoop_rollout_eq_controlTrajectory`.
- `\label{eq:r<m}` and post-proof properties in `\label{sec:FL}`:
  `pinv_eq_inv_of_rank_eq`, `pinv_eq_transpose_mul_inv_of_rank_eq`,
  `norm_sq_eq_feedbackLinearizingLaw_add`, `isLeast_norm_feedbackLinearizingLaw`,
  `eq_feedbackLinearizingLaw_iff_norm_eq`, `exists_ne_feedbackLinearizingLaw_of_lt`,
  `not_exists_right_inv_of_lt`, `finrank_range_inputMatrix_le`,
  `not_forall_exists_linearizing_input_of_lt`,
  `controlAffineInputAe_feedbackLinearization`,
  `exists_nondegenerate_fullState_feedbackLinearization_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05045

open PaperLib
open scoped BigOperators RealInnerProductSpace Matrix

/-! ### Right pseudoinverses and Moore–Penrose pseudoinverse formulas -/

section RightPseudoinverse

private lemma mul_right_cancel_of_vecMul_injective {r m : ℕ} {B : Matrix (Fin r) (Fin m) ℝ}
    (hB : Function.Injective B.vecMul) {M₁ M₂ : Matrix (Fin r) (Fin r) ℝ}
    (hM : M₁ * B = M₂ * B) : M₁ = M₂ := by
  refine Matrix.vecMul_injective ?_
  funext x
  apply hB
  change (x ᵥ* M₁) ᵥ* B = (x ᵥ* M₂) ᵥ* B
  rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hM]

/-- If `B : Matrix (Fin r) (Fin m) ℝ` has full row rank `B.rank = r`, then its Moore–Penrose
pseudoinverse `B.pinv` is a right inverse satisfying `B * B.pinv = 1`. -/
theorem mul_pinv_eq_one_of_rank_eq {r m : ℕ} {B : Matrix (Fin r) (Fin m) ℝ}
    (hB : B.rank = r) :
    B * B.pinv = 1 := by
  have hcard : B.rank = Fintype.card (Fin r) := by simpa using hB
  have hvec : Function.Injective B.vecMul :=
    (B.rank_eq_card_iff_vecMul_injective).mp hcard
  refine mul_right_cancel_of_vecMul_injective hvec ?_
  rw [Matrix.mul_pinv_mul_self, Matrix.one_mul]

/-- A matrix `B : Matrix (Fin r) (Fin m) ℝ` admits a right inverse `R` with `B * R = 1` if and
only if `B` has full row rank `B.rank = r`. -/
theorem exists_right_inv_iff_rank_eq {r m : ℕ} (B : Matrix (Fin r) (Fin m) ℝ) :
    (∃ R : Matrix (Fin m) (Fin r) ℝ, B * R = 1) ↔ B.rank = r := by
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun hB ↦ ⟨B.pinv, mul_pinv_eq_one_of_rank_eq hB⟩⟩
  have hvec : Function.Injective B.vecMul := by
    intro x y hxy
    change x ᵥ* B = y ᵥ* B at hxy
    calc
      x = x ᵥ* (B * R) := by rw [hR, Matrix.vecMul_one]
      _ = (x ᵥ* B) ᵥ* R := (Matrix.vecMul_vecMul x B R).symm
      _ = (y ᵥ* B) ᵥ* R := by rw [hxy]
      _ = y ᵥ* (B * R) := Matrix.vecMul_vecMul y B R
      _ = y := by rw [hR, Matrix.vecMul_one]
  simpa using (B.rank_eq_card_iff_vecMul_injective).mpr hvec

/-- Full row rank `B.rank = r` for `B : Matrix (Fin r) (Fin m) ℝ` implies `r ≤ m`. -/
theorem rank_eq_imp_le {r m : ℕ} {B : Matrix (Fin r) (Fin m) ℝ} (hB : B.rank = r) :
    r ≤ m :=
  hB ▸ Matrix.rank_le_width B

/-- In the underactuated regime `m < r`, no matrix `B : Matrix (Fin r) (Fin m) ℝ` admits a
right inverse `R : Matrix (Fin m) (Fin r) ℝ` satisfying `B * R = 1`. -/
theorem not_exists_right_inv_of_lt {r m : ℕ} (B : Matrix (Fin r) (Fin m) ℝ) (hlt : m < r) :
    ¬ ∃ R : Matrix (Fin m) (Fin r) ℝ, B * R = 1 :=
  fun h ↦ hlt.not_ge (rank_eq_imp_le ((exists_right_inv_iff_rank_eq B).mp h))

/-- When `B : Matrix (Fin r) (Fin m) ℝ` has full row rank `B.rank = r`, the Gram matrix
`B * Bᵀ` is invertible and the Moore–Penrose right pseudoinverse equals `Bᵀ * (B * Bᵀ)⁻¹`. -/
theorem pinv_eq_transpose_mul_inv_of_rank_eq {r m : ℕ} {B : Matrix (Fin r) (Fin m) ℝ}
    (hB : B.rank = r) :
    IsUnit (B * Bᵀ) ∧ B.pinv = Bᵀ * (B * Bᵀ)⁻¹ := by
  have hcard : B.rank = Fintype.card (Fin r) := by simpa using hB
  have hvec : Function.Injective B.vecMul :=
    (B.rank_eq_card_iff_vecMul_injective).mp hcard
  have hpinv : B.pinv = Bᵀ * (B * Bᵀ)⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective hvec
  have hmul : (B * Bᵀ) * (B * Bᵀ)⁻¹ = 1 := by
    calc
      (B * Bᵀ) * (B * Bᵀ)⁻¹ = B * (Bᵀ * (B * Bᵀ)⁻¹) := Matrix.mul_assoc _ _ _
      _ = B * B.pinv := by rw [← hpinv]
      _ = 1 := mul_pinv_eq_one_of_rank_eq hB
  have hdet : (B * Bᵀ).det * ((B * Bᵀ)⁻¹).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hdet_ne : (B * Bᵀ).det ≠ 0 := fun h0 ↦ by simp [h0] at hdet
  exact ⟨(B * Bᵀ).isUnit_iff_isUnit_det.mpr hdet_ne.isUnit, hpinv⟩

/-- For a square matrix `B : Matrix (Fin r) (Fin r) ℝ` of full rank `B.rank = r`, `B` is
invertible and its Moore–Penrose pseudoinverse reduces to the standard inverse `B⁻¹`. -/
theorem pinv_eq_inv_of_rank_eq {r : ℕ} {B : Matrix (Fin r) (Fin r) ℝ} (hB : B.rank = r) :
    IsUnit B ∧ B.pinv = B⁻¹ := by
  have hcard : B.rank = Fintype.card (Fin r) := by simpa using hB
  have hvec : Function.Injective B.vecMul :=
    (B.rank_eq_card_iff_vecMul_injective).mp hcard
  have hu : IsUnit B := Matrix.vecMul_injective_iff_isUnit.mp hvec
  exact ⟨hu, Matrix.IsUnit.pinv_eq_inv hu⟩

end RightPseudoinverse

/-! ### Full-state feedback linearization law and closed-loop trajectories -/

section FullStateFeedbackLinearization

private lemma toEuclideanLin_mul_apply {l m n : ℕ} (M : Matrix (Fin l) (Fin m) ℝ)
    (N : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    M.toEuclideanLin (N.toEuclideanLin x) = (M * N).toEuclideanLin x := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Full-state feedback linearizing control law
$\mathbf{u}_k = \mathbf{B}(\mathbf{z}_k)^+
(\bar{\mathbf{A}}\mathbf{z}_k + \bar{\mathbf{B}}\mathbf{v}_k - \mathbf{a}(\mathbf{z}_k))$
mapping latent state `z` and virtual input `v` to the Moore–Penrose minimum-norm control input
in $\mathbb{R}^m$. -/
noncomputable def feedbackLinearizingLaw {r m : ℕ}
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (B z).pinv.toEuclideanLin (Abar.toEuclideanLin z + Bbar.toEuclideanLin v - a z)

theorem feedbackLinearizingLaw_def {r m : ℕ}
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ) :
    feedbackLinearizingLaw a B Abar Bbar =
      fun z v ↦
        (B z).pinv.toEuclideanLin (Abar.toEuclideanLin z + Bbar.toEuclideanLin v - a z) := by
  rfl

@[simp, grind =]
theorem feedbackLinearizingLaw_apply {r m : ℕ}
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (v : EuclideanSpace ℝ (Fin m)) :
    feedbackLinearizingLaw a B Abar Bbar z v =
      (B z).pinv.toEuclideanLin (Abar.toEuclideanLin z + Bbar.toEuclideanLin v - a z) := by
  rfl

/-- Substituting any right inverse `BR` of `B z` (`B z * BR = 1`) applied to
`Abar.toEuclideanLin z + Bbar.toEuclideanLin v - a z` into `controlAffineStep a B z` cancels
the nonlinear drift `a z` and produces the target linear transition
`Abar.toEuclideanLin z + Bbar.toEuclideanLin v`. -/
theorem controlAffineStep_rightInverse_law {r m : ℕ}
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (v : EuclideanSpace ℝ (Fin m))
    {BR : Matrix (Fin m) (Fin r) ℝ} (hBR : B z * BR = 1) :
    controlAffineStep a B z
        (BR.toEuclideanLin (Abar.toEuclideanLin z + Bbar.toEuclideanLin v - a z)) =
      Abar.toEuclideanLin z + Bbar.toEuclideanLin v := by
  rw [controlAffineStep_apply, toEuclideanLin_mul_apply, hBR]
  simp [Matrix.toEuclideanLin]

/-- **Full-state feedback linearization on a domain `D`**: if `(B z).rank = r` for every
`z ∈ D`, then at every `z ∈ D` and for every virtual input `v` one has `r ≤ m`,
`B z * (B z).pinv = 1`, and `controlAffineStep a B z (feedbackLinearizingLaw a B Abar Bbar z v)`
equals the desired linear state update `Abar.toEuclideanLin z + Bbar.toEuclideanLin v`. -/
theorem prop_cond_FL {r m : ℕ}
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    (D : Set (EuclideanSpace ℝ (Fin r))) (hrank : ∀ z ∈ D, (B z).rank = r)
    {z : EuclideanSpace ℝ (Fin r)} (hz : z ∈ D) (v : EuclideanSpace ℝ (Fin m)) :
    r ≤ m ∧ B z * (B z).pinv = 1 ∧
      controlAffineStep a B z (feedbackLinearizingLaw a B Abar Bbar z v) =
        Abar.toEuclideanLin z + Bbar.toEuclideanLin v := by
  have hBz : (B z).rank = r := hrank z hz
  have hpinv : B z * (B z).pinv = 1 := mul_pinv_eq_one_of_rank_eq hBz
  refine ⟨rank_eq_imp_le hBz, hpinv, ?_⟩
  rw [feedbackLinearizingLaw_apply]
  exact controlAffineStep_rightInverse_law a B Abar Bbar z v hpinv

/-- Domain-localized multi-step closed-loop equivalence: whenever the closed-loop rollout stays
inside a domain `D` of full-row-rank input matrices up to step `k`, its coordinate trajectory
equals `Matrix.controlTrajectory Abar Bbar z₀.ofLp (fun t ↦ (v t).ofLp) k`. -/
theorem closedLoop_rollout_eq_controlTrajectory_on {r m : ℕ}
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    (D : Set (EuclideanSpace ℝ (Fin r))) (hrank : ∀ z ∈ D, (B z).rank = r)
    (z₀ : EuclideanSpace ℝ (Fin r)) (v : ℕ → EuclideanSpace ℝ (Fin m)) {k : ℕ}
    (hD : ∀ t < k,
      Dynamics.stateRollout
        (fun _ z w ↦ controlAffineStep a B z (feedbackLinearizingLaw a B Abar Bbar z w))
        z₀ v t ∈ D) :
    (Dynamics.stateRollout
        (fun _ z w ↦ controlAffineStep a B z (feedbackLinearizingLaw a B Abar Bbar z w))
        z₀ v k).ofLp =
      Matrix.controlTrajectory Abar Bbar z₀.ofLp (fun t ↦ (v t).ofLp) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkD :
        Dynamics.stateRollout
          (fun _ z w ↦ controlAffineStep a B z (feedbackLinearizingLaw a B Abar Bbar z w))
          z₀ v k ∈ D := hD k (Nat.lt_succ_self k)
    have hstep := (prop_cond_FL a B Abar Bbar D hrank hkD (v k)).2.2
    have hprev := ih (fun t ht ↦ hD t (Nat.lt_succ_of_lt ht))
    rw [Dynamics.stateRollout_succ, hstep, Matrix.controlTrajectory_succ, ← hprev]
    rfl

/-- Global multi-step closed-loop equivalence: if `(B z).rank = r` for all `z`, then the
closed-loop rollout under `feedbackLinearizingLaw` has coordinates equal to
`Matrix.controlTrajectory Abar Bbar z₀.ofLp (fun t ↦ (v t).ofLp) k` at every step `k : ℕ`. -/
theorem closedLoop_rollout_eq_controlTrajectory {r m : ℕ}
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    (hrank : ∀ z, (B z).rank = r)
    (z₀ : EuclideanSpace ℝ (Fin r)) (v : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    (Dynamics.stateRollout
        (fun _ z w ↦ controlAffineStep a B z (feedbackLinearizingLaw a B Abar Bbar z w))
        z₀ v k).ofLp =
      Matrix.controlTrajectory Abar Bbar z₀.ofLp (fun t ↦ (v t).ofLp) k :=
  closedLoop_rollout_eq_controlTrajectory_on a B Abar Bbar Set.univ
    (fun z _ ↦ hrank z) z₀ v (fun _ _ ↦ Set.mem_univ _)

end FullStateFeedbackLinearization

/-! ### Minimum-norm optimality, non-uniqueness, underactuation, and input autoencoders -/

section OptimalityAndObstructions

private lemma inner_feedbackLinearizingLaw_sub_eq_zero {r m : ℕ}
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (v u : EuclideanSpace ℝ (Fin m))
    (hu : controlAffineStep a B z u = Abar.toEuclideanLin z + Bbar.toEuclideanLin v) :
    ⟪feedbackLinearizingLaw a B Abar Bbar z v,
      u - feedbackLinearizingLaw a B Abar Bbar z v⟫ = 0 := by
  have hBu : (B z).toEuclideanLin u = Abar.toEuclideanLin z + Bbar.toEuclideanLin v - a z := by
    rw [controlAffineStep_apply] at hu
    exact eq_sub_of_add_eq' hu
  let P : Matrix (Fin m) (Fin m) ℝ := (B z).pinv * B z
  have huStar : feedbackLinearizingLaw a B Abar Bbar z v = P.toEuclideanLin u := by
    rw [feedbackLinearizingLaw_apply, ← hBu, toEuclideanLin_mul_apply]
  have hP_herm : Pᴴ = P := Matrix.isHermitian_pinv_mul (B z)
  have hP_idem : P * P = P := by
    dsimp [P]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (B z).pinv (B z) (B z).pinv,
      ← Matrix.mul_assoc (B z).pinv (B z) (B z).pinv, Matrix.pinv_mul_self_mul_pinv]
  rw [huStar, inner_sub_right]
  have hadj : ⟪P.toEuclideanLin u, P.toEuclideanLin u⟫ = ⟪P.toEuclideanLin u, u⟫ := by
    calc
      ⟪P.toEuclideanLin u, P.toEuclideanLin u⟫ =
          ⟪u, Pᴴ.toEuclideanLin (P.toEuclideanLin u)⟫ := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      _ = ⟪u, (Pᴴ * P).toEuclideanLin u⟫ := by rw [toEuclideanLin_mul_apply]
      _ = ⟪u, P.toEuclideanLin u⟫ := by rw [hP_herm, hP_idem]
      _ = ⟪P.toEuclideanLin u, u⟫ := real_inner_comm _ _
  rw [hadj, sub_self]

/-- **Pythagorean norm decomposition**: for any control input `u` solving the one-step
linearization equation
`controlAffineStep a B z u = Abar.toEuclideanLin z + Bbar.toEuclideanLin v`, `‖u‖ ^ 2` splits
into `‖feedbackLinearizingLaw a B Abar Bbar z v‖ ^ 2` plus
`‖u - feedbackLinearizingLaw a B Abar Bbar z v‖ ^ 2`. -/
theorem norm_sq_eq_feedbackLinearizingLaw_add {r m : ℕ}
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (v u : EuclideanSpace ℝ (Fin m))
    (hu : controlAffineStep a B z u = Abar.toEuclideanLin z + Bbar.toEuclideanLin v) :
    ‖u‖ ^ 2 =
      ‖feedbackLinearizingLaw a B Abar Bbar z v‖ ^ 2 +
        ‖u - feedbackLinearizingLaw a B Abar Bbar z v‖ ^ 2 := by
  let uStar := feedbackLinearizingLaw a B Abar Bbar z v
  have horth : ⟪uStar, u - uStar⟫ = 0 :=
    inner_feedbackLinearizingLaw_sub_eq_zero a B Abar Bbar z v u hu
  have hsplit : u = uStar + (u - uStar) := (add_sub_cancel uStar u).symm
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, horth]
  ring

/-- When `(B z).rank = r`, `feedbackLinearizingLaw a B Abar Bbar z v` attains the least
Euclidean norm among all inputs `u` satisfying
`controlAffineStep a B z u = Abar.toEuclideanLin z + Bbar.toEuclideanLin v`. -/
theorem isLeast_norm_feedbackLinearizingLaw {r m : ℕ}
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    {z : EuclideanSpace ℝ (Fin r)} (hB : (B z).rank = r) (v : EuclideanSpace ℝ (Fin m)) :
    IsLeast
      (norm '' {u | controlAffineStep a B z u =
        Abar.toEuclideanLin z + Bbar.toEuclideanLin v})
      ‖feedbackLinearizingLaw a B Abar Bbar z v‖ := by
  let uStar := feedbackLinearizingLaw a B Abar Bbar z v
  refine ⟨⟨uStar, ?_, rfl⟩, ?_⟩
  · exact (prop_cond_FL a B Abar Bbar {z} (fun _ hw ↦ hw ▸ hB) (Set.mem_singleton z) v).2.2
  · rintro _ ⟨u, hu, rfl⟩
    have hpyth := norm_sq_eq_feedbackLinearizingLaw_add a B Abar Bbar z v u hu
    have hsq : ‖uStar‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [hpyth]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg u)).2

/-- Among control inputs `u` solving
`controlAffineStep a B z u = Abar.toEuclideanLin z + Bbar.toEuclideanLin v`, equality of
Euclidean norms `‖u‖ = ‖feedbackLinearizingLaw a B Abar Bbar z v‖` holds if and only if
`u = feedbackLinearizingLaw a B Abar Bbar z v`. -/
theorem eq_feedbackLinearizingLaw_iff_norm_eq {r m : ℕ}
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (v u : EuclideanSpace ℝ (Fin m))
    (hu : controlAffineStep a B z u = Abar.toEuclideanLin z + Bbar.toEuclideanLin v) :
    ‖u‖ = ‖feedbackLinearizingLaw a B Abar Bbar z v‖ ↔
      u = feedbackLinearizingLaw a B Abar Bbar z v := by
  refine ⟨fun hnorm ↦ ?_, fun heq ↦ congrArg norm heq⟩
  have hpyth := norm_sq_eq_feedbackLinearizingLaw_add a B Abar Bbar z v u hu
  rw [hnorm] at hpyth
  have hdiff_sq : ‖u - feedbackLinearizingLaw a B Abar Bbar z v‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

/-- In the overactuated full-row-rank regime `(B z).rank = r` with `r < m`, the linearizing
control input is non-unique: there exists a distinct control `u ≠ feedbackLinearizingLaw ...`
achieving the same linearized next state `Abar.toEuclideanLin z + Bbar.toEuclideanLin v`. -/
theorem exists_ne_feedbackLinearizingLaw_of_lt {r m : ℕ}
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m) ℝ)
    {z : EuclideanSpace ℝ (Fin r)} (hB : (B z).rank = r) (hlt : r < m)
    (v : EuclideanSpace ℝ (Fin m)) :
    ∃ u : EuclideanSpace ℝ (Fin m),
      u ≠ feedbackLinearizingLaw a B Abar Bbar z v ∧
        controlAffineStep a B z u = Abar.toEuclideanLin z + Bbar.toEuclideanLin v := by
  let L := (B z).toEuclideanLin
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  have hrange : Module.finrank ℝ (LinearMap.range L) = r := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin (B z), hB]
  have hdom : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m :=
    finrank_euclideanSpace_fin
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  obtain ⟨⟨w, hw_mem⟩, hw_ne⟩ :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hker_pos
  have hw_ne_zero : w ≠ 0 := fun h0 ↦ hw_ne (Subtype.ext h0)
  let uStar := feedbackLinearizingLaw a B Abar Bbar z v
  refine ⟨uStar + w, ?_, ?_⟩
  · intro heq
    exact hw_ne_zero (add_left_cancel (heq.trans (add_zero uStar).symm))
  · have huStar :=
      (prop_cond_FL a B Abar Bbar {z} (fun _ hw ↦ hw ▸ hB) (Set.mem_singleton z) v).2.2
    have hLw : L w = 0 := LinearMap.mem_ker.mp hw_mem
    rw [controlAffineStep_apply, map_add, hLw, add_zero, ← controlAffineStep_apply]
    exact huStar

/-- For any state `z`, the control-input subspace `LinearMap.range (B z).toEuclideanLin` has
dimension at most `m`. -/
theorem finrank_range_inputMatrix_le {r m : ℕ}
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin r)) :
    Module.finrank ℝ (LinearMap.range (B z).toEuclideanLin) ≤ m := by
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin (B z)]
  exact Matrix.rank_le_width (B z)

/-- **Underactuated impossibility when `m < r`**: if `m < r` and
`Bbar : Matrix (Fin r) (Fin r) ℝ` is invertible (`IsUnit Bbar`), then at every state `z` it is
impossible to realize all virtual inputs `v : EuclideanSpace ℝ (Fin r)` via
`controlAffineStep a B z u`. -/
theorem not_forall_exists_linearizing_input_of_lt {r m : ℕ}
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (Abar Bbar : Matrix (Fin r) (Fin r) ℝ) (hBbar : IsUnit Bbar) (hlt : m < r)
    (z : EuclideanSpace ℝ (Fin r)) :
    ¬ ∀ v : EuclideanSpace ℝ (Fin r), ∃ u : EuclideanSpace ℝ (Fin m),
      controlAffineStep a B z u = Abar.toEuclideanLin z + Bbar.toEuclideanLin v := by
  intro hall
  have hmul : Bbar * Bbar⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Bbar (Bbar.isUnit_iff_isUnit_det.mp hBbar)
  have htop : LinearMap.range (B z).toEuclideanLin = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    let v : EuclideanSpace ℝ (Fin r) :=
      Bbar⁻¹.toEuclideanLin (a z + y - Abar.toEuclideanLin z)
    obtain ⟨u, hu⟩ := hall v
    refine ⟨u, ?_⟩
    have hBv : Bbar.toEuclideanLin v = a z + y - Abar.toEuclideanLin z := by
      dsimp [v]
      rw [toEuclideanLin_mul_apply, hmul]
      simp [Matrix.toEuclideanLin]
    rw [controlAffineStep_apply, hBv, add_sub_cancel] at hu
    exact add_left_cancel hu
  have hle := finrank_range_inputMatrix_le B z
  rw [htop, finrank_top, finrank_euclideanSpace_fin] at hle
  exact hlt.not_ge hle

/-- **Input-autoencoder feedback linearization**: when the latent input matrix
`B z : Matrix (Fin r) (Fin m') ℝ` has full row rank `(B z).rank = r` and the input
encoder-decoder pair `(Eu, Du)` exactly reconstructs the latent linearizing input
`u' = feedbackLinearizingLaw a B Abar Bbar z v` via `Eu (Du u') = u'`, applying the decoded
physical control `Du u'` yields `r ≤ m'` and exact linearized transition
`Abar.toEuclideanLin z + Bbar.toEuclideanLin v`. -/
theorem controlAffineInputAe_feedbackLinearization {r m m' : ℕ}
    (Eu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (Du : EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m') ℝ)
    (Abar : Matrix (Fin r) (Fin r) ℝ) (Bbar : Matrix (Fin r) (Fin m') ℝ)
    {z : EuclideanSpace ℝ (Fin r)} (hB : (B z).rank = r) (v : EuclideanSpace ℝ (Fin m'))
    (hAE : Eu (Du (feedbackLinearizingLaw a B Abar Bbar z v)) =
      feedbackLinearizingLaw a B Abar Bbar z v) :
    r ≤ m' ∧
      controlAffineStep a B z (Eu (Du (feedbackLinearizingLaw a B Abar Bbar z v))) =
        Abar.toEuclideanLin z + Bbar.toEuclideanLin v := by
  obtain ⟨hle, _, hlin⟩ :=
    prop_cond_FL a B Abar Bbar {z} (fun _ hw ↦ hw ▸ hB) (Set.mem_singleton z) v
  rw [hAE]
  exact ⟨hle, hlin⟩

end OptimalityAndObstructions

/-! ### Non-degenerate nonlinear witness on $\mathbb{R}^2$ with $\mathbb{R}^3$ actuation -/

section NondegenerateWitness

private def witnessDrift (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(z 0) ^ 3 + (z 1) ^ 2, (z 1) ^ 3 - z 0 * z 1]

private def witnessInputMatrix (z : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1 + (z 0) ^ 2, 0, 0], ![z 0 * z 1, 1 + (z 1) ^ 2, 1]]

private lemma witnessInputMatrix_rank (z : EuclideanSpace ℝ (Fin 2)) :
    (witnessInputMatrix z).rank = 2 := by
  have hvec : Function.Injective (witnessInputMatrix z).vecMul := by
    intro x y hxy
    have h1 := congrFun hxy 1
    simp [witnessInputMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h1
    have hpos1 : (0 : ℝ) < 1 + (z 1) ^ 2 := by positivity
    have hx1 : x 1 = y 1 := h1.resolve_right hpos1.ne'
    have h0 := congrFun hxy 0
    simp [witnessInputMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hx1] at h0
    have hpos0 : (0 : ℝ) < 1 + (z 0) ^ 2 := by positivity
    have hx0 : x 0 = y 0 := h0.resolve_right hpos0.ne'
    funext i
    fin_cases i
    · exact hx0
    · exact hx1
  simpa using ((witnessInputMatrix z).rank_eq_card_iff_vecMul_injective).mpr hvec

/-- **Non-degenerate intended-domain witness**: there exist a genuinely nonlinear
cubic/quadratic drift map `a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` and a
state-dependent rectangular `2 × 3` input matrix
`B : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 3) ℝ` with strictly positive
state-dependent diagonal entries `1 + (z 0) ^ 2` and `1 + (z 1) ^ 2` such that `(B z).rank = 2`
everywhere, `feedbackLinearizingLaw` achieves exact full-state linearization for every target
pair `(Abar, Bbar)`, and every target state transition admits strictly larger-norm alternative
linearizing controls (`2 < 3`). -/
theorem exists_nondegenerate_fullState_feedbackLinearization_witness :
    ∃ (a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (B : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 3) ℝ),
      (∃ z₁ z₂, a (z₁ + z₂) ≠ a z₁ + a z₂) ∧
      (∀ z, B z 0 0 = 1 + (z 0) ^ 2 ∧ B z 1 1 = 1 + (z 1) ^ 2 ∧
        0 < B z 0 0 ∧ 0 < B z 1 1) ∧
      (∃ z₁ z₂, B z₁ ≠ B z₂) ∧
      (∀ z, (B z).rank = 2) ∧
      (∀ (Abar : Matrix (Fin 2) (Fin 2) ℝ) (Bbar : Matrix (Fin 2) (Fin 3) ℝ)
        (z : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 3)),
        controlAffineStep a B z (feedbackLinearizingLaw a B Abar Bbar z v) =
          Abar.toEuclideanLin z + Bbar.toEuclideanLin v ∧
        ∃ u : EuclideanSpace ℝ (Fin 3),
          u ≠ feedbackLinearizingLaw a B Abar Bbar z v ∧
          controlAffineStep a B z u = Abar.toEuclideanLin z + Bbar.toEuclideanLin v ∧
          ‖feedbackLinearizingLaw a B Abar Bbar z v‖ < ‖u‖) := by
  refine ⟨witnessDrift, witnessInputMatrix, ?_, ?_, ?_, witnessInputMatrix_rank, ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    refine ⟨e₀, e₀, ?_⟩
    intro hlin
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hlin
    simp [witnessDrift, e₀] at h0
    norm_num at h0
  · intro z
    refine ⟨rfl, rfl, ?_, ?_⟩
    · change 0 < 1 + (z 0) ^ 2
      positivity
    · change 0 < 1 + (z 1) ^ 2
      positivity
  · refine ⟨0, WithLp.toLp 2 ![1, 0], ?_⟩
    intro hB
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℝ ↦ M 0 0) hB
    simp [witnessInputMatrix] at h00
  · intro Abar Bbar z v
    have hrank := witnessInputMatrix_rank z
    have hFL :=
      (prop_cond_FL witnessDrift witnessInputMatrix Abar Bbar Set.univ
        (fun w _ ↦ witnessInputMatrix_rank w) (Set.mem_univ z) v).2.2
    obtain ⟨u, hne, hu⟩ :=
      exists_ne_feedbackLinearizingLaw_of_lt witnessDrift witnessInputMatrix Abar Bbar hrank
        (by decide : 2 < 3) v
    refine ⟨hFL, u, hne, hu, ?_⟩
    have hle : ‖feedbackLinearizingLaw witnessDrift witnessInputMatrix Abar Bbar z v‖ ≤ ‖u‖ :=
      (isLeast_norm_feedbackLinearizingLaw witnessDrift witnessInputMatrix Abar Bbar hrank v).2
        ⟨u, hu, rfl⟩
    have hnorm_ne :
        ‖u‖ ≠ ‖feedbackLinearizingLaw witnessDrift witnessInputMatrix Abar Bbar z v‖ :=
      fun heq ↦ hne
        ((eq_feedbackLinearizingLaw_iff_norm_eq witnessDrift witnessInputMatrix Abar Bbar z v
          u hu).mp heq)
    exact lt_of_le_of_ne hle hnorm_ne.symm

end NondegenerateWitness

end Papers.arxiv_2606_05045
