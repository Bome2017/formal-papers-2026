module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihoon Hong, Alice Chan, Qiyue Dai, Julian
   Skifstad, Glen Chou, "Activation Steering of Video Generation Models via Reduced-Order Linear
   Optimal Control", arXiv:2606.04775 (v1), https://arxiv.org/abs/2606.04775. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04775.TrackingBounds

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Neighborhood-Exit Counterexample and Multi-Dimensional LA-LQR Realizations

Concrete intended-domain instantiations and sharpness counterexamples for the projection-calibrated
LA-LQR tracking theory (`arXiv:2606.04775v1`), proved under standard Lean axioms:

1. **Neighborhood-exit counterexample (`exists_neighborhood_exit_counterexample`)**: constructs a
   smooth raw dynamical system on `Fin 2` projected via a row-orthonormal matrix onto `Fin 1` with
   control space `Fin 1`, genuine LTV LQR Riccati feedback gains `Matrix.ltvLqrGain` (`Q = 1 ⪰ 0`,
   `R = 1 ≻ 0`, `QH = 1 ⪰ 0`), `6`-Lipschitz Fréchet derivative, and valid `(6 / 2)` quadratic
   Taylor remainder bound throughout `U = Metric.ball 0 1`, where a bounded null-space discrepancy
   at step `1` drives step `2` outside `U` and strictly violates both the latent tracking bound and
   the raw linear feature setpoint bound at `s = 3` (`48 < 64`).
2. **Joint 4D-to-2D nonlinear LA-LQR realization**
   (`exists_joint_multidim_la_lqr_tracking_witness`):
   instantiates contrastive prompt activations on `Fin 4`, strict dimensionality reduction to
   `Fin 2` (`0 < γ_3 = 3 / 5 < 1`), smooth nonlinear raw dynamics with quadratic state nonlinearity
   and retained-to-null coupling, nonzero reduced Jacobians `(Atilde, Btilde)`, genuine nonzero
   Riccati gains `K 1 ≠ 0`, nonzero initial deviation, nonzero null-space discrepancy `ω 1 ≠ 0`,
   and nonzero discarded feature loss, verifying closed-ball invariance on `Metric.closedBall 0
   (1 / 2)` and both calibrated LA-LQR tracking bounds simultaneously.

## Main declarations

- `Papers.arxiv_2606_04775.exists_neighborhood_exit_counterexample`
- `Papers.arxiv_2606_04775.exists_joint_multidim_la_lqr_tracking_witness`

## Source correspondence

Compiled `arxiv.tex` (`arXiv:2606.04775v1`):
- Theorem 4.2 (`\label{thm:latent_tracking_projection_loss}`, L602--642), Theorem A.2
  (`\label{thm:app_latent_tracking_projection_loss}`, L934--1034), Corollary 4.3
  (`\label{cor:raw_lfs_tracking_latent_lqr}`, L645--689), and Corollary A.3
  (`\label{cor:app_raw_lfs_tracking_latent_lqr}`, L1036--1103):
  `exists_neighborhood_exit_counterexample`, `exists_joint_multidim_la_lqr_tracking_witness`.

## Formalization Notes

Accompanies `README.md#formalization-notes` by providing the compiling genuine-carrier
counterexample `exists_neighborhood_exit_counterexample` when closed-loop neighborhood containment
is omitted from Theorem 4.2 and Corollary 4.3.
-/

public section

namespace Papers.arxiv_2606_04775

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

section CounterexampleAndRealization

private lemma norm_toLp_sq_eq_dotProduct {α : Type*} [Fintype α] (v : α → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma norm_toLp_finOne_eq (v : Fin 1 → ℝ) : ‖WithLp.toLp 2 v‖ = |v 0| := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = |v 0| ^ 2 := by
    rw [norm_toLp_sq_eq_dotProduct, sq_abs]
    simp [dotProduct, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma l2_opNorm_diagonal_const_fin2 {c : ℝ} (hc : 0 ≤ c) :
    ‖Matrix.diagonal fun _ : Fin 2 ↦ c‖ = c := by
  rw [Matrix.l2_opNorm_diagonal, Pi.norm_def, Finset.sup_const Finset.univ_nonempty,
    coe_nnNorm, Real.norm_of_nonneg hc]

private lemma smulRight_single_comp_proj_norm_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (i : n) (j : n ⊕ m) :
    ‖(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ))).comp
        (EuclideanSpace.proj j : EuclideanSpace ℝ (n ⊕ m) →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hπ : |v j| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v j
  have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  simpa [ContinuousLinearMap.smulRight_apply, norm_smul, h1] using hπ

/-- **Neighborhood-exit counterexample on genuine raw/latent/control carriers** (`Fin 2 → Fin 1`
with control `Fin 1`): there exist row-orthonormal projections `P`, smooth polynomial raw dynamics
`f` whose lifted map satisfies `g s z u = ![(z 0) ^ 3]`, exact Jacobians `(Atilde, Btilde) = 0` at
`(zBar, uBar) = (0, 0)`, genuine LTV LQR Riccati gains `K s = Matrix.ltvLqrGain ...` (`Q = 1 ⪰ 0`,
`R = 1 ≻ 0`, `QH = 1 ⪰ 0`), and a raw rollout `x (i + 1) = f i (x i) (u i)` with exact
`ω i = projectedNullDiscrepancy ...` such that on `U = Metric.ball 0 1` the Fréchet derivative is
`6`-Lipschitz and the `(6 / 2)` quadratic Taylor remainder bound holds everywhere on `U`, yet
`ω 1 = ![4]` drives step `2` out of `U` and strictly violates both the latent tracking bound and
the raw LFS tracking bound at `s = 3` (`48 < 64`) when trajectory containment in `U` is omitted. -/
theorem exists_neighborhood_exit_counterexample :
    ∃ (P : ℕ → Matrix (Fin 1) (Fin 2) ℝ)
      (f : ℕ → (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (nBar vx x : ℕ → Fin 2 → ℝ)
      (Atilde Btilde K Q R : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (QH : Matrix (Fin 1) (Fin 1) ℝ)
      (zBar z ω uBar u : ℕ → Fin 1 → ℝ) (ξ : ℕ → ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))),
      let g := fun s ↦ projectedStepMap (P (s + 1)) (P s) (f s) (nBar s)
      let Ahat := fun i ↦ Atilde i - Btilde i * K i
      let vz3 := projectedFeatureDirection (P 3) (vx 3)
      U = Metric.ball (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1 ∧
      (∀ s, IsRowOrthonormal (P s) ∧ P s *ᵥ nBar s = 0 ∧
        ‖WithLp.toLp 2 (vx s)‖ = 1 ∧ projectionRetentionFactor (P s) (vx s) = 1) ∧
      (∀ s z v, g s z v = ![(z 0) ^ 3]) ∧
      (∀ s, (Q s).PosSemidef ∧ (R s).PosDef) ∧ QH.PosSemidef ∧
      (∀ s, K s = Matrix.ltvLqrGain Atilde Btilde Q R QH 4 s ∧ K s = 0) ∧
      (∀ s, Differentiable ℝ
        (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
          WithLp.toLp 2 (g s (zBar s + y.ofLp ∘ Sum.inl) (uBar s + y.ofLp ∘ Sum.inr))) ∧
        (∀ dz du : Fin 1 → ℝ,
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
            WithLp.toLp 2 (g s (zBar s + y.ofLp ∘ Sum.inl) (uBar s + y.ofLp ∘ Sum.inr)))
            0 (WithLp.toLp 2 (Sum.elim dz du)) =
              WithLp.toLp 2 (Atilde s *ᵥ dz + Btilde s *ᵥ du)) ∧
        LipschitzOnWith 6
          (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
            WithLp.toLp 2 (g s (zBar s + y.ofLp ∘ Sum.inl) (uBar s + y.ofLp ∘ Sum.inr)))) U) ∧
      (∀ i ∈ Finset.Ico 1 3, ∀ (dz du : Fin 1 → ℝ),
        WithLp.toLp 2 (Sum.elim dz du) ∈ U →
          ‖WithLp.toLp 2 (Dynamics.nonlinearStepRemainder g Atilde Btilde zBar uBar i dz du)‖ ≤
            ((6 : ℝ) / 2) * ‖WithLp.toLp 2 (Sum.elim dz du)‖ ^ 2) ∧
      (∀ i ∈ Finset.Ico 1 3,
        x (i + 1) = f i (x i) (u i) ∧ zBar (i + 1) = g i (zBar i) (uBar i) ∧
        z (i + 1) = g i (z i) (u i) + ω i ∧
        ω i = projectedNullDiscrepancy (P (i + 1)) (P i) (f i) (nBar i) (x i) (u i) ∧
        u i - uBar i = -(K i *ᵥ (z i - zBar i)) ∧ ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i) ∧
      z 3 = latentActivation (P 3) (x 3) ∧
      featureStrength vz3 (zBar 3) =
        calibratedLatentSetpoint 0 0 (projectionRetentionFactor (P 3) (vx 3)) ∧
      WithLp.toLp 2 (Sum.elim (z 2 - zBar 2) (-(K 2 *ᵥ (z 2 - zBar 2)))) ∉ U ∧
      ‖Matrix.ltvStateTransition Ahat 3 1‖ * ‖WithLp.toLp 2 (z 1 - zBar 1)‖ +
        ∑ i ∈ Finset.Ico 1 3,
          ‖Matrix.ltvStateTransition Ahat 3 (i + 1)‖ *
            (ξ i + ((6 : ℝ) / 2) *
              ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) <
        ‖WithLp.toLp 2 (z 3 - zBar 3)‖ ∧
      projectionRetentionFactor (P 3) (vx 3) *
          |vz3 ⬝ᵥ (Matrix.ltvStateTransition Ahat 3 1 *ᵥ (z 1 - zBar 1))| +
        projectionRetentionFactor (P 3) (vx 3) * ∑ i ∈ Finset.Ico 1 3,
          ‖Matrix.replicateRow (Fin 1) vz3 * Matrix.ltvStateTransition Ahat 3 (i + 1)‖ *
            (ξ i + ((6 : ℝ) / 2) *
              ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) +
        |nullFeatureLoss (P 3) (vx 3) (x 3) - 0| <
        |rawTrackingError (vx 3) (x 3) 0| := by
  let P : ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0]]
  let f : ℕ → (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
    fun _ x _ ↦ ![(x 0) ^ 3 + (x 1) ^ 2, 0]
  let nBar : ℕ → Fin 2 → ℝ := fun _ ↦ 0
  let vx : ℕ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let x : ℕ → Fin 2 → ℝ := fun i ↦
    if i = 1 then ![0, 2] else if i = 2 then ![4, 0] else ![64, 0]
  let Atilde : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let Btilde : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let Q : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let R : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let QH : Matrix (Fin 1) (Fin 1) ℝ := 1
  let K : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun s ↦ Matrix.ltvLqrGain Atilde Btilde Q R QH 4 s
  let zBar : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  let uBar : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  let z : ℕ → Fin 1 → ℝ := fun i ↦ latentActivation (P i) (x i)
  let u : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  let ω : ℕ → Fin 1 → ℝ := fun i ↦ if i = 1 then ![4] else 0
  let ξ : ℕ → ℝ := fun i ↦ if i = 1 then 4 else 0
  let U : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := Metric.ball 0 1
  let g := fun s ↦ projectedStepMap (P (s + 1)) (P s) (f s) (nBar s)
  have hP_ortho : ∀ s, IsRowOrthonormal (P s) := fun s ↦ by
    rw [isRowOrthonormal_iff]; ext i j; fin_cases i; fin_cases j
    simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hvx_norm : ∀ s, ‖WithLp.toLp 2 (vx s)‖ = 1 := fun s ↦
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [norm_toLp_sq_eq_dotProduct]; simp [vx, dotProduct, Fin.sum_univ_two]
  have hγ1 : ∀ s, projectionRetentionFactor (P s) (vx s) = 1 := fun s ↦ by
    have hmul : P s *ᵥ vx s = ![1] := by
      ext i; fin_cases i; simp [P, vx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [projectionRetentionFactor_def, hmul, norm_toLp_finOne_eq]; norm_num
  have hg_eq : ∀ s z0 v0, g s z0 v0 = ![(z0 0) ^ 3] := fun s z0 v0 ↦ by
    ext i; fin_cases i
    simp [g, projectedStepMap_apply, P, f, nBar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hK0 : ∀ s, K s = 0 := fun s ↦ by
    simp [K, Matrix.ltvLqrGain_def, Matrix.lqrGain_def, Atilde]
  let π₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ :=
    EuclideanSpace.proj (Sum.inl (0 : Fin 1))
  let ι₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 (1 : ℝ))
  let G : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ (π₀ y ^ 3) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hG_match : ∀ s,
      (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        WithLp.toLp 2 (g s (zBar s + y.ofLp ∘ Sum.inl) (uBar s + y.ofLp ∘ Sum.inr))) = G :=
    fun s ↦ by ext y j; fin_cases j; simp [G, hg_eq, zBar, π₀, EuclideanSpace.single]
  have hG_hasFDeriv : ∀ y, HasFDerivAt G ((3 * (π₀ y) ^ 2) • ι₀.comp π₀) y := fun y ↦ by
    have hcube : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * (π₀ y) ^ 2) (π₀ y) := by
      simpa using hasDerivAt_pow 3 (π₀ y)
    refine ((hcube.comp_hasFDerivAt y π₀.hasFDerivAt).smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).congr_fderiv ?_
    ext v j; fin_cases j; simp [ι₀, ContinuousLinearMap.smulRight_apply]
  have hG_fderiv : ∀ y, fderiv ℝ G y = (3 * (π₀ y) ^ 2) • ι₀.comp π₀ :=
    fun y ↦ (hG_hasFDeriv y).fderiv
  have hdiff_G : Differentiable ℝ G := fun y ↦ (hG_hasFDeriv y).differentiableAt
  have hlip : ∀ s, LipschitzOnWith 6
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        WithLp.toLp 2 (g s (zBar s + y.ofLp ∘ Sum.inl) (uBar s + y.ofLp ∘ Sum.inr)))) U := by
    intro s; rw [hG_match s, lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
    rw [dist_eq_norm, dist_eq_norm, hG_fderiv a, hG_fderiv b, ← sub_smul, norm_smul,
      Real.norm_eq_abs]
    have ha1 : |π₀ a| ≤ 1 := by
      have h1 : |π₀ a| ≤ ‖a‖ := by simpa [π₀] using PiLp.norm_apply_le a (Sum.inl (0 : Fin 1))
      have ha' : ‖a‖ < 1 := by simpa only [U, Metric.mem_ball, dist_zero_right] using ha
      exact h1.trans ha'.le
    have hb1 : |π₀ b| ≤ 1 := by
      have h1 : |π₀ b| ≤ ‖b‖ := by simpa [π₀] using PiLp.norm_apply_le b (Sum.inl (0 : Fin 1))
      have hb' : ‖b‖ < 1 := by simpa only [U, Metric.mem_ball, dist_zero_right] using hb
      exact h1.trans hb'.le
    have hd : |π₀ a - π₀ b| ≤ ‖a - b‖ := by
      simpa [π₀, ← map_sub] using PiLp.norm_apply_le (a - b) (Sum.inl (0 : Fin 1))
    have hfac : |3 * (π₀ a) ^ 2 - 3 * (π₀ b) ^ 2| ≤ 6 * |π₀ a - π₀ b| := by
      rw [show 3 * (π₀ a) ^ 2 - 3 * (π₀ b) ^ 2 = 3 * (π₀ a + π₀ b) * (π₀ a - π₀ b) by ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hsum : |π₀ a + π₀ b| ≤ 2 := (abs_add_le _ _).trans (by linarith)
      nlinarith [abs_nonneg (π₀ a - π₀ b)]
    calc |3 * (π₀ a) ^ 2 - 3 * (π₀ b) ^ 2| * ‖ι₀.comp π₀‖
        ≤ |3 * (π₀ a) ^ 2 - 3 * (π₀ b) ^ 2| * 1 :=
          mul_le_mul_of_nonneg_left (smulRight_single_comp_proj_norm_le 0 (Sum.inl 0))
            (abs_nonneg _)
      _ ≤ ((6 : NNReal) : ℝ) * ‖a - b‖ := by norm_num; nlinarith
  have hrem : ∀ i ∈ Finset.Ico 1 3, ∀ (dz du : Fin 1 → ℝ),
      WithLp.toLp 2 (Sum.elim dz du) ∈ U →
        ‖WithLp.toLp 2 (Dynamics.nonlinearStepRemainder g Atilde Btilde zBar uBar i dz du)‖ ≤
          ((6 : ℝ) / 2) * ‖WithLp.toLp 2 (Sum.elim dz du)‖ ^ 2 := by
    intro i _ dz du hw
    have hw1 : ‖WithLp.toLp 2 (Sum.elim dz du)‖ < 1 := by
      simpa only [U, Metric.mem_ball, dist_zero_right] using hw
    have hdz_le : |dz 0| ≤ 1 := by
      have h0 : |dz 0| ≤ ‖WithLp.toLp 2 (Sum.elim dz du)‖ := by
        simpa using PiLp.norm_apply_le (WithLp.toLp 2 (Sum.elim dz du)) (Sum.inl (0 : Fin 1))
      exact h0.trans hw1.le
    have hdz_sq : (dz 0) ^ 2 ≤ ‖WithLp.toLp 2 (Sum.elim dz du)‖ ^ 2 := by
      rw [Matrix.norm_toLp_sumElim_sq, norm_toLp_finOne_eq, sq_abs]
      linarith [sq_nonneg ‖WithLp.toLp 2 du‖]
    have hrem_eq : Dynamics.nonlinearStepRemainder g Atilde Btilde zBar uBar i dz du =
        ![(dz 0) ^ 3] := by
      ext j; fin_cases j
      simp [Dynamics.nonlinearStepRemainder_apply, hg_eq, zBar, Atilde, Btilde]
    rw [hrem_eq, norm_toLp_finOne_eq]; simp only [Matrix.cons_val_zero, abs_pow]
    calc |dz 0| ^ 3 = |dz 0| * (dz 0) ^ 2 := by rw [pow_succ', sq_abs]
      _ ≤ 1 * ‖WithLp.toLp 2 (Sum.elim dz du)‖ ^ 2 :=
          mul_le_mul hdz_le hdz_sq (sq_nonneg _) zero_le_one
      _ ≤ ((6 : ℝ) / 2) * ‖WithLp.toLp 2 (Sum.elim dz du)‖ ^ 2 := by
          nlinarith [sq_nonneg ‖WithLp.toLp 2 (Sum.elim dz du)‖]
  have hz_vals : z 1 = 0 ∧ z 2 = ![4] ∧ z 3 = ![64] := by
    refine ⟨?_, ?_, ?_⟩ <;> ext j <;> fin_cases j <;>
      simp [z, latentActivation_apply, P, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrollout : ∀ i ∈ Finset.Ico 1 3,
      x (i + 1) = f i (x i) (u i) ∧ zBar (i + 1) = g i (zBar i) (uBar i) ∧
      z (i + 1) = g i (z i) (u i) + ω i ∧
      ω i = projectedNullDiscrepancy (P (i + 1)) (P i) (f i) (nBar i) (x i) (u i) ∧
      u i - uBar i = -(K i *ᵥ (z i - zBar i)) ∧ ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i := by
    intro i hi
    rcases (by have := Finset.mem_Ico.mp hi; omega : i = 1 ∨ i = 2) with rfl | rfl
    · refine ⟨by ext j; fin_cases j <;> norm_num [x, f],
        by ext j; fin_cases j; simp [zBar, hg_eq],
        by ext j; fin_cases j; simp [hz_vals.1, hz_vals.2.1, hg_eq, ω], ?_,
        by simp [u, uBar, hK0], by rw [norm_toLp_finOne_eq]; norm_num [ω, ξ]⟩
      ext j; fin_cases j
      simp [ω, projectedNullDiscrepancy_apply, P, f, nBar, x, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      norm_num
    · refine ⟨by ext j; fin_cases j <;> norm_num [x, f],
        by ext j; fin_cases j; simp [zBar, hg_eq],
        by ext j; fin_cases j; norm_num [hz_vals.2.1, hz_vals.2.2, hg_eq, ω], ?_,
        by simp [u, uBar, hK0], by rw [norm_toLp_finOne_eq]; norm_num [ω, ξ]⟩
      ext j; fin_cases j
      simp [ω, projectedNullDiscrepancy_apply, P, f, nBar, x, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hsq2 : ‖WithLp.toLp 2 (Sum.elim (z 2 - zBar 2) (-(K 2 *ᵥ (z 2 - zBar 2))))‖ ^ 2 =
      (4 : ℝ) ^ 2 := by
    rw [Matrix.norm_toLp_sumElim_sq, hK0, Matrix.zero_mulVec, neg_zero, hz_vals.2.1, sub_zero,
      norm_toLp_finOne_eq]
    norm_num
  have hout : WithLp.toLp 2 (Sum.elim (z 2 - zBar 2) (-(K 2 *ᵥ (z 2 - zBar 2)))) ∉ U := by
    rw [Metric.mem_ball, dist_zero_right, not_lt,
      (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq2]
    norm_num
  let Ahat : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ Atilde i - Btilde i * K i
  have hAhat0 : ∀ i, Ahat i = 0 := fun i ↦ by simp [Ahat, Atilde, Btilde]
  have hΦ31 : Matrix.ltvStateTransition Ahat 3 1 = 0 := by
    change Matrix.ltvStateTransition Ahat (2 + 1) 1 = 0
    rw [Matrix.ltvStateTransition_succ_left Ahat (by norm_num : 1 ≤ 2), hAhat0 2, Matrix.zero_mul]
  have hΦ32 : Matrix.ltvStateTransition Ahat 3 2 = 0 := by
    change Matrix.ltvStateTransition Ahat (2 + 1) 2 = 0
    rw [Matrix.ltvStateTransition_succ_self, hAhat0 2]
  have hΦ33 : Matrix.ltvStateTransition Ahat 3 3 = 1 := Matrix.ltvStateTransition_self Ahat 3
  have h1_norm : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp [Pi.norm_def]
  have hvz3 : projectedFeatureDirection (P 3) (vx 3) = ![1] := by
    ext j; fin_cases j
    rw [projectedFeatureDirection_apply, hγ1 3]
    simp [P, vx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hthm_rhs :
      ‖Matrix.ltvStateTransition Ahat 3 1‖ * ‖WithLp.toLp 2 (z 1 - zBar 1)‖ +
        ∑ i ∈ Finset.Ico 1 3,
          ‖Matrix.ltvStateTransition Ahat 3 (i + 1)‖ *
            (ξ i + ((6 : ℝ) / 2) *
              ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) = 48 := by
    rw [hΦ31, norm_zero, zero_mul, zero_add, Finset.sum_Ico_succ_top (by norm_num : 1 ≤ 2),
      Finset.sum_Ico_succ_top (by norm_num : 1 ≤ 1), Finset.Ico_self, Finset.sum_empty, zero_add,
      show (1 + 1 : ℕ) = 2 by norm_num, show (2 + 1 : ℕ) = 3 by norm_num, hΦ32, hΦ33, norm_zero,
      zero_mul, zero_add, h1_norm, one_mul, hsq2]
    norm_num [ξ]
  have hcor_rhs :
      projectionRetentionFactor (P 3) (vx 3) *
          |projectedFeatureDirection (P 3) (vx 3) ⬝ᵥ
            (Matrix.ltvStateTransition Ahat 3 1 *ᵥ (z 1 - zBar 1))| +
        projectionRetentionFactor (P 3) (vx 3) * ∑ i ∈ Finset.Ico 1 3,
          ‖Matrix.replicateRow (Fin 1) (projectedFeatureDirection (P 3) (vx 3)) *
              Matrix.ltvStateTransition Ahat 3 (i + 1)‖ *
            (ξ i + ((6 : ℝ) / 2) *
              ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) +
        |nullFeatureLoss (P 3) (vx 3) (x 3) - 0| = 48 := by
    have hη3 : nullFeatureLoss (P 3) (vx 3) (x 3) = 0 := by
      simp [nullFeatureLoss_apply, P, vx, x, Matrix.mulVec, dotProduct]
    have hrow1 : ‖Matrix.replicateRow (Fin 1) (![1] : Fin 1 → ℝ) * 1‖ = 1 := by
      rw [Matrix.mul_one, Matrix.l2_opNorm_row_eq_norm_toLp, norm_toLp_finOne_eq]; norm_num
    rw [hγ1 3, one_mul, one_mul, hΦ31, Matrix.zero_mulVec, dotProduct_zero, abs_zero, zero_add,
      hη3, sub_zero, abs_zero, add_zero, Finset.sum_Ico_succ_top (by norm_num : 1 ≤ 2),
      Finset.sum_Ico_succ_top (by norm_num : 1 ≤ 1), Finset.Ico_self, Finset.sum_empty, zero_add,
      show (1 + 1 : ℕ) = 2 by norm_num, show (2 + 1 : ℕ) = 3 by norm_num, hΦ32, hΦ33,
      Matrix.mul_zero, norm_zero, zero_mul, zero_add, hvz3, hrow1, one_mul, hsq2]
    norm_num [ξ]
  have hderiv0 : ∀ s (dz du : Fin 1 → ℝ),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        WithLp.toLp 2 (g s (zBar s + y.ofLp ∘ Sum.inl) (uBar s + y.ofLp ∘ Sum.inr)))
        0 (WithLp.toLp 2 (Sum.elim dz du)) =
          WithLp.toLp 2 (Atilde s *ᵥ dz + Btilde s *ᵥ du) := fun s dz du ↦ by
    rw [hG_match s, hG_fderiv 0]
    simp [π₀, Atilde, Btilde]
  refine ⟨P, f, nBar, vx, x, Atilde, Btilde, K, Q, R, QH, zBar, z, ω, uBar, u, ξ, U,
    rfl, fun s ↦ ⟨hP_ortho s, by simp [nBar], hvx_norm s, hγ1 s⟩, hg_eq,
    fun _ ↦ ⟨Matrix.PosSemidef.one, Matrix.PosDef.one⟩, Matrix.PosSemidef.one,
    fun s ↦ ⟨rfl, hK0 s⟩, fun s ↦ ⟨by rw [hG_match s]; exact hdiff_G, hderiv0 s, hlip s⟩,
    hrem, hrollout, rfl, by simp [featureStrength_apply, zBar, calibratedLatentSetpoint_eq],
    hout, ?_, ?_⟩
  · rw [hthm_rhs, hz_vals.2.2, sub_zero, norm_toLp_finOne_eq]; norm_num
  · rw [hcor_rhs]; simp [rawTrackingError_eq, vx, x, dotProduct, Fin.sum_univ_two]; norm_num

private lemma fourToTwo_riccatiStep_one :
    Matrix.riccatiStep
      (Matrix.diagonal fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.diagonal fun _ : Fin 2 ↦ (7 / 8 : ℝ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  have hS_inv : (Matrix.lqrControlHessian (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1)⁻¹ =
      Matrix.diagonal fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.lqrControlHessian_def, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  rw [Matrix.riccatiStep_def, hS_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp
  all_goals norm_num

private lemma fourToTwo_ltvStateTransition_norm_le_one
    (Ahat : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (hAhat : ∀ k, Ahat k = Matrix.diagonal fun _ : Fin 2 ↦ (1 / 4 : ℝ)) (t j : ℕ) :
    ‖Matrix.ltvStateTransition Ahat t j‖ ≤ 1 := by
  induction t with
  | zero =>
    rw [Matrix.ltvStateTransition_of_le Ahat (Nat.zero_le j)]; exact Matrix.l2_opNorm_one_le
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [Matrix.ltvStateTransition_succ_left Ahat hjk, hAhat k]
      calc ‖(Matrix.diagonal fun _ : Fin 2 ↦ (1 / 4 : ℝ)) * Matrix.ltvStateTransition Ahat k j‖
          ≤ ‖Matrix.diagonal fun _ : Fin 2 ↦ (1 / 4 : ℝ)‖ *
              ‖Matrix.ltvStateTransition Ahat k j‖ := norm_mul_le _ _
        _ ≤ (1 / 4 : ℝ) * 1 := by
            rw [l2_opNorm_diagonal_const_fin2 (by norm_num)]
            exact mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ 1 := by norm_num
    · rw [Matrix.ltvStateTransition_of_le Ahat (by omega)]; exact Matrix.l2_opNorm_one_le

/-- **Joint multi-dimensional intended-domain non-vacuity realization** (`Fin 4 → Fin 2` with
control `Fin 2` at horizon `s = 3`, `H = 4`): there exist contrastive prompt pairs `(xPos, xNeg)`
with nonzero contrastive mean `μ`, row-orthonormal projections `P` (`2 < 4`), unit raw direction
`vx s = unitDirection μ` with strict partial retention `0 < γ_s < 1`, smooth nonlinear raw
dynamics `f` with nonzero quadratic state nonlinearity and retained-to-null coupling, exact
nonzero reduced Jacobians `(Atilde, Btilde)`, genuine nonzero LTV LQR Riccati feedback gains
`K 1 ≠ 0` (`Q ≻ 0`, `R ≻ 0`, `QH ⪰ 0`), and a closed-loop raw rollout
`x (i + 1) = f i (x i) (u i)` with nonzero initial error, nonzero null-space discrepancy
`ω 1 ≠ 0`, and nonzero discarded feature loss such that closed-ball invariance on
`Metric.closedBall 0 (1 / 2)` and the calibrated raw/latent LA-LQR tracking bounds all hold
simultaneously. -/
theorem exists_joint_multidim_la_lqr_tracking_witness :
    ∃ (xPos xNeg : Fin 2 → Fin 4 → ℝ)
      (P : ℕ → Matrix (Fin 2) (Fin 4) ℝ)
      (f : ℕ → (Fin 4 → ℝ) → (Fin 2 → ℝ) → (Fin 4 → ℝ))
      (nBar vx x : ℕ → Fin 4 → ℝ)
      (A : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (B : ℕ → Matrix (Fin 4) (Fin 2) ℝ)
      (Atilde Btilde K Q R : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (QH : Matrix (Fin 2) (Fin 2) ℝ)
      (zBar z ω uBar u : ℕ → Fin 2 → ℝ) (L : ℕ → NNReal) (ξ : ℕ → ℝ),
      let μ := meanContrastiveVector xPos xNeg
      let γ3 := projectionRetentionFactor (P 3) (vx 3)
      let vz3 := projectedFeatureDirection (P 3) (vx 3)
      let Ahat := fun i ↦ Atilde i - Btilde i * K i
      μ ≠ 0 ∧
      (∀ s, IsRowOrthonormal (P s) ∧ vx s = unitDirection μ) ∧
      0 < γ3 ∧ γ3 < 1 ∧
      (∀ s, Atilde s = projectedStateJacobian (P (s + 1)) (P s) (A s) ∧
        Btilde s = projectedInputJacobian (P (s + 1)) (B s)) ∧
      Atilde 1 ≠ 0 ∧ Btilde 1 ≠ 0 ∧
      (∀ k < 4, (Q k).PosSemidef ∧ (R k).PosDef) ∧ QH.PosSemidef ∧
      (∀ s, K s = Matrix.ltvLqrGain Atilde Btilde Q R QH 4 s) ∧ K 1 ≠ 0 ∧
      z 1 - zBar 1 ≠ 0 ∧ ω 1 ≠ 0 ∧ nullFeatureLoss (P 3) (vx 3) (x 3) ≠ 0 ∧
      z 3 = latentActivation (P 3) (x 3) ∧
      featureStrength vz3 (zBar 3) = calibratedLatentSetpoint 0 0 γ3 ∧
      (∀ i ∈ Finset.Ico 1 3,
        x (i + 1) = f i (x i) (u i) ∧
        zBar (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (zBar i) (uBar i) ∧
        z (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (z i) (u i) + ω i ∧
        ω i = projectedNullDiscrepancy (P (i + 1)) (P i) (f i) (nBar i) (x i) (u i) ∧
        u i - uBar i = -(K i *ᵥ (z i - zBar i)) ∧ ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i ∧
        Differentiable ℝ
          (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
            WithLp.toLp 2 (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i)
              (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr))) ∧
        (∀ dz du : Fin 2 → ℝ,
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
            WithLp.toLp 2 (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i)
              (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr)))
            0 (WithLp.toLp 2 (Sum.elim dz du)) =
              WithLp.toLp 2 (Atilde i *ᵥ dz + Btilde i *ᵥ du)) ∧
        LipschitzOnWith (L i)
          (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
            WithLp.toLp 2 (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i)
              (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr))))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) (1 / 2))) ∧
      (∀ t ∈ Finset.Icc 1 3,
        WithLp.toLp 2 (Sum.elim (z t - zBar t) (-(K t *ᵥ (z t - zBar t)))) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) (1 / 2)) ∧
      ‖WithLp.toLp 2 (z 3 - zBar 3)‖ ≤
        ‖Matrix.ltvStateTransition Ahat 3 1‖ * ‖WithLp.toLp 2 (z 1 - zBar 1)‖ +
          ∑ i ∈ Finset.Ico 1 3,
            ‖Matrix.ltvStateTransition Ahat 3 (i + 1)‖ *
              (ξ i + ((L i : ℝ) / 2) *
                ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) ∧
      |rawTrackingError (vx 3) (x 3) 0| ≤
        γ3 * |vz3 ⬝ᵥ (Matrix.ltvStateTransition Ahat 3 1 *ᵥ (z 1 - zBar 1))| +
          γ3 * ∑ i ∈ Finset.Ico 1 3,
            ‖Matrix.replicateRow (Fin 1) vz3 * Matrix.ltvStateTransition Ahat 3 (i + 1)‖ *
              (ξ i + ((L i : ℝ) / 2) *
                ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) +
          |nullFeatureLoss (P 3) (vx 3) (x 3) - 0| := by
  let xPos : Fin 2 → Fin 4 → ℝ := fun n ↦ if n = 0 then ![4, 0, 5, 0] else ![5, 0, 6, 0]
  let xNeg : Fin 2 → Fin 4 → ℝ := fun n ↦ if n = 0 then ![1, 0, 1, 0] else ![2, 0, 2, 0]
  let P₀ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]
  let P : ℕ → Matrix (Fin 2) (Fin 4) ℝ := fun _ ↦ P₀
  let f : ℕ → (Fin 4 → ℝ) → (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun _ x u ↦
    ![(1 / 2 : ℝ) * x 0 + (1 / 8 : ℝ) * (x 0) ^ 2 + u 0 + (1 / 32 : ℝ) * x 2,
      (1 / 2 : ℝ) * x 1 + u 1, (1 / 2 : ℝ) * x 2, 0]
  let nBar : ℕ → Fin 4 → ℝ := fun _ ↦ 0
  let μ := meanContrastiveVector xPos xNeg
  let vx : ℕ → Fin 4 → ℝ := fun _ ↦ unitDirection μ
  let A₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![1 / 2, 0, 1 / 32, 0], ![0, 1 / 2, 0, 0], ![0, 0, 1 / 2, 0], ![0, 0, 0, 0]]
  let B₀ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0], ![0, 0]]
  let A : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ A₀
  let B : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ ↦ B₀
  let Atilde : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal fun _ ↦ (1 / 2 : ℝ)
  let Btilde : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal fun _ ↦ (7 / 8 : ℝ)
  let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let QH : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.ltvLqrGain Atilde Btilde Q R QH 4 s
  let zBar : ℕ → Fin 2 → ℝ := fun _ ↦ 0
  let uBar : ℕ → Fin 2 → ℝ := fun _ ↦ 0
  let xStep : ℕ → Fin 4 → ℝ := Nat.rec ![1 / 16, 1 / 16, 1, 0]
    (fun k xk ↦ f (k + 1) xk (-(K (k + 1) *ᵥ latentActivation (P (k + 1)) xk)))
  let x : ℕ → Fin 4 → ℝ := fun s ↦ xStep (s - 1)
  let z : ℕ → Fin 2 → ℝ := fun i ↦ latentActivation (P i) (x i)
  let u : ℕ → Fin 2 → ℝ := fun i ↦ -(K i *ᵥ z i)
  let ω : ℕ → Fin 2 → ℝ := fun i ↦
    projectedNullDiscrepancy (P (i + 1)) (P i) (f i) (nBar i) (x i) (u i)
  let L : ℕ → NNReal := fun _ ↦ (1 / 4 : NNReal)
  let ξ : ℕ → ℝ := fun _ ↦ 1 / 32
  have hμ_eq : μ = ![3, 0, 4, 0] := by
    ext j; fin_cases j <;> norm_num [μ, meanContrastiveVector_apply, xPos, xNeg, Fin.sum_univ_two]
  have hμ_ne : μ ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [hμ_eq] at h0
  have hμ_norm : ‖WithLp.toLp 2 μ‖ = 5 :=
    (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
      rw [norm_toLp_sq_eq_dotProduct, hμ_eq]; simp [dotProduct, Fin.sum_univ_four]; norm_num
  have hvx_eq : ∀ s, vx s = ![3 / 5, 0, 4 / 5, 0] := fun s ↦ by
    ext j; rw [show vx s = unitDirection μ from rfl, unitDirection_apply, hμ_norm, hμ_eq]
    fin_cases j <;> norm_num
  have hγ3 : projectionRetentionFactor (P 3) (vx 3) = 3 / 5 := by
    have hmul : P 3 *ᵥ vx 3 = ![3 / 5, 0] := by
      ext i; fin_cases i <;> simp [P, P₀, hvx_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    exact (sq_eq_sq₀ (by rw [projectionRetentionFactor_def]; exact norm_nonneg _)
      (by norm_num)).mp <| by
      rw [projectionRetentionFactor_def, hmul, norm_toLp_sq_eq_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]; norm_num
  have hP_ortho : ∀ s, IsRowOrthonormal (P s) := fun s ↦ by
    rw [isRowOrthonormal_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, P₀, Matrix.mul_apply, Fin.sum_univ_four]
  have hJac : ∀ s, Atilde s = projectedStateJacobian (P (s + 1)) (P s) (A s) ∧
      Btilde s = projectedInputJacobian (P (s + 1)) (B s) := fun s ↦ by
    refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Atilde, Btilde, projectedStateJacobian_def, projectedInputJacobian_def, P, P₀, A, A₀,
        B, B₀, Matrix.mul_apply, Fin.sum_univ_four]
  have hP_ricc : ∀ k, Matrix.ltvRiccatiValue Atilde Btilde Q R QH 4 k = 1 := fun k ↦ by
    rw [Matrix.ltvRiccatiValue_const_eq_riccatiIter]
    induction (4 - k) with
    | zero => rfl
    | succ _ ih => rw [Matrix.riccatiIter_succ, ih]; exact fourToTwo_riccatiStep_one
  have hK_diag : ∀ s, K s = Matrix.diagonal fun _ : Fin 2 ↦ (1 / 4 : ℝ) := fun s ↦ by
    have hS_inv : (Matrix.lqrControlHessian (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1)⁻¹ =
        Matrix.diagonal fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
      refine Matrix.inv_eq_left_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.lqrControlHessian_def, Matrix.mul_apply, Fin.sum_univ_two]
      all_goals norm_num
    rw [show K s = Matrix.ltvLqrGain Atilde Btilde Q R QH 4 s from rfl, Matrix.ltvLqrGain_def,
      hP_ricc (s + 1), Matrix.lqrGain_def, show Btilde s = 1 from rfl, show R s = 1 from rfl,
      hS_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Atilde, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hx_step : ∀ i ∈ Finset.Ico 1 3, x (i + 1) = f i (x i) (u i) := fun i hi ↦ by
    rcases (by have := Finset.mem_Ico.mp hi; omega : i = 1 ∨ i = 2) with rfl | rfl <;> rfl
  have hx2_coord2 : x 2 2 = 1 / 2 := by rw [hx_step 1 (by norm_num)]; simp [x, xStep, f]
  have hx3_coord2 : x 3 2 = 1 / 4 := by
    rw [hx_step 2 (by norm_num)]; simp [f, hx2_coord2]; norm_num
  have hω_formula : ∀ i, ω i = ![(1 / 32 : ℝ) * x i 2, 0] := fun i ↦ by
    ext j; fin_cases j <;>
      simp [ω, projectedNullDiscrepancy_apply, projectedStepMap_apply, P, P₀, f, nBar,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hω_le : ∀ i ∈ Finset.Ico 1 3, ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i := fun i hi ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num [ξ])).mp ?_
    rw [hω_formula i, norm_toLp_sq_eq_dotProduct]
    rcases (by have := Finset.mem_Ico.mp hi; omega : i = 1 ∨ i = 2) with rfl | rfl
    · simp [ξ, x, xStep, dotProduct, Fin.sum_univ_two]; norm_num
    · simp [ξ, hx2_coord2, dotProduct, Fin.sum_univ_two]; norm_num
  let π_z0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inl 0)
  let π_z1 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inl 1)
  let π_u0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr 0)
  let π_u1 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inr 1)
  let ι_0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 1)
  let ι_1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 1 1)
  let G : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
    ((1 / 2 : ℝ) * π_z0 y + (1 / 8 : ℝ) * (π_z0 y) ^ 2 + π_u0 y) • EuclideanSpace.single 0 1 +
      ((1 / 2 : ℝ) * π_z1 y + π_u1 y) • EuclideanSpace.single 1 1
  have hG_match : ∀ i,
      (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
        WithLp.toLp 2 (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i)
          (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr))) = G := fun i ↦ by
    ext y j; fin_cases j <;>
      simp [G, projectedStepMap_apply, P, P₀, f, nBar, zBar, uBar, π_z0, π_z1, π_u0, π_u1,
        EuclideanSpace.single, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  have hG_hasFDeriv : ∀ y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2),
      HasFDerivAt G (ι_0.comp (((1 / 2 + (1 / 4 : ℝ) * π_z0 y) • π_z0) + π_u0) +
        ι_1.comp ((1 / 2 : ℝ) • π_z1 + π_u1)) y := fun y ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ (1 / 8 : ℝ) * t ^ 2) ((1 / 4 : ℝ) * π_z0 y) (π_z0 y) := by
      convert (hasDerivAt_pow 2 (π_z0 y)).const_mul (1 / 8 : ℝ) using 1; ring
    have h0a : HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * π_z0 w) ((1 / 2 : ℝ) • π_z0) y :=
      π_z0.hasFDerivAt.const_mul (1 / 2 : ℝ)
    have h0b : HasFDerivAt (fun w ↦ (1 / 8 : ℝ) * (π_z0 w) ^ 2)
        (((1 / 4 : ℝ) * π_z0 y) • π_z0) y := hsq.comp_hasFDerivAt y π_z0.hasFDerivAt
    have h0 := ((h0a.add h0b).add π_u0.hasFDerivAt).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h1a : HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * π_z1 w) ((1 / 2 : ℝ) • π_z1) y :=
      π_z1.hasFDerivAt.const_mul (1 / 2 : ℝ)
    have h1 := (h1a.add π_u1.hasFDerivAt).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    refine (h0.add h1).congr_fderiv ?_
    ext v j; fin_cases j <;>
      simp [ι_0, ι_1, ContinuousLinearMap.smulRight_apply, EuclideanSpace.single]; ring
  have hdiff_all : ∀ i, Differentiable ℝ
      (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
        WithLp.toLp 2 (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i)
          (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr))) := fun i w ↦ by
    rw [hG_match i]; exact (hG_hasFDeriv w).differentiableAt
  have hdiff : ∀ i ∈ Finset.Ico 1 3,
      ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) (1 / 2),
        DifferentiableAt ℝ
          (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
            WithLp.toLp 2 (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i)
              (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr))) w :=
    fun i _ w _ ↦ hdiff_all i w
  have hderiv_zero : ∀ i ∈ Finset.Ico 1 3, ∀ (dz du : Fin 2 → ℝ),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
        WithLp.toLp 2 (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i)
          (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr)))
        0 (WithLp.toLp 2 (Sum.elim dz du)) =
          WithLp.toLp 2 (Atilde i *ᵥ dz + Btilde i *ᵥ du) := fun i _ dz du ↦ by
    rw [hG_match i, (hG_hasFDeriv 0).fderiv]
    ext j; fin_cases j <;> simp [ι_0, ι_1, π_z0, π_z1, π_u0, π_u1, Atilde, Btilde,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.single]
  have hlip : ∀ i ∈ Finset.Ico 1 3,
      LipschitzOnWith (L i)
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦
          WithLp.toLp 2 (projectedStepMap (P (i + 1)) (P i) (f i) (nBar i)
            (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr))))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) (1 / 2)) := fun i _ ↦ by
    rw [hG_match i, lipschitzOnWith_iff_dist_le_mul]; intro a _ b _
    have hsub : fderiv ℝ G a - fderiv ℝ G b =
        ((1 / 4 : ℝ) * (π_z0 a - π_z0 b)) • (ι_0.comp π_z0) := by
      rw [(hG_hasFDeriv a).fderiv, (hG_hasFDeriv b).fderiv]
      ext v j; fin_cases j <;>
        simp [ι_0, ι_1, ContinuousLinearMap.smulRight_apply, EuclideanSpace.single]; ring
    have hd : |π_z0 a - π_z0 b| ≤ ‖a - b‖ := by
      simpa [π_z0, ← map_sub] using PiLp.norm_apply_le (a - b) (Sum.inl (0 : Fin 2))
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    calc (1 / 4 : ℝ) * |π_z0 a - π_z0 b| * ‖ι_0.comp π_z0‖
        ≤ (1 / 4 : ℝ) * |π_z0 a - π_z0 b| * 1 :=
          mul_le_mul_of_nonneg_left (smulRight_single_comp_proj_norm_le 0 (Sum.inl 0))
            (by positivity)
      _ ≤ ((L i : NNReal) : ℝ) * ‖a - b‖ := by simp only [L]; push_cast; linarith
  let Ahat := fun i ↦ Atilde i - Btilde i * K i
  have hAhat_diag : ∀ k, Ahat k = Matrix.diagonal fun _ : Fin 2 ↦ (1 / 4 : ℝ) := fun k ↦ by
    rw [show Ahat k = Atilde k - Btilde k * K k from rfl, hK_diag k]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Atilde, Btilde] <;> norm_num
  have hz1_le : ‖WithLp.toLp 2 (z 1 - zBar 1)‖ ≤ 1 / 8 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
      rw [norm_toLp_sq_eq_dotProduct]
      simp [z, zBar, x, xStep, latentActivation_apply, P, P₀, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_two]
      norm_num
  have hsmall : ∀ t ∈ Finset.Icc 1 3,
      Real.sqrt (1 + ‖K t‖ ^ 2) *
        (‖Matrix.ltvStateTransition Ahat t 1‖ * ‖WithLp.toLp 2 (z 1 - zBar 1)‖ +
          ∑ i ∈ Finset.Ico 1 t,
            ‖Matrix.ltvStateTransition Ahat t (i + 1)‖ *
              (ξ i + ((L i : ℝ) / 2) * (1 / 2 : ℝ) ^ 2)) ≤ 1 / 2 := fun t ht ↦ by
    have hKt : ‖K t‖ = 1 / 4 := by
      rw [hK_diag t]; exact l2_opNorm_diagonal_const_fin2 (by norm_num)
    have hsqrt : Real.sqrt (1 + ‖K t‖ ^ 2) ≤ 5 / 4 := by rw [hKt, Real.sqrt_le_iff]; norm_num
    have hcard : (Finset.Ico 1 t).card ≤ 2 := by
      have := (Finset.mem_Icc.mp ht).2; simp [Nat.card_Ico]; omega
    have hsum_le : ∑ i ∈ Finset.Ico 1 t,
        ‖Matrix.ltvStateTransition Ahat t (i + 1)‖ *
          (ξ i + ((L i : ℝ) / 2) * (1 / 2 : ℝ) ^ 2) ≤ 2 * (1 / 16 : ℝ) := by
      calc ∑ i ∈ Finset.Ico 1 t, ‖Matrix.ltvStateTransition Ahat t (i + 1)‖ *
              (ξ i + ((L i : ℝ) / 2) * (1 / 2 : ℝ) ^ 2)
          ≤ ∑ _i ∈ Finset.Ico 1 t, (1 : ℝ) * (1 / 16 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rw [show ξ i + ((L i : ℝ) / 2) * (1 / 2 : ℝ) ^ 2 = 1 / 16 by simp [ξ, L]; norm_num]
            exact mul_le_mul_of_nonneg_right
              (fourToTwo_ltvStateTransition_norm_le_one Ahat hAhat_diag t (i + 1)) (by norm_num)
        _ = ((Finset.Ico 1 t).card : ℝ) * (1 / 16 : ℝ) := by simp
        _ ≤ 2 * (1 / 16 : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    have hinit_le : ‖Matrix.ltvStateTransition Ahat t 1‖ * ‖WithLp.toLp 2 (z 1 - zBar 1)‖ ≤
        1 / 8 := by
      simpa only [one_mul] using mul_le_mul
        (fourToTwo_ltvStateTransition_norm_le_one Ahat hAhat_diag t 1) hz1_le
        (norm_nonneg _) zero_le_one
    calc Real.sqrt (1 + ‖K t‖ ^ 2) *
          (‖Matrix.ltvStateTransition Ahat t 1‖ * ‖WithLp.toLp 2 (z 1 - zBar 1)‖ +
            ∑ i ∈ Finset.Ico 1 t,
              ‖Matrix.ltvStateTransition Ahat t (i + 1)‖ *
                (ξ i + ((L i : ℝ) / 2) * (1 / 2 : ℝ) ^ 2))
        ≤ (5 / 4 : ℝ) * ((1 / 8 : ℝ) + 2 * (1 / 16 : ℝ)) :=
          mul_le_mul hsqrt (add_le_add hinit_le hsum_le) (by positivity) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hzBar_step : ∀ i ∈ Finset.Ico 1 3,
      zBar (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (zBar i) (uBar i) :=
    fun i _ ↦ by
      ext j; fin_cases j <;> simp [zBar, uBar, projectedStepMap_apply, P, P₀, f, nBar,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hz_step : ∀ i ∈ Finset.Ico 1 3,
      z (i + 1) = projectedStepMap (P (i + 1)) (P i) (f i) (nBar i) (z i) (u i) + ω i :=
    fun i hi ↦ projected_exact_dynamics_eq P f nBar (hx_step i hi)
  have hctrl_step : ∀ i ∈ Finset.Ico 1 3, u i - uBar i = -(K i *ᵥ (z i - zBar i)) :=
    fun _ _ ↦ by simp [u, uBar, zBar]
  have hcal : featureStrength (projectedFeatureDirection (P 3) (vx 3)) (zBar 3) =
      calibratedLatentSetpoint 0 0 (projectionRetentionFactor (P 3) (vx 3)) := by
    simp [featureStrength_apply, zBar, calibratedLatentSetpoint_eq]
  obtain ⟨hinv, hlat_bound⟩ := latent_tracking_projection_loss_of_lipschitz
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : 1 ≤ 3)
    hzBar_step hz_step hctrl_step hω_le hdiff hderiv_zero hlip hsmall
  obtain ⟨_, hraw_bound⟩ := raw_lfs_tracking_latent_lqr_of_lipschitz
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : 1 ≤ 3)
    (by rw [hγ3]; norm_num) rfl hcal
    hzBar_step hz_step hctrl_step hω_le hdiff hderiv_zero hlip hsmall
  refine ⟨xPos, xNeg, P, f, nBar, vx, x, A, B, Atilde, Btilde, K, Q, R, QH,
    zBar, z, ω, uBar, u, L, ξ,
    hμ_ne, fun s ↦ ⟨hP_ortho s, rfl⟩, by rw [hγ3]; norm_num, by rw [hγ3]; norm_num,
    hJac, ?_, ?_, ?_, Matrix.PosSemidef.one, fun _ ↦ rfl, ?_, ?_, ?_, ?_, rfl, hcal, ?_,
    hinv, hlat_bound, hraw_bound⟩
  · intro h; have h00 := congrFun (congrFun h 0) 0; simp [Atilde] at h00
  · intro h; have h00 := congrFun (congrFun h 0) 0; simp [Btilde] at h00
  · exact fun _ _ ↦ ⟨Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
      Matrix.PosDef.one⟩
  · intro h; have h00 := congrFun (congrFun h 0) 0; rw [hK_diag 1] at h00; simp at h00
  · intro h; have h0 := congrFun h 0
    simp [z, zBar, x, xStep, latentActivation_apply, P, P₀, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] at h0
  · intro h; have h0 := congrFun h 0; rw [hω_formula 1] at h0; simp [x, xStep] at h0
  · rw [nullFeatureLoss_apply]
    have hnull : vx 3 - (P 3)ᵀ *ᵥ (P 3 *ᵥ vx 3) = ![0, 0, 4 / 5, 0] := by
      ext j; fin_cases j <;>
        simp [P, P₀, hvx_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hx3_3 : x 3 3 = 0 := by rw [hx_step 2 (by norm_num)]; simp [f]
    rw [hnull]; simp [dotProduct, Fin.sum_univ_four, hx3_coord2, hx3_3]
  · exact fun i hi ↦ ⟨hx_step i hi, hzBar_step i hi, hz_step i hi, rfl, hctrl_step i hi,
      hω_le i hi, hdiff_all i, hderiv_zero i hi, hlip i hi⟩

end CounterexampleAndRealization

end Papers.arxiv_2606_04775
