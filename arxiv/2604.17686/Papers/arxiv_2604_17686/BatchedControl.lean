module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijeth Hebbar, Spencer Hutchinson,
   Mahnoosh Alizadeh, and Cédric Langbort, "Steady-state Based Approach to Online Non-stochastic
   Control", arXiv:2604.17686v1, https://arxiv.org/abs/2604.17686. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2604_17686.SteadyState
public import Papers.arxiv_2604_17686.FTPLStability

/-!
# Batched Online Affine Control, State Boundedness, and Transition Unrolling

This module formalizes the batching schedule, the batched affine state-feedback controller
dynamics, the uniform state boundedness lemma under batched strongly stabilizing controllers, the
closed-loop transition matrix unrolling identity, and the per-batch tracking error bounds for
`arXiv:2604.17686v1` (Algorithm 1, Lemma 7, and Appendix B, Lemma 12).

## Main declarations

* `batchIdx`, `batchOffset`, `batchSizeOf`: batch index $\lfloor t / H \rfloor$, intra-batch
  offset $t \bmod H$, and the canonical batch size
  $H = \lceil \ln(2 \kappa) / (-\ln(1 - \gamma)) \rceil$, together with contraction bounds
  `mul_one_sub_pow_batchSizeOf_le_half` and `batchSizeOf_le`.
* `batchedAffineInput`, `batchedNominalTrajectory`, `IsValidBatchPolicy`: piecewise-constant
  affine control law $u_t = -K^{n_t} x_t + v^{n_t}$ held fixed over batches of length $H$.
* `stateBoundOf`, `norm_batchedNominalTrajectory_le`: explicit uniform state bound $D_x$ along
  the batched closed-loop trajectory when $\kappa (1 - \gamma)^H \le 1 / 2$.
* `clMat`, `statePhi`, `batchedNominalTrajectory_sub_eq`, `norm_statePhi_shift_le`:
  closed-loop transition product $\Phi(t, s) = \bar A_t \cdots \bar A_s$, unrolled state tracking
  error identity, and batched geometric-decay operator norm bounds.

## Source correspondence

* Algorithm 1 (`root.tex:308-333`, `arXiv:2604.17686v1`): `batchIdx`, `batchOffset`,
  `batchedAffineInput`, `batchedNominalTrajectory`, `IsValidBatchPolicy`.
* Section III, Lemma 7 (`root.tex:359-362`, `arXiv:2604.17686v1`): `batchSizeOf`,
  `mul_one_sub_pow_batchSizeOf_le_half`, `stateBoundOf`, `norm_batchedNominalTrajectory_le`.
* Appendix B, Lemma 12, Eq. (11) (`root.tex:561-571`) and Appendix C, Eq. (14)
  (`root.tex:682-688`, `arXiv:2604.17686v1`): `clMat`, `statePhi`,
  `batchedNominalTrajectory_sub_eq`, `norm_statePhi_shift_le`.

## Formalization Notes

* Domain guard $\gamma < 1$ on `batchSizeOf_pos`, `batchSizeOf_le`, and
  `mul_one_sub_pow_batchSizeOf_le_half`: Definition 2 (`root.tex:242-256`) permits
  $\gamma \in (0, 1]$, whereas $H = \lceil \ln(2\kappa) / (-\ln(1 - \gamma)) \rceil$ requires
  $1 - \gamma > 0$ (i.e., $\gamma < 1$) for $\ln(1 - \gamma)$ in the denominator to be defined; see
  `README.md#formalization-notes` §4.
-/

public section

namespace Papers.arxiv_2604_17686

open scoped Matrix.Norms.L2Operator

/-! ### Batching index arithmetic and canonical batch size -/

section BatchSchedule

/-- Batch index $\lfloor t / H \rfloor$ containing time step `t` under batch length `H`. -/
@[expose] def batchIdx (H t : ℕ) : ℕ :=
  t / H

/-- Definitional unfolding of `batchIdx`. -/
lemma batchIdx_def (H t : ℕ) : batchIdx H t = t / H :=
  rfl

/-- Intra-batch offset $t \bmod H$ of time step `t` within its batch of length `H`. -/
@[expose] def batchOffset (H t : ℕ) : ℕ :=
  t % H

/-- Definitional unfolding of `batchOffset`. -/
lemma batchOffset_def (H t : ℕ) : batchOffset H t = t % H :=
  rfl

/-- Euclidean division decomposition $t = \lfloor t / H \rfloor H + (t \bmod H)$. -/
lemma batchIdx_mul_add_batchOffset (H t : ℕ) : batchIdx H t * H + batchOffset H t = t := by
  simpa [batchIdx_def, batchOffset_def, Nat.mul_comm] using Nat.div_add_mod t H

/-- For `r < H`, the batch index of `n * H + r` equals `n`. -/
@[simp, grind =]
lemma batchIdx_mul_add_of_lt {H n r : ℕ} (hr : r < H) : batchIdx H (n * H + r) = n := by
  rw [batchIdx_def, Nat.mul_comm n H]
  exact (Nat.mul_add_div (Nat.zero_lt_of_lt hr) n r).trans (by simp [Nat.div_eq_of_lt hr])

/-- For `r < H`, the intra-batch offset of `n * H + r` equals `r`. -/
@[simp, grind =]
lemma batchOffset_mul_add_of_lt {H n r : ℕ} (hr : r < H) : batchOffset H (n * H + r) = r := by
  rw [batchOffset_def, Nat.mul_comm n H]
  exact (Nat.mul_add_mod H n r).trans (Nat.mod_eq_of_lt hr)

/-- Canonical batch size $H = \lceil \ln(2 \kappa) / (-\ln(1 - \gamma)) \rceil$ ensuring
$\kappa (1 - \gamma)^H \le 1 / 2$. -/
@[expose] noncomputable def batchSizeOf (γ κ : ℝ) : ℕ :=
  Nat.ceil (Real.log (2 * κ) / (-Real.log (1 - γ)))

/-- Definitional unfolding of `batchSizeOf`. -/
lemma batchSizeOf_def (γ κ : ℝ) :
    batchSizeOf γ κ = Nat.ceil (Real.log (2 * κ) / (-Real.log (1 - γ))) :=
  rfl

/-- For $\gamma \in (0, 1)$ and $\kappa \ge 1$, the canonical batch size `batchSizeOf γ κ` is
strictly positive. -/
theorem batchSizeOf_pos {γ κ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hκ : 1 ≤ κ) :
    0 < batchSizeOf γ κ := by
  have h1γ_pos : 0 < 1 - γ := by linarith
  have h1γ_lt : 1 - γ < 1 := by linarith
  have hlog_neg : Real.log (1 - γ) < 0 := Real.log_neg h1γ_pos h1γ_lt
  have hnum_pos : 0 < Real.log (2 * κ) := Real.log_pos (by linarith)
  have hdiv_pos : 0 < Real.log (2 * κ) / (-Real.log (1 - γ)) := div_pos hnum_pos (by linarith)
  exact Nat.ceil_pos.mpr hdiv_pos

/-- Upper bound $H \le 1 - \ln(2 \kappa) / \ln(1 - \gamma)$ on the canonical batch size for
$\gamma \in (0, 1)$ and $\kappa \ge 1$. -/
theorem batchSizeOf_le {γ κ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hκ : 1 ≤ κ) :
    (batchSizeOf γ κ : ℝ) ≤ 1 - Real.log (2 * κ) / Real.log (1 - γ) := by
  have h1γ_pos : 0 < 1 - γ := by linarith
  have h1γ_lt : 1 - γ < 1 := by linarith
  have hlog_neg : Real.log (1 - γ) < 0 := Real.log_neg h1γ_pos h1γ_lt
  have hnum_nonneg : 0 ≤ Real.log (2 * κ) := Real.log_nonneg (by linarith)
  have hdiv_nonneg : 0 ≤ Real.log (2 * κ) / (-Real.log (1 - γ)) :=
    div_nonneg hnum_nonneg (by linarith)
  have hlt : (batchSizeOf γ κ : ℝ) < Real.log (2 * κ) / (-Real.log (1 - γ)) + 1 :=
    Nat.ceil_lt_add_one hdiv_nonneg
  have hdiv_eq : Real.log (2 * κ) / (-Real.log (1 - γ)) =
      -(Real.log (2 * κ) / Real.log (1 - γ)) := div_neg _
  linarith

/-- For $\gamma \in (0, 1)$ and $\kappa \ge 1$, the per-batch contraction factor
$\nu = \kappa (1 - \gamma)^H$ with $H = \mathrm{batchSizeOf}(\gamma, \kappa)$ satisfies
$\nu \le 1 / 2$. -/
theorem mul_one_sub_pow_batchSizeOf_le_half {γ κ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hκ : 1 ≤ κ) :
    κ * (1 - γ) ^ batchSizeOf γ κ ≤ 1 / 2 := by
  set H : ℕ := batchSizeOf γ κ
  have h1γ_pos : 0 < 1 - γ := by linarith
  have h1γ_lt : 1 - γ < 1 := by linarith
  have hneg_log_pos : 0 < -Real.log (1 - γ) := neg_pos.mpr (Real.log_neg h1γ_pos h1γ_lt)
  have hceil : Real.log (2 * κ) / (-Real.log (1 - γ)) ≤ (H : ℝ) := Nat.le_ceil _
  have hmul : Real.log (2 * κ) ≤ (H : ℝ) * (-Real.log (1 - γ)) :=
    (div_le_iff₀ hneg_log_pos).mp hceil
  have hexp_le : 2 * κ ≤ Real.exp (-(H : ℝ) * Real.log (1 - γ)) := by
    calc
      2 * κ = Real.exp (Real.log (2 * κ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp ((H : ℝ) * (-Real.log (1 - γ))) := Real.exp_le_exp.mpr hmul
      _ = Real.exp (-(H : ℝ) * Real.log (1 - γ)) := by ring_nf
  have hpow_pos : 0 < (1 - γ) ^ H := pow_pos h1γ_pos H
  have hpow_eq : Real.exp (-(H : ℝ) * Real.log (1 - γ)) = ((1 - γ) ^ H)⁻¹ := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log h1γ_pos]
  rw [hpow_eq] at hexp_le
  have h2κ : 2 * κ * (1 - γ) ^ H ≤ 1 := by
    have hmul' := mul_le_mul_of_nonneg_right hexp_le hpow_pos.le
    rwa [inv_mul_cancel₀ hpow_pos.ne'] at hmul'
  linarith

end BatchSchedule

/-! ### Batched affine control policy and nominal trajectory -/

section BatchedTrajectory

variable {N M : ℕ}

/-- Piecewise-constant affine state-feedback input $u_t = -K^{\lfloor t / H \rfloor} x +
v^{\lfloor t / H \rfloor}$ held fixed across each batch of length `H`. -/
@[expose] noncomputable def batchedAffineInput (H : ℕ) (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ)
    (vseq : ℕ → EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    EuclideanSpace ℝ (Fin M) :=
  -Matrix.toEuclideanLin (Kseq (batchIdx H t)) x + vseq (batchIdx H t)

/-- Definitional unfolding of `batchedAffineInput`. -/
lemma batchedAffineInput_def (H : ℕ) (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ)
    (vseq : ℕ → EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    batchedAffineInput H Kseq vseq x t =
      -Matrix.toEuclideanLin (Kseq (batchIdx H t)) x + vseq (batchIdx H t) :=
  rfl

/-- Disturbance-free LTI trajectory generated by the batched affine controller policy
`(Kseq, vseq)` starting from initial state `x₀`. -/
@[expose] noncomputable def batchedNominalTrajectory (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin N))
    (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ) (vseq : ℕ → EuclideanSpace ℝ (Fin M)) :
    ℕ → EuclideanSpace ℝ (Fin N) :=
  Nat.rec x₀ fun t xt ↦ nominalStep A B xt (batchedAffineInput H Kseq vseq xt t)

@[simp, grind =]
lemma batchedNominalTrajectory_zero (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin N))
    (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ) (vseq : ℕ → EuclideanSpace ℝ (Fin M)) :
    batchedNominalTrajectory A B H x₀ Kseq vseq 0 = x₀ :=
  rfl

@[simp, grind =]
lemma batchedNominalTrajectory_succ (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin N))
    (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ) (vseq : ℕ → EuclideanSpace ℝ (Fin M)) (t : ℕ) :
    batchedNominalTrajectory A B H x₀ Kseq vseq (t + 1) =
      nominalStep A B (batchedNominalTrajectory A B H x₀ Kseq vseq t)
        (batchedAffineInput H Kseq vseq (batchedNominalTrajectory A B H x₀ Kseq vseq t) t) :=
  rfl

/-- `batchedNominalTrajectory` coincides with `nominalRollout` driven by the closed-loop
batched affine inputs. -/
theorem batchedNominalTrajectory_eq_nominalRollout (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin N))
    (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ) (vseq : ℕ → EuclideanSpace ℝ (Fin M)) :
    batchedNominalTrajectory A B H x₀ Kseq vseq =
      nominalRollout A B x₀ fun t ↦
        batchedAffineInput H Kseq vseq (batchedNominalTrajectory A B H x₀ Kseq vseq t) t := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [batchedNominalTrajectory_succ, nominalRollout_succ, ih]

/-- Feasibility condition for a batched affine policy `(Kseq, vseq)` tracking target steady states
`zSeq`: for every batch `n`, `Kseq n` is $(\gamma, \kappa)$-strongly stabilizing, `vseq n ∈ Uset`,
and `zSeq n` is the closed-loop steady state $(A - B K^n) z^n + B v^n$. -/
@[expose] def IsValidBatchPolicy (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (γ κ : ℝ) (Uset : Set (EuclideanSpace ℝ (Fin M)))
    (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ) (vseq : ℕ → EuclideanSpace ℝ (Fin M))
    (zSeq : ℕ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ n : ℕ, Kseq n ∈ stronglyStabilizingSet A B γ κ ∧ vseq n ∈ Uset ∧
    zSeq n = Matrix.toEuclideanLin (A - B * Kseq n) (zSeq n) + Matrix.toEuclideanLin B (vseq n)

/-- Every target `zSeq n` of a valid batch policy belongs to
`closedLoopSteadyStates A B γ κ Uset`. -/
theorem IsValidBatchPolicy.mem_closedLoopSteadyStates {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ : ℝ} {Uset : Set (EuclideanSpace ℝ (Fin M))}
    {Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ} {vseq : ℕ → EuclideanSpace ℝ (Fin M)}
    {zSeq : ℕ → EuclideanSpace ℝ (Fin N)}
    (hPol : IsValidBatchPolicy A B γ κ Uset Kseq vseq zSeq) (n : ℕ) :
    zSeq n ∈ closedLoopSteadyStates A B γ κ Uset := by
  rcases hPol n with ⟨hK, hv, hz⟩
  exact mem_closedLoopSteadyStates_iff.mpr ⟨Kseq n, hK, vseq n, hv, hz⟩

private theorem toEuclideanLin_mul_vec {P Q R : ℕ} (G : Matrix (Fin P) (Fin Q) ℝ)
    (F : Matrix (Fin Q) (Fin R) ℝ) (x : EuclideanSpace ℝ (Fin R)) :
    Matrix.toEuclideanLin (G * F) x = Matrix.toEuclideanLin G (Matrix.toEuclideanLin F x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem toEuclideanLin_one_vec (x : EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℝ) x = x := by
  ext i
  simp

private theorem norm_toEuclideanLin_op_le {P Q : ℕ} (G : Matrix (Fin P) (Fin Q) ℝ)
    (x : EuclideanSpace ℝ (Fin Q)) :
    ‖Matrix.toEuclideanLin G x‖ ≤ ‖G‖ * ‖x‖ :=
  ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin P) (n := Fin Q)).trans
    LinearMap.toContinuousLinearMap G).le_opNorm x

/-- Within batch `n`, the tracking error $x_{n H + r} - z^n$ after `r ≤ H` steps evolves linearly
under $(A - B K^n)^r$. -/
theorem batchedNominalTrajectory_mul_add_sub {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ : ℝ} {Uset : Set (EuclideanSpace ℝ (Fin M))}
    {H : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) {Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ}
    {vseq : ℕ → EuclideanSpace ℝ (Fin M)} {zSeq : ℕ → EuclideanSpace ℝ (Fin N)}
    (hPol : IsValidBatchPolicy A B γ κ Uset Kseq vseq zSeq) (n : ℕ) {r : ℕ} (hr : r ≤ H) :
    batchedNominalTrajectory A B H x₀ Kseq vseq (n * H + r) - zSeq n =
      Matrix.toEuclideanLin ((A - B * Kseq n) ^ r)
        (batchedNominalTrajectory A B H x₀ Kseq vseq (n * H) - zSeq n) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hr_lt : r < H := Nat.lt_of_succ_le hr
    have hbatch : batchIdx H (n * H + r) = n := batchIdx_mul_add_of_lt hr_lt
    have hz : zSeq n =
        Matrix.toEuclideanLin (A - B * Kseq n) (zSeq n) + Matrix.toEuclideanLin B (vseq n) :=
      (hPol n).2.2
    have hstep : batchedNominalTrajectory A B H x₀ Kseq vseq (n * H + (r + 1)) - zSeq n =
        Matrix.toEuclideanLin (A - B * Kseq n)
          (batchedNominalTrajectory A B H x₀ Kseq vseq (n * H + r) - zSeq n) := by
      rw [← Nat.add_assoc, batchedNominalTrajectory_succ, batchedAffineInput_def, hbatch,
        nominalStep_affine_feedback]
      nth_rw 1 [hz]
      rw [add_sub_add_right_eq_sub, ← map_sub]
    rw [hstep, ih hr_lt.le, ← toEuclideanLin_mul_vec, ← pow_succ']

/-- Explicit uniform Euclidean norm bound $D_x$ along the batched closed-loop trajectory. -/
@[expose] noncomputable def stateBoundOf (_A : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin M) ℝ) (γ κ U : ℝ) (x₀ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  max 1 κ * max ‖x₀‖ (3 * ((κ / γ) * ‖B‖ * U)) + (κ + 1) * ((κ / γ) * ‖B‖ * U)

/-- Definitional unfolding of `stateBoundOf`. -/
lemma stateBoundOf_def (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    (γ κ U : ℝ) (x₀ : EuclideanSpace ℝ (Fin N)) :
    stateBoundOf A B γ κ U x₀ =
      max 1 κ * max ‖x₀‖ (3 * ((κ / γ) * ‖B‖ * U)) + (κ + 1) * ((κ / γ) * ‖B‖ * U) :=
  rfl

private lemma norm_le_sub_add_norm {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
  simpa [sub_add_cancel] using norm_add_le (x - y) y

/-- Bounded state lemma (Section III, Lemma 7, `root.tex:359-362`): whenever the batch size
`H > 0` satisfies $\kappa (1 - \gamma)^H \le 1 / 2$ (for instance,
$H = \mathrm{batchSizeOf}(\gamma, \kappa)$) and input offsets are bounded by `U`, the closed-loop
trajectory generated by Algorithm 1 remains uniformly bounded in Euclidean norm by
`stateBoundOf A B γ κ U x₀` for all `t : ℕ`. -/
theorem norm_batchedNominalTrajectory_le {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ U : ℝ} (hU_nonneg : 0 ≤ U)
    {Uset : Set (EuclideanSpace ℝ (Fin M))} (hU : ∀ v ∈ Uset, ‖v‖ ≤ U)
    {H : ℕ} (hH : 0 < H) (hcontract : κ * (1 - γ) ^ H ≤ 1 / 2)
    (x₀ : EuclideanSpace ℝ (Fin N)) {Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ}
    {vseq : ℕ → EuclideanSpace ℝ (Fin M)} {zSeq : ℕ → EuclideanSpace ℝ (Fin N)}
    (hPol : IsValidBatchPolicy A B γ κ Uset Kseq vseq zSeq) (t : ℕ) :
    ‖batchedNominalTrajectory A B H x₀ Kseq vseq t‖ ≤ stateBoundOf A B γ κ U x₀ := by
  have hK0 : IsStronglyStabilizing A B γ κ (Kseq 0) := (hPol 0).1
  have hγ0 : 0 < γ := hK0.gamma_pos
  have hγ1 : γ ≤ 1 := hK0.gamma_le_one
  have hκ0 : 0 ≤ κ := hK0.kappa_nonneg
  set R_Z : ℝ := (κ / γ) * ‖B‖ * U
  have hR_nonneg : 0 ≤ R_Z := by
    have : 0 ≤ κ / γ := div_nonneg hκ0 hγ0.le
    positivity
  have hz_bound : ∀ n : ℕ, ‖zSeq n‖ ≤ R_Z := fun n ↦
    norm_le_of_mem_closedLoopSteadyStates (hPol.mem_closedLoopSteadyStates n) hU
  set B₀ : ℝ := max ‖x₀‖ (3 * R_Z)
  have hB₀_nonneg : 0 ≤ B₀ := le_trans (norm_nonneg x₀) (le_max_left _ _)
  have hbatch_start : ∀ n : ℕ,
      ‖batchedNominalTrajectory A B H x₀ Kseq vseq (n * H)‖ ≤ B₀ := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.zero_mul, batchedNominalTrajectory_zero]
      exact le_max_left _ _
    | succ n ih =>
      have hKn : IsStronglyStabilizing A B γ κ (Kseq n) := (hPol n).1
      have herr_eq := batchedNominalTrajectory_mul_add_sub x₀ hPol n (le_rfl : H ≤ H)
      have herr_norm :
          ‖batchedNominalTrajectory A B H x₀ Kseq vseq (n * H + H) - zSeq n‖ ≤
            (1 / 2 : ℝ) * (B₀ + R_Z) := by
        calc
          ‖batchedNominalTrajectory A B H x₀ Kseq vseq (n * H + H) - zSeq n‖
              = ‖Matrix.toEuclideanLin ((A - B * Kseq n) ^ H)
                  (batchedNominalTrajectory A B H x₀ Kseq vseq (n * H) - zSeq n)‖ := by
                rw [herr_eq]
          _ ≤ ‖(A - B * Kseq n) ^ H‖ *
                ‖batchedNominalTrajectory A B H x₀ Kseq vseq (n * H) - zSeq n‖ :=
              norm_toEuclideanLin_op_le _ _
          _ ≤ (κ * (1 - γ) ^ H) * (B₀ + R_Z) := by
              refine mul_le_mul (hKn.norm_closedLoop_pow_le H) ?_ (norm_nonneg _)
                (mul_nonneg hκ0 (pow_nonneg (sub_nonneg.mpr hγ1) H))
              exact (norm_sub_le _ _).trans (add_le_add ih (hz_bound n))
          _ ≤ (1 / 2 : ℝ) * (B₀ + R_Z) :=
              mul_le_mul_of_nonneg_right hcontract (by linarith)
      have h3R : 3 * R_Z ≤ B₀ := le_max_right _ _
      rw [Nat.succ_mul]
      calc
        ‖batchedNominalTrajectory A B H x₀ Kseq vseq (n * H + H)‖
            ≤ ‖batchedNominalTrajectory A B H x₀ Kseq vseq (n * H + H) - zSeq n‖ +
                ‖zSeq n‖ := norm_le_sub_add_norm _ _
        _ ≤ (1 / 2 : ℝ) * (B₀ + R_Z) + R_Z := add_le_add herr_norm (hz_bound n)
        _ ≤ B₀ := by linarith
  set n : ℕ := batchIdx H t
  set r : ℕ := batchOffset H t
  have hr_lt : r < H := Nat.mod_lt t hH
  have ht_eq : n * H + r = t := batchIdx_mul_add_batchOffset H t
  have hKn : IsStronglyStabilizing A B γ κ (Kseq n) := (hPol n).1
  have herr_r := batchedNominalTrajectory_mul_add_sub x₀ hPol n hr_lt.le
  have hpow_le_one : (1 - γ) ^ r ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hγ1) (by linarith)
  have herr_r_norm :
      ‖batchedNominalTrajectory A B H x₀ Kseq vseq (n * H + r) - zSeq n‖ ≤
        κ * (B₀ + R_Z) := by
    calc
      ‖batchedNominalTrajectory A B H x₀ Kseq vseq (n * H + r) - zSeq n‖
          = ‖Matrix.toEuclideanLin ((A - B * Kseq n) ^ r)
              (batchedNominalTrajectory A B H x₀ Kseq vseq (n * H) - zSeq n)‖ := by
            rw [herr_r]
      _ ≤ ‖(A - B * Kseq n) ^ r‖ *
            ‖batchedNominalTrajectory A B H x₀ Kseq vseq (n * H) - zSeq n‖ :=
          norm_toEuclideanLin_op_le _ _
      _ ≤ (κ * (1 - γ) ^ r) * (B₀ + R_Z) := by
          refine mul_le_mul (hKn.norm_closedLoop_pow_le r) ?_ (norm_nonneg _)
            (mul_nonneg hκ0 (pow_nonneg (sub_nonneg.mpr hγ1) r))
          exact (norm_sub_le _ _).trans (add_le_add (hbatch_start n) (hz_bound n))
      _ ≤ (κ * 1) * (B₀ + R_Z) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le_one hκ0) (by linarith)
      _ = κ * (B₀ + R_Z) := by ring
  rw [← ht_eq, stateBoundOf_def]
  calc
    ‖batchedNominalTrajectory A B H x₀ Kseq vseq (n * H + r)‖
        ≤ ‖batchedNominalTrajectory A B H x₀ Kseq vseq (n * H + r) - zSeq n‖ +
            ‖zSeq n‖ := norm_le_sub_add_norm _ _
    _ ≤ κ * (B₀ + R_Z) + R_Z := add_le_add herr_r_norm (hz_bound n)
    _ ≤ max 1 κ * B₀ + (κ + 1) * R_Z := by
        have hκ_le : κ * B₀ ≤ max 1 κ * B₀ :=
          mul_le_mul_of_nonneg_right (le_max_right 1 κ) hB₀_nonneg
        linarith

end BatchedTrajectory

/-! ### Closed-loop transition products and unrolled tracking error (Lemma 12) -/

section StateEvolution

variable {N M : ℕ}

/-- Active closed-loop matrix $\bar A_t = A - B K^{\lfloor t / H \rfloor}$ at time step `t`. -/
@[expose] def clMat (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ) (H : ℕ)
    (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ) (t : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  A - B * Kseq (batchIdx H t)

/-- Definitional unfolding of `clMat`. -/
lemma clMat_def (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ) (H : ℕ)
    (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ) (t : ℕ) :
    clMat A B H Kseq t = A - B * Kseq (batchIdx H t) :=
  rfl

/-- Auxiliary forward recurrence defining the closed-loop transition product $\Phi(t, s)$. -/
def statePhiAux (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ) (H : ℕ)
    (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ) (s : ℕ) : ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => if s = 0 then clMat A B H Kseq 0 else 1
  | t + 1 => if s ≤ t + 1 then clMat A B H Kseq (t + 1) * statePhiAux A B H Kseq s t else 1

/-- Closed-loop state transition product $\Phi(t, s) = \bar A_t \bar A_{t-1} \cdots \bar A_s$ for
$s \le t$, and $\Phi(t, s) = I$ for $t < s$. -/
def statePhi (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ) (H : ℕ)
    (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ) (t s : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  statePhiAux A B H Kseq s t

/-- When `t < s`, the transition product $\Phi(t, s)$ equals the identity matrix. -/
@[simp, grind =]
theorem statePhi_of_lt (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ) (H : ℕ)
    (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ) {t s : ℕ} (hts : t < s) :
    statePhi A B H Kseq t s = 1 := by
  cases t with
  | zero =>
    have hs : s ≠ 0 := Nat.ne_of_gt hts
    simp [statePhi, statePhiAux, hs]
  | succ t =>
    have hs : ¬ s ≤ t + 1 := Nat.not_le_of_gt hts
    simp [statePhi, statePhiAux, hs]

/-- At `t = s`, $\Phi(s, s) = \bar A_s$. -/
@[simp, grind =]
theorem statePhi_self (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ) (H : ℕ)
    (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ) (s : ℕ) :
    statePhi A B H Kseq s s = clMat A B H Kseq s := by
  cases s with
  | zero => simp [statePhi, statePhiAux]
  | succ s =>
    have hlt : statePhiAux A B H Kseq (s + 1) s = 1 :=
      statePhi_of_lt A B H Kseq (Nat.lt_succ_self s)
    simp [statePhi, statePhiAux, hlt]

/-- Left-step recurrence $\Phi(t + 1, s) = \bar A_{t+1} \Phi(t, s)$ whenever `s ≤ t + 1`. -/
theorem statePhi_succ_of_le (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ) (H : ℕ)
    (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ) {t s : ℕ} (hst : s ≤ t + 1) :
    statePhi A B H Kseq (t + 1) s = clMat A B H Kseq (t + 1) * statePhi A B H Kseq t s := by
  simp [statePhi, statePhiAux, hst]

/-- Multiplicative cocycle property $\Phi(t, k + 1) \Phi(k, s) = \Phi(t, s)$ for `s ≤ k + 1` and
`k ≤ t`. -/
theorem statePhi_mul_statePhi (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ) (H : ℕ)
    (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ) {s k t : ℕ} (hsk : s ≤ k + 1) (hkt : k ≤ t) :
    statePhi A B H Kseq t (k + 1) * statePhi A B H Kseq k s = statePhi A B H Kseq t s := by
  induction t, hkt using Nat.le_induction with
  | base =>
    rw [statePhi_of_lt A B H Kseq (Nat.lt_succ_self k), Matrix.one_mul]
  | succ t hkt ih =>
    have hst : s ≤ t + 1 := le_trans hsk (Nat.succ_le_succ hkt)
    have hk1t : k + 1 ≤ t + 1 := Nat.succ_le_succ hkt
    rw [statePhi_succ_of_le A B H Kseq hk1t, statePhi_succ_of_le A B H Kseq hst,
      Matrix.mul_assoc, ih]

/-- Within a single batch `n`, the transition product across `d` steps inside batch `n` equals
$(A - B K^n)^d$. -/
theorem statePhi_within_batch (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    {H : ℕ} (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ) (n r d : ℕ) (hrd : r + d < H) :
    statePhi A B H Kseq (n * H + r + d) (n * H + r + 1) = (A - B * Kseq n) ^ d := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hle : n * H + r + 1 ≤ n * H + r + d + 1 := by omega
    have hidx : n * H + r + d + 1 = n * H + (r + (d + 1)) := by ring
    rw [← Nat.add_assoc, statePhi_succ_of_le A B H Kseq hle, ih (Nat.lt_of_succ_lt hrd),
      clMat_def, hidx, batchIdx_mul_add_of_lt hrd, ← pow_succ']

/-- Transition product starting at batch boundary `n * H` for `d < H` steps equals
$(A - B K^n)^{d + 1}$. -/
theorem statePhi_within_batch_start (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    {H : ℕ} (Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ) (n d : ℕ) (hd : d < H) :
    statePhi A B H Kseq (n * H + d) (n * H) = (A - B * Kseq n) ^ (d + 1) := by
  induction d with
  | zero =>
    rw [Nat.add_zero, statePhi_self, clMat_def, ← Nat.add_zero (n * H),
      batchIdx_mul_add_of_lt hd, pow_one]
  | succ d ih =>
    have hle : n * H ≤ n * H + d + 1 := by omega
    rw [← Nat.add_assoc, statePhi_succ_of_le A B H Kseq hle, ih (Nat.lt_of_succ_lt hd),
      clMat_def, Nat.add_assoc, batchIdx_mul_add_of_lt hd, ← pow_succ']

/-- Unrolled state tracking identity (Appendix B, Lemma 12, Eq. (11), `root.tex:561-571`): for any
target vector `zTarget`, $x_{t+1} - z_{\mathrm{target}} = \Phi(t, 0)(x_0 - z_{\mathrm{target}}) +
\sum_{\tau=0}^t \Phi(t, \tau + 1)(I - \bar A_\tau)(z^{\lfloor \tau / H \rfloor} -
z_{\mathrm{target}})$. -/
theorem batchedNominalTrajectory_sub_eq {A : Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin M) ℝ} {γ κ : ℝ} {Uset : Set (EuclideanSpace ℝ (Fin M))}
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin N)) {Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ}
    {vseq : ℕ → EuclideanSpace ℝ (Fin M)} {zSeq : ℕ → EuclideanSpace ℝ (Fin N)}
    (hPol : IsValidBatchPolicy A B γ κ Uset Kseq vseq zSeq) (t : ℕ)
    (zTarget : EuclideanSpace ℝ (Fin N)) :
    batchedNominalTrajectory A B H x₀ Kseq vseq (t + 1) - zTarget =
      Matrix.toEuclideanLin (statePhi A B H Kseq t 0) (x₀ - zTarget) +
        ∑ τ ∈ Finset.range (t + 1),
          Matrix.toEuclideanLin (statePhi A B H Kseq t (τ + 1) * (1 - clMat A B H Kseq τ))
            (zSeq (batchIdx H τ) - zTarget) := by
  have hsingle : ∀ τ : ℕ,
      batchedNominalTrajectory A B H x₀ Kseq vseq (τ + 1) - zTarget =
        Matrix.toEuclideanLin (clMat A B H Kseq τ)
          (batchedNominalTrajectory A B H x₀ Kseq vseq τ - zTarget) +
          Matrix.toEuclideanLin (1 - clMat A B H Kseq τ) (zSeq (batchIdx H τ) - zTarget) := by
    intro τ
    set nτ : ℕ := batchIdx H τ
    have hz : zSeq nτ =
        Matrix.toEuclideanLin (clMat A B H Kseq τ) (zSeq nτ) +
          Matrix.toEuclideanLin B (vseq nτ) := (hPol nτ).2.2
    have h1sub : Matrix.toEuclideanLin (1 - clMat A B H Kseq τ) (zSeq nτ - zTarget) =
        (zSeq nτ - Matrix.toEuclideanLin (clMat A B H Kseq τ) (zSeq nτ)) -
          (zTarget - Matrix.toEuclideanLin (clMat A B H Kseq τ) zTarget) := by
      rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, toEuclideanLin_one_vec,
        toEuclideanLin_one_vec]
    rw [batchedNominalTrajectory_succ, batchedAffineInput_def, nominalStep_affine_feedback,
      ← clMat_def, map_sub, h1sub]
    nth_rw 1 [hz]
    dsimp only [nτ]
    abel
  induction t with
  | zero =>
    rw [hsingle 0]
    simp
  | succ t ih =>
    rw [hsingle (t + 1), ih, map_add, ← toEuclideanLin_mul_vec,
      ← statePhi_succ_of_le A B H Kseq (Nat.zero_le (t + 1)),
      Finset.sum_range_succ (n := t + 1), ← add_assoc]
    congr 1
    · rw [map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun τ hτ ↦ ?_)
      have hτ_le : τ + 1 ≤ t + 1 := Finset.mem_range.mp hτ
      rw [← toEuclideanLin_mul_vec, ← Matrix.mul_assoc,
        ← statePhi_succ_of_le A B H Kseq hτ_le]
    · simp

/-- Spectral norm bound on $\Phi((m_0 + d) H + r - 1, m_0 H)$ across `d` complete batches
$m_0, \dots, m_0 + d - 1$ followed by `r` steps (`r < H`) in batch `m_0 + d`:
$\|\Phi((m_0 + d) H + r - 1, m_0 H)\| \le
\max(1, \kappa) (1 - \gamma)^r (\kappa (1 - \gamma)^H)^d$. -/
theorem norm_statePhi_shift_le {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin M) ℝ}
    {γ κ : ℝ} {Kseq : ℕ → Matrix (Fin M) (Fin N) ℝ}
    (hK : ∀ n, IsStronglyStabilizing A B γ κ (Kseq n)) {H : ℕ} (hH : 0 < H) (m₀ d r : ℕ)
    (hr : r < H) (hdr : 1 ≤ d * H + r) :
    ‖statePhi A B H Kseq ((m₀ + d) * H + r - 1) (m₀ * H)‖ ≤
      max 1 κ * (1 - γ) ^ r * (κ * (1 - γ) ^ H) ^ d := by
  have hγ1 : γ ≤ 1 := (hK 0).gamma_le_one
  have hκ0 : 0 ≤ κ := (hK 0).kappa_nonneg
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hbatch_prod : ∀ k : ℕ,
      ‖statePhi A B H Kseq ((m₀ + k) * H + (H - 1)) (m₀ * H)‖ ≤
        (κ * (1 - γ) ^ H) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.add_zero, statePhi_within_batch_start A B Kseq m₀ (H - 1) (Nat.sub_lt hH Nat.one_pos),
        Nat.sub_add_cancel hH, pow_one]
      exact (hK m₀).norm_closedLoop_pow_le H
    | succ k ih =>
      have hstep : ((m₀ + k) * H + (H - 1)) + 1 = (m₀ + (k + 1)) * H := by
        calc
          (m₀ + k) * H + (H - 1) + 1 = (m₀ + k) * H + (H - 1 + 1) := by ring
          _ = (m₀ + k) * H + H := by rw [Nat.sub_add_cancel hH]
          _ = (m₀ + (k + 1)) * H := by ring
      have h1 : m₀ * H ≤ ((m₀ + k) * H + (H - 1)) + 1 := by
        rw [hstep]
        exact Nat.mul_le_mul_right H (by omega)
      have h2 : (m₀ + k) * H + (H - 1) ≤ (m₀ + (k + 1)) * H + (H - 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right H (by omega)) _
      have hcoc := statePhi_mul_statePhi A B H Kseq h1 h2
      rw [hstep] at hcoc
      have hblock :=
        statePhi_within_batch_start A B Kseq (m₀ + (k + 1)) (H - 1) (Nat.sub_lt hH Nat.one_pos)
      rw [Nat.sub_add_cancel hH] at hblock
      rw [← hcoc, hblock, pow_succ]
      calc
        ‖(A - B * Kseq (m₀ + (k + 1))) ^ H *
            statePhi A B H Kseq ((m₀ + k) * H + (H - 1)) (m₀ * H)‖
            ≤ ‖(A - B * Kseq (m₀ + (k + 1))) ^ H‖ *
                ‖statePhi A B H Kseq ((m₀ + k) * H + (H - 1)) (m₀ * H)‖ := norm_mul_le _ _
        _ ≤ (κ * (1 - γ) ^ H) * (κ * (1 - γ) ^ H) ^ (k + 1) :=
              mul_le_mul ((hK (m₀ + (k + 1))).norm_closedLoop_pow_le H) ih (norm_nonneg _)
                (mul_nonneg hκ0 (pow_nonneg h1γ H))
        _ = (κ * (1 - γ) ^ H) ^ (k + 1) * (κ * (1 - γ) ^ H) := mul_comm _ _
  rcases r with _ | r
  · rcases d with _ | k
    · omega
    · have heq : (m₀ + (k + 1)) * H + 0 - 1 = (m₀ + k) * H + (H - 1) := by
        calc
          (m₀ + (k + 1)) * H + 0 - 1 = (m₀ + k) * H + H - 1 := by ring_nf
          _ = (m₀ + k) * H + (H - 1) := Nat.add_sub_assoc hH _
      rw [heq, pow_zero, mul_one]
      calc
        ‖statePhi A B H Kseq ((m₀ + k) * H + (H - 1)) (m₀ * H)‖
            ≤ (κ * (1 - γ) ^ H) ^ (k + 1) := hbatch_prod k
        _ = 1 * (κ * (1 - γ) ^ H) ^ (k + 1) := (one_mul _).symm
        _ ≤ max 1 κ * (κ * (1 - γ) ^ H) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left 1 κ)
              (pow_nonneg (mul_nonneg hκ0 (pow_nonneg h1γ H)) _)
  · rcases d with _ | k
    · have heq : (m₀ + 0) * H + (r + 1) - 1 = m₀ * H + r := by
        simp [Nat.add_sub_assoc]
      rw [heq, pow_zero, mul_one,
        statePhi_within_batch_start A B Kseq m₀ r (Nat.lt_of_succ_lt hr)]
      calc
        ‖(A - B * Kseq m₀) ^ (r + 1)‖ ≤ κ * (1 - γ) ^ (r + 1) :=
          (hK m₀).norm_closedLoop_pow_le (r + 1)
        _ ≤ max 1 κ * (1 - γ) ^ (r + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 κ) (pow_nonneg h1γ (r + 1))
    · have heq : (m₀ + (k + 1)) * H + (r + 1) - 1 = (m₀ + (k + 1)) * H + r :=
        Nat.add_sub_assoc (Nat.succ_pos r) _
      have hstep : ((m₀ + k) * H + (H - 1)) + 1 = (m₀ + (k + 1)) * H := by
        calc
          (m₀ + k) * H + (H - 1) + 1 = (m₀ + k) * H + (H - 1 + 1) := by ring
          _ = (m₀ + k) * H + H := by rw [Nat.sub_add_cancel hH]
          _ = (m₀ + (k + 1)) * H := by ring
      have h1 : m₀ * H ≤ ((m₀ + k) * H + (H - 1)) + 1 := by
        rw [hstep]
        exact Nat.mul_le_mul_right H (by omega)
      have h2 : (m₀ + k) * H + (H - 1) ≤ (m₀ + (k + 1)) * H + r := by
        have : (m₀ + k) * H + (H - 1) ≤ (m₀ + (k + 1)) * H := by omega
        exact le_trans this (Nat.le_add_right _ _)
      have hcoc := statePhi_mul_statePhi A B H Kseq h1 h2
      rw [hstep] at hcoc
      rw [heq, ← hcoc,
        statePhi_within_batch_start A B Kseq (m₀ + (k + 1)) r (Nat.lt_of_succ_lt hr)]
      calc
        ‖(A - B * Kseq (m₀ + (k + 1))) ^ (r + 1) *
            statePhi A B H Kseq ((m₀ + k) * H + (H - 1)) (m₀ * H)‖
            ≤ ‖(A - B * Kseq (m₀ + (k + 1))) ^ (r + 1)‖ *
                ‖statePhi A B H Kseq ((m₀ + k) * H + (H - 1)) (m₀ * H)‖ := norm_mul_le _ _
        _ ≤ (κ * (1 - γ) ^ (r + 1)) * (κ * (1 - γ) ^ H) ^ (k + 1) :=
              mul_le_mul ((hK (m₀ + (k + 1))).norm_closedLoop_pow_le (r + 1)) (hbatch_prod k)
                (norm_nonneg _) (mul_nonneg hκ0 (pow_nonneg h1γ (r + 1)))
        _ ≤ (max 1 κ * (1 - γ) ^ (r + 1)) * (κ * (1 - γ) ^ H) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right 1 κ) (pow_nonneg h1γ (r + 1)))
                (pow_nonneg (mul_nonneg hκ0 (pow_nonneg h1γ H)) (k + 1))

end StateEvolution

end Papers.arxiv_2604_17686

end
