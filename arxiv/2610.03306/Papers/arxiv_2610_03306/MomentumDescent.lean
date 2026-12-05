module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Roy and Souvik Chakraborty, "Training-Loss Guarantees for Muon with Finite-Step
Newton--Schulz Orthogonalization", arXiv:2610.03306 (v1), https://arxiv.org/abs/2610.03306.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2610_03306.Defs
public import Papers.arxiv_2610_03306.NewtonSchulz
public import Papers.arxiv_2610_03306.StabilityBall

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Momentum-to-Gradient Alignment and One-Step Residual Decrease

Transfer of Newton--Schulz buffer alignment to the current full-batch gradient along the Muon
trajectory inside the stability ball, and one-step squared and linear residual decrease estimates.

## Main declarations

* `Papers.arxiv_2610_03306.muon_momentum_alignment`: transfer of alignment from the momentum buffer
  `B_{s+1}` to the current gradient `G(W_s)`.
* `Papers.arxiv_2610_03306.muon_step_squared_descent`: one-step squared residual decrease
  inequality.
* `Papers.arxiv_2610_03306.muon_step_linear_descent`: one-step linear residual decrease inequality
  under the local step-size condition.
* `Papers.arxiv_2610_03306.muon_step_descent`: combined one-step residual decrease lemma.

## Source correspondence

* `\label{lem:muon_momentum}` (`\eqref{eq:muon_stale_condition}`):
  `Papers.arxiv_2610_03306.muon_momentum_alignment`.
* `\label{lem:muon_step}` (`\eqref{eq:muon_squared_descent}`--`\eqref{eq:muon_linear_descent}`):
  `Papers.arxiv_2610_03306.muon_step_squared_descent`,
  `Papers.arxiv_2610_03306.muon_step_linear_descent`,
  `Papers.arxiv_2610_03306.muon_step_descent`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_03306

section MomentumAndDescent

variable {d m n : ℕ}

private lemma toEuclideanLin_sub_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B : Matrix ι κ ℝ) (w : EuclideanSpace ℝ κ) :
    (A - B).toEuclideanLin w = A.toEuclideanLin w - B.toEuclideanLin w := by
  rw [map_sub, LinearMap.sub_apply]

private lemma opNorm_neg_smul_le {c : ℝ} (hc : 0 ≤ c) (O : Matrix (Fin d) (Fin m) ℝ) :
    opNorm (-(c • O)) ≤ c * opNorm O := by
  refine opNorm_le_of_forall_norm_mulVec (mul_nonneg hc (opNorm_nonneg O)) fun v ↦ ?_
  have hvec : (-(c • O)).toEuclideanLin v = -(c • O.toEuclideanLin v) := by
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [hvec, norm_neg, norm_smul, Real.norm_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_opNorm O v) hc

private lemma norm_netOutput_sub_le {α : ℝ} {a : Fin m → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (ha : ∀ r : Fin m, |a r| = α)
    (hx : ∀ i : Fin n, ‖x i‖ = 1) (hα : 0 < α) (W V : Matrix (Fin d) (Fin m) ℝ) :
    ‖netOutput m n a x V - netOutput m n a x W‖ ≤ √(n : ℝ) * α * opNorm (V - W) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hzero : netOutput 0 n a x V - netOutput 0 n a x W = 0 := by
      ext i; simp [netOutput_apply, netEval_def]
    rw [hzero, norm_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hα.le) (opNorm_nonneg _)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  rw [← sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hα.le) (opNorm_nonneg _)),
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hcoord : ∀ i : Fin n,
      (netOutput m n a x V - netOutput m n a x W).ofLp i ^ 2 ≤ α ^ 2 * opNorm (V - W) ^ 2 := by
    intro i
    have habs :
        |(netOutput m n a x V - netOutput m n a x W).ofLp i| ≤
          (α / √(m : ℝ)) * ∑ r : Fin m, 1 * |⟪colVec (V - W) r, x i⟫_ℝ| := by
      simp only [PiLp.sub_apply, netOutput_apply, netEval_def, ← mul_sub, ← Finset.sum_sub_distrib,
        ← mul_sub, abs_mul, abs_div, abs_one, abs_of_pos (Real.sqrt_pos.mpr hm_pos)]
      have hsum :
          |∑ r : Fin m, a r * (relu ⟪colVec V r, x i⟫_ℝ - relu ⟪colVec W r, x i⟫_ℝ)| ≤
            ∑ r : Fin m, α * |⟪colVec (V - W) r, x i⟫_ℝ| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [abs_mul, ha r, colVec_sub, inner_sub_left]
        exact mul_le_mul_of_nonneg_left (abs_relu_sub_relu_le _ _) hα.le
      calc
        1 / √(m : ℝ) *
            |∑ r : Fin m, a r * (relu ⟪colVec V r, x i⟫_ℝ - relu ⟪colVec W r, x i⟫_ℝ)|
          ≤ 1 / √(m : ℝ) * ∑ r : Fin m, α * |⟪colVec (V - W) r, x i⟫_ℝ| :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (α / √(m : ℝ)) * ∑ r : Fin m, 1 * |⟪colVec (V - W) r, x i⟫_ℝ| := by
            rw [← Finset.mul_sum]
            simp only [one_mul]
            ring
    have hsq1 :
        (netOutput m n a x V - netOutput m n a x W).ofLp i ^ 2 ≤
          ((α / √(m : ℝ)) * ∑ r : Fin m, 1 * |⟪colVec (V - W) r, x i⟫_ℝ|) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ : Fin m ↦ (1 : ℝ)) (fun r ↦ |⟪colVec (V - W) r, x i⟫_ℝ|)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sq_abs] at hcs
    have hcol : ∑ r : Fin m, ⟪colVec (V - W) r, x i⟫_ℝ ^ 2 ≤ opNorm (V - W) ^ 2 := by
      calc
        ∑ r : Fin m, ⟪colVec (V - W) r, x i⟫_ℝ ^ 2
          = ‖(WithLp.toLp 2 (fun r : Fin m ↦ ⟪colVec (V - W) r, x i⟫_ℝ) :
              EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [Real.norm_eq_abs, sq_abs]
        _ ≤ (opNorm (V - W) * ‖x i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_colInner_le_opNorm (V - W) (x i)) 2
        _ = opNorm (V - W) ^ 2 := by rw [hx i, mul_one]
    calc
      (netOutput m n a x V - netOutput m n a x W).ofLp i ^ 2
        ≤ ((α / √(m : ℝ)) * ∑ r : Fin m, 1 * |⟪colVec (V - W) r, x i⟫_ℝ|) ^ 2 := hsq1
      _ = (α ^ 2 / √(m : ℝ) ^ 2) *
            (∑ r : Fin m, 1 * |⟪colVec (V - W) r, x i⟫_ℝ|) ^ 2 := by ring
      _ ≤ (α ^ 2 / (m : ℝ)) * ((m : ℝ) * ∑ r : Fin m, ⟪colVec (V - W) r, x i⟫_ℝ ^ 2) := by
            rw [Real.sq_sqrt hm_pos.le]
            exact mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = α ^ 2 * ∑ r : Fin m, ⟪colVec (V - W) r, x i⟫_ℝ ^ 2 := by field_simp
      _ ≤ α ^ 2 * opNorm (V - W) ^ 2 := mul_le_mul_of_nonneg_left hcol (sq_nonneg α)
  calc
    ∑ i : Fin n, (netOutput m n a x V - netOutput m n a x W).ofLp i ^ 2
      ≤ ∑ _i : Fin n, α ^ 2 * opNorm (V - W) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (n : ℝ) * (α ^ 2 * opNorm (V - W) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (√(n : ℝ) * α * opNorm (V - W)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        ring

private lemma norm_jacobianMatrix_vecMat_le {α : ℝ} {a : Fin m → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (ha : ∀ r : Fin m, |a r| = α)
    (hx : ∀ i : Fin n, ‖x i‖ = 1) (hα : 0 < α)
    (W O : Matrix (Fin d) (Fin m) ℝ) :
    ‖(jacobianMatrix m n a x W).toEuclideanLin (vecMat O)‖ ≤ √(n : ℝ) * α * opNorm O := by
  by_cases hm0 : m = 0
  · subst hm0
    have hzero : (jacobianMatrix 0 n a x W).toEuclideanLin (vecMat O) = 0 := by
      ext i; simp [jacobianMatrix_toEuclideanLin_vecMat]
    rw [hzero, norm_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hα.le) (opNorm_nonneg O)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  rw [← sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hα.le) (opNorm_nonneg O)),
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hcoord : ∀ i : Fin n,
      ((jacobianMatrix m n a x W).toEuclideanLin (vecMat O)).ofLp i ^ 2 ≤ α ^ 2 * opNorm O ^ 2 := by
    intro i
    have habs :
        |((jacobianMatrix m n a x W).toEuclideanLin (vecMat O)).ofLp i| ≤
          (α / √(m : ℝ)) * ∑ r : Fin m, 1 * |⟪colVec O r, x i⟫_ℝ| := by
      rw [jacobianMatrix_toEuclideanLin_vecMat, abs_mul, abs_div, abs_one,
        abs_of_pos (Real.sqrt_pos.mpr hm_pos)]
      have hsum :
          |∑ r : Fin m, a r * reluDeriv ⟪colVec W r, x i⟫_ℝ * ⟪colVec O r, x i⟫_ℝ| ≤
            ∑ r : Fin m, α * |⟪colVec O r, x i⟫_ℝ| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [abs_mul, abs_mul, ha r, abs_of_nonneg (reluDeriv_nonneg _)]
        calc
          α * reluDeriv ⟪colVec W r, x i⟫_ℝ * |⟪colVec O r, x i⟫_ℝ|
            ≤ α * 1 * |⟪colVec O r, x i⟫_ℝ| := by
              gcongr
              exact reluDeriv_le_one _
          _ = α * |⟪colVec O r, x i⟫_ℝ| := by ring
      calc
        1 / √(m : ℝ) *
            |∑ r : Fin m, a r * reluDeriv ⟪colVec W r, x i⟫_ℝ * ⟪colVec O r, x i⟫_ℝ|
          ≤ 1 / √(m : ℝ) * ∑ r : Fin m, α * |⟪colVec O r, x i⟫_ℝ| :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (α / √(m : ℝ)) * ∑ r : Fin m, 1 * |⟪colVec O r, x i⟫_ℝ| := by
            rw [← Finset.mul_sum]
            simp only [one_mul]
            ring
    have hsq1 :
        ((jacobianMatrix m n a x W).toEuclideanLin (vecMat O)).ofLp i ^ 2 ≤
          ((α / √(m : ℝ)) * ∑ r : Fin m, 1 * |⟪colVec O r, x i⟫_ℝ|) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ : Fin m ↦ (1 : ℝ)) (fun r ↦ |⟪colVec O r, x i⟫_ℝ|)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sq_abs] at hcs
    have hcol : ∑ r : Fin m, ⟪colVec O r, x i⟫_ℝ ^ 2 ≤ opNorm O ^ 2 := by
      calc
        ∑ r : Fin m, ⟪colVec O r, x i⟫_ℝ ^ 2
          = ‖(WithLp.toLp 2 (fun r : Fin m ↦ ⟪colVec O r, x i⟫_ℝ) :
              EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [Real.norm_eq_abs, sq_abs]
        _ ≤ (opNorm O * ‖x i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_colInner_le_opNorm O (x i)) 2
        _ = opNorm O ^ 2 := by rw [hx i, mul_one]
    calc
      ((jacobianMatrix m n a x W).toEuclideanLin (vecMat O)).ofLp i ^ 2
        ≤ ((α / √(m : ℝ)) * ∑ r : Fin m, 1 * |⟪colVec O r, x i⟫_ℝ|) ^ 2 := hsq1
      _ = (α ^ 2 / √(m : ℝ) ^ 2) *
            (∑ r : Fin m, 1 * |⟪colVec O r, x i⟫_ℝ|) ^ 2 := by ring
      _ ≤ (α ^ 2 / (m : ℝ)) * ((m : ℝ) * ∑ r : Fin m, ⟪colVec O r, x i⟫_ℝ ^ 2) := by
            rw [Real.sq_sqrt hm_pos.le]
            exact mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = α ^ 2 * ∑ r : Fin m, ⟪colVec O r, x i⟫_ℝ ^ 2 := by field_simp
      _ ≤ α ^ 2 * opNorm O ^ 2 := mul_le_mul_of_nonneg_left hcol (sq_nonneg α)
  calc
    ∑ i : Fin n, ((jacobianMatrix m n a x W).toEuclideanLin (vecMat O)).ofLp i ^ 2
      ≤ ∑ _i : Fin n, α ^ 2 * opNorm O ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (n : ℝ) * (α ^ 2 * opNorm O ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (√(n : ℝ) * α * opNorm O) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        ring

private lemma norm_transpose_le_of_vecMat (D : Matrix (Fin n) (Fin m × Fin d) ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ O : Matrix (Fin d) (Fin m) ℝ, ‖D.toEuclideanLin (vecMat O)‖ ≤ C * opNorm O)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Dᵀ.toEuclideanLin v‖ ≤ C * ‖v‖ := by
  let w : EuclideanSpace ℝ (Fin m × Fin d) := Dᵀ.toEuclideanLin v
  let O : Matrix (Fin d) (Fin m) ℝ := Matrix.of fun k r ↦ w.ofLp (r, k)
  have hvec : vecMat O = w := by
    ext p
    rcases p with ⟨r, k⟩
    rfl
  have hop : opNorm O ≤ ‖w‖ := by
    calc
      opNorm O ≤ frobNorm O := opNorm_le_frobNorm O
      _ = ‖vecMat O‖ := (norm_vecMat O).symm
      _ = ‖w‖ := by rw [hvec]
  rcases eq_or_ne w 0 with hw0 | hw0
  · change ‖w‖ ≤ C * ‖v‖
    rw [hw0, norm_zero]
    positivity
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hsq : ‖w‖ ^ 2 ≤ (C * ‖v‖) * ‖w‖ := by
      calc
        ‖w‖ ^ 2 = ⟪w, Dᵀ.toEuclideanLin v⟫_ℝ := by
          rw [real_inner_self_eq_norm_sq]
        _ = ⟪D.toEuclideanLin w, v⟫_ℝ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        _ ≤ ‖D.toEuclideanLin (vecMat O)‖ * ‖v‖ := by
          rw [hvec]
          exact real_inner_le_norm _ _
        _ ≤ (C * opNorm O) * ‖v‖ := mul_le_mul_of_nonneg_right (hD O) (norm_nonneg v)
        _ ≤ (C * ‖w‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hop hC) (norm_nonneg v)
        _ = (C * ‖v‖) * ‖w‖ := by ring
    change ‖w‖ ≤ C * ‖v‖
    nlinarith

private lemma muonTrajB_succ_eq_sum (K : ℕ) (p : Fin K → Polynomial ℝ) (m n : ℕ)
    (a : Fin m → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (η μ : ℝ) (W₀ : Matrix (Fin d) (Fin m) ℝ) :
    ∀ s : ℕ,
      muonTrajW.muonTrajB K p m n a x y η μ W₀ (s + 1) =
        ∑ j ∈ Finset.range (s + 1),
          μ ^ j • gradMatrix m n a x y (muonTrajW K p m n a x y η μ W₀ (s - j))
  | 0 => by
      simp [muonTrajB_succ, muonTrajB_zero]
  | s + 1 => by
      rw [muonTrajB_succ, muonTrajB_succ_eq_sum K p m n a x y η μ W₀ s, Finset.smul_sum]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [pow_zero, one_smul, Nat.sub_zero, pow_succ', mul_smul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : s + 1 - (j + 1) = s - j := by omega
      rw [hsub]

private lemma one_sub_mul_sum_nat_mul_pow (μ : ℝ) (s : ℕ) :
    (1 - μ) * ∑ j ∈ Finset.range (s + 1), (j : ℝ) * μ ^ j =
      (∑ j ∈ Finset.range (s + 1), μ ^ j) - 1 - (s : ℝ) * μ ^ (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Finset.sum_range_succ (fun j : ℕ ↦ (j : ℝ) * μ ^ j) (s + 1),
        Finset.sum_range_succ (fun j : ℕ ↦ μ ^ j) (s + 1), mul_add, ih]
      push_cast
      rw [pow_succ _ (s + 1)]
      ring

private lemma sum_nat_mul_pow_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (s : ℕ) :
    ∑ j ∈ Finset.range (s + 1), (j : ℝ) * μ ^ j ≤
      (1 / (1 - μ)) * ∑ j ∈ Finset.range (s + 1), μ ^ j := by
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  have hid := one_sub_mul_sum_nat_mul_pow μ s
  have hS_sub : (∑ j ∈ Finset.range (s + 1), μ ^ j) - 1 ≤
      μ * ∑ j ∈ Finset.range (s + 1), μ ^ j := by
    calc
      (∑ j ∈ Finset.range (s + 1), μ ^ j) - 1
        = ∑ k ∈ Finset.range s, μ ^ (k + 1) := by
            rw [Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
      _ ≤ ∑ k ∈ Finset.range (s + 1), μ ^ (k + 1) := by
            rw [Finset.sum_range_succ]
            exact le_add_of_nonneg_right (pow_nonneg hμ0 (s + 1))
      _ = μ * ∑ k ∈ Finset.range (s + 1), μ ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [pow_succ']
  have hprod : (1 - μ) * ∑ j ∈ Finset.range (s + 1), (j : ℝ) * μ ^ j ≤
      1 * ∑ j ∈ Finset.range (s + 1), μ ^ j := by
    have hs : 0 ≤ (s : ℝ) * μ ^ (s + 1) := by positivity
    have hS : 0 ≤ ∑ j ∈ Finset.range (s + 1), μ ^ j :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg hμ0 _
    nlinarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h1μ, mul_comm]
  linarith

private lemma frobNorm_gradMatrix_ge_of_minEigenvalue {a : Fin m → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin n)}
    {α lam0 : ℝ} {W : Matrix (Fin d) (Fin m) ℝ}
    (hn : 0 < n) (hα : 0 < α) (hlam0 : 0 < lam0)
    (hmin : α ^ 2 * lam0 / 2 ≤ minEigenvalue (ntkMatrix_isHermitian m n a x W) hn) :
    α * √(lam0 / 2) * ‖residual y (netOutput m n a x W)‖ ≤
      frobNorm (gradMatrix m n a x y W) := by
  rw [← sq_le_sq₀ (by positivity) (frobNorm_nonneg _), frobNorm_gradMatrix_sq]
  have hray := minEigenvalue_mul_norm_sq_le_inner (ntkMatrix_isHermitian m n a x W) hn
    (residual y (netOutput m n a x W))
  have hmul : (α ^ 2 * lam0 / 2) * ‖residual y (netOutput m n a x W)‖ ^ 2 ≤
      minEigenvalue (ntkMatrix_isHermitian m n a x W) hn *
        ‖residual y (netOutput m n a x W)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
  calc
    (α * √(lam0 / 2) * ‖residual y (netOutput m n a x W)‖) ^ 2
      = α ^ 2 * (√(lam0 / 2) ^ 2) * ‖residual y (netOutput m n a x W)‖ ^ 2 := by ring
    _ = (α ^ 2 * lam0 / 2) * ‖residual y (netOutput m n a x W)‖ ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        ring
    _ ≤ ⟪residual y (netOutput m n a x W),
          (ntkMatrix m n a x W).toEuclideanLin (residual y (netOutput m n a x W))⟫_ℝ :=
        hmul.trans hray

private lemma three_div_eighteen_le : (3 : ℝ) / 18 ≤ 1 / (4 * √2) := by
  have hsqrt2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma quarter_le_inv_sqrt_two_sub : (1 / 4 : ℝ) ≤ 1 / √2 - 2 / 18 := by
  have hsqrt2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : (13 : ℝ) / 36 ≤ 1 / √2 := by
    rw [div_le_div_iff₀ (by norm_num) hsqrt2]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

private lemma sqrt_one_sub_le {z : ℝ} (hz1 : z ≤ 1) :
    √(1 - z) ≤ 1 - z / 2 := by
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  nlinarith [sq_nonneg z]

private lemma norm_residual_traj_sub_le {K : ℕ} {p : Fin K → Polynomial ℝ}
    {a : Fin m → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (y : EuclideanSpace ℝ (Fin n)) {α M η μ : ℝ}
    (ha : ∀ r : Fin m, |a r| = α) (hx : ∀ i : Fin n, ‖x i‖ = 1) (hα : 0 < α)
    (hM : 0 < M) (hη0 : 0 ≤ η) (W₀ : Matrix (Fin d) (Fin m) ℝ)
    (hO : ∀ r : ℕ,
      opNorm (nsMap K p (muonTrajW.muonTrajB K p m n a x y η μ W₀ (r + 1))) ≤ M) :
    ∀ (d_step k : ℕ),
      ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ k)) -
          residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ (k + d_step)))‖ ≤
        (d_step : ℝ) * √(n : ℝ) * M * α * η
  | 0, k => by simp
  | d_step + 1, k => by
      have hstep :
          ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ (k + d_step))) -
              residual y (netOutput m n a x
                (muonTrajW K p m n a x y η μ W₀ (k + d_step + 1)))‖ ≤
            √(n : ℝ) * M * α * η := by
        have hres_eq :
            residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ (k + d_step))) -
              residual y (netOutput m n a x
                (muonTrajW K p m n a x y η μ W₀ (k + d_step + 1))) =
              netOutput m n a x (muonTrajW K p m n a x y η μ W₀ (k + d_step + 1)) -
                netOutput m n a x (muonTrajW K p m n a x y η μ W₀ (k + d_step)) := by
          ext i; simp [residual_apply]
        have hW_diff :
            muonTrajW K p m n a x y η μ W₀ (k + d_step + 1) -
              muonTrajW K p m n a x y η μ W₀ (k + d_step) =
              -(η • nsMap K p
                (muonTrajW.muonTrajB K p m n a x y η μ W₀ (k + d_step + 1))) := by
          rw [muonTrajW_succ]
          abel
        rw [hres_eq]
        calc
          ‖netOutput m n a x (muonTrajW K p m n a x y η μ W₀ (k + d_step + 1)) -
              netOutput m n a x (muonTrajW K p m n a x y η μ W₀ (k + d_step))‖
            ≤ √(n : ℝ) * α *
                opNorm (muonTrajW K p m n a x y η μ W₀ (k + d_step + 1) -
                  muonTrajW K p m n a x y η μ W₀ (k + d_step)) :=
              norm_netOutput_sub_le ha hx hα _ _
          _ ≤ √(n : ℝ) * α * (η * M) := by
              rw [hW_diff]
              have hop := (opNorm_neg_smul_le hη0 _).trans
                (mul_le_mul_of_nonneg_left (hO (k + d_step)) hη0)
              exact mul_le_mul_of_nonneg_left hop (by positivity)
          _ = √(n : ℝ) * M * α * η := by ring
      have htri :
          ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ k)) -
              residual y (netOutput m n a x
                (muonTrajW K p m n a x y η μ W₀ (k + (d_step + 1))))‖ ≤
            ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ k)) -
                residual y (netOutput m n a x
                  (muonTrajW K p m n a x y η μ W₀ (k + d_step)))‖ +
              ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ (k + d_step))) -
                residual y (netOutput m n a x
                  (muonTrajW K p m n a x y η μ W₀ (k + d_step + 1)))‖ := by
        have hadd : k + (d_step + 1) = k + d_step + 1 := by omega
        rw [hadd]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have ih := norm_residual_traj_sub_le y ha hx hα hM hη0 W₀ hO d_step k
      push_cast
      linarith

private lemma muon_momentum_alignment_aux {K : ℕ} {p : Fin K → Polynomial ℝ}
    {a : Fin m → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin n)} {R₀ α δ lam0 κ M ε η μ : ℝ}
    {W₀ : Matrix (Fin d) (Fin m) ℝ} {s : ℕ}
    (hn : 0 < n) (ha : ∀ r : Fin m, |a r| = α) (hx : ∀ i : Fin n, ‖x i‖ = 1)
    (hα : 0 < α) (hδ : 0 < δ) (hlam0 : 0 < lam0)
    (hlam0_le : lam0 ≤ minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hκ : 0 < κ) (hM : 0 < M) (hκM : κ ≤ M)
    (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hη0 : 0 ≤ η)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 κ M ≤ (m : ℝ))
    (hE : goodEvent m n a x y R₀ α δ lam0 κ M W₀)
    (hns : ∀ r : ℕ,
      κ * frobNorm (muonTrajW.muonTrajB K p m n a x y η μ W₀ (r + 1)) ≤
        frobInner (muonTrajW.muonTrajB K p m n a x y η μ W₀ (r + 1))
          (nsMap K p (muonTrajW.muonTrajB K p m n a x y η μ W₀ (r + 1))) ∧
      opNorm (nsMap K p (muonTrajW.muonTrajB K p m n a x y η μ W₀ (r + 1))) ≤ M)
    (hBall : ∀ k ≤ s, muonTrajW K p m n a x y η μ W₀ k ∈ stabilityBall n R₀ α lam0 κ M W₀)
    (hres : √(2 * ε) <
      ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))‖)
    (hη : η ≤ (1 - μ) * (κ * √(lam0 * ε) / (8 * M ^ 2 * (n : ℝ) * α))) :
    (κ / 2) * frobNorm (gradMatrix m n a x y (muonTrajW K p m n a x y η μ W₀ s)) ≤
      frobInner (gradMatrix m n a x y (muonTrajW K p m n a x y η μ W₀ s))
        (nsMap K p (muonTrajW.muonTrajB K p m n a x y η μ W₀ (s + 1))) := by
  let W : ℕ → Matrix (Fin d) (Fin m) ℝ := muonTrajW K p m n a x y η μ W₀
  let B : ℕ → Matrix (Fin d) (Fin m) ℝ := muonTrajW.muonTrajB K p m n a x y η μ W₀
  let G : ℕ → Matrix (Fin d) (Fin m) ℝ := fun k ↦ gradMatrix m n a x y (W k)
  let e : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ residual y (netOutput m n a x (W k))
  let O : Matrix (Fin d) (Fin m) ℝ := nsMap K p (B (s + 1))
  let S : ℝ := ∑ j ∈ Finset.range (s + 1), μ ^ j
  let D : Matrix (Fin d) (Fin m) ℝ :=
    ∑ j ∈ Finset.range (s + 1), μ ^ j • (G (s - j) - G s)
  have hS_ge_one : 1 ≤ S := by
    have h0 : (0 : ℝ) ^ 0 = 1 := pow_zero 0
    simpa [S] using Finset.single_le_sum (f := fun j ↦ μ ^ j)
      (fun j _ ↦ pow_nonneg hμ0 j) (Finset.mem_range.mpr (Nat.zero_lt_succ s))
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge_one
  have hB_split : B (s + 1) = S • G s + D := by
    have hsum : B (s + 1) = ∑ j ∈ Finset.range (s + 1), μ ^ j • G (s - j) :=
      muonTrajB_succ_eq_sum K p m n a x y η μ W₀ s
    rw [hsum]
    dsimp only [S, D]
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_add, add_sub_cancel]
  have hO_op : opNorm O ≤ M := (hns s).2
  have hB_align : κ * frobNorm (B (s + 1)) ≤ frobInner (B (s + 1)) O := (hns s).1
  have hG_lb : α * √(lam0 * ε) ≤ frobNorm (G s) := by
    have hball_s := muon_ball_bounds hn ha hx hα hδ hlam0 hlam0_le hκ hM hκM hR₀ hm hE
      (hBall s le_rfl) (hBall s le_rfl)
    have h1 := frobNorm_gradMatrix_ge_of_minEigenvalue (y := y) hn hα hlam0 hball_s.1
    have hsqrt_eq : √(lam0 * ε) = √(lam0 / 2) * √(2 * ε) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    calc
      α * √(lam0 * ε) = α * √(lam0 / 2) * √(2 * ε) := by rw [hsqrt_eq]; ring
      _ ≤ α * √(lam0 / 2) * ‖e s‖ :=
          mul_le_mul_of_nonneg_left hres.le (by positivity)
      _ ≤ frobNorm (G s) := h1
  have hG_lb_res : α * √(lam0 / 2) * ‖e s‖ ≤ frobNorm (G s) := by
    have hball_s := muon_ball_bounds hn ha hx hα hδ hlam0 hlam0_le hκ hM hκM hR₀ hm hE
      (hBall s le_rfl) (hBall s le_rfl)
    exact frobNorm_gradMatrix_ge_of_minEigenvalue (y := y) hn hα hlam0 hball_s.1
  have hterm_bound : ∀ j ∈ Finset.range (s + 1),
      κ * frobNorm (G (s - j) - G s) + |frobInner (G (s - j) - G s) O| ≤
        2 * (j : ℝ) * (n : ℝ) * M ^ 2 * α ^ 2 * η +
          (3 * κ * α * √lam0 / 18) * ‖e s‖ := by
    intro j hj
    have hj_le : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hk_le : s - j ≤ s := Nat.sub_le s j
    have hball_ks := muon_ball_bounds hn ha hx hα hδ hlam0 hlam0_le hκ hM hκM hR₀ hm hE
      (hBall (s - j) hk_le) (hBall s le_rfl)
    have hres_diff : ‖e (s - j) - e s‖ ≤ (j : ℝ) * √(n : ℝ) * M * α * η := by
      have hadd : (s - j) + j = s := Nat.sub_add_cancel hj_le
      simpa only [e, W, hadd] using
        norm_residual_traj_sub_le y ha hx hα hM hη0 W₀ (fun r ↦ (hns r).2) j (s - j)
    have hJk_vec : ∀ Q : Matrix (Fin d) (Fin m) ℝ,
        ‖(jacobianMatrix m n a x (W (s - j))).toEuclideanLin (vecMat Q)‖ ≤
          √(n : ℝ) * α * opNorm Q :=
      norm_jacobianMatrix_vecMat_le ha hx hα (W (s - j))
    have hJk_trans :
        ‖(jacobianMatrix m n a x (W (s - j)))ᵀ.toEuclideanLin (e (s - j) - e s)‖ ≤
          √(n : ℝ) * α * ‖e (s - j) - e s‖ :=
      norm_transpose_le_of_vecMat _ (by positivity) hJk_vec _
    have hJdiff_trans :
        ‖(jacobianMatrix m n a x (W (s - j)) - jacobianMatrix m n a x (W s))ᵀ.toEuclideanLin
            (e s)‖ ≤
          (κ * α * √lam0 / (18 * M)) * ‖e s‖ :=
      norm_transpose_le_of_vecMat _ (by positivity) hball_ks.2.2.1 _
    have hG_frob : frobNorm (G (s - j) - G s) ≤
        (j : ℝ) * (n : ℝ) * M * α ^ 2 * η + (κ * α * √lam0 / (18 * M)) * ‖e s‖ := by
      have hvec_sub : ∀ A B : Matrix (Fin d) (Fin m) ℝ, vecMat (A - B) = vecMat A - vecMat B := by
        intro A B; ext q; rfl
      have hvec_diff :
          vecMat (G (s - j) - G s) =
            -((jacobianMatrix m n a x (W (s - j)))ᵀ.toEuclideanLin (e (s - j) - e s)) -
              (jacobianMatrix m n a x (W (s - j)) - jacobianMatrix m n a x (W s))ᵀ.toEuclideanLin
                (e s) := by
        dsimp only [G, e]
        rw [hvec_sub, vecMat_gradMatrix, vecMat_gradMatrix, Matrix.transpose_sub,
          toEuclideanLin_sub_apply, map_sub]
        abel
      rw [← norm_vecMat, hvec_diff]
      have htri :
          ‖-((jacobianMatrix m n a x (W (s - j)))ᵀ.toEuclideanLin (e (s - j) - e s)) -
              (jacobianMatrix m n a x (W (s - j)) - jacobianMatrix m n a x (W s))ᵀ.toEuclideanLin
                (e s)‖ ≤
            ‖(jacobianMatrix m n a x (W (s - j)))ᵀ.toEuclideanLin (e (s - j) - e s)‖ +
              ‖(jacobianMatrix m n a x (W (s - j)) - jacobianMatrix m n a x (W s))ᵀ.toEuclideanLin
                (e s)‖ := by
        simpa only [norm_neg] using
          norm_sub_le (-((jacobianMatrix m n a x (W (s - j)))ᵀ.toEuclideanLin (e (s - j) - e s)))
            ((jacobianMatrix m n a x (W (s - j)) - jacobianMatrix m n a x (W s))ᵀ.toEuclideanLin
              (e s))
      have h1 : ‖(jacobianMatrix m n a x (W (s - j)))ᵀ.toEuclideanLin (e (s - j) - e s)‖ ≤
          (j : ℝ) * (n : ℝ) * M * α ^ 2 * η := by
        calc
          ‖(jacobianMatrix m n a x (W (s - j)))ᵀ.toEuclideanLin (e (s - j) - e s)‖
            ≤ √(n : ℝ) * α * ‖e (s - j) - e s‖ := hJk_trans
          _ ≤ √(n : ℝ) * α * ((j : ℝ) * √(n : ℝ) * M * α * η) :=
              mul_le_mul_of_nonneg_left hres_diff (by positivity)
          _ = (j : ℝ) * (√(n : ℝ) ^ 2) * M * α ^ 2 * η := by ring
          _ = (j : ℝ) * (n : ℝ) * M * α ^ 2 * η := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      linarith
    have hG_inner : |frobInner (G (s - j) - G s) O| ≤
        (j : ℝ) * (n : ℝ) * M ^ 2 * α ^ 2 * η + (κ * α * √lam0 / 18) * ‖e s‖ := by
      let v1 := (jacobianMatrix m n a x (W (s - j))).toEuclideanLin (vecMat O)
      let v2 :=
        (jacobianMatrix m n a x (W (s - j)) - jacobianMatrix m n a x (W s)).toEuclideanLin
          (vecMat O)
      have hinner_eq :
          frobInner (G (s - j) - G s) O = -⟪e (s - j) - e s, v1⟫_ℝ - ⟪e s, v2⟫_ℝ := by
        dsimp only [v1, v2]
        rw [frobInner_sub_left, frobInner_gradMatrix, frobInner_gradMatrix,
          toEuclideanLin_sub_apply, inner_sub_left, inner_sub_right]
        ring
      rw [hinner_eq]
      have habs :
          |-⟪e (s - j) - e s, v1⟫_ℝ - ⟪e s, v2⟫_ℝ| ≤
            ‖e (s - j) - e s‖ * ‖v1‖ + ‖e s‖ * ‖v2‖ := by
        calc
          |-⟪e (s - j) - e s, v1⟫_ℝ - ⟪e s, v2⟫_ℝ|
            ≤ |-⟪e (s - j) - e s, v1⟫_ℝ| + |⟪e s, v2⟫_ℝ| := abs_sub _ _
          _ ≤ ‖e (s - j) - e s‖ * ‖v1‖ + ‖e s‖ * ‖v2‖ := by
              rw [abs_neg]
              exact add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      have h1 : ‖e (s - j) - e s‖ *
          ‖(jacobianMatrix m n a x (W (s - j))).toEuclideanLin (vecMat O)‖ ≤
          (j : ℝ) * (n : ℝ) * M ^ 2 * α ^ 2 * η := by
        calc
          ‖e (s - j) - e s‖ *
              ‖(jacobianMatrix m n a x (W (s - j))).toEuclideanLin (vecMat O)‖
            ≤ ((j : ℝ) * √(n : ℝ) * M * α * η) * (√(n : ℝ) * α * M) :=
              mul_le_mul hres_diff
                ((hJk_vec O).trans (mul_le_mul_of_nonneg_left hO_op (by positivity)))
                (norm_nonneg _) (by positivity)
          _ = (j : ℝ) * (√(n : ℝ) ^ 2) * M ^ 2 * α ^ 2 * η := by ring
          _ = (j : ℝ) * (n : ℝ) * M ^ 2 * α ^ 2 * η := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      have h2 : ‖e s‖ *
          ‖(jacobianMatrix m n a x (W (s - j)) - jacobianMatrix m n a x (W s)).toEuclideanLin
            (vecMat O)‖ ≤
          (κ * α * √lam0 / 18) * ‖e s‖ := by
        calc
          ‖e s‖ *
              ‖(jacobianMatrix m n a x (W (s - j)) - jacobianMatrix m n a x (W s)).toEuclideanLin
                (vecMat O)‖
            ≤ ‖e s‖ * ((κ * α * √lam0 / (18 * M)) * M) :=
              mul_le_mul_of_nonneg_left
                ((hball_ks.2.2.1 O).trans (mul_le_mul_of_nonneg_left hO_op (by positivity)))
                (norm_nonneg _)
          _ = (κ * α * √lam0 / 18) * ‖e s‖ := by field_simp
      linarith
    have hκ_frob : κ * frobNorm (G (s - j) - G s) ≤
        (j : ℝ) * (n : ℝ) * M ^ 2 * α ^ 2 * η + (2 * κ * α * √lam0 / 18) * ‖e s‖ := by
      have h1 : κ * ((j : ℝ) * (n : ℝ) * M * α ^ 2 * η) ≤
          (j : ℝ) * (n : ℝ) * M ^ 2 * α ^ 2 * η := by
        have hkm : κ * M ≤ M * M := mul_le_mul_of_nonneg_right hκM hM.le
        calc
          κ * ((j : ℝ) * (n : ℝ) * M * α ^ 2 * η)
            = (κ * M) * ((j : ℝ) * (n : ℝ) * α ^ 2 * η) := by ring
          _ ≤ (M * M) * ((j : ℝ) * (n : ℝ) * α ^ 2 * η) :=
              mul_le_mul_of_nonneg_right hkm (by positivity)
          _ = (j : ℝ) * (n : ℝ) * M ^ 2 * α ^ 2 * η := by ring
      have h2 : κ * ((κ * α * √lam0 / (18 * M)) * ‖e s‖) ≤
          (2 * κ * α * √lam0 / 18) * ‖e s‖ := by
        have hkm : κ / M ≤ 1 := (div_le_one hM).mpr hκM
        calc
          κ * ((κ * α * √lam0 / (18 * M)) * ‖e s‖)
            = (κ / M) * ((κ * α * √lam0 / 18) * ‖e s‖) := by ring
          _ ≤ 1 * ((κ * α * √lam0 / 18) * ‖e s‖) :=
              mul_le_mul_of_nonneg_right hkm (by positivity)
          _ ≤ (2 * κ * α * √lam0 / 18) * ‖e s‖ := by
              have hpos : 0 ≤ (κ * α * √lam0 / 18) * ‖e s‖ := by positivity
              linarith
      calc
        κ * frobNorm (G (s - j) - G s)
          ≤ κ * ((j : ℝ) * (n : ℝ) * M * α ^ 2 * η + (κ * α * √lam0 / (18 * M)) * ‖e s‖) :=
            mul_le_mul_of_nonneg_left hG_frob hκ.le
        _ = κ * ((j : ℝ) * (n : ℝ) * M * α ^ 2 * η) +
              κ * ((κ * α * √lam0 / (18 * M)) * ‖e s‖) := by ring
        _ ≤ (j : ℝ) * (n : ℝ) * M ^ 2 * α ^ 2 * η + (2 * κ * α * √lam0 / 18) * ‖e s‖ :=
            add_le_add h1 h2
    linarith
  have hD_frob : frobNorm D ≤ ∑ j ∈ Finset.range (s + 1), μ ^ j * frobNorm (G (s - j) - G s) := by
    have haux : ∀ t : ℕ,
        frobNorm (∑ j ∈ Finset.range t, μ ^ j • (G (s - j) - G s)) ≤
          ∑ j ∈ Finset.range t, μ ^ j * frobNorm (G (s - j) - G s) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          refine (frobNorm_add_le _ _).trans (add_le_add ih ?_)
          rw [frobNorm_smul, abs_of_nonneg (pow_nonneg hμ0 t)]
    exact haux (s + 1)
  have hD_inner :
      |frobInner D O| ≤ ∑ j ∈ Finset.range (s + 1), μ ^ j * |frobInner (G (s - j) - G s) O| := by
    have haux : ∀ t : ℕ,
        |frobInner (∑ j ∈ Finset.range t, μ ^ j • (G (s - j) - G s)) O| ≤
          ∑ j ∈ Finset.range t, μ ^ j * |frobInner (G (s - j) - G s) O| := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, frobInner_add_left,
            frobInner_smul_left]
          refine (abs_add_le _ _).trans (add_le_add ih ?_)
          rw [abs_mul, abs_of_nonneg (pow_nonneg hμ0 t)]
    exact haux (s + 1)
  have hD_comb : κ * frobNorm D + |frobInner D O| ≤ (κ / 2) * S * frobNorm (G s) := by
    have hsum_j := sum_nat_mul_pow_le hμ0 hμ1 s
    have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hstep1 :
        2 * (n : ℝ) * M ^ 2 * α ^ 2 * η *
            (∑ j ∈ Finset.range (s + 1), (j : ℝ) * μ ^ j) ≤
          (κ / 4) * frobNorm (G s) * S := by
      calc
        2 * (n : ℝ) * M ^ 2 * α ^ 2 * η *
            (∑ j ∈ Finset.range (s + 1), (j : ℝ) * μ ^ j)
          ≤ 2 * (n : ℝ) * M ^ 2 * α ^ 2 * η * ((1 / (1 - μ)) * S) :=
            mul_le_mul_of_nonneg_left hsum_j (by positivity)
        _ ≤ 2 * (n : ℝ) * M ^ 2 * α ^ 2 *
              ((1 - μ) * (κ * √(lam0 * ε) / (8 * M ^ 2 * (n : ℝ) * α))) *
              ((1 / (1 - μ)) * S) := by
            have hmul := mul_le_mul_of_nonneg_left hη
              (by positivity : 0 ≤ 2 * (n : ℝ) * M ^ 2 * α ^ 2)
            exact mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (κ / 4) * (α * √(lam0 * ε)) * S := by
            field_simp
            ring
        _ ≤ (κ / 4) * frobNorm (G s) * S := by
            gcongr
    have hstep2 : (3 * κ * α * √lam0 / 18) * ‖e s‖ * S ≤ (κ / 4) * frobNorm (G s) * S := by
      have hsqrt_div : √(lam0 / 2) = √lam0 / √2 := Real.sqrt_div hlam0.le 2
      have h318 := three_div_eighteen_le
      have hle : (3 * κ * α * √lam0 / 18) * ‖e s‖ ≤ (κ / 4) * frobNorm (G s) := by
        calc
          (3 * κ * α * √lam0 / 18) * ‖e s‖
            = κ * α * √lam0 * ((3 / 18) * ‖e s‖) := by ring
          _ ≤ κ * α * √lam0 * ((1 / (4 * √2)) * ‖e s‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h318 (norm_nonneg _)) (by positivity)
          _ = (κ / 4) * (α * (√lam0 / √2) * ‖e s‖) := by ring
          _ = (κ / 4) * (α * √(lam0 / 2) * ‖e s‖) := by rw [← hsqrt_div]
          _ ≤ (κ / 4) * frobNorm (G s) :=
              mul_le_mul_of_nonneg_left hG_lb_res (by positivity)
      exact mul_le_mul_of_nonneg_right hle hS_pos.le
    calc
      κ * frobNorm D + |frobInner D O|
        ≤ κ * (∑ j ∈ Finset.range (s + 1), μ ^ j * frobNorm (G (s - j) - G s)) +
            ∑ j ∈ Finset.range (s + 1), μ ^ j * |frobInner (G (s - j) - G s) O| :=
          add_le_add (mul_le_mul_of_nonneg_left hD_frob hκ.le) hD_inner
      _ = ∑ j ∈ Finset.range (s + 1),
            μ ^ j * (κ * frobNorm (G (s - j) - G s) + |frobInner (G (s - j) - G s) O|) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ ≤ ∑ j ∈ Finset.range (s + 1),
            μ ^ j * (2 * (j : ℝ) * (n : ℝ) * M ^ 2 * α ^ 2 * η +
              (3 * κ * α * √lam0 / 18) * ‖e s‖) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact mul_le_mul_of_nonneg_left (hterm_bound j hj) (pow_nonneg hμ0 j)
      _ = 2 * (n : ℝ) * M ^ 2 * α ^ 2 * η *
              (∑ j ∈ Finset.range (s + 1), (j : ℝ) * μ ^ j) +
            (3 * κ * α * √lam0 / 18) * ‖e s‖ * S := by
          dsimp only [S]
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib]
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ ≤ (κ / 4) * frobNorm (G s) * S + (κ / 4) * frobNorm (G s) * S := add_le_add hstep1 hstep2
      _ = (κ / 2) * S * frobNorm (G s) := by ring
  have hS_tri : S * frobNorm (G s) ≤ frobNorm (B (s + 1)) + frobNorm D := by
    have hSG : B (s + 1) - D = S • G s := by rw [hB_split, add_sub_cancel_right]
    calc
      S * frobNorm (G s) = |S| * frobNorm (G s) := by rw [abs_of_pos hS_pos]
      _ = frobNorm (S • G s) := (frobNorm_smul S (G s)).symm
      _ = frobNorm (B (s + 1) - D) := by rw [hSG]
      _ ≤ frobNorm (B (s + 1)) + frobNorm D := frobNorm_sub_le _ _
  have hS_align : S * ((κ / 2) * frobNorm (G s)) ≤ S * frobInner (G s) O := by
    have hB_inner : frobInner (B (s + 1)) O = S * frobInner (G s) O + frobInner D O := by
      rw [hB_split, frobInner_add_left, frobInner_smul_left]
    have hD_abs : frobInner D O ≤ |frobInner D O| := le_abs_self _
    have hκ_tri : S * (κ * frobNorm (G s)) ≤ κ * frobNorm (B (s + 1)) + κ * frobNorm D := by
      have hmul := mul_le_mul_of_nonneg_left hS_tri hκ.le
      linarith
    have hcomm : (κ / 2) * S * frobNorm (G s) = S * ((κ / 2) * frobNorm (G s)) := by ring
    have hhalf : S * (κ * frobNorm (G s)) = 2 * (S * ((κ / 2) * frobNorm (G s))) := by ring
    linarith
  exact le_of_mul_le_mul_left hS_align hS_pos

private lemma muon_step_descent_aux {K : ℕ} {p : Fin K → Polynomial ℝ}
    {a : Fin m → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin n)} {R₀ α δ lam0 κ M η μ : ℝ}
    {W₀ : Matrix (Fin d) (Fin m) ℝ} {s : ℕ}
    (hn : 0 < n) (ha : ∀ r : Fin m, |a r| = α) (hx : ∀ i : Fin n, ‖x i‖ = 1)
    (hα : 0 < α) (hδ : 0 < δ) (hlam0 : 0 < lam0)
    (hlam0_le : lam0 ≤ minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hκ : 0 < κ) (hM : 0 < M) (hκM : κ ≤ M) (hη0 : 0 ≤ η)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 κ M ≤ (m : ℝ))
    (hE : goodEvent m n a x y R₀ α δ lam0 κ M W₀)
    (hO_op : opNorm (nsMap K p (muonTrajW.muonTrajB K p m n a x y η μ W₀ (s + 1))) ≤ M)
    (hWs : muonTrajW K p m n a x y η μ W₀ s ∈ stabilityBall n R₀ α lam0 κ M W₀)
    (hWs1 : muonTrajW K p m n a x y η μ W₀ (s + 1) ∈ stabilityBall n R₀ α lam0 κ M W₀)
    (halign :
      (κ / 2) * frobNorm (gradMatrix m n a x y (muonTrajW K p m n a x y η μ W₀ s)) ≤
        frobInner (gradMatrix m n a x y (muonTrajW K p m n a x y η μ W₀ s))
          (nsMap K p (muonTrajW.muonTrajB K p m n a x y η μ W₀ (s + 1)))) :
    ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ (s + 1)))‖ ^ 2 ≤
      ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))‖ ^ 2 -
        (κ * α * η * √lam0 / 4) *
          ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))‖ +
        (n : ℝ) * M ^ 2 * α ^ 2 * η ^ 2 := by
  let W_s := muonTrajW K p m n a x y η μ W₀ s
  let W_s1 := muonTrajW K p m n a x y η μ W₀ (s + 1)
  let O := nsMap K p (muonTrajW.muonTrajB K p m n a x y η μ W₀ (s + 1))
  let e_s := residual y (netOutput m n a x W_s)
  let e_s1 := residual y (netOutput m n a x W_s1)
  let Δu := netOutput m n a x W_s1 - netOutput m n a x W_s
  let ξ := Δu - (jacobianMatrix m n a x W_s).toEuclideanLin (vecMat (W_s1 - W_s))
  have hW_diff : W_s1 - W_s = -(η • O) := by
    dsimp only [W_s1, W_s, O]
    rw [muonTrajW_succ]
    abel
  have hop_diff : opNorm (W_s1 - W_s) ≤ η * M := by
    rw [hW_diff]
    exact (opNorm_neg_smul_le hη0 O).trans (mul_le_mul_of_nonneg_left hO_op hη0)
  have hΔu_norm : ‖Δu‖ ≤ √(n : ℝ) * M * α * η := by
    calc
      ‖Δu‖ ≤ √(n : ℝ) * α * opNorm (W_s1 - W_s) := norm_netOutput_sub_le ha hx hα W_s W_s1
      _ ≤ √(n : ℝ) * α * (η * M) := mul_le_mul_of_nonneg_left hop_diff (by positivity)
      _ = √(n : ℝ) * M * α * η := by ring
  have hΔu_sq : ‖Δu‖ ^ 2 ≤ (n : ℝ) * M ^ 2 * α ^ 2 * η ^ 2 := by
    calc
      ‖Δu‖ ^ 2 ≤ (√(n : ℝ) * M * α * η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΔu_norm 2
      _ = (√(n : ℝ) ^ 2) * M ^ 2 * α ^ 2 * η ^ 2 := by ring
      _ = (n : ℝ) * M ^ 2 * α ^ 2 * η ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hball := muon_ball_bounds hn ha hx hα hδ hlam0 hlam0_le hκ hM hκM hR₀ hm hE hWs hWs1
  have hξ_norm : ‖ξ‖ ≤ κ * α * η * √lam0 / 18 := by
    calc
      ‖ξ‖ ≤ (κ * α * √lam0 / (18 * M)) * opNorm (W_s1 - W_s) := hball.2.2.2
      _ ≤ (κ * α * √lam0 / (18 * M)) * (η * M) :=
          mul_le_mul_of_nonneg_left hop_diff (by positivity)
      _ = κ * α * η * √lam0 / 18 := by field_simp
  have hG_lb : α * √(lam0 / 2) * ‖e_s‖ ≤ frobNorm (gradMatrix m n a x y W_s) :=
    frobNorm_gradMatrix_ge_of_minEigenvalue (y := y) hn hα hlam0 hball.1
  have hJ_vec :
      (jacobianMatrix m n a x W_s).toEuclideanLin (vecMat (W_s1 - W_s)) =
        -(η • (jacobianMatrix m n a x W_s).toEuclideanLin (vecMat O)) := by
    have hvec_smul : vecMat (W_s1 - W_s) = -(η • vecMat O) := by
      rw [hW_diff]
      ext p
      simp
    rw [hvec_smul, map_neg, map_smul]
  have hΔu_split : Δu = ξ - η • (jacobianMatrix m n a x W_s).toEuclideanLin (vecMat O) := by
    dsimp only [ξ]
    rw [hJ_vec]
    abel
  have hinner_Δu :
      ⟪e_s, Δu⟫_ℝ = ⟪e_s, ξ⟫_ℝ + η * frobInner (gradMatrix m n a x y W_s) O := by
    rw [hΔu_split, inner_sub_right, inner_smul_right, frobInner_gradMatrix]
    ring
  have hinner_lb :
      ((1 / √2 - 2 / 18) * (κ * α * η * √lam0)) * ‖e_s‖ ≤ 2 * ⟪e_s, Δu⟫_ℝ := by
    have hξ_inner : -(‖e_s‖ * ‖ξ‖) ≤ ⟪e_s, ξ⟫_ℝ := neg_le_of_abs_le (abs_real_inner_le_norm e_s ξ)
    have hsqrt_div : √(lam0 / 2) = √lam0 / √2 := Real.sqrt_div hlam0.le 2
    have halign_lb : (κ * α * η * √lam0 / (2 * √2)) * ‖e_s‖ ≤
        η * frobInner (gradMatrix m n a x y W_s) O := by
      calc
        (κ * α * η * √lam0 / (2 * √2)) * ‖e_s‖
          = η * ((κ / 2) * (α * (√lam0 / √2) * ‖e_s‖)) := by ring
        _ = η * ((κ / 2) * (α * √(lam0 / 2) * ‖e_s‖)) := by rw [← hsqrt_div]
        _ ≤ η * ((κ / 2) * frobNorm (gradMatrix m n a x y W_s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_lb (by positivity)) hη0
        _ ≤ η * frobInner (gradMatrix m n a x y W_s) O :=
            mul_le_mul_of_nonneg_left halign hη0
    have hξ_term : ‖e_s‖ * ‖ξ‖ ≤ (κ * α * η * √lam0 / 18) * ‖e_s‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hξ_norm (norm_nonneg e_s)
    rw [hinner_Δu]
    have hcomb :
        2 * (⟪e_s, ξ⟫_ℝ + η * frobInner (gradMatrix m n a x y W_s) O) ≥
          2 * (-((κ * α * η * √lam0 / 18) * ‖e_s‖) +
            (κ * α * η * √lam0 / (2 * √2)) * ‖e_s‖) := by linarith
    have heq_rhs :
        2 * (-((κ * α * η * √lam0 / 18) * ‖e_s‖) +
            (κ * α * η * √lam0 / (2 * √2)) * ‖e_s‖) =
          ((1 / √2 - 2 / 18) * (κ * α * η * √lam0)) * ‖e_s‖ := by
      have hsqrt2 : √2 ≠ 0 := by positivity
      field_simp
      ring
    linarith
  have he_diff : e_s1 = e_s - Δu := by
    ext i
    simp [e_s1, e_s, Δu, residual_apply]
  have hquarter : (κ * α * η * √lam0 / 4) * ‖e_s‖ ≤
      ((1 / √2 - 2 / 18) * (κ * α * η * √lam0)) * ‖e_s‖ := by
    have hq := quarter_le_inv_sqrt_two_sub
    have hmul := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ κ * α * η * √lam0)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (norm_nonneg e_s)
    linarith
  change ‖e_s1‖ ^ 2 ≤ ‖e_s‖ ^ 2 - (κ * α * η * √lam0 / 4) * ‖e_s‖ + (n : ℝ) * M ^ 2 * α ^ 2 * η ^ 2
  rw [he_diff, norm_sub_sq_real]
  linarith

private lemma muon_step_linear_of_sq {κ α η lam0 M : ℝ} {n : ℕ} {ePrev eNext : ℝ}
    (hn : 0 < n) (hα : 0 < α) (hlam0 : 0 < lam0) (hκ : 0 < κ) (hM : 0 < M)
    (hη0 : 0 ≤ η) (hePrev_nonneg : 0 ≤ ePrev) (heNext_nonneg : 0 ≤ eNext)
    (hsq : eNext ^ 2 ≤ ePrev ^ 2 - (κ * α * η * √lam0 / 4) * ePrev +
      (n : ℝ) * M ^ 2 * α ^ 2 * η ^ 2)
    (hη_local : η ≤ κ * √lam0 * ePrev / (8 * M ^ 2 * (n : ℝ) * α)) :
    eNext ≤ ePrev - κ * α * η * √lam0 / 16 := by
  rcases eq_or_lt_of_le hη0 with rfl | hη_pos
  · simp only [mul_zero, zero_mul, zero_div, sub_zero, zero_pow two_ne_zero, add_zero] at hsq ⊢
    exact (pow_le_pow_iff_left₀ heNext_nonneg hePrev_nonneg two_ne_zero).mp hsq
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hePrev_pos : 0 < ePrev := by
      by_contra hle
      have he0 : ePrev = 0 := le_antisymm (not_lt.mp hle) hePrev_nonneg
      rw [he0, mul_zero, zero_div] at hη_local
      linarith
    have hquad : (n : ℝ) * M ^ 2 * α ^ 2 * η ^ 2 ≤ (κ * α * η * √lam0 / 8) * ePrev := by
      have hmul := mul_le_mul_of_nonneg_right hη_local
        (by positivity : 0 ≤ (n : ℝ) * M ^ 2 * α ^ 2 * η)
      have heq : (κ * √lam0 * ePrev / (8 * M ^ 2 * (n : ℝ) * α)) *
          ((n : ℝ) * M ^ 2 * α ^ 2 * η) = (κ * α * η * √lam0 / 8) * ePrev := by
        field_simp
      linarith
    set z : ℝ := κ * α * η * √lam0 / (8 * ePrev)
    have hz_pos : 0 < z := by positivity
    have hsq2 : eNext ^ 2 ≤ ePrev ^ 2 * (1 - z) := by
      have heq : ePrev ^ 2 - (κ * α * η * √lam0 / 8) * ePrev = ePrev ^ 2 * (1 - z) := by
        dsimp only [z]
        field_simp
      linarith
    have hz_le_one : z ≤ 1 := by
      have hprod_nonneg : 0 ≤ ePrev ^ 2 * (1 - z) := (sq_nonneg eNext).trans hsq2
      have h1z : 0 ≤ 1 - z := nonneg_of_mul_nonneg_right hprod_nonneg (sq_pos_of_pos hePrev_pos)
      linarith
    have hsqrt : eNext ≤ ePrev * √(1 - z) := by
      have h1 := Real.sqrt_le_sqrt hsq2
      rw [Real.sqrt_sq heNext_nonneg, Real.sqrt_mul (sq_nonneg ePrev),
        Real.sqrt_sq hePrev_nonneg] at h1
      exact h1
    have hlin : ePrev * √(1 - z) ≤ ePrev * (1 - z / 2) :=
      mul_le_mul_of_nonneg_left (sqrt_one_sub_le hz_le_one) hePrev_nonneg
    have heq_final : ePrev * (1 - z / 2) = ePrev - κ * α * η * √lam0 / 16 := by
      dsimp only [z]
      field_simp
      ring
    linarith

/-- Gradient-update alignment transfer along the Muon trajectory inside the stability ball `𝔹`:
if `W_0, ..., W_s ∈ 𝔹`, `‖e_s‖_2 > √(2ε)`, and `η ≤ (1 - μ) κ √(λ_0 ε) / (8 M² n α)`, then
`⟨G_{s+1}, O_{s+1}⟩_F ≥ (κ / 2) ‖G_{s+1}‖_F`. -/
theorem muon_momentum_alignment {K : ℕ} {p : Fin K → Polynomial ℝ}
    {a : Fin m → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin n)} {R₀ α δ lam0 κ M ε η μ : ℝ}
    {W₀ : Matrix (Fin d) (Fin m) ℝ} {s : ℕ}
    (hn : 0 < n) (ha : ∀ r : Fin m, |a r| = α) (hx : ∀ i : Fin n, ‖x i‖ = 1)
    (hα : 0 < α) (hδ : 0 < δ) (hlam0 : 0 < lam0)
    (hlam0_le : lam0 ≤ minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hκ : 0 < κ) (hM : 0 < M)
    (hΦ : ∀ z ∈ Set.Icc (0 : ℝ) 1, κ * z ≤ nsPolyPhi K p z ∧ nsPolyPhi K p z ≤ M)
    (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hη0 : 0 ≤ η)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 κ M ≤ (m : ℝ))
    (hE : goodEvent m n a x y R₀ α δ lam0 κ M W₀)
    (hBall : ∀ k ≤ s, muonTrajW K p m n a x y η μ W₀ k ∈ stabilityBall n R₀ α lam0 κ M W₀)
    (hres : √(2 * ε) <
      ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))‖)
    (hη : η ≤ (1 - μ) * (κ * √(lam0 * ε) / (8 * M ^ 2 * (n : ℝ) * α))) :
    (κ / 2) * frobNorm (gradMatrix m n a x y (muonTrajW K p m n a x y η μ W₀ s)) ≤
      frobInner (gradMatrix m n a x y (muonTrajW K p m n a x y η μ W₀ s))
        (nsMap K p (muonTrajW.muonTrajB K p m n a x y η μ W₀ (s + 1))) :=
  muon_momentum_alignment_aux hn ha hx hα hδ hlam0 hlam0_le hκ hM
    (kappa_le_M_of_nsBounds hΦ) hε hμ0 hμ1 hη0 hR₀ hm hE
    (fun r ↦
      let hns := nsMap_bounds_of_colVec_mem_span hκ.le hM.le hΦ x
        (muonTrajW.muonTrajB K p m n a x y η μ W₀ (r + 1))
        (colVec_muonTrajB_mem_span K p m n a x y η μ W₀ (r + 1))
      ⟨hns.1, hns.2.1⟩)
    hBall hres hη

/-- One-step squared residual decrease when consecutive iterates lie in `𝔹` and gradient-update
alignment holds. -/
theorem muon_step_squared_descent {K : ℕ} {p : Fin K → Polynomial ℝ}
    {a : Fin m → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin n)} {R₀ α δ lam0 κ M η μ : ℝ}
    {W₀ : Matrix (Fin d) (Fin m) ℝ} {s : ℕ}
    (hn : 0 < n) (ha : ∀ r : Fin m, |a r| = α) (hx : ∀ i : Fin n, ‖x i‖ = 1)
    (hα : 0 < α) (hδ : 0 < δ) (hlam0 : 0 < lam0)
    (hlam0_le : lam0 ≤ minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hκ : 0 < κ) (hM : 0 < M)
    (hΦ : ∀ z ∈ Set.Icc (0 : ℝ) 1, κ * z ≤ nsPolyPhi K p z ∧ nsPolyPhi K p z ≤ M)
    (hη0 : 0 ≤ η)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 κ M ≤ (m : ℝ))
    (hE : goodEvent m n a x y R₀ α δ lam0 κ M W₀)
    (hWs : muonTrajW K p m n a x y η μ W₀ s ∈ stabilityBall n R₀ α lam0 κ M W₀)
    (hWs1 : muonTrajW K p m n a x y η μ W₀ (s + 1) ∈ stabilityBall n R₀ α lam0 κ M W₀)
    (halign :
      (κ / 2) * frobNorm (gradMatrix m n a x y (muonTrajW K p m n a x y η μ W₀ s)) ≤
        frobInner (gradMatrix m n a x y (muonTrajW K p m n a x y η μ W₀ s))
          (nsMap K p (muonTrajW.muonTrajB K p m n a x y η μ W₀ (s + 1)))) :
    ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ (s + 1)))‖ ^ 2 ≤
      ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))‖ ^ 2 -
        (κ * α * η * √lam0 / 4) *
          ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))‖ +
        (n : ℝ) * M ^ 2 * α ^ 2 * η ^ 2 :=
  muon_step_descent_aux hn ha hx hα hδ hlam0 hlam0_le hκ hM
    (kappa_le_M_of_nsBounds hΦ) hη0 hR₀ hm hE
    (nsMap_bounds_of_colVec_mem_span hκ.le hM.le hΦ x
      (muonTrajW.muonTrajB K p m n a x y η μ W₀ (s + 1))
      (colVec_muonTrajB_mem_span K p m n a x y η μ W₀ (s + 1))).2.1
    hWs hWs1 halign

/-- One-step linear residual decrease under the local step-size condition
`η ≤ κ √(λ_0) ‖e_s‖_2 / (8 M² n α)`. -/
theorem muon_step_linear_descent {K : ℕ} {p : Fin K → Polynomial ℝ}
    {a : Fin m → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin n)} {R₀ α δ lam0 κ M η μ : ℝ}
    {W₀ : Matrix (Fin d) (Fin m) ℝ} {s : ℕ}
    (hn : 0 < n) (ha : ∀ r : Fin m, |a r| = α) (hx : ∀ i : Fin n, ‖x i‖ = 1)
    (hα : 0 < α) (hδ : 0 < δ) (hlam0 : 0 < lam0)
    (hlam0_le : lam0 ≤ minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hκ : 0 < κ) (hM : 0 < M)
    (hΦ : ∀ z ∈ Set.Icc (0 : ℝ) 1, κ * z ≤ nsPolyPhi K p z ∧ nsPolyPhi K p z ≤ M)
    (hη0 : 0 ≤ η)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 κ M ≤ (m : ℝ))
    (hE : goodEvent m n a x y R₀ α δ lam0 κ M W₀)
    (hWs : muonTrajW K p m n a x y η μ W₀ s ∈ stabilityBall n R₀ α lam0 κ M W₀)
    (hWs1 : muonTrajW K p m n a x y η μ W₀ (s + 1) ∈ stabilityBall n R₀ α lam0 κ M W₀)
    (halign :
      (κ / 2) * frobNorm (gradMatrix m n a x y (muonTrajW K p m n a x y η μ W₀ s)) ≤
        frobInner (gradMatrix m n a x y (muonTrajW K p m n a x y η μ W₀ s))
          (nsMap K p (muonTrajW.muonTrajB K p m n a x y η μ W₀ (s + 1))))
    (hη_local :
      η ≤ κ * √lam0 * ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))‖ /
        (8 * M ^ 2 * (n : ℝ) * α)) :
    ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ (s + 1)))‖ ≤
      ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))‖ -
        κ * α * η * √lam0 / 16 :=
  muon_step_linear_of_sq hn hα hlam0 hκ hM hη0 (norm_nonneg _) (norm_nonneg _)
    (muon_step_squared_descent hn ha hx hα hδ hlam0 hlam0_le hκ hM hΦ hη0 hR₀ hm hE hWs hWs1
      halign)
    hη_local

/-- Combined one-step squared and linear residual decrease estimates for full-batch Muon. -/
theorem muon_step_descent {K : ℕ} {p : Fin K → Polynomial ℝ}
    {a : Fin m → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin n)} {R₀ α δ lam0 κ M η μ : ℝ}
    {W₀ : Matrix (Fin d) (Fin m) ℝ} {s : ℕ}
    (hn : 0 < n) (ha : ∀ r : Fin m, |a r| = α) (hx : ∀ i : Fin n, ‖x i‖ = 1)
    (hα : 0 < α) (hδ : 0 < δ) (hlam0 : 0 < lam0)
    (hlam0_le : lam0 ≤ minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hκ : 0 < κ) (hM : 0 < M)
    (hΦ : ∀ z ∈ Set.Icc (0 : ℝ) 1, κ * z ≤ nsPolyPhi K p z ∧ nsPolyPhi K p z ≤ M)
    (hη0 : 0 ≤ η)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 κ M ≤ (m : ℝ))
    (hE : goodEvent m n a x y R₀ α δ lam0 κ M W₀)
    (hWs : muonTrajW K p m n a x y η μ W₀ s ∈ stabilityBall n R₀ α lam0 κ M W₀)
    (hWs1 : muonTrajW K p m n a x y η μ W₀ (s + 1) ∈ stabilityBall n R₀ α lam0 κ M W₀)
    (halign :
      (κ / 2) * frobNorm (gradMatrix m n a x y (muonTrajW K p m n a x y η μ W₀ s)) ≤
        frobInner (gradMatrix m n a x y (muonTrajW K p m n a x y η μ W₀ s))
          (nsMap K p (muonTrajW.muonTrajB K p m n a x y η μ W₀ (s + 1)))) :
    (‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ (s + 1)))‖ ^ 2 ≤
      ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))‖ ^ 2 -
        (κ * α * η * √lam0 / 4) *
          ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))‖ +
        (n : ℝ) * M ^ 2 * α ^ 2 * η ^ 2) ∧
    (η ≤ κ * √lam0 * ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))‖ /
        (8 * M ^ 2 * (n : ℝ) * α) →
      ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ (s + 1)))‖ ≤
        ‖residual y (netOutput m n a x (muonTrajW K p m n a x y η μ W₀ s))‖ -
          κ * α * η * √lam0 / 16) :=
  ⟨muon_step_squared_descent hn ha hx hα hδ hlam0 hlam0_le hκ hM hΦ hη0 hR₀ hm hE hWs hWs1
    halign,
    muon_step_linear_descent hn ha hx hα hδ hlam0 hlam0_le hκ hM hΦ hη0 hR₀ hm hE hWs hWs1
      halign⟩

end MomentumAndDescent

end Papers.arxiv_2610_03306
