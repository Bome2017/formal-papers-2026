module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, Kenji
   Kashima, "Unbalanced Optimal Transport and Density Control for Discrete-Time Linear Systems",
   arXiv:2605.06391, https://arxiv.org/abs/2605.06391. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, and
Kenji Kashima, "Unbalanced Optimal Transport and Density Control for Discrete-Time Linear
Systems", arXiv:2605.06391, https://arxiv.org/abs/2605.06391. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2605_06391/README.md.
-/
public import Papers.arxiv_2605_06391.UDCGaussian
public import Papers.arxiv_2605_06391.UOTSeparation
public import PaperLib.Optimization.Control.CovarianceSteering.BuresConvexity
public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures

/-!
# Finite-Dimensional Separation, SDP Reparametrization, and Global Optimality for UDC

This module formalizes the finite-dimensional Gaussian–affine UDC formulation, the covariance
steering semidefinite programming (SDP) reparametrization, the convexity of the SDP subproblem, the
two-stage global optimality theorem for unbalanced density control (UDC), and balanced-reference
mass bounds of Haruto Nakashima, Siddhartha Ganguly, and Kenji Kashima, *Unbalanced Optimal
Transport and Density Control for Discrete-Time Linear Systems* (`arXiv:2605.06391`, Sections 5.2
and 6).

## Main declarations

* `Papers.arxiv_2605_06391.udcMeanPenalty`,
  `Papers.arxiv_2605_06391.udcCovPenalty`,
  `Papers.arxiv_2605_06391.udcFeedbackSubproblemObj`,
  `Papers.arxiv_2605_06391.udcSdpSubproblemObj`,
  `Papers.arxiv_2605_06391.udcFiniteDimObj`.
* `Papers.arxiv_2605_06391.IsUdcFeedbackTrajectory`,
  `Papers.arxiv_2605_06391.IsUdcSdpTrajectory`,
  `Papers.arxiv_2605_06391.udcStateTrajectory_gaussianAffine_of_isUdcFeedbackTrajectory`,
  `Papers.arxiv_2605_06391.toReal_udcObjective_gaussianAffine_eq`,
  `Papers.arxiv_2605_06391.udcObjective_gaussianAffine_eq`.
* `Papers.arxiv_2605_06391.exists_isUdcFeedbackTrajectory_iff_isUdcSdpTrajectory`,
  `Papers.arxiv_2605_06391.convex_udcSdpFeasibleSet`,
  `Papers.arxiv_2605_06391.convexOn_udcSdpSubproblemObj`,
  `Papers.arxiv_2605_06391.udcObjective_udcSdpSolution_le`.
* `Papers.arxiv_2605_06391.uotSubproblemObjective_add_half_gamma_logDet_nonneg`,
  `Papers.arxiv_2605_06391.balanced_uotOptimalMass_le`,
  `Papers.arxiv_2605_06391.identical_references_uotOptimalMass_eq`.

## Source correspondence

* Section 5.2
  in `arXiv:2605.06391`: `udcMeanPenalty`, `udcCovPenalty`, `udcFeedbackSubproblemObj`,
  `udcSdpSubproblemObj`, `udcFiniteDimObj`, `IsUdcFeedbackTrajectory`, `IsUdcSdpTrajectory`,
  `toReal_udcObjective_gaussianAffine_eq`, `udcObjective_gaussianAffine_eq`,
  `exists_isUdcFeedbackTrajectory_iff_isUdcSdpTrajectory`, `convex_udcSdpFeasibleSet`,
  `convexOn_udcSdpSubproblemObj`, `udcObjective_udcSdpSolution_le`.
* Section 6 in `arXiv:2605.06391`:
  `uotSubproblemObjective_add_half_gamma_logDet_nonneg`, `balanced_uotOptimalMass_le`,
  `identical_references_uotOptimalMass_eq`.

## Formalization Notes

* **Duplicated $\gamma$ factor on $\psi(c)$ in `\label{eq:udc_reduced}`**: Because
  `uotMassPenalty` ($\psi(c)$ in `\label{eq:def-of-psi}`) already incorporates the factor $\gamma$,
  the exact evaluation `toReal_udcObjective_gaussianAffine_eq` of `udcObjective` on Gaussian–affine
  policies has additive term `+ uotMassPenalty d γ cα cβ Sα Sβ c` rather than `+ γ * ψ(c)`.
* **Schur-complement LMI in `\label{eq:sdp_subproblem}`**: `IsUdcSdpTrajectory` enforces the stage
  block LMI $\begin{bmatrix} Y_k & S_k \\ S_k^\top & \Sigma_k \end{bmatrix} \succeq O$ at every
  stage $k < N$, matching the covariance steering reparametrization in Section 5.2.
-/

public section

namespace Papers.arxiv_2605_06391

open MeasureTheory ProbabilityTheory InformationTheory Matrix Ring Set PaperLib
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

/-! ### 1. Finite-dimensional UDC objective components and trajectory feasibility -/

section FiniteDimUdcDefinitions

variable {d m : ℕ}

/-- Endpoint mean quadratic penalty $M(m_0, m_N)$ in the finite-dimensional UDC formulation. -/
noncomputable def udcMeanPenalty (mα mβ : EuclideanSpace ℝ (Fin d))
    (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (m₀ mN : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪m₀ - mα, Sα⁻¹.toEuclideanLin (m₀ - mα)⟫ +
    (1 / 2 : ℝ) * ⟪mN - mβ, Sβ⁻¹.toEuclideanLin (mN - mβ)⟫

theorem udcMeanPenalty_def (mα mβ : EuclideanSpace ℝ (Fin d))
    (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (m₀ mN : EuclideanSpace ℝ (Fin d)) :
    udcMeanPenalty mα mβ Sα Sβ m₀ mN =
      (1 / 2 : ℝ) * ⟪m₀ - mα, Sα⁻¹.toEuclideanLin (m₀ - mα)⟫ +
        (1 / 2 : ℝ) * ⟪mN - mβ, Sβ⁻¹.toEuclideanLin (mN - mβ)⟫ := (rfl)

/-- Endpoint covariance regularizer $S(\Sigma_0, \Sigma_N)$ in the finite-dimensional UDC
formulation. -/
noncomputable def udcCovPenalty (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (S₀ SN : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((Sα⁻¹ * S₀).trace + (Sβ⁻¹ * SN).trace - Real.log S₀.det - Real.log SN.det)

theorem udcCovPenalty_def (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (S₀ SN : Matrix (Fin d) (Fin d) ℝ) :
    udcCovPenalty Sα Sβ S₀ SN =
      (1 / 2 : ℝ) *
        ((Sα⁻¹ * S₀).trace + (Sβ⁻¹ * SN).trace - Real.log S₀.det - Real.log SN.det) := (rfl)

/-- Decomposition of `udcCovPenalty` into `Matrix.klCovReg` terms. -/
theorem udcCovPenalty_eq_klCovReg (Sα Sβ S₀ SN : Matrix (Fin d) (Fin d) ℝ) :
    udcCovPenalty Sα Sβ S₀ SN =
      (1 / 2 : ℝ) * Matrix.klCovReg Sα⁻¹ S₀ + (1 / 2 : ℝ) * Matrix.klCovReg Sβ⁻¹ SN := by
  rw [udcCovPenalty_def, Matrix.klCovReg_def, Matrix.klCovReg_def]
  ring

/-- Feedback-parametrized UDC subproblem objective. -/
noncomputable def udcFeedbackSubproblemObj (γ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (mu : ℕ → EuclideanSpace ℝ (Fin d)) (Sig : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (K : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (Cu : ℕ → Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (∑ k : Fin N, Matrix.covSteeringFeedbackCost (v k) (K k) (Sig k) (Cu k)) +
    γ * udcMeanPenalty mα mβ Sα Sβ (mu 0) (mu N) +
    γ * udcCovPenalty Sα Sβ (Sig 0) (Sig N)

theorem udcFeedbackSubproblemObj_def (γ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (mu : ℕ → EuclideanSpace ℝ (Fin d)) (Sig : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (K : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (Cu : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    udcFeedbackSubproblemObj γ mα mβ Sα Sβ N mu Sig v K Cu =
      (∑ k : Fin N, Matrix.covSteeringFeedbackCost (v k) (K k) (Sig k) (Cu k)) +
        γ * udcMeanPenalty mα mβ Sα Sβ (mu 0) (mu N) +
        γ * udcCovPenalty Sα Sβ (Sig 0) (Sig N) := (rfl)

/-- SDP-reparametrized UDC subproblem objective. -/
noncomputable def udcSdpSubproblemObj (γ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (mu : ℕ → EuclideanSpace ℝ (Fin d)) (Sig : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (Y : ℕ → Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (∑ k : Fin N, Matrix.covSteeringSdpStageCost (v k) (Y k)) +
    γ * udcMeanPenalty mα mβ Sα Sβ (mu 0) (mu N) +
    γ * udcCovPenalty Sα Sβ (Sig 0) (Sig N)

theorem udcSdpSubproblemObj_def (γ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (mu : ℕ → EuclideanSpace ℝ (Fin d)) (Sig : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (Y : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    udcSdpSubproblemObj γ mα mβ Sα Sβ N mu Sig v Y =
      (∑ k : Fin N, Matrix.covSteeringSdpStageCost (v k) (Y k)) +
        γ * udcMeanPenalty mα mβ Sα Sβ (mu 0) (mu N) +
        γ * udcCovPenalty Sα Sβ (Sig 0) (Sig N) := (rfl)

/-- Full finite-dimensional Gaussian–affine UDC objective
`c * udcFeedbackSubproblemObj ... + uotMassPenalty d γ cα cβ Sα Sβ c`. -/
noncomputable def udcFiniteDimObj (γ cα cβ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (c : ℝ) (mu : ℕ → EuclideanSpace ℝ (Fin d)) (Sig : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (K : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (Cu : ℕ → Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  c * udcFeedbackSubproblemObj γ mα mβ Sα Sβ N mu Sig v K Cu +
    uotMassPenalty d γ cα cβ Sα Sβ c

theorem udcFiniteDimObj_def (γ cα cβ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (N : ℕ)
    (c : ℝ) (mu : ℕ → EuclideanSpace ℝ (Fin d)) (Sig : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (K : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (Cu : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    udcFiniteDimObj γ cα cβ mα mβ Sα Sβ N c mu Sig v K Cu =
      c * udcFeedbackSubproblemObj γ mα mβ Sα Sβ N mu Sig v K Cu +
        uotMassPenalty d γ cα cβ Sα Sβ c := (rfl)

/-- Feasibility predicate for a Gaussian–affine feedback moment trajectory `(m, Σ, v, K, Cu)` on
horizon `N`. -/
def IsUdcFeedbackTrajectory (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (N : ℕ) (mu : ℕ → EuclideanSpace ℝ (Fin d)) (Sig : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (K : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (Cu : ℕ → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ k < N, mu (k + 1) = A.toEuclideanLin (mu k) + B.toEuclideanLin (v k)) ∧
    (∀ k < N, Sig (k + 1) = Matrix.covSteeringStep A B (K k) (Sig k) (Cu k)) ∧
    (∀ k < N, (Sig k).PosSemidef) ∧
    (∀ k < N, (Cu k).PosSemidef)

theorem isUdcFeedbackTrajectory_def (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (N : ℕ) (mu : ℕ → EuclideanSpace ℝ (Fin d)) (Sig : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (K : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (Cu : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    IsUdcFeedbackTrajectory A B N mu Sig v K Cu =
      ((∀ k < N, mu (k + 1) = A.toEuclideanLin (mu k) + B.toEuclideanLin (v k)) ∧
        (∀ k < N, Sig (k + 1) = Matrix.covSteeringStep A B (K k) (Sig k) (Cu k)) ∧
        (∀ k < N, (Sig k).PosSemidef) ∧
        (∀ k < N, (Cu k).PosSemidef)) := (rfl)

/-- Feasibility predicate for an LMI-constrained SDP trajectory `(m, Σ, v, S, Y)` on horizon `N`. -/
def IsUdcSdpTrajectory (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (N : ℕ) (mu : ℕ → EuclideanSpace ℝ (Fin d)) (Sig : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (S : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (Y : ℕ → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ k < N, mu (k + 1) = A.toEuclideanLin (mu k) + B.toEuclideanLin (v k)) ∧
    (∀ k < N, Sig (k + 1) = Matrix.covSteeringAffineStep A B (Sig k) (S k) (Y k)) ∧
    (∀ k < N, (Matrix.fromBlocks (Y k) (S k) (S k)ᵀ (Sig k)).PosSemidef)

theorem isUdcSdpTrajectory_def (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (N : ℕ) (mu : ℕ → EuclideanSpace ℝ (Fin d)) (Sig : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (S : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (Y : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    IsUdcSdpTrajectory A B N mu Sig v S Y =
      ((∀ k < N, mu (k + 1) = A.toEuclideanLin (mu k) + B.toEuclideanLin (v k)) ∧
        (∀ k < N, Sig (k + 1) = Matrix.covSteeringAffineStep A B (Sig k) (S k) (Y k)) ∧
        (∀ k < N, (Matrix.fromBlocks (Y k) (S k) (S k)ᵀ (Sig k)).PosSemidef)) := (rfl)

end FiniteDimUdcDefinitions

/-! ### 2. Exact evaluation of `udcObjective` on Gaussian–affine trajectories -/

section GaussianAffineEvaluation

variable {d m : ℕ}

private lemma inner_toEuclideanLin_sub_comm_udc (W : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪y - x, W.toEuclideanLin (y - x)⟫ = ⟪x - y, W.toEuclideanLin (x - y)⟫ := by
  have hsub : y - x = -(x - y) := (neg_sub x y).symm
  rw [hsub, map_neg, inner_neg_neg]

/-- Along any feasible Gaussian–affine feedback trajectory `(m, Σ, v, K, Cu)`, the propagated state
measure at every time `k ≤ N` equals `scaledGaussian c (m k) (Σ k)`. -/
theorem udcStateTrajectory_gaussianAffine_of_isUdcFeedbackTrajectory
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    {N : ℕ} (c : ℝ) {mu : ℕ → EuclideanSpace ℝ (Fin d)} {Sig : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {v : ℕ → EuclideanSpace ℝ (Fin m)} {K : ℕ → Matrix (Fin m) (Fin d) ℝ}
    {Cu : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (htraj : IsUdcFeedbackTrajectory A B N mu Sig v K Cu) :
    ∀ k ≤ N,
      udcStateTrajectory A B (scaledGaussian c (mu 0) (Sig 0))
        (fun j ↦ gaussianAffineKernel (mu j) (v j) (K j) (Cu j)) k =
      scaledGaussian c (mu k) (Sig k) := by
  intro k hk
  induction k with
  | zero => rw [udcStateTrajectory_zero]
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    rw [udcStateTrajectory_succ, ih (Nat.le_of_succ_le hk),
      map_linearSystemStep_compProd_scaledGaussian_gaussianAffineKernel A B c (mu k) (v k) (K k)
        (htraj.2.2.1 k hkN) (htraj.2.2.2 k hkN),
      ← htraj.1 k hkN, ← htraj.2.1 k hkN]

/-- Exact real-valued evaluation of `udcObjective` at any feasible Gaussian–affine feedback
trajectory with positive mass `c > 0` and positive-definite endpoint covariances `Σ 0, Σ N`. -/
theorem toReal_udcObjective_gaussianAffine_eq
    {γ c cα cβ : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hcα : 0 < cα) (hcβ : 0 < cβ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    {N : ℕ} {mu : ℕ → EuclideanSpace ℝ (Fin d)} {Sig : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {v : ℕ → EuclideanSpace ℝ (Fin m)} {K : ℕ → Matrix (Fin m) (Fin d) ℝ}
    {Cu : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (htraj : IsUdcFeedbackTrajectory A B N mu Sig v K Cu)
    (hS₀ : (Sig 0).PosDef) (hSN : (Sig N).PosDef) :
    (udcObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) A B N
      (scaledGaussian c (mu 0) (Sig 0))
      (fun k ↦ gaussianAffineKernel (mu k) (v k) (K k) (Cu k))).toReal =
      udcFiniteDimObj γ cα cβ mα mβ Sα Sβ N c mu Sig v K Cu := by
  let π₀ := scaledGaussian c (mu 0) (Sig 0)
  let U := fun k ↦ gaussianAffineKernel (mu k) (v k) (K k) (Cu k)
  let α := scaledGaussian cα mα Sα
  let β := scaledGaussian cβ mβ Sβ
  have hst := udcStateTrajectory_gaussianAffine_of_isUdcFeedbackTrajectory A B c htraj
  have hstage_each : ∀ k : Fin N,
      (∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(udcStateTrajectory A B π₀ U k ⊗ₘ U k)) =
        ENNReal.ofReal (c * Matrix.covSteeringFeedbackCost (v k) (K k) (Sig k) (Cu k)) := by
    intro k
    rw [hst k k.isLt.le]
    exact lintegral_snd_norm_sq_compProd_scaledGaussian_gaussianAffineKernel hc.le (mu k) (v k)
      (K k) (htraj.2.2.1 k k.isLt) (htraj.2.2.2 k k.isLt)
  have hstage_sum :
      (∑ k : Fin N, ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(udcStateTrajectory A B π₀ U k ⊗ₘ U k)) =
        ENNReal.ofReal
          (∑ k : Fin N, c * Matrix.covSteeringFeedbackCost (v k) (K k) (Sig k) (Cu k)) := by
    simp_rw [hstage_each]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    intro k _
    exact mul_nonneg hc.le (Matrix.covSteeringFeedbackCost_nonneg (v k) (K k)
      (htraj.2.2.1 k k.isLt) (htraj.2.2.2 k k.isLt))
  have hkl0_ne : klDiv π₀ α ≠ ∞ := klDiv_scaledGaussian_ne_top hc hcα (mu 0) mα hS₀ hSα
  have hklN_ne : klDiv (udcStateTrajectory A B π₀ U N) β ≠ ∞ := by
    rw [hst N le_rfl]
    exact klDiv_scaledGaussian_ne_top hc hcβ (mu N) mβ hSN hSβ
  have ht1 : (∑ k : Fin N, ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2)
      ∂(udcStateTrajectory A B π₀ U k ⊗ₘ U k)) ≠ ∞ := by
    rw [hstage_sum]; exact ENNReal.ofReal_ne_top
  have ht2 : ENNReal.ofReal γ * klDiv π₀ α ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl0_ne
  have ht3 : ENNReal.ofReal γ * klDiv (udcStateTrajectory A B π₀ U N) β ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hklN_ne
  have hsum_nn :
      0 ≤ ∑ k : Fin N, c * Matrix.covSteeringFeedbackCost (v k) (K k) (Sig k) (Cu k) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    exact mul_nonneg hc.le (Matrix.covSteeringFeedbackCost_nonneg (v k) (K k)
      (htraj.2.2.1 k k.isLt) (htraj.2.2.2 k k.isLt))
  rw [udcObjective_def, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ht1, ht2⟩) ht3,
    ENNReal.toReal_add ht1 ht2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hγ.le, hstage_sum, ENNReal.toReal_ofReal hsum_nn,
    hst N le_rfl,
    toReal_klDiv_scaledGaussian hc hcα (mu 0) mα hS₀ hSα,
    toReal_klDiv_scaledGaussian hc hcβ (mu N) mβ hSN hSβ,
    ← Finset.mul_sum, udcFiniteDimObj_def, udcFeedbackSubproblemObj_def,
    udcMeanPenalty_def, udcCovPenalty_def, uotMassPenalty_def,
    Fintype.card_fin,
    Real.log_div hSα.det_pos.ne' hS₀.det_pos.ne',
    Real.log_div hSβ.det_pos.ne' hSN.det_pos.ne',
    inner_toEuclideanLin_sub_comm_udc Sα⁻¹ (mu 0) mα,
    inner_toEuclideanLin_sub_comm_udc Sβ⁻¹ (mu N) mβ]
  ring

/-- Extended-nonnegative evaluation of `udcObjective` at any feasible Gaussian–affine feedback
trajectory with positive mass `c > 0` and positive-definite endpoint covariances `Σ 0, Σ N`. -/
theorem udcObjective_gaussianAffine_eq
    {γ c cα cβ : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hcα : 0 < cα) (hcβ : 0 < cβ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    {N : ℕ} {mu : ℕ → EuclideanSpace ℝ (Fin d)} {Sig : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {v : ℕ → EuclideanSpace ℝ (Fin m)} {K : ℕ → Matrix (Fin m) (Fin d) ℝ}
    {Cu : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (htraj : IsUdcFeedbackTrajectory A B N mu Sig v K Cu)
    (hS₀ : (Sig 0).PosDef) (hSN : (Sig N).PosDef) :
    udcObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) A B N
        (scaledGaussian c (mu 0) (Sig 0))
        (fun k ↦ gaussianAffineKernel (mu k) (v k) (K k) (Cu k)) =
      ENNReal.ofReal (udcFiniteDimObj γ cα cβ mα mβ Sα Sβ N c mu Sig v K Cu) := by
  let π₀ := scaledGaussian c (mu 0) (Sig 0)
  let U := fun k ↦ gaussianAffineKernel (mu k) (v k) (K k) (Cu k)
  let α := scaledGaussian cα mα Sα
  let β := scaledGaussian cβ mβ Sβ
  have hst := udcStateTrajectory_gaussianAffine_of_isUdcFeedbackTrajectory A B c htraj
  have ht1 : (∑ k : Fin N, ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2)
      ∂(udcStateTrajectory A B π₀ U k ⊗ₘ U k)) ≠ ∞ := by
    refine ENNReal.sum_ne_top.mpr fun k _ ↦ ?_
    rw [hst k k.isLt.le, lintegral_snd_norm_sq_compProd_scaledGaussian_gaussianAffineKernel
      hc.le (mu k) (v k) (K k) (htraj.2.2.1 k k.isLt) (htraj.2.2.2 k k.isLt)]
    exact ENNReal.ofReal_ne_top
  have ht2 : ENNReal.ofReal γ * klDiv π₀ α ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (klDiv_scaledGaussian_ne_top hc hcα (mu 0) mα hS₀ hSα)
  have ht3 : ENNReal.ofReal γ * klDiv (udcStateTrajectory A B π₀ U N) β ≠ ∞ := by
    rw [hst N le_rfl]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (klDiv_scaledGaussian_ne_top hc hcβ (mu N) mβ hSN hSβ)
  have hne : udcObjective γ α β A B N π₀ U ≠ ∞ := by
    rw [udcObjective_def]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ht1, ht2⟩, ht3⟩
  rw [← toReal_udcObjective_gaussianAffine_eq hγ hc hcα hcβ mα mβ hSα hSβ A B htraj hS₀ hSN,
    ENNReal.ofReal_toReal hne]

end GaussianAffineEvaluation

/-! ### 3. Exact SDP LMI equivalence and convexity of the UDC subproblem -/

section SdpEquivalenceAndConvexity

variable {d m : ℕ}

/-- Forward lifting of a feasible feedback trajectory `(m, Σ, v, K, Cu)` to an LMI-feasible SDP
trajectory `(m, Σ, v, S, Y)` via `S k = K k * Σ k` and `Y k = K k * Σ k * (K k)ᵀ + Cu k`. -/
theorem isUdcFeedbackTrajectory_to_sdp
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {N : ℕ} {mu : ℕ → EuclideanSpace ℝ (Fin d)} {Sig : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {v : ℕ → EuclideanSpace ℝ (Fin m)} {K : ℕ → Matrix (Fin m) (Fin d) ℝ}
    {Cu : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (htraj : IsUdcFeedbackTrajectory A B N mu Sig v K Cu) :
    let S := fun k ↦ K k * Sig k
    let Y := fun k ↦ K k * Sig k * (K k)ᵀ + Cu k
    IsUdcSdpTrajectory A B N mu Sig v S Y := by
  refine ⟨htraj.1, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · exact (htraj.2.1 k hk).trans
      (Matrix.covSteeringAffineStep_mul_eq A B (K k) (htraj.2.2.1 k hk) (Cu k)).symm
  · exact Matrix.posSemidef_fromBlocks_covSteering (K k) (htraj.2.2.1 k hk) (htraj.2.2.2 k hk)

/-- Backward generalized Schur-complement recovery of a feasible feedback trajectory
`(m, Σ, v, K, Cu)` from an LMI-feasible SDP trajectory `(m, Σ, v, S, Y)` via
`K k = Matrix.covSteeringGainOfLMI (S k) (Σ k)` and
`Cu k = Matrix.covSteeringNoiseOfLMI (Y k) (S k) (Σ k)`. -/
theorem isUdcSdpTrajectory_to_feedback
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {N : ℕ} {mu : ℕ → EuclideanSpace ℝ (Fin d)} {Sig : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {v : ℕ → EuclideanSpace ℝ (Fin m)} {S : ℕ → Matrix (Fin m) (Fin d) ℝ}
    {Y : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hsdp : IsUdcSdpTrajectory A B N mu Sig v S Y) :
    let K := fun k ↦ Matrix.covSteeringGainOfLMI (S k) (Sig k)
    let Cu := fun k ↦ Matrix.covSteeringNoiseOfLMI (Y k) (S k) (Sig k)
    IsUdcFeedbackTrajectory A B N mu Sig v K Cu := by
  refine ⟨hsdp.1, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · exact (hsdp.2.1 k hk).trans
      (Matrix.covSteeringStep_of_posSemidef_fromBlocks A B (hsdp.2.2 k hk)).symm
  · exact Matrix.posSemidef_botRight_of_fromBlocks (hsdp.2.2 k hk)
  · exact Matrix.posSemidef_covSteeringNoiseOfLMI (hsdp.2.2 k hk)

/-- Exact equivalence between the feedback subproblem and the
LMI-constrained SDP subproblem. -/
theorem exists_isUdcFeedbackTrajectory_iff_isUdcSdpTrajectory
    (γ : ℝ) (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) (N : ℕ)
    (mu : ℕ → EuclideanSpace ℝ (Fin d)) (Sig : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (objVal : ℝ) :
    (∃ (K : ℕ → Matrix (Fin m) (Fin d) ℝ) (Cu : ℕ → Matrix (Fin m) (Fin m) ℝ),
        IsUdcFeedbackTrajectory A B N mu Sig v K Cu ∧
          udcFeedbackSubproblemObj γ mα mβ Sα Sβ N mu Sig v K Cu = objVal) ↔
      (∃ (S : ℕ → Matrix (Fin m) (Fin d) ℝ) (Y : ℕ → Matrix (Fin m) (Fin m) ℝ),
        IsUdcSdpTrajectory A B N mu Sig v S Y ∧
          udcSdpSubproblemObj γ mα mβ Sα Sβ N mu Sig v Y = objVal) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨K, Cu, htraj, hobj⟩
    refine ⟨fun k ↦ K k * Sig k, fun k ↦ K k * Sig k * (K k)ᵀ + Cu k,
      isUdcFeedbackTrajectory_to_sdp htraj, ?_⟩
    rw [← hobj, udcSdpSubproblemObj_def, udcFeedbackSubproblemObj_def]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Matrix.covSteeringSdpStageCost_eq_feedbackCost (v k) (K k) (Sig k) (Cu k)
  · rintro ⟨S, Y, hsdp, hobj⟩
    refine ⟨fun k ↦ Matrix.covSteeringGainOfLMI (S k) (Sig k),
      fun k ↦ Matrix.covSteeringNoiseOfLMI (Y k) (S k) (Sig k),
      isUdcSdpTrajectory_to_feedback hsdp, ?_⟩
    rw [← hobj, udcFeedbackSubproblemObj_def, udcSdpSubproblemObj_def]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Matrix.covSteeringFeedbackCost_of_posSemidef_fromBlocks (v k) (hsdp.2.2 k k.isLt)

/-- Convexity of the SDP subproblem feasible set of trajectories `(m, Σ, v, S, Y)` with
positive-definite initial and terminal covariances `Σ 0, Σ N`. -/
theorem convex_udcSdpFeasibleSet
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) (N : ℕ) :
    Convex ℝ
      {q : (ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → Matrix (Fin d) (Fin d) ℝ) ×
          (ℕ → EuclideanSpace ℝ (Fin m)) × (ℕ → Matrix (Fin m) (Fin d) ℝ) ×
          (ℕ → Matrix (Fin m) (Fin m) ℝ) |
        IsUdcSdpTrajectory A B N q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧
          (q.2.1 0).PosDef ∧ (q.2.1 N).PosDef} := by
  rw [convex_iff_forall_pos]
  rintro ⟨mu₁, Sig₁, v₁, S₁, Y₁⟩ ⟨htraj₁, hS₁₀, hS₁N⟩ ⟨mu₂, Sig₂, v₂, S₂, Y₂⟩
    ⟨htraj₂, hS₂₀, hS₂N⟩ a b ha hb _
  dsimp only at htraj₁ htraj₂ hS₁₀ hS₁N hS₂₀ hS₂N
  refine ⟨⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩,
    (hS₁₀.smul ha).add (hS₂₀.smul hb), (hS₁N.smul ha).add (hS₂N.smul hb)⟩
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, map_add, map_smul, htraj₁.1 k hk, htraj₂.1 k hk]
    module
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, Matrix.covSteeringAffineStep_add, Matrix.covSteeringAffineStep_smul,
      htraj₁.2.1 k hk, htraj₂.2.1 k hk]
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply]
    have hmem₁ : (Y₁ k, S₁ k, Sig₁ k) ∈
        {p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
          (Matrix.fromBlocks p.1 p.2.1 p.2.1ᵀ p.2.2).PosSemidef} := htraj₁.2.2 k hk
    have hmem₂ : (Y₂ k, S₂ k, Sig₂ k) ∈
        {p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
          (Matrix.fromBlocks p.1 p.2.1 p.2.1ᵀ p.2.2).PosSemidef} := htraj₂.2.2 k hk
    exact Matrix.convex_setOf_fromBlocks_posSemidef hmem₁ hmem₂ ha.le hb.le (by linarith)

private lemma quad_inv_convex_le_udc {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (m₀ x y : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ⟪(a • x + b • y) - m₀, S⁻¹.toEuclideanLin ((a • x + b • y) - m₀)⟫ ≤
      a * ⟪x - m₀, S⁻¹.toEuclideanLin (x - m₀)⟫ + b * ⟪y - m₀, S⁻¹.toEuclideanLin (y - m₀)⟫ := by
  let u := x - m₀
  let v := y - m₀
  have hcomb : (a • x + b • y) - m₀ = a • u + b • v := by
    calc (a • x + b • y) - m₀ = (a • x + b • y) - (a + b) • m₀ := by rw [hab, one_smul]
      _ = a • (x - m₀) + b • (y - m₀) := by module
  have hsymm : ⟪v, S⁻¹.toEuclideanLin u⟫ = ⟪u, S⁻¹.toEuclideanLin v⟫ := by
    have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.inv.isHermitian
    exact (real_inner_comm _ _).symm.trans (hs u v)
  have hdiff_nn : 0 ≤ a * b * ⟪u - v, S⁻¹.toEuclideanLin (u - v)⟫ := by
    refine mul_nonneg (mul_nonneg ha hb) ?_
    have hq := hS.inv.posSemidef.dotProduct_mulVec_nonneg (u - v).ofLp
    simpa only [star_trivial, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hq
  rw [hcomb]
  change ⟪a • u + b • v, S⁻¹.toEuclideanLin (a • u + b • v)⟫ ≤
    a * ⟪u, S⁻¹.toEuclideanLin u⟫ + b * ⟪v, S⁻¹.toEuclideanLin v⟫
  simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_sub_left, inner_sub_right, conj_trivial, hsymm] at hdiff_nn ⊢
  have hid :
      a * ⟪u, S⁻¹.toEuclideanLin u⟫ + b * ⟪v, S⁻¹.toEuclideanLin v⟫ -
        (a * (a * ⟪u, S⁻¹.toEuclideanLin u⟫ + b * ⟪u, S⁻¹.toEuclideanLin v⟫) +
          b * (a * ⟪u, S⁻¹.toEuclideanLin v⟫ + b * ⟪v, S⁻¹.toEuclideanLin v⟫)) =
      (a + b) * (a * ⟪u, S⁻¹.toEuclideanLin u⟫ + b * ⟪v, S⁻¹.toEuclideanLin v⟫) -
        (a * (a * ⟪u, S⁻¹.toEuclideanLin u⟫ + b * ⟪u, S⁻¹.toEuclideanLin v⟫) +
          b * (a * ⟪u, S⁻¹.toEuclideanLin v⟫ + b * ⟪v, S⁻¹.toEuclideanLin v⟫)) := by
    rw [hab, one_mul]
  linarith

/-- Joint convexity of the SDP subproblem objective `udcSdpSubproblemObj` on the feasible
trajectory set whenever `0 < γ` and `Sα, Sβ` are
positive definite. -/
theorem convexOn_udcSdpSubproblemObj {γ : ℝ} (hγ : 0 < γ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) (N : ℕ) :
    ConvexOn ℝ
      {q : (ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → Matrix (Fin d) (Fin d) ℝ) ×
          (ℕ → EuclideanSpace ℝ (Fin m)) × (ℕ → Matrix (Fin m) (Fin d) ℝ) ×
          (ℕ → Matrix (Fin m) (Fin m) ℝ) |
        IsUdcSdpTrajectory A B N q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧
          (q.2.1 0).PosDef ∧ (q.2.1 N).PosDef}
      (fun q ↦ udcSdpSubproblemObj γ mα mβ Sα Sβ N q.1 q.2.1 q.2.2.1 q.2.2.2.2) := by
  refine ⟨convex_udcSdpFeasibleSet A B N, ?_⟩
  rintro ⟨mu₁, Sig₁, v₁, S₁, Y₁⟩ ⟨_, hS₁₀, hS₁N⟩ ⟨mu₂, Sig₂, v₂, S₂, Y₂⟩ ⟨_, hS₂₀, hS₂N⟩
    a b ha hb hab
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, udcSdpSubproblemObj_def, udcMeanPenalty_def, udcCovPenalty_eq_klCovReg]
  have hstage_le :
      (∑ k : Fin N, Matrix.covSteeringSdpStageCost (a • v₁ k + b • v₂ k) (a • Y₁ k + b • Y₂ k)) ≤
        a * (∑ k : Fin N, Matrix.covSteeringSdpStageCost (v₁ k) (Y₁ k)) +
          b * (∑ k : Fin N, Matrix.covSteeringSdpStageCost (v₂ k) (Y₂ k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact Matrix.convexOn_covSteeringSdpStageCost.2
      (x := (v₁ k, Y₁ k)) trivial (y := (v₂ k, Y₂ k)) trivial ha hb hab
  have hq₀ := quad_inv_convex_le_udc hSα mα (mu₁ 0) (mu₂ 0) ha hb hab
  have hqN := quad_inv_convex_le_udc hSβ mβ (mu₁ N) (mu₂ N) ha hb hab
  have hkl₀ := (Matrix.convexOn_klCovReg_posDef Sα⁻¹).2 hS₁₀ hS₂₀ ha hb hab
  have hklN := (Matrix.convexOn_klCovReg_posDef Sβ⁻¹).2 hS₁N hS₂N ha hb hab
  simp only [smul_eq_mul] at hkl₀ hklN
  nlinarith

end SdpEquivalenceAndConvexity

/-! ### 4. Two-stage global optimality for UDC and balanced-reference mass bounds -/

section UdcGlobalOptimalityAndBalancedBounds

variable {d m : ℕ}

/-- **Two-stage global optimality for Gaussian UDC**:
for `0 < γ, cα, cβ` and positive-definite `Sα, Sβ`, if `(m*, Σ*, v*, S*, Y*)` minimizes
`udcSdpSubproblemObj` over the SDP feasible set with optimal value `p*` and
`c* = uotOptimalMass d γ cα cβ Sα Sβ p*`, then the recovered Gaussian–affine policy
`(scaledGaussian c* (m* 0) (Σ* 0), k ↦ gaussianAffineKernel (m* k) (v* k) (K* k) (Cu* k))`
achieves a UDC objective no larger than any `MemFiniteMomentPlus 2` trajectory `(π₀, U)`. -/
theorem udcObjective_udcSdpSolution_le {γ cα cβ : ℝ}
    (hγ : 0 < γ) (hcα : 0 < cα) (hcβ : 0 < cβ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) (N : ℕ)
    (muStar : ℕ → EuclideanSpace ℝ (Fin d)) (SigStar : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (vStar : ℕ → EuclideanSpace ℝ (Fin m)) (SStar : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (YStar : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hsdpStar : IsUdcSdpTrajectory A B N muStar SigStar vStar SStar YStar)
    (hSStar₀ : (SigStar 0).PosDef) (hSStarN : (SigStar N).PosDef)
    (hmin_sdp : IsMinOn
      (fun q : (ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → Matrix (Fin d) (Fin d) ℝ) ×
          (ℕ → EuclideanSpace ℝ (Fin m)) × (ℕ → Matrix (Fin m) (Fin d) ℝ) ×
          (ℕ → Matrix (Fin m) (Fin m) ℝ) ↦
        udcSdpSubproblemObj γ mα mβ Sα Sβ N q.1 q.2.1 q.2.2.1 q.2.2.2.2)
      {q | IsUdcSdpTrajectory A B N q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧
        (q.2.1 0).PosDef ∧ (q.2.1 N).PosDef}
      (muStar, SigStar, vStar, SStar, YStar))
    {π₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {U : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))}
    [∀ k, IsMarkovKernel (U k)]
    (hπ₀ : MemFiniteMomentPlus 2 π₀)
    (hstage : ∀ k < N, MemFiniteMomentPlus 2 (udcStateTrajectory A B π₀ U k ⊗ₘ U k)) :
    let pStar := udcSdpSubproblemObj γ mα mβ Sα Sβ N muStar SigStar vStar YStar
    let cStar := uotOptimalMass d γ cα cβ Sα Sβ pStar
    let KStar := fun k ↦ Matrix.covSteeringGainOfLMI (SStar k) (SigStar k)
    let CuStar := fun k ↦ Matrix.covSteeringNoiseOfLMI (YStar k) (SStar k) (SigStar k)
    udcObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) A B N
        (scaledGaussian cStar (muStar 0) (SigStar 0))
        (fun k ↦ gaussianAffineKernel (muStar k) (vStar k) (KStar k) (CuStar k)) ≤
      udcObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) A B N π₀ U := by
  intro pStar cStar KStar CuStar
  let α := scaledGaussian cα mα Sα
  let β := scaledGaussian cβ mβ Sβ
  have hcStar_pos : 0 < cStar := uotOptimalMass_pos hcα hcβ Sα Sβ pStar
  have hfbStar : IsUdcFeedbackTrajectory A B N muStar SigStar vStar KStar CuStar :=
    isUdcSdpTrajectory_to_feedback hsdpStar
  have hobjStar_eq :
      udcFiniteDimObj γ cα cβ mα mβ Sα Sβ N cStar muStar SigStar vStar KStar CuStar =
        cStar * pStar + uotMassPenalty d γ cα cβ Sα Sβ cStar := by
    rw [udcFiniteDimObj_def, udcFeedbackSubproblemObj_def]
    congr 1; congr 1; congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Matrix.covSteeringFeedbackCost_of_posSemidef_fromBlocks (vStar k)
      (hsdpStar.2.2 k k.isLt)
  have hstar_obj :
      udcObjective γ α β A B N (scaledGaussian cStar (muStar 0) (SigStar 0))
          (fun k ↦ gaussianAffineKernel (muStar k) (vStar k) (KStar k) (CuStar k)) =
        ENNReal.ofReal (cStar * pStar + uotMassPenalty d γ cα cβ Sα Sβ cStar) := by
    rw [udcObjective_gaussianAffine_eq hγ hcStar_pos hcα hcβ mα mβ hSα hSβ A B
      hfbStar hSStar₀ hSStarN, hobjStar_eq]
  by_cases htop : udcObjective γ α β A B N π₀ U = ∞
  · rw [htop]; exact le_top
  · have := hπ₀.isFiniteMeasure
    rcases (measureMass_nonneg π₀).eq_or_lt with hmass0 | hmass_pos
    · have hπ₀_zero : π₀ = 0 := by
        by_contra hne
        exact lt_irrefl _ (hmass0 ▸ measureMass_pos_iff.mpr hne)
      have htraj0 :
          ∀ k, udcStateTrajectory A B (0 : Measure (EuclideanSpace ℝ (Fin d))) U k = 0 := by
        intro k
        induction k with
        | zero => rw [udcStateTrajectory_zero]
        | succ k ih =>
          rw [udcStateTrajectory_succ, ih, Measure.compProd_zero_left, Measure.map_zero]
      have hobj0 : udcObjective γ α β A B N π₀ U = ENNReal.ofReal (γ * (cα + cβ)) := by
        rw [hπ₀_zero, udcObjective_def, htraj0 N]
        have hsum0 : (∑ k : Fin N, ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2)
            ∂(udcStateTrajectory A B (0 : Measure (EuclideanSpace ℝ (Fin d))) U k ⊗ₘ U k)) =
            0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [htraj0 k, Measure.compProd_zero_left, lintegral_zero_measure]
        rw [hsum0, zero_add, klDiv_zero_left, klDiv_zero_left,
          ← ofReal_measureMass α, ← ofReal_measureMass β,
          measureMass_scaledGaussian hcα.le mα Sα, measureMass_scaledGaussian hcβ.le mβ Sβ,
          ← ENNReal.ofReal_mul hγ.le, ← ENNReal.ofReal_mul hγ.le,
          ← ENNReal.ofReal_add (mul_nonneg hγ.le hcα.le) (mul_nonneg hγ.le hcβ.le)]
        ring_nf
      have hstar_le_zero :
          cStar * pStar + uotMassPenalty d γ cα cβ Sα Sβ cStar ≤ γ * (cα + cβ) := by
        have hlog_cStar : 2 * γ * Real.log cStar =
            γ * Real.log cα + γ * Real.log cβ - pStar -
              (γ / 2) * (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)) := by
          have hpos_prod : 0 < cα * cβ := mul_pos hcα hcβ
          have hlog : Real.log cStar =
              (1 / 2 : ℝ) * (Real.log cα + Real.log cβ) - pStar / (2 * γ) -
                (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)) / 4 := by
            change Real.log (uotOptimalMass d γ cα cβ Sα Sβ pStar) = _
            rw [uotOptimalMass_def, Real.log_mul (Real.sqrt_ne_zero'.mpr hpos_prod)
              (Real.exp_ne_zero _), Real.log_sqrt hpos_prod.le,
              Real.log_mul hcα.ne' hcβ.ne', Real.log_exp]
            ring
          rw [hlog]
          field_simp [hγ.ne']
          ring
        have heval :
            cStar * pStar + uotMassPenalty d γ cα cβ Sα Sβ cStar =
              -2 * γ * cStar + γ * (cα + cβ) := by
          have hcStar_ne : cStar ≠ 0 := hcStar_pos.ne'
          rw [uotMassPenalty_def, massScalarDiv_def, massScalarDiv_def,
            Real.log_div hcStar_ne hcα.ne', Real.log_div hcStar_ne hcβ.ne']
          have hlin :
              cStar * pStar +
                ((cStar * γ / 2) * (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)) +
                  γ * (cStar * (Real.log cStar - Real.log cα) - cStar + cα) +
                  γ * (cStar * (Real.log cStar - Real.log cβ) - cStar + cβ)) =
                cStar * (2 * γ * Real.log cStar -
                  (γ * Real.log cα + γ * Real.log cβ - pStar -
                    (γ / 2) * (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)))) -
                  2 * γ * cStar + γ * (cα + cβ) := by ring
          rw [hlin, hlog_cStar, sub_self, mul_zero, zero_sub]
          ring
        rw [heval]
        have : 0 < 2 * γ * cStar := by positivity
        linarith
      rw [hstar_obj, hobj0]
      exact ENNReal.ofReal_le_ofReal hstar_le_zero
    · have hgauss_le := udcObjective_gaussianAffine_le hγ hcα hcβ mα mβ hSα hSβ A B N
        hmass_pos hπ₀ hstage
      have hgauss_ne_top :
          udcObjective γ α β A B N (gaussianMomentInitial π₀) (gaussianMomentKernel A B π₀ U) ≠ ∞ :=
        ne_top_of_le_ne_top htop hgauss_le
      have hkl0_ne : klDiv π₀ α ≠ ∞ := by
        intro hinf
        apply htop
        rw [udcObjective_def, hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hγ).ne',
          add_top, top_add]
      have hklN_ne : klDiv (udcStateTrajectory A B π₀ U N) β ≠ ∞ := by
        intro hinf
        apply htop
        rw [udcObjective_def, hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hγ).ne',
          add_top]
      have hπ₀_ac : π₀ ≪ volume :=
        (absolutelyContinuous_scaledGaussian_iff_volume hcα mα hSα).mp
          (klDiv_ne_top_iff.mp hkl0_ne).1
      have hπN : MemFiniteMomentPlus 2 (udcStateTrajectory A B π₀ U N) :=
        memFiniteMomentPlus_two_udcStateTrajectory A B hπ₀ hstage le_rfl
      have hπN_ac : udcStateTrajectory A B π₀ U N ≪ volume :=
        (absolutelyContinuous_scaledGaussian_iff_volume hcβ mβ hSβ).mp
          (klDiv_ne_top_iff.mp hklN_ne).1
      let c := measureMass π₀
      let muG := fun k ↦ ∫ x, x ∂normalizeMeasure (udcStateTrajectory A B π₀ U k)
      let SigG := fun k ↦ TauCeti.covMatrix (normalizeMeasure (udcStateTrajectory A B π₀ U k))
      let pG := fun k ↦ normalizeMeasure (udcStateTrajectory A B π₀ U k ⊗ₘ U k)
      let KG := fun k ↦ Matrix.covSteeringGainOfLMI (udcCrossCov (pG k)) (SigG k)
      let CuG := fun k ↦ Matrix.covSteeringNoiseOfLMI (udcControlCov (pG k))
        (udcCrossCov (pG k)) (SigG k)
      let SG := fun k ↦ KG k * SigG k
      let YG := fun k ↦ KG k * SigG k * (KG k)ᵀ + CuG k
      have hSigG₀_pd : (SigG 0).PosDef := by
        dsimp only [SigG]
        rw [udcStateTrajectory_zero]
        exact posDef_covMatrix_normalizeMeasure_of_ac_volume hmass_pos hπ₀ hπ₀_ac
      have hSigGN_pd : (SigG N).PosDef := by
        have hmassN : 0 < measureMass (udcStateTrajectory A B π₀ U N) := by
          rwa [measureMass_udcStateTrajectory]
        exact posDef_covMatrix_normalizeMeasure_of_ac_volume hmassN hπN hπN_ac
      have hfst (k : ℕ) : normalizeMeasure (udcStateTrajectory A B π₀ U k) =
          (pG k).map Prod.fst := by
        dsimp only [pG]
        rw [normalizeMeasure_def, normalizeMeasure_def, Measure.compProd_apply_univ]
        change ((udcStateTrajectory A B π₀ U k) univ)⁻¹ • udcStateTrajectory A B π₀ U k =
          (((udcStateTrajectory A B π₀ U k) univ)⁻¹ •
            (udcStateTrajectory A B π₀ U k ⊗ₘ U k)).fst
        rw [← Measure.compProd_smul_left, Measure.fst_compProd]
      have hnorm_succ (k : ℕ) : normalizeMeasure (udcStateTrajectory A B π₀ U (k + 1)) =
          (pG k).map (linearSystemStep A B) := by
        dsimp only [pG]
        rw [udcStateTrajectory_succ, normalizeMeasure_def, normalizeMeasure_def,
          Measure.map_apply (measurable_linearSystemStep A B) MeasurableSet.univ,
          Set.preimage_univ]
        exact (Measure.map_smul _ (measurable_linearSystemStep A B).aemeasurable).symm
      have hprob_pG (k : ℕ) : IsProbabilityMeasure (pG k) := by
        have hmass_k : measureMass (udcStateTrajectory A B π₀ U k ⊗ₘ U k) = c := by
          rw [measureMass_compProd, measureMass_udcStateTrajectory]
        exact isProbabilityMeasure_normalizeMeasure (hmass_k ▸ hmass_pos)
      have hLMI (k : ℕ) (hk : k < N) :
          (Matrix.fromBlocks (udcControlCov (pG k)) (udcCrossCov (pG k))
            (udcCrossCov (pG k))ᵀ (SigG k)).PosSemidef := by
        have := hprob_pG k
        have hpk : MemLp id 2 (pG k) := memLp_two_normalizeMeasure (hstage k hk)
        dsimp only [SigG]
        rw [hfst k, ← udcStateCov_def]
        exact posSemidef_fromBlocks_udcCov hpk
      have hfbG :
          IsUdcFeedbackTrajectory A B N muG SigG (fun k ↦ udcControlMean (pG k)) KG CuG := by
        refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · have := hprob_pG k
          have hpk : MemLp id 2 (pG k) := memLp_two_normalizeMeasure (hstage k hk)
          dsimp only [muG]
          rw [hnorm_succ k, udcStateMean_map_linearSystemStep A B hpk, udcStateMean_def, hfst k]
          change _ = A.toEuclideanLin (∫ x, id x ∂(pG k).map Prod.fst) + _
          rw [integral_map measurable_fst.aemeasurable aestronglyMeasurable_id]
          rfl
        · have := hprob_pG k
          have hpk : MemLp id 2 (pG k) := memLp_two_normalizeMeasure (hstage k hk)
          have hLMI' : (Matrix.fromBlocks (udcControlCov (pG k)) (udcCrossCov (pG k))
              (udcCrossCov (pG k))ᵀ (udcStateCov (pG k))).PosSemidef := by
            have h := hLMI k hk
            dsimp only [SigG] at h
            rwa [hfst k, ← udcStateCov_def] at h
          dsimp only [SigG, KG, CuG]
          rw [hnorm_succ k, covMatrix_map_linearSystemStep A B hpk, hfst k, ← udcStateCov_def]
          exact (Matrix.covSteeringStep_of_posSemidef_fromBlocks A B hLMI').symm
        · exact Matrix.posSemidef_botRight_of_fromBlocks (hLMI k hk)
        · exact Matrix.posSemidef_covSteeringNoiseOfLMI (hLMI k hk)
      have hsdpG : IsUdcSdpTrajectory A B N muG SigG (fun k ↦ udcControlMean (pG k)) SG YG :=
        isUdcFeedbackTrajectory_to_sdp hfbG
      have hsub_le : pStar ≤
          udcFeedbackSubproblemObj γ mα mβ Sα Sβ N muG SigG
            (fun k ↦ udcControlMean (pG k)) KG CuG := by
        have hle := hmin_sdp (a := (muG, SigG, fun k ↦ udcControlMean (pG k), SG, YG))
          ⟨hsdpG, hSigG₀_pd, hSigGN_pd⟩
        dsimp only [Set.mem_ofPred_eq] at hle
        have hobjG_eq :
            udcSdpSubproblemObj γ mα mβ Sα Sβ N muG SigG (fun k ↦ udcControlMean (pG k)) YG =
              udcFeedbackSubproblemObj γ mα mβ Sα Sβ N muG SigG
                (fun k ↦ udcControlMean (pG k)) KG CuG := by
          rw [udcSdpSubproblemObj_def, udcFeedbackSubproblemObj_def]
          congr 2
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact Matrix.covSteeringSdpStageCost_eq_feedbackCost (udcControlMean (pG k))
            (KG k) (SigG k) (CuG k)
        rwa [hobjG_eq] at hle
      have hmass_le :
          cStar * pStar + uotMassPenalty d γ cα cβ Sα Sβ cStar ≤
            c * pStar + uotMassPenalty d γ cα cβ Sα Sβ c :=
        isMinOn_uotMassObjective hγ hcα hcβ Sα Sβ pStar hmass_pos
      have hfin_le :
          cStar * pStar + uotMassPenalty d γ cα cβ Sα Sβ cStar ≤
            udcFiniteDimObj γ cα cβ mα mβ Sα Sβ N c muG SigG
              (fun k ↦ udcControlMean (pG k)) KG CuG := by
        rw [udcFiniteDimObj_def]
        exact hmass_le.trans (add_le_add_left (mul_le_mul_of_nonneg_left hsub_le hmass_pos.le) _)
      have hgauss_eq :
          udcObjective γ α β A B N (gaussianMomentInitial π₀) (gaussianMomentKernel A B π₀ U) =
            ENNReal.ofReal
              (udcFiniteDimObj γ cα cβ mα mβ Sα Sβ N c muG SigG
                (fun k ↦ udcControlMean (pG k)) KG CuG) := by
        have hinit : gaussianMomentInitial π₀ = scaledGaussian c (muG 0) (SigG 0) := by
          dsimp only [c, muG, SigG]
          rw [gaussianMomentInitial_def, udcStateTrajectory_zero]
        have hkern : gaussianMomentKernel A B π₀ U =
            fun k ↦ gaussianAffineKernel (muG k) (udcControlMean (pG k)) (KG k) (CuG k) := by
          funext k
          exact gaussianMomentKernel_def A B π₀ U k
        rw [hinit, hkern]
        exact udcObjective_gaussianAffine_eq hγ hmass_pos hcα hcβ mα mβ hSα hSβ A B
          hfbG hSigG₀_pd hSigGN_pd
      rw [hstar_obj]
      exact ((ENNReal.ofReal_le_ofReal hfin_le).trans_eq hgauss_eq.symm).trans hgauss_le

/-- Nonnegativity of `uotSubproblemObjective + (γ / 2) * (log det Sα + log det Sβ - 2 d)`
for positive-definite covariances. -/
theorem uotSubproblemObjective_add_half_gamma_logDet_nonneg {γ : ℝ} (hγ : 0 < γ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    0 ≤ uotSubproblemObjective γ mα mβ Sα Sβ m₁ S₁ m₂ S₂ +
      (γ / 2) * (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)) := by
  have hgw := TauCeti.gaussianWassersteinSq_nonneg hS₁ hS₂.posSemidef m₁ m₂
  have hq₁ : 0 ≤ ⟪m₁ - mα, Sα⁻¹.toEuclideanLin (m₁ - mα)⟫ := by
    have hq := hSα.inv.posSemidef.dotProduct_mulVec_nonneg (m₁ - mα).ofLp
    simpa only [star_trivial, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hq
  have hq₂ : 0 ≤ ⟪m₂ - mβ, Sβ⁻¹.toEuclideanLin (m₂ - mβ)⟫ := by
    have hq := hSβ.inv.posSemidef.dotProduct_mulVec_nonneg (m₂ - mβ).ofLp
    simpa only [star_trivial, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hq
  have hkl₁ : (d : ℝ) + Real.log Sα⁻¹.det ≤ Matrix.klCovReg Sα⁻¹ S₁ := by
    simpa only [Fintype.card_fin] using Matrix.card_add_log_det_le_klCovReg hSα.inv hS₁
  have hkl₂ : (d : ℝ) + Real.log Sβ⁻¹.det ≤ Matrix.klCovReg Sβ⁻¹ S₂ := by
    simpa only [Fintype.card_fin] using Matrix.card_add_log_det_le_klCovReg hSβ.inv hS₂
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.log_inv] at hkl₁ hkl₂
  rw [uotSubproblemObjective_eq_gaussianWassersteinSq_add]
  nlinarith

/-- For balanced references (`cα = cβ = c₀ > 0`), the optimal UOT mass `c*` satisfies `c* ≤ c₀`. -/
theorem balanced_uotOptimalMass_le {γ c₀ : ℝ} (hγ : 0 < γ) (hc₀ : 0 < c₀)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    uotOptimalMass d γ c₀ c₀ Sα Sβ (uotSubproblemObjective γ mα mβ Sα Sβ m₁ S₁ m₂ S₂) ≤ c₀ := by
  have hnonneg := uotSubproblemObjective_add_half_gamma_logDet_nonneg hγ mα mβ hSα hSβ m₁ m₂ hS₁ hS₂
  have hexp_eq :
      -uotSubproblemObjective γ mα mβ Sα Sβ m₁ S₁ m₂ S₂ / (2 * γ) -
        (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)) / 4 =
      -(uotSubproblemObjective γ mα mβ Sα Sβ m₁ S₁ m₂ S₂ +
        (γ / 2) * (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ))) / (2 * γ) := by
    field_simp [hγ.ne']
    ring
  have hexp_le :
      -uotSubproblemObjective γ mα mβ Sα Sβ m₁ S₁ m₂ S₂ / (2 * γ) -
        (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)) / 4 ≤ 0 := by
    rw [hexp_eq]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnonneg) (by positivity)
  rw [uotOptimalMass_def, Real.sqrt_mul_self hc₀.le]
  calc c₀ * Real.exp (-uotSubproblemObjective γ mα mβ Sα Sβ m₁ S₁ m₂ S₂ / (2 * γ) -
          (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)) / 4)
      ≤ c₀ * Real.exp 0 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hc₀.le
    _ = c₀ := by simp

/-- When both reference Gaussian measures are identical (`α = β = c₀ N(m₀, S₀)`), the optimal mass
attains the exact reference mass `c* = c₀`. -/
theorem identical_references_uotOptimalMass_eq {γ c₀ : ℝ} (hγ : 0 < γ) (hc₀ : 0 < c₀)
    (m₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) :
    uotOptimalMass d γ c₀ c₀ S₀ S₀ (uotSubproblemObjective γ m₀ m₀ S₀ S₀ m₀ S₀ m₀ S₀) = c₀ := by
  have hsub :
      uotSubproblemObjective γ m₀ m₀ S₀ S₀ m₀ S₀ m₀ S₀ =
        -(γ / 2) * (Real.log S₀.det + Real.log S₀.det - 2 * (d : ℝ)) := by
    have hu : IsUnit S₀.det := isUnit_iff_ne_zero.mpr hS₀.det_pos.ne'
    rw [uotSubproblemObjective_eq_gaussianWassersteinSq_add,
      MeasureTheory.gaussianWassersteinSq_self hS₀.posSemidef, sub_self, map_zero,
      inner_zero_right, Matrix.klCovReg_def, Matrix.nonsing_inv_mul S₀ hu,
      Matrix.trace_one, Fintype.card_fin]
    ring
  rw [uotOptimalMass_def, Real.sqrt_mul_self hc₀.le, hsub]
  have hexp0 :
      -(-(γ / 2) * (Real.log S₀.det + Real.log S₀.det - 2 * (d : ℝ))) / (2 * γ) -
        (Real.log S₀.det + Real.log S₀.det - 2 * (d : ℝ)) / 4 = 0 := by
    field_simp [hγ.ne']
    ring
  rw [hexp0, Real.exp_zero, mul_one]

end UdcGlobalOptimalityAndBalancedBounds

end Papers.arxiv_2605_06391

end
