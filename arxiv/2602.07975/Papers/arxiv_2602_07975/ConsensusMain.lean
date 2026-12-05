module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Chen, Tao Liu, Jie Huang,
   "Leader-following Consensus over Jointly Connected Switching Networks is Achievable for
   Exponentially Unstable Linear Systems", arXiv:2602.07975 (v1), https://arxiv.org/abs/2602.07975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2602_07975.ForcedSwitchedDecay

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Leader-Following Consensus over Jointly Connected Switching Networks

This module formalizes the main consensus results (, ,
, , and Remark 7) of `arXiv:2602.07975v1` under
standard Lean axioms:

1. **Consensus propagators**: `modalPencilMatrix`,
   `phiMatrix`, `xiMatrix`, and
   `xiMatrix_eq_psiMatrix_add_phiMatrix`.
2. **Lemma 5 and polynomial transient bound**: `lemma_5_phi_norm_le` and
   `phiMatrix_norm_poly_le`.
3. **Lemma 6 and Remark 7**: `exists_lamStar_and_exp_bound`, `lemma_6_xi_prod_contraction`, and
   `remark_7_explicit_ell_and_rate`.
4. **Main consensus theorems**: `theorem_1_leader_following_consensus` and
`theorem_1_leader_following_consensus_sharp` (sharp
   $\delta_{\max} \in [0, 1)$ formulation).
5. **Stabilizability extension (Remark 2)**: `Matrix.IsContinuousStabilizable`,
   `exists_kalman_controllable_hurwitz_decomposition`,
   `remark_2_consensus_under_stabilizability`, and the 2D
   stabilizable-but-uncontrollable consensus witness
   `exists_stabilizable_uncontrollable_consensus_witness`.

## Main declarations (`Papers.arxiv_2602_07975`)

- `modalPencilMatrix`, `modalPencilMatrix_def`, `phiMatrix`, `phiMatrix_def`, `xiMatrix`,
  `xiMatrix_def`, `xiMatrix_eq_psiMatrix_add_phiMatrix`.
- `lemma_5_phi_norm_le`, `phiMatrix_norm_poly_le`.
- `exists_lamStar_and_exp_bound`, `lemma_6_xi_prod_contraction`, `remark_7_explicit_ell_and_rate`.
- `theorem_1_leader_following_consensus`, `theorem_1_leader_following_consensus_sharp`.
- `exists_kalman_controllable_hurwitz_decomposition`, `remark_2_consensus_under_stabilizability`,
  `exists_stabilizable_uncontrollable_consensus_witness`.

## Source correspondence

- `Leader_Following_Consensus_Unstable_A_ArXiv_0319.tex`
  (`arXiv:2602.07975v1`):
  - Section II:
    `exists_kalman_controllable_hurwitz_decomposition`, `remark_2_consensus_under_stabilizability`.
  - Section III:
    `theorem_1_leader_following_consensus`, `theorem_1_leader_following_consensus_sharp`.
  - Section IV-A:
    `modalPencilMatrix`, `phiMatrix`, `xiMatrix`, `xiMatrix_eq_psiMatrix_add_phiMatrix`.
  - Section IV-C (, , ,
    , Remark 7): `lemma_5_phi_norm_le`, `phiMatrix_norm_poly_le`,
    `exists_lamStar_and_exp_bound`, `lemma_6_xi_prod_contraction`,
    `remark_7_explicit_ell_and_rate`.

## Formalization notes

See `Papers/arxiv_2602_07975/PolynomialGramianBound.lean` and
`Papers/arxiv_2602_07975/SwitchingNetwork.lean` for notes on Appendix B (Eqs. (60)–(61)) and
Eq. (16) (Lemma 1).
-/

public section

open Filter Finset Function MeasureTheory Matrix Topology
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2602_07975

/-! ### 1. Consensus Modal Propagators -/

section ConsensusPropagators

/-- Block-diagonal modal pencil $M_j$ for state-feedback coupling `B * K`. -/
noncomputable def modalPencilMatrix {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (j : ℕ) :
    Matrix
      (Fin (N - nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
        (isSymm_leaderFollowerMatrix net S hS hund j)) × Fin n)
      (Fin (N - nullityH (leaderFollowerMatrix (net.graph (S.mode (S.instants j))))
        (isSymm_leaderFollowerMatrix net S hS hund j)) × Fin n) ℝ :=
  generalModalPencil net S hS hund A (B * K) j

/-- Definitional unfolding of `modalPencilMatrix`. -/
theorem modalPencilMatrix_def {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (j : ℕ) :
    modalPencilMatrix net S hS hund A B K j =
      generalModalPencil net S hS hund A (B * K) j := by rfl

/-- Controlled nonzero-mode consensus propagator $\Phi_j(\tau)$ with coupling
`B * K`. -/
noncomputable def phiMatrix {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (j : ℕ) (τ : ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  generalPhiMatrix net S hS hund A (B * K) j τ

/-- Definitional unfolding of `phiMatrix`. -/
theorem phiMatrix_def {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (j : ℕ) (τ : ℝ) :
    phiMatrix net S hS hund A B K j τ = generalPhiMatrix net S hS hund A (B * K) j τ := by rfl

/-- Total single-interval consensus propagator $\Xi_j(\tau)$ with coupling
`B * K`. -/
noncomputable def xiMatrix {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (j : ℕ) (τ : ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  generalXiMatrix net S hS hund A (B * K) j τ

/-- Definitional unfolding of `xiMatrix`. -/
theorem xiMatrix_def {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀)
    (hS : IsPiecewiseConstant S) (hund : IsUndirectedFollowerGraph net S)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (j : ℕ) (τ : ℝ) :
    xiMatrix net S hS hund A B K j τ = generalXiMatrix net S hS hund A (B * K) j τ := by rfl

/-- Splitting identity $\Xi_j(\tau) = \Psi_j(\tau) + \Phi_j(\tau)$. -/
theorem xiMatrix_eq_psiMatrix_add_phiMatrix {N n₀ n m : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (j : ℕ) (τ : ℝ) :
    xiMatrix net S hS hund A B K j τ =
      psiMatrix net S hS hund A j τ + phiMatrix net S hS hund A B K j τ := by
  rw [xiMatrix_def, phiMatrix_def, generalXiMatrix_def]

end ConsensusPropagators

/-! ### 2. Lemma 5 and Polynomial Closed-Loop Propagator Bounds -/

section PropagatorNormBounds

/-- **Lemma 5:** Under controllability and undirected follower graphs
(`N ≥ 1`, `n ≥ 1`), with `K = feedbackGain A B α tStar μ` (`α ≥ 0`, `tStar > 0`, `μ ≥ 1 / λ_H`),
the controlled modal propagator satisfies `‖phiMatrix ... j t‖ ≤ C₀ * exp(-α * t)` for all `j`
and `t ≥ 0`, where `C₀ = sqrt(λ_max / λ_min) * exp(α * tStar / 2) ≥ 1`. -/
theorem lemma_5_phi_norm_le {N n₀ n m : ℕ} (hN : 0 < N) (hn : 0 < n)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : Matrix.IsControllable A B) {α tStar μ : ℝ}
    (hα : 0 ≤ α) (htStar : 0 < tStar) (hμ : 1 / lambdaH N ≤ μ) :
    let K := feedbackGain A B α tStar μ
    let lamMax := (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_weightedGramian A B 0 tStar)).eigenvalues₀ (Fin.mk 0 (by simpa using hn))
    let lamMin := (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_weightedGramian A B 0 tStar)).eigenvalues₀
      (Fin.mk (n - 1) (by simpa using Nat.sub_lt hn Nat.one_pos))
    let C₀ := Real.sqrt (lamMax / lamMin) * Real.exp (α * tStar / 2)
    0 < lamMin ∧ lamMin ≤ lamMax ∧ 1 ≤ C₀ ∧
      ∀ (j : ℕ) (t : ℝ), 0 ≤ t →
        ‖phiMatrix net S hS hund A B K j t‖ ≤ C₀ * Real.exp (-α * t) := by
  intro K lamMax lamMin C₀
  obtain ⟨hmin, hminmax, hC₀, hdecay⟩ :=
    exp_closedLoop_norm_le hn hctrl hα htStar (lambdaH_pos hN) hμ
  refine ⟨hmin, hminmax, hC₀, fun j t ht ↦ ?_⟩
  rw [phiMatrix_def]
  exact generalPhiMatrix_norm_le net S hS hund A (B * K) j t (by positivity) fun b ↦
    hdecay _ (posEigenDiag_apply_ge_lambdaH _
      (isUndirectedFollowerGraph_iff.mp hund (S.instants j) (hS.instants_nonneg j))
      (isSymm_leaderFollowerMatrix net S hS hund j) b) t ht

/-- Polynomial-in-$\alpha$ transient norm bound for `phiMatrix` at fixed Gramian horizon
`tStar > 0` as $\alpha \to \infty$. -/
theorem phiMatrix_norm_poly_le {N n₀ n m : ℕ} (hN : 0 < N) (hn : 0 < n)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : Matrix.IsControllable A B) {tStar μ : ℝ}
    (htStar : 0 < tStar) (hμ : 1 / lambdaH N ≤ μ) :
    ∃ Cpoly > 0, ∃ α₀ ≥ (1 : ℝ), ∀ α ≥ α₀, ∀ (j : ℕ) (t : ℝ), 0 ≤ t →
      ‖phiMatrix net S hS hund A B (feedbackGain A B α tStar μ) j t‖ ≤
        Cpoly * α ^ n * Real.exp (-α * t) := by
  obtain ⟨Cpoly, hCpoly, α₀, hα₀, hpoly⟩ :=
    exp_closedLoop_norm_poly_le hn hctrl htStar (lambdaH_pos hN) hμ
  refine ⟨Cpoly, hCpoly, α₀, hα₀, fun α hα j t ht ↦ ?_⟩
  have hα_nn : 0 ≤ α := (zero_le_one.trans hα₀).trans hα
  rw [phiMatrix_def]
  exact generalPhiMatrix_norm_le net S hS hund A (B * feedbackGain A B α tStar μ) j t
    (by positivity) fun b ↦ hpoly α hα _ (posEigenDiag_apply_ge_lambdaH _
      (isUndirectedFollowerGraph_iff.mp hund (S.instants j) (hS.instants_nonneg j))
      (isSymm_leaderFollowerMatrix net S hS hund j) b) t ht

end PropagatorNormBounds

/-! ### 3. Spectral Margin Selection, Lemma 6, and Remark 7 -/

section LemmaSixAndRemarkSeven

/-- Given `A.spectralAbscissa < -Real.log δ / Tc` with `δ ∈ (0, 1)` and `Tc > 0`, there exist
`lamStar` and `C₁ ≥ 1` with `0 < lamStar`, `A.spectralAbscissa < lamStar < -Real.log δ / Tc`,
and `‖exp(t • A)‖ ≤ C₁ * exp(lamStar * t)` for all `t ≥ 0`. -/
theorem exists_lamStar_and_exp_bound {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    {δ Tc : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hTc : 0 < Tc)
    (hspec : A.spectralAbscissa < -Real.log δ / Tc) :
    ∃ lamStar C₁ : ℝ, 0 < lamStar ∧ A.spectralAbscissa < lamStar ∧
      lamStar < -Real.log δ / Tc ∧ 1 ≤ C₁ ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ C₁ * Real.exp (lamStar * t) := by
  have hlog_neg : Real.log δ < 0 := Real.log_neg hδ.1 hδ.2
  have hrhs_pos : 0 < -Real.log δ / Tc := div_pos (neg_pos.mpr hlog_neg) hTc
  let lamStar : ℝ := (max 0 A.spectralAbscissa + (-Real.log δ / Tc)) / 2
  have hmax_lt : max 0 A.spectralAbscissa < -Real.log δ / Tc := max_lt hrhs_pos hspec
  have hlam_pos : 0 < lamStar := by
    have h0 : 0 ≤ max 0 A.spectralAbscissa := le_max_left _ _
    dsimp only [lamStar]; linarith
  have hlam_gt : A.spectralAbscissa < lamStar := by
    have hm : A.spectralAbscissa ≤ max 0 A.spectralAbscissa := le_max_right _ _
    dsimp only [lamStar]; linarith
  have hlam_lt : lamStar < -Real.log δ / Tc := by dsimp only [lamStar]; linarith
  obtain ⟨C₁, hC₁, hexpA⟩ := exists_exp_norm_le_of_spectralAbscissa_lt hn A hlam_gt
  exact ⟨lamStar, C₁, hlam_pos, hlam_gt, hlam_lt, hC₁, hexpA⟩

/-- **Lemma 6:** Under controllability, undirected follower graphs,
joint connectivity, contraction bound `‖kernelProjProd ... k‖ ≤ δ` (`δ ∈ (0, 1)`), and
instability budget `A.spectralAbscissa < -Real.log δ / Tc`, for any `tStar > 0` and
`μ ≥ 1 / λ_H` there exist `ℓ ≥ 1`, `αThresh > 0`, and `ρ ∈ (0, 1)` such that for every
`α > αThresh` and every `k : ℕ`, the `ℓ`-epoch consensus propagator product has Euclidean operator
norm at most `ρ`. -/
theorem lemma_6_xi_prod_contraction {N n₀ n m : ℕ} (hN : 0 < N) (hn : 0 < n)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedSwitching net S subseq Tc)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hctrl : Matrix.IsControllable A B) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hP_contr : ∀ k : ℕ, ‖kernelProjProd net S hS hund subseq k‖ ≤ δ)
    (hspec : A.spectralAbscissa < -Real.log δ / Tc)
    {tStar μ : ℝ} (htStar : 0 < tStar) (hμ : 1 / lambdaH N ≤ μ) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ αThresh > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ α > αThresh, ∀ k : ℕ,
        ‖leftProd (fun r ↦ xiMatrix net S hS hund A B (feedbackGain A B α tStar μ) r
          (S.instants (r + 1) - S.instants r))
          (subseq (k * ℓ)) (subseq ((k + 1) * ℓ))‖ ≤ ρ := by
  have hTc : 0 < Tc := (isJointlyConnectedSwitching_iff.mp hjconn).1
  obtain ⟨lamStar, C₁, hlam_pos, _, hlam_lt, hC₁, hexpA⟩ :=
    exists_lamStar_and_exp_bound hn A hδ hTc hspec
  obtain ⟨Cpoly, hCpoly, α₀, hα₀, hΦ_poly⟩ :=
    phiMatrix_norm_poly_le hN hn net S hS hund hctrl htStar hμ
  obtain ⟨ℓ, hℓ, αThresh, hαT, ρ, hρ, _, hcontr⟩ := generalXiMatrix_epoch_contraction
    net S hS hund hjconn A hδ hP_contr hlam_pos hlam_lt hC₁ hexpA hα₀ hCpoly.le
    (fun α ↦ B * feedbackGain A B α tStar μ) fun α hα j s hs ↦ by
      simpa only [phiMatrix_def] using hΦ_poly α hα.le j s hs
  refine ⟨ℓ, hℓ, αThresh, hαT, ρ, hρ, fun α hα k ↦ ?_⟩
  simpa only [xiMatrix_def] using hcontr α hα k

/-- **Remark 7:** Explicit epoch multiplicity $\ell = \lfloor -\ln C_1 / (\ln \delta + \lambda^*
T_c)\rfloor + 1$ guarantees $\ell \ge 1$, $\ell > -\ln C_1 / (\ln \delta + \lambda^* T_c)$, and
$C_1 (\delta \mathrm{e}^{\lambda^* T_c})^\ell < 1$. -/
theorem remark_7_explicit_ell_and_rate {δ Tc lamStar C₁ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hTc : 0 < Tc)
    (hlam_lt : lamStar < -Real.log δ / Tc) (hC₁ : 1 ≤ C₁) :
    let ℓ : ℕ := Nat.floor (-Real.log C₁ / (Real.log δ + lamStar * Tc)) + 1
    1 ≤ ℓ ∧ -Real.log C₁ / (Real.log δ + lamStar * Tc) < (ℓ : ℝ) ∧
      C₁ * (δ * Real.exp (lamStar * Tc)) ^ ℓ < 1 := by
  intro ℓ
  have hden_neg : Real.log δ + lamStar * Tc < 0 := by
    have hmul : lamStar * Tc < -Real.log δ := (lt_div_iff₀ hTc).mp hlam_lt
    linarith
  have hlt_floor : -Real.log C₁ / (Real.log δ + lamStar * Tc) < (ℓ : ℝ) := by
    dsimp only [ℓ]; push_cast; exact Nat.lt_floor_add_one _
  have hlog_neg : Real.log C₁ + (ℓ : ℝ) * (Real.log δ + lamStar * Tc) < 0 := by
    have hmul : (ℓ : ℝ) * (Real.log δ + lamStar * Tc) < -Real.log C₁ :=
      (div_lt_iff_of_neg hden_neg).mp hlt_floor
    linarith
  refine ⟨Nat.le_add_left 1 _, hlt_floor, ?_⟩
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hbase_pos : 0 < δ * Real.exp (lamStar * Tc) := mul_pos hδ.1 (Real.exp_pos _)
  have hlog_eq : Real.log (C₁ * (δ * Real.exp (lamStar * Tc)) ^ ℓ) =
      Real.log C₁ + (ℓ : ℝ) * (Real.log δ + lamStar * Tc) := by
    rw [Real.log_mul hC₁_pos.ne' (pow_ne_zero ℓ hbase_pos.ne'), Real.log_pow,
      Real.log_mul hδ.1.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [← Real.log_lt_log_iff (by positivity) zero_lt_one, Real.log_one, hlog_eq]
  exact hlog_neg

end LemmaSixAndRemarkSeven

/-! ### 4. Main Leader-Following Consensus Theorems (Theorem 1) -/

section TheoremOne

private lemma exists_feedbackGain_contraction_data {N n₀ n m : ℕ} (hN : 0 < N) (hn : 0 < n)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedSwitching net S subseq Tc)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hctrl : Matrix.IsControllable A B) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hP_contr : ∀ k : ℕ, ‖kernelProjProd net S hS hund subseq k‖ ≤ δ)
    (hspec : A.spectralAbscissa < -Real.log δ / Tc) :
    ∃ (K : Matrix (Fin m) (Fin n) ℝ) (ℓ : ℕ) (ρ C₀ α C₁ lamStar : ℝ),
      1 ≤ ℓ ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 ≤ C₀ ∧ 0 ≤ α ∧ 1 ≤ C₁ ∧ 0 ≤ lamStar ∧
      (∀ k : ℕ, ‖leftProd (fun r ↦ generalXiMatrix net S hS hund A (B * K) r
        (S.instants (r + 1) - S.instants r)) (subseq (k * ℓ)) (subseq ((k + 1) * ℓ))‖ ≤ ρ) ∧
      (∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ C₁ * Real.exp (lamStar * t)) ∧
      (∀ (j : ℕ) (s : ℝ), 0 ≤ s →
        ‖generalPhiMatrix net S hS hund A (B * K) j s‖ ≤ C₀ * Real.exp (-α * s)) := by
  have hTc : 0 < Tc := (isJointlyConnectedSwitching_iff.mp hjconn).1
  obtain ⟨lamStar, C₁, hlam_pos, _, hlam_lt, hC₁, hexpA⟩ :=
    exists_lamStar_and_exp_bound hn A hδ hTc hspec
  obtain ⟨Cpoly, hCpoly, α₀, hα₀, hΦ_poly⟩ :=
    phiMatrix_norm_poly_le hN hn net S hS hund hctrl zero_lt_one le_rfl
  obtain ⟨ℓ, hℓ, αThresh, hαT, ρ, hρ, _, hcontr⟩ := generalXiMatrix_epoch_contraction
    net S hS hund hjconn A hδ hP_contr hlam_pos hlam_lt hC₁ hexpA hα₀ hCpoly.le
    (fun α ↦ B * feedbackGain A B α 1 (1 / lambdaH N)) fun α hα j s hs ↦ by
      simpa only [phiMatrix_def] using hΦ_poly α hα.le j s hs
  let α : ℝ := αThresh + 1
  have hα_gt : αThresh < α := by dsimp [α]; linarith
  have hα_nn : 0 ≤ α := by dsimp [α]; linarith
  obtain ⟨hmin, hminmax, hC₀_ge1, hΦ_exp⟩ :=
    lemma_5_phi_norm_le hN hn net S hS hund hctrl hα_nn zero_lt_one le_rfl
  let lamMax := (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_weightedGramian A B 0 1)).eigenvalues₀ (Fin.mk 0 (by simpa using hn))
  let lamMin := (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_weightedGramian A B 0 1)).eigenvalues₀
    (Fin.mk (n - 1) (by simpa using Nat.sub_lt hn Nat.one_pos))
  let C₀ := Real.sqrt (lamMax / lamMin) * Real.exp (α * 1 / 2)
  refine ⟨feedbackGain A B α 1 (1 / lambdaH N), ℓ, ρ, C₀, α, C₁, lamStar,
    hℓ, hρ, zero_le_one.trans hC₀_ge1, hα_nn, hC₁, hlam_pos.le,
    fun k ↦ hcontr α hα_gt k, hexpA, fun j s hs ↦ ?_⟩
  simpa only [phiMatrix_def] using hΦ_exp j s hs

/-- **Theorem 1:** Under controllability of
`(A, B)`, undirected follower graphs, joint connectivity with period bound `Tc > 0`, kernel
projection product bound `‖kernelProjProd ... k‖ ≤ δ` (`δ ∈ (0, 1)`), and instability margin
`A.spectralAbscissa < -Real.log δ / Tc`, Problem 1 (`IsSolvableConsensusProblem net S A B`) is
solvable (`N ≥ 1`, `n ≥ 1`). -/
theorem theorem_1_leader_following_consensus {N n₀ n m : ℕ} (hN : 0 < N) (hn : 0 < n)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedSwitching net S subseq Tc)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hctrl : Matrix.IsControllable A B) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hP_contr : ∀ k : ℕ, ‖kernelProjProd net S hS hund subseq k‖ ≤ δ)
    (hspec : A.spectralAbscissa < -Real.log δ / Tc) :
    IsSolvableConsensusProblem net S A B := by
  obtain ⟨K, ℓ, ρ, C₀, α, C₁, lamStar, hℓ, hρ, hC₀, hα, hC₁, hlam, hepoch, hexpA, hΦ⟩ :=
    exists_feedbackGain_contraction_data hN hn net S hS hund hjconn A B hctrl hδ hP_contr hspec
  obtain ⟨hM_pos, hϱ_pos, hdecay⟩ :=
    generalXiMatrix_trajectory_exp_decay net S hS hund hjconn A (B * K)
      hℓ hρ hepoch hC₀ hα hC₁ hlam hexpA hΦ
  exact (isSolvableConsensusProblem_iff_uniform_switchedError net hS A B).mpr
    ⟨K, _, hM_pos, _, hϱ_pos, hdecay⟩

/-- **Sharp Theorem 1:** Using the exact least upper bound `δmax ∈ [0, 1)` of the projection
product norms (`lemma_1_connect_graph_sharp`), Problem 1 (`IsSolvableConsensusProblem net S A B`)
is solvable whenever either `δmax = 0` (arbitrary `A`, e.g. static connected graphs) or
`A.spectralAbscissa < -Real.log δmax / Tc`. -/
theorem theorem_1_leader_following_consensus_sharp {N n₀ n m : ℕ} (hN : 0 < N) (hn : 0 < n)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedSwitching net S subseq Tc)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hctrl : Matrix.IsControllable A B) {δmax : ℝ}
    (hδmax : IsLUB (Set.range fun k : ℕ ↦ ‖kernelProjProd net S hS hund subseq k‖) δmax)
    (hspec : δmax = 0 ∨ A.spectralAbscissa < -Real.log δmax / Tc) :
    IsSolvableConsensusProblem net S A B := by
  have hTc : 0 < Tc := (isJointlyConnectedSwitching_iff.mp hjconn).1
  obtain ⟨δ₀, hδ₀_nn, hδ₀_lt1, hδ₀_lub, _, hinter⟩ :=
    lemma_1_connect_graph_sharp hN net S hS hund hjconn
  have hδeq : δmax = δ₀ := hδmax.unique hδ₀_lub
  have hzero_case : δ₀ = 0 → IsSolvableConsensusProblem net S A B := fun h0 ↦ by
    let M : ℝ := max 0 A.spectralAbscissa + 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hM_gt : A.spectralAbscissa < M := by
      have hm : A.spectralAbscissa ≤ max 0 A.spectralAbscissa := le_max_right _ _
      dsimp [M]; linarith
    let δ : ℝ := Real.exp (-Tc * M)
    have hδ_lt1 : δ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    obtain ⟨hδ_pos, hδ_lt1', hP⟩ := hinter δ (h0.symm ▸ Real.exp_pos _) hδ_lt1
    have hmargin : A.spectralAbscissa < -Real.log δ / Tc := by
      dsimp only [δ]; rw [Real.log_exp]; field_simp [hTc.ne']; exact hM_gt
    exact theorem_1_leader_following_consensus hN hn net S hS hund hjconn A B hctrl
      ⟨hδ_pos, hδ_lt1'⟩ hP hmargin
  rcases eq_or_lt_of_le hδ₀_nn with h0 | hpos
  · exact hzero_case h0.symm
  · have hlt : A.spectralAbscissa < -Real.log δ₀ / Tc := by
      rcases hspec with hzero | hlt
      · exfalso; linarith [hδeq]
      · rwa [← hδeq]
    exact theorem_1_leader_following_consensus hN hn net S hS hund hjconn A B hctrl
      ⟨hpos, hδ₀_lt1⟩ (fun k ↦ hδ₀_lub.1 ⟨k, rfl⟩) hlt

end TheoremOne

/-! ### 5. Stabilizability, Kalman Decomposition (Remark 2), and Non-Vacuity Witness -/

section StabilizabilityRemark2

private lemma fromCols_zero_mul_fromBlocks_pow {r₁ r₂ p : ℕ}
    (M₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (M₂ : Matrix (Fin r₁) (Fin r₂) ℝ)
    (M₃ : Matrix (Fin r₂) (Fin r₂) ℝ) (G₁ : Matrix (Fin p) (Fin r₂) ℝ) (k : ℕ) :
    Matrix.fromCols (0 : Matrix (Fin p) (Fin r₁) ℝ) G₁ *
        (Matrix.fromBlocks M₁ M₂ 0 M₃) ^ k =
      Matrix.fromCols 0 (G₁ * M₃ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ]
    ext l (i | j)
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using
        congrFun (congrFun (Matrix.mul_assoc G₁ (M₃ ^ k) M₃) l) j

private lemma isObservable_of_kalman_decomposition {n m r : ℕ} (hr : r ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (hr_eq : r = Matrix.observabilityRank M G)
    (P : Matrix (Fin n) (Fin n) ℝ) (hPdet : IsUnit P.det)
    (M₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (M₂ : Matrix (Fin (n - r)) (Fin r) ℝ)
    (M₃ : Matrix (Fin r) (Fin r) ℝ) (G₁ : Matrix (Fin m) (Fin r) ℝ)
    (hM : (P * M * P⁻¹).submatrix (Matrix.kalmanBlockEquiv hr) (Matrix.kalmanBlockEquiv hr) =
      Matrix.fromBlocks M₁ M₂ 0 M₃)
    (hG : (G * P⁻¹).submatrix id (Matrix.kalmanBlockEquiv hr) = Matrix.fromCols 0 G₁) :
    Matrix.IsObservable M₃ G₁ := by
  let e₀ : Fin (n - r) ⊕ Fin r ≃ Fin n := Matrix.kalmanBlockEquiv hr
  let M' : Matrix (Fin (n - r) ⊕ Fin r) (Fin (n - r) ⊕ Fin r) ℝ :=
    Matrix.fromBlocks M₁ M₂ 0 M₃
  let G' : Matrix (Fin m) (Fin (n - r) ⊕ Fin r) ℝ := Matrix.fromCols 0 G₁
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdet
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  let eP : (Fin n → ℝ) ≃ₗ[ℝ] (Fin (n - r) ⊕ Fin r → ℝ) :=
    { toFun := fun v q ↦ (P *ᵥ v) (e₀ q)
      invFun := fun w ↦ P⁻¹ *ᵥ (w ∘ e₀.symm)
      left_inv := fun v ↦ by
        have hcomp : (fun q ↦ (P *ᵥ v) (e₀ q)) ∘ e₀.symm = P *ᵥ v := by
          ext i; simp [Function.comp_apply]
        dsimp only; rw [hcomp, Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec]
      right_inv := fun w ↦ by
        ext q
        dsimp only
        rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec, Function.comp_apply,
          e₀.symm_apply_apply]
      map_add' := fun v₁ v₂ ↦ by ext q; simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by ext q; simp [Matrix.mulVec_smul] }
  have hsub_e₀ : ∀ {p : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin p),
      (X.submatrix id e₀ *ᵥ (v ∘ e₀)) i = (X *ᵥ v) i := fun X v i ↦ by
    change ∑ q : Fin (n - r) ⊕ Fin r, X i (e₀ q) * v (e₀ q) = ∑ j : Fin n, X i j * v j
    exact e₀.sum_comp fun j ↦ X i j * v j
  have hstep : ∀ y : Fin n → ℝ, M' *ᵥ eP y = eP (M *ᵥ y) := fun y ↦ by
    ext a
    have h1 : (M' *ᵥ eP y) a = ((P * M * P⁻¹).submatrix id e₀ *ᵥ ((P *ᵥ y) ∘ e₀)) (e₀ a) := by
      change (Matrix.fromBlocks M₁ M₂ 0 M₃ *ᵥ fun b ↦ (P *ᵥ y) (e₀ b)) a = _
      rw [← hM]; rfl
    rw [h1, hsub_e₀ (P * M * P⁻¹) (P *ᵥ y) (e₀ a), Matrix.mulVec_mulVec, Matrix.mul_assoc (P * M),
      hPinvP, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rfl
  have hpow : ∀ (k : ℕ) (v : Fin n → ℝ), M' ^ k *ᵥ eP v = eP (M ^ k *ᵥ v) := fun k v ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hstep, Matrix.mulVec_mulVec, ← pow_succ']
  have hobs_vec : ∀ (k : ℕ) (v : Fin n → ℝ), (G' * M' ^ k) *ᵥ eP v = (G * M ^ k) *ᵥ v := by
    intro k v
    rw [← Matrix.mulVec_mulVec, hpow k v]
    ext l
    have h1 : (G' *ᵥ eP (M ^ k *ᵥ v)) l =
        ((G * P⁻¹).submatrix id e₀ *ᵥ ((P *ᵥ (M ^ k *ᵥ v)) ∘ e₀)) l := by
      change (Matrix.fromCols 0 G₁ *ᵥ fun b ↦ (P *ᵥ (M ^ k *ᵥ v)) (e₀ b)) l = _
      rw [← hG]; rfl
    rw [h1, hsub_e₀ (G * P⁻¹) (P *ᵥ (M ^ k *ᵥ v)) l, Matrix.mulVec_mulVec, Matrix.mul_assoc G,
      hPinvP, Matrix.mul_one, Matrix.mulVec_mulVec]
  have hmap_eq : Submodule.map (eP : (Fin n → ℝ) →ₗ[ℝ] (Fin (n - r) ⊕ Fin r → ℝ))
      (Matrix.unobservableSubmodule M G) = Matrix.unobservableSubmodule M' G' := by
    ext w
    rw [Submodule.mem_map, Matrix.mem_unobservableSubmodule_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩ k
      rw [Matrix.mem_unobservableSubmodule_iff] at hv
      change (G' * M' ^ k) *ᵥ eP v = 0
      rw [hobs_vec k v, hv k]
    · intro hw
      refine ⟨eP.symm w, Matrix.mem_unobservableSubmodule_iff.mpr fun k ↦ ?_,
        eP.apply_symm_apply w⟩
      have hk := hw k
      rwa [← hobs_vec k (eP.symm w), eP.apply_symm_apply]
  let ι₁ : (Fin (n - r) → ℝ) →ₗ[ℝ] (Fin (n - r) ⊕ Fin r → ℝ) :=
    { toFun := fun u ↦ Sum.elim u 0
      map_add' := fun u₁ u₂ ↦ by ext (i | j) <;> simp
      map_smul' := fun c u ↦ by ext (i | j) <;> simp }
  have hι₁_inj : Function.Injective ι₁ := fun u₁ u₂ h ↦ by
    ext i; simpa [ι₁] using congrFun h (Sum.inl i)
  let U₀ : Submodule ℝ (Fin (n - r) ⊕ Fin r → ℝ) := LinearMap.range ι₁
  have hU₀_le : U₀ ≤ Matrix.unobservableSubmodule M' G' := by
    rintro w ⟨u, rfl⟩
    rw [Matrix.mem_unobservableSubmodule_iff]
    intro k
    change (G' * M' ^ k) *ᵥ Sum.elim u 0 = 0
    rw [fromCols_zero_mul_fromBlocks_pow M₁ M₂ M₃ G₁ k, Matrix.fromCols_mulVec_sumElim,
      Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero]
  have hdim_unobs : Module.finrank ℝ (Matrix.unobservableSubmodule M' G') = n - r := by
    rw [← hmap_eq, LinearEquiv.finrank_map_eq, Matrix.finrank_unobservableSubmodule_eq_sub M G,
      Fintype.card_fin, ← hr_eq]
  have hdim_U₀ : Module.finrank ℝ U₀ = n - r := by
    rw [← (LinearEquiv.ofInjective ι₁ hι₁_inj).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hU₀_eq : U₀ = Matrix.unobservableSubmodule M' G' :=
    Submodule.eq_of_le_of_finrank_eq hU₀_le (hdim_U₀.trans hdim_unobs.symm)
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  have hmem : Sum.elim (0 : Fin (n - r) → ℝ) v ∈ Matrix.unobservableSubmodule M' G' := by
    rw [Matrix.mem_unobservableSubmodule_iff]
    intro k
    rw [fromCols_zero_mul_fromBlocks_pow M₁ M₂ M₃ G₁ k, Matrix.fromCols_mulVec_sumElim,
      Matrix.zero_mulVec, zero_add]
    exact hv k
  rw [← hU₀_eq] at hmem
  obtain ⟨u, hu⟩ := hmem
  ext j
  simpa [ι₁] using (congrFun hu (Sum.inr j)).symm

private lemma charpoly_conj_fromBlocks {n r₁ r₂ : ℕ}
    {e : Fin r₁ ⊕ Fin r₂ ≃ Fin n} {T M : Matrix (Fin n) (Fin n) ℝ} (hTdet : IsUnit T.det)
    {M₁ : Matrix (Fin r₁) (Fin r₁) ℝ} {M₂ : Matrix (Fin r₁) (Fin r₂) ℝ}
    {M₃ : Matrix (Fin r₂) (Fin r₂) ℝ}
    (hblk : (T * M * T⁻¹).submatrix e e = Matrix.fromBlocks M₁ M₂ 0 M₃) :
    M.charpoly = M₁.charpoly * M₃.charpoly := by
  have h1 : (T * M * T⁻¹).charpoly = M.charpoly := by
    rw [Matrix.charpoly_mul_comm (T * M) T⁻¹, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul T hTdet, Matrix.one_mul]
  have h2 : ((T * M * T⁻¹).submatrix e e).charpoly = (T * M * T⁻¹).charpoly :=
    Matrix.charpoly_reindex e.symm (T * M * T⁻¹)
  rw [← h1, ← h2, hblk, Matrix.charpoly_fromBlocks_zero₂₁]

/-- **Kalman controllable-Hurwitz decomposition:** If `(A, B)` is
Hurwitz stabilizable, there exist `0 ≤ n_c ≤ n`, an equivalence
`e : Fin n_c ⊕ Fin (n - n_c) ≃ Fin n`, and an invertible similarity `T` putting `(A, B)` into
upper block-triangular form `fromBlocks A_c A₁₂ 0 A_u` and `fromRows B_c 0` with `(A_c, B_c)`
controllable and `A_u` Hurwitz stable. -/
theorem exists_kalman_controllable_hurwitz_decomposition {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hstab : Matrix.IsContinuousStabilizable A B) :
    ∃ (n_c : ℕ) (e : Fin n_c ⊕ Fin (n - n_c) ≃ Fin n)
      (T : Matrix (Fin n) (Fin n) ℝ)
      (A_c : Matrix (Fin n_c) (Fin n_c) ℝ)
      (A₁₂ : Matrix (Fin n_c) (Fin (n - n_c)) ℝ)
      (A_u : Matrix (Fin (n - n_c)) (Fin (n - n_c)) ℝ)
      (B_c : Matrix (Fin n_c) (Fin m) ℝ),
      n_c ≤ n ∧
      IsUnit T.det ∧
      (T * A * T⁻¹).submatrix e e = Matrix.fromBlocks A_c A₁₂ 0 A_u ∧
      (T * B).submatrix e id = Matrix.fromRows B_c 0 ∧
      Matrix.IsControllable A_c B_c ∧
      A_u.IsHurwitzStable := by
  let r := Matrix.observabilityRank Aᵀ Bᵀ
  have hr : r ≤ n := by simpa [r] using Matrix.observabilityRank_le Aᵀ Bᵀ
  let e₀ := Matrix.kalmanBlockEquiv hr
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n := (Equiv.sumComm (Fin r) (Fin (n - r))).trans e₀
  obtain ⟨P, M₁, M₂, M₃, G₁, hPdet, hM, hG⟩ := Matrix.exists_kalman_observable_decomposition Aᵀ Bᵀ
  let T : Matrix (Fin n) (Fin n) ℝ := (P⁻¹)ᵀ
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hT_mul : T * Pᵀ = 1 := by
    rw [← Matrix.transpose_mul, hPPinv, Matrix.transpose_one]
  have hTdet : IsUnit T.det := isUnit_det_of_right_inverse hT_mul
  have hTinv : T⁻¹ = Pᵀ := Matrix.inv_eq_right_inv hT_mul
  have hTAT : (T * A * T⁻¹).submatrix e e = Matrix.fromBlocks M₃ᵀ M₂ᵀ 0 M₁ᵀ := by
    have hconj : T * A * T⁻¹ = (P * Aᵀ * P⁻¹)ᵀ := by
      rw [hTinv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        ← Matrix.mul_assoc]
    have hEntry : ∀ p q : Fin r ⊕ Fin (n - r),
        (T * A * T⁻¹).submatrix e e p q =
          Matrix.fromBlocks M₁ M₂ 0 M₃ (Equiv.sumComm _ _ q) (Equiv.sumComm _ _ p) := by
      intro p q
      rw [hconj, Matrix.submatrix_apply, Matrix.transpose_apply, ← hM]
      rfl
    refine Matrix.ext fun p q ↦ ?_
    rw [hEntry p q]
    rcases p with i | i <;> rcases q with j | j <;> simp
  have hTB : (T * B).submatrix e id = Matrix.fromRows G₁ᵀ 0 := by
    have hconj : T * B = (Bᵀ * P⁻¹)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hEntry : ∀ (p : Fin r ⊕ Fin (n - r)) (l : Fin m),
        (T * B).submatrix e id p l = Matrix.fromCols 0 G₁ l (Equiv.sumComm _ _ p) := by
      intro p l
      rw [hconj, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq, ← hG]
      rfl
    refine Matrix.ext fun p l ↦ ?_
    rw [hEntry p l]
    rcases p with i | i <;> simp
  have hobs : Matrix.IsObservable M₃ G₁ :=
    isObservable_of_kalman_decomposition hr Aᵀ Bᵀ rfl P hPdet M₁ M₂ M₃ G₁ hM hG
  have hctrl_c : Matrix.IsControllable M₃ᵀ G₁ᵀ :=
    Matrix.isControllable_iff_isObservable_transpose.mpr (by simpa using hobs)
  obtain ⟨F, hF⟩ := Matrix.isContinuousStabilizable_iff.mp hstab
  have hAu : M₁ᵀ.IsHurwitzStable := by
    let F' : Matrix (Fin m) (Fin r ⊕ Fin (n - r)) ℝ := (F * T⁻¹).submatrix id e
    let F₁ : Matrix (Fin m) (Fin r) ℝ := F'.toCols₁
    let F₂ : Matrix (Fin m) (Fin (n - r)) ℝ := F'.toCols₂
    have hF'_eq : F' = Matrix.fromCols F₁ F₂ := (Matrix.fromCols_toCols F').symm
    have hTBF : (T * (B * F) * T⁻¹).submatrix e e =
        Matrix.fromBlocks (G₁ᵀ * F₁) (G₁ᵀ * F₂) 0 0 := by
      have hmat : T * (B * F) * T⁻¹ = (T * B) * (F * T⁻¹) := by simp only [Matrix.mul_assoc]
      have hmul : (T * (B * F) * T⁻¹).submatrix e e =
          ((T * B).submatrix e id) * ((F * T⁻¹).submatrix id e) := by
        rw [hmat]; ext p q; simp [Matrix.submatrix_apply, Matrix.mul_apply]
      rw [hmul, hTB]
      change Matrix.fromRows G₁ᵀ 0 * F' = _
      rw [hF'_eq, Matrix.fromRows_mul_fromCols, Matrix.zero_mul, Matrix.zero_mul]
    have hblk_F : (T * (A + B * F) * T⁻¹).submatrix e e =
        Matrix.fromBlocks (M₃ᵀ + G₁ᵀ * F₁) (M₂ᵀ + G₁ᵀ * F₂) 0 M₁ᵀ := by
      have hsub_add : ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
          (X + Y).submatrix e e = X.submatrix e e + Y.submatrix e e := fun _ _ ↦ rfl
      rw [Matrix.mul_add, Matrix.add_mul, hsub_add, hTAT, hTBF]
      ext (i | i) (j | j) <;> simp
    have hchar : (A + B * F).charpoly = (M₃ᵀ + G₁ᵀ * F₁).charpoly * M₁ᵀ.charpoly :=
      charpoly_conj_fromBlocks hTdet hblk_F
    rw [Matrix.isHurwitzStable_iff] at hF ⊢
    intro z hz
    have hz' : Polynomial.aeval z (A + B * F).charpoly = 0 := by
      rw [hchar, map_mul, hz, mul_zero]
    exact hF z hz'
  exact ⟨r, e, T, M₃ᵀ, M₂ᵀ, M₁ᵀ, G₁ᵀ, hr, hTdet, hTAT, hTB, hctrl_c, hAu⟩

private lemma piecewise_hasDerivAt_eq_exp_smul {n₀ d : ℕ} {S : SwitchingSignal n₀}
    (hS : IsPiecewiseConstant S) (M : Matrix (Fin d) (Fin d) ℝ)
    {w : ℝ → Fin d → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0))
    (hw_deriv : ∀ j : ℕ, ∀ t ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
      HasDerivAt w (M *ᵥ w t) t) {t : ℝ} (ht : 0 ≤ t) :
    w t = NormedSpace.exp (t • M) *ᵥ w 0 := by
  have hinst : ∀ j : ℕ, w (S.instants j) = NormedSpace.exp (S.instants j • M) *ᵥ w 0 := by
    intro j
    induction j with
    | zero => simp [hS.instants_zero]
    | succ j ih =>
      have hj_le : S.instants j ≤ S.instants (j + 1) :=
        (hS.instants_strictMono (Nat.lt_succ_self j)).le
      have hstep := Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero hj_le
        (hw_cont.mono fun s hs ↦ (hS.instants_nonneg j).trans hs.1)
        (fun s hs ↦ hw_deriv j s hs) (S.instants (j + 1)) ⟨hj_le, le_rfl⟩
      rw [hstep, ih, Matrix.mulVec_mulVec, ← Matrix.exp_add_of_commute _ _
        (((Commute.refl M).smul_left _).smul_right _), ← add_smul, sub_add_cancel]
  obtain ⟨j, hj⟩ := hS.exists_interval ht
  have hj_le : S.instants j ≤ S.instants (j + 1) :=
    (hS.instants_strictMono (Nat.lt_succ_self j)).le
  have hcur := Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero hj_le
    (hw_cont.mono fun s hs ↦ (hS.instants_nonneg j).trans hs.1)
    (fun s hs ↦ hw_deriv j s hs) t ⟨hj.1, hj.2.le⟩
  rw [hcur, hinst j, Matrix.mulVec_mulVec, ← Matrix.exp_add_of_commute _ _
    (((Commute.refl M).smul_left _).smul_right _), ← add_smul, sub_add_cancel]

private lemma toLp_proj_continuousOn {N d : ℕ} {z : ℝ → Fin N × Fin d → ℝ}
    (hz : ContinuousOn z (Set.Ici 0)) (i : Fin N) :
    ContinuousOn (fun t (c : Fin d) ↦ z t (i, c)) (Set.Ici 0) :=
  continuousOn_pi.mpr fun c ↦ (continuous_apply (i, c)).comp_continuousOn hz

private lemma hasDerivAt_pi_coord' {ι : Type*} [Finite ι] {f : ℝ → ι → ℝ} {f' : ι → ℝ}
    {t : ℝ} : HasDerivAt f f' t ↔ ∀ i : ι, HasDerivAt (fun s ↦ f s i) (f' i) t := by
  classical
  cases nonempty_fintype ι
  constructor
  · intro hf i
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      t hf
  · intro hcoord
    let ei : ι → ι → ℝ := fun i ↦ Pi.single i 1
    have hf_eq : f = fun s ↦ ∑ i : ι, f s i • ei i := by
      ext s j; simp [ei, Pi.single_apply]
    have hf'_eq : f' = ∑ i : ι, f' i • ei i := by
      ext j; simp [ei, Pi.single_apply]
    rw [hf_eq, hf'_eq]
    exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.smul_const (hcoord i) (ei i)

private lemma continuousOn_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} {S : Set α} (hf : ∀ i : ι, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i : ι, f i x) S := by
  classical
  have h : ∀ s : Finset ι, ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
          fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hsum]
      exact (hf a).add ih
  exact h Finset.univ

private lemma switchedModeMatrix_mulVec_slice {N n₀ d : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (A Gcpl : Matrix (Fin d) (Fin d) ℝ) (j : ℕ)
    (z : Fin N × Fin d → ℝ) (i : Fin N) (c : Fin d) :
    (switchedModeMatrix net S A Gcpl j *ᵥ z) (i, c) =
      (A *ᵥ fun b ↦ z (i, b)) c -
        ∑ l : Fin N, leaderFollowerMatrix (net.graph (S.mode (S.instants j))) i l *
          (Gcpl *ᵥ fun b ↦ z (l, b)) c := by
  rw [switchedModeMatrix_def, Matrix.sub_mulVec, Pi.sub_apply]
  have hk := congrFun (kronecker_mulVec_slice (1 : Matrix (Fin N) (Fin N) ℝ) A z i) c
  have hl := congrFun (kronecker_mulVec_slice
    (leaderFollowerMatrix (net.graph (S.mode (S.instants j)))) Gcpl z i) c
  rw [Finset.sum_eq_single i (fun l _ hli ↦ by simp [Matrix.one_apply_ne (Ne.symm hli)])
    (fun h ↦ absurd (Finset.mem_univ i) h), Matrix.one_apply_eq, one_smul] at hk
  rw [hk, hl]
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma block_proj_toLp_le {N n d : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin N × Fin n → ℝ) (f : Fin d → Fin n) (hf : Function.Injective f) :
    ‖WithLp.toLp 2 (fun p : Fin N × Fin d ↦ (T *ᵥ fun a ↦ z (p.1, a)) (f p.2))‖ ≤
      ‖T‖ * ‖WithLp.toLp 2 z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_toLp_prod_sq, mul_pow, norm_toLp_prod_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : ‖WithLp.toLp 2 (fun c : Fin d ↦ (T *ᵥ fun a ↦ z (i, a)) (f c))‖ ≤
      ‖WithLp.toLp 2 (T *ᵥ fun a ↦ z (i, a))‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_image (f := fun x ↦ ‖(T *ᵥ fun a ↦ z (i, a)) x‖ ^ 2)
        (fun _ _ _ _ h ↦ hf h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (hsub.trans (norm_toLp_mulVec_le T (fun a ↦ z (i, a)))) 2).trans_eq (mul_pow _ _ 2)

/-- **Remark 2:** Under continuous
stabilizability of `(A, B)`, undirected follower graphs, joint connectivity, contraction factor
`δ ∈ (0, 1)`, and `A.spectralAbscissa < -Real.log δ / Tc`, Problem 1
(`IsSolvableConsensusProblem net S A B`) remains solvable (`N ≥ 1`, `n ≥ 1`). -/
theorem remark_2_consensus_under_stabilizability {N n₀ n m : ℕ} (hN : 0 < N) (_hn : 0 < n)
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedSwitching net S subseq Tc)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hstab : Matrix.IsContinuousStabilizable A B) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hP_contr : ∀ k : ℕ, ‖kernelProjProd net S hS hund subseq k‖ ≤ δ)
    (hspec : A.spectralAbscissa < -Real.log δ / Tc) :
    IsSolvableConsensusProblem net S A B := by
  obtain ⟨nc, e, T, Ac, A12, Au, Bc, _, hTdet, hTAT, hTB, hctrl_c, hAu⟩ :=
    exists_kalman_controllable_hurwitz_decomposition A B hstab
  obtain ⟨Ku, γ, hKu_pos, hγ_pos, hAu_decay⟩ := hAu.exists_l2_opNorm_exp_smul_le
  have hTinvT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hTdet
  have hTTinv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hTdet
  rcases Nat.eq_zero_or_pos nc with rfl | hnc_pos
  · have hA_hurw : A.IsHurwitzStable := by
      have hchar : A.charpoly = Au.charpoly := by
        have hAc1 : Ac.charpoly = 1 := by rw [Matrix.charpoly, Matrix.det_isEmpty]
        rw [charpoly_conj_fromBlocks hTdet hTAT, hAc1, one_mul]
      rw [Matrix.isHurwitzStable_iff] at hAu ⊢
      exact fun z hz ↦ hAu z (by rwa [← hchar])
    obtain ⟨KA, γA, hKA_pos, hγA_pos, hA_decay⟩ := hA_hurw.exists_l2_opNorm_exp_smul_le
    refine (isSolvableConsensusProblem_iff_uniform_switchedError net hS A B).mpr
      ⟨0, (N : ℝ) * KA, mul_pos (Nat.cast_pos.mpr hN) hKA_pos, γA, hγA_pos,
        fun z hz t ht ↦ ?_⟩
    rw [isSwitchedErrorSolution_iff] at hz
    have hslice : ∀ i : Fin N, ∀ s, 0 ≤ s →
        (fun c ↦ z s (i, c)) = NormedSpace.exp (s • A) *ᵥ fun c ↦ z 0 (i, c) := by
      intro i s hs
      refine piecewise_hasDerivAt_eq_exp_smul hS A (toLp_proj_continuousOn hz.1 i)
        (fun j τ hτ ↦ ?_) hs
      rw [hasDerivAt_pi_coord']
      intro c
      have hd := hasDerivAt_pi_coord'.mp (hz.2 j τ hτ) (i, c)
      have hmode : (switchedModeMatrix net S A (B * (0 : Matrix (Fin m) (Fin n) ℝ)) j *ᵥ z τ)
          (i, c) = (A *ᵥ fun d ↦ z τ (i, d)) c := by
        rw [switchedModeMatrix_mulVec_slice]; simp
      exact hd.congr_deriv hmode
    calc ‖WithLp.toLp 2 (z t)‖
        ≤ ∑ i : Fin N, ‖WithLp.toLp 2 (fun c ↦ z t (i, c))‖ := norm_toLp_prod_le_sum _
      _ ≤ ∑ i : Fin N, KA * Real.exp (-γA * t) * ‖WithLp.toLp 2 (z 0)‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hslice i t ht]
          exact (norm_toLp_mulVec_le _ _).trans (mul_le_mul (hA_decay t ht)
            (norm_toLp_slice_le (z 0) i) (norm_nonneg _) (by positivity))
      _ = (N : ℝ) * KA * Real.exp (-γA * t) * ‖WithLp.toLp 2 (z 0)‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · have hspec_c : Ac.spectralAbscissa < -Real.log δ / Tc := by
      have : Nonempty (Fin nc) := Fin.pos_iff_nonempty.mp hnc_pos
      obtain ⟨z, hz_spec, hre⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa Ac
      have hz_c := (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero Ac z).mp hz_spec
      have hchar : A.charpoly = Ac.charpoly * Au.charpoly := charpoly_conj_fromBlocks hTdet hTAT
      have hz_A : z ∈ spectrum ℂ A.toComplex :=
        (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero A z).mpr
          (by rw [hchar, map_mul, hz_c, zero_mul])
      exact (hre ▸ Matrix.re_le_spectralAbscissa hz_A).trans_lt hspec
    obtain ⟨Kc, ℓ, ρ, C₀, α, C₁, lamStar, hℓ, hρ, hC₀, hα, hC₁, hlam, hepoch, hexpAc, hΦ⟩ :=
      exists_feedbackGain_contraction_data hN hnc_pos net S hS hund hjconn Ac Bc hctrl_c hδ
        hP_contr hspec_c
    obtain ⟨Mf, hMf_pos, ϱf, hϱf_pos, hforced⟩ := forced_switchedError_exp_decay net S hS hund
      hjconn Ac (Bc * Kc) hℓ hρ hepoch hC₀ hα hC₁ hlam hγ_pos hexpAc hΦ
    let K_raw : Matrix (Fin m) (Fin nc ⊕ Fin (n - nc)) ℝ := Matrix.fromCols Kc 0
    let K : Matrix (Fin m) (Fin n) ℝ := K_raw.submatrix id e.symm * T
    have hTBKT : (T * (B * K) * T⁻¹).submatrix e e =
        Matrix.fromBlocks (Bc * Kc) 0 0 0 := by
      have hmat : T * (B * K) * T⁻¹ = (T * B) * (K * T⁻¹) := by simp only [Matrix.mul_assoc]
      have hmul : (T * (B * K) * T⁻¹).submatrix e e =
          ((T * B).submatrix e id) * ((K * T⁻¹).submatrix id e) := by
        rw [hmat]; ext p q; simp [Matrix.submatrix_apply, Matrix.mul_apply]
      have hKT : (K * T⁻¹).submatrix id e = K_raw := by
        dsimp only [K]; rw [Matrix.mul_assoc, hTTinv, Matrix.mul_one]; ext l q; simp
      rw [hmul, hTB, hKT]
      dsimp only [K_raw]
      rw [Matrix.fromRows_mul_fromCols, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    let M : ℝ := ‖T⁻¹‖ * (Mf * (‖T‖ + ‖A12‖ * Ku * ‖T‖) + Ku * ‖T‖) + 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    let ϱ : ℝ := min ϱf γ
    have hϱ_pos : 0 < ϱ := lt_min hϱf_pos hγ_pos
    refine (isSolvableConsensusProblem_iff_uniform_switchedError net hS A B).mpr
      ⟨K, M, hM_pos, ϱ, hϱ_pos, fun z hz t ht ↦ ?_⟩
    rw [isSwitchedErrorSolution_iff] at hz
    let zc : ℝ → Fin N × Fin nc → ℝ := fun s p ↦ (T *ᵥ fun a ↦ z s (p.1, a)) (e (Sum.inl p.2))
    let zu : ℝ → Fin N × Fin (n - nc) → ℝ :=
      fun s p ↦ (T *ᵥ fun a ↦ z s (p.1, a)) (e (Sum.inr p.2))
    let u : ℝ → Fin N × Fin nc → ℝ := fun s p ↦ (A12 *ᵥ fun d ↦ zu s (p.1, d)) p.2
    have hzc_cont : ContinuousOn zc (Set.Ici 0) := continuousOn_pi.mpr fun p ↦ by
      change ContinuousOn (fun s ↦ ∑ a : Fin n, T (e (Sum.inl p.2)) a * z s (p.1, a))
        (Set.Ici 0)
      exact continuousOn_sum_univ fun a ↦
        continuousOn_const.mul ((continuous_apply (p.1, a)).comp_continuousOn hz.1)
    have hzu_cont : ContinuousOn zu (Set.Ici 0) := continuousOn_pi.mpr fun p ↦ by
      change ContinuousOn (fun s ↦ ∑ a : Fin n, T (e (Sum.inr p.2)) a * z s (p.1, a))
        (Set.Ici 0)
      exact continuousOn_sum_univ fun a ↦
        continuousOn_const.mul ((continuous_apply (p.1, a)).comp_continuousOn hz.1)
    have hu_cont : ContinuousOn u (Set.Ici 0) := continuousOn_pi.mpr fun p ↦ by
      change ContinuousOn (fun s ↦ ∑ d : Fin (n - nc), A12 p.2 d * zu s (p.1, d)) (Set.Ici 0)
      exact continuousOn_sum_univ fun d ↦
        continuousOn_const.mul ((continuous_apply (p.1, d)).comp_continuousOn hzu_cont)
    have hT_deriv : ∀ (j : ℕ) (i : Fin N), ∀ s ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
        HasDerivAt (fun τ ↦ T *ᵥ fun a ↦ z τ (i, a))
          ((T * A * T⁻¹) *ᵥ (T *ᵥ fun a ↦ z s (i, a)) -
            ∑ l : Fin N, leaderFollowerMatrix (net.graph (S.mode (S.instants j))) i l •
              ((T * (B * K) * T⁻¹) *ᵥ (T *ᵥ fun a ↦ z s (l, a)))) s := by
      intro j i s hs
      have hzi_deriv : HasDerivAt (fun τ a ↦ z τ (i, a))
          (A *ᵥ (fun a ↦ z s (i, a)) -
            ∑ l : Fin N, leaderFollowerMatrix (net.graph (S.mode (S.instants j))) i l •
              ((B * K) *ᵥ fun a ↦ z s (l, a))) s := by
        rw [hasDerivAt_pi_coord']
        intro a
        have hd := hasDerivAt_pi_coord'.mp (hz.2 j s hs) (i, a)
        have hmode : (switchedModeMatrix net S A (B * K) j *ᵥ z s) (i, a) =
            (A *ᵥ (fun b ↦ z s (i, b)) -
              ∑ l : Fin N, leaderFollowerMatrix (net.graph (S.mode (S.instants j))) i l •
                ((B * K) *ᵥ fun b ↦ z s (l, b))) a := by
          rw [switchedModeMatrix_mulVec_slice]; simp [smul_eq_mul]
        exact hd.congr_deriv hmode
      have hLT := T.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hzi_deriv
      refine hLT.congr_deriv ?_
      change T *ᵥ (A *ᵥ (fun a ↦ z s (i, a)) - ∑ l : Fin N,
          leaderFollowerMatrix (net.graph (S.mode (S.instants j))) i l •
            ((B * K) *ᵥ fun a ↦ z s (l, a))) = _
      rw [Matrix.mulVec_sub, Matrix.mulVec_sum]
      congr 1
      · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (T * A), hTinvT,
          Matrix.mul_one]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc (T * (B * K)), hTinvT, Matrix.mul_one]
    have hconj_e : ∀ (M0 : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
        (q : Fin nc ⊕ Fin (n - nc)), (M0 *ᵥ v) (e q) = (M0.submatrix e e *ᵥ (v ∘ e)) q := by
      intro M0 v q
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      exact (e.sum_comp fun r ↦ M0 (e q) r * v r).symm
    have hzc_sol : IsForcedSwitchedErrorSolution net S Ac (Bc * Kc) u zc := by
      rw [isForcedSwitchedErrorSolution_iff]
      refine ⟨hzc_cont, fun j s hs ↦ ?_⟩
      rw [hasDerivAt_pi_coord']
      rintro ⟨i, c⟩
      have hd := (hasDerivAt_pi_coord'.mp (hT_deriv j i s hs)) (e (Sum.inl c))
      refine hd.congr_deriv ?_
      have hsum_e : ∀ l : Fin N, (T *ᵥ fun a ↦ z s (l, a)) ∘ e =
          Sum.elim (fun c' ↦ zc s (l, c')) (fun d ↦ zu s (l, d)) := fun l ↦ by
        ext (c' | d) <;> rfl
      have h1 := hconj_e (T * A * T⁻¹) (T *ᵥ fun a ↦ z s (i, a)) (Sum.inl c)
      rw [hTAT, hsum_e i, Matrix.fromBlocks_mulVec, Sum.elim_inl] at h1
      have h2 : ∀ l : Fin N, ((T * (B * K) * T⁻¹) *ᵥ (T *ᵥ fun a ↦ z s (l, a)))
          (e (Sum.inl c)) = ((Bc * Kc) *ᵥ fun c' ↦ zc s (l, c')) c := fun l ↦ by
        rw [hconj_e, hTBKT, hsum_e l, Matrix.fromBlocks_mulVec]; simp
      rw [Pi.add_apply, switchedModeMatrix_mulVec_slice, Pi.sub_apply, Finset.sum_apply]
      simp_rw [Pi.smul_apply, smul_eq_mul, h2]
      rw [h1]
      simp only [Pi.add_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, u]
      ring
    have hzu_slice : ∀ i : Fin N, ∀ s, 0 ≤ s →
        (fun d ↦ zu s (i, d)) = NormedSpace.exp (s • Au) *ᵥ fun d ↦ zu 0 (i, d) := by
      intro i s hs
      refine piecewise_hasDerivAt_eq_exp_smul hS Au (toLp_proj_continuousOn hzu_cont i)
        (fun j τ hτ ↦ ?_) hs
      rw [hasDerivAt_pi_coord']
      intro d
      have hd := (hasDerivAt_pi_coord'.mp (hT_deriv j i τ hτ)) (e (Sum.inr d))
      refine hd.congr_deriv ?_
      have hsum_e : ∀ l : Fin N, (T *ᵥ fun a ↦ z τ (l, a)) ∘ e =
          Sum.elim (fun c' ↦ zc τ (l, c')) (fun d' ↦ zu τ (l, d')) := fun l ↦ by
        ext (c' | d') <;> rfl
      have h1 := hconj_e (T * A * T⁻¹) (T *ᵥ fun a ↦ z τ (i, a)) (Sum.inr d)
      rw [hTAT, hsum_e i, Matrix.fromBlocks_mulVec, Sum.elim_inr, Matrix.zero_mulVec,
        zero_add] at h1
      have h2 : ∀ l : Fin N, ((T * (B * K) * T⁻¹) *ᵥ (T *ᵥ fun a ↦ z τ (l, a)))
          (e (Sum.inr d)) = 0 := fun l ↦ by
        rw [hconj_e, hTBKT, hsum_e l, Matrix.fromBlocks_mulVec]; simp
      rw [Pi.sub_apply, Finset.sum_apply]
      simp_rw [Pi.smul_apply, smul_eq_mul, h2, mul_zero, Finset.sum_const_zero, sub_zero]
      rw [h1, Sum.elim_comp_inr]
    have hzc0_bd : ‖WithLp.toLp 2 (zc 0)‖ ≤ ‖T‖ * ‖WithLp.toLp 2 (z 0)‖ :=
      block_proj_toLp_le T (z 0) (fun c ↦ e (Sum.inl c)) (e.injective.comp Sum.inl_injective)
    have hzu0_bd : ‖WithLp.toLp 2 (zu 0)‖ ≤ ‖T‖ * ‖WithLp.toLp 2 (z 0)‖ :=
      block_proj_toLp_le T (z 0) (fun d ↦ e (Sum.inr d)) (e.injective.comp Sum.inr_injective)
    have hzu_bd : ∀ s : ℝ, 0 ≤ s →
        ‖WithLp.toLp 2 (zu s)‖ ≤ Ku * ‖T‖ * ‖WithLp.toLp 2 (z 0)‖ * Real.exp (-γ * s) := by
      intro s hs
      have hraw : ‖WithLp.toLp 2 (zu s)‖ ≤ Ku * Real.exp (-γ * s) * ‖WithLp.toLp 2 (zu 0)‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [norm_toLp_prod_sq, mul_pow, norm_toLp_prod_sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hzu_slice i s hs, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_toLp_mulVec_le _ _).trans
          (mul_le_mul_of_nonneg_right (hAu_decay s hs) (norm_nonneg _))) 2
      exact hraw.trans ((mul_le_mul_of_nonneg_left hzu0_bd (by positivity)).trans_eq (by ring))
    let Cu : ℝ := ‖A12‖ * (Ku * ‖T‖ * ‖WithLp.toLp 2 (z 0)‖)
    have hCu_nn : 0 ≤ Cu := by dsimp [Cu]; positivity
    have hu_bd : ∀ s : ℝ, 0 ≤ s → ‖WithLp.toLp 2 (u s)‖ ≤ Cu * Real.exp (-γ * s) := fun s hs ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [norm_toLp_prod_sq, mul_pow, ← Real.exp_nat_mul]
      calc ∑ i : Fin N, ‖WithLp.toLp 2 (fun c ↦ u s (i, c))‖ ^ 2
          ≤ ∑ i : Fin N, (‖A12‖ * ‖WithLp.toLp 2 (fun d ↦ zu s (i, d))‖) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            exact norm_toLp_mulVec_le A12 (fun d ↦ zu s (i, d))
        _ = ‖A12‖ ^ 2 * ‖WithLp.toLp 2 (zu s)‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum, ← norm_toLp_prod_sq]
        _ ≤ ‖A12‖ ^ 2 * (Ku * ‖T‖ * ‖WithLp.toLp 2 (z 0)‖ * Real.exp (-γ * s)) ^ 2 := by
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hzu_bd s hs) 2)
              (sq_nonneg _)
        _ = Cu ^ 2 * Real.exp (↑2 * (-γ * s)) := by
            dsimp only [Cu]; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    have hzc_bd : ‖WithLp.toLp 2 (zc t)‖ ≤
        Mf * (‖T‖ + ‖A12‖ * Ku * ‖T‖) * Real.exp (-ϱf * t) * ‖WithLp.toLp 2 (z 0)‖ := by
      refine (hforced hCu_nn hu_cont hu_bd hzc_sol t ht).trans ?_
      have hamp : ‖WithLp.toLp 2 (zc 0)‖ + Cu ≤
          (‖T‖ + ‖A12‖ * Ku * ‖T‖) * ‖WithLp.toLp 2 (z 0)‖ := by
        dsimp only [Cu]; linarith
      calc Mf * (‖WithLp.toLp 2 (zc 0)‖ + Cu) * Real.exp (-ϱf * t)
          ≤ Mf * ((‖T‖ + ‖A12‖ * Ku * ‖T‖) * ‖WithLp.toLp 2 (z 0)‖) * Real.exp (-ϱf * t) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hamp hMf_pos.le) (Real.exp_pos _).le
        _ = Mf * (‖T‖ + ‖A12‖ * Ku * ‖T‖) * Real.exp (-ϱf * t) * ‖WithLp.toLp 2 (z 0)‖ := by
            ring
    have hz_recon : ‖WithLp.toLp 2 (z t)‖ ≤
        ‖T⁻¹‖ * (‖WithLp.toLp 2 (zc t)‖ + ‖WithLp.toLp 2 (zu t)‖) := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [norm_toLp_prod_sq, mul_pow]
      have hslice_recon : ∀ i : Fin N, ‖WithLp.toLp 2 (fun a ↦ z t (i, a))‖ ^ 2 ≤
          ‖T⁻¹‖ ^ 2 * (‖WithLp.toLp 2 (fun c ↦ zc t (i, c))‖ ^ 2 +
            ‖WithLp.toLp 2 (fun d ↦ zu t (i, d))‖ ^ 2) := fun i ↦ by
        let w : Fin nc ⊕ Fin (n - nc) → ℝ :=
          Sum.elim (fun c ↦ zc t (i, c)) (fun d ↦ zu t (i, d))
        have hzeq : (fun a ↦ z t (i, a)) = T⁻¹ *ᵥ (w ∘ e.symm) := by
          have hwe : ∀ q, w q = (T *ᵥ fun a ↦ z t (i, a)) (e q) := fun q ↦ by cases q <;> rfl
          have hw : w ∘ e.symm = T *ᵥ fun a ↦ z t (i, a) := by
            ext a; rw [Function.comp_apply, hwe, e.apply_symm_apply]
          rw [hw, Matrix.mulVec_mulVec, hTinvT, Matrix.one_mulVec]
        have hw_norm : ‖WithLp.toLp 2 (w ∘ e.symm)‖ ^ 2 =
            ‖WithLp.toLp 2 (fun c ↦ zc t (i, c))‖ ^ 2 +
              ‖WithLp.toLp 2 (fun d ↦ zu t (i, d))‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, Function.comp_apply]
          rw [e.symm.sum_comp fun q ↦ ‖w q‖ ^ 2, Fintype.sum_sum_type]
          rfl
        rw [hzeq, ← hw_norm, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_mulVec_le T⁻¹ (w ∘ e.symm)) 2
      calc ∑ i : Fin N, ‖WithLp.toLp 2 (fun a ↦ z t (i, a))‖ ^ 2
          ≤ ∑ i : Fin N, ‖T⁻¹‖ ^ 2 * (‖WithLp.toLp 2 (fun c ↦ zc t (i, c))‖ ^ 2 +
              ‖WithLp.toLp 2 (fun d ↦ zu t (i, d))‖ ^ 2) := Finset.sum_le_sum fun i _ ↦
            hslice_recon i
        _ = ‖T⁻¹‖ ^ 2 * (‖WithLp.toLp 2 (zc t)‖ ^ 2 + ‖WithLp.toLp 2 (zu t)‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← norm_toLp_prod_sq,
              ← norm_toLp_prod_sq]
        _ ≤ ‖T⁻¹‖ ^ 2 * (‖WithLp.toLp 2 (zc t)‖ + ‖WithLp.toLp 2 (zu t)‖) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            nlinarith [norm_nonneg (WithLp.toLp 2 (zc t)), norm_nonneg (WithLp.toLp 2 (zu t))]
    have hexp1 : Real.exp (-ϱf * t) ≤ Real.exp (-ϱ * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left ϱf γ])
    have hexp2 : Real.exp (-γ * t) ≤ Real.exp (-ϱ * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right ϱf γ])
    have hzu_t := (hzu_bd t ht).trans (mul_le_mul_of_nonneg_left hexp2 (by positivity))
    have hzc_t := hzc_bd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp1 (by positivity)) (norm_nonneg _))
    calc ‖WithLp.toLp 2 (z t)‖
        ≤ ‖T⁻¹‖ * (‖WithLp.toLp 2 (zc t)‖ + ‖WithLp.toLp 2 (zu t)‖) := hz_recon
      _ ≤ ‖T⁻¹‖ * (Mf * (‖T‖ + ‖A12‖ * Ku * ‖T‖) * Real.exp (-ϱ * t) * ‖WithLp.toLp 2 (z 0)‖ +
            Ku * ‖T‖ * ‖WithLp.toLp 2 (z 0)‖ * Real.exp (-ϱ * t)) :=
          mul_le_mul_of_nonneg_left (add_le_add hzc_t hzu_t) (norm_nonneg _)
      _ = (‖T⁻¹‖ * (Mf * (‖T‖ + ‖A12‖ * Ku * ‖T‖) + Ku * ‖T‖)) *
            Real.exp (-ϱ * t) * ‖WithLp.toLp 2 (z 0)‖ := by ring
      _ ≤ M * Real.exp (-ϱ * t) * ‖WithLp.toLp 2 (z 0)‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
            (Real.exp_pos _).le) (norm_nonneg _)
          dsimp only [M]; linarith

/-- **2D stabilizable-but-uncontrollable consensus witness:** On the two-follower alternating
switching network with dwell time `τ = -Real.log (3 / 4) / 2 > 0`, the coupled upper-triangular
exponentially unstable pair `A = [[1/2, 1], [0, -1]]`, `B = [1; 0]` is not controllable, yet is
continuously stabilizable, satisfies `A.spectralAbscissa = 1 / 2 < -Real.log (3 / 4) / (2 * τ)`,
and solves the leader-following consensus problem. -/
theorem exists_stabilizable_uncontrollable_consensus_witness :
    let τ : ℝ := -Real.log (3 / 4) / 2
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 / 2 : ℝ) else
        if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then -1 else 0
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    0 < τ ∧
      ¬ Matrix.IsControllable A B ∧
      Matrix.IsContinuousStabilizable A B ∧
      A.spectralAbscissa = 1 / 2 ∧
      A.spectralAbscissa < -Real.log (3 / 4) / (2 * τ) ∧
      IsSolvableConsensusProblem twoFollowerNetwork (twoFollowerScaledSignal τ) A B := by
  intro τ A B
  have hτ : 0 < τ := by
    have hlog : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
    dsimp [τ]; linarith
  have hnot_ctrl : ¬ Matrix.IsControllable A B := by
    intro hctrl
    have hpow_row : ∀ (k : ℕ) (j : Fin 1), (A ^ k * B) 1 j = 0 := fun k j ↦ by
      induction k with
      | zero => simp [B]
      | succ k ih =>
        rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two]
        have h10 : A 1 0 = 0 := by simp [A]
        rw [h10, zero_mul, zero_add, ih, mul_zero]
    have hmem : Pi.single (1 : Fin 2) (1 : ℝ) ∈ Matrix.reachableSubmodule A B := by
      rw [Matrix.isControllable_iff.mp hctrl]; trivial
    rw [Matrix.reachableSubmodule_def] at hmem
    have hzero : ∀ v ∈ ⨆ k : ℕ, LinearMap.range (A ^ k * B).mulVecLin, v 1 = 0 := fun v hv ↦ by
      refine Submodule.iSup_induction (motive := fun x ↦ x 1 = 0) _ hv
        (fun k y ⟨w, hw⟩ ↦ ?_) rfl (fun _ _ hx hy ↦ by simp [hx, hy])
      rw [← hw]
      change ((A ^ k * B) *ᵥ w) 1 = 0
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_zero]
      intro j _; simp [hpow_row k j]
    have h1 := hzero _ hmem
    simp at h1
  have hstab : Matrix.IsContinuousStabilizable A B := by
    rw [Matrix.isContinuousStabilizable_iff]
    let F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (-3 / 2 : ℝ) else 0
    refine ⟨F, (Matrix.isHurwitzStable_fin_two_iff _).mpr ⟨?_, ?_⟩⟩
    · simp [A, B, F, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · simp [A, B, F, Matrix.det_fin_two, Matrix.mul_apply]; norm_num
  have haeval_A : ∀ z : ℂ, Polynomial.aeval z A.charpoly = (z - (1 / 2 : ℂ)) * (z + 1) :=
      fun z ↦ by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly,
      Matrix.det_fin_two]
    simp [A, Matrix.scalar_apply]
  have hmax_re : A.spectralAbscissa = 1 / 2 := by
    apply le_antisymm
    · obtain ⟨z, hz_spec, hre⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa A
      have hz := (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero A z).mp hz_spec
      have hmul : (z - (1 / 2 : ℂ)) * (z + 1) = 0 := (haeval_A z).symm.trans hz
      rcases mul_eq_zero.mp hmul with hz1 | hz2
      · have hz_eq : z = (1 / 2 : ℂ) := sub_eq_zero.mp hz1
        rw [← hre, hz_eq]; norm_num
      · have hz_eq : z = -1 := eq_neg_of_add_eq_zero_left hz2
        rw [← hre, hz_eq]; norm_num
    · have hz1 : ((1 / 2 : ℝ) : ℂ) ∈ spectrum ℂ A.toComplex :=
        (Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero A ((1 / 2 : ℝ) : ℂ)).mpr
          (by rw [haeval_A]; norm_num)
      simpa using Matrix.re_le_spectralAbscissa hz1
  have hspec : A.spectralAbscissa < -Real.log (3 / 4) / (2 * τ) := by
    have h2τ : 2 * τ = -Real.log (3 / 4) := by dsimp [τ]; ring
    have hlog_pos : 0 < -Real.log (3 / 4) := by
      have hlog : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
      linarith
    rw [hmax_re, h2τ, div_self hlog_pos.ne']
    norm_num
  refine ⟨hτ, hnot_ctrl, hstab, hmax_re, hspec, ?_⟩
  exact remark_2_consensus_under_stabilizability (by decide) (by decide)
    twoFollowerNetwork (twoFollowerScaledSignal τ)
    (twoFollowerScaledSignal_isPiecewiseConstant hτ)
    (twoFollowerNetwork_isUndirected_scaled τ) (twoFollowerNetwork_isJointlyConnected_scaled hτ)
    A B hstab ⟨by norm_num, by norm_num⟩
    (twoFollowerScaledSignal_contraction_le_three_fourths hτ) hspec

end StabilizabilityRemark2

end Papers.arxiv_2602_07975
