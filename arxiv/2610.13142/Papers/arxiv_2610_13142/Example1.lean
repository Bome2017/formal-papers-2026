module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Inoue, Michel Mandjes, Liron
   Ravner, "Structure-Aware Online Optimization of the Age of Information with Unknown System
   Statistics", arXiv:2610.13142 (v1), https://arxiv.org/abs/2610.13142. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13142.AoIModel
public import Papers.arxiv_2610_13142.Convexity
public import PaperLib.Probability.Queueing.LindleyRecursion
public import PaperLib.Probability.StochasticApproximation.ProjectedRobbinsMonro
public import TauCeti.Probability.Moments.SampleMean

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Example 1 (Part I): FCFS Lindley Inversion, Parameter Space, Estimator, and Lemma 3

This module formalizes the pathwise Lindley inversion, compact parameter space, truncated
parameter estimator, and uniform gradient Lipschitz continuity for Example 1 of the
structure-aware Age of Information (AoI) online optimization framework under standard Lean
axioms:

* **Lindley inversion and non-overtaking informative packets**:
  pathwise system delay `fcfsDelay`, service-time recovery `fcfsRecoveredService_eq`, strictly
  increasing reception times when service times are positive, and informative-packet
  identifications with the full packet stream.
* **Compact parameter space, sample vector, and truncated estimator**:
  uniform derivative envelope `fcfsParamBound`, compact hyperrectangle `fcfsParamSpace`,
  `fcfsTrueParam` inclusion, unbiasedness and $L^2$ integrability of `fcfsObsVec`, raw average
  `fcfsRawEstimator`, and clamped estimator `fcfsTruncEstimator`.
* **Uniform Lipschitz continuity (Lemma 3)**:
  joint continuity `continuousOn_uncurry_fcfsGrad` and uniform Lipschitz bound `fcfs_g_lip`.

## Source correspondence

* `arXiv:2610.13142v1`, Section II-C (Example 1), Section IV-A, and Appendix C.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_13142

/-! ### Internal Euclidean and Exponential Envelope Helpers -/

private lemma norm_fin4_le_sum_abs (v : EuclideanSpace ℝ (Fin 4)) :
    ‖v‖ ≤ |v 0| + |v 1| + |v 2| + |v 3| := by
  have hsq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1| + |v 2| + |v 3|) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← sq_abs (v 0), ← sq_abs (v 1), ← sq_abs (v 2), ← sq_abs (v 3)]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2), abs_nonneg (v 3)]
  have hnonneg : 0 ≤ |v 0| + |v 1| + |v 2| + |v 3| := by positivity
  by_contra! hlt
  nlinarith [hnonneg.trans hlt.le]

private lemma abs_coord_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma finiteMean_coord {d n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (TauCeti.finiteMean ℝ z) j = TauCeti.finiteMean ℝ (fun i ↦ z i j) := by
  simp only [TauCeti.finiteMean_eq_inv_smul_sum, PiLp.smul_apply, smul_eq_mul]
  congr 1; change (∑ i : Fin n, z i).ofLp j = ∑ i : Fin n, (z i).ofLp j; simp

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ Ma Mb La Lb r : ℝ}
    (ha₁ : |a₁| ≤ Ma) (hb₂ : |b₂| ≤ Mb) (hMa : 0 ≤ Ma)
    (ha : |a₁ - a₂| ≤ La * r) (hb : |b₁ - b₂| ≤ Lb * r) :
    |a₁ * b₁ - a₂ * b₂| ≤ (Ma * Lb + Mb * La) * r := by
  rw [show a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ by ring]
  calc |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂|
      ≤ |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by
        simpa only [abs_mul] using abs_add_le (a₁ * (b₁ - b₂)) ((a₁ - a₂) * b₂)
    _ ≤ Ma * (Lb * r) + (La * r) * Mb :=
        add_le_add (mul_le_mul ha₁ hb (abs_nonneg _) hMa)
          (mul_le_mul ha hb₂ (abs_nonneg _) ((abs_nonneg _).trans ha))
    _ = (Ma * Lb + Mb * La) * r := by ring

private lemma abs_inv_sub_inv_le {a b δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    |a⁻¹ - b⁻¹| ≤ δ ^ (-2 : ℤ) * |a - b| := by
  have ha_pos : 0 < a := hδ.trans_le ha
  have hb_pos : 0 < b := hδ.trans_le hb
  rw [show a⁻¹ - b⁻¹ = (b - a) / (a * b) by field_simp [ha_pos.ne', hb_pos.ne'], abs_div,
    abs_sub_comm, abs_of_pos (mul_pos ha_pos hb_pos), zpow_neg, zpow_two, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)

private lemma abs_inv_sq_sub_inv_sq_le {a b δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    |(a ^ 2)⁻¹ - (b ^ 2)⁻¹| ≤ (2 / δ ^ 3) * |a - b| := by
  have ha_pos : 0 < a := hδ.trans_le ha
  have hb_pos : 0 < b := hδ.trans_le hb
  have heq : (a ^ 2)⁻¹ - (b ^ 2)⁻¹ = (1 / (a * b ^ 2) + 1 / (a ^ 2 * b)) * (b - a) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  have h1 : 1 / (a * b ^ 2) ≤ 1 / δ ^ 3 :=
    div_le_div_of_nonneg_left zero_le_one (pow_pos hδ 3)
      (by have := pow_le_pow_left₀ hδ.le hb 2; nlinarith)
  have h2 : 1 / (a ^ 2 * b) ≤ 1 / δ ^ 3 :=
    div_le_div_of_nonneg_left zero_le_one (pow_pos hδ 3)
      (by have := pow_le_pow_left₀ hδ.le ha 2; nlinarith)
  rw [heq, abs_mul, abs_sub_comm, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right (add_le_add h1 h2) (abs_nonneg _)).trans_eq (by ring)

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hsupp : μ (Set.Iio 0) = 0) :
    ∀ᵐ u ∂μ, 0 ≤ u := by
  rwa [ae_iff, show {u : ℝ | ¬ (0 : ℝ) ≤ u} = Set.Iio 0 by ext u; simp]

private lemma mul_exp_neg_mul_le {s u : ℝ} (hs : 0 < s) :
    u * Real.exp (-(s * u)) ≤ (Real.exp 1 * s)⁻¹ := by
  have h1 : s * u * Real.exp (-(s * u)) ≤ (Real.exp 1)⁻¹ :=
    calc s * u * Real.exp (-(s * u))
        ≤ Real.exp (s * u - 1) * Real.exp (-(s * u)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (s * u - 1)])
            (Real.exp_nonneg _)
      _ = (Real.exp 1)⁻¹ := by
          rw [← Real.exp_add, show s * u - 1 + -(s * u) = -1 by ring, Real.exp_neg]
  have hdiv : (s * (u * Real.exp (-(s * u)))) / s ≤ (Real.exp 1)⁻¹ / s := by
    simpa only [mul_assoc] using div_le_div_of_nonneg_right h1 hs.le
  simpa only [mul_div_cancel_left₀ _ hs.ne', div_eq_mul_inv, mul_inv, mul_comm] using hdiv

/-! ### Lindley Inversion and Non-Overtaking Informative Packets -/

/-- End-to-end system delay $D_n = W_n + H_n$ of packet $n$ in a dedicated FCFS single-server
queue with initial wait $w_0$, service times $H_n$, and inter-generation intervals $G_{n+1}$. -/
noncomputable def fcfsDelay (w₀ : ℝ) (H G : ℕ → ℝ) (n : ℕ) : ℝ :=
  ProbabilityTheory.lindleyWait w₀ H (fun j ↦ G (j + 1)) n + H n

/-- Unapplied characterization of `fcfsDelay`. -/
theorem fcfsDelay_def (w₀ : ℝ) (H G : ℕ → ℝ) :
    fcfsDelay w₀ H G =
      fun n ↦ ProbabilityTheory.lindleyWait w₀ H (fun j ↦ G (j + 1)) n + H n := by rfl

/-- Pointwise evaluation of `fcfsDelay`. -/
@[simp] theorem fcfsDelay_apply (w₀ : ℝ) (H G : ℕ → ℝ) (n : ℕ) :
    fcfsDelay w₀ H G n =
      ProbabilityTheory.lindleyWait w₀ H (fun j ↦ G (j + 1)) n + H n := by rfl

/-- Initial delay $D_0 = w_0 + H_0$ in the dedicated FCFS queue. -/
theorem fcfsDelay_zero (w₀ : ℝ) (H G : ℕ → ℝ) :
    fcfsDelay w₀ H G 0 = w₀ + H 0 := by
  rw [fcfsDelay_apply, ProbabilityTheory.lindleyWait_zero]

/-- One-step delay recursion $D_{n+1} = \max(D_n - G_{n+1}, 0) + H_{n+1}$ in the FCFS queue. -/
theorem fcfsDelay_succ (w₀ : ℝ) (H G : ℕ → ℝ) (n : ℕ) :
    fcfsDelay w₀ H G (n + 1) = max (fcfsDelay w₀ H G n - G (n + 1)) 0 + H (n + 1) := by
  rw [fcfsDelay_apply, ProbabilityTheory.lindleyWait_succ, max_comm, fcfsDelay_apply]

/-- Nonnegativity of `fcfsDelay w₀ H G n` when `0 ≤ w₀` and all service times are nonnegative. -/
theorem fcfsDelay_nonneg {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {H : ℕ → ℝ} (hH : ∀ n, 0 ≤ H n) (G : ℕ → ℝ)
    (n : ℕ) : 0 ≤ fcfsDelay w₀ H G n :=
  add_nonneg (ProbabilityTheory.lindleyWait_nonneg hw₀ H (fun j ↦ G (j + 1)) n) (hH n)

/-- Service-time recovery $D_{n+1} - \max\{D_n - G_{n+1}, 0\}$ from observed system delays $D_n$
and inter-generation times $G_{n+1}$ by inverting the FCFS Lindley recursion. -/
def fcfsRecoveredService (D G : ℕ → ℝ) (n : ℕ) : ℝ :=
  D (n + 1) - max (D n - G (n + 1)) 0

/-- Unapplied characterization of `fcfsRecoveredService`. -/
theorem fcfsRecoveredService_def (D G : ℕ → ℝ) :
    fcfsRecoveredService D G = fun n ↦ D (n + 1) - max (D n - G (n + 1)) 0 := by rfl

/-- Pointwise evaluation of `fcfsRecoveredService`. -/
@[simp] theorem fcfsRecoveredService_apply (D G : ℕ → ℝ) (n : ℕ) :
    fcfsRecoveredService D G n = D (n + 1) - max (D n - G (n + 1)) 0 := by rfl

/-- Exact Lindley inversion: recovering service times from FCFS delays and inter-generation
intervals yields $H_{n+1}$ for every $n \in \mathbb{N}$. -/
theorem fcfsRecoveredService_eq (w₀ : ℝ) (H G : ℕ → ℝ) (n : ℕ) :
    fcfsRecoveredService (fcfsDelay w₀ H G) G n = H (n + 1) := by
  rw [fcfsRecoveredService_apply, fcfsDelay_succ]; ring

/-- Exact inter-reception increment $\beta_{n+1} - \beta_n = H_{n+1} + \max(G_{n+1} - D_n, 0)$
in a dedicated FCFS single-server queue. -/
theorem receptionTime_fcfsDelay_succ_sub (α₀ w₀ : ℝ) (H G : ℕ → ℝ) (n : ℕ) :
    receptionTime α₀ G (fcfsDelay w₀ H G) (n + 1) -
        receptionTime α₀ G (fcfsDelay w₀ H G) n =
      H (n + 1) + max (G (n + 1) - fcfsDelay w₀ H G n) 0 := by
  rw [receptionTime_apply, receptionTime_apply, arrivalTime_succ, fcfsDelay_succ]
  rcases le_total (fcfsDelay w₀ H G n) (G (n + 1)) with hle | hge
  · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
  · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge)]; ring

/-- In a dedicated FCFS queue with strictly positive service times $H_n > 0$ ($n \ge 1$), monitor
reception times $\beta_n$ are strictly increasing (no packet overtaking). -/
theorem strictMono_fcfs_receptionTime (α₀ w₀ : ℝ) {H : ℕ → ℝ} (hH : ∀ n ≥ 1, 0 < H n)
    (G : ℕ → ℝ) :
    StrictMono (receptionTime α₀ G (fcfsDelay w₀ H G)) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hinc := receptionTime_fcfsDelay_succ_sub α₀ w₀ H G n
  have hHpos : 0 < H (n + 1) := hH (n + 1) (Nat.le_add_left 1 n)
  linarith [le_max_right (G (n + 1) - fcfsDelay w₀ H G n) 0]

/-- In a dedicated FCFS queue with positive service times, every packet is informative. -/
theorem fcfs_informativePackets_eq_univ (α₀ w₀ : ℝ) {H : ℕ → ℝ} (hH : ∀ n ≥ 1, 0 < H n)
    (G : ℕ → ℝ) :
    informativePackets (receptionTime α₀ G (fcfsDelay w₀ H G)) = Set.univ :=
  informativePackets_eq_univ_of_strictMono (strictMono_fcfs_receptionTime α₀ w₀ hH G)

/-- In the FCFS queue with positive service times, informative inter-generation times satisfy
$G_{n+1}^\dagger = G_{n+1}$. -/
theorem fcfs_informativeInterGen_succ (α₀ w₀ : ℝ) {H : ℕ → ℝ} (hH : ∀ n ≥ 1, 0 < H n)
    (G : ℕ → ℝ) (n : ℕ) :
    informativeInterGen α₀ G (fcfsDelay w₀ H G) (n + 1) = G (n + 1) :=
  informativeInterGen_succ_of_strictMono (strictMono_fcfs_receptionTime α₀ w₀ hH G) n

/-- In the FCFS queue with positive service times, informative packet delays satisfy
$D_n^\dagger = D_n$. -/
theorem fcfs_informativeDelay (α₀ w₀ : ℝ) {H : ℕ → ℝ} (hH : ∀ n ≥ 1, 0 < H n)
    (G : ℕ → ℝ) (n : ℕ) :
    informativeDelay α₀ G (fcfsDelay w₀ H G) n = fcfsDelay w₀ H G n :=
  informativeDelay_of_strictMono (strictMono_fcfs_receptionTime α₀ w₀ hH G) n

/-- Recovering service times from informative delays and inter-generation intervals yields
$H_{n+1}$. -/
theorem fcfs_informativeRecoveredService_eq (α₀ w₀ : ℝ) {H : ℕ → ℝ} (hH : ∀ n ≥ 1, 0 < H n)
    (G : ℕ → ℝ) (n : ℕ) :
    fcfsRecoveredService (informativeDelay α₀ G (fcfsDelay w₀ H G))
      (informativeInterGen α₀ G (fcfsDelay w₀ H G)) n = H (n + 1) := by
  rw [fcfsRecoveredService_apply, fcfs_informativeDelay α₀ w₀ hH G n,
    fcfs_informativeDelay α₀ w₀ hH G (n + 1), fcfs_informativeInterGen_succ α₀ w₀ hH G n,
    ← fcfsRecoveredService_apply, fcfsRecoveredService_eq]

/-! ### Compact Parameter Space $\Theta_\epsilon$, Sample Vector, and Truncated Estimator -/

/-- Uniform first-derivative bound $\bar{K} = \sup_{x \ge 0} x e^{-\lambda_{\min} x} =
(e\,\lambda_{\min})^{-1}$ on $[-f_H'(\lambda)]$ for $\lambda \ge \lambda_{\min} > 0$. -/
noncomputable def fcfsParamBound (lamMin : ℝ) : ℝ :=
  (Real.exp 1 * lamMin)⁻¹

/-- Unapplied characterization of `fcfsParamBound`. -/
theorem fcfsParamBound_def : fcfsParamBound = fun lamMin ↦ (Real.exp 1 * lamMin)⁻¹ := by rfl

/-- Pointwise evaluation of `fcfsParamBound`. -/
@[simp] theorem fcfsParamBound_apply (lamMin : ℝ) :
    fcfsParamBound lamMin = (Real.exp 1 * lamMin)⁻¹ := by rfl

/-- Positivity of `fcfsParamBound lamMin` whenever `0 < lamMin`. -/
theorem fcfsParamBound_pos {lamMin : ℝ} (hlamMin : 0 < lamMin) : 0 < fcfsParamBound lamMin := by
  rw [fcfsParamBound_apply]; exact inv_pos.mpr (mul_pos (Real.exp_pos 1) hlamMin)

/-- Uniform exponential-moment envelope $x e^{-\lambda_{\min} x} \le \bar{K}$ for
$\lambda_{\min} > 0$. -/
theorem mul_exp_neg_mul_le_fcfsParamBound {lamMin : ℝ} (hlamMin : 0 < lamMin) (x : ℝ) :
    x * Real.exp (-(lamMin * x)) ≤ fcfsParamBound lamMin := by
  rw [fcfsParamBound_apply]; exact mul_exp_neg_mul_le hlamMin

/-- Compact hyperrectangle parameter space
$\Theta_\epsilon = [0, 1/\lambda_{\max} - \epsilon] \times [0, K - \epsilon] \times
[\epsilon, 1] \times [-\bar{K}, 0] \subseteq \mathbb{R}^4$ for Example 1. -/
noncomputable def fcfsParamSpace (lamMin lamMax K ε : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {θ | θ 0 ∈ Set.Icc 0 (lamMax⁻¹ - ε) ∧ θ 1 ∈ Set.Icc 0 (K - ε) ∧
    θ 2 ∈ Set.Icc ε 1 ∧ θ 3 ∈ Set.Icc (-fcfsParamBound lamMin) 0}

/-- Unapplied characterization of `fcfsParamSpace`. -/
theorem fcfsParamSpace_def (lamMin lamMax K ε : ℝ) :
    fcfsParamSpace lamMin lamMax K ε =
      {θ | θ 0 ∈ Set.Icc 0 (lamMax⁻¹ - ε) ∧ θ 1 ∈ Set.Icc 0 (K - ε) ∧
        θ 2 ∈ Set.Icc ε 1 ∧ θ 3 ∈ Set.Icc (-fcfsParamBound lamMin) 0} := by rfl

/-- Membership characterization for `fcfsParamSpace`. -/
@[simp] theorem mem_fcfsParamSpace_iff {lamMin lamMax K ε : ℝ} {θ : EuclideanSpace ℝ (Fin 4)} :
    θ ∈ fcfsParamSpace lamMin lamMax K ε ↔
      θ 0 ∈ Set.Icc 0 (lamMax⁻¹ - ε) ∧ θ 1 ∈ Set.Icc 0 (K - ε) ∧
        θ 2 ∈ Set.Icc ε 1 ∧ θ 3 ∈ Set.Icc (-fcfsParamBound lamMin) 0 := by rfl

/-- Compactness of `fcfsParamSpace lamMin lamMax K ε` in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isCompact_fcfsParamSpace (lamMin lamMax K ε : ℝ) :
    IsCompact (fcfsParamSpace lamMin lamMax K ε) := by
  let M : ℝ := |lamMax⁻¹ - ε| + |K - ε| + max |ε| 1 + |fcfsParamBound lamMin|
  have hclosed : IsClosed (fcfsParamSpace lamMin lamMax K ε) := by
    rw [fcfsParamSpace_def, show {θ : EuclideanSpace ℝ (Fin 4) |
        θ 0 ∈ Set.Icc 0 (lamMax⁻¹ - ε) ∧ θ 1 ∈ Set.Icc 0 (K - ε) ∧
          θ 2 ∈ Set.Icc ε 1 ∧ θ 3 ∈ Set.Icc (-fcfsParamBound lamMin) 0} =
        ((fun θ : EuclideanSpace ℝ (Fin 4) ↦ θ 0) ⁻¹' Set.Icc 0 (lamMax⁻¹ - ε) ∩
          (fun θ : EuclideanSpace ℝ (Fin 4) ↦ θ 1) ⁻¹' Set.Icc 0 (K - ε)) ∩
        ((fun θ : EuclideanSpace ℝ (Fin 4) ↦ θ 2) ⁻¹' Set.Icc ε 1 ∩
          (fun θ : EuclideanSpace ℝ (Fin 4) ↦ θ 3) ⁻¹' Set.Icc (-fcfsParamBound lamMin) 0) by
      ext θ; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, and_assoc]]
    exact ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))).inter
      ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2)).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 3)))
  refine Metric.isCompact_of_isClosed_isBounded hclosed
    (isBounded_iff_forall_norm_le.mpr ⟨M, fun θ hθ ↦ ?_⟩)
  obtain ⟨h0, h1, h2, h3⟩ := mem_fcfsParamSpace_iff.mp hθ
  have habs0 : |θ 0| ≤ |lamMax⁻¹ - ε| :=
    (abs_of_nonneg h0.1).symm ▸ h0.2.trans (le_abs_self _)
  have habs1 : |θ 1| ≤ |K - ε| := (abs_of_nonneg h1.1).symm ▸ h1.2.trans (le_abs_self _)
  have habs2 : |θ 2| ≤ max |ε| 1 := by
    rcases le_or_gt 0 (θ 2) with hnn | hneg
    · rw [abs_of_nonneg hnn]; exact h2.2.trans (le_max_right _ _)
    · rw [abs_of_neg hneg]; exact (neg_le_neg h2.1).trans ((neg_le_abs ε).trans (le_max_left _ _))
  have habs3 : |θ 3| ≤ |fcfsParamBound lamMin| := by
    rw [abs_of_nonpos h3.2]; exact (neg_le_neg h3.1).trans (by rw [neg_neg]; exact le_abs_self _)
  exact (norm_fin4_le_sum_abs θ).trans (by dsimp only [M]; linarith)

/-- True parameter vector `fcfsTrueParam μH lam` lies in `fcfsParamSpace lamMin lamMax K ε`
under $\mu_H((-\infty, 0)) = 0$, $H \in L^2(\mu_H)$, and the margin bounds
$\epsilon \le \lambda_{\max}^{-1} - \mathbb{E}[H]$,
$\epsilon \le K - \mathbb{E}[H^2]$, and $\epsilon \le f_H^*(\lambda_{\max})$. -/
theorem fcfsTrueParam_mem_fcfsParamSpace {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lamMin lamMax K ε lam : ℝ}
    (hlamMin : 0 < lamMin) (hlam : lam ∈ allowableInterval lamMin lamMax)
    (hε1 : ε ≤ lamMax⁻¹ - ∫ h, h ∂μH) (hε2 : ε ≤ K - ∫ h, h ^ 2 ∂μH)
    (hε3 : ε ≤ ProbabilityTheory.serviceLaplace μH lamMax) :
    fcfsTrueParam μH lam ∈ fcfsParamSpace lamMin lamMax K ε := by
  obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp hlam
  have hpos : 0 < lam := hlamMin.trans_le hl
  have hAE : ∀ᵐ u ∂μH, 0 ≤ u := ae_nonneg_of_Iio_zero hsupp
  rw [mem_fcfsParamSpace_iff, fcfsTrueParam_zero, fcfsTrueParam_one, fcfsTrueParam_two,
    fcfsTrueParam_three]
  refine ⟨⟨integral_nonneg_of_ae hAE, by linarith⟩,
    ⟨integral_nonneg fun h ↦ sq_nonneg h, by linarith⟩,
    ⟨hε3.trans (ProbabilityTheory.antitoneOn_serviceLaplace hsupp hpos.le (hpos.le.trans hu) hu),
      ProbabilityTheory.serviceLaplace_le_one hsupp hpos.le⟩, ?_, ?_⟩
  · have hInt : Integrable (fun u ↦ u * Real.exp (-(lam * u))) μH := by
      refine (hH2.integrable one_le_two).mono' (by fun_prop) ?_
      filter_upwards [hAE] with u hu0
      rw [Real.norm_of_nonneg (mul_nonneg hu0 (Real.exp_nonneg _)), id_eq]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) hu0).trans_eq
        (mul_one u)
    have hub : ∫ u, u * Real.exp (-(lam * u)) ∂μH ≤ fcfsParamBound lamMin := by
      calc ∫ u, u * Real.exp (-(lam * u)) ∂μH
          ≤ ∫ _u, fcfsParamBound lamMin ∂μH := by
            refine integral_mono_ae hInt (integrable_const _) ?_
            filter_upwards [hAE] with u hu0
            exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hu0).trans
              (mul_exp_neg_mul_le_fcfsParamBound hlamMin u)
        _ = fcfsParamBound lamMin := by simp
    rw [ProbabilityTheory.serviceLaplaceDeriv1_apply]; linarith
  · rw [ProbabilityTheory.serviceLaplaceDeriv1_apply]
    have hnn : 0 ≤ ∫ u, u * Real.exp (-(lam * u)) ∂μH := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hAE] with u hu0 using mul_nonneg hu0 (Real.exp_pos _).le
    linarith

/-- Single-packet observation vector $(h, h^2, e^{-\lambda h}, -h e^{-\lambda h}) \in
\mathbb{R}^4$ for Example 1. -/
noncomputable def fcfsObsVec (lam h : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![h, h ^ 2, Real.exp (-(lam * h)), -h * Real.exp (-(lam * h))]

/-- Unapplied characterization of `fcfsObsVec`. -/
theorem fcfsObsVec_def :
    fcfsObsVec = fun lam h ↦
      WithLp.toLp 2 ![h, h ^ 2, Real.exp (-(lam * h)), -h * Real.exp (-(lam * h))] := by rfl

@[simp] theorem fcfsObsVec_zero (lam h : ℝ) : fcfsObsVec lam h 0 = h := by rfl
@[simp] theorem fcfsObsVec_one (lam h : ℝ) : fcfsObsVec lam h 1 = h ^ 2 := by rfl
@[simp] theorem fcfsObsVec_two (lam h : ℝ) :
    fcfsObsVec lam h 2 = Real.exp (-(lam * h)) := by rfl
@[simp] theorem fcfsObsVec_three (lam h : ℝ) :
    fcfsObsVec lam h 3 = -h * Real.exp (-(lam * h)) := by rfl

/-- Joint continuity of `(lam, h) ↦ fcfsObsVec lam h` on `ℝ × ℝ`. -/
theorem continuous_fcfsObsVec : Continuous (Function.uncurry fcfsObsVec) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  fin_cases j
  · exact continuous_snd
  · exact continuous_snd.pow 2
  · exact Real.continuous_exp.comp (continuous_fst.mul continuous_snd).neg
  · exact continuous_snd.neg.mul (Real.continuous_exp.comp (continuous_fst.mul continuous_snd).neg)

private lemma integrable_fcfsObsVec_of_memLp_two {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fcfsObsVec lam) μH := by
  have hMeas : Continuous (fcfsObsVec lam) :=
    continuous_fcfsObsVec.comp (continuous_const.prodMk continuous_id)
  have hDom : Integrable (fun h : ℝ ↦ 2 * |h| + h ^ 2 + 1) μH :=
    (((hH2.integrable one_le_two).abs.const_mul 2).add hH2.integrable_sq).add (integrable_const 1)
  refine hDom.mono' hMeas.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_of_Iio_zero hsupp] with h hh
  have hexp_le : Real.exp (-(lam * h)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc ‖fcfsObsVec lam h‖
      ≤ |fcfsObsVec lam h 0| + |fcfsObsVec lam h 1| +
          |fcfsObsVec lam h 2| + |fcfsObsVec lam h 3| := norm_fin4_le_sum_abs _
    _ = |h| + h ^ 2 + Real.exp (-(lam * h)) + |h| * Real.exp (-(lam * h)) := by
        simp only [fcfsObsVec_zero, fcfsObsVec_one, fcfsObsVec_two, fcfsObsVec_three,
          abs_pow, sq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    _ ≤ |h| + h ^ 2 + 1 + |h| * 1 := by gcongr
    _ = 2 * |h| + h ^ 2 + 1 := by ring

/-- Unbiasedness of `fcfsObsVec` under $\mu_H$ when $\mu_H((-\infty, 0)) = 0$, $H \in L^2(\mu_H)$,
and $\lambda \ge 0$. -/
theorem integral_fcfsObsVec_eq_trueParam {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ h, (fcfsObsVec lam h) 0 ∂μH = ∫ h, h ∂μH ∧
      ∫ h, (fcfsObsVec lam h) 1 ∂μH = ∫ h, h ^ 2 ∂μH ∧
      ∫ h, (fcfsObsVec lam h) 2 ∂μH = ProbabilityTheory.serviceLaplace μH lam ∧
      ∫ h, (fcfsObsVec lam h) 3 ∂μH = ProbabilityTheory.serviceLaplaceDeriv1 μH lam ∧
      ∫ h, fcfsObsVec lam h ∂μH = fcfsTrueParam μH lam := by
  have hIntVec := integrable_fcfsObsVec_of_memLp_two hsupp hH2 hlam
  let pr0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let pr2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 2
  let pr3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 3
  have h0 : ∫ h, (fcfsObsVec lam h) 0 ∂μH = ∫ h, h ∂μH := by simp only [fcfsObsVec_zero]
  have h1 : ∫ h, (fcfsObsVec lam h) 1 ∂μH = ∫ h, h ^ 2 ∂μH := by simp only [fcfsObsVec_one]
  have h2 : ∫ h, (fcfsObsVec lam h) 2 ∂μH = ProbabilityTheory.serviceLaplace μH lam := by
    rw [ProbabilityTheory.serviceLaplace_apply]; simp only [fcfsObsVec_two]
  have h3 : ∫ h, (fcfsObsVec lam h) 3 ∂μH = ProbabilityTheory.serviceLaplaceDeriv1 μH lam := by
    rw [ProbabilityTheory.serviceLaplaceDeriv1_apply, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    simp only [fcfsObsVec_three]; ring
  refine ⟨h0, h1, h2, h3, ?_⟩
  ext j
  fin_cases j
  · exact (pr0.integral_comp_comm hIntVec).symm.trans (h0.trans (fcfsTrueParam_zero μH lam).symm)
  · exact (pr1.integral_comp_comm hIntVec).symm.trans (h1.trans (fcfsTrueParam_one μH lam).symm)
  · exact (pr2.integral_comp_comm hIntVec).symm.trans (h2.trans (fcfsTrueParam_two μH lam).symm)
  · exact (pr3.integral_comp_comm hIntVec).symm.trans (h3.trans (fcfsTrueParam_three μH lam).symm)

private lemma integrable_pow_four_of_memLp_four {μH : Measure ℝ} (hH4 : MemLp id 4 μH) :
    Integrable (fun h : ℝ ↦ h ^ 4) μH := by
  have h4 := hH4.integrable_norm_pow (by norm_num)
  simpa only [id_eq, Real.norm_eq_abs, show ∀ x : ℝ, |x| ^ 4 = x ^ 4 by
    intro x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] using h4

/-- Square-integrability of `fcfsObsVec lam` under $\mu_H$ whenever $H \in L^4(\mu_H)$,
$\mu_H((-\infty, 0)) = 0$, and $\lambda \ge 0$. -/
theorem memLp_two_fcfsObsVec {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 ≤ lam) :
    MemLp (fcfsObsVec lam) 2 μH := by
  have hMeas : Continuous (fcfsObsVec lam) :=
    continuous_fcfsObsVec.comp (continuous_const.prodMk continuous_id)
  have hH2 : MemLp id 2 μH := hH4.mono_exponent (by norm_num)
  have hDom : Integrable (fun h : ℝ ↦ 2 * h ^ 2 + h ^ 4 + 1) μH :=
    ((hH2.integrable_sq.const_mul 2).add (integrable_pow_four_of_memLp_four hH4)).add
      (integrable_const 1)
  refine (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).mpr
    (hDom.mono' (hMeas.norm.pow 2).aestronglyMeasurable ?_)
  filter_upwards [ae_nonneg_of_Iio_zero hsupp] with h hh
  have hexp_le : Real.exp (-(lam * h)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_nn : 0 ≤ Real.exp (-(lam * h)) := (Real.exp_pos _).le
  have hexp_sq : Real.exp (-(lam * h)) ^ 2 ≤ 1 := by nlinarith
  have hsq : ‖fcfsObsVec lam h‖ ^ 2 ≤ 2 * h ^ 2 + h ^ 4 + 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs, fcfsObsVec_zero, fcfsObsVec_one, fcfsObsVec_two,
      fcfsObsVec_three]
    have h4 : (h ^ 2) ^ 2 = h ^ 4 := by ring
    have h3 : (-h * Real.exp (-(lam * h))) ^ 2 = h ^ 2 * Real.exp (-(lam * h)) ^ 2 := by ring
    have h3le : h ^ 2 * Real.exp (-(lam * h)) ^ 2 ≤ h ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hexp_sq (sq_nonneg h)
    linarith
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq

/-- Raw empirical sample-mean estimator
$\frac{1}{n}\sum_{i=1}^n (H_i, H_i^2, e^{-\lambda H_i}, -H_i e^{-\lambda H_i})$ for Example 1. -/
noncomputable def fcfsRawEstimator (lam : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  TauCeti.finiteMean ℝ (fun i : Fin n ↦ fcfsObsVec lam (H i))

/-- Unapplied characterization of `fcfsRawEstimator`. -/
theorem fcfsRawEstimator_def (lam : ℝ) {n : ℕ} :
    fcfsRawEstimator lam (n := n) =
      fun H ↦ TauCeti.finiteMean ℝ (fun i : Fin n ↦ fcfsObsVec lam (H i)) := by rfl

/-- Pointwise evaluation of `fcfsRawEstimator`. -/
@[simp] theorem fcfsRawEstimator_apply (lam : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    fcfsRawEstimator lam H = TauCeti.finiteMean ℝ (fun i : Fin n ↦ fcfsObsVec lam (H i)) := by rfl

/-- Coordinate characterization of `fcfsRawEstimator`. -/
theorem fcfsRawEstimator_coord (lam : ℝ) {n : ℕ} (H : Fin n → ℝ) (j : Fin 4) :
    fcfsRawEstimator lam H j =
      TauCeti.finiteMean ℝ (fun i : Fin n ↦ fcfsObsVec lam (H i) j) := by
  rw [fcfsRawEstimator_apply, finiteMean_coord]

/-- Truncated empirical estimator $\hat{\theta}$ clamping `fcfsRawEstimator` onto
`fcfsParamSpace lamMin lamMax K ε`. -/
noncomputable def fcfsTruncEstimator (lamMin lamMax K ε lam : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    ProbabilityTheory.projIcc 0 (lamMax⁻¹ - ε) (fcfsRawEstimator lam H 0),
    ProbabilityTheory.projIcc 0 (K - ε) (fcfsRawEstimator lam H 1),
    ProbabilityTheory.projIcc ε 1 (fcfsRawEstimator lam H 2),
    ProbabilityTheory.projIcc (-fcfsParamBound lamMin) 0 (fcfsRawEstimator lam H 3)]

/-- Unapplied characterization of `fcfsTruncEstimator`. -/
theorem fcfsTruncEstimator_def (lamMin lamMax K ε lam : ℝ) {n : ℕ} :
    fcfsTruncEstimator lamMin lamMax K ε lam (n := n) = fun H ↦ WithLp.toLp 2 ![
      ProbabilityTheory.projIcc 0 (lamMax⁻¹ - ε) (fcfsRawEstimator lam H 0),
      ProbabilityTheory.projIcc 0 (K - ε) (fcfsRawEstimator lam H 1),
      ProbabilityTheory.projIcc ε 1 (fcfsRawEstimator lam H 2),
      ProbabilityTheory.projIcc (-fcfsParamBound lamMin) 0
        (fcfsRawEstimator lam H 3)] := by rfl

@[simp] theorem fcfsTruncEstimator_zero (lamMin lamMax K ε lam : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    fcfsTruncEstimator lamMin lamMax K ε lam H 0 =
      ProbabilityTheory.projIcc 0 (lamMax⁻¹ - ε) (fcfsRawEstimator lam H 0) := by rfl
@[simp] theorem fcfsTruncEstimator_one (lamMin lamMax K ε lam : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    fcfsTruncEstimator lamMin lamMax K ε lam H 1 =
      ProbabilityTheory.projIcc 0 (K - ε) (fcfsRawEstimator lam H 1) := by rfl
@[simp] theorem fcfsTruncEstimator_two (lamMin lamMax K ε lam : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    fcfsTruncEstimator lamMin lamMax K ε lam H 2 =
      ProbabilityTheory.projIcc ε 1 (fcfsRawEstimator lam H 2) := by rfl
@[simp] theorem fcfsTruncEstimator_three (lamMin lamMax K ε lam : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    fcfsTruncEstimator lamMin lamMax K ε lam H 3 =
      ProbabilityTheory.projIcc (-fcfsParamBound lamMin) 0 (fcfsRawEstimator lam H 3) := by rfl

/-- Joint continuity of `(lam, H) ↦ fcfsTruncEstimator lamMin lamMax K ε lam H` on
`ℝ × (Fin n → ℝ)`. -/
theorem continuous_fcfsTruncEstimator_prod (lamMin lamMax K ε : ℝ) (n : ℕ) :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦
      fcfsTruncEstimator lamMin lamMax K ε p.1 p.2) := by
  have hObs : ∀ i : Fin n, Continuous (fun p : ℝ × (Fin n → ℝ) ↦
      fcfsObsVec p.1 (p.2 i)) := fun i ↦
    continuous_fcfsObsVec.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  have hRaw : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ fcfsRawEstimator p.1 p.2) := by
    rw [show (fun p : ℝ × (Fin n → ℝ) ↦ fcfsRawEstimator p.1 p.2) =
      fun p ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, fcfsObsVec p.1 (p.2 i) by
      ext p; simp [fcfsRawEstimator_apply, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]]
    exact (continuous_finsetSum Finset.univ fun i _ ↦ hObs i).const_smul (n : ℝ)⁻¹
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  fin_cases j
  · exact (ProbabilityTheory.lipschitzWith_one_projIcc 0 (lamMax⁻¹ - ε)).continuous.comp
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp hRaw)
  · exact (ProbabilityTheory.lipschitzWith_one_projIcc 0 (K - ε)).continuous.comp
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp hRaw)
  · exact (ProbabilityTheory.lipschitzWith_one_projIcc ε 1).continuous.comp
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2).comp hRaw)
  · exact (ProbabilityTheory.lipschitzWith_one_projIcc
      (-fcfsParamBound lamMin) 0).continuous.comp
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 3).comp hRaw)

/-- `fcfsTruncEstimator` always takes values in `fcfsParamSpace lamMin lamMax K ε` whenever
$0 < \lambda_{\min}$, $0 < \lambda_{\max}$, $0 < \epsilon$, and the parameter-box bounds
hold. -/
theorem fcfsTruncEstimator_mem_fcfsParamSpace {lamMin lamMax K ε : ℝ} (hlamMin : 0 < lamMin)
    (_hlamMax : 0 < lamMax) (_hε : 0 < ε) (hε1 : 0 ≤ lamMax⁻¹ - ε) (hε2 : 0 ≤ K - ε)
    (hε3 : ε ≤ 1) (lam : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    fcfsTruncEstimator lamMin lamMax K ε lam H ∈ fcfsParamSpace lamMin lamMax K ε := by
  rw [mem_fcfsParamSpace_iff, fcfsTruncEstimator_zero, fcfsTruncEstimator_one,
    fcfsTruncEstimator_two, fcfsTruncEstimator_three]
  exact ⟨ProbabilityTheory.projIcc_mem_Icc hε1 _, ProbabilityTheory.projIcc_mem_Icc hε2 _,
    ProbabilityTheory.projIcc_mem_Icc hε3 _,
    ProbabilityTheory.projIcc_mem_Icc (neg_nonpos.mpr (fcfsParamBound_pos hlamMin).le) _⟩

/-- Whenever `0 ≤ K - ε`, the 0-indexed coordinate `1` of `fcfsTruncEstimator` agrees with
$\min\{\frac{1}{n}\sum H_i^2, K - \epsilon\}$. -/
theorem fcfsTruncEstimator_one_eq_min {lamMin lamMax K ε : ℝ} (hε2 : 0 ≤ K - ε) (lam : ℝ)
    {n : ℕ} (H : Fin n → ℝ) :
    fcfsTruncEstimator lamMin lamMax K ε lam H 1 = min (fcfsRawEstimator lam H 1) (K - ε) := by
  rw [fcfsTruncEstimator_one, ProbabilityTheory.projIcc_apply, max_eq_left]
  have hnn : 0 ≤ fcfsRawEstimator lam H 1 := by
    rw [fcfsRawEstimator_coord, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ by rw [fcfsObsVec_one]; exact sq_nonneg _)
  exact le_min hnn hε2

/-- For $H_i \ge 0$ and $\lambda \ge \lambda_{\min} > 0$, the 0-indexed coordinate `3` of
`fcfsTruncEstimator` equals the untruncated sample average `fcfsRawEstimator lam H 3`. -/
theorem fcfsTruncEstimator_three_eq_raw {lamMin lamMax K ε lam : ℝ} (hlamMin : 0 < lamMin)
    (hlam : lamMin ≤ lam) {n : ℕ} {H : Fin n → ℝ} (hH : ∀ i, 0 ≤ H i) :
    fcfsTruncEstimator lamMin lamMax K ε lam H 3 = fcfsRawEstimator lam H 3 := by
  rw [fcfsTruncEstimator_three]
  refine ProbabilityTheory.projIcc_eq_self ?_
  rw [Set.mem_Icc, fcfsRawEstimator_coord, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul,
    Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, inv_zero, zero_mul, Finset.univ_eq_empty, Finset.sum_empty,
      le_refl, and_true, neg_nonpos]
    exact (fcfsParamBound_pos hlamMin).le
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlo : ∀ i : Fin n, -fcfsParamBound lamMin ≤ fcfsObsVec lam (H i) 3 := fun i ↦ by
      rw [fcfsObsVec_three]
      have h1 : H i * Real.exp (-(lam * H i)) ≤ H i * Real.exp (-(lamMin * H i)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hH i])) (hH i)
      linarith [h1.trans (mul_exp_neg_mul_le_fcfsParamBound hlamMin (H i))]
    have hhi : ∀ i : Fin n, fcfsObsVec lam (H i) 3 ≤ 0 := fun i ↦ by
      rw [fcfsObsVec_three]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hH i)) (Real.exp_pos _).le
    have hsum_lo : -(n : ℝ) * fcfsParamBound lamMin ≤ ∑ i : Fin n, fcfsObsVec lam (H i) 3 := by
      calc -(n : ℝ) * fcfsParamBound lamMin
          = ∑ _i : Fin n, -fcfsParamBound lamMin := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ i : Fin n, fcfsObsVec lam (H i) 3 := Finset.sum_le_sum fun i _ ↦ hlo i
    have hsum_hi : ∑ i : Fin n, fcfsObsVec lam (H i) 3 ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hhi i
    refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn_pos.le) hsum_hi⟩
    calc -fcfsParamBound lamMin
        = (n : ℝ)⁻¹ * (-(n : ℝ) * fcfsParamBound lamMin) := by field_simp [hn_pos.ne']
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, fcfsObsVec lam (H i) 3 :=
          mul_le_mul_of_nonneg_left hsum_lo (inv_nonneg.mpr hn_pos.le)

/-! ### Lemma 3: Joint Continuity and Uniform Lipschitz Continuity of `fcfsGrad` -/

private lemma one_sub_mul_ge_of_mem {lamMin lamMax K ε lam : ℝ}
    {θ : EuclideanSpace ℝ (Fin 4)} (hlamMin : 0 < lamMin) (hε : 0 < ε)
    (hlam : lam ∈ allowableInterval lamMin lamMax) (hθ : θ ∈ fcfsParamSpace lamMin lamMax K ε) :
    lamMin * ε ≤ 1 - lam * θ 0 := by
  obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp hlam
  obtain ⟨h0, _, _, _⟩ := mem_fcfsParamSpace_iff.mp hθ
  have hlamMax_pos : 0 < lamMax := (hlamMin.trans_le hl).trans_le hu
  have hmul : lam * θ 0 ≤ lamMax * (lamMax⁻¹ - ε) := mul_le_mul hu h0.2 h0.1 hlamMax_pos.le
  rw [mul_sub, mul_inv_cancel₀ hlamMax_pos.ne'] at hmul
  nlinarith

/-- Joint continuity of `Function.uncurry fcfsGrad` on
`allowableInterval lamMin lamMax ×ˢ fcfsParamSpace lamMin lamMax K ε` for $0 < \lambda_{\min}$
and $0 < \epsilon$. -/
theorem continuousOn_uncurry_fcfsGrad {lamMin lamMax K ε : ℝ} (hlamMin : 0 < lamMin)
    (hε : 0 < ε) :
    ContinuousOn (Function.uncurry fcfsGrad)
      (allowableInterval lamMin lamMax ×ˢ fcfsParamSpace lamMin lamMax K ε) := by
  let S := allowableInterval lamMin lamMax ×ˢ fcfsParamSpace lamMin lamMax K ε
  have hlam : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ p.1) S :=
    continuous_fst.continuousOn
  have hθ0 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ p.2 0) S :=
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_snd).continuousOn
  have hθ1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ p.2 1) S :=
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp continuous_snd).continuousOn
  have hθ2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ p.2 2) S :=
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2).comp continuous_snd).continuousOn
  have hθ3 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ p.2 3) S :=
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 3).comp continuous_snd).continuousOn
  have hden1 : ∀ p ∈ S, 2 * (1 - p.1 * p.2 0) ^ 2 ≠ 0 := fun p hp ↦
    mul_ne_zero two_ne_zero (pow_ne_zero 2
      (lt_of_lt_of_le (mul_pos hlamMin hε) (one_sub_mul_ge_of_mem hlamMin hε hp.1 hp.2)).ne')
  have hlam_ne : ∀ p ∈ S, p.1 ≠ 0 := fun p hp ↦
    (hlamMin.trans_le (mem_allowableInterval_iff.mp hp.1).1).ne'
  have hθ2_ne : ∀ p ∈ S, p.2 2 ≠ 0 := fun p hp ↦
    (hε.trans_le (mem_fcfsParamSpace_iff.mp hp.2).2.2.1.1).ne'
  have ht1 := hθ1.div (((continuousOn_const.sub (hlam.mul hθ0)).pow 2).const_mul 2) hden1
  have ht2 := hθ3.div (hlam.mul (hθ2.pow 2)) fun p hp ↦
    mul_ne_zero (hlam_ne p hp) (pow_ne_zero 2 (hθ2_ne p hp))
  have ht3 := (continuousOn_const (c := (1 : ℝ))).div ((hlam.pow 2).mul hθ2) fun p hp ↦
    mul_ne_zero (pow_ne_zero 2 (hlam_ne p hp)) (hθ2_ne p hp)
  have ht4 := (hθ0.mul hθ3).div (hθ2.pow 2) fun p hp ↦ pow_ne_zero 2 (hθ2_ne p hp)
  exact (((ht1.sub ht2).sub ht3).add ht4).congr fun p _ ↦ by
    change Function.uncurry fcfsGrad p = _; exact fcfsGrad_apply p.1 p.2

/-- **Lemma 3**: uniform Lipschitz continuity of
$\theta \mapsto `fcfsGrad`\,\lambda\,\theta$ on `fcfsParamSpace lamMin lamMax K ε` across all
$\lambda \in [\lambda_{\min}, \lambda_{\max}]$ whenever $0 < \lambda_{\min}$ and $0 < \epsilon$. -/
theorem fcfs_g_lip {lamMin lamMax K ε : ℝ} (hlamMin : 0 < lamMin) (hε : 0 < ε) :
    ∃ C₁ > 0, ∀ lam ∈ allowableInterval lamMin lamMax,
      ∀ θ₁ ∈ fcfsParamSpace lamMin lamMax K ε, ∀ θ₂ ∈ fcfsParamSpace lamMin lamMax K ε,
        |fcfsGrad lam θ₁ - fcfsGrad lam θ₂| ≤ C₁ * ‖θ₁ - θ₂‖ := by
  let δ : ℝ := lamMin * ε
  let M₀ : ℝ := |lamMax⁻¹|
  let M₁ : ℝ := |K - ε|
  let M₃ : ℝ := fcfsParamBound lamMin
  let L₁ : ℝ := (M₁ * (2 / δ ^ 3 * |lamMax|) + δ ^ (-2 : ℤ) * 1) / 2
  let L₂ : ℝ := (M₃ * (2 / ε ^ 3) + ε ^ (-2 : ℤ) * 1) / lamMin
  let L₃ : ℝ := 1 / (lamMin ^ 2 * ε ^ 2)
  let L₄ : ℝ := M₀ * M₃ * (2 / ε ^ 3) + ε ^ (-2 : ℤ) * (M₀ + M₃)
  let C₁ : ℝ := L₁ + L₂ + L₃ + L₄
  have hδ : 0 < δ := mul_pos hlamMin hε
  have hM₃ : 0 < M₃ := fcfsParamBound_pos hlamMin
  have hL₁ : 0 ≤ L₁ := by
    dsimp [L₁, M₁]
    exact div_nonneg (add_nonneg (mul_nonneg (abs_nonneg _)
      (mul_nonneg (div_nonneg two_pos.le (pow_pos hδ 3).le) (abs_nonneg _)))
      (mul_nonneg (zpow_nonneg hδ.le _) zero_le_one)) two_pos.le
  have hL₂ : 0 ≤ L₂ := by
    dsimp [L₂]
    exact div_nonneg (add_nonneg (mul_nonneg hM₃.le (div_nonneg two_pos.le (pow_pos hε 3).le))
      (mul_nonneg (zpow_nonneg hε.le _) zero_le_one)) hlamMin.le
  have hL₃ : 0 < L₃ := by
    dsimp [L₃]; exact div_pos one_pos (mul_pos (sq_pos_of_pos hlamMin) (sq_pos_of_pos hε))
  have hL₄ : 0 ≤ L₄ := by
    dsimp [L₄, M₀]
    exact add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hM₃.le)
      (div_nonneg two_pos.le (pow_pos hε 3).le))
      (mul_nonneg (zpow_nonneg hε.le _) (add_nonneg (abs_nonneg _) hM₃.le))
  refine ⟨C₁, by dsimp [C₁]; linarith, fun lam hlam θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp hlam
  obtain ⟨h10, h11, h12, h13⟩ := mem_fcfsParamSpace_iff.mp hθ₁
  obtain ⟨h20, _, h22, h23⟩ := mem_fcfsParamSpace_iff.mp hθ₂
  have hlam_pos : 0 < lam := hlamMin.trans_le hl
  have hlamMax_pos : 0 < lamMax := hlam_pos.trans_le hu
  have hsub₁_ge : δ ≤ 1 - lam * θ₁ 0 := one_sub_mul_ge_of_mem hlamMin hε hlam hθ₁
  have hsub₂_ge : δ ≤ 1 - lam * θ₂ 0 := one_sub_mul_ge_of_mem hlamMin hε hlam hθ₂
  have hd0 : |θ₁ 0 - θ₂ 0| ≤ 1 * ‖θ₁ - θ₂‖ := by
    simpa only [one_mul, PiLp.sub_apply] using abs_coord_le_norm (θ₁ - θ₂) 0
  have hd1 : |θ₁ 1 - θ₂ 1| ≤ 1 * ‖θ₁ - θ₂‖ := by
    simpa only [one_mul, PiLp.sub_apply] using abs_coord_le_norm (θ₁ - θ₂) 1
  have hd2 : |θ₁ 2 - θ₂ 2| ≤ 1 * ‖θ₁ - θ₂‖ := by
    simpa only [one_mul, PiLp.sub_apply] using abs_coord_le_norm (θ₁ - θ₂) 2
  have hd3 : |θ₁ 3 - θ₂ 3| ≤ 1 * ‖θ₁ - θ₂‖ := by
    simpa only [one_mul, PiLp.sub_apply] using abs_coord_le_norm (θ₁ - θ₂) 3
  have habs_10 : |θ₁ 0| ≤ M₀ :=
    (abs_of_nonneg h10.1).symm ▸ (h10.2.trans (sub_le_self _ hε.le)).trans (le_abs_self _)
  have habs_20 : |θ₂ 0| ≤ M₀ :=
    (abs_of_nonneg h20.1).symm ▸ (h20.2.trans (sub_le_self _ hε.le)).trans (le_abs_self _)
  have habs_11 : |θ₁ 1| ≤ M₁ := (abs_of_nonneg h11.1).symm ▸ h11.2.trans (le_abs_self _)
  have habs_13 : |θ₁ 3| ≤ M₃ := by rw [abs_of_nonpos h13.2]; linarith [h13.1]
  have habs_23 : |θ₂ 3| ≤ M₃ := by rw [abs_of_nonpos h23.2]; linarith [h23.1]
  have hterm1 :
      |θ₁ 1 / (2 * (1 - lam * θ₁ 0) ^ 2) - θ₂ 1 / (2 * (1 - lam * θ₂ 0) ^ 2)| ≤
        L₁ * ‖θ₁ - θ₂‖ := by
    have heq :
        θ₁ 1 / (2 * (1 - lam * θ₁ 0) ^ 2) - θ₂ 1 / (2 * (1 - lam * θ₂ 0) ^ 2) =
          (θ₁ 1 * ((1 - lam * θ₁ 0) ^ 2)⁻¹ - θ₂ 1 * ((1 - lam * θ₂ 0) ^ 2)⁻¹) / 2 := by
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, mul_inv]; ring
    have habs_inv : |((1 - lam * θ₂ 0) ^ 2)⁻¹| ≤ δ ^ (-2 : ℤ) := by
      rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos (lt_of_lt_of_le hδ hsub₂_ge))),
        zpow_neg, zpow_two, ← sq]
      exact inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hsub₂_ge 2)
    have hinv_diff :
        |((1 - lam * θ₁ 0) ^ 2)⁻¹ - ((1 - lam * θ₂ 0) ^ 2)⁻¹| ≤
          (2 / δ ^ 3 * |lamMax|) * ‖θ₁ - θ₂‖ := by
      have harg : |(1 - lam * θ₁ 0) - (1 - lam * θ₂ 0)| ≤ |lamMax| * ‖θ₁ - θ₂‖ := by
        rw [show (1 - lam * θ₁ 0) - (1 - lam * θ₂ 0) = (-lam) * (θ₁ 0 - θ₂ 0) by ring,
          abs_mul, abs_neg, abs_of_pos hlam_pos, abs_of_pos hlamMax_pos]
        exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hd0) hlamMax_pos.le)
      calc |((1 - lam * θ₁ 0) ^ 2)⁻¹ - ((1 - lam * θ₂ 0) ^ 2)⁻¹|
          ≤ 2 / δ ^ 3 * |(1 - lam * θ₁ 0) - (1 - lam * θ₂ 0)| :=
            abs_inv_sq_sub_inv_sq_le hδ hsub₁_ge hsub₂_ge
        _ ≤ 2 / δ ^ 3 * (|lamMax| * ‖θ₁ - θ₂‖) :=
            mul_le_mul_of_nonneg_left harg (div_nonneg two_pos.le (pow_pos hδ 3).le)
        _ = (2 / δ ^ 3 * |lamMax|) * ‖θ₁ - θ₂‖ := by ring
    have hprod := abs_mul_sub_mul_le habs_11 habs_inv (abs_nonneg _) hd1 hinv_diff
    rw [heq, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right hprod two_pos.le).trans_eq (by dsimp [L₁]; ring)
  have habs_inv2 : |((θ₂ 2) ^ 2)⁻¹| ≤ ε ^ (-2 : ℤ) := by
    rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos (lt_of_lt_of_le hε h22.1))),
      zpow_neg, zpow_two, ← sq]
    exact inv_anti₀ (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le h22.1 2)
  have hinv_sq2 : |((θ₁ 2) ^ 2)⁻¹ - ((θ₂ 2) ^ 2)⁻¹| ≤ (2 / ε ^ 3) * ‖θ₁ - θ₂‖ :=
    (abs_inv_sq_sub_inv_sq_le hε h12.1 h22.1).trans
      (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hd2)
        (div_nonneg two_pos.le (pow_pos hε 3).le))
  have hterm2 :
      |θ₁ 3 / (lam * (θ₁ 2) ^ 2) - θ₂ 3 / (lam * (θ₂ 2) ^ 2)| ≤ L₂ * ‖θ₁ - θ₂‖ := by
    have heq : θ₁ 3 / (lam * (θ₁ 2) ^ 2) - θ₂ 3 / (lam * (θ₂ 2) ^ 2) =
        (θ₁ 3 * ((θ₁ 2) ^ 2)⁻¹ - θ₂ 3 * ((θ₂ 2) ^ 2)⁻¹) / lam := by ring
    have hprod := abs_mul_sub_mul_le habs_13 habs_inv2 hM₃.le hd3 hinv_sq2
    rw [heq, abs_div, abs_of_pos hlam_pos]
    calc |θ₁ 3 * ((θ₁ 2) ^ 2)⁻¹ - θ₂ 3 * ((θ₂ 2) ^ 2)⁻¹| / lam
        ≤ ((M₃ * (2 / ε ^ 3) + ε ^ (-2 : ℤ) * 1) * ‖θ₁ - θ₂‖) / lamMin :=
          (div_le_div_of_nonneg_right hprod hlam_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) hlamMin hl)
      _ = L₂ * ‖θ₁ - θ₂‖ := by dsimp [L₂]; ring
  have hterm3 : |1 / (lam ^ 2 * θ₁ 2) - 1 / (lam ^ 2 * θ₂ 2)| ≤ L₃ * ‖θ₁ - θ₂‖ := by
    have heq : 1 / (lam ^ 2 * θ₁ 2) - 1 / (lam ^ 2 * θ₂ 2) =
        ((θ₁ 2)⁻¹ - (θ₂ 2)⁻¹) / lam ^ 2 := by ring
    have hinv1 := (abs_inv_sub_inv_le hε h12.1 h22.1).trans
      (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hd2) (zpow_nonneg hε.le _))
    rw [heq, abs_div, abs_of_pos (sq_pos_of_pos hlam_pos)]
    calc |(θ₁ 2)⁻¹ - (θ₂ 2)⁻¹| / lam ^ 2
        ≤ (ε ^ (-2 : ℤ) * ‖θ₁ - θ₂‖) / lamMin ^ 2 :=
          (div_le_div_of_nonneg_right hinv1 (sq_nonneg lam)).trans
            (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlamMin)
              (pow_le_pow_left₀ hlamMin.le hl 2))
      _ = L₃ * ‖θ₁ - θ₂‖ := by dsimp [L₃]; rw [zpow_neg, zpow_two]; ring
  have hterm4 :
      |(θ₁ 0 * θ₁ 3) / (θ₁ 2) ^ 2 - (θ₂ 0 * θ₂ 3) / (θ₂ 2) ^ 2| ≤ L₄ * ‖θ₁ - θ₂‖ := by
    have hnum_abs : |θ₁ 0 * θ₁ 3| ≤ M₀ * M₃ := by
      rw [abs_mul]; exact mul_le_mul habs_10 habs_13 (abs_nonneg _) (abs_nonneg _)
    have hnum_diff : |θ₁ 0 * θ₁ 3 - θ₂ 0 * θ₂ 3| ≤ (M₀ + M₃) * ‖θ₁ - θ₂‖ := by
      simpa only [mul_one] using abs_mul_sub_mul_le habs_10 habs_23 (abs_nonneg _) hd0 hd3
    have hprod := abs_mul_sub_mul_le hnum_abs habs_inv2
      (mul_nonneg (abs_nonneg _) hM₃.le) hnum_diff hinv_sq2
    simpa only [div_eq_mul_inv, L₄] using hprod
  have hsplit : fcfsGrad lam θ₁ - fcfsGrad lam θ₂ =
      (θ₁ 1 / (2 * (1 - lam * θ₁ 0) ^ 2) - θ₂ 1 / (2 * (1 - lam * θ₂ 0) ^ 2)) -
        (θ₁ 3 / (lam * (θ₁ 2) ^ 2) - θ₂ 3 / (lam * (θ₂ 2) ^ 2)) -
        (1 / (lam ^ 2 * θ₁ 2) - 1 / (lam ^ 2 * θ₂ 2)) +
        ((θ₁ 0 * θ₁ 3) / (θ₁ 2) ^ 2 - (θ₂ 0 * θ₂ 3) / (θ₂ 2) ^ 2) := by
    simp only [fcfsGrad_apply]; ring
  rw [hsplit]
  calc |(θ₁ 1 / (2 * (1 - lam * θ₁ 0) ^ 2) - θ₂ 1 / (2 * (1 - lam * θ₂ 0) ^ 2)) -
          (θ₁ 3 / (lam * (θ₁ 2) ^ 2) - θ₂ 3 / (lam * (θ₂ 2) ^ 2)) -
          (1 / (lam ^ 2 * θ₁ 2) - 1 / (lam ^ 2 * θ₂ 2)) +
          ((θ₁ 0 * θ₁ 3) / (θ₁ 2) ^ 2 - (θ₂ 0 * θ₂ 3) / (θ₂ 2) ^ 2)|
      ≤ |(θ₁ 1 / (2 * (1 - lam * θ₁ 0) ^ 2) - θ₂ 1 / (2 * (1 - lam * θ₂ 0) ^ 2)) -
            (θ₁ 3 / (lam * (θ₁ 2) ^ 2) - θ₂ 3 / (lam * (θ₂ 2) ^ 2)) -
            (1 / (lam ^ 2 * θ₁ 2) - 1 / (lam ^ 2 * θ₂ 2))| +
          |(θ₁ 0 * θ₁ 3) / (θ₁ 2) ^ 2 - (θ₂ 0 * θ₂ 3) / (θ₂ 2) ^ 2| := abs_add_le _ _
    _ ≤ (|(θ₁ 1 / (2 * (1 - lam * θ₁ 0) ^ 2) - θ₂ 1 / (2 * (1 - lam * θ₂ 0) ^ 2)) -
            (θ₁ 3 / (lam * (θ₁ 2) ^ 2) - θ₂ 3 / (lam * (θ₂ 2) ^ 2))| +
          |1 / (lam ^ 2 * θ₁ 2) - 1 / (lam ^ 2 * θ₂ 2)|) +
          |(θ₁ 0 * θ₁ 3) / (θ₁ 2) ^ 2 - (θ₂ 0 * θ₂ 3) / (θ₂ 2) ^ 2| :=
        add_le_add (abs_sub _ _) le_rfl
    _ ≤ ((|θ₁ 1 / (2 * (1 - lam * θ₁ 0) ^ 2) - θ₂ 1 / (2 * (1 - lam * θ₂ 0) ^ 2)| +
            |θ₁ 3 / (lam * (θ₁ 2) ^ 2) - θ₂ 3 / (lam * (θ₂ 2) ^ 2)|) +
          |1 / (lam ^ 2 * θ₁ 2) - 1 / (lam ^ 2 * θ₂ 2)|) +
          |(θ₁ 0 * θ₁ 3) / (θ₁ 2) ^ 2 - (θ₂ 0 * θ₂ 3) / (θ₂ 2) ^ 2| :=
        add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
    _ ≤ ((L₁ * ‖θ₁ - θ₂‖ + L₂ * ‖θ₁ - θ₂‖) + L₃ * ‖θ₁ - θ₂‖) + L₄ * ‖θ₁ - θ₂‖ :=
        add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4
    _ = C₁ * ‖θ₁ - θ₂‖ := by dsimp only [C₁]; ring

end Papers.arxiv_2610_13142
