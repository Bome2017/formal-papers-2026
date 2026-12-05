module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Mehta, Sean Meyn, "Optimistic
   Training and Convergence of Q-Learning -- Extended Version", arXiv:2602.06146 (v1),
   https://arxiv.org/abs/2602.06146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06146.OneDimConvergenceCore

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Papers.arxiv_2602_06146.StochasticStability

/-!
# Sample-Path Almost-Sure Convergence for 1D Tamed PBE Q-Learning

Proof of Proposition `t:ben99` of Prashant Mehta and Sean Meyn, *Optimistic Training and
Convergence of Q-Learning -- Extended Version* (`arXiv:2602.06146v1`), Section 2.4 and
Section 3.3, under standard Lean axioms.

Combining the 1D finite-root theorem `prop_ben99_finite_roots` from `OneDimAnalytic`, the
almost-sure ultimate boundedness bound `prop_Qtamed_ubq` from `StochasticStability`, and the
Benaïm–Lyapunov–connectedness pseudotrajectory, zero-step `Nat.nth` compression, and Markov
perturbation machinery from `OneDimConvergenceCore`, we establish almost-sure convergence of
$\theta_n$ to an equilibrium $\theta^* \in \Theta^*$ for any Robbins–Monro step-size sequence
`IsRobbinsMonroStepSize α` (allowing $\alpha_n = 0$).

## Main declarations

* `Papers.arxiv_2602_06146.ae_isKushnerClarkNoise_tamedQLearning_oneDim`: almost-sure
  Kushner–Clark noise property for the clamped 1D tamed PBE Q-learning noise sequence via
  martingale difference decomposition and indicator-localized fixed-lag Doeblin Markov mixing.
* `Papers.arxiv_2602_06146.prop_ben99`: Proposition `t:ben99`, finite nonempty equilibrium set
  and sample-path almost-sure convergence to $\Theta^*$ in $d = 1$.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2602_06146

section TruncatedNoise

private lemma qLearningStep_eq {S A : Type*} {d : ℕ} [Fintype A] [Nonempty A]
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (x : S) (u : A) (x' : S) :
    qLearningStep c γ ψ elig α θ x u x' = θ + α • (tdError c γ ψ θ x u x' • elig θ x u) :=
  rfl

private lemma abs_tdError_le_ball {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (c : S → A → ℝ) (γ : ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin 1))
    {B : ℝ} {θ₀ : EuclideanSpace ℝ (Fin 1)} (hθ₀ : ‖θ₀‖ ≤ B) (x : S) (u : A) (x' : S) :
    |tdError c γ ψ θ₀ x u x'| ≤
      (Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|) +
        (|γ| + 1) * (Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖) * B := by
  set Mψ := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖
  set C_max := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|
  have hMψ : 0 ≤ Mψ := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u)))
  have hc : |c x u| ≤ C_max :=
    Finset.le_sup' (fun z : S × A ↦ |c z.1 z.2|) (mem_univ (x, u))
  have hm : |minQ ψ θ₀ x'| ≤ Mψ * B := by
    have h1 := abs_minQ_sub_minQ_le ψ θ₀ 0 x'
    rw [minQ_zero, sub_zero, sub_zero] at h1
    refine h1.trans (mul_le_mul ?_ hθ₀ (norm_nonneg _) hMψ)
    exact Finset.sup'_le _ _ fun u' _ ↦
      Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x', u'))
  have hl : |linearQ ψ θ₀ x u| ≤ Mψ * B := by
    rw [linearQ_def]
    calc |⟪θ₀, ψ (x, u)⟫_ℝ| ≤ ‖θ₀‖ * ‖ψ (x, u)‖ := abs_real_inner_le_norm _ _
      _ = ‖ψ (x, u)‖ * ‖θ₀‖ := mul_comm _ _
      _ ≤ Mψ * B := mul_le_mul (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u)))
          hθ₀ (norm_nonneg _) hMψ
  have hgam : |γ * minQ ψ θ₀ x'| ≤ |γ| * (Mψ * B) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm (abs_nonneg γ)
  change |c x u + γ * minQ ψ θ₀ x' - linearQ ψ θ₀ x u| ≤ _
  calc |c x u + γ * minQ ψ θ₀ x' - linearQ ψ θ₀ x u|
      ≤ |c x u + γ * minQ ψ θ₀ x'| + |linearQ ψ θ₀ x u| := abs_sub _ _
    _ ≤ (|c x u| + |γ * minQ ψ θ₀ x'|) + |linearQ ψ θ₀ x u| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ C_max + |γ| * (Mψ * B) + Mψ * B := by linarith
    _ = C_max + (|γ| + 1) * Mψ * B := by ring

private lemma sum_Ico_shift_eq {Ω : Type*} {α : ℕ → ℝ} {D : ℕ → Ω → ℝ} {M r n m : ℕ}
    (hr : r < M) (hn : M ≤ n) (hnm : n ≤ m) (ω : Ω) :
    ∑ k ∈ Finset.Ico n m, α k * D (k - (r + 1)) ω =
      ∑ j ∈ Finset.Ico (n - (r + 1)) (m - (r + 1)), α (j + r + 1) * D j ω := by
  refine Finset.sum_nbij' (fun k ↦ k - (r + 1)) (fun j ↦ j + r + 1)
    (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_) (fun j _ ↦ ?_) (fun k hk ↦ ?_)
  · have := Finset.mem_Ico.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · have := Finset.mem_Ico.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · have := Finset.mem_Ico.mp hk; omega
  · omega
  · have := Finset.mem_Ico.mp hk
    rw [show k - (r + 1) + r + 1 = k by omega]

private lemma exists_bddAbove_of_isRobbinsMonroStepSize {α : ℕ → ℝ}
    (hα : IsRobbinsMonroStepSize α) : ∃ A_max ≥ (0 : ℝ), ∀ j, α j ≤ A_max := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hα.tendsto_zero.eventually (gt_mem_nhds zero_lt_one))
  set s := Finset.range (N + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨max 1 (s.sup' hs α), le_trans zero_le_one (le_max_left _ _), fun j ↦ ?_⟩
  by_cases hj : j ≤ N
  · exact le_trans (Finset.le_sup' α (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
      (le_max_right _ _)
  · exact le_trans (hN j (le_of_not_ge hj)).le (le_max_left _ _)

/-- **Almost-sure Kushner–Clark noise property in 1D**: under the oblivious aperiodic-unichain
assumption and almost-sure ultimate boundedness `‖θ_n‖ ≤ B`, the clamped 1D tamed PBE
Q-learning stochastic noise sequence satisfies `IsKushnerClarkNoise α` almost surely, with no
bounded-variation step-size assumption or positive-step assumption. -/
theorem ae_isKushnerClarkNoise_tamedQLearning_oneDim {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (κ : ℝ) {B : ℝ} (hB : 0 ≤ B)
    {α : ℕ → ℝ} (hα : IsRobbinsMonroStepSize α)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)} {X : ℕ → Ω → S} {U : ℕ → Ω → A}
    (hproc : IsTamedQLearningProcess P c γ ψ ν ε κ (fun _ x u ↦ ψ (x, u)) α ℱ μ θ X U)
    (hubq : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ‖θ n ω‖ ≤ B) :
    ∀ᵐ ω ∂μ, IsKushnerClarkNoise α (fun k ↦
      euclideanSpaceFinOneEquiv.symm
        (tdError c γ ψ (clampθ B (θ k ω)) (X k ω) (U k ω) (X (k + 1) ω) •
          ψ (X k ω, U k ω)) -
      euclideanSpaceFinOneEquiv.symm
        (tamedPbeMeanFlow P c γ ψ ν ε κ (clampθ B (θ k ω)))) := by
  classical
  have hS_ne : Nonempty S := hApU.isUnichain.nonempty
  set Mψ := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖
  set C_max := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|
  have hMψ : 0 ≤ Mψ := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (Classical.arbitrary (S × A))))
  have hC : 0 ≤ C_max := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ |c z.1 z.2|) (mem_univ (Classical.arbitrary (S × A))))
  set C_step := (C_max + (|γ| + 1) * Mψ) * Mψ
  set C_pol := 2 + 8 * |κ| * Mψ
  have hCstep : 0 ≤ C_step := mul_nonneg (add_nonneg hC (mul_nonneg (by positivity) hMψ)) hMψ
  have hCpol : 0 ≤ C_pol := by positivity
  obtain ⟨A_max, _, hA⟩ := exists_bddAbove_of_isRobbinsMonroStepSize hα
  obtain ⟨M_f, hMf, L_f, hLf, hflow_bd, hflow_lip⟩ :=
    norm_tamedPbeMeanFlow_le_and_lip hP c γ ψ hν hApU hε₀ hε₁ κ hB
  set M_g := (C_max + (|γ| + 1) * Mψ * B) * Mψ
  set M_bd := max M_g M_f
  have hMg : 0 ≤ M_g := by positivity
  have hMbd : 0 ≤ M_bd := le_trans hMg (le_max_left _ _)
  set L_h := (1 + |γ|) * Mψ ^ 2
  have hLh : 0 ≤ L_h := by positivity
  let g_trunc (θ' : EuclideanSpace ℝ (Fin 1)) (x : S) (u : A) (x' : S) : ℝ :=
    euclideanSpaceFinOneEquiv.symm (tdError c γ ψ (clampθ B θ') x u x' • ψ (x, u))
  let h_trunc (θ' : EuclideanSpace ℝ (Fin 1)) (z : S × A) : ℝ :=
    euclideanSpaceFinOneEquiv.symm (bellmanResidual P c γ ψ (clampθ B θ') z.1 z.2 • ψ z)
  let hb_trunc (θ' : EuclideanSpace ℝ (Fin 1)) : ℝ :=
    euclideanSpaceFinOneEquiv.symm (tamedPbeMeanFlow P c γ ψ ν ε κ (clampθ B θ'))
  have hg_cont (x : S) (u : A) (x' : S) : Continuous fun θ' ↦ g_trunc θ' x u x' := by
    have htd : Continuous fun θ₀ : EuclideanSpace ℝ (Fin 1) ↦ tdError c γ ψ θ₀ x u x' := by
      simp_rw [show ∀ θ₀, tdError c γ ψ θ₀ x u x' =
          c x u + γ * minQ ψ θ₀ x' - ⟪θ₀, ψ (x, u)⟫_ℝ from fun _ ↦ rfl]
      exact (continuous_const.add (continuous_const.mul (continuous_minQ ψ x'))).sub
        (continuous_id.inner continuous_const)
    simp_rw [g_trunc, map_smul, smul_eq_mul]
    exact (htd.comp (continuous_clampθ B)).mul continuous_const
  have hh_cont (z : S × A) : Continuous fun θ' ↦ h_trunc θ' z := by
    simp_rw [h_trunc, map_smul, smul_eq_mul]
    exact ((continuous_bellmanResidual P c γ ψ z.1 z.2).comp (continuous_clampθ B)).mul
      continuous_const
  have hhb_lip (θ₁ θ₂ : EuclideanSpace ℝ (Fin 1)) :
      |hb_trunc θ₁ - hb_trunc θ₂| ≤ L_f * ‖θ₁ - θ₂‖ := by
    dsimp only [hb_trunc]
    rw [← map_sub euclideanSpaceFinOneEquiv.symm, ← Real.norm_eq_abs,
      euclideanSpaceFinOneEquiv.symm.norm_map]
    exact (hflow_lip _ _ (norm_clampθ_le hB θ₁) (norm_clampθ_le hB θ₂)).trans
      (mul_le_mul_of_nonneg_left (norm_clampθ_sub_le B θ₁ θ₂) hLf)
  have hhb_cont : Continuous hb_trunc := Metric.continuous_iff.mpr fun θ₀ δ hδ ↦
    ⟨δ / (L_f + 1), by positivity, fun θ' hθ' ↦ by
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hθ'
      calc |hb_trunc θ' - hb_trunc θ₀| ≤ L_f * ‖θ' - θ₀‖ := hhb_lip θ' θ₀
        _ ≤ (L_f + 1) * ‖θ' - θ₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (L_f + 1) * (δ / (L_f + 1)) := mul_lt_mul_of_pos_left hθ' (by positivity)
        _ = δ := mul_div_cancel₀ _ (by positivity)⟩
  have hg_bd (θ' : EuclideanSpace ℝ (Fin 1)) (x : S) (u : A) (x' : S) :
      |g_trunc θ' x u x'| ≤ M_bd := by
    dsimp only [g_trunc]
    rw [map_smul, smul_eq_mul, abs_mul,
      ← Real.norm_eq_abs (euclideanSpaceFinOneEquiv.symm (ψ (x, u))),
      euclideanSpaceFinOneEquiv.symm.norm_map]
    refine (mul_le_mul (abs_tdError_le_ball c γ ψ (norm_clampθ_le hB θ') x u x')
      (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u))) (norm_nonneg _)
      (by positivity)).trans (le_max_left _ _)
  have hh_eq_sum (θ' : EuclideanSpace ℝ (Fin 1)) (x : S) (u : A) :
      ∑ x' : S, P x u x' * g_trunc θ' x u x' = h_trunc θ' (x, u) := by
    simp_rw [g_trunc, h_trunc, map_smul, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul,
      sum_tdError_eq_bellmanResidual hP]
  have hh_bd (θ' : EuclideanSpace ℝ (Fin 1)) (z : S × A) : |h_trunc θ' z| ≤ M_bd := by
    rw [← hh_eq_sum θ' z.1 z.2]
    exact abs_sum_prob_mul_le (hP.nonneg z.1 z.2) (hP.sum_eq_one z.1 z.2) _
      (hg_bd θ' z.1 z.2)
  have hh_lip (θ₁ θ₂ : EuclideanSpace ℝ (Fin 1)) (z : S × A) :
      |h_trunc θ₁ z - h_trunc θ₂ z| ≤ L_h * ‖θ₁ - θ₂‖ := by
    dsimp only [h_trunc]
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← sub_mul, abs_mul,
      ← Real.norm_eq_abs (euclideanSpaceFinOneEquiv.symm (ψ z)),
      euclideanSpaceFinOneEquiv.symm.norm_map]
    calc |bellmanResidual P c γ ψ (clampθ B θ₁) z.1 z.2 -
            bellmanResidual P c γ ψ (clampθ B θ₂) z.1 z.2| * ‖ψ z‖
        ≤ ((1 + |γ|) * Mψ * ‖clampθ B θ₁ - clampθ B θ₂‖) * Mψ :=
          mul_le_mul (abs_bellmanResidual_sub_le hP c γ ψ _ _ z.1 z.2)
            (Finset.le_sup' (fun w : S × A ↦ ‖ψ w‖) (mem_univ z)) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (by positivity) hMψ) (norm_nonneg _))
      _ ≤ ((1 + |γ|) * Mψ * ‖θ₁ - θ₂‖) * Mψ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_clampθ_sub_le B θ₁ θ₂) (by positivity)) hMψ
      _ = L_h * ‖θ₁ - θ₂‖ := by simp only [L_h]; ring
  have hhb_bd (θ' : EuclideanSpace ℝ (Fin 1)) : |hb_trunc θ'| ≤ M_bd := by
    dsimp only [hb_trunc]
    rw [← Real.norm_eq_abs, euclideanSpaceFinOneEquiv.symm.norm_map]
    exact (hflow_bd _ (norm_clampθ_le hB θ')).trans (le_max_right _ _)
  have hhb_eq_sum (θ' : EuclideanSpace ℝ (Fin 1)) :
      hb_trunc θ' = ∑ z : S × A,
        tamedJointStationary P ψ ν ε κ (clampθ B θ') z * h_trunc θ' z := by
    dsimp only [hb_trunc, h_trunc]
    rw [tamedPbeMeanFlow_def, pbeMeanFlow_def, euclideanSpaceFinOneEquiv_symm_apply,
      WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, euclideanSpaceFinOneEquiv_symm_apply]
    ring
  let gProc (k : ℕ) (ω : Ω) : ℝ := g_trunc (θ k ω) (X k ω) (U k ω) (X (k + 1) ω)
  let hProc (k : ℕ) (ω : Ω) : ℝ := h_trunc (θ k ω) (X k ω, U k ω)
  let hbProc (k : ℕ) (ω : Ω) : ℝ := hb_trunc (θ k ω)
  let D_one (k : ℕ) (ω : Ω) : ℝ := gProc k ω - hProc k ω
  let ξ (k : ℕ) (ω : Ω) : ℝ := hProc k ω - hbProc k ω
  let D_lag (r m : ℕ) (ω : Ω) : ℝ :=
    μ[ξ (m + r + 1) | ℱ (m + 1)] ω - μ[ξ (m + r + 1) | ℱ m] ω
  have hg_sm (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (gProc k) := by
    have heq : gProc k = ∑ p : (S × A) × S,
        Set.indicator {ω | (X k ω, U k ω) = p.1 ∧ X (k + 1) ω = p.2}
          (fun ω ↦ g_trunc (θ k ω) p.1.1 p.1.2 p.2) := by
      ext ω; dsimp only [gProc]; rw [Finset.sum_apply, sum_indicator_pair_apply]
    rw [heq]; refine Finset.stronglyMeasurable_sum Finset.univ fun p _ ↦ ?_
    have hk1 : ℱ k ≤ ℱ (k + 1) := ℱ.mono (Nat.le_succ k)
    have hs : MeasurableSet[ℱ (k + 1)] {ω | (X k ω, U k ω) = p.1 ∧ X (k + 1) ω = p.2} := by
      rw [show {ω | (X k ω, U k ω) = p.1 ∧ X (k + 1) ω = p.2} =
        {ω | (X k ω = p.1.1 ∧ U k ω = p.1.2) ∧ X (k + 1) ω = p.2} by ext ω; simp [Prod.ext_iff]]
      exact ((hk1 _ (hproc.state_adapted k (measurableSet_singleton p.1.1))).inter
        (hk1 _ (hproc.action_adapted k (measurableSet_singleton p.1.2)))).inter
        (hproc.state_adapted (k + 1) (measurableSet_singleton p.2))
    exact ((hg_cont p.1.1 p.1.2 p.2).comp_stronglyMeasurable
      ((hproc.theta_adapted k).mono hk1)).indicator hs
  have hh_sm (k : ℕ) : StronglyMeasurable[ℱ k] (hProc k) :=
    stronglyMeasurable_pair_comp (hproc.theta_adapted k) (hproc.state_adapted k)
      (hproc.action_adapted k) hh_cont
  have hhb_sm (k : ℕ) : StronglyMeasurable[ℱ k] (hbProc k) :=
    hhb_cont.comp_stronglyMeasurable (hproc.theta_adapted k)
  have hξ_sm (k : ℕ) : StronglyMeasurable[ℱ k] (ξ k) := (hh_sm k).sub (hhb_sm k)
  have hξ_bd (k : ℕ) (ω : Ω) : |ξ k ω| ≤ 2 * M_bd :=
    (abs_sub _ _).trans (by linarith [hh_bd (θ k ω) (X k ω, U k ω), hhb_bd (θ k ω)])
  have hξ_int (k : ℕ) : Integrable (ξ k) μ :=
    integrable_of_sm_bound (ℱ.le k) (hξ_sm k) (2 * M_bd) (ae_of_all μ (hξ_bd k))
  have hD1_bd (k : ℕ) (ω : Ω) : |D_one k ω| ≤ 2 * M_bd := by
    dsimp only [D_one, gProc, hProc]
    exact (abs_sub _ _).trans (by
      linarith [hg_bd (θ k ω) (X k ω) (U k ω) (X (k + 1) ω), hh_bd (θ k ω) (X k ω, U k ω)])
  have hD1_md : IsMartingaleDifference D_one ℱ μ := by
    refine isMartingaleDifference_iff.mpr
      ⟨fun k ↦ (hg_sm k).sub ((hh_sm k).mono (ℱ.mono (Nat.le_succ k))), fun k ↦ ?_, fun k ↦ ?_⟩
    · exact integrable_of_sm_bound (ℱ.le (k + 1))
        ((hg_sm k).sub ((hh_sm k).mono (ℱ.mono (Nat.le_succ k)))) (2 * M_bd)
        (ae_of_all μ (hD1_bd k))
    · have hh_int := integrable_of_sm_bound (ℱ.le k) (hh_sm k) M_bd
        (ae_of_all μ fun _ ↦ hh_bd _ _)
      have hg_int := integrable_of_sm_bound (ℱ.le (k + 1)) (hg_sm k) M_bd
        (ae_of_all μ fun _ ↦ hg_bd _ _ _ _)
      let fD (z' : S × A) (ω : Ω) : ℝ := g_trunc (θ k ω) (X k ω) (U k ω) z'.1
      have hfD_sm (z' : S × A) : StronglyMeasurable[ℱ k] (fD z') :=
        stronglyMeasurable_pair_comp (hproc.theta_adapted k) (hproc.state_adapted k)
          (hproc.action_adapted k) (F := fun θ' z ↦ g_trunc θ' z.1 z.2 z'.1)
          fun z ↦ hg_cont z.1 z.2 z'.1
      have hg_expand : gProc k = fun ω ↦ ∑ z' : S × A,
          Set.indicator {ω' | X (k + 1) ω' = z'.1 ∧ U (k + 1) ω' = z'.2} (fD z') ω := by
        ext ω; exact (sum_indicator_pair_apply (X (k + 1)) (U (k + 1)) fD ω).symm
      have hcond_g := condExp_sum_indicator_next_pair hproc (n := k) hfD_sm
        fun z' ω ↦ hg_bd _ _ _ _
      rw [← hg_expand] at hcond_g
      filter_upwards [condExp_sub hg_int hh_int (ℱ k), hcond_g,
        (condExp_of_stronglyMeasurable (ℱ.le k) (hh_sm k) hh_int).eventuallyEq]
        with ω hs hcg hch
      simp only [D_one, Pi.sub_apply, Pi.zero_apply] at hs hch ⊢
      change μ[gProc k - hProc k | ℱ k] ω = 0; rw [hs, hcg, hch]
      have hpol_eq : (∑ z' : S × A, fD z' ω * (P (X k ω) (U k ω) z'.1 *
          tamedGibbsPolicy ψ ν ε κ (qLearningStep c γ ψ (fun _ x u ↦ ψ (x, u))
            (α k) (θ k ω) (X k ω) (U k ω) z'.1) z'.1 z'.2)) = hProc k ω := by
        rw [Fintype.sum_prod_type]
        have hrow (x' : S) : ∑ u' : A, fD (x', u') ω * (P (X k ω) (U k ω) x' *
            tamedGibbsPolicy ψ ν ε κ (qLearningStep c γ ψ (fun _ x u ↦ ψ (x, u))
              (α k) (θ k ω) (X k ω) (U k ω) x') x' u') =
            P (X k ω) (U k ω) x' * g_trunc (θ k ω) (X k ω) (U k ω) x' := by
          simp_rw [show ∀ u' : A, fD (x', u') ω * (P (X k ω) (U k ω) x' *
              tamedGibbsPolicy ψ ν ε κ (qLearningStep c γ ψ (fun _ x u ↦ ψ (x, u))
                (α k) (θ k ω) (X k ω) (U k ω) x') x' u') =
              (P (X k ω) (U k ω) x' * g_trunc (θ k ω) (X k ω) (U k ω) x') *
                tamedGibbsPolicy ψ ν ε κ (qLearningStep c γ ψ (fun _ x u ↦ ψ (x, u))
                  (α k) (θ k ω) (X k ω) (U k ω) x') x' u' from fun u' ↦ by
            simp only [fD]; ring, ← Finset.mul_sum,
            (isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀.le hε₁.le κ _).row_sum, mul_one]
        simp_rw [hrow]; exact hh_eq_sum (θ k ω) (X k ω) (U k ω)
      rw [hpol_eq, sub_self]
  have hD1_conv := ae_tendsto_weightedNoiseSum_of_bounded_md hD1_md (fun k ↦ ae_of_all μ (hD1_bd k))
    hα.summable_sq
  have hDlag_bd (r m : ℕ) : ∀ᵐ ω ∂μ, |D_lag r m ω| ≤ 4 * M_bd := by
    have hce (s : ℕ) : ∀ᵐ ω ∂μ, |μ[ξ (m + r + 1) | ℱ s] ω| ≤ 2 * M_bd :=
      (abs_condExp_sub_le_of_ae_abs_le (ℱ.le s) (hξ_int _) (integrable_zero Ω ℝ μ)
        (ae_of_all μ fun ω ↦ by simpa using hξ_bd (m + r + 1) ω)).mono fun ω hω ↦ by
          simpa [condExp_zero] using hω
    filter_upwards [hce (m + 1), hce m] with ω h1 h2; exact (abs_sub _ _).trans (by linarith)
  have hDlag_md (r : ℕ) : IsMartingaleDifference (D_lag r) ℱ μ := by
    have hsm (m : ℕ) : StronglyMeasurable[ℱ (m + 1)] (D_lag r m) :=
      (stronglyMeasurable_condExp (f := ξ (m + r + 1))).sub
        ((stronglyMeasurable_condExp (m := ℱ m) (f := ξ (m + r + 1))).mono
          (ℱ.mono (Nat.le_succ m)))
    refine isMartingaleDifference_iff.mpr ⟨hsm, fun m ↦
      integrable_of_sm_bound (ℱ.le (m + 1)) (hsm m) (4 * M_bd) (hDlag_bd r m), fun m ↦ ?_⟩
    change μ[μ[ξ (m + r + 1) | ℱ (m + 1)] - μ[ξ (m + r + 1) | ℱ m] | ℱ m] =ᵐ[μ] 0
    filter_upwards [condExp_sub (integrable_condExp (m := ℱ (m + 1)) (f := ξ (m + r + 1)))
      (integrable_condExp (m := ℱ m) (f := ξ (m + r + 1))) (ℱ m),
      ℱ.condExp_condExp (ξ (m + r + 1)) (Nat.le_succ m),
      (condExp_of_stronglyMeasurable (μ := μ) (ℱ.le m)
        (stronglyMeasurable_condExp (f := ξ (m + r + 1)))
        (integrable_condExp (f := ξ (m + r + 1)))).eventuallyEq]
      with ω hs ht hself
    simp only [Pi.sub_apply, Pi.zero_apply] at hs ht hself ⊢; rw [hs, ht, hself, sub_self]
  have hDlag_conv (r : ℕ) : ∀ᵐ ω ∂μ, ∃ s : ℝ,
      Tendsto (fun n ↦ weightedNoiseSum (fun m _ ↦ α (m + r + 1)) (D_lag r) n ω) atTop (𝓝 s) :=
    ae_tendsto_weightedNoiseSum_of_bounded_md (hDlag_md r) (hDlag_bd r)
      (by simpa [Nat.add_assoc] using (summable_nat_add_iff (r + 1)).mpr hα.summable_sq)
  have hstep_norm (j : ℕ) (ω : Ω) :
      ‖θ (j + 1) ω - θ j ω‖ ≤ C_step * α j * radialScale (θ j ω) := by
    rw [hproc.recursion j ω]
    exact norm_qLearningStep_sub_le c γ ψ (fun _ x u ↦ ψ (x, u))
      (fun _ x u ↦ Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u)))
      (hα.nonneg j) (θ j ω) (X j ω) (U j ω) (X (j + 1) ω)
  have hdoeb_p (p : ℕ) := doeblin_tamedJointMatrix_lag_bound hP ψ hν hApU hε₀ hε₁
    (by positivity : 0 < ((1 : ℝ) / ((p : ℝ) + 1)) / 2) hMbd
  choose M_p hMp_pos hMp_bd using hdoeb_p
  let K_M (p : ℕ) : ℝ := C_step * (Real.exp (C_step * (M_p p : ℝ) * A_max) * (1 + B))
  let C_p (p : ℕ) : ℝ := L_h * K_M p +
    (M_p p : ℝ) * (Fintype.card A : ℝ) * M_bd * C_pol * C_step + L_f * K_M p
  have hKM_nn (p : ℕ) : 0 ≤ K_M p := by positivity
  have hmix_pk (p k : ℕ) (hk : M_p p ≤ k) : ∀ᵐ ω ∂μ,
      Set.indicator {ω' | ‖θ (k - M_p p) ω'‖ ≤ B} (fun _ ↦ (1 : ℝ)) ω *
        |μ[ξ k | ℱ (k - M_p p)] ω| ≤
        ((1 : ℝ) / ((p : ℝ) + 1)) / 2 + C_p p * ∑ j ∈ Finset.Ico (k - M_p p) k, α j := by
    set M := M_p p; set k₀ := k - M; have hk_eq : k₀ + M = k := Nat.sub_add_cancel hk
    let χ : Ω → ℝ := Set.indicator {ω' | ‖θ k₀ ω'‖ ≤ B} (fun _ ↦ (1 : ℝ))
    have hχ_meas : MeasurableSet[ℱ k₀] {ω' | ‖θ k₀ ω'‖ ≤ B} :=
      (continuous_norm.measurable.comp (hproc.theta_adapted k₀).measurable) measurableSet_Iic
    have hχ_sm0 : StronglyMeasurable[ℱ k₀] χ := stronglyMeasurable_const.indicator hχ_meas
    have hχ_smk : StronglyMeasurable[ℱ k] χ := hχ_sm0.mono (ℱ.mono (Nat.sub_le k M))
    have hχ_bd (ω' : Ω) : 0 ≤ χ ω' ∧ χ ω' ≤ 1 := by
      simp only [χ, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> norm_num
    have hχ_mul_bd {f : Ω → ℝ} {C : ℝ} (hC_nn : 0 ≤ C) (hf : ∀ ω', |f ω'| ≤ C) (ω' : Ω) :
        |χ ω' * f ω'| ≤ C := by
      rw [abs_mul, abs_of_nonneg (hχ_bd ω').1]
      exact (mul_le_mul_of_nonneg_right (hχ_bd ω').2 hC_nn).trans_eq (one_mul _) |>.trans'
        (mul_le_mul_of_nonneg_left (hf ω') (hχ_bd ω').1)
    have hθ_step_bd {ω' : Ω} (hω' : ‖θ k₀ ω'‖ ≤ B) :
        ‖θ k ω' - θ k₀ ω'‖ ≤ K_M p * ∑ j ∈ Finset.Ico k₀ k, α j := by
      have h1 := norm_theta_sub_le_of_step_bound (θ := fun j ↦ θ j ω') hα.nonneg hCstep hA hB
        (fun j ↦ hstep_norm j ω') k₀ M hω'
      rw [hk_eq] at h1
      exact h1
    have hh0_sm : StronglyMeasurable[ℱ k] (fun ω' ↦ h_trunc (θ k₀ ω') (X k ω', U k ω')) :=
      stronglyMeasurable_pair_comp ((hproc.theta_adapted k₀).mono (ℱ.mono (Nat.sub_le k M)))
        (hproc.state_adapted k) (hproc.action_adapted k) hh_cont
    have hh_int := integrable_of_sm_bound (ℱ.le k) (hh_sm k) M_bd
      (ae_of_all μ fun _ ↦ hh_bd _ _)
    have hhb_int := integrable_of_sm_bound (ℱ.le k) (hhb_sm k) M_bd
      (ae_of_all μ fun _ ↦ hhb_bd _)
    have hh0_int := integrable_of_sm_bound (ℱ.le k) hh0_sm M_bd (ae_of_all μ fun _ ↦ hh_bd _ _)
    have hχh_int := integrable_of_sm_bound (ℱ.le k) (hχ_smk.mul (hh_sm k)) M_bd
      (ae_of_all μ (hχ_mul_bd hMbd fun _ ↦ hh_bd _ _))
    have hχhb_int := integrable_of_sm_bound (ℱ.le k) (hχ_smk.mul (hhb_sm k)) M_bd
      (ae_of_all μ (hχ_mul_bd hMbd fun _ ↦ hhb_bd _))
    have hχh0_int := integrable_of_sm_bound (ℱ.le k) (hχ_smk.mul hh0_sm) M_bd
      (ae_of_all μ (hχ_mul_bd hMbd fun _ ↦ hh_bd _ _))
    have hχhb0_sm : StronglyMeasurable[ℱ k₀] (fun ω' ↦ χ ω' * hb_trunc (θ k₀ ω')) :=
      hχ_sm0.mul (hhb_cont.comp_stronglyMeasurable (hproc.theta_adapted k₀))
    have hχhb0_int := integrable_of_sm_bound (ℱ.le k₀) hχhb0_sm M_bd
      (ae_of_all μ (hχ_mul_bd hMbd fun _ ↦ hhb_bd _))
    have hχξ_int := integrable_of_sm_bound (ℱ.le k) (hχ_smk.mul (hξ_sm k)) (2 * M_bd)
      (ae_of_all μ (hχ_mul_bd (by positivity) (hξ_bd k)))
    have hp1 : ∀ᵐ ω ∂μ,
        |μ[fun ω' ↦ χ ω' * hProc k ω' | ℱ k₀] ω -
          μ[fun ω' ↦ χ ω' * h_trunc (θ k₀ ω') (X k ω', U k ω') | ℱ k₀] ω| ≤
        L_h * K_M p * ∑ j ∈ Finset.Ico k₀ k, α j :=
      abs_condExp_sub_le_of_ae_abs_le (ℱ.le k₀) hχh_int hχh0_int (ae_of_all μ fun ω' ↦ by
        simp only [Pi.mul_apply]
        by_cases hω' : ‖θ k₀ ω'‖ ≤ B
        · have hχ1 : χ ω' = 1 := Set.indicator_of_mem hω' _
          rw [hχ1, one_mul, one_mul]
          exact (hh_lip (θ k ω') (θ k₀ ω') (X k ω', U k ω')).trans
            (mul_le_mul_of_nonneg_left (hθ_step_bd hω') hLh) |>.trans_eq (by ring)
        · have hχ0 : χ ω' = 0 := Set.indicator_of_notMem hω' _
          rw [hχ0, zero_mul, zero_mul, sub_self, abs_zero]
          exact mul_nonneg (mul_nonneg hLh (hKM_nn p)) (Finset.sum_nonneg fun j _ ↦ hα.nonneg j))
    have hp2_raw := abs_condExp_tamed_markov_step_le hP c γ ψ ν hν hε₀.le hε₁.le κ
      (fun _ x u ↦ ψ (x, u)) (M_e := Mψ)
      (fun _ x u ↦ Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x, u)))
      hα.nonneg hproc k₀ M h_trunc M_bd hMbd hh_cont hh_bd
    have hpull_h0 := condExp_mul_of_stronglyMeasurable_left hχ_sm0 hχh0_int hh0_int
    have hpull_ξ := condExp_mul_of_stronglyMeasurable_left hχ_sm0 hχξ_int (hξ_int k)
    have hself_hb0 := ae_of_all μ
      (congrFun (condExp_of_stronglyMeasurable (ℱ.le k₀) hχhb0_sm hχhb0_int))
    have hp4 : ∀ᵐ ω ∂μ,
        |μ[fun ω' ↦ χ ω' * hb_trunc (θ k₀ ω') | ℱ k₀] ω -
          μ[fun ω' ↦ χ ω' * hbProc k ω' | ℱ k₀] ω| ≤
        L_f * K_M p * ∑ j ∈ Finset.Ico k₀ k, α j :=
      abs_condExp_sub_le_of_ae_abs_le (ℱ.le k₀) hχhb0_int hχhb_int (ae_of_all μ fun ω' ↦ by
        simp only [Pi.mul_apply]
        by_cases hω' : ‖θ k₀ ω'‖ ≤ B
        · have hχ1 : χ ω' = 1 := Set.indicator_of_mem hω' _
          rw [hχ1, one_mul, one_mul, abs_sub_comm]
          exact (hhb_lip (θ k ω') (θ k₀ ω')).trans
            (mul_le_mul_of_nonneg_left (hθ_step_bd hω') hLf) |>.trans_eq (by ring)
        · have hχ0 : χ ω' = 0 := Set.indicator_of_notMem hω' _
          rw [hχ0, zero_mul, zero_mul, sub_self, abs_zero]
          exact mul_nonneg (mul_nonneg hLf (hKM_nn p)) (Finset.sum_nonneg fun j _ ↦ hα.nonneg j))
    have hχξ_eq : (fun ω' ↦ χ ω' * ξ k ω') = (fun ω' ↦ χ ω' * hProc k ω') -
        (fun ω' ↦ χ ω' * hbProc k ω') := by
      ext ω'; dsimp only [ξ, Pi.sub_apply]; ring
    filter_upwards [hp1, hp2_raw, hpull_h0, hpull_ξ, hself_hb0, hp4,
      condExp_sub hχh_int hχhb_int (ℱ k₀)] with ω h1 h2 hph0 hpξ hshb h4 hsub
    simp only [Pi.mul_apply, Pi.sub_apply] at hph0 hpξ hshb hsub
    have hmul_abs : χ ω * |μ[ξ k | ℱ k₀] ω| = |μ[fun ω' ↦ χ ω' * ξ k ω' | ℱ k₀] ω| := by
      rw [← abs_of_nonneg (hχ_bd ω).1, ← abs_mul]
      change |χ ω * μ[ξ k | ℱ k₀] ω| = |μ[χ * ξ k | ℱ k₀] ω|
      rw [hpξ]
    have hsplit_eq : μ[fun ω' ↦ χ ω' * ξ k ω' | ℱ k₀] ω =
        μ[fun ω' ↦ χ ω' * hProc k ω' | ℱ k₀] ω - μ[fun ω' ↦ χ ω' * hbProc k ω' | ℱ k₀] ω := by
      rw [hχξ_eq]; exact hsub
    have h2' : |μ[fun ω' ↦ χ ω' * h_trunc (θ k₀ ω') (X k ω', U k ω') | ℱ k₀] ω -
        χ ω * ((tamedJointMatrix P ψ ν ε κ (θ k₀ ω) ^ M) *ᵥ h_trunc (θ k₀ ω))
          (X k₀ ω, U k₀ ω)| ≤
        (M : ℝ) * (Fintype.card A : ℝ) * M_bd * C_pol * C_step *
          ∑ j ∈ Finset.Ico k₀ k, α j := by
      change |μ[χ * fun ω' ↦ h_trunc (θ k₀ ω') (X k ω', U k ω') | ℱ k₀] ω - _| ≤ _
      rw [hph0, ← mul_sub, abs_mul, abs_of_nonneg (hχ_bd ω).1]
      have h2_eq := h2
      simp only [hk_eq] at h2_eq
      exact (mul_le_mul_of_nonneg_right (hχ_bd ω).2 (abs_nonneg _)).trans_eq (one_mul _) |>.trans
        h2_eq
    have h3 : |χ ω * ((tamedJointMatrix P ψ ν ε κ (θ k₀ ω) ^ M) *ᵥ h_trunc (θ k₀ ω))
          (X k₀ ω, U k₀ ω) - χ ω * hb_trunc (θ k₀ ω)| ≤
        ((1 : ℝ) / ((p : ℝ) + 1)) / 2 := by
      by_cases hω : ‖θ k₀ ω‖ ≤ B
      · have hχ1 : χ ω = 1 := Set.indicator_of_mem hω _
        rw [hχ1, one_mul, one_mul, hhb_eq_sum, clampθ_eq_self hω]
        exact hMp_bd p κ (θ k₀ ω) (h_trunc (θ k₀ ω)) (hh_bd (θ k₀ ω)) (X k₀ ω, U k₀ ω)
      · have hχ0 : χ ω = 0 := Set.indicator_of_notMem hω _
        rw [hχ0, zero_mul, zero_mul, sub_self, abs_zero]; positivity
    have h4' : |χ ω * hb_trunc (θ k₀ ω) - μ[fun ω' ↦ χ ω' * hbProc k ω' | ℱ k₀] ω| ≤
        L_f * K_M p * ∑ j ∈ Finset.Ico k₀ k, α j := by
      rw [← hshb]; exact h4
    rw [hmul_abs, hsplit_eq]
    set X1 := μ[fun ω' ↦ χ ω' * h_trunc (θ k₀ ω') (X k ω', U k ω') | ℱ k₀] ω
    set X2 := χ ω * ((tamedJointMatrix P ψ ν ε κ (θ k₀ ω) ^ M) *ᵥ h_trunc (θ k₀ ω))
      (X k₀ ω, U k₀ ω)
    set X3 := χ ω * hb_trunc (θ k₀ ω)
    calc |μ[fun ω' ↦ χ ω' * hProc k ω' | ℱ k₀] ω - μ[fun ω' ↦ χ ω' * hbProc k ω' | ℱ k₀] ω|
        ≤ |μ[fun ω' ↦ χ ω' * hProc k ω' | ℱ k₀] ω - X1| +
            (|X1 - X2| + (|X2 - X3| + |X3 - μ[fun ω' ↦ χ ω' * hbProc k ω' | ℱ k₀] ω|)) :=
          (abs_sub_le _ X1 _).trans (add_le_add le_rfl
            ((abs_sub_le _ X2 _).trans (add_le_add le_rfl (abs_sub_le _ X3 _))))
      _ ≤ L_h * K_M p * ∑ j ∈ Finset.Ico k₀ k, α j +
            ((M : ℝ) * (Fintype.card A : ℝ) * M_bd * C_pol * C_step *
              ∑ j ∈ Finset.Ico k₀ k, α j +
              (((1 : ℝ) / ((p : ℝ) + 1)) / 2 + L_f * K_M p * ∑ j ∈ Finset.Ico k₀ k, α j)) :=
          add_le_add h1 (add_le_add h2' (add_le_add h3 h4'))
      _ = ((1 : ℝ) / ((p : ℝ) + 1)) / 2 + C_p p * ∑ j ∈ Finset.Ico k₀ k, α j := by
          simp only [C_p, M]; ring
  have hmix_all : ∀ᵐ ω ∂μ, ∀ p k : ℕ, M_p p ≤ k →
      Set.indicator {ω' | ‖θ (k - M_p p) ω'‖ ≤ B} (fun _ ↦ (1 : ℝ)) ω *
        |μ[ξ k | ℱ (k - M_p p)] ω| ≤
        ((1 : ℝ) / ((p : ℝ) + 1)) / 2 + C_p p * ∑ j ∈ Finset.Ico (k - M_p p) k, α j :=
    ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun k ↦
      if hk : M_p p ≤ k then (hmix_pk p k hk).mono fun ω hω _ ↦ hω
      else ae_of_all μ fun _ hk' ↦ (hk hk').elim
  have hcond_self : ∀ᵐ ω ∂μ, ∀ k : ℕ, μ[ξ k | ℱ k] ω = ξ k ω :=
    ae_all_iff.mpr fun k ↦
      (condExp_of_stronglyMeasurable (ℱ.le k) (hξ_sm k) (hξ_int k)).eventuallyEq
  have htele_sum (f : ℕ → ℝ) (n : ℕ) :
      ∑ r ∈ Finset.range n, (f r - f (r + 1)) = f 0 - f n := by
    induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hIco_tendsto (M : ℕ) :
      Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.Ico (k - M) k, α j) atTop (𝓝 0) := by
    by_cases hM0 : M = 0
    · subst hM0; simp
    · rw [Metric.tendsto_atTop]; intro δ hδ
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hα.tendsto_zero (δ / (2 * (M : ℝ))) (by positivity)
      refine ⟨K + M, fun k hk ↦ ?_⟩
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico (k - M) k, α j :=
        Finset.sum_nonneg fun j _ ↦ hα.nonneg j
      have hsum_le : ∑ j ∈ Finset.Ico (k - M) k, α j ≤ δ / 2 := calc
        ∑ j ∈ Finset.Ico (k - M) k, α j ≤ ∑ _j ∈ Finset.Ico (k - M) k, δ / (2 * (M : ℝ)) :=
            Finset.sum_le_sum fun j hj ↦ by
              have hj_lt := hK j (by have := (Finset.mem_Ico.mp hj).1; omega)
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (hα.nonneg j)] at hj_lt; exact hj_lt.le
        _ ≤ (M : ℝ) * (δ / (2 * (M : ℝ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (by rw [Nat.card_Ico]; omega : (Finset.Ico (k - M) k).card ≤ M)
        _ = δ / 2 := by rw [mul_div_assoc', mul_comm (M : ℝ) δ, mul_div_mul_right _ _ hM_pos.ne']
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]; linarith
  filter_upwards [hubq, hD1_conv, ae_all_iff.mpr hDlag_conv, hcond_self, hmix_all]
    with ω hω_ubq ⟨s1, hs1⟩ hdl hself hmix
  choose sLag hsLag using hdl
  rw [isKushnerClarkNoise_iff]
  intro T hT ε_kc hεkc
  obtain ⟨p, hp⟩ := exists_nat_one_div_lt (by positivity : 0 < ε_kc / (2 * (T + 1)))
  set η : ℝ := (1 : ℝ) / ((p : ℝ) + 1)
  set M := M_p p
  have hM_pos : 1 ≤ M := hMp_pos p
  have hη_pos : 0 < η := by positivity
  have hη_lt : η * T < ε_kc / 2 := calc
    η * T ≤ η * (T + 1) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
    _ < (ε_kc / (2 * (T + 1))) * (T + 1) := mul_lt_mul_of_pos_right hp (by positivity)
    _ = ε_kc / 2 := by field_simp [(by positivity : T + 1 ≠ 0)]
  obtain ⟨N_B, hNB⟩ := eventually_atTop.mp hω_ubq
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hs1.cauchySeq (ε_kc / 4) (by positivity)
  have hNlag : ∀ r : ℕ, ∃ N_r : ℕ, ∀ n ≥ N_r, ∀ m ≥ n,
      |∑ j ∈ Finset.Ico n m, α (j + r + 1) * D_lag r j ω| < ε_kc / (4 * (M : ℝ)) := by
    intro r
    have hM_cast : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    obtain ⟨Nr, hNr⟩ := Metric.cauchySeq_iff.mp (hsLag r).cauchySeq
      (ε_kc / (4 * (M : ℝ))) (by positivity)
    refine ⟨Nr, fun n hn m hnm ↦ ?_⟩
    have hsub := weightedNoiseSum_sub_of_le (fun j _ ↦ α (j + r + 1)) (D_lag r) hnm ω
    simp only [smul_eq_mul] at hsub
    rw [← hsub, ← Real.dist_eq]
    exact hNr m (le_trans hn hnm) n hn
  choose Nr hNr using hNlag
  set N₂ := M + (Finset.range M).sup Nr
  have hlim_mix : Tendsto (fun k ↦ C_p p * ∑ j ∈ Finset.Ico (k - M) k, α j) atTop (𝓝 0) := by
    simpa using (hIco_tendsto M).const_mul (C_p p)
  obtain ⟨N₃, hN₃⟩ :=
    eventually_atTop.mp (hlim_mix.eventually (gt_mem_nhds (by positivity : 0 < η / 2)))
  refine ⟨max (max (N_B + M) N₁) (max N₂ N₃), fun n hn m hnm hclk ↦ ?_⟩
  have hn_B : N_B + M ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn_1 : N₁ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_2 : N₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_3 : N₃ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hM_le_n : M ≤ n := le_trans (Nat.le_add_right M _) hn_2
  have hsum_D1 : |∑ k ∈ Finset.Ico n m, α k * D_one k ω| < ε_kc / 4 := by
    have hsub := weightedNoiseSum_sub_of_le (fun k _ ↦ α k) D_one hnm ω
    simp only [smul_eq_mul] at hsub
    rw [← hsub, ← Real.dist_eq]
    exact hN₁ m (le_trans hn_1 hnm) n hn_1
  have hsum_lag : |∑ r ∈ Finset.range M, ∑ k ∈ Finset.Ico n m, α k * D_lag r (k - (r + 1)) ω| <
      ε_kc / 4 := by
    calc |∑ r ∈ Finset.range M, ∑ k ∈ Finset.Ico n m, α k * D_lag r (k - (r + 1)) ω|
        ≤ ∑ r ∈ Finset.range M, |∑ k ∈ Finset.Ico n m, α k * D_lag r (k - (r + 1)) ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _r ∈ Finset.range M, ε_kc / (4 * (M : ℝ)) := by
          refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hM_pos⟩ fun r hr ↦ ?_
          have hrM : r < M := Finset.mem_range.mp hr
          rw [sum_Ico_shift_eq hrM hM_le_n hnm ω]
          have hnr_le : Nr r ≤ n - (r + 1) := by
            have hle := Finset.le_sup (f := Nr) hr
            dsimp only [N₂] at hn_2; omega
          exact hNr r (n - (r + 1)) hnr_le (m - (r + 1)) (by omega)
      _ = ε_kc / 4 := by
          have hM0 : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM_pos).ne'
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hM0]
  have hsum_mix : |∑ k ∈ Finset.Ico n m, α k * μ[ξ k | ℱ (k - M)] ω| ≤ η * T := by
    have hpt (k : ℕ) (hk : k ∈ Finset.Ico n m) : |μ[ξ k | ℱ (k - M)] ω| ≤ η := by
      have hkn : n ≤ k := (Finset.mem_Ico.mp hk).1
      have hkM : M ≤ k := le_trans hM_le_n hkn
      have hkB : ‖θ (k - M) ω‖ ≤ B := hNB (k - M) (by omega)
      have hmix_k := hmix p k hkM
      rw [Set.indicator_of_mem hkB, one_mul] at hmix_k
      linarith [hN₃ k (le_trans hn_3 hkn)]
    calc |∑ k ∈ Finset.Ico n m, α k * μ[ξ k | ℱ (k - M)] ω|
        ≤ ∑ k ∈ Finset.Ico n m, |α k * μ[ξ k | ℱ (k - M)] ω| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.Ico n m, α k * |μ[ξ k | ℱ (k - M)] ω| :=
          Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hα.nonneg k)]
      _ ≤ ∑ k ∈ Finset.Ico n m, α k * η := Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left (hpt k hk) (hα.nonneg k)
      _ = (∑ k ∈ Finset.Ico n m, α k) * η := (Finset.sum_mul ..).symm
      _ = (stepClock α m - stepClock α n) * η := by rw [stepClock_sub_of_le hnm]
      _ ≤ T * η := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
      _ = η * T := mul_comm _ _
  have hsplit_sum :
      (∑ k ∈ Finset.Ico n m, α k • (gProc k ω - hbProc k ω)) =
        (∑ k ∈ Finset.Ico n m, α k * D_one k ω) +
        (∑ k ∈ Finset.Ico n m, α k * μ[ξ k | ℱ (k - M)] ω) +
        (∑ r ∈ Finset.range M, ∑ k ∈ Finset.Ico n m, α k * D_lag r (k - (r + 1)) ω) := by
    have hpt (k : ℕ) (hk : k ∈ Finset.Ico n m) :
        α k • (gProc k ω - hbProc k ω) = α k * D_one k ω +
          α k * μ[ξ k | ℱ (k - M)] ω +
          ∑ r ∈ Finset.range M, α k * D_lag r (k - (r + 1)) ω := by
      have hkM : M ≤ k := le_trans hM_le_n (Finset.mem_Ico.mp hk).1
      have hxi_tele : ξ k ω = μ[ξ k | ℱ (k - M)] ω +
          ∑ r ∈ Finset.range M, D_lag r (k - (r + 1)) ω := by
        have hterm : ∑ r ∈ Finset.range M, D_lag r (k - (r + 1)) ω =
            ∑ r ∈ Finset.range M, (μ[ξ k | ℱ (k - r)] ω - μ[ξ k | ℱ (k - (r + 1))] ω) :=
          Finset.sum_congr rfl fun r hr ↦ by
            have hrM : r < M := Finset.mem_range.mp hr
            simp only [D_lag, show (k - (r + 1)) + r + 1 = k by omega,
              show (k - (r + 1)) + 1 = k - r by omega]
        rw [hterm, htele_sum (fun r ↦ μ[ξ k | ℱ (k - r)] ω) M, Nat.sub_zero, hself k]; ring
      have hg_split : gProc k ω - hbProc k ω =
          D_one k ω + μ[ξ k | ℱ (k - M)] ω + ∑ r ∈ Finset.range M, D_lag r (k - (r + 1)) ω := by
        rw [show gProc k ω - hbProc k ω = D_one k ω + ξ k ω by dsimp only [D_one, ξ]; ring,
          hxi_tele]; ring
      rw [smul_eq_mul, hg_split, mul_add, mul_add, Finset.mul_sum]
    calc (∑ k ∈ Finset.Ico n m, α k • (gProc k ω - hbProc k ω))
        = ∑ k ∈ Finset.Ico n m, (α k * D_one k ω + α k * μ[ξ k | ℱ (k - M)] ω +
            ∑ r ∈ Finset.range M, α k * D_lag r (k - (r + 1)) ω) :=
          Finset.sum_congr rfl hpt
      _ = (∑ k ∈ Finset.Ico n m, (α k * D_one k ω + α k * μ[ξ k | ℱ (k - M)] ω)) +
            ∑ k ∈ Finset.Ico n m, ∑ r ∈ Finset.range M, α k * D_lag r (k - (r + 1)) ω :=
          Finset.sum_add_distrib
      _ = (∑ k ∈ Finset.Ico n m, α k * D_one k ω) +
            (∑ k ∈ Finset.Ico n m, α k * μ[ξ k | ℱ (k - M)] ω) +
            ∑ r ∈ Finset.range M, ∑ k ∈ Finset.Ico n m, α k * D_lag r (k - (r + 1)) ω := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
  change ‖∑ k ∈ Finset.Ico n m, α k • (gProc k ω - hbProc k ω)‖ < ε_kc
  rw [hsplit_sum, Real.norm_eq_abs]
  calc |((∑ k ∈ Finset.Ico n m, α k * D_one k ω) +
          (∑ k ∈ Finset.Ico n m, α k * μ[ξ k | ℱ (k - M)] ω)) +
          ∑ r ∈ Finset.range M, ∑ k ∈ Finset.Ico n m, α k * D_lag r (k - (r + 1)) ω|
      ≤ |∑ k ∈ Finset.Ico n m, α k * D_one k ω| +
          |∑ k ∈ Finset.Ico n m, α k * μ[ξ k | ℱ (k - M)] ω| +
          |∑ r ∈ Finset.range M, ∑ k ∈ Finset.Ico n m, α k * D_lag r (k - (r + 1)) ω| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε_kc / 4 + ε_kc / 2 + ε_kc / 4 := by linarith
    _ = ε_kc := by ring

end TruncatedNoise

section BenaimConvergence

/-- **Proposition `t:ben99` (1D Almost-Sure Sample-Path Convergence for Tamed PBE Q-Learning)**:
under the oblivious aperiodic-unichain and positive-definite autocorrelation assumptions in
dimension $d = 1$, for every $\varepsilon \in (0, \varepsilon_\gamma)$ and $\kappa \ge \kappa_0$,
the equilibrium set $\Theta^* = \{\theta : \bar{f}(\theta) = 0\}$ is nonempty and finite, and
for any Robbins–Monro step-size sequence `IsRobbinsMonroStepSize α` (allowing $\alpha_n = 0$)
and any filtered Markovian PBE Q-learning process, $\theta_n(\omega) \to \theta^*(\omega) \in
\Theta^*$ almost surely. -/
theorem prop_ben99 {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin 1)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef : (autocorrelationMatrix ψ
      (jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef) :
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ,
      ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        ({θ : EuclideanSpace ℝ (Fin 1) | tamedPbeMeanFlow P c γ ψ ν ε κ θ = 0}).Nonempty ∧
          ({θ : EuclideanSpace ℝ (Fin 1) | tamedPbeMeanFlow P c γ ψ ν ε κ θ = 0}).Finite ∧
          ∀ {α : ℕ → ℝ}, IsRobbinsMonroStepSize α →
            ∀ {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
              {θ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)} {X : ℕ → Ω → S} {U : ℕ → Ω → A},
              IsTamedQLearningProcess P c γ ψ ν ε κ (fun _ x u ↦ ψ (x, u)) α ℱ μ θ X U →
              ∀ᵐ ω ∂μ, ∃ θStar ∈ {θ' | tamedPbeMeanFlow P c γ ψ ν ε κ θ' = 0},
                Tendsto (fun n ↦ θ n ω) atTop (𝓝 θStar) := by
  classical
  have hS_ne : Nonempty S := hApU.isUnichain.nonempty
  obtain ⟨ε₁, hε₁0, hε₁1, hfin⟩ := prop_ben99_finite_roots hP c hγ₀ hγ₁ ψ hν hApU hPosDef
  obtain ⟨ε₂, hε₂0, hε₂1, hubq⟩ := prop_Qtamed_ubq (Ω := Ω) (mΩ := mΩ)
    hP c hγ₀ hγ₁ ψ hν hApU hPosDef
  refine ⟨min ε₁ ε₂, lt_min hε₁0 hε₂0, lt_of_le_of_lt (min_le_left _ _) hε₁1, fun ε hε ↦ ?_⟩
  obtain ⟨κ₁, hκ₁, hκ_fin⟩ := hfin ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  obtain ⟨κ₂, hκ₂, hκ_ubq⟩ := hubq ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  refine ⟨max κ₁ κ₂, lt_of_lt_of_le hκ₁ (le_max_left _ _), fun κ hκ ↦ ?_⟩
  obtain ⟨hne, hfinite, -, -⟩ := hκ_fin κ (le_trans (le_max_left _ _) hκ)
  obtain ⟨B, hB, hB_ubq⟩ := hκ_ubq κ (le_trans (le_max_right _ _) hκ)
  refine ⟨hne, hfinite, fun {α} hα {ℱ μ} _ {θ X U} hproc ↦ ?_⟩
  have hε_lt1 : ε < 1 := lt_trans hε.2 (lt_of_le_of_lt (min_le_right _ _) hε₂1)
  obtain ⟨M_f, hMf, L_f, hLf, hflow_bd, hflow_lip⟩ :=
    norm_tamedPbeMeanFlow_le_and_lip hP c γ ψ hν hApU hε.1 hε_lt1 κ (by positivity : 0 ≤ B + 1)
  let f : ℝ → ℝ := fun t ↦
    euclideanSpaceFinOneEquiv.symm (tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t))
  have hf_root_iff (t : ℝ) :
      f t = 0 ↔ tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t) = 0 := by
    constructor
    · intro ht
      rw [← euclideanSpaceFinOneEquiv.apply_symm_apply
          (tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t)),
        show euclideanSpaceFinOneEquiv.symm
          (tamedPbeMeanFlow P c γ ψ ν ε κ (euclideanSpaceFinOneEquiv t)) = f t from rfl, ht]
      exact map_zero _
    · intro ht; dsimp only [f]; rw [ht, map_zero]
  have hf_fin : {t ∈ Set.Icc (-B) B | f t = 0}.Finite := by
    refine Set.Finite.subset
      (hfinite.preimage euclideanSpaceFinOneEquiv.injective.injOn) fun t ht ↦ ?_
    exact (hf_root_iff t).mp ht.2
  have hf_bdd : ∀ t ∈ Set.Icc (-(B + 1)) (B + 1), |f t| ≤ M_f := fun t ht ↦ by
    have hnorm : ‖euclideanSpaceFinOneEquiv t‖ ≤ B + 1 := by
      rw [euclideanSpaceFinOneEquiv.norm_map, Real.norm_eq_abs, abs_le]; exact ht
    dsimp only [f]
    rw [← Real.norm_eq_abs, euclideanSpaceFinOneEquiv.symm.norm_map]
    exact hflow_bd _ hnorm
  have hf_lip : ∀ t₁ ∈ Set.Icc (-(B + 1)) (B + 1), ∀ t₂ ∈ Set.Icc (-(B + 1)) (B + 1),
      |f t₁ - f t₂| ≤ L_f * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ ↦ by
    have hn₁ : ‖euclideanSpaceFinOneEquiv t₁‖ ≤ B + 1 := by
      rw [euclideanSpaceFinOneEquiv.norm_map, Real.norm_eq_abs, abs_le]; exact ht₁
    have hn₂ : ‖euclideanSpaceFinOneEquiv t₂‖ ≤ B + 1 := by
      rw [euclideanSpaceFinOneEquiv.norm_map, Real.norm_eq_abs, abs_le]; exact ht₂
    dsimp only [f]
    rw [← map_sub euclideanSpaceFinOneEquiv.symm, ← Real.norm_eq_abs,
      euclideanSpaceFinOneEquiv.symm.norm_map]
    refine (hflow_lip _ _ hn₁ hn₂).trans_eq ?_
    rw [← map_sub euclideanSpaceFinOneEquiv, euclideanSpaceFinOneEquiv.norm_map, Real.norm_eq_abs]
  have hα' := isRobbinsMonroStepSize_comp_posStepIdx hα
  have h_ae_ubq := hB_ubq hα hproc
  have h_ae_kc := ae_isKushnerClarkNoise_tamedQLearning_oneDim hP c γ ψ hν hApU hε.1 hε_lt1 κ
    hB.le hα hproc (h_ae_ubq.mono fun _ h ↦ h.1)
  filter_upwards [h_ae_ubq, h_ae_kc] with ω ⟨hω_ubq, _⟩ hω_kc
  obtain ⟨N_B, hNB⟩ := eventually_atTop.mp hω_ubq
  let a : ℕ → ℝ := fun m ↦ α (posStepIdx α m)
  let x : ℕ → ℝ := fun m ↦ clampR B (euclideanSpaceFinOneEquiv.symm (θ (posStepIdx α m) ω))
  let ζ' : ℕ → ℝ := fun m ↦
    euclideanSpaceFinOneEquiv.symm (tdError c γ ψ (clampθ B (θ (posStepIdx α m) ω))
      (X (posStepIdx α m) ω) (U (posStepIdx α m) ω) (X (posStepIdx α m + 1) ω) •
      ψ (X (posStepIdx α m) ω, U (posStepIdx α m) ω)) -
    euclideanSpaceFinOneEquiv.symm
      (tamedPbeMeanFlow P c γ ψ ν ε κ (clampθ B (θ (posStepIdx α m) ω)))
  let b' : ℕ → ℝ := fun m ↦ (x (m + 1) - x m) / a m - (f (x m) + ζ' m)
  have hno (j : ℕ) (hj : j ∉ Set.range (posStepIdx α)) : θ (j + 1) ω = θ j ω := by
    rw [hproc.recursion j ω, eq_zero_of_notMem_range_posStepIdx hα hj]
    rw [qLearningStep_eq, zero_smul, add_zero]
  have hstep_succ (m : ℕ) : θ (posStepIdx α (m + 1)) ω = θ (posStepIdx α m + 1) ω :=
    (eq_of_between_posStepIdx (θ := fun n ↦ θ n ω) hα hno m
      (Nat.lt_succ_self (posStepIdx α m))
      (Nat.succ_le_of_lt ((posStepIdx_strictMono hα) (Nat.lt_succ_self m)))).symm
  have hx_mem (m : ℕ) : x m ∈ Set.Icc (-B) B := abs_le.mp (abs_clampR_le hB.le _)
  have hrec (m : ℕ) : x (m + 1) = x m + a m * (f (x m) + ζ' m + b' m) := by
    have hne : a m ≠ 0 := (posStepIdx_pos hα m).ne'
    dsimp only [b']; field_simp [hne]; ring
  have hb_zero (m : ℕ) (hm : N_B ≤ m) : b' m = 0 := by
    have hkm_ge : N_B ≤ posStepIdx α m := le_trans hm ((posStepIdx_strictMono hα).id_le m)
    have hkm1_ge : N_B ≤ posStepIdx α (m + 1) :=
      le_trans (Nat.le_succ_of_le hm) ((posStepIdx_strictMono hα).id_le (m + 1))
    have hm_le : ‖θ (posStepIdx α m) ω‖ ≤ B := hNB _ hkm_ge
    have hm1_le : ‖θ (posStepIdx α (m + 1)) ω‖ ≤ B := hNB _ hkm1_ge
    have hof_le : |euclideanSpaceFinOneEquiv.symm (θ (posStepIdx α m) ω)| ≤ B := by
      rwa [← Real.norm_eq_abs, euclideanSpaceFinOneEquiv.symm.norm_map]
    have hof1_le : |euclideanSpaceFinOneEquiv.symm (θ (posStepIdx α (m + 1)) ω)| ≤ B := by
      rwa [← Real.norm_eq_abs, euclideanSpaceFinOneEquiv.symm.norm_map]
    have hxm : x m = euclideanSpaceFinOneEquiv.symm (θ (posStepIdx α m) ω) :=
      clampR_eq_self hof_le
    have hxm1 : x (m + 1) = euclideanSpaceFinOneEquiv.symm (θ (posStepIdx α m + 1) ω) := by
      dsimp only [x]; rw [clampR_eq_self hof1_le, hstep_succ]
    have hclamp_eq : clampθ B (θ (posStepIdx α m) ω) = θ (posStepIdx α m) ω :=
      clampθ_eq_self hm_le
    have hdiff_eq : x (m + 1) - x m = a m * (f (x m) + ζ' m) := by
      rw [hxm, hxm1, hproc.recursion (posStepIdx α m) ω]
      dsimp only [f, ζ', a]
      rw [euclideanSpaceFinOneEquiv.apply_symm_apply, hclamp_eq, qLearningStep_eq]
      simp only [euclideanSpaceFinOneEquiv_symm_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    dsimp only [b']; rw [hdiff_eq, mul_div_cancel_left₀ _ (posStepIdx_pos hα m).ne', sub_self]
  have hb_lim : Tendsto b' atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N_B, fun m hm ↦ (hb_zero m hm).symm⟩)
  have hζ' : IsKushnerClarkNoise a ζ' := isKushnerClarkNoise_comp_posStepIdx hα hω_kc
  obtain ⟨xStar, -, hxStar_f, hx_lim⟩ := tendsto_of_ben99_1d_perturbed_ode hB hMf hLf hf_fin
    hf_bdd hf_lip (posStepIdx_pos hα) hα'.not_summable hα'.tendsto_zero hx_mem hrec hζ' hb_lim
  refine ⟨euclideanSpaceFinOneEquiv xStar, (hf_root_iff xStar).mp hxStar_f, ?_⟩
  have hsub_lim : Tendsto (fun m ↦ θ (posStepIdx α m) ω) atTop
      (𝓝 (euclideanSpaceFinOneEquiv xStar)) := by
    have h1 := euclideanSpaceFinOneEquiv.continuous.continuousAt.tendsto.comp hx_lim
    refine h1.congr' (eventually_atTop.mpr ⟨N_B, fun m hm ↦ ?_⟩)
    have hkm_ge : N_B ≤ posStepIdx α m := le_trans hm ((posStepIdx_strictMono hα).id_le m)
    have hof_le : |euclideanSpaceFinOneEquiv.symm (θ (posStepIdx α m) ω)| ≤ B := by
      rw [← Real.norm_eq_abs, euclideanSpaceFinOneEquiv.symm.norm_map]
      exact hNB _ hkm_ge
    dsimp only [Function.comp_def, x]
    rw [clampR_eq_self hof_le, euclideanSpaceFinOneEquiv.apply_symm_apply]
  exact tendsto_of_tendsto_comp_posStepIdx hα hno hsub_lim

end BenaimConvergence

end Papers.arxiv_2602_06146
