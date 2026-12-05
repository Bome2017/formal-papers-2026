module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nianli Peng, Geoffrey J. Gordon, Kianté
   Brantley, "Policy as Data: Replay-Based Policy Dual Averaging via Advantage Regression",
   arXiv:2610.04638 (v1), https://arxiv.org/abs/2610.04638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04638.DensitySurrogate

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Joint Non-Vacuity Witnesses on Finite MDPs

Constructs explicit 2-state, 2-action Markov decision processes on `Fin 2 × Fin 2` verifying that
all standing and local hypotheses of the main theorems (`fitted_replay_value_bound`,
`unregularized_value_bound`, `fitted_replay_value_bound_densityWeightedWindowScore`, and
`annealed_unregularized_rate`) are jointly inhabited: Witness 1 uses the action-dependent
transition kernel `witnessKernel` with non-constant `witnessReward`, while Witness 2 uses
uniform transitions `uniformFin2`, non-constant state reward, and decaying $\lambda_T = T^{-1/3}$,
both with distinct softmax and comparator policies, finite replay coverage, and path stability.

## Main declarations

- `Papers.«arxiv-2610.04638».uniformFin2`, `Papers.«arxiv-2610.04638».witnessKernel`,
  `Papers.«arxiv-2610.04638».witnessReward`: uniform distribution, action-dependent transition
  kernel, and non-constant reward on `Fin 2 × Fin 2`.
- `Papers.«arxiv-2610.04638».witness_fitted_replay_hypotheses_jointly_inhabited`: joint
  non-vacuity witness for `fitted_replay_value_bound`, `unregularized_value_bound`, and
  `fitted_replay_value_bound_densityWeightedWindowScore`.
- `Papers.«arxiv-2610.04638».witness_annealed_rate_jointly_inhabited`: joint non-vacuity witness
  for `annealed_unregularized_rate` with $\lambda_T = T^{-1/3} \to 0$.

## Source correspondence

Non-vacuity verification for Theorem 5.1, Corollary 5.2, Corollary F.11, and Corollary F.12 in
`main_arxiv.tex` (`arXiv:2610.04638v1`).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open ProbabilityTheory

namespace Papers.arxiv_2610_04638

section NonVacuityWitnesses

/-- Uniform probability mass function on `Fin 2`. -/
def uniformFin2 : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ ENNReal.ofReal (1 / 2)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

/-- Pointwise evaluation formula for `uniformFin2`. -/
@[simp, grind =]
lemma uniformFin2_apply (x : Fin 2) : uniformFin2 x = ENNReal.ofReal (1 / 2) := by
  rw [uniformFin2, PMF.ofFintype_apply]

private lemma uniformFin2_toReal (x : Fin 2) : (uniformFin2 x).toReal = 1 / 2 := by
  rw [uniformFin2_apply, ENNReal.toReal_ofReal (by norm_num)]

/-- Action-dependent Markov transition kernel on `Fin 2 × Fin 2`: action `a` moves to state `a`
with probability `3 / 4` and to the other state with probability `1 / 4`. -/
def witnessKernel (_s a : Fin 2) : PMF (Fin 2) :=
  PMF.ofFintype
    (fun s' : Fin 2 ↦ ENNReal.ofReal (if s' = a then 3 / 4 else 1 / 4)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> norm_num), Fin.sum_univ_two]
      fin_cases a <;> norm_num)

/-- Non-constant reward function on `Fin 2 × Fin 2`: `1` at `(0, 0)` and `0` elsewhere. -/
def witnessReward (s a : Fin 2) : ℝ :=
  if s = 0 ∧ a = 0 then 1 else 0

/-- Definitional unfolding of `witnessReward`. -/
lemma witnessReward_def (s a : Fin 2) :
    witnessReward s a = if s = 0 ∧ a = 0 then 1 else 0 := (rfl)

private lemma stateDist_ge_one_sub_mul {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) (π : S → PMF A) (s' : S) :
    (1 - γ) * (ρ₀ s').toReal ≤ stateDist P hγ₀ hγ₁ ρ₀ π s' := by
  rw [stateDist_apply, discountedStateDist_flow_eq]
  have hnn : 0 ≤ γ * ∑ s : S, ∑ a : A,
      discountedStateDist P hγ₀ hγ₁ (fun s₁ ↦ (ρ₀ s₁).toReal) π s * (π s a).toReal *
        (P s a s').toReal :=
    mul_nonneg hγ₀ (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (mul_nonneg
        (discountedStateDist_nonneg P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg) π s)
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
  linarith

private lemma stateDist_le_one {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) (π : S → PMF A) (s : S) :
    stateDist P hγ₀ hγ₁ ρ₀ π s ≤ 1 := by
  calc
    stateDist P hγ₀ hγ₁ ρ₀ π s
      ≤ ∑ s' : S, stateDist P hγ₀ hγ₁ ρ₀ π s' :=
          Finset.single_le_sum (fun s' _ ↦ stateDist_nonneg P hγ₀ hγ₁ ρ₀ π s') (Finset.mem_univ s)
    _ = 1 := sum_stateDist_eq_one P hγ₀ hγ₁ ρ₀ π

private lemma gibbsPMF_witnessReward_ge_quarter (s a : Fin 2) :
    (1 / 4 : ℝ) ≤ (gibbsPMF 1 (witnessReward s) a).toReal := by
  rw [toReal_gibbsPMF_apply, gibbsWeight_def]
  simp only [div_one]
  have hexp1 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
  have hnum : (1 : ℝ) ≤ Real.exp (witnessReward s a) := by
    refine Real.one_le_exp ?_
    rw [witnessReward_def]
    split_ifs <;> norm_num
  have hden_pos : 0 < ∑ b : Fin 2, Real.exp (witnessReward s b) :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hden_le : ∑ b : Fin 2, Real.exp (witnessReward s b) ≤ 4 := by
    rw [Fin.sum_univ_two]
    fin_cases s <;> simp [witnessReward_def] <;> linarith
  rw [le_div_iff₀ hden_pos]
  linarith

/-- Joint non-vacuity witness for `fitted_replay_value_bound`, `unregularized_value_bound`, and
`fitted_replay_value_bound_densityWeightedWindowScore` on the non-degenerate 2-state, 2-action
MDP `(witnessKernel, witnessReward)` with $\gamma = 1/2$, $\zeta = 2/3$, $\lambda = 1$,
$\beta = 0$, $C_\pi = 1$, $C_{\mathrm{cov}} = 16$, and $\bar\epsilon_{\mathrm{fit}} = 5$. -/
theorem witness_fitted_replay_hypotheses_jointly_inhabited :
    let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
    let ρ₀ : PMF (Fin 2) := uniformFin2
    let Z : ℕ → Fin 2 → Fin 2 → ℝ := fun _ ↦ witnessReward
    let πs : ℕ → Fin 2 → PMF (Fin 2) := fun _ ↦ softmaxPolicy 1 witnessReward
    let πStar : Fin 2 → PMF (Fin 2) := fun _ ↦ PMF.pure 0
    (∀ s a, |witnessReward s a| ≤ 1) ∧
    (∀ t : ℕ, 2 ≤ t → πs t = learnedReadout 1 0 Z t) ∧
    PathStability πs 1 ∧
    ReplayErrorBounds (2 / 3 : ℝ) 5 0 0 (fun k sa ↦ Z k sa.1 sa.2)
      (replayBayesTarget witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ))
      (replayBayesTarget witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ))
      (replayBayesTarget witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ))
      (replayMarginal witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ)) ∧
    ReplayErrorBounds (2 / 3 : ℝ) 5 0 0 (fun k sa ↦ Z k sa.1 sa.2)
      (densityWeightedWindowScore witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ))
      (densityWeightedWindowScore witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ))
      (densityWeightedWindowScore witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ))
      (replayMarginal witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ)) ∧
    (∀ t : ℕ, 2 ≤ t →
      coverageCoeff (stateDist witnessKernel hγ₀ hγ₁ ρ₀ πStar)
        (replayMarginal witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t) ≤ ENNReal.ofReal 16) ∧
    (πStar ≠ πs 2) := by
  intro hγ₀ hγ₁ ρ₀ Z πs πStar
  have hRmax : ∀ s a, |witnessReward s a| ≤ 1 := fun s a ↦ by
    rw [witnessReward_def]
    split_ifs <;> norm_num
  have hread : ∀ t : ℕ, 2 ≤ t → πs t = learnedReadout 1 0 Z t := fun t _ ↦ by
    simp only [πs, Z, learnedReadout_def, tempSchedule_def, zero_div, add_zero]
  have hstab : PathStability πs 1 := by
    rw [pathStability_iff]
    refine ⟨by norm_num, fun k hk ↦ ?_⟩
    have hzero : supPolicyL1Dist (πs (k + 1)) (πs k) = 0 := by
      rw [supPolicyL1Dist_def]
      refine norm_eq_zero.mpr (funext fun s ↦ ?_)
      rw [policyL1Dist_def]
      exact Finset.sum_eq_zero fun a _ ↦ by simp [πs]
    rw [hzero]
    positivity
  have hrep : ReplayErrorBounds (2 / 3 : ℝ) 5 0 0 (fun k sa ↦ Z k sa.1 sa.2)
      (replayBayesTarget witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ))
      (replayBayesTarget witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ))
      (replayBayesTarget witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ))
      (replayMarginal witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ)) := by
    rw [replayErrorBounds_iff]
    refine ⟨fun T hT ↦ ?_, fun t _ ↦ ?_, fun T _ ↦ ?_⟩
    · have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
        have : (2 : ℝ) ≤ T := by exact_mod_cast hT
        linarith
      have hcard_Icc : ((Finset.Icc 2 T).card : ℝ) = (T : ℝ) - 1 := by
        rw [Nat.card_Icc]
        have : T + 1 - 2 = T - 1 := by omega
        rw [this, Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
      have hpt : ∀ t ∈ Finset.Icc 2 T,
          windowL2Norm (replayMarginal witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t)
            ((fun sa : Fin 2 × Fin 2 ↦ Z (t - 1) sa.1 sa.2) -
              replayBayesTarget witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t) ≤ 5 := by
        intro t ht_mem
        have ht : 2 ≤ t := (Finset.mem_Icc.mp ht_mem).1
        rw [windowL2Norm_def]
        refine (Real.sqrt_le_iff).mpr ⟨by norm_num, ?_⟩
        have hsa : ∀ sa : Fin 2 × Fin 2,
            |Z (t - 1) sa.1 sa.2 -
              replayBayesTarget witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t sa| ≤
                5 := by
          intro ⟨s, a⟩
          refine abs_sub_replayBayesTarget_le_max witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs
            (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) ht
            (fun x ↦ Z (t - 1) x.1 x.2) s a fun k _ ↦ ?_
          have hA := abs_randPolicyAdvantage_le witnessKernel witnessReward hγ₀ hγ₁ hRmax (πs k) s a
          have hZ := hRmax s a
          calc
            |Z (t - 1) s a - randPolicyAdvantage witnessKernel witnessReward hγ₀ hγ₁ (πs k) s a|
              ≤ |Z (t - 1) s a| +
                  |randPolicyAdvantage witnessKernel witnessReward hγ₀ hγ₁ (πs k) s a| :=
                abs_sub _ _
            _ ≤ 1 + 2 * 1 / (1 - 1 / 2) := add_le_add hZ hA
            _ = 5 := by norm_num
        calc
          ∑ sa : Fin 2 × Fin 2, replayMarginal witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t sa *
              ((fun x : Fin 2 × Fin 2 ↦ Z (t - 1) x.1 x.2) -
                replayBayesTarget witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t) sa ^ 2
            ≤ ∑ sa : Fin 2 × Fin 2,
                replayMarginal witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t sa * 5 ^ 2 := by
                refine Finset.sum_le_sum fun sa _ ↦ ?_
                refine mul_le_mul_of_nonneg_left ?_
                  (replayMarginal_nonneg witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t sa)
                simp only [Pi.sub_apply]
                have hbd := hsa sa
                rw [← sq_abs]
                exact sq_le_sq' (by linarith [abs_nonneg (Z (t - 1) sa.1 sa.2 -
                  replayBayesTarget witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t sa)])
                  hbd
          _ = 5 ^ 2 := by
                rw [← Finset.sum_mul, sum_replayMarginal_eq_one witnessKernel hγ₀ hγ₁ ρ₀ πs
                  (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) ht, one_mul]
      calc
        ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
            windowL2Norm (replayMarginal witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t)
              ((fun sa : Fin 2 × Fin 2 ↦ Z (t - 1) sa.1 sa.2) -
                replayBayesTarget witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t)
          ≤ ((T : ℝ) - 1)⁻¹ * ∑ _t ∈ Finset.Icc 2 T, (5 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (inv_nonneg.mpr hT1_pos.le)
        _ = 5 := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc, ← mul_assoc,
                inv_mul_cancel₀ hT1_pos.ne', one_mul]
    · simp [windowL2Norm_def]
    · simp [windowL2Norm_def]
  have hrepW : ReplayErrorBounds (2 / 3 : ℝ) 5 0 0 (fun k sa ↦ Z k sa.1 sa.2)
      (densityWeightedWindowScore witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ))
      (densityWeightedWindowScore witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ))
      (densityWeightedWindowScore witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ))
      (replayMarginal witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ)) := by
    rw [replayErrorBounds_iff]
    refine ⟨fun T hT ↦ ?_, fun t _ ↦ ?_, fun T _ ↦ ?_⟩
    · have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
        have : (2 : ℝ) ≤ T := by exact_mod_cast hT
        linarith
      have hcard_Icc : ((Finset.Icc 2 T).card : ℝ) = (T : ℝ) - 1 := by
        rw [Nat.card_Icc]
        have : T + 1 - 2 = T - 1 := by omega
        rw [this, Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
      have hpt : ∀ t ∈ Finset.Icc 2 T,
          windowL2Norm (replayMarginal witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t)
            ((fun sa : Fin 2 × Fin 2 ↦ Z (t - 1) sa.1 sa.2) -
              densityWeightedWindowScore witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs
                (2 / 3 : ℝ) t) ≤ 5 := by
        intro t ht_mem
        have ht : 2 ≤ t := (Finset.mem_Icc.mp ht_mem).1
        rw [windowL2Norm_def]
        refine (Real.sqrt_le_iff).mpr ⟨by norm_num, ?_⟩
        have hsa : ∀ sa : Fin 2 × Fin 2,
            |Z (t - 1) sa.1 sa.2 -
              densityWeightedWindowScore witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs
                (2 / 3 : ℝ) t sa| ≤ 5 := by
          intro ⟨s, a⟩
          refine abs_sub_densityWeightedWindowScore_le_max witnessKernel witnessReward hγ₀ hγ₁ ρ₀
            πs (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) ht
            (fun x ↦ Z (t - 1) x.1 x.2) s a fun k _ ↦ ?_
          have hA := abs_randPolicyAdvantage_le witnessKernel witnessReward hγ₀ hγ₁ hRmax (πs k) s a
          have hZ := hRmax s a
          calc
            |Z (t - 1) s a - randPolicyAdvantage witnessKernel witnessReward hγ₀ hγ₁ (πs k) s a|
              ≤ |Z (t - 1) s a| +
                  |randPolicyAdvantage witnessKernel witnessReward hγ₀ hγ₁ (πs k) s a| :=
                abs_sub _ _
            _ ≤ 1 + 2 * 1 / (1 - 1 / 2) := add_le_add hZ hA
            _ = 5 := by norm_num
        calc
          ∑ sa : Fin 2 × Fin 2, replayMarginal witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t sa *
              ((fun x : Fin 2 × Fin 2 ↦ Z (t - 1) x.1 x.2) -
                densityWeightedWindowScore witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs
                  (2 / 3 : ℝ) t) sa ^ 2
            ≤ ∑ sa : Fin 2 × Fin 2,
                replayMarginal witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t sa * 5 ^ 2 := by
                refine Finset.sum_le_sum fun sa _ ↦ ?_
                refine mul_le_mul_of_nonneg_left ?_
                  (replayMarginal_nonneg witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t sa)
                simp only [Pi.sub_apply]
                have hbd := hsa sa
                rw [← sq_abs]
                exact sq_le_sq' (by linarith [abs_nonneg (Z (t - 1) sa.1 sa.2 -
                  densityWeightedWindowScore witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs
                    (2 / 3 : ℝ) t sa)]) hbd
          _ = 5 ^ 2 := by
                rw [← Finset.sum_mul, sum_replayMarginal_eq_one witnessKernel hγ₀ hγ₁ ρ₀ πs
                  (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) ht, one_mul]
      calc
        ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
            windowL2Norm (replayMarginal witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t)
              ((fun sa : Fin 2 × Fin 2 ↦ Z (t - 1) sa.1 sa.2) -
                densityWeightedWindowScore witnessKernel witnessReward hγ₀ hγ₁ ρ₀ πs
                  (2 / 3 : ℝ) t)
          ≤ ((T : ℝ) - 1)⁻¹ * ∑ _t ∈ Finset.Icc 2 T, (5 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (inv_nonneg.mpr hT1_pos.le)
        _ = 5 := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc, ← mul_assoc,
                inv_mul_cancel₀ hT1_pos.ne', one_mul]
    · simp [windowL2Norm_def]
    · simp [windowL2Norm_def]
  have hcov : ∀ t : ℕ, 2 ≤ t →
      coverageCoeff (stateDist witnessKernel hγ₀ hγ₁ ρ₀ πStar)
        (replayMarginal witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t) ≤ ENNReal.ofReal 16 := by
    intro t ht
    rw [coverageCoeff_def, Finset.sup_le_iff]
    intro ⟨s, a⟩ _
    have hρ₀ : (ρ₀ s).toReal = 1 / 2 := uniformFin2_toReal s
    have hocc : ∀ k : ℕ, (1 / 16 : ℝ) ≤
        stateActionOccupancy witnessKernel hγ₀ hγ₁ ρ₀ (πs k) (s, a) := fun k ↦ by
      rw [stateActionOccupancy_apply]
      have hd : (1 / 4 : ℝ) ≤ stateDist witnessKernel hγ₀ hγ₁ ρ₀ (πs k) s := by
        have h := stateDist_ge_one_sub_mul witnessKernel hγ₀ hγ₁ ρ₀ (πs k) s
        rw [hρ₀] at h
        linarith
      have hπ : (1 / 4 : ℝ) ≤ (πs k s a).toReal := by
        dsimp only [πs]
        rw [softmaxPolicy_apply]
        exact gibbsPMF_witnessReward_ge_quarter s a
      nlinarith
    have hμt : (1 / 16 : ℝ) ≤ replayMarginal witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t (s, a) := by
      rw [replayMarginal_apply]
      have hw_pos : (0 : ℝ) < windowLen (2 / 3 : ℝ) t :=
        Nat.cast_pos.mpr (one_le_windowLen _ _)
      have hcard : ((windowSet (2 / 3 : ℝ) t).card : ℝ) = (windowLen (2 / 3 : ℝ) t : ℝ) := by
        exact_mod_cast card_windowSet (by norm_num : (0 : ℝ) < 2 / 3)
          (by norm_num : (2 / 3 : ℝ) < 1) ht
      calc
        (1 / 16 : ℝ) = (windowLen (2 / 3 : ℝ) t : ℝ)⁻¹ *
            ∑ _k ∈ windowSet (2 / 3 : ℝ) t, (1 / 16 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc,
                inv_mul_cancel₀ hw_pos.ne', one_mul]
        _ ≤ (windowLen (2 / 3 : ℝ) t : ℝ)⁻¹ *
            ∑ k ∈ windowSet (2 / 3 : ℝ) t,
              stateActionOccupancy witnessKernel hγ₀ hγ₁ ρ₀ (πs k) (s, a) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hocc k)
                (inv_nonneg.mpr hw_pos.le)
    have hd_le : stateDist witnessKernel hγ₀ hγ₁ ρ₀ πStar s ≤ 1 :=
      stateDist_le_one witnessKernel hγ₀ hγ₁ ρ₀ πStar s
    have hμt_pos : 0 < replayMarginal witnessKernel hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t (s, a) := by
      linarith
    refine (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hμt_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hneq : πStar ≠ πs 2 := by
    intro heq
    have h01 := congrArg (fun π ↦ (π 0 1).toReal) heq
    have hpure : (πStar 0 1).toReal = 0 := by simp [πStar]
    have hge : (1 / 4 : ℝ) ≤ (πs 2 0 1).toReal := by
      dsimp only [πs]
      rw [softmaxPolicy_apply]
      exact gibbsPMF_witnessReward_ge_quarter 0 1
    linarith
  exact ⟨hRmax, hread, hstab, hrep, hrepW, hcov, hneq⟩

/-- Joint non-vacuity witness for Corollary F.11 with vanishing entropy schedule
$\lambda_T = T^{-1/3} \to 0$, zero fitting and critic error floors, non-constant state reward,
and uniformly bounded coverage and path stability constants. -/
theorem witness_annealed_rate_jointly_inhabited :
    let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ ↦ uniformFin2
    let r : Fin 2 → Fin 2 → ℝ := fun s _ ↦ if s = 0 then 1 else 0
    let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
    let ρ₀ : PMF (Fin 2) := uniformFin2
    let lam : ℕ → ℝ := fun T ↦ (T : ℝ) ^ (-(1 / 3 : ℝ))
    let Z : ℕ → ℕ → Fin 2 → Fin 2 → ℝ := fun _ _ _ _ ↦ 0
    let πs : ℕ → ℕ → Fin 2 → PMF (Fin 2) := fun _ _ _ ↦ uniformFin2
    let πStar : Fin 2 → PMF (Fin 2) := fun _ ↦ PMF.pure 0
    (∀ s a, |r s a| ≤ 1) ∧
    (∀ T : ℕ, 2 ≤ T → 0 < lam T ∧ lam T ≤ 1 * (T : ℝ) ^ (-(1 / 3 : ℝ))) ∧
    (∀ T : ℕ, 2 ≤ T → ∀ t : ℕ, 2 ≤ t → πs T t = learnedReadout (lam T) 0 (Z T) t) ∧
    (∀ T : ℕ, 2 ≤ T → PathStability (πs T) 1) ∧
    (∀ T : ℕ, 2 ≤ T →
      ReplayErrorBounds (2 / 3 : ℝ) 0 0 0 (fun k sa ↦ Z T k sa.1 sa.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (replayBayesTarget P r hγ₀ hγ₁ ρ₀ (πs T) (2 / 3 : ℝ))
        (replayMarginal P hγ₀ hγ₁ ρ₀ (πs T) (2 / 3 : ℝ))) ∧
    (∀ T : ℕ, 2 ≤ T → ∀ t ∈ Finset.Icc 2 T,
      coverageCoeff (stateDist P hγ₀ hγ₁ ρ₀ πStar)
        (replayMarginal P hγ₀ hγ₁ ρ₀ (πs T) (2 / 3 : ℝ) t) ≤ ENNReal.ofReal 8) ∧
    (πStar ≠ πs 2 2) := by
  intro P r hγ₀ hγ₁ ρ₀ lam Z πs πStar
  have hRmax : ∀ s a, |r s a| ≤ 1 := fun s _ ↦ by
    dsimp [r]
    split_ifs <;> norm_num
  have hlam : ∀ T : ℕ, 2 ≤ T → 0 < lam T ∧ lam T ≤ 1 * (T : ℝ) ^ (-(1 / 3 : ℝ)) := fun T hT ↦ by
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    exact ⟨Real.rpow_pos_of_pos hT_pos _, by simp [lam]⟩
  have hread : ∀ T : ℕ, 2 ≤ T → ∀ t : ℕ, 2 ≤ t → πs T t = learnedReadout (lam T) 0 (Z T) t := by
    intro T _ t _
    funext s
    ext a
    rw [learnedReadout_apply, softmaxPolicy_apply]
    have htoReal : (gibbsPMF (tempSchedule (lam T) 0 (t - 1)) (Z T (t - 1) s) a).toReal =
        (uniformFin2 a).toReal := by
      rw [toReal_gibbsPMF_apply, gibbsWeight_def, uniformFin2_toReal]
      simp [Z]
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      htoReal.symm
  have hstab : ∀ T : ℕ, 2 ≤ T → PathStability (πs T) 1 := fun T _ ↦ by
    rw [pathStability_iff]
    refine ⟨by norm_num, fun k hk ↦ ?_⟩
    have hzero : supPolicyL1Dist (πs T (k + 1)) (πs T k) = 0 := by
      rw [supPolicyL1Dist_def]
      refine norm_eq_zero.mpr (funext fun s ↦ ?_)
      rw [policyL1Dist_def]
      exact Finset.sum_eq_zero fun a _ ↦ by simp [πs]
    rw [hzero]
    positivity
  have hA0 : ∀ (π : Fin 2 → PMF (Fin 2)) (s a : Fin 2),
      randPolicyAdvantage P r hγ₀ hγ₁ π s a = 0 := by
    intro π s a
    rw [randPolicyAdvantage_eq_bellmanActionVal_sub]
    have hfix := congr_fun (randPolicyBellmanOp_randPolicyValue P r hγ₀ hγ₁ π) s
    rw [randPolicyBellmanOp_apply] at hfix
    have hconst : ∀ b : Fin 2, bellmanActionVal P r (1 / 2) (randPolicyValue P r hγ₀ hγ₁ π) s b =
        bellmanActionVal P r (1 / 2) (randPolicyValue P r hγ₀ hγ₁ π) s a := fun b ↦ by
      simp [bellmanActionVal_def, P, r]
    simp_rw [hconst, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul] at hfix
    linarith
  have hZtrue0 : ∀ T t sa,
      replayBayesTarget P r hγ₀ hγ₁ ρ₀ (πs T) (2 / 3 : ℝ) t sa = 0 := fun T t sa ↦ by
    rw [replayBayesTarget_def]
    dsimp only
    simp_rw [hA0]
    simp
  have hrep : ∀ T : ℕ, 2 ≤ T →
      ReplayErrorBounds (2 / 3 : ℝ) 0 0 0 (fun k sa ↦ Z T k sa.1 sa.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (replayBayesTarget P r hγ₀ hγ₁ ρ₀ (πs T) (2 / 3 : ℝ))
        (replayMarginal P hγ₀ hγ₁ ρ₀ (πs T) (2 / 3 : ℝ)) := fun T _ ↦ by
    rw [replayErrorBounds_iff]
    refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · simp [Z, windowL2Norm_def]
    · simp [windowL2Norm_def]
    · simp only [windowL2Norm_def, Pi.sub_apply, zero_sub, neg_sq]
      simp_rw [hZtrue0]
      simp
  have hcov : ∀ T : ℕ, 2 ≤ T → ∀ t ∈ Finset.Icc 2 T,
      coverageCoeff (stateDist P hγ₀ hγ₁ ρ₀ πStar)
        (replayMarginal P hγ₀ hγ₁ ρ₀ (πs T) (2 / 3 : ℝ) t) ≤ ENNReal.ofReal 8 := by
    intro T _ t ht_mem
    have ht : 2 ≤ t := (Finset.mem_Icc.mp ht_mem).1
    rw [coverageCoeff_def, Finset.sup_le_iff]
    intro ⟨s, a⟩ _
    have hρ₀ : (ρ₀ s).toReal = 1 / 2 := uniformFin2_toReal s
    have hocc : ∀ k : ℕ, (1 / 8 : ℝ) ≤
        stateActionOccupancy P hγ₀ hγ₁ ρ₀ (πs T k) (s, a) := fun k ↦ by
      rw [stateActionOccupancy_apply]
      have hd : (1 / 4 : ℝ) ≤ stateDist P hγ₀ hγ₁ ρ₀ (πs T k) s := by
        have h := stateDist_ge_one_sub_mul P hγ₀ hγ₁ ρ₀ (πs T k) s
        rw [hρ₀] at h
        linarith
      have hπ : (πs T k s a).toReal = 1 / 2 := uniformFin2_toReal a
      rw [hπ]
      linarith
    have hμt : (1 / 8 : ℝ) ≤ replayMarginal P hγ₀ hγ₁ ρ₀ (πs T) (2 / 3 : ℝ) t (s, a) := by
      rw [replayMarginal_apply]
      have hw_pos : (0 : ℝ) < windowLen (2 / 3 : ℝ) t :=
        Nat.cast_pos.mpr (one_le_windowLen _ _)
      have hcard : ((windowSet (2 / 3 : ℝ) t).card : ℝ) = (windowLen (2 / 3 : ℝ) t : ℝ) := by
        exact_mod_cast card_windowSet (by norm_num : (0 : ℝ) < 2 / 3)
          (by norm_num : (2 / 3 : ℝ) < 1) ht
      calc
        (1 / 8 : ℝ) = (windowLen (2 / 3 : ℝ) t : ℝ)⁻¹ *
            ∑ _k ∈ windowSet (2 / 3 : ℝ) t, (1 / 8 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc,
                inv_mul_cancel₀ hw_pos.ne', one_mul]
        _ ≤ (windowLen (2 / 3 : ℝ) t : ℝ)⁻¹ *
            ∑ k ∈ windowSet (2 / 3 : ℝ) t,
              stateActionOccupancy P hγ₀ hγ₁ ρ₀ (πs T k) (s, a) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hocc k)
                (inv_nonneg.mpr hw_pos.le)
    have hd_le : stateDist P hγ₀ hγ₁ ρ₀ πStar s ≤ 1 := stateDist_le_one P hγ₀ hγ₁ ρ₀ πStar s
    have hμt_pos : 0 < replayMarginal P hγ₀ hγ₁ ρ₀ (πs T) (2 / 3 : ℝ) t (s, a) := by linarith
    refine (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hμt_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hneq : πStar ≠ πs 2 2 := by
    intro heq
    have h01 := congrArg (fun π ↦ (π 0 1).toReal) heq
    have hpure : (πStar 0 1).toReal = 0 := by simp [πStar]
    have hunif : (πs 2 2 0 1).toReal = 1 / 2 := uniformFin2_toReal 1
    linarith
  exact ⟨hRmax, hlam, hread, hstab, hrep, hcov, hneq⟩

end NonVacuityWitnesses

end Papers.arxiv_2610_04638

end
end
