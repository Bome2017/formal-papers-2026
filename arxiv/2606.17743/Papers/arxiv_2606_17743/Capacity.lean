module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalambos D. Charalambous, Stelios Louka,
   Photios A. Stavrou, "Information-Theoretic Meta Dynamic Programming for Signalling and
   Control of POMDPs", arXiv:2606.17743 (v1), https://arxiv.org/abs/2606.17743. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Papers.arxiv_2606_17743.Defs

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information-Theoretic Characterization of Control-Coding Capacity for POMDPs

This module formalizes Section II-C of `arXiv:2606.17743v1` under standard Lean axioms:
- **Conditional observation laws & directed information log-ratio formula**:
  `directedInfoStep_eq_sum_log`, `directedInfo_eq_sum_log`, `trajPMF_joint_act_obs_step`,
  `trajPMF_joint_state_act_step`, `obsCondProb_given_act_eq_sum`, `obsCondProb_given_obs_eq_sum`.
- **Chain rule & data-processing identity/inequality for operational codes**:
  `detActionSeq`, `detActionThrough`, `codeMutualInfo_eq_sum`,
  `rvCondMutualInfo_msg_act_obs_codeJointPMF`, `rvCondMutualInfo_msg_obs_eq_msg_act_obs`,
  `rvCondMutualInfo_msg_obs_eq_directedInfoStep`, `codeMutualInfo_eq_directedInfo`,
  `codeMutualInfo_le_infoCCCapacityFinite`, and `sSup_codeMutualInfo_le_infoCCCapacityFinite`.
- **Converse coding theorem**:
  Fano converse inequalities `log_card_eq_condEntropy_add_codeMutualInfo`,
  `condEntropy_codeJointPMF_le_fano`, `one_sub_codeErrorProb_mul_signallingRate_le`, and the
  asymptotic converse chain `liminf_signallingRate_le_of_tendsto_codeErrorProb`,
  `IsAchievableCCRate.le_infoCCCapacity`, and `operationalCCCapacity_le_infoCCCapacity`.
- **Random feedback strategy coding, Feinstein's threshold bound & achievability**:
  `randomStageStrategyPMF`, `randomDetStrategyPMF`, `randomEncoderPMF`,
  `sum_randomDetStrategyPMF_trajPMF`, `sum_randomEncoderPMF_codeExpectedAvgCost`,
  `directedThresholdSet`, `sum_directedThresholdSet_falseAlarm_le`, `feinsteinFeedbackCode`,
  `sum_randomEncoderPMF_codeErrorProb_le`, `isAchievableCCRate_of_infoCostStable`, and
  `operationalCCCapacity_eq_infoCCCapacity`.
- **Compiled source discrepancy counterexample (`NDM-6_a`)**:
  `directedInfo_eq_zero_of_literal_eq_II_3` and `exists_counterexample_literal_eq_II_3`.
-/
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set
namespace Papers.arxiv_2606_17743
/-! ## Explicit Conditional Observation Laws and Log-Ratio Formula for Directed Information -/
section ConditionalObservationLaws
variable {X A Y : Type*}
/-- Explicit log-ratio expectation formula for the step-$t$ directed information term $I^P(A^t; Y_t
\mid Y^{t-1})$. -/
theorem directedInfoStep_eq_sum_log [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (t : Fin n) : directedInfoStep M n P t =
      ∑ a_th : Fin (t.1 + 1) → A, ∑ y_t : Y, ∑ y_bf : Fin t.1 → Y, ((trajPMF M n P).map
          (fun ω ↦ ((histThrough t ω.2.1, ω.2.2 t), histBefore t ω.2.2))
          ((a_th, y_t), y_bf)).toReal * Real.log ((((trajPMF M n P).map
              (fun ω ↦ ((histThrough t ω.2.1, ω.2.2 t), histBefore t ω.2.2))
              ((a_th, y_t), y_bf)).toReal / ((trajPMF M n P).map
              (fun ω ↦ (histThrough t ω.2.1, histBefore t ω.2.2)) (a_th, y_bf)).toReal) /
          (((trajPMF M n P).map (fun ω ↦ (ω.2.2 t, histBefore t ω.2.2)) (y_t, y_bf)).toReal /
            ((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf).toReal)) :=
  rvCondMutualInfo_eq_sum_log (trajPMF M n P)
    (fun ω ↦ histThrough t ω.2.1) (fun ω ↦ ω.2.2 t) (fun ω ↦ histBefore t ω.2.2)
/-- Explicit log-ratio expectation formula for directed information $I^P(A^n \to Y^n) = \sum_{t=1}^n
I^P(A^t; Y_t \mid Y^{t-1})$. -/
theorem directedInfo_eq_sum_log [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) : directedInfo M n P =
      ∑ t : Fin n, ∑ a_th : Fin (t.1 + 1) → A, ∑ y_t : Y, ∑ y_bf : Fin t.1 → Y, ((trajPMF M n P).map
          (fun ω ↦ ((histThrough t ω.2.1, ω.2.2 t), histBefore t ω.2.2))
          ((a_th, y_t), y_bf)).toReal * Real.log ((((trajPMF M n P).map
              (fun ω ↦ ((histThrough t ω.2.1, ω.2.2 t), histBefore t ω.2.2))
              ((a_th, y_t), y_bf)).toReal / ((trajPMF M n P).map
              (fun ω ↦ (histThrough t ω.2.1, histBefore t ω.2.2)) (a_th, y_bf)).toReal) /
          (((trajPMF M n P).map (fun ω ↦ (ω.2.2 t, histBefore t ω.2.2)) (y_t, y_bf)).toReal /
            ((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf).toReal)) := by
  rw [directedInfo_def]; exact Finset.sum_congr rfl fun t _ ↦ directedInfoStep_eq_sum_log M n P t
private lemma pmf_map_const' {E₁ E₂ : Type*} (p : PMF E₁) (c : E₂) :
    p.map (fun _ ↦ c) = PMF.pure c := by
  ext y; rw [PMF.map_apply, PMF.pure_apply]
  by_cases h : y = c
  · subst h; simp [p.tsum_coe]
  · simp [h]
private lemma pmf_bind_map_apply_of_inj {α β γ : Type*} (p : PMF α) (k : α → PMF β)
    (f : α → β → γ) (a₀ : α) (b₀ : β) (c : γ) (h0 : c = f a₀ b₀)
    (hinj : ∀ a b, c = f a b → a = a₀ ∧ b = b₀) :
    (p.bind fun a ↦ (k a).map (f a)) c = p a₀ * k a₀ b₀ := by
  rw [PMF.bind_apply, tsum_eq_single a₀]
  · rw [PMF.map_apply, tsum_eq_single b₀]
    · simp [h0]
    · intro b hb; have hne : c ≠ f a₀ b := fun h ↦ hb (hinj a₀ b h).2; simp [hne]
  · intro a ha; rw [PMF.map_apply, tsum_eq_zero_iff.2]
    · simp
    · intro b; have hne : c ≠ f a b := fun h ↦ ha (hinj a b h).1; simp [hne]
private lemma trajPMF_succ_eq_bind (M : POMDP X A Y) (m : ℕ) (P : RandStrategy A Y (m + 1)) :
    trajPMF M (m + 1) P = (trajWithNextPMF M m (initRandStrategy P)).bind fun ⟨ω, x_cur⟩ ↦
        (P (Fin.last m) ω.2.1 ω.2.2).bind fun a_cur ↦
          (M.obsKernel m x_cur a_cur).map fun y_cur ↦ snocTraj ω x_cur a_cur y_cur := by
  rw [trajPMF_def, trajWithNextPMF_succ_def, PMF.map_bind]; congr 1; funext ⟨ω, x_cur⟩
  rw [PMF.map_bind]; congr 1; funext a_cur
  rw [PMF.map_bind, ← PMF.bind_pure_comp]; congr 1; funext y_cur
  rw [PMF.map_comp, Function.comp_def, pmf_map_const']; rfl
private lemma trajPMF_succ_map_state_act_before
    (M : POMDP X A Y) (m : ℕ) (P : RandStrategy A Y (m + 1)) : (trajPMF M (m + 1) P).map
      (fun ω : Traj X A Y (m + 1) ↦ (ω.1 (Fin.last m), Fin.init ω.2.1, Fin.init ω.2.2)) =
    (trajWithNextPMF M m (initRandStrategy P)).map (fun z ↦ (z.2, z.1.2.1, z.1.2.2)) := by
  rw [trajPMF_succ_eq_bind, PMF.map_bind, ← PMF.bind_pure_comp]; congr 1; funext ⟨ω, x_cur⟩
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, snocTraj_def,
    Fin.snoc_last, Fin.init_snoc, pmf_map_const', PMF.bind_const]
private lemma trajPMF_succ_map_state_act_through
    (M : POMDP X A Y) (m : ℕ) (P : RandStrategy A Y (m + 1)) : (trajPMF M (m + 1) P).map
      (fun ω : Traj X A Y (m + 1) ↦ (ω.1 (Fin.last m), ω.2.1, Fin.init ω.2.2)) =
    ((trajPMF M (m + 1) P).map
      (fun ω : Traj X A Y (m + 1) ↦ (ω.1 (Fin.last m), Fin.init ω.2.1, Fin.init ω.2.2))).bind
      fun ⟨x_cur, a_bf, y_bf⟩ ↦
        (P (Fin.last m) a_bf y_bf).map fun a_cur ↦ (x_cur, Fin.snoc a_bf a_cur, y_bf) := by
  rw [trajPMF_succ_map_state_act_before, PMF.bind_map, trajPMF_succ_eq_bind, PMF.map_bind]
  congr 1; funext ⟨ω, x_cur⟩; dsimp only [Function.comp_apply]
  rw [PMF.map_bind, ← PMF.bind_pure_comp]; congr 1; funext a_cur
  rw [PMF.map_comp, Function.comp_def]
  simp only [snocTraj_def, Fin.snoc_last, Fin.init_snoc, pmf_map_const']; rfl
private lemma trajPMF_succ_map_state_act_obs_through
    (M : POMDP X A Y) (m : ℕ) (P : RandStrategy A Y (m + 1)) : (trajPMF M (m + 1) P).map
      (fun ω : Traj X A Y (m + 1) ↦
        (ω.1 (Fin.last m), ((ω.2.1, ω.2.2 (Fin.last m)), Fin.init ω.2.2))) =
    ((trajPMF M (m + 1) P).map
      (fun ω : Traj X A Y (m + 1) ↦ (ω.1 (Fin.last m), ω.2.1, Fin.init ω.2.2))).bind
      fun ⟨x_cur, a_th, y_bf⟩ ↦ (M.obsKernel m x_cur (a_th (Fin.last m))).map fun y_cur ↦
          (x_cur, ((a_th, y_cur), y_bf)) := by
  rw [trajPMF_succ_map_state_act_through, trajPMF_succ_map_state_act_before,
    PMF.bind_bind, PMF.bind_map, trajPMF_succ_eq_bind, PMF.map_bind]
  congr 1; funext ⟨ω, x_cur⟩; dsimp only [Function.comp_apply]
  rw [PMF.map_bind, PMF.bind_map]; congr 1; funext a_cur
  simp only [PMF.map_comp, Function.comp_def, snocTraj_def, Fin.snoc_last, Fin.init_snoc]
/-- Step-$t$ factorization of the joint probability of $(X_t, A^t, Y^{t-1})$ into the action kernel
$P_t(a_t \mid a^{t-1}, y^{t-1})$ and the prior joint law of $(X_t, A^{t-1}, Y^{t-1})$. -/
theorem trajPMF_joint_state_act_step (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (t : Fin n)
    (x_t : X) (a_th : Fin (t.1 + 1) → A) (y_bf : Fin t.1 → Y) : ((trajPMF M n P).map
      (fun ω ↦ (ω.1 t, histThrough t ω.2.1, histBefore t ω.2.2)) (x_t, a_th, y_bf)).toReal =
      (P t (Fin.init a_th) y_bf (a_th (Fin.last t.1))).toReal * ((trajPMF M n P).map
          (fun ω ↦ (ω.1 t, histBefore t ω.2.1, histBefore t ω.2.2))
          (x_t, Fin.init a_th, y_bf)).toReal := by
  have h1 : (trajPMF M n P).map (fun ω ↦ (ω.1 t, histThrough t ω.2.1, histBefore t ω.2.2)) =
      (trajPMF M (t.1 + 1) (prefixRandStrategy t.2 P)).map
        (fun ω' ↦ (ω'.1 (Fin.last t.1), ω'.2.1, Fin.init ω'.2.2)) := by
    rw [← trajPMF_map_takePrefixTraj M t.2 P, PMF.map_comp]; rfl
  have h2 : (trajPMF M n P).map (fun ω ↦ (ω.1 t, histBefore t ω.2.1, histBefore t ω.2.2)) =
      (trajPMF M (t.1 + 1) (prefixRandStrategy t.2 P)).map
        (fun ω' ↦ (ω'.1 (Fin.last t.1), Fin.init ω'.2.1, Fin.init ω'.2.2)) := by
    rw [← trajPMF_map_takePrefixTraj M t.2 P, PMF.map_comp]; rfl
  rw [h1, h2, trajPMF_succ_map_state_act_through]
  have heval := pmf_bind_map_apply_of_inj
    ((trajPMF M (t.1 + 1) (prefixRandStrategy t.2 P)).map
      (fun ω' ↦ (ω'.1 (Fin.last t.1), Fin.init ω'.2.1, Fin.init ω'.2.2)))
    (fun z ↦ prefixRandStrategy t.2 P (Fin.last t.1) z.2.1 z.2.2)
    (fun z a_cur ↦ (z.1, Fin.snoc z.2.1 a_cur, z.2.2))
    (x_t, Fin.init a_th, y_bf) (a_th (Fin.last t.1)) (x_t, a_th, y_bf)
    (by simp [Fin.snoc_init_self])
    (by rintro ⟨x', a_bf', y_bf'⟩ a_cur' h; simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; simp)
  rw [heval, ENNReal.toReal_mul, mul_comm]; rfl
/-- Step-$t$ factorization of the joint probability of $(X_t, (A^t, Y_t), Y^{t-1})$ into the
observation kernel $Q_t(y_t \mid x_t, a_t)$ and the joint law of $(X_t, A^t, Y^{t-1})$. -/
theorem trajPMF_joint_state_act_obs_step
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (t : Fin n)
    (x_t : X) (a_th : Fin (t.1 + 1) → A) (y_bf : Fin t.1 → Y) (y_t : Y) : ((trajPMF M n P).map
      (fun ω ↦ (ω.1 t, ((histThrough t ω.2.1, ω.2.2 t), histBefore t ω.2.2)))
      (x_t, ((a_th, y_t), y_bf))).toReal = (M.obsKernel t.1 x_t (a_th (Fin.last t.1)) y_t).toReal *
        ((trajPMF M n P).map
          (fun ω ↦ (ω.1 t, histThrough t ω.2.1, histBefore t ω.2.2)) (x_t, a_th, y_bf)).toReal := by
  have h1 : (trajPMF M n P).map
      (fun ω ↦ (ω.1 t, ((histThrough t ω.2.1, ω.2.2 t), histBefore t ω.2.2))) =
      (trajPMF M (t.1 + 1) (prefixRandStrategy t.2 P)).map
        (fun ω' ↦ (ω'.1 (Fin.last t.1), ((ω'.2.1, ω'.2.2 (Fin.last t.1)), Fin.init ω'.2.2))) := by
    rw [← trajPMF_map_takePrefixTraj M t.2 P, PMF.map_comp]; rfl
  have h2 : (trajPMF M n P).map (fun ω ↦ (ω.1 t, histThrough t ω.2.1, histBefore t ω.2.2)) =
      (trajPMF M (t.1 + 1) (prefixRandStrategy t.2 P)).map
        (fun ω' ↦ (ω'.1 (Fin.last t.1), ω'.2.1, Fin.init ω'.2.2)) := by
    rw [← trajPMF_map_takePrefixTraj M t.2 P, PMF.map_comp]; rfl
  rw [h1, h2, trajPMF_succ_map_state_act_obs_through]
  have heval := pmf_bind_map_apply_of_inj
    ((trajPMF M (t.1 + 1) (prefixRandStrategy t.2 P)).map
      (fun ω' ↦ (ω'.1 (Fin.last t.1), ω'.2.1, Fin.init ω'.2.2)))
    (fun z ↦ M.obsKernel t.1 z.1 (z.2.1 (Fin.last t.1)))
    (fun z y_cur ↦ (z.1, ((z.2.1, y_cur), z.2.2)))
    (x_t, a_th, y_bf) y_t (x_t, ((a_th, y_t), y_bf)) rfl
    (by rintro ⟨x', a_th', y_bf'⟩ y_cur' h; simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩; simp)
  rw [heval, ENNReal.toReal_mul, mul_comm]
private lemma pmf_map_snd_toReal' {E₁ E₂ : Type*} [Fintype E₁]
    (p : PMF (E₁ × E₂)) (y : E₂) : (p.map Prod.snd y).toReal = ∑ x : E₁, (p (x, y)).toReal := by
  rw [PMF.map_snd_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top (x, y)]
/-- Step-$t$ decomposition of the joint probability of $((A^t, Y_t), Y^{t-1})$ over $x_t \in X$. -/
theorem trajPMF_joint_act_obs_step [Fintype X]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (t : Fin n)
    (a_th : Fin (t.1 + 1) → A) (y_bf : Fin t.1 → Y) (y_t : Y) : ((trajPMF M n P).map
      (fun ω ↦ ((histThrough t ω.2.1, ω.2.2 t), histBefore t ω.2.2)) ((a_th, y_t), y_bf)).toReal =
      ∑ x_t : X, (M.obsKernel t.1 x_t (a_th (Fin.last t.1)) y_t).toReal * ((trajPMF M n P).map
          (fun ω ↦ (ω.1 t, histThrough t ω.2.1, histBefore t ω.2.2)) (x_t, a_th, y_bf)).toReal := by
  have hmap : (trajPMF M n P).map (fun ω ↦ ((histThrough t ω.2.1, ω.2.2 t), histBefore t ω.2.2)) =
      ((trajPMF M n P).map
        (fun ω ↦ (ω.1 t, ((histThrough t ω.2.1, ω.2.2 t), histBefore t ω.2.2)))).map Prod.snd := by
    rw [PMF.map_comp]; rfl
  rw [hmap, pmf_map_snd_toReal']; exact Finset.sum_congr rfl fun x_t _ ↦
    trajPMF_joint_state_act_obs_step M n P t x_t a_th y_bf y_t
/-- Step-$t$ factorization of the joint probability of $(A^t, Y^{t-1})$ into the action kernel
$P_t(a_t \mid a^{t-1}, y^{t-1})$ and the joint probability of $(A^{t-1}, Y^{t-1})$. -/
theorem trajPMF_joint_act_step [Finite X]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (t : Fin n)
    (a_th : Fin (t.1 + 1) → A) (y_bf : Fin t.1 → Y) : ((trajPMF M n P).map
      (fun ω ↦ (histThrough t ω.2.1, histBefore t ω.2.2)) (a_th, y_bf)).toReal =
      (P t (Fin.init a_th) y_bf (a_th (Fin.last t.1))).toReal * ((trajPMF M n P).map
          (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) (Fin.init a_th, y_bf)).toReal := by
  let _ := Fintype.ofFinite X
  have hmap1 : (trajPMF M n P).map (fun ω ↦ (histThrough t ω.2.1, histBefore t ω.2.2)) =
      ((trajPMF M n P).map
        (fun ω ↦ (ω.1 t, histThrough t ω.2.1, histBefore t ω.2.2))).map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have hmap2 : (trajPMF M n P).map (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) =
      ((trajPMF M n P).map
        (fun ω ↦ (ω.1 t, histBefore t ω.2.1, histBefore t ω.2.2))).map Prod.snd := by
    rw [PMF.map_comp]; rfl
  rw [hmap1, hmap2, pmf_map_snd_toReal', pmf_map_snd_toReal', Finset.mul_sum]
  exact Finset.sum_congr rfl fun x_t _ ↦ trajPMF_joint_state_act_step M n P t x_t a_th y_bf
/-- Conditional observation law $\mathbf{P}^P(Y_t = y_t \mid A^t = a^t, Y^{t-1} = y^{t-1}) =
\sum_{x_t \in X} Q_t(y_t \mid x_t, a_t) \mathbf{P}^P(X_t = x_t \mid A^{t-1} = a^{t-1}, Y^{t-1} =
y^{t-1})$. -/
theorem obsCondProb_given_act_eq_sum [Fintype X]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (t : Fin n)
    (a_th : Fin (t.1 + 1) → A) (y_bf : Fin t.1 → Y) (y_t : Y) (h_pos : ((trajPMF M n P).map
      (fun ω ↦ (histThrough t ω.2.1, histBefore t ω.2.2)) (a_th, y_bf)).toReal ≠ 0) :
    ((trajPMF M n P).map
      (fun ω ↦ ((histThrough t ω.2.1, ω.2.2 t), histBefore t ω.2.2)) ((a_th, y_t), y_bf)).toReal /
    ((trajPMF M n P).map (fun ω ↦ (histThrough t ω.2.1, histBefore t ω.2.2)) (a_th, y_bf)).toReal =
    ∑ x_t : X, (M.obsKernel t.1 x_t (a_th (Fin.last t.1)) y_t).toReal * (((trajPMF M n P).map
        (fun ω ↦ (ω.1 t, histBefore t ω.2.1, histBefore t ω.2.2))
        (x_t, Fin.init a_th, y_bf)).toReal / ((trajPMF M n P).map
        (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) (Fin.init a_th, y_bf)).toReal) := by
  have hden := trajPMF_joint_act_step M n P t a_th y_bf
  have hP_ne : (P t (Fin.init a_th) y_bf (a_th (Fin.last t.1))).toReal ≠ 0 :=
    fun h0 ↦ h_pos (by rw [hden, h0, zero_mul])
  rw [trajPMF_joint_act_obs_step, hden, Finset.sum_div]; refine Finset.sum_congr rfl fun x_t _ ↦ ?_
  rw [trajPMF_joint_state_act_step, ← mul_assoc,
    mul_div_mul_comm, mul_div_cancel_right₀ _ hP_ne]
/-- Conditional observation law $\mathbf{P}^P(Y_t = y_t \mid Y^{t-1} = y^{t-1})$ decomposed over
$(a^{t-1}, a_t, x_t) \in A^{t-1} \times A \times X$. -/
theorem obsCondProb_given_obs_eq_sum [Fintype X] [Fintype A]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (t : Fin n) (y_bf : Fin t.1 → Y) (y_t : Y) :
    ((trajPMF M n P).map (fun ω ↦ (ω.2.2 t, histBefore t ω.2.2)) (y_t, y_bf)).toReal /
    ((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf).toReal =
    ∑ a_bf : Fin t.1 → A, ∑ a_t : A, ∑ x_t : X,
      (M.obsKernel t.1 x_t a_t y_t).toReal * (P t a_bf y_bf a_t).toReal * (((trajPMF M n P).map
          (fun ω ↦ (ω.1 t, histBefore t ω.2.1, histBefore t ω.2.2)) (x_t, a_bf, y_bf)).toReal /
        ((trajPMF M n P).map (fun ω ↦ histBefore t ω.2.2) y_bf).toReal) := by
  let μ := trajPMF M n P
  have hmarg : (μ.map (fun ω ↦ (ω.2.2 t, histBefore t ω.2.2)) (y_t, y_bf)).toReal =
      ∑ a_th : Fin (t.1 + 1) → A,
        (μ.map (fun ω ↦ ((histThrough t ω.2.1, ω.2.2 t), histBefore t ω.2.2))
          ((a_th, y_t), y_bf)).toReal := by
    let e : ((Fin (t.1 + 1) → A) × Y) × (Fin t.1 → Y) ≃
        (Fin (t.1 + 1) → A) × (Y × (Fin t.1 → Y)) :=
      ⟨fun p ↦ (p.1.1, (p.1.2, p.2)), fun q ↦ ((q.1, q.2.1), q.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hmap : μ.map (fun ω ↦ (ω.2.2 t, histBefore t ω.2.2)) =
        ((μ.map (fun ω ↦ ((histThrough t ω.2.1, ω.2.2 t), histBefore t ω.2.2))).map e).map
          Prod.snd := by rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hmap, pmf_map_snd_toReal']; refine Finset.sum_congr rfl fun a_th _ ↦ ?_
    rw [PMF.map_apply, tsum_eq_single ((a_th, y_t), y_bf)]
    · simp [e]
    · intro z hz; have hne : (a_th, (y_t, y_bf)) ≠ e z := fun h ↦ hz (e.injective h.symm)
      simp [hne]
  rw [hmarg]
  let esnoc : (Fin t.1 → A) × A ≃ (Fin (t.1 + 1) → A) :=
    (Equiv.prodComm (Fin t.1 → A) A).trans (Fin.snocEquiv fun _ : Fin (t.1 + 1) ↦ A)
  rw [← esnoc.sum_comp, Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun a_bf _ ↦ ?_
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a_t _ ↦ ?_
  have hsnoc_last : esnoc (a_bf, a_t) (Fin.last t.1) = a_t := by simp [esnoc, Fin.snocEquiv]
  have hsnoc_init : Fin.init (esnoc (a_bf, a_t)) = a_bf := by ext i; simp [esnoc, Fin.snocEquiv]
  rw [trajPMF_joint_act_obs_step, Finset.sum_div]; refine Finset.sum_congr rfl fun x_t _ ↦ ?_
  rw [trajPMF_joint_state_act_step, hsnoc_last, hsnoc_init]; ring
end ConditionalObservationLaws
/-! ## Chain Rule and Data-Processing Inequality for Operational Codes -/
section OperationalCodeDataProcessing
variable {X A Y : Type*}
/-- Deterministic action sequence generated by feeding observation trajectory $y^n$ into a
deterministic feedback policy $e$. -/
def detActionSeq : ∀ {n : ℕ}, DetStrategy A Y n → (Fin n → Y) → (Fin n → A)
  | 0, _, _ => Fin.elim0
  | m + 1, e, y =>
    let a_bf := detActionSeq (prefixDetStrategy (Nat.le_succ m) e) (Fin.init y)
    Fin.snoc a_bf (e (Fin.last m) a_bf (Fin.init y))
/-- Prefix action sequence $a^t \in A^{t+1}$ generated by a deterministic feedback policy $e$ from
observation prefix $y^{t-1} \in Y^t$. -/
def detActionThrough {n : ℕ} (e : DetStrategy A Y n) (t : Fin n)
    (y_bf : Fin t.1 → Y) : Fin (t.1 + 1) → A :=
  let a_bf := detActionSeq (prefixDetStrategy t.2.le e) y_bf
  Fin.snoc a_bf (e t a_bf y_bf)
@[simp] theorem init_detActionSeq {m : ℕ} (e : DetStrategy A Y (m + 1)) (y : Fin (m + 1) → Y) :
    Fin.init (detActionSeq e y) =
      detActionSeq (prefixDetStrategy (Nat.le_succ m) e) (Fin.init y) := by
  simp [detActionSeq]
@[simp] theorem takePrefix_detActionSeq {k n : ℕ} (hk : k ≤ n)
    (e : DetStrategy A Y n) (y : Fin n → Y) : takePrefix k hk (detActionSeq e y) =
      detActionSeq (prefixDetStrategy hk e) (takePrefix k hk y) := by
  induction n with
  | zero => obtain rfl : k = 0 := Nat.le_zero.1 hk; rfl
  | succ m ih =>
    rcases Nat.of_le_succ hk with hkm | rfl
    · have h1 : takePrefix k hk (detActionSeq e y) =
          takePrefix k hkm (Fin.init (detActionSeq e y)) := rfl
      have h2 : takePrefix k hkm (Fin.init y) = takePrefix k hk y := rfl
      rw [h1, init_detActionSeq, ih hkm, h2]; rfl
    · rfl
/-- At every step $t \in \mathrm{Fin}\,n$, `detActionSeq e y` satisfies the feedback recursion $a_t
= e_t(a^{t-1}, y^{t-1})$. -/
theorem detActionSeq_step {n : ℕ} (e : DetStrategy A Y n) (y : Fin n → Y) (t : Fin n) :
    e t (histBefore t (detActionSeq e y)) (histBefore t y) = detActionSeq e y t := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    refine Fin.lastCases ?_ (fun s ↦ ?_) t
    · simp [detActionSeq, histBefore_last]
    · have hs := ih (prefixDetStrategy (Nat.le_succ m) e) (Fin.init y) s
      have h1 : detActionSeq e y s.castSucc =
          detActionSeq (prefixDetStrategy (Nat.le_succ m) e) (Fin.init y) s := by
        simp [detActionSeq]
      rw [histBefore_castSucc, histBefore_castSucc, init_detActionSeq, h1]; exact hs
/-- An action trajectory $a^n$ satisfies $a_t = e_t(a^{t-1}, y^{t-1})$ for all $t$ if and only if
$a^n = \mathrm{detActionSeq}\,e\,y^n$. -/
theorem forall_detStrategy_eq_iff {n : ℕ} (e : DetStrategy A Y n) (a : Fin n → A) (y : Fin n → Y) :
    (∀ t : Fin n, e t (histBefore t a) (histBefore t y) = a t) ↔ a = detActionSeq e y := by
  refine ⟨fun h ↦ ?_, fun h t ↦ by subst h; exact detActionSeq_step e y t⟩
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ m ih =>
    have hinit : Fin.init a = detActionSeq (prefixDetStrategy (Nat.le_succ m) e) (Fin.init y) := by
      refine ih (prefixDetStrategy (Nat.le_succ m) e) (Fin.init a) (Fin.init y) fun s ↦ ?_
      have hs := h s.castSucc
      rw [histBefore_castSucc, histBefore_castSucc] at hs; exact hs
    ext i; refine Fin.lastCases ?_ (fun s ↦ ?_) i
    · have hlast := h (Fin.last m)
      rw [histBefore_last, histBefore_last, hinit] at hlast; simp [detActionSeq, ← hlast]
    · change Fin.init a s = _; rw [hinit]; simp [detActionSeq]
/-- The strategy weight of `detToRandStrategy e` is the indicator of `a = detActionSeq e y`. -/
theorem strategyWeight_detToRandStrategy_eq_ite [DecidableEq A] {n : ℕ}
    (e : DetStrategy A Y n) (a : Fin n → A) (y : Fin n → Y) :
    strategyWeight (detToRandStrategy e) a y = if a = detActionSeq e y then 1 else 0 := by
  rw [strategyWeight_detToRandStrategy]
  by_cases h : a = detActionSeq e y
  · rw [ite_eq_left h, ite_eq_left ((forall_detStrategy_eq_iff e a y).2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt (forall_detStrategy_eq_iff e a y).1 h)]
/-- Evaluating `histThrough t (detActionSeq e y)` yields `detActionThrough e t (histBefore t y)`. -/
@[simp] theorem histThrough_detActionSeq {n : ℕ} (e : DetStrategy A Y n)
    (y : Fin n → Y) (t : Fin n) :
    histThrough t (detActionSeq e y) = detActionThrough e t (histBefore t y) := by
  rw [histThrough_eq_snoc, detActionThrough, ← detActionSeq_step e y t,
    histBefore_eq_takePrefix, takePrefix_detActionSeq]; rfl
private lemma pmf_map_congr {Ω E : Type*} (μ : PMF Ω) {f₁ f₂ : Ω → E}
    (h : ∀ ω, μ ω ≠ 0 → f₁ ω = f₂ ω) : μ.map f₁ = μ.map f₂ := by
  ext y; rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω ↦ ?_
  by_cases hμ : μ ω = 0
  · simp [hμ]
  · rw [h ω hμ]
private lemma codeJointPMF_act_eq_detActionSeq
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card A Y n) {ω : Fin M_card × Traj X A Y n}
    (hω : codeJointPMF M n g ω ≠ 0) : ω.2.2.1 = detActionSeq (g ω.1) ω.2.2.2 := by
  classical
  rcases ω with ⟨m, x, a, y⟩
  rw [codeJointPMF_apply, trajPMF_apply, strategyWeight_detToRandStrategy_eq_ite] at hω
  by_contra hne; simp [hne] at hω
/-- Chain rule expansion of `codeMutualInfo`: $I^g(M^{(n)}; Y^n) = \sum_{t=1}^n I^g(M^{(n)}; Y_t
\mid Y^{t-1})$. -/
theorem codeMutualInfo_eq_sum [Fintype Y] (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card A Y n) : codeMutualInfo M n g =
      ∑ t : Fin n, rvCondMutualInfo (codeJointPMF M n g)
        Prod.fst (fun ω ↦ ω.2.2.2 t) (fun ω ↦ histBefore t ω.2.2.2) :=
  rvMutualInfo_pi_right (codeJointPMF M n g) Prod.fst (fun ω ↦ ω.2.2.2)
/-- Under `codeJointPMF M n g`, $I^g(M^{(n)}, A^t; Y_t \mid Y^{t-1}) = I^{P^g}(A^t; Y_t \mid
Y^{t-1})$ by the channel Markov chain $M^{(n)} \leftrightarrow (A^t, Y^{t-1}) \leftrightarrow Y_t$.
-/
theorem rvCondMutualInfo_msg_act_obs_codeJointPMF [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card A Y n) (t : Fin n) : rvCondMutualInfo (codeJointPMF M n g)
      (fun ω ↦ (ω.1, histThrough t ω.2.2.1)) (fun ω ↦ ω.2.2.2 t) (fun ω ↦ histBefore t ω.2.2.2) =
      directedInfoStep M n (codeInducedStrategy g) t :=
  (rvCondMutualInfo_prod_eq_of_isCondIndep (isCondIndep_msg_obs_codeJointPMF M n g t)).trans
    (rvCondMutualInfo_codeJointPMF_eq_directedInfoStep M n g t)
/-- Under `codeJointPMF M n g`, $I^g(M^{(n)}; Y_t \mid Y^{t-1}) = I^g(M^{(n)}, A^t; Y_t \mid
Y^{t-1})$ since $A^t = g^t(M^{(n)}, Y^{t-1})$ is a deterministic function of $(M^{(n)}, Y^{t-1})$ on
the support of `codeJointPMF M n g`. -/
theorem rvCondMutualInfo_msg_obs_eq_msg_act_obs [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card A Y n) (t : Fin n) : rvCondMutualInfo (codeJointPMF M n g)
      Prod.fst (fun ω ↦ ω.2.2.2 t) (fun ω ↦ histBefore t ω.2.2.2) =
    rvCondMutualInfo (codeJointPMF M n g) (fun ω ↦ (ω.1, histThrough t ω.2.2.1)) (fun ω ↦ ω.2.2.2 t)
      (fun ω ↦ histBefore t ω.2.2.2) := by
  let μ := codeJointPMF M n g
  let f : Fin M_card × (Fin t.1 → Y) → (Fin (t.1 + 1) → A) := fun p ↦ detActionThrough (g p.1) t p.2
  rw [← rvCondMutualInfo_fun_left_eq μ Prod.fst (fun ω ↦ ω.2.2.2 t)
    (fun ω ↦ histBefore t ω.2.2.2) f]
  have h1 : μ.map (fun ω ↦ ((ω.1, f (ω.1, histBefore t ω.2.2.2)), histBefore t ω.2.2.2)) =
      μ.map (fun ω ↦ ((ω.1, histThrough t ω.2.2.1), histBefore t ω.2.2.2)) :=
    pmf_map_congr μ fun ω hω ↦ by simp [f, codeJointPMF_act_eq_detActionSeq M n g hω]
  have h2 : μ.map (fun ω ↦ ((ω.1, f (ω.1, histBefore t ω.2.2.2)),
        (ω.2.2.2 t, histBefore t ω.2.2.2))) =
      μ.map (fun ω ↦ ((ω.1, histThrough t ω.2.2.1), (ω.2.2.2 t, histBefore t ω.2.2.2))) :=
    pmf_map_congr μ fun ω hω ↦ by simp [f, codeJointPMF_act_eq_detActionSeq M n g hω]
  dsimp only [μ] at h1 h2 ⊢
  simp only [rvCondMutualInfo_def, rvCondEntropy_def, rvEntropy_def, h1, h2]
/-- Step-$t$ message-observation conditional mutual information equals the directed information step
of the induced randomized strategy `codeInducedStrategy g`. -/
theorem rvCondMutualInfo_msg_obs_eq_directedInfoStep [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card A Y n) (t : Fin n) : rvCondMutualInfo (codeJointPMF M n g)
      Prod.fst (fun ω ↦ ω.2.2.2 t) (fun ω ↦ histBefore t ω.2.2.2) =
      directedInfoStep M n (codeInducedStrategy g) t :=
  (rvCondMutualInfo_msg_obs_eq_msg_act_obs M n g t).trans
    (rvCondMutualInfo_msg_act_obs_codeJointPMF M n g t)
/-- Step-$t$ data-processing bound $I^g(M^{(n)}; Y_t \mid Y^{t-1}) \le I^{P^g}(A^t; Y_t \mid
Y^{t-1})$. -/
theorem rvCondMutualInfo_msg_obs_le_directedInfoStep [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card A Y n) (t : Fin n) : rvCondMutualInfo (codeJointPMF M n g)
      Prod.fst (fun ω ↦ ω.2.2.2 t) (fun ω ↦ histBefore t ω.2.2.2) ≤
      directedInfoStep M n (codeInducedStrategy g) t :=
  (rvCondMutualInfo_le_of_isCondIndep (isCondIndep_msg_obs_codeJointPMF M n g t)).trans_eq
    (rvCondMutualInfo_codeJointPMF_eq_directedInfoStep M n g t)
/-- For any controller-encoder strategy $g$, $I^g(M^{(n)}; Y^n) = I^{P^g}(A^n \to Y^n)$. -/
theorem codeMutualInfo_eq_directedInfo [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card] (g : EncoderStrategy M_card A Y n) :
    codeMutualInfo M n g = directedInfo M n (codeInducedStrategy g) := by
  rw [codeMutualInfo_eq_sum, directedInfo_def]
  exact Finset.sum_congr rfl fun t _ ↦ rvCondMutualInfo_msg_obs_eq_directedInfoStep M n g t
/-- Data-processing inequality $I^g(M^{(n)}; Y^n) \le I^{P^g}(A^n \to Y^n)$ for any
controller-encoder strategy $g$. -/
theorem codeMutualInfo_le_directedInfo [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card] (g : EncoderStrategy M_card A Y n) :
    codeMutualInfo M n g ≤ directedInfo M n (codeInducedStrategy g) :=
  (codeMutualInfo_eq_directedInfo M n g).le
/-- For any admissible encoder $g \in \mathcal{E}_n(\kappa)$, $I^g(M^{(n)}; Y^n) \le
C_{FB,n}(\kappa)$. -/
theorem codeMutualInfo_le_infoCCCapacityFinite [Fintype X] [Fintype A] [Fintype Y]
    {M : POMDP X A Y} {n M_card : ℕ} [NeZero M_card] {κ : ℝ}
    {g : EncoderStrategy M_card A Y n} (hg : g ∈ admissibleEncoders M n M_card κ) :
    codeMutualInfo M n g ≤ infoCCCapacityFinite M n κ :=
  (codeMutualInfo_le_directedInfo M n g).trans
    (directedInfo_le_infoCCCapacityFinite (codeInducedStrategy_mem_admissibleStrategies hg))
/-- The image of $\mathcal{E}_n(\kappa)$ under `codeMutualInfo M n` is bounded above. -/
theorem bddAbove_codeMutualInfo_admissibleEncoders [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n M_card : ℕ) [NeZero M_card] (κ : ℝ) :
    BddAbove (codeMutualInfo M n '' admissibleEncoders M n M_card κ) := by
  refine ⟨(n : ℝ) * Real.log (Fintype.card Y), ?_⟩
  rintro _ ⟨g, -, rfl⟩
  exact (codeMutualInfo_le_directedInfo M n g).trans
    (directedInfo_le_mul_log_card M n (codeInducedStrategy g))
/-- Supremum bound $\sup_{g \in \mathcal{E}_n(\kappa)} I^g(M^{(n)}; Y^n) \le C_{FB,n}(\kappa)$ when
$\mathcal{E}_n(\kappa)$ is nonempty. -/
theorem sSup_codeMutualInfo_le_infoCCCapacityFinite [Fintype X] [Fintype A] [Fintype Y]
    {M : POMDP X A Y} {n M_card : ℕ} [NeZero M_card] {κ : ℝ}
    (hne : (admissibleEncoders M n M_card κ).Nonempty) :
    sSup (codeMutualInfo M n '' admissibleEncoders M n M_card κ) ≤ infoCCCapacityFinite M n κ := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨g, hg, rfl⟩; exact codeMutualInfo_le_infoCCCapacityFinite hg
end OperationalCodeDataProcessing
/-! ## Converse Coding Theorem (Non-Asymptotic Fano Bound and Asymptotic Converse) -/
section ConverseTheorem
variable {X A Y : Type*}
/-- Uniform message entropy decomposition $\log |\mathcal{M}^{(n)}| = H^g(M^{(n)} \mid Y^n) +
I^g(M^{(n)}; Y^n)$. -/
theorem log_card_eq_condEntropy_add_codeMutualInfo [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card] (C : OperationalCode M_card A Y n) :
    Real.log (M_card : ℝ) = rvCondEntropy (codeJointPMF M n C.encoder) Prod.fst (fun ω ↦ ω.2.2.2) +
        codeMutualInfo M n C.encoder := by
  have _ : Nonempty (Fin M_card) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero (NeZero.ne M_card))
  have hent : rvEntropy (codeJointPMF M n C.encoder) Prod.fst = Real.log (M_card : ℝ) := by
    simpa only [Fintype.card_fin] using
      rvEntropy_of_map_eq_uniformFintype (codeJointPMF_map_fst M n C.encoder)
  rw [codeMutualInfo_def, ← rvEntropy_eq_rvCondEntropy_add_rvMutualInfo, hent]
/-- Fano's inequality for an operational code $C$: $H^g(M^{(n)} \mid Y^n) \le h(\varepsilon_n) +
\varepsilon_n \log |\mathcal{M}^{(n)}|$. -/
theorem condEntropy_codeJointPMF_le_fano [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card] (C : OperationalCode M_card A Y n) :
    rvCondEntropy (codeJointPMF M n C.encoder) Prod.fst (fun ω ↦ ω.2.2.2) ≤
      Real.binEntropy (codeErrorProb M n C) + codeErrorProb M n C * Real.log (M_card : ℝ) := by
  simpa only [Fintype.card_fin, codeErrorProb_def] using
    rvCondEntropy_le_binEntropy_add_mul_log
      (codeJointPMF M n C.encoder) Prod.fst (fun ω ↦ ω.2.2.2) C.decoder
/-- Non-asymptotic Fano bound on $\log |\mathcal{M}^{(n)}|$. -/
theorem log_card_le_binEntropy_add_codeMutualInfo [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card] (C : OperationalCode M_card A Y n) :
    Real.log (M_card : ℝ) ≤ Real.binEntropy (codeErrorProb M n C) +
        codeErrorProb M n C * Real.log (M_card : ℝ) + codeMutualInfo M n C.encoder := by
  linarith [log_card_eq_condEntropy_add_codeMutualInfo M n C,
    condEntropy_codeJointPMF_le_fano M n C]
/-- Non-asymptotic Fano bound $(1 - \varepsilon_n) \log |\mathcal{M}^{(n)}| \le h(\varepsilon_n) +
I^g(M^{(n)}; Y^n)$. -/
theorem one_sub_codeErrorProb_mul_log_card_le [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card] (C : OperationalCode M_card A Y n) :
    (1 - codeErrorProb M n C) * Real.log (M_card : ℝ) ≤
      Real.binEntropy (codeErrorProb M n C) + codeMutualInfo M n C.encoder := by
  linarith [log_card_le_binEntropy_add_codeMutualInfo M n C]
/-- Non-asymptotic Fano bound on the signalling rate $r_n = \frac{1}{n} \log |\mathcal{M}^{(n)}|$ in
terms of `codeMutualInfo`. -/
theorem signallingRate_le_fano_codeMutualInfo [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card] (C : OperationalCode M_card A Y n) :
    signallingRate n M_card ≤ Real.binEntropy (codeErrorProb M n C) / (n : ℝ) +
        codeErrorProb M n C * signallingRate n M_card + codeMutualInfo M n C.encoder / (n : ℝ) := by
  rw [signallingRate_def]
  have h := div_le_div_of_nonneg_right
    (log_card_le_binEntropy_add_codeMutualInfo M n C) (Nat.cast_nonneg n)
  simpa only [add_div, mul_div_assoc] using h
/-- Non-asymptotic Fano converse inequality bounding the signalling rate $r_n$ of an admissible code
via the finite-horizon capacity $C_{FB,n}(\kappa)$. -/
theorem signallingRate_le_fano_infoCCCapacityFinite [Fintype X] [Fintype A] [Fintype Y]
    {M : POMDP X A Y} {n M_card : ℕ} [NeZero M_card] {κ : ℝ}
    {C : OperationalCode M_card A Y n} (hg : C.encoder ∈ admissibleEncoders M n M_card κ) :
    signallingRate n M_card ≤ Real.binEntropy (codeErrorProb M n C) / (n : ℝ) +
        codeErrorProb M n C * signallingRate n M_card + infoCCCapacityFinite M n κ / (n : ℝ) := by
  have h1 := signallingRate_le_fano_codeMutualInfo M n C
  have h2 := div_le_div_of_nonneg_right
    (codeMutualInfo_le_infoCCCapacityFinite hg) (Nat.cast_nonneg n)
  linarith
/-- Non-asymptotic Fano converse inequality in the form $(1 - \varepsilon_n) r_n \le \frac{1}{n}
h(\varepsilon_n) + \frac{1}{n} C_{FB,n}(\kappa)$. -/
theorem one_sub_codeErrorProb_mul_signallingRate_le [Fintype X] [Fintype A] [Fintype Y]
    {M : POMDP X A Y} {n M_card : ℕ} [NeZero M_card] {κ : ℝ}
    {C : OperationalCode M_card A Y n} (hg : C.encoder ∈ admissibleEncoders M n M_card κ) :
    (1 - codeErrorProb M n C) * signallingRate n M_card ≤
      Real.binEntropy (codeErrorProb M n C) / (n : ℝ) + infoCCCapacityFinite M n κ / (n : ℝ) := by
  linarith [signallingRate_le_fano_infoCCCapacityFinite hg]
private lemma isBoundedUnder_ge_of_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop f :=
  ⟨0, Filter.eventually_map.2 (Filter.Eventually.of_forall hf)⟩
private lemma isCoboundedUnder_ge_of_eventually_le {f : ℕ → ℝ} {B : ℝ}
    (hf : ∀ᶠ n in Filter.atTop, f n ≤ B) : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop f :=
  Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨B, Filter.eventually_map.2 hf⟩
private lemma liminf_le_of_eventually_le_add_tendsto_zero {r a δ : ℕ → ℝ}
    (hr_bdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop r)
    (ha_cobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop a)
    (hle : ∀ᶠ n in Filter.atTop, r n ≤ a n + δ n) (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    Filter.liminf r Filter.atTop ≤ Filter.liminf a Filter.atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_of_forall_lt_imp_le_of_dense fun d hd ↦ ?_
  have hcr : ∀ᶠ n in Filter.atTop, c < r n := Filter.eventually_lt_of_lt_liminf hc hr_bdd
  have hδη : ∀ᶠ n in Filter.atTop, δ n < c - d := (tendsto_order.1 hδ).2 (c - d) (sub_pos.2 hd)
  refine Filter.le_liminf_of_le ha_cobdd ?_
  filter_upwards [hle, hcr, hδη] with n hle_n hcr_n hδη_n; linarith
/-- **Asymptotic Converse Theorem**: for any admissible sequence of operational codes $C_n$ whose
average decoding error probability $\varepsilon_n$ tends to $0$ as $n \to \infty$, $$\liminf_{n \to
\infty} \frac{1}{n} \log |\mathcal{M}^{(n)}| \le \liminf_{n \to \infty} \frac{1}{n} I^{g_n}(M^{(n)};
Y^n) \le \liminf_{n \to \infty} \sup_{g \in \mathcal{E}_n(\kappa)} \frac{1}{n} I^g(M^{(n)}; Y^n) \le
C_{FB}(\kappa).$$ -/
theorem liminf_signallingRate_le_of_tendsto_codeErrorProb [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (κ : ℝ) (M_card : ℕ → ℕ) [∀ n, NeZero (M_card n)]
    (C : ∀ n, OperationalCode (M_card n) A Y n)
    (hadm : ∀ n, (C n).encoder ∈ admissibleEncoders M n (M_card n) κ)
    (herr : Filter.Tendsto (fun n ↦ codeErrorProb M n (C n)) Filter.atTop (nhds 0)) :
    Filter.liminf (fun n ↦ signallingRate n (M_card n)) Filter.atTop ≤
        Filter.liminf (fun n ↦ codeMutualInfo M n (C n).encoder / (n : ℝ)) Filter.atTop ∧
      Filter.liminf (fun n ↦ codeMutualInfo M n (C n).encoder / (n : ℝ)) Filter.atTop ≤
        Filter.liminf
          (fun n ↦ sSup (codeMutualInfo M n '' admissibleEncoders M n (M_card n) κ) / (n : ℝ))
          Filter.atTop ∧ Filter.liminf
          (fun n ↦ sSup (codeMutualInfo M n '' admissibleEncoders M n (M_card n) κ) / (n : ℝ))
          Filter.atTop ≤ infoCCCapacity M κ ∧
      Filter.liminf (fun n ↦ signallingRate n (M_card n)) Filter.atTop ≤ infoCCCapacity M κ := by
  let r : ℕ → ℝ := fun n ↦ signallingRate n (M_card n)
  let a : ℕ → ℝ := fun n ↦ codeMutualInfo M n (C n).encoder / (n : ℝ)
  let b : ℕ → ℝ := fun n ↦
    sSup (codeMutualInfo M n '' admissibleEncoders M n (M_card n) κ) / (n : ℝ)
  let c : ℕ → ℝ := fun n ↦ infoCCCapacityFinite M n κ / (n : ℝ)
  let ε : ℕ → ℝ := fun n ↦ codeErrorProb M n (C n)
  let B : ℝ := max 0 (Real.log (Fintype.card Y))
  have ha_le_b : ∀ n, a n ≤ b n := fun n ↦
    div_le_div_of_nonneg_right
      (le_csSup (bddAbove_codeMutualInfo_admissibleEncoders M n (M_card n) κ)
        (Set.mem_image_of_mem _ (hadm n))) (Nat.cast_nonneg n)
  have hb_le_c : ∀ n, b n ≤ c n := fun n ↦
    div_le_div_of_nonneg_right
      (sSup_codeMutualInfo_le_infoCCCapacityFinite ⟨(C n).encoder, hadm n⟩) (Nat.cast_nonneg n)
  have hc_le_B : ∀ᶠ n in Filter.atTop, c n ≤ B := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsup_le : infoCCCapacityFinite M n κ ≤ (n : ℝ) * Real.log (Fintype.card Y) := by
      refine csSup_le ⟨directedInfo M n (codeInducedStrategy (C n).encoder),
        Set.mem_image_of_mem _ (codeInducedStrategy_mem_admissibleStrategies (hadm n))⟩ ?_
      rintro _ ⟨P, -, rfl⟩; exact directedInfo_le_mul_log_card M n P
    calc c n ≤ ((n : ℝ) * Real.log (Fintype.card Y)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hsup_le hn_pos.le
      _ = Real.log (Fintype.card Y) := mul_div_cancel_left₀ _ hn_pos.ne'
      _ ≤ B := le_max_right 0 _
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦
    div_nonneg (codeMutualInfo_nonneg M n (C n).encoder) (Nat.cast_nonneg n)
  have hr_nonneg : ∀ n, 0 ≤ r n := fun n ↦ signallingRate_nonneg n (M_card n)
  have hr_bdd := isBoundedUnder_ge_of_nonneg hr_nonneg
  have ha_bdd := isBoundedUnder_ge_of_nonneg ha_nonneg
  have hb_bdd := isBoundedUnder_ge_of_nonneg fun n ↦ (ha_nonneg n).trans (ha_le_b n)
  have ha_cobdd := isCoboundedUnder_ge_of_eventually_le
    (hc_le_B.mono fun n hn ↦ ((ha_le_b n).trans (hb_le_c n)).trans hn)
  have hb_cobdd := isCoboundedUnder_ge_of_eventually_le
    (hc_le_B.mono fun n hn ↦ (hb_le_c n).trans hn)
  have hc_cobdd := isCoboundedUnder_ge_of_eventually_le hc_le_B
  have hbin_tendsto : Filter.Tendsto (fun n ↦ Real.binEntropy (ε n) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have hrhs : Filter.Tendsto (fun n : ℕ ↦ Real.log 2 * (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := Real.log 2)).mul tendsto_one_div_atTop_nhds_zero_nat
    refine squeeze_zero'
      (Filter.Eventually.of_forall fun n ↦
        div_nonneg (Real.binEntropy_nonneg (codeErrorProb_nonneg M n (C n))
          (codeErrorProb_le_one M n (C n))) (Nat.cast_nonneg n))
      (Filter.Eventually.of_forall fun n ↦ by
        rw [← mul_one_div]; exact mul_le_mul_of_nonneg_right Real.binEntropy_le_log_two
          (one_div_nonneg.2 (Nat.cast_nonneg n))) hrhs
  have hr_eventually_le : ∀ᶠ n in Filter.atTop, r n ≤ 2 * (1 + B) := by
    have hε_half : ∀ᶠ n in Filter.atTop, ε n ≤ 1 / 2 :=
      ((tendsto_order.1 herr).2 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le
    have hbin_one : ∀ᶠ n in Filter.atTop, Real.binEntropy (ε n) / (n : ℝ) ≤ 1 :=
      ((tendsto_order.1 hbin_tendsto).2 1 (by norm_num)).mono fun _ h ↦ h.le
    filter_upwards [hε_half, hbin_one, hc_le_B] with n hε_n hbin_n hc_n
    have hfano := one_sub_codeErrorProb_mul_signallingRate_le (hadm n)
    change (1 - ε n) * r n ≤ Real.binEntropy (ε n) / (n : ℝ) + c n at hfano
    have hr0 : 0 ≤ r n := hr_nonneg n; nlinarith
  have hεr_tendsto : Filter.Tendsto (fun n ↦ ε n * r n) Filter.atTop (nhds 0) := by
    have hrhs : Filter.Tendsto (fun n ↦ ε n * (2 * (1 + B))) Filter.atTop (nhds 0) := by
      simpa using herr.mul_const (2 * (1 + B))
    refine squeeze_zero'
      (Filter.Eventually.of_forall fun n ↦
        mul_nonneg (codeErrorProb_nonneg M n (C n)) (hr_nonneg n))
      (hr_eventually_le.mono fun n hn ↦
        mul_le_mul_of_nonneg_left hn (codeErrorProb_nonneg M n (C n))) hrhs
  have h1 : Filter.liminf r Filter.atTop ≤ Filter.liminf a Filter.atTop := by
    have hδ_zero : Filter.Tendsto (fun n ↦ Real.binEntropy (ε n) / (n : ℝ) + ε n * r n)
        Filter.atTop (nhds 0) := by simpa using hbin_tendsto.add hεr_tendsto
    refine liminf_le_of_eventually_le_add_tendsto_zero hr_bdd ha_cobdd ?_ hδ_zero
    exact Filter.Eventually.of_forall fun n ↦ by
      have h := signallingRate_le_fano_codeMutualInfo M n (C n)
      change r n ≤ Real.binEntropy (ε n) / (n : ℝ) + ε n * r n + a n at h; linarith
  have h2 : Filter.liminf a Filter.atTop ≤ Filter.liminf b Filter.atTop :=
    Filter.liminf_le_liminf (Filter.Eventually.of_forall ha_le_b) ha_bdd hb_cobdd
  have h3 : Filter.liminf b Filter.atTop ≤ infoCCCapacity M κ :=
    Filter.liminf_le_liminf (Filter.Eventually.of_forall hb_le_c) hb_bdd hc_cobdd
  exact ⟨h1, h2, h3, (h1.trans h2).trans h3⟩
/-- Every achievable control-coding rate $R$ satisfies $R \le C_{FB}(\kappa)$. -/
theorem IsAchievableCCRate.le_infoCCCapacity [Fintype X] [Fintype A] [Fintype Y]
    {M : POMDP X A Y} {κ R : ℝ} (h : IsAchievableCCRate M κ R) :
    R ≤ infoCCCapacity M κ := by
  rcases h with ⟨M_card, hne, C, hadm, herr, hR⟩
  exact hR.trans
    (liminf_signallingRate_le_of_tendsto_codeErrorProb M κ M_card C hadm herr).2.2.2
/-- If for each horizon $n$ there exists an admissible deterministic feedback strategy, then rate $R
= 0$ is achievable (`IsAchievableCCRate M κ 0`). -/
theorem isAchievableCCRate_zero [Fintype X] [Fintype A] [Fintype Y] {M : POMDP X A Y} {κ : ℝ}
    (hadm : ∀ n, ∃ e : DetStrategy A Y n, detToRandStrategy e ∈ admissibleStrategies M n κ) :
    IsAchievableCCRate M κ 0 := by
  choose e he using hadm
  let C : ∀ n, OperationalCode 1 A Y n := fun n ↦ { encoder := fun _ ↦ e n, decoder := fun _ ↦ 0 }
  refine ⟨fun _ ↦ 1, fun _ ↦ inferInstance, C, fun n ↦ ?_, ?_, ?_⟩
  · rw [mem_admissibleEncoders_iff, codeExpectedAvgCost_def, codeExpectedTotalCost_eq_avg_messages]
    simpa [expectedAvgCost_def] using he n
  · have herr0 : (fun n ↦ codeErrorProb M n (C n)) = fun _ ↦ 0 := by
      funext n; refine Finset.sum_eq_zero fun ω _ ↦ ?_
      have h0 : (C n).decoder ω.2.2.2 = ω.1 := Subsingleton.elim _ _
      simp [h0]
    rw [herr0]; exact tendsto_const_nhds
  · have hrate0 : (fun n ↦ signallingRate n 1) = fun _ ↦ 0 := by funext n; simp [signallingRate_def]
    rw [hrate0, Filter.liminf_const]
/-- **Converse Bound on Operational Capacity**: when the set of achievable rates is nonempty,
$C^{FB}(\kappa) \le C_{FB}(\kappa)$. -/
theorem operationalCCCapacity_le_infoCCCapacity [Fintype X] [Fintype A] [Fintype Y]
    {M : POMDP X A Y} {κ : ℝ} (hne : {R : ℝ | IsAchievableCCRate M κ R}.Nonempty) :
    operationalCCCapacity M κ ≤ infoCCCapacity M κ := csSup_le hne fun _ hR ↦ hR.le_infoCCCapacity
end ConverseTheorem
/-! ## Random Feedback Strategy Coding, Feinstein's Bound, and Achievability -/
section RandomStrategyCodingAndAchievability
variable {X A Y : Type*}
/-- Stage-$t$ product distribution over deterministic feedback tables $e_t : A^t \times Y^t \to A$
induced by a randomized control strategy $P$. -/
def randomStageStrategyPMF [Fintype A] [Fintype Y] {n : ℕ}
    (P : RandStrategy A Y n) (t : Fin n) :
    PMF ((Fin t.1 → A) → (Fin t.1 → Y) → A) :=
  PMF.pi fun a_bf ↦ PMF.pi fun y_bf ↦ P t a_bf y_bf
/-- Product distribution over horizon-$n$ deterministic feedback policies $e \in
\mathrm{DetStrategy}\,A\,Y\,n$ induced by a randomized control strategy $P$. -/
def randomDetStrategyPMF [Fintype A] [Fintype Y] {n : ℕ}
    (P : RandStrategy A Y n) : PMF (DetStrategy A Y n) :=
  PMF.pi (randomStageStrategyPMF P)
/-- i.i.d.\ random controller-encoder ensemble over `EncoderStrategy M_card A Y n` with marginal
`randomDetStrategyPMF P` for each message $m \in \mathrm{Fin}\,M_{\mathrm{card}}$. -/
def randomEncoderPMF [Fintype A] [Fintype Y] (M_card : ℕ) {n : ℕ}
    (P : RandStrategy A Y n) : PMF (EncoderStrategy M_card A Y n) :=
  PMF.pi fun _ : Fin M_card ↦ randomDetStrategyPMF P
private lemma piSplit_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (p : ∀ i, PMF (α i)) (i₀ : ι) (a : α i₀) (rest : ∀ j : {j : ι // j ≠ i₀}, α j.1) :
    PMF.pi p ((Equiv.piSplitAt i₀ α).symm (a, rest)) =
      p i₀ a * PMF.pi (fun j : {j : ι // j ≠ i₀} ↦ p j.1) rest := by
  let eqv := (Equiv.piSplitAt i₀ α).symm
  have hi0 : eqv (a, rest) i₀ = a := by simp [eqv]
  rw [PMF.pi_apply, PMF.pi_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi0]; congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase i₀)]
  let esub : ↥(Finset.univ.erase i₀) ≃ {j : ι // j ≠ i₀} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.1 k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.2 ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change p k.1 (eqv (a, rest) k.1) = p k.1 (rest k); rw [hk]
private lemma pmf_pi_map_eval {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (i₀ : ι) : (PMF.pi p).map (fun f ↦ f i₀) = p i₀ := by
  classical
  let _ := fun i ↦ Fintype.ofFinite (α i)
  ext a₀; rw [PMF.map_apply, tsum_fintype]
  let eqv := (Equiv.piSplitAt i₀ α).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α i₀) (rest : ∀ j : {j : ι // j ≠ i₀}, α j.1),
      (if a₀ = eqv (a, rest) i₀ then PMF.pi p (eqv (a, rest)) else 0) =
        (if a₀ = a then p i₀ a else 0) *
          PMF.pi (fun j : {j : ι // j ≠ i₀} ↦ p j.1) rest := fun a rest ↦ by
    have hi0 : eqv (a, rest) i₀ = a := by simp [eqv]
    rw [hi0, piSplit_apply p i₀ a rest]; split_ifs <;> simp
  simp_rw [hterm, ← Finset.mul_sum]
  have hrest : (∑ rest : ∀ j : {j : ι // j ≠ i₀}, α j.1,
      PMF.pi (fun j : {j : ι // j ≠ i₀} ↦ p j.1) rest) = 1 :=
    (tsum_fintype _).symm.trans (PMF.pi fun j : {j : ι // j ≠ i₀} ↦ p j.1).tsum_coe
  simp_rw [hrest, mul_one]; simp
/-- Evaluating a random stage-$t$ table $e_t \sim \mathrm{randomStageStrategyPMF}\,P\,t$ at any
history pair $(a^{t-1}, y^{t-1})$ recovers $P_t(\cdot \mid a^{t-1}, y^{t-1})$. -/
@[simp] theorem randomStageStrategyPMF_map_eval [Fintype A] [Fintype Y] {n : ℕ}
    (P : RandStrategy A Y n) (t : Fin n) (a_bf : Fin t.1 → A) (y_bf : Fin t.1 → Y) :
    (randomStageStrategyPMF P t).map (fun e_t ↦ e_t a_bf y_bf) = P t a_bf y_bf := by
  change ((randomStageStrategyPMF P t).map
    ((fun h : (Fin t.1 → Y) → A ↦ h y_bf) ∘
      (fun e_t : (Fin t.1 → A) → (Fin t.1 → Y) → A ↦ e_t a_bf))) = _
  rw [← PMF.map_comp, randomStageStrategyPMF, pmf_pi_map_eval, pmf_pi_map_eval]
/-- The expected strategy weight of `detToRandStrategy e` under $e \sim
\mathrm{randomDetStrategyPMF}\,P$ equals `strategyWeight P a y`. -/
theorem sum_randomDetStrategyPMF_strategyWeight [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] {n : ℕ} (P : RandStrategy A Y n) (a : Fin n → A) (y : Fin n → Y) :
    (∑ e : DetStrategy A Y n,
      (randomDetStrategyPMF P e).toReal * (strategyWeight (detToRandStrategy e) a y).toReal) =
      (strategyWeight P a y).toReal := by
  have h_ennreal : (∑ e : DetStrategy A Y n,
      randomDetStrategyPMF P e * strategyWeight (detToRandStrategy e) a y) =
      strategyWeight P a y := by
    have hterm : ∀ e : DetStrategy A Y n,
        randomDetStrategyPMF P e * strategyWeight (detToRandStrategy e) a y =
          ∏ t : Fin n, (randomStageStrategyPMF P t (e t) *
            PMF.pure (e t (histBefore t a) (histBefore t y)) (a t)) := fun e ↦ by
      rw [randomDetStrategyPMF, PMF.pi_apply, strategyWeight_def, Finset.prod_mul_distrib]; rfl
    simp_rw [hterm]
    rw [← Fintype.prod_sum (f := fun (t : Fin n) (e_t : (Fin t.1 → A) → (Fin t.1 → Y) → A) ↦
      randomStageStrategyPMF P t e_t *
        PMF.pure (e_t (histBefore t a) (histBefore t y)) (a t)), strategyWeight_def]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hmap := congrArg (fun q : PMF A ↦ q (a t))
      (randomStageStrategyPMF_map_eval P t (histBefore t a) (histBefore t y))
    rw [PMF.map_apply, tsum_fintype] at hmap; rw [← hmap]
    refine Finset.sum_congr rfl fun e_t _ ↦ ?_
    rw [PMF.pure_apply]; by_cases h : a t = e_t (histBefore t a) (histBefore t y) <;> simp [h]
  rw [← h_ennreal, ENNReal.toReal_sum fun e _ ↦
    ENNReal.mul_ne_top ((randomDetStrategyPMF P).apply_ne_top e)
      (by rw [strategyWeight_def]; exact ENNReal.prod_ne_top fun t _ ↦ (PMF.pure _).apply_ne_top _)]
  exact Finset.sum_congr rfl fun e _ ↦ ENNReal.toReal_mul.symm
/-- Averaging `trajPMF M n (detToRandStrategy e)` over $e \sim \mathrm{randomDetStrategyPMF}\,P$
recovers `trajPMF M n P` pointwise on every trajectory $\omega \in \mathrm{Traj}\,X\,A\,Y\,n$. -/
theorem sum_randomDetStrategyPMF_trajPMF [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (ω : Traj X A Y n) :
    (∑ e : DetStrategy A Y n,
      (randomDetStrategyPMF P e).toReal * (trajPMF M n (detToRandStrategy e) ω).toReal) =
      (trajPMF M n P ω).toReal := by
  simp_rw [trajPMF_apply, ENNReal.toReal_mul, ← mul_assoc, ← Finset.sum_mul,
    sum_randomDetStrategyPMF_strategyWeight]
/-- Averaging `expectedTotalCost M n (detToRandStrategy e)` over $e \sim
\mathrm{randomDetStrategyPMF}\,P$ recovers `expectedTotalCost M n P`. -/
theorem sum_randomDetStrategyPMF_expectedTotalCost [Fintype X] [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) :
    (∑ e : DetStrategy A Y n,
      (randomDetStrategyPMF P e).toReal * expectedTotalCost M n (detToRandStrategy e)) =
      expectedTotalCost M n P := by
  simp_rw [expectedTotalCost_def, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_randomDetStrategyPMF_trajPMF]
/-- Averaging `expectedAvgCost M n (detToRandStrategy e)` over $e \sim
\mathrm{randomDetStrategyPMF}\,P$ recovers `expectedAvgCost M n P`. -/
theorem sum_randomDetStrategyPMF_expectedAvgCost [Fintype X] [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) :
    (∑ e : DetStrategy A Y n,
      (randomDetStrategyPMF P e).toReal * expectedAvgCost M n (detToRandStrategy e)) =
      expectedAvgCost M n P := by
  simp_rw [expectedAvgCost_def, ← mul_div_assoc, ← Finset.sum_div,
    sum_randomDetStrategyPMF_expectedTotalCost]
private lemma sum_pi_eval_mul' {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : PMF α) (f : α → ℝ) (i₀ : ι) : (∑ c : ι → α, (PMF.pi (fun _ : ι ↦ μ) c).toReal * f (c i₀)) =
      ∑ a : α, (μ a).toReal * f a := by
  let eqv := (Equiv.piSplitAt i₀ (fun _ : ι ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {j : ι // j ≠ i₀} → α),
      (PMF.pi (fun _ : ι ↦ μ) (eqv (a, rest))).toReal * f (eqv (a, rest) i₀) =
        ((μ a).toReal * f a) * (PMF.pi (fun _ : {j : ι // j ≠ i₀} ↦ μ) rest).toReal :=
    fun a rest ↦ by
      have hi0 : eqv (a, rest) i₀ = a := by simp [eqv]
      rw [hi0, piSplit_apply (fun _ : ι ↦ μ) i₀ a rest, ENNReal.toReal_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum, (PMF.pi (fun _ : {j : ι // j ≠ i₀} ↦ μ)).sum_toReal_eq_one,
    mul_one]
private lemma sum_pi_pair_mul' {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : PMF α) {m m' : ι} (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : ι → α, (PMF.pi (fun _ : ι ↦ μ) c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ : ι ↦ α)).symm
  let j₀ : {j : ι // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {j : ι // j ≠ m} → α),
      (PMF.pi (fun _ : ι ↦ μ) (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) m) (eqv1 (a, rest) m') =
      (μ a).toReal * ((PMF.pi (fun _ : {j : ι // j ≠ m} ↦ μ) rest).toReal *
        G a (rest j₀)) := fun a rest ↦ by
    have h1 : eqv1 (a, rest) m = a := by simp [eqv1]
    have h2 : eqv1 (a, rest) m' = rest j₀ := by simp [eqv1, j₀, hne]
    rw [h1, h2, piSplit_apply (fun _ : ι ↦ μ) m a rest, ENNReal.toReal_mul]; ring
  simp_rw [hs1, ← Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_pi_eval_mul' μ (fun b ↦ G a b) j₀, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring
/-- Averaging `codeExpectedAvgCost M n g` over $g \sim
\mathrm{randomEncoderPMF}\,M_{\mathrm{card}}\,P$ recovers `expectedAvgCost M n P`. -/
theorem sum_randomEncoderPMF_codeExpectedAvgCost [Fintype X] [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card] (P : RandStrategy A Y n) :
    (∑ g : EncoderStrategy M_card A Y n,
      (randomEncoderPMF M_card P g).toReal * codeExpectedAvgCost M n g) =
      expectedAvgCost M n P := by
  have hM_ne : (M_card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M_card)
  have havg : ∀ g : EncoderStrategy M_card A Y n, codeExpectedAvgCost M n g =
        (∑ m : Fin M_card, expectedAvgCost M n (detToRandStrategy (g m))) / (M_card : ℝ) :=
    fun g ↦ by
      rw [codeExpectedAvgCost_def, codeExpectedTotalCost_eq_avg_messages,
        inv_mul_eq_div, div_div, mul_comm (M_card : ℝ), ← div_div, Finset.sum_div]; rfl
  simp_rw [havg, ← mul_div_assoc, Finset.mul_sum]; rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ m : Fin M_card, (∑ g : EncoderStrategy M_card A Y n,
        (randomEncoderPMF M_card P g).toReal * expectedAvgCost M n (detToRandStrategy (g m))) =
      expectedAvgCost M n P := fun m ↦
    (sum_pi_eval_mul' (randomDetStrategyPMF P)
      (fun e ↦ expectedAvgCost M n (detToRandStrategy e)) m).trans
      (sum_randomDetStrategyPMF_expectedAvgCost M n P)
  simp_rw [hinner]; simp [hM_ne]
/-- Joint action-observation distribution $\mathbf{P}^P_{A^n, Y^n}$ under strategy $P$. -/
def actObsPMF (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) :
    PMF ((Fin n → A) × (Fin n → Y)) := (trajPMF M n P).map Prod.snd
lemma actObsPMF_def (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) :
    actObsPMF M n P = (trajPMF M n P).map Prod.snd := rfl
/-- Marginal observation distribution $\mathbf{P}^P_{Y^n}$ under strategy $P$. -/
def obsMargPMF (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) : PMF (Fin n → Y) :=
  (trajPMF M n P).map (fun ω ↦ ω.2.2)
lemma obsMargPMF_def (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) :
    obsMargPMF M n P = (trajPMF M n P).map (fun ω ↦ ω.2.2) := rfl
/-- Averaging `actObsPMF M n (detToRandStrategy e)` over $e \sim \mathrm{randomDetStrategyPMF}\,P$
recovers `actObsPMF M n P`. -/
theorem sum_randomDetStrategyPMF_actObsPMF [Finite X] [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (z : (Fin n → A) × (Fin n → Y)) :
    (∑ e : DetStrategy A Y n,
      (randomDetStrategyPMF P e).toReal * (actObsPMF M n (detToRandStrategy e) z).toReal) =
      (actObsPMF M n P z).toReal := by
  let _ := Fintype.ofFinite X
  simp_rw [actObsPMF, pmf_map_snd_toReal', Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ sum_randomDetStrategyPMF_trajPMF M n P (x, z)
/-- Averaging `obsMargPMF M n (detToRandStrategy e)` over $e \sim \mathrm{randomDetStrategyPMF}\,P$
recovers `obsMargPMF M n P`. -/
theorem sum_randomDetStrategyPMF_obsMargPMF [Finite X] [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (y : Fin n → Y) :
    (∑ e : DetStrategy A Y n,
      (randomDetStrategyPMF P e).toReal * (obsMargPMF M n (detToRandStrategy e) y).toReal) =
      (obsMargPMF M n P y).toReal := by
  have hm : ∀ Q : RandStrategy A Y n,
      (obsMargPMF M n Q y).toReal = ∑ a : Fin n → A, (actObsPMF M n Q (a, y)).toReal := fun Q ↦ by
    have hmap : obsMargPMF M n Q = (actObsPMF M n Q).map Prod.snd := by
      rw [obsMargPMF, actObsPMF, PMF.map_comp]; rfl
    rw [hmap, pmf_map_snd_toReal']
  simp_rw [hm, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ sum_randomDetStrategyPMF_actObsPMF M n P (a, y)
/-- Under a deterministic feedback strategy $e$, `actObsPMF M n (detToRandStrategy e) (a, y)`
concentrates on $a = \mathrm{detActionSeq}\,e\,y$ with mass `obsMargPMF M n (detToRandStrategy e)
y`. -/
theorem actObsPMF_detToRandStrategy_apply [Finite X] [Finite A] [DecidableEq A]
    (M : POMDP X A Y) (n : ℕ) (e : DetStrategy A Y n) (a : Fin n → A) (y : Fin n → Y) :
    (actObsPMF M n (detToRandStrategy e) (a, y)).toReal =
      if a = detActionSeq e y then (obsMargPMF M n (detToRandStrategy e) y).toReal else 0 := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite A
  have h1 : ∀ a' : Fin n → A, (actObsPMF M n (detToRandStrategy e) (a', y)).toReal =
        if a' = detActionSeq e y then
          ∑ x : Fin n → X, (envLikelihood M n x (detActionSeq e y) y).toReal else 0 := fun a' ↦ by
    rw [actObsPMF, pmf_map_snd_toReal']
    simp_rw [trajPMF_apply, strategyWeight_detToRandStrategy_eq_ite]
    by_cases ha' : a' = detActionSeq e y
    · subst ha'; simp
    · simp [ha']
  have hm : (obsMargPMF M n (detToRandStrategy e) y).toReal =
      ∑ x : Fin n → X, (envLikelihood M n x (detActionSeq e y) y).toReal := by
    have hmap : obsMargPMF M n (detToRandStrategy e) =
        (actObsPMF M n (detToRandStrategy e)).map Prod.snd := by
      rw [obsMargPMF, actObsPMF, PMF.map_comp]; rfl
    rw [hmap, pmf_map_snd_toReal']; simp_rw [h1]; simp
  rw [h1 a, hm]
/-- Directed information density threshold set $\{(a^n, y^n) \mid e^\tau \cdot (\prod_{t=1}^n
P_t(a_t \mid a^{t-1}, y^{t-1})) \cdot \mathbf{P}^P(y^n) < \mathbf{P}^P(a^n, y^n)\}$. -/
def directedThresholdSet (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (τ : ℝ) :
    Set ((Fin n → A) × (Fin n → Y)) :=
  {z | Real.exp τ * (strategyWeight P z.1 z.2).toReal * (obsMargPMF M n P z.2).toReal <
    (actObsPMF M n P z).toReal}
/-- Membership in `directedThresholdSet M n P τ`. -/
@[simp, grind =] lemma mem_directedThresholdSet_iff
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (τ : ℝ) (z : (Fin n → A) × (Fin n → Y)) :
    z ∈ directedThresholdSet M n P τ ↔
      Real.exp τ * (strategyWeight P z.1 z.2).toReal * (obsMargPMF M n P z.2).toReal <
        (actObsPMF M n P z).toReal := Iff.rfl
/-- **Change-of-measure false-alarm bound** on `directedThresholdSet M n P τ`: the causally weighted
product measure of `directedThresholdSet M n P τ` is at most $e^{-\tau}$. -/
theorem sum_directedThresholdSet_falseAlarm_le [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (τ : ℝ) : (∑ z : (Fin n → A) × (Fin n → Y),
      (directedThresholdSet M n P τ).indicator
        (fun z ↦ (strategyWeight P z.1 z.2).toReal * (obsMargPMF M n P z.2).toReal) z) ≤
      Real.exp (-τ) := by
  have hpoint : ∀ z : (Fin n → A) × (Fin n → Y), (directedThresholdSet M n P τ).indicator
        (fun z ↦ (strategyWeight P z.1 z.2).toReal * (obsMargPMF M n P z.2).toReal) z ≤
      Real.exp (-τ) * (actObsPMF M n P z).toReal := fun z ↦ by
    by_cases hz : z ∈ directedThresholdSet M n P τ
    · rw [Set.indicator_of_mem hz]
      have hlt : Real.exp τ * ((strategyWeight P z.1 z.2).toReal *
          (obsMargPMF M n P z.2).toReal) < (actObsPMF M n P z).toReal := by
        simpa only [mem_directedThresholdSet_iff, mul_assoc] using hz
      have hmul := mul_le_mul_of_nonneg_left hlt.le (Real.exp_pos (-τ)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    · rw [Set.indicator_of_notMem hz]
      exact mul_nonneg (Real.exp_pos (-τ)).le ENNReal.toReal_nonneg
  calc (∑ z : (Fin n → A) × (Fin n → Y),
        (directedThresholdSet M n P τ).indicator
          (fun z ↦ (strategyWeight P z.1 z.2).toReal * (obsMargPMF M n P z.2).toReal) z)
      ≤ ∑ z : (Fin n → A) × (Fin n → Y), Real.exp (-τ) * (actObsPMF M n P z).toReal :=
        Finset.sum_le_sum fun z _ ↦ hpoint z
    _ = Real.exp (-τ) := by rw [← Finset.mul_sum, (actObsPMF M n P).sum_toReal_eq_one, mul_one]
/-- Feinstein threshold operational feedback code associated with an encoder $g$, reference
randomized strategy $P$, and threshold $\tau$. -/
def feinsteinFeedbackCode (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (P : RandStrategy A Y n) (τ : ℝ) (g : EncoderStrategy M_card A Y n) :
    OperationalCode M_card A Y n where
  encoder := g
  decoder y := by
    classical
    exact if h : ∃ m : Fin M_card,
        (detActionSeq (g m) y, y) ∈ directedThresholdSet M n P τ ∧
        ∀ m' : Fin M_card, (detActionSeq (g m') y, y) ∈ directedThresholdSet M n P τ → m' = m
      then h.choose else 0
/-- **Feinstein's random-coding error bound with feedback**: averaging the decoding error
probability of `feinsteinFeedbackCode M n P τ g` over the random encoder ensemble $g \sim
\mathrm{randomEncoderPMF}\,M_{\mathrm{card}}\,P$ yields at most $\mathbf{P}^P((A^n, Y^n) \notin
\mathcal{T}_\tau) + M_{\mathrm{card}} e^{-\tau}$. -/
theorem sum_randomEncoderPMF_codeErrorProb_le [Fintype X] [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (P : RandStrategy A Y n) (τ : ℝ) : (∑ g : EncoderStrategy M_card A Y n,
      (randomEncoderPMF M_card P g).toReal * codeErrorProb M n (feinsteinFeedbackCode M n P τ g)) ≤
      (∑ z : (Fin n → A) × (Fin n → Y),
        (directedThresholdSet M n P τ)ᶜ.indicator (fun z ↦ (actObsPMF M n P z).toReal) z) +
        (M_card : ℝ) * Real.exp (-τ) := by
  set T := directedThresholdSet M n P τ
  let oneFn : (Fin n → A) × (Fin n → Y) → ℝ := fun _ ↦ 1
  set Pmiss : ℝ := ∑ z : (Fin n → A) × (Fin n → Y),
    Tᶜ.indicator (fun z ↦ (actObsPMF M n P z).toReal) z
  let C_g := feinsteinFeedbackCode M n (M_card := M_card) P τ
  have hdec_union : ∀ (g : EncoderStrategy M_card A Y n) (m : Fin M_card) (y : Fin n → Y),
      (if (C_g g).decoder y ≠ m then (1 : ℝ) else 0) ≤
        Tᶜ.indicator oneFn (detActionSeq (g m) y, y) +
          ∑ m' ∈ Finset.univ.erase m, T.indicator oneFn (detActionSeq (g m') y, y) := fun g m y ↦ by
    split_ifs with herr
    · by_cases hmy : (detActionSeq (g m) y, y) ∈ T
      · have hex_other : ∃ m' ∈ Finset.univ.erase m, (detActionSeq (g m') y, y) ∈ T := by
          by_contra hno; push Not at hno
          have huniq : ∃ k : Fin M_card, (detActionSeq (g k) y, y) ∈ T ∧
              ∀ m' : Fin M_card, (detActionSeq (g m') y, y) ∈ T → m' = k := ⟨m, hmy, fun m' hm' ↦ by
              by_contra hne; exact hno m' (Finset.mem_erase.2 ⟨hne, Finset.mem_univ m'⟩) hm'⟩
          have hdec : (C_g g).decoder y = huniq.choose := dite_eq_left huniq
          exact herr (hdec.trans (huniq.choose_spec.2 m hmy).symm)
        obtain ⟨m₁, hm₁_mem, hm₁_T⟩ := hex_other
        have h1 : (1 : ℝ) ≤
            ∑ m' ∈ Finset.univ.erase m, T.indicator oneFn (detActionSeq (g m') y, y) :=
          (show (1 : ℝ) = T.indicator oneFn (detActionSeq (g m₁) y, y) by
            simp [oneFn, hm₁_T]).trans_le <| Finset.single_le_sum
              (f := fun m' : Fin M_card ↦ T.indicator oneFn (detActionSeq (g m') y, y))
              (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hm₁_mem
        linarith [Set.indicator_nonneg (s := Tᶜ) (f := oneFn) (fun _ _ ↦ zero_le_one)
          (detActionSeq (g m) y, y)]
      · have h1 : Tᶜ.indicator oneFn (detActionSeq (g m) y, y) = 1 :=
          Set.indicator_of_mem hmy oneFn
        linarith [Finset.sum_nonneg (s := Finset.univ.erase m) fun m' _ ↦
          Set.indicator_nonneg (s := T) (f := oneFn) (fun _ _ ↦ zero_le_one)
            (detActionSeq (g m') y, y)]
    · exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hcond_eq : ∀ (g : EncoderStrategy M_card A Y n) (m : Fin M_card),
      codeCondErrorProb M n (C_g g) m = ∑ y : Fin n → Y, if (C_g g).decoder y ≠ m then
          (obsMargPMF M n (detToRandStrategy (g m)) y).toReal else 0 := fun g m ↦ by
    rw [codeCondErrorProb_def]; simp_rw [Fintype.sum_prod_type]
    have hmap : ∀ y : Fin n → Y, (obsMargPMF M n (detToRandStrategy (g m)) y).toReal =
        ∑ x : Fin n → X, ∑ a : Fin n → A,
          (trajPMF M n (detToRandStrategy (g m)) (x, a, y)).toReal := fun y ↦ by
      have hm : obsMargPMF M n (detToRandStrategy (g m)) =
          (actObsPMF M n (detToRandStrategy (g m))).map Prod.snd := by
        rw [obsMargPMF, actObsPMF, PMF.map_comp]; rfl
      rw [hm, pmf_map_snd_toReal']; simp_rw [actObsPMF, pmf_map_snd_toReal']; exact Finset.sum_comm
    have hite : ∀ y : Fin n → Y, (if (C_g g).decoder y ≠ m then
          (obsMargPMF M n (detToRandStrategy (g m)) y).toReal else 0) =
        ∑ x : Fin n → X, ∑ a : Fin n → A, if (C_g g).decoder y ≠ m then
            (trajPMF M n (detToRandStrategy (g m)) (x, a, y)).toReal else 0 := fun y ↦ by
      rw [hmap y]; split_ifs <;> simp
    simp_rw [hite]; exact (Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have hmsg_exp : ∀ m : Fin M_card, (∑ g : EncoderStrategy M_card A Y n,
        (randomEncoderPMF M_card P g).toReal * codeCondErrorProb M n (C_g g) m) ≤
        Pmiss + (M_card : ℝ) * Real.exp (-τ) := fun m ↦ by
    have hpt : ∀ g : EncoderStrategy M_card A Y n, codeCondErrorProb M n (C_g g) m ≤
          (∑ z : (Fin n → A) × (Fin n → Y),
            Tᶜ.indicator (fun z ↦ (actObsPMF M n (detToRandStrategy (g m)) z).toReal) z) +
          ∑ m' ∈ Finset.univ.erase m, ∑ z : (Fin n → A) × (Fin n → Y),
            T.indicator (fun z ↦ (strategyWeight (detToRandStrategy (g m')) z.1 z.2).toReal *
                (obsMargPMF M n (detToRandStrategy (g m)) z.2).toReal) z := fun g ↦ by
      rw [hcond_eq g m]
      calc (∑ y : Fin n → Y, if (C_g g).decoder y ≠ m then
              (obsMargPMF M n (detToRandStrategy (g m)) y).toReal else 0)
          ≤ ∑ y : Fin n → Y, (obsMargPMF M n (detToRandStrategy (g m)) y).toReal *
              (Tᶜ.indicator oneFn (detActionSeq (g m) y, y) +
                ∑ m' ∈ Finset.univ.erase m, T.indicator oneFn (detActionSeq (g m') y, y)) :=
            Finset.sum_le_sum fun y _ ↦ by
              have hmul := mul_le_mul_of_nonneg_left (hdec_union g m y)
                (ENNReal.toReal_nonneg (a := obsMargPMF M n (detToRandStrategy (g m)) y))
              split_ifs at hmul ⊢ <;> linarith
        _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
            · rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
              have ha : ∀ a : Fin n → A,
                  Tᶜ.indicator (fun z ↦ (actObsPMF M n (detToRandStrategy (g m)) z).toReal)
                    (a, y) = if a = detActionSeq (g m) y then
                    (obsMargPMF M n (detToRandStrategy (g m)) y).toReal *
                      Tᶜ.indicator oneFn (detActionSeq (g m) y, y) else 0 := fun a ↦ by
                by_cases ha : a = detActionSeq (g m) y
                · subst ha
                  by_cases h : (detActionSeq (g m) y, y) ∈ Tᶜ <;>
                    simp [h, actObsPMF_detToRandStrategy_apply, oneFn]
                · by_cases h : (a, y) ∈ Tᶜ <;>
                    simp [h, ha, actObsPMF_detToRandStrategy_apply]
              simp_rw [ha]; simp
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m' _ ↦ ?_
              rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
              have ha : ∀ a : Fin n → A,
                  T.indicator (fun z ↦ (strategyWeight (detToRandStrategy (g m')) z.1 z.2).toReal *
                      (obsMargPMF M n (detToRandStrategy (g m)) z.2).toReal) (a, y) =
                  if a = detActionSeq (g m') y then
                    (obsMargPMF M n (detToRandStrategy (g m)) y).toReal *
                      T.indicator oneFn (detActionSeq (g m') y, y) else 0 := fun a ↦ by
                by_cases ha : a = detActionSeq (g m') y
                · subst ha
                  by_cases h : (detActionSeq (g m') y, y) ∈ T <;>
                    simp [h, strategyWeight_detToRandStrategy_eq_ite, oneFn]
                · by_cases h : (a, y) ∈ T <;>
                    simp [h, ha, strategyWeight_detToRandStrategy_eq_ite]
              simp_rw [ha]; simp
    have hexp_le : (∑ g : EncoderStrategy M_card A Y n,
        (randomEncoderPMF M_card P g).toReal * codeCondErrorProb M n (C_g g) m) ≤
        (∑ g : EncoderStrategy M_card A Y n, (randomEncoderPMF M_card P g).toReal *
          ∑ z : (Fin n → A) × (Fin n → Y),
            Tᶜ.indicator (fun z ↦ (actObsPMF M n (detToRandStrategy (g m)) z).toReal) z) +
        ∑ m' ∈ Finset.univ.erase m, ∑ g : EncoderStrategy M_card A Y n,
          (randomEncoderPMF M_card P g).toReal * ∑ z : (Fin n → A) × (Fin n → Y),
              T.indicator (fun z ↦ (strategyWeight (detToRandStrategy (g m')) z.1 z.2).toReal *
                  (obsMargPMF M n (detToRandStrategy (g m)) z.2).toReal) z :=
      (Finset.sum_le_sum fun g _ ↦
        mul_le_mul_of_nonneg_left (hpt g) ENNReal.toReal_nonneg).trans_eq <| by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    have hterm1 : (∑ g : EncoderStrategy M_card A Y n, (randomEncoderPMF M_card P g).toReal *
        ∑ z : (Fin n → A) × (Fin n → Y),
          Tᶜ.indicator (fun z ↦ (actObsPMF M n (detToRandStrategy (g m)) z).toReal) z) = Pmiss := by
      rw [randomEncoderPMF, sum_pi_eval_mul' (randomDetStrategyPMF P)
        (fun e ↦ ∑ z, Tᶜ.indicator (fun z ↦ (actObsPMF M n (detToRandStrategy e) z).toReal) z) m]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : z ∈ Tᶜ
      · simp_rw [Set.indicator_of_mem hz]; exact sum_randomDetStrategyPMF_actObsPMF M n P z
      · simp [hz]
    have hterm2 : ∀ m' ∈ Finset.univ.erase m,
        (∑ g : EncoderStrategy M_card A Y n, (randomEncoderPMF M_card P g).toReal *
          ∑ z : (Fin n → A) × (Fin n → Y),
            T.indicator (fun z ↦ (strategyWeight (detToRandStrategy (g m')) z.1 z.2).toReal *
                (obsMargPMF M n (detToRandStrategy (g m)) z.2).toReal) z) ≤
        Real.exp (-τ) := fun m' hm' ↦ by
      rw [randomEncoderPMF, sum_pi_pair_mul' (randomDetStrategyPMF P) (Finset.mem_erase.1 hm').1
        (fun e e' ↦ ∑ z, T.indicator
          (fun z ↦ (strategyWeight (detToRandStrategy e') z.1 z.2).toReal *
            (obsMargPMF M n (detToRandStrategy e) z.2).toReal) z)]
      have hpair_eq : (∑ e : DetStrategy A Y n, ∑ e' : DetStrategy A Y n,
          (randomDetStrategyPMF P e).toReal * (randomDetStrategyPMF P e').toReal *
            ∑ z : (Fin n → A) × (Fin n → Y),
              T.indicator (fun z ↦ (strategyWeight (detToRandStrategy e') z.1 z.2).toReal *
                  (obsMargPMF M n (detToRandStrategy e) z.2).toReal) z) =
          ∑ z : (Fin n → A) × (Fin n → Y), T.indicator
              (fun z ↦ (strategyWeight P z.1 z.2).toReal * (obsMargPMF M n P z.2).toReal) z := by
        simp_rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hz : z ∈ T
        · simp only [hz, Set.indicator_of_mem]
          have hinner : ∀ e : DetStrategy A Y n, (∑ e' : DetStrategy A Y n,
                (randomDetStrategyPMF P e).toReal * (randomDetStrategyPMF P e').toReal *
                  ((strategyWeight (detToRandStrategy e') z.1 z.2).toReal *
                    (obsMargPMF M n (detToRandStrategy e) z.2).toReal)) =
              (strategyWeight P z.1 z.2).toReal * ((randomDetStrategyPMF P e).toReal *
                (obsMargPMF M n (detToRandStrategy e) z.2).toReal) := fun e ↦ by
            rw [← sum_randomDetStrategyPMF_strategyWeight P z.1 z.2, Finset.sum_mul]
            exact Finset.sum_congr rfl fun e' _ ↦ by ring
          refine (Finset.sum_congr rfl fun e _ ↦ hinner e).trans ?_
          rw [← Finset.mul_sum, sum_randomDetStrategyPMF_obsMargPMF M n P z.2]
        · simp [hz]
      rw [hpair_eq]; exact sum_directedThresholdSet_falseAlarm_le M n P τ
    have hsum2 : (∑ m' ∈ Finset.univ.erase m, ∑ g : EncoderStrategy M_card A Y n,
        (randomEncoderPMF M_card P g).toReal * ∑ z : (Fin n → A) × (Fin n → Y),
            T.indicator (fun z ↦ (strategyWeight (detToRandStrategy (g m')) z.1 z.2).toReal *
                (obsMargPMF M n (detToRandStrategy (g m)) z.2).toReal) z) ≤
        (M_card : ℝ) * Real.exp (-τ) :=
      (Finset.sum_le_sum fun m' hm' ↦ hterm2 m' hm').trans <|
        (by simp : _ ≤ ((Finset.univ.erase m).card : ℝ) * Real.exp (-τ)).trans <|
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast
              (Finset.card_le_univ (Finset.univ.erase m)).trans_eq (Fintype.card_fin M_card))
            (Real.exp_pos (-τ)).le
    linarith
  have hM_pos : (0 : ℝ) < M_card := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M_card))
  have havg : (∑ g : EncoderStrategy M_card A Y n, (randomEncoderPMF M_card P g).toReal *
        codeErrorProb M n (feinsteinFeedbackCode M n P τ g)) =
      (∑ g : EncoderStrategy M_card A Y n, ∑ m : Fin M_card,
        (randomEncoderPMF M_card P g).toReal * codeCondErrorProb M n (C_g g) m) / (M_card : ℝ) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    change (randomEncoderPMF M_card P g).toReal * codeErrorProb M n (C_g g) = _
    rw [codeErrorProb_eq_avg_condErrorProb, inv_mul_eq_div, ← mul_div_assoc, Finset.mul_sum]
  rw [havg, Finset.sum_comm, div_le_iff₀ hM_pos]
  refine (Finset.sum_le_sum fun m _ ↦ hmsg_exp m).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
private lemma exists_le_of_pmf_expectation_le' {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    {B : ℝ} (hle : ∑ a : α, (μ a).toReal * f a ≤ B) : ∃ a : α, f a ≤ B := by
  by_contra hall; push Not at hall
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have ha₀_pos : 0 < (μ a₀).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff a₀).1 ha₀) (μ.apply_ne_top a₀)
  have hstrict : ∑ a : α, (μ a).toReal * B < ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) ha₀_pos⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hstrict; linarith
/-- **Non-asymptotic existence of an admissible feedback code**: given a reference randomized
strategy $P$, threshold $\tau$, and an admissible deterministic fallback policy $e_0$, there exists
an operational code $C$ with $C.\mathrm{encoder} \in \mathcal{E}_n(\kappa)$ and decoding error
probability bounded by the Feinstein threshold bound plus the cost-violation probability. -/
theorem exists_admissible_code_codeErrorProb_le [Fintype X] [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card] (κ : ℝ)
    (P : RandStrategy A Y n) (τ : ℝ)
    {e₀ : DetStrategy A Y n} (he₀ : detToRandStrategy e₀ ∈ admissibleStrategies M n κ) :
    ∃ C : OperationalCode M_card A Y n, C.encoder ∈ admissibleEncoders M n M_card κ ∧
      codeErrorProb M n C ≤ (∑ z : (Fin n → A) × (Fin n → Y),
          (directedThresholdSet M n P τ)ᶜ.indicator (fun z ↦ (actObsPMF M n P z).toReal) z) +
          (M_card : ℝ) * Real.exp (-τ) + (∑ g : EncoderStrategy M_card A Y n,
            {g | κ < codeExpectedAvgCost M n g}.indicator
              (fun g ↦ (randomEncoderPMF M_card P g).toReal) g) := by
  let C_clip : EncoderStrategy M_card A Y n → OperationalCode M_card A Y n := fun g ↦
    if codeExpectedAvgCost M n g ≤ κ then feinsteinFeedbackCode M n P τ g
    else { encoder := fun _ ↦ e₀, decoder := fun _ ↦ 0 }
  have hadm_clip : ∀ g, (C_clip g).encoder ∈ admissibleEncoders M n M_card κ := fun g ↦ by
    dsimp [C_clip]; split_ifs with hcost
    · exact hcost
    · rw [mem_admissibleEncoders_iff, codeExpectedAvgCost_def,
        codeExpectedTotalCost_eq_avg_messages]
      have hM_ne : (M_card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M_card)
      simpa [expectedAvgCost_def, hM_ne] using he₀
  have herr_clip : ∀ g, codeErrorProb M n (C_clip g) ≤
        codeErrorProb M n (feinsteinFeedbackCode M n P τ g) +
          {g | κ < codeExpectedAvgCost M n g}.indicator (fun _ ↦ (1 : ℝ)) g := fun g ↦ by
    have hle1 : codeErrorProb M n (C_clip g) ≤ 1 := codeErrorProb_le_one M n (C_clip g)
    have hnn : 0 ≤ codeErrorProb M n (feinsteinFeedbackCode M n P τ g) :=
      codeErrorProb_nonneg M n (feinsteinFeedbackCode M n P τ g)
    by_cases hcost : codeExpectedAvgCost M n g ≤ κ
    · have hnot : g ∉ {g' | κ < codeExpectedAvgCost M n g'} := not_lt.2 hcost
      have heq : C_clip g = feinsteinFeedbackCode M n P τ g := ite_eq_left hcost
      rw [heq, Set.indicator_of_notMem hnot, add_zero]
    · have hmem : g ∈ {g' | κ < codeExpectedAvgCost M n g'} := not_le.1 hcost
      rw [Set.indicator_of_mem hmem]; linarith
  have hexp : (∑ g : EncoderStrategy M_card A Y n,
      (randomEncoderPMF M_card P g).toReal * codeErrorProb M n (C_clip g)) ≤
      (∑ z : (Fin n → A) × (Fin n → Y),
        (directedThresholdSet M n P τ)ᶜ.indicator (fun z ↦ (actObsPMF M n P z).toReal) z) +
        (M_card : ℝ) * Real.exp (-τ) + (∑ g : EncoderStrategy M_card A Y n,
          {g | κ < codeExpectedAvgCost M n g}.indicator
            (fun g ↦ (randomEncoderPMF M_card P g).toReal) g) := by
    calc (∑ g, (randomEncoderPMF M_card P g).toReal * codeErrorProb M n (C_clip g))
        ≤ (∑ g, (randomEncoderPMF M_card P g).toReal *
            codeErrorProb M n (feinsteinFeedbackCode M n P τ g)) +
          ∑ g, (randomEncoderPMF M_card P g).toReal *
            {g | κ < codeExpectedAvgCost M n g}.indicator (fun _ ↦ (1 : ℝ)) g :=
          (Finset.sum_le_sum fun g _ ↦
            mul_le_mul_of_nonneg_left (herr_clip g) ENNReal.toReal_nonneg).trans_eq
            (by simp_rw [mul_add, Finset.sum_add_distrib])
      _ ≤ _ := by
          have hfein := sum_randomEncoderPMF_codeErrorProb_le M n (M_card := M_card) P τ
          have hind : (∑ g : EncoderStrategy M_card A Y n, (randomEncoderPMF M_card P g).toReal *
                {g | κ < codeExpectedAvgCost M n g}.indicator (fun _ ↦ (1 : ℝ)) g) =
              ∑ g : EncoderStrategy M_card A Y n,
                {g | κ < codeExpectedAvgCost M n g}.indicator
                  (fun g ↦ (randomEncoderPMF M_card P g).toReal) g := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            by_cases h : g ∈ {g' | κ < codeExpectedAvgCost M n g'} <;> simp [h]
          linarith
  obtain ⟨g₀, hg₀⟩ := exists_le_of_pmf_expectation_le' (randomEncoderPMF M_card P) hexp
  exact ⟨C_clip g₀, hadm_clip g₀, hg₀⟩
/-- **Information and cost stability** (in the sense of Ihara): for every target rate $R$ and
threshold $\gamma$ with $0 \le R < \gamma < C_{FB}(\kappa)$, there exist a sequence of randomized
strategies $P_n$ and admissible fallback deterministic policies $e_{0,n}$ such that the
directed-information density underflow probability at threshold $n \gamma$ and the ensemble
cost-overflow probability above $\kappa$ both converge to $0$ as $n \to \infty$. -/
def IsInfoCostStable [Fintype X] [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
    (M : POMDP X A Y) (κ : ℝ) : Prop :=
  (∀ n, ∃ e₀ : DetStrategy A Y n, detToRandStrategy e₀ ∈ admissibleStrategies M n κ) ∧
  ∀ ⦃R γ : ℝ⦄, 0 ≤ R → R < γ → γ < infoCCCapacity M κ →
    ∃ P : ∀ n, RandStrategy A Y n,
      Filter.Tendsto
        (fun n ↦ ∑ z : (Fin n → A) × (Fin n → Y),
          (directedThresholdSet M n (P n) ((n : ℝ) * γ))ᶜ.indicator
            (fun z ↦ (actObsPMF M n (P n) z).toReal) z)
        Filter.atTop (nhds 0) ∧
      ∀ (M_card : ℕ → ℕ) [∀ n, NeZero (M_card n)],
        Filter.Tendsto
          (fun n ↦ ∑ g : EncoderStrategy (M_card n) A Y n,
            {g | κ < codeExpectedAvgCost M n g}.indicator
              (fun g ↦ (randomEncoderPMF (M_card n) (P n) g).toReal) g)
          Filter.atTop (nhds 0)
lemma isInfoCostStable_def [Fintype X] [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
    (M : POMDP X A Y) (κ : ℝ) : IsInfoCostStable M κ ↔
      (∀ n, ∃ e₀ : DetStrategy A Y n, detToRandStrategy e₀ ∈ admissibleStrategies M n κ) ∧
      ∀ ⦃R γ : ℝ⦄, 0 ≤ R → R < γ → γ < infoCCCapacity M κ → ∃ P : ∀ n, RandStrategy A Y n,
        Filter.Tendsto (fun n ↦ ∑ z : (Fin n → A) × (Fin n → Y),
          (directedThresholdSet M n (P n) ((n : ℝ) * γ))ᶜ.indicator
            (fun z ↦ (actObsPMF M n (P n) z).toReal) z) Filter.atTop (nhds 0) ∧
        ∀ (M_card : ℕ → ℕ) [∀ n, NeZero (M_card n)], Filter.Tendsto
          (fun n ↦ ∑ g : EncoderStrategy (M_card n) A Y n,
            {g | κ < codeExpectedAvgCost M n g}.indicator
              (fun g ↦ (randomEncoderPMF (M_card n) (P n) g).toReal) g)
          Filter.atTop (nhds 0) := Iff.rfl
/-- **Achievability Theorem**: under information and cost stability (`IsInfoCostStable M κ`), every
control-coding rate $0 \le R < C_{FB}(\kappa)$ is achievable (`IsAchievableCCRate M κ R`). -/
theorem isAchievableCCRate_of_infoCostStable [Fintype X] [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] {M : POMDP X A Y} {κ R : ℝ} (hstab : IsInfoCostStable M κ)
    (hR0 : 0 ≤ R) (hR : R < infoCCCapacity M κ) : IsAchievableCCRate M κ R := by
  choose e₀ he₀ using hstab.1
  let δ : ℝ := (infoCCCapacity M κ - R) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let γ : ℝ := R + δ
  have hRγ : R < γ := by dsimp [γ]; linarith
  have hγ_cap : γ < infoCCCapacity M κ := by dsimp [γ, δ]; linarith
  obtain ⟨P, hP_info, hP_cost⟩ := hstab.2 hR0 hRγ hγ_cap
  let M_card : ℕ → ℕ := fun n ↦ max 1 ⌈Real.exp ((n : ℝ) * R)⌉₊
  have hM_ne : ∀ n, NeZero (M_card n) := fun n ↦ ⟨by dsimp [M_card]; omega⟩
  have hM_rate : ∀ n, 1 ≤ n → R ≤ signallingRate n (M_card n) := fun n hn1 ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hexp_le : Real.exp ((n : ℝ) * R) ≤ (M_card n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
    have hlog_le := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at hlog_le; rw [signallingRate_def, le_div_iff₀ hn_pos]; linarith
  have hM_upper : ∀ n, (M_card n : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := fun n ↦ by
    have hexp_ge1 : 1 ≤ Real.exp ((n : ℝ) * R) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hR0)
    have hceil_lt : (⌈Real.exp ((n : ℝ) * R)⌉₊ : ℝ) < Real.exp ((n : ℝ) * R) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    dsimp [M_card]; rw [Nat.cast_max, Nat.cast_one]; exact max_le (by linarith) (by linarith)
  have hex_code : ∀ n, ∃ C : OperationalCode (M_card n) A Y n,
      C.encoder ∈ admissibleEncoders M n (M_card n) κ ∧ codeErrorProb M n C ≤
        (∑ z : (Fin n → A) × (Fin n → Y), (directedThresholdSet M n (P n) ((n : ℝ) * γ))ᶜ.indicator
            (fun z ↦ (actObsPMF M n (P n) z).toReal) z) + 2 * (Real.exp (-δ)) ^ n +
          (∑ g : EncoderStrategy (M_card n) A Y n,
            {g | κ < codeExpectedAvgCost M n g}.indicator
              (fun g ↦ (randomEncoderPMF (M_card n) (P n) g).toReal) g) := fun n ↦ by
    obtain ⟨C, hC_adm, hC_err⟩ :=
      exists_admissible_code_codeErrorProb_le M n (M_card := M_card n) κ
        (P n) ((n : ℝ) * γ) (he₀ n)
    refine ⟨C, hC_adm, hC_err.trans ?_⟩
    have hexp_term : (M_card n : ℝ) * Real.exp (-((n : ℝ) * γ)) ≤ 2 * (Real.exp (-δ)) ^ n := by
      calc (M_card n : ℝ) * Real.exp (-((n : ℝ) * γ))
          ≤ (2 * Real.exp ((n : ℝ) * R)) * Real.exp (-((n : ℝ) * γ)) :=
            mul_le_mul_of_nonneg_right (hM_upper n) (Real.exp_pos _).le
        _ = 2 * (Real.exp (-δ)) ^ n := by
            rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]; dsimp [γ]; ring_nf
    linarith
  choose C hC_adm hC_err using hex_code
  refine ⟨M_card, hM_ne, C, hC_adm, ?_, ?_⟩
  · have hexp_lt1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hδ)
    have ht_exp : Filter.Tendsto (fun n : ℕ ↦ 2 * (Real.exp (-δ)) ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-δ)).le hexp_lt1)
    have ht_rhs : Filter.Tendsto (fun n ↦ (∑ z : (Fin n → A) × (Fin n → Y),
            (directedThresholdSet M n (P n) ((n : ℝ) * γ))ᶜ.indicator
              (fun z ↦ (actObsPMF M n (P n) z).toReal) z) + 2 * (Real.exp (-δ)) ^ n +
            (∑ g : EncoderStrategy (M_card n) A Y n,
              {g | κ < codeExpectedAvgCost M n g}.indicator
                (fun g ↦ (randomEncoderPMF (M_card n) (P n) g).toReal) g))
        Filter.atTop (nhds 0) := by
      simpa using (hP_info.add ht_exp).add (hP_cost M_card)
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ codeErrorProb_nonneg M n (C n))
      (Filter.Eventually.of_forall hC_err) ht_rhs
  · have h_cobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
        (fun n ↦ signallingRate n (M_card n)) := by
      refine isCoboundedUnder_ge_of_eventually_le (B := R + 1) ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hn1_real : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hn_pos : (0 : ℝ) < n := by linarith
      have hlog : Real.log (M_card n : ℝ) ≤ Real.log 2 + (n : ℝ) * R := by
        have hpos : (0 : ℝ) < M_card n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne (M_card n)))
        have h1 := Real.log_le_log hpos (hM_upper n)
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
        exact h1
      have hlog2 : Real.log 2 / (n : ℝ) ≤ 1 := by
        rw [div_le_iff₀ hn_pos]
        have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      calc signallingRate n (M_card n)
          ≤ (Real.log 2 + (n : ℝ) * R) / (n : ℝ) :=
            div_le_div_of_nonneg_right hlog hn_pos.le
        _ = Real.log 2 / (n : ℝ) + R := by rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
        _ ≤ R + 1 := by linarith
    exact Filter.le_liminf_of_le h_cobdd
      ((Filter.eventually_ge_atTop 1).mono fun n hn1 ↦ hM_rate n hn1)
/-- Under `IsInfoCostStable M κ`, the information-theoretic capacity $C_{FB}(\kappa)$ is
non-negative. -/
theorem infoCCCapacity_nonneg_of_infoCostStable [Fintype X] [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] {M : POMDP X A Y} {κ : ℝ} (hstab : IsInfoCostStable M κ) :
    0 ≤ infoCCCapacity M κ := (isAchievableCCRate_zero hstab.1).le_infoCCCapacity
/-- **Equivalent Information-Theoretic Characterization of Operational Capacity**: under information
and cost stability (`IsInfoCostStable M κ`), the operational control-coding capacity coincides with
the information-theoretic capacity: $C^{FB}(\kappa) = C_{FB}(\kappa)$. -/
theorem operationalCCCapacity_eq_infoCCCapacity [Fintype X] [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] {M : POMDP X A Y} {κ : ℝ} (hstab : IsInfoCostStable M κ) :
    operationalCCCapacity M κ = infoCCCapacity M κ := by
  have h0_ach : IsAchievableCCRate M κ 0 := isAchievableCCRate_zero hstab.1
  have h_bdd : BddAbove {R : ℝ | IsAchievableCCRate M κ R} :=
    ⟨infoCCCapacity M κ, fun _ hR ↦ hR.le_infoCCCapacity⟩
  refine le_antisymm (operationalCCCapacity_le_infoCCCapacity ⟨0, h0_ach⟩) ?_
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases lt_or_ge r 0 with hr_neg | hr0
  · exact hr_neg.le.trans (le_csSup h_bdd h0_ach)
  · exact le_csSup h_bdd (isAchievableCCRate_of_infoCostStable hstab hr0 hr)
end RandomStrategyCodingAndAchievability
/-! ## Compiled Counterexample for Source Discrepancies: Literal Equation `NDM-6_a` -/
section ErrataCounterexample
variable {X A Y : Type*}
/-- If an operational code $g$ satisfies the literal unconditioned-on-$A_t$ condition
$\mathbf{P}_{Y_t \mid Y^{t-1}, A^t, M^{(n)}} = \mathbf{P}_{Y_t \mid Y^{t-1}, A^{t-1}}$ at step $t$,
then the conditional mutual information $I^{P^g}(A_t; Y_t \mid A^{t-1}, Y^{t-1})$ vanishes. -/
theorem rvCondMutualInfo_act_obs_eq_zero_of_literal_eq_II_3 [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card A Y n) (t : Fin n) (h_lit : IsCondIndep (codeJointPMF M n g)
      (fun ω ↦ (ω.1, ω.2.2.1 t)) (fun ω ↦ ω.2.2.2 t)
      (fun ω ↦ (histBefore t ω.2.2.1, histBefore t ω.2.2.2))) :
    rvCondMutualInfo (trajPMF M n (codeInducedStrategy g)) (fun ω ↦ ω.2.1 t) (fun ω ↦ ω.2.2 t)
      (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) = 0 := by
  let μ := codeJointPMF M n g
  have hmap : rvCondMutualInfo (trajPMF M n (codeInducedStrategy g))
      (fun ω ↦ ω.2.1 t) (fun ω ↦ ω.2.2 t) (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) =
    rvCondMutualInfo μ (fun ω ↦ ω.2.2.1 t) (fun ω ↦ ω.2.2.2 t)
      (fun ω ↦ (histBefore t ω.2.2.1, histBefore t ω.2.2.2)) := by
    rw [← codeJointPMF_map_snd M n g]
    simp only [μ, rvCondMutualInfo_def, rvCondEntropy_def, rvEntropy_def, PMF.map_comp]; rfl
  rw [hmap, rvCondMutualInfo_comm]
  have h_nonneg : 0 ≤ rvCondMutualInfo μ (fun ω ↦ ω.2.2.2 t) (fun ω ↦ ω.2.2.1 t)
      (fun ω ↦ (histBefore t ω.2.2.1, histBefore t ω.2.2.2)) := rvCondMutualInfo_nonneg _ _ _ _
  have h1 := h_lit.symm.rvCondEntropy_eq
  have h2 := rvCondEntropy_le_comp_right μ (fun ω ↦ ω.2.2.2 t)
    (fun ω ↦ ((ω.1, ω.2.2.1 t), (histBefore t ω.2.2.1, histBefore t ω.2.2.2)))
    (fun p ↦ (p.1.2, p.2))
  dsimp only [Function.comp_def] at h2
  rw [rvCondMutualInfo_def] at h_nonneg ⊢; linarith
/-- At horizon $n = 1$, if an operational code $g$ satisfies the literal unconditioned-on-$A_1$
condition $\mathbf{P}_{Y_1 \mid Y^0, A^1, M^{(1)}} = \mathbf{P}_{Y_1 \mid Y^0, A^0}$, then both
$I^{P^g}(A^1 \to Y^1) = 0$ and $I^g(M^{(1)}; Y^1) = 0$. -/
theorem directedInfo_eq_zero_of_literal_eq_II_3 [Fintype A] [Fintype Y]
    (M : POMDP X A Y) {M_card : ℕ} [NeZero M_card] (g : EncoderStrategy M_card A Y 1)
    (h_lit : IsCondIndep (codeJointPMF M 1 g) (fun ω ↦ (ω.1, ω.2.2.1 0)) (fun ω ↦ ω.2.2.2 0)
      (fun ω ↦ (histBefore 0 ω.2.2.1, histBefore 0 ω.2.2.2))) :
    directedInfo M 1 (codeInducedStrategy g) = 0 ∧ codeMutualInfo M 1 g = 0 := by
  let ν := trajPMF M 1 (codeInducedStrategy g)
  have h0 := rvCondMutualInfo_act_obs_eq_zero_of_literal_eq_II_3 M 1 g 0 h_lit
  have hstep : directedInfoStep M 1 (codeInducedStrategy g) 0 = 0 := by
    rw [directedInfoStep_def, rvCondMutualInfo_comm]; rw [rvCondMutualInfo_comm] at h0
    let e₀ : (Fin 0 → Y) ≃ ((Fin 0 → A) × (Fin 0 → Y)) :=
      { toFun := fun y ↦ (Fin.elim0, y), invFun := Prod.snd
        left_inv := fun _ ↦ rfl, right_inv := fun q ↦ Prod.ext (Subsingleton.elim _ _) rfl }
    let e₁ : ((Fin 1 → A) × (Fin 0 → Y)) ≃ (A × ((Fin 0 → A) × (Fin 0 → Y))) :=
      { toFun := fun p ↦ (p.1 0, (Fin.elim0, p.2)), invFun := fun q ↦ (fun _ ↦ q.1, q.2.2)
        left_inv := fun p ↦ Prod.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]) rfl
        right_inv := fun q ↦ Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl) }
    have hW : (e₀ ∘ fun ω : Traj X A Y 1 ↦ histBefore (0 : Fin 1) ω.2.2) =
        fun ω : Traj X A Y 1 ↦ (histBefore (0 : Fin 1) ω.2.1, histBefore (0 : Fin 1) ω.2.2) := by
      funext ω; exact Prod.ext (Subsingleton.elim _ _) rfl
    have hUW : (e₁ ∘ fun ω : Traj X A Y 1 ↦
        (histThrough (0 : Fin 1) ω.2.1, histBefore (0 : Fin 1) ω.2.2)) = fun ω : Traj X A Y 1 ↦
          (ω.2.1 0, (histBefore (0 : Fin 1) ω.2.1, histBefore (0 : Fin 1) ω.2.2)) := by
      funext ω; exact Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl)
    rw [rvCondMutualInfo_def,
      ← rvCondEntropy_comp_equiv_right ν (fun ω ↦ ω.2.2 0) (fun ω ↦ histBefore 0 ω.2.2) e₀,
      ← rvCondEntropy_comp_equiv_right ν (fun ω ↦ ω.2.2 0)
        (fun ω ↦ (histThrough 0 ω.2.1, histBefore 0 ω.2.2)) e₁, hW, hUW, ← rvCondMutualInfo_def]
    exact h0
  have hd : directedInfo M 1 (codeInducedStrategy g) = 0 := by
    rw [directedInfo_def, Fin.sum_univ_one, hstep]
  exact ⟨hd, (codeMutualInfo_eq_directedInfo M 1 g).trans hd⟩
/-- Concrete 1-step binary noiseless POMDP on `Bool` with zero stage cost. -/
def counterexamplePOMDP : POMDP Bool Bool Bool where
  initLaw := PMF.pure false
  transKernel _ _ _ := PMF.pure false
  obsKernel _ _ a := PMF.pure a
  stageCost _ _ _ := 0
  stageCost_nonneg _ _ _ := le_rfl
@[simp] lemma counterexamplePOMDP_obsKernel (t : ℕ) (x a : Bool) :
    counterexamplePOMDP.obsKernel t x a = PMF.pure a := rfl
@[simp] lemma counterexamplePOMDP_stageCost (t : ℕ) (x a : Bool) :
    counterexamplePOMDP.stageCost t x a = 0 := rfl
/-- Concrete 2-message identity encoder on `counterexamplePOMDP` at horizon $n = 1$. -/
def counterexampleEncoder : EncoderStrategy 2 Bool Bool 1 := fun m _ _ _ ↦ decide (m = 1)
/-- In `counterexamplePOMDP`, `counterexampleEncoder` has `codeMutualInfo` and `directedInfo` both
equal to $\log 2 > 0$. -/
theorem directedInfo_counterexamplePOMDP :
    directedInfo counterexamplePOMDP 1 (codeInducedStrategy counterexampleEncoder) = Real.log 2 ∧
    codeMutualInfo counterexamplePOMDP 1 counterexampleEncoder = Real.log 2 := by
  let M := counterexamplePOMDP; let g := counterexampleEncoder; let μ := codeJointPMF M 1 g
  let d : (Fin 1 → Bool) → Fin 2 := fun y ↦ if y 0 then 1 else 0
  have hdet : ∀ ω : Fin 2 × Traj Bool Bool Bool 1, μ ω ≠ 0 → ω.1 = d ω.2.2.2 := by
    rintro ⟨m, x, a, y⟩ hω
    have hact : a = detActionSeq (g m) y := codeJointPMF_act_eq_detActionSeq M 1 g hω
    have ha0 : a 0 = decide (m = 1) := by
      have h0 := congrFun hact 0; rw [← detActionSeq_step (g m) y 0] at h0; exact h0
    rw [codeJointPMF_apply, trajPMF_apply, envLikelihood_succ] at hω
    have hobs : M.obsKernel 0 (x (Fin.last 0)) (a (Fin.last 0)) (y (Fin.last 0)) ≠ 0 := by
      intro h0; rw [h0] at hω; simp at hω
    change (PMF.pure (a 0)) (y 0) ≠ 0 at hobs; rw [PMF.pure_apply] at hobs
    have hy0 : y 0 = a 0 := by by_contra hne; exact hobs (ite_eq_right hne)
    dsimp [d]; rw [hy0, ha0]; fin_cases m <;> rfl
  have hcond0 : rvCondEntropy μ Prod.fst (fun ω ↦ ω.2.2.2) = 0 := by
    have hmap : μ.map (fun ω ↦ (ω.1, ω.2.2.2)) =
        μ.map (fun ω ↦ ((d ∘ fun ω' : Fin 2 × Traj Bool Bool Bool 1 ↦ ω'.2.2.2) ω, ω.2.2.2)) :=
      pmf_map_congr μ fun ω hω ↦ by simp [hdet ω hω]
    have hce : rvCondEntropy μ Prod.fst (fun ω ↦ ω.2.2.2) =
        rvCondEntropy μ (d ∘ fun ω ↦ ω.2.2.2) (fun ω ↦ ω.2.2.2) := by
      simp only [rvCondEntropy_def, rvEntropy_def, hmap]
    rw [hce, rvCondEntropy_comp_self]
  have hmi : codeMutualInfo M 1 g = Real.log 2 := by
    let C : OperationalCode 2 Bool Bool 1 := ⟨g, d⟩
    have hlog := log_card_eq_condEntropy_add_codeMutualInfo M 1 C
    change Real.log (2 : ℝ) = rvCondEntropy μ Prod.fst (fun ω ↦ ω.2.2.2) + codeMutualInfo M 1 g
      at hlog; linarith
  exact ⟨(codeMutualInfo_eq_directedInfo M 1 g).symm.trans hmi, hmi⟩
/-- **Compiled Counterexample for Literal Equation `NDM-6_a`**: on the 1-step binary noiseless
POMDP `counterexamplePOMDP`, the 2-message identity encoder `counterexampleEncoder` satisfies:
1. `counterexampleEncoder ∈ admissibleEncoders counterexamplePOMDP 1 2 0`,
2. the repaired channel Markov chain $M^{(1)} \leftrightarrow (A^1, Y^0) \leftrightarrow Y_1$ holds,
3. the literal unconditioned-on-$A_1$ Markov chain
   $(M^{(1)}, A_1) \leftrightarrow (A^0, Y^0) \leftrightarrow Y_1$ is **false**, and
4. $I^{P^g}(A^1 \to Y^1) = I^g(M^{(1)}; Y^1) = \log 2 > 0$. -/
theorem exists_counterexample_literal_eq_II_3 :
    counterexampleEncoder ∈ admissibleEncoders counterexamplePOMDP 1 2 0 ∧
    IsCondIndep (codeJointPMF counterexamplePOMDP 1 counterexampleEncoder)
      Prod.fst (fun ω ↦ ω.2.2.2 0) (fun ω ↦ (histThrough 0 ω.2.2.1, histBefore 0 ω.2.2.2)) ∧
    ¬ IsCondIndep (codeJointPMF counterexamplePOMDP 1 counterexampleEncoder)
      (fun ω ↦ (ω.1, ω.2.2.1 0)) (fun ω ↦ ω.2.2.2 0)
      (fun ω ↦ (histBefore 0 ω.2.2.1, histBefore 0 ω.2.2.2)) ∧
    directedInfo counterexamplePOMDP 1 (codeInducedStrategy counterexampleEncoder) =
      Real.log 2 := by
  refine ⟨?_, isCondIndep_msg_obs_codeJointPMF counterexamplePOMDP 1 counterexampleEncoder 0,
    ?_, directedInfo_counterexamplePOMDP.1⟩
  · simp [mem_admissibleEncoders_iff, codeExpectedAvgCost_def, codeExpectedTotalCost_def,
      POMDP.totalCost_def]
  · intro h_lit
    have hdir := (directedInfo_eq_zero_of_literal_eq_II_3
      counterexamplePOMDP counterexampleEncoder h_lit).1
    linarith [directedInfo_counterexamplePOMDP.1, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
end ErrataCounterexample
end Papers.arxiv_2606_17743
end
