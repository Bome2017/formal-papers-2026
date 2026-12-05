module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chon Wai Ho, Sumeetpal S. Singh, Jiaqi Guo,
   "Bayesian learning for the stochastic shortest path problem", arXiv:2606.04845 (v1),
   https://arxiv.org/abs/2606.04845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04845.TabularDifferentiability

import Mathlib.Analysis.Calculus.Rademacher

/-!
# Tabular Hausdorff Manifold Posterior: Full-Rank Jacobian and Positive Normalizing Constant

Modified complete-dataset SSP `\widetilde{\mathcal{M}}` (`sections/appendix.tex:249-251`),
properness of greedy policies on `\widetilde{\mathcal{M}}` (`sections/appendix.tex:277-293`),
Lemma 6 (`\label{lem:cor:hausdorff}`), Theorem 3 (`\label{thm:hausdorff_maintext_tabular}`),
Corollary 2 (`\label{cor:tabularhausdorff_m}`), and Remark 2 (`\label{rem:hausdorff_corr}`)
under standard Lean axioms for `arXiv:2606.04845v1`.

## Main declarations

- `Papers.«arxiv-2606.04845».FiniteMDP.modifiedMDP`,
  `Papers.«arxiv-2606.04845».FiniteMDP.modifiedMDP_isSSP`: modified SSP `\widetilde{\mathcal{M}}`
  equalizing unobserved non-goal transitions directly to `sg`.
- `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.modifiedMDP_proper_of_greedy_fiber`: properness
  of any greedy policy for `θ ∈ \mathcal{O}_τ^{\bar{r}}` on `\widetilde{\mathcal{M}}`.
- `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.jacobianNormDet_pos_of_fiber`: Lemma 6
  (`\label{lem:cor:hausdorff}`), `0 < JG_τ(θ)` on `\mathcal{O}_τ^{\bar{r}} ∩ N^c`.
- `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.hausdorffMaintextTabular`: Theorem 3
  (`\label{thm:hausdorff_maintext_tabular}`).
- `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.pos_hausdorffNormalizingConst`: Corollary 2
  (`\label{cor:tabularhausdorff_m}`), `0 < m(\bar{r})` when `p^Θ > 0` on `\mathcal{O}_τ^{\bar{r}}`.
- `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.exists_isRegularCondProb_bellmanPosterior`:
  combined Hausdorff posterior theorem (`\label{rem:hausdorff_corr}`).

## Source correspondence

- `sections/theoretical_results.tex:68-78`: `hausdorffMaintextTabular`,
  `pos_hausdorffNormalizingConst`, `exists_isRegularCondProb_bellmanPosterior`.
- `sections/appendix.tex:229-313`: `modifiedMDP`, `modifiedMDP_proper_of_greedy_fiber`,
  `jacobianNormDet_pos_of_fiber`, `pos_hausdorffNormalizingConst`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Module Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_04845

section ModifiedMDPAndProperGreedy

namespace FiniteMDP

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)

/-- Auxiliary MDP `\widetilde{\mathcal{M}}` (`appendix.tex:249-251`) matching `M` on all
observed state-action pairs in `D` and transitioning directly to the goal state `sg` otherwise. -/
def modifiedMDP [DecidableEq S] [DecidableEq A] {sg : S} {n : ℕ}
    (D : M.UniqueDataset sg n) : FiniteMDP S A where
  admissible := M.admissible
  nonempty_admissible := M.nonempty_admissible
  trans s a :=
    if ∃ i : Fin n, (D.state i, D.action i) = (s, a) then M.trans s a else PMF.pure sg
  reward := M.reward
  reward_isProb := M.reward_isProb
  reward_integrable := M.reward_integrable
  init := M.init

lemma modifiedMDP_isSSP [DecidableEq S] [DecidableEq A] {sg : S} {ag : A}
    (hSSP : M.IsSSP sg ag) {n : ℕ} (D : M.UniqueDataset sg n) :
    (M.modifiedMDP D).IsSSP sg ag where
  admissible_goal := hSSP.admissible_goal
  trans_goal := by
    have hnot : ¬ ∃ i : Fin n, (D.state i, D.action i) = (sg, ag) := by
      rintro ⟨i, hi⟩
      exact D.ne_goal i (congrArg Prod.fst hi)
    change (if ∃ i : Fin n, (D.state i, D.action i) = (sg, ag) then M.trans sg ag
      else PMF.pure sg) = PMF.pure sg
    exact ite_eq_right hnot
  reward_goal := hSSP.reward_goal
  unique_goal s' hadm htrans hrew := by
    change (if ∃ i : Fin n, (D.state i, D.action i) = (s', ag) then M.trans s' ag
      else PMF.pure sg) = PMF.pure s' at htrans
    by_cases hmem : ∃ i : Fin n, (D.state i, D.action i) = (s', ag)
    · rw [ite_eq_left hmem] at htrans
      exact hSSP.unique_goal s' hadm htrans hrew
    · rw [ite_eq_right hmem] at htrans
      have h1 : (PMF.pure sg) s' = (PMF.pure s') s' := congrFun (congrArg (⇑) htrans) s'
      by_contra hs'
      simp [PMF.pure_apply, hs'] at h1

lemma modifiedMDP_trans_of_mem [DecidableEq S] [DecidableEq A] {sg : S} {n : ℕ}
    (D : M.UniqueDataset sg n) (i : Fin n) :
    (M.modifiedMDP D).trans (D.state i) (D.action i) = M.trans (D.state i) (D.action i) := by
  change (if ∃ j : Fin n, (D.state j, D.action j) = (D.state i, D.action i) then
    M.trans (D.state i) (D.action i) else PMF.pure sg) = _
  exact ite_eq_left ⟨i, rfl⟩

lemma modifiedMDP_trans_of_notMem [DecidableEq S] [DecidableEq A] {sg : S} {n : ℕ}
    (D : M.UniqueDataset sg n) {s : S} {a : A}
    (hnot : ¬ ∃ i : Fin n, (D.state i, D.action i) = (s, a)) :
    (M.modifiedMDP D).trans s a = PMF.pure sg := by
  change (if ∃ i : Fin n, (D.state i, D.action i) = (s, a) then M.trans s a
    else PMF.pure sg) = PMF.pure sg
  exact ite_eq_right hnot

private lemma exists_pow_goal_ge_half_public [MeasurableSpace S] [MeasurableSingletonClass S]
    {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) {μ : S → A} (hμ : M.IsProperDetPolicy sg μ) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧
      ∀ s : S, 1 / 2 ≤ ((M.stateKernel (detPolicy μ) ^ T₀) s {sg}).toReal := by
  classical
  have hTs : ∀ s : S, ∃ T : ℕ,
      1 / 2 ≤ ((M.stateKernel (detPolicy μ) ^ T) s {sg}).toReal := by
    intro s
    obtain ⟨T, hT⟩ := ((hμ.2 s).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists_forall_of_atTop
    exact ⟨T, hT T le_rfl⟩
  choose T_fn hT_fn using hTs
  let T₀ := max 1 (Finset.univ.sup T_fn)
  refine ⟨T₀, le_max_left _ _, fun s ↦ ?_⟩
  have hTs_le : T_fn s ≤ T₀ := (Finset.le_sup (Finset.mem_univ s)).trans (le_max_right _ _)
  have hadm : M.IsAdmissiblePolicy (detPolicy μ) :=
    (M.isAdmissiblePolicy_detPolicy_iff μ).2 hμ.1
  exact (hT_fn s).trans (ENNReal.toReal_mono (measure_ne_top _ _)
    (hSSP.stateKernel_pow_goal_le_of_le hadm hTs_le s))

private lemma one_sub_pow_goal_le_half_pow [MeasurableSpace S] [MeasurableSingletonClass S]
    {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) {μ : S → A} (hμ : M.IsProperDetPolicy sg μ) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (t : ℕ) (s : S),
      1 - ((M.stateKernel (detPolicy μ) ^ t) s {sg}).toReal ≤ (1 / 2 : ℝ) ^ (t / T₀) := by
  classical
  obtain ⟨T₀, hT₀_pos, hT₀⟩ := M.exists_pow_goal_ge_half_public hSSP hμ
  let κ := M.stateKernel (detPolicy μ)
  have hadm : M.IsAdmissiblePolicy (detPolicy μ) :=
    (M.isAdmissiblePolicy_detPolicy_iff μ).2 hμ.1
  have hpow_mul : ∀ (k : ℕ) (s : S),
      1 - ((κ ^ (k * T₀)) s {sg}).toReal ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro s
      simp only [zero_mul, pow_zero]
      exact sub_le_self 1 ENNReal.toReal_nonneg
    | succ k ih =>
      intro s
      have hcomp : ((κ ^ ((k + 1) * T₀)) s {sg}).toReal =
          ∑ s' : S, ((κ ^ (k * T₀)) s {s'}).toReal * ((κ ^ T₀) s' {sg}).toReal := by
        rw [add_mul, one_mul, Kernel.pow_add_apply_singleton, tsum_fintype,
          ENNReal.toReal_sum
            (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
        refine Finset.sum_congr rfl fun s' _ ↦ ENNReal.toReal_mul
      have htot : ∑ s' : S, ((κ ^ (k * T₀)) s {s'}).toReal = 1 := by
        rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_measure_singleton]
        simp [measure_univ]
      have hsg1 : ((κ ^ T₀) sg {sg}).toReal = 1 := by
        rw [hSSP.stateKernel_goal_pow_singleton hadm T₀, ENNReal.toReal_one]
      have hlow : 1 / 2 + (1 / 2 : ℝ) * ((κ ^ (k * T₀)) s {sg}).toReal ≤
          ((κ ^ ((k + 1) * T₀)) s {sg}).toReal := by
        rw [hcomp]
        calc 1 / 2 + (1 / 2 : ℝ) * ((κ ^ (k * T₀)) s {sg}).toReal
            = (1 / 2 : ℝ) * (∑ s' ∈ Finset.univ.erase sg, ((κ ^ (k * T₀)) s {s'}).toReal) +
                ((κ ^ (k * T₀)) s {sg}).toReal * 1 := by
              have hs := Finset.sum_erase_add (Finset.univ : Finset S)
                (fun s' ↦ ((κ ^ (k * T₀)) s {s'}).toReal) (Finset.mem_univ sg)
              rw [htot] at hs
              linarith
          _ ≤ (∑ s' ∈ Finset.univ.erase sg,
                  ((κ ^ (k * T₀)) s {s'}).toReal * ((κ ^ T₀) s' {sg}).toReal) +
                ((κ ^ (k * T₀)) s {sg}).toReal * ((κ ^ T₀) sg {sg}).toReal := by
              gcongr
              · rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun s' _ ↦ ?_
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left (hT₀ s') ENNReal.toReal_nonneg
              · rw [hsg1]
          _ = ∑ s' : S, ((κ ^ (k * T₀)) s {s'}).toReal * ((κ ^ T₀) s' {sg}).toReal :=
              Finset.sum_erase_add _ _ (Finset.mem_univ sg)
      have hstep : 1 - ((κ ^ ((k + 1) * T₀)) s {sg}).toReal ≤
          (1 / 2 : ℝ) * (1 - ((κ ^ (k * T₀)) s {sg}).toReal) := by linarith
      calc 1 - ((κ ^ ((k + 1) * T₀)) s {sg}).toReal
          ≤ (1 / 2 : ℝ) * (1 - ((κ ^ (k * T₀)) s {sg}).toReal) := hstep
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left (ih s) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ']
  refine ⟨T₀, hT₀_pos, fun t s ↦ ?_⟩
  have hle : ((κ ^ ((t / T₀) * T₀)) s {sg}).toReal ≤ ((κ ^ t) s {sg}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _)
      (hSSP.stateKernel_pow_goal_le_of_le hadm (Nat.div_mul_le_self t T₀) s)
  exact (by linarith : 1 - ((κ ^ t) s {sg}).toReal ≤
    1 - ((κ ^ ((t / T₀) * T₀)) s {sg}).toReal).trans (hpow_mul (t / T₀) s)

private lemma sum_range_half_div_le {T₀ : ℕ} (hT₀ : 1 ≤ T₀) (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 / 2 : ℝ) ^ (t / T₀) ≤ 2 * (T₀ : ℝ) := by
  have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j =
      2 - 2 * (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      ring
  have hblock : ∀ k : ℕ, ∑ t ∈ Finset.range (k * T₀), (1 / 2 : ℝ) ^ (t / T₀) =
      (T₀ : ℝ) * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [add_mul, one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      calc ∑ x ∈ Finset.range T₀, (1 / 2 : ℝ) ^ ((k * T₀ + x) / T₀)
          = ∑ _ ∈ Finset.range T₀, (1 / 2 : ℝ) ^ k := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hx_lt : x < T₀ := Finset.mem_range.1 hx
            have hdiv : (k * T₀ + x) / T₀ = k := by
              rw [add_comm, Nat.add_mul_div_right x k hT₀, Nat.div_eq_of_lt hx_lt, zero_add]
            rw [hdiv]
        _ = (T₀ : ℝ) * (1 / 2 : ℝ) ^ k := by simp
  have hle_mul : T ≤ (T / T₀ + 1) * T₀ := by
    have hlt := Nat.lt_div_mul_add (a := T) hT₀
    nlinarith
  calc ∑ t ∈ Finset.range T, (1 / 2 : ℝ) ^ (t / T₀)
      ≤ ∑ t ∈ Finset.range ((T / T₀ + 1) * T₀), (1 / 2 : ℝ) ^ (t / T₀) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle_mul)
          (fun _ _ _ ↦ by positivity)
    _ = (T₀ : ℝ) * (2 - 2 * (1 / 2 : ℝ) ^ (T / T₀ + 1)) := by
        rw [hblock, hgeom]
    _ ≤ 2 * (T₀ : ℝ) := by
        have hp : 0 ≤ (1 / 2 : ℝ) ^ (T / T₀ + 1) := by positivity
        nlinarith [show (0 : ℝ) ≤ (T₀ : ℝ) from Nat.cast_nonneg T₀]

private lemma iterate_detPolicyBellmanVOp_succ_sub (μ : S → A) (W : S → ℝ)
    [MeasurableSpace S] [MeasurableSingletonClass S] (t : ℕ) (s : S) :
    (M.detPolicyBellmanVOp 1 μ)^[t + 1] W s - (M.detPolicyBellmanVOp 1 μ)^[t] W s =
      ∑ s' : S, ((M.stateKernel (detPolicy μ) ^ t) s {s'}).toReal *
        (M.detPolicyBellmanVOp 1 μ W s' - W s') := by
  induction t generalizing s with
  | zero =>
    rw [Function.iterate_one, Function.iterate_zero_apply]
    exact (M.sum_stateKernel_pow_zero (detPolicy μ) s
      (fun s' ↦ M.detPolicyBellmanVOp 1 μ W s' - W s')).symm
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    nth_rw 2 [Function.iterate_succ_apply']
    have hlin : M.detPolicyBellmanVOp 1 μ ((M.detPolicyBellmanVOp 1 μ)^[t + 1] W) s -
        M.detPolicyBellmanVOp 1 μ ((M.detPolicyBellmanVOp 1 μ)^[t] W) s =
        ∑ s' : S, (M.trans s (μ s) s').toReal *
          ((M.detPolicyBellmanVOp 1 μ)^[t + 1] W s' - (M.detPolicyBellmanVOp 1 μ)^[t] W s') := by
      simp only [detPolicyBellmanVOp_apply, bellmanQVal_def, one_mul]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [hlin]
    calc ∑ s' : S, (M.trans s (μ s) s').toReal *
          ((M.detPolicyBellmanVOp 1 μ)^[t + 1] W s' - (M.detPolicyBellmanVOp 1 μ)^[t] W s')
        = ∑ s' : S, (M.trans s (μ s) s').toReal *
            ∑ s'' : S, ((M.stateKernel (detPolicy μ) ^ t) s' {s''}).toReal *
              (M.detPolicyBellmanVOp 1 μ W s'' - W s'') := by
          refine Finset.sum_congr rfl fun s' _ ↦ congrArg _ (ih s')
      _ = ∑ s' : S, ∑ s'' : S, (M.trans s (μ s) s').toReal *
            ((M.stateKernel (detPolicy μ) ^ t) s' {s''}).toReal *
              (M.detPolicyBellmanVOp 1 μ W s'' - W s'') := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s'' _ ↦ by ring
      _ = ∑ s'' : S, (∑ s' : S, (M.trans s (μ s) s').toReal *
            ((M.stateKernel (detPolicy μ) ^ t) s' {s''}).toReal) *
              (M.detPolicyBellmanVOp 1 μ W s'' - W s'') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s'' _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ s'' : S, ((M.stateKernel (detPolicy μ) ^ (t + 1)) s {s''}).toReal *
            (M.detPolicyBellmanVOp 1 μ W s'' - W s'') := by
          refine Finset.sum_congr rfl fun s'' _ ↦ ?_
          rw [stateKernel_pow_succ_apply, statePMF_detPolicy]

namespace TabularQ

variable {M}

/-- Properness on `\widetilde{\mathcal{M}}` (`sections/appendix.tex:277-293`): for any
`θ ∈ \mathcal{O}_τ^{\bar{r}}`, every greedy deterministic policy `μ` with respect to `Q_θ` is
proper in `M.modifiedMDP D`. -/
theorem modifiedMDP_proper_of_greedy_fiber [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S] {sg : S} {ag : A} {dΘ n : ℕ}
    (hSSP : M.IsSSP sg ag) (hAss2 : M.HasAssumption2 sg) (T : M.TabularQ sg ag dΘ)
    (D : M.UniqueDataset sg n) {θ : EuclideanSpace ℝ (Fin dΘ)}
    (hθ : θ ∈ bellmanFiber (M.constraintMap D T.qVal) (M.datasetMeanReward D))
    {μ : S → A} (hμ : ∀ s : S, μ s ∈ finsetArgmax (M.admissible s) (T.qVal θ s)) :
    (M.modifiedMDP D).IsProperDetPolicy sg μ := by
  classical
  let Mt := M.modifiedMDP D
  have hSSP_t : Mt.IsSSP sg ag := M.modifiedMDP_isSSP hSSP D
  have hμ_adm : Mt.IsAdmissibleDetPolicy μ := fun s ↦ (hμ s).1
  by_contra hnprop
  have hnprop' : ¬ Mt.IsProperPolicy sg (detPolicy μ) := by
    rwa [Mt.isProperPolicy_detPolicy_iff]
  obtain ⟨sr, _, hC_closed, hsg_notMem, _, hC_stay⟩ :=
    Mt.exists_closed_recurrent_class_ne_goal_of_improper hSSP_t
      ((Mt.isAdmissiblePolicy_detPolicy_iff μ).2 hμ_adm) hnprop'
  let C : Set S := (Mt.stateKernel (detPolicy μ)).communicatingClass sr
  have hC_meas : MeasurableSet C :=
    (Mt.stateKernel (detPolicy μ)).measurableSet_communicatingClass sr
  have hC_obs : ∀ s ∈ C, ∃ i : Fin n, D.state i = s ∧ D.action i = μ s := by
    intro s hsC
    by_contra hnot
    have hnot' : ¬ ∃ i : Fin n, (D.state i, D.action i) = (s, μ s) := by
      rintro ⟨i, hi⟩
      exact hnot ⟨i, congrArg Prod.fst hi, congrArg Prod.snd hi⟩
    have hsg1 : (Mt.stateKernel (detPolicy μ) ^ 1) s {sg} = 1 := by
      rw [pow_one, Mt.stateKernel_detPolicy_apply_singleton,
        M.modifiedMDP_trans_of_notMem D hnot', PMF.pure_apply, ite_eq_left rfl]
    have hC1 : (Mt.stateKernel (detPolicy μ) ^ 1) s C = 1 := hC_stay 1 s hsC
    have hdisj : Disjoint C {sg} := Set.disjoint_singleton_right.2 hsg_notMem
    have hle : (Mt.stateKernel (detPolicy μ) ^ 1) s C +
        (Mt.stateKernel (detPolicy μ) ^ 1) s {sg} ≤ 1 := by
      rw [← measure_union hdisj (measurableSet_singleton sg)]
      exact prob_le_one
    rw [hC1, hsg1] at hle
    norm_num at hle
  have htrans_eq : ∀ s ∈ C, M.trans s (μ s) = Mt.trans s (μ s) := by
    intro s hsC
    obtain ⟨i, hi1, hi2⟩ := hC_obs s hsC
    rw [← hi1] at hi2 ⊢
    rw [← hi2, M.modifiedMDP_trans_of_mem D i]
  have hC_out : ∀ s ∈ C, ∀ s' ∉ C, (M.trans s (μ s) s').toReal = 0 := by
    intro s hsC s' hs'C
    have hle : Mt.stateKernel (detPolicy μ) s {s'} ≤ (Mt.stateKernel (detPolicy μ) ^ 1) s Cᶜ := by
      rw [pow_one]
      exact measure_mono (Set.singleton_subset_iff.2 hs'C)
    have hcompl : (Mt.stateKernel (detPolicy μ) ^ 1) s Cᶜ = 0 := by
      have h1 := hC_stay 1 s hsC
      have htot := measure_add_measure_compl (μ := (Mt.stateKernel (detPolicy μ) ^ 1) s) hC_meas
      rw [measure_univ, h1, add_comm] at htot
      exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 (htot.trans (zero_add 1).symm)
    have h0 : Mt.trans s (μ s) s' = 0 := by
      have hlt := le_zero_iff.1 (hle.trans_eq hcompl)
      rwa [Mt.stateKernel_detPolicy_apply_singleton] at hlt
    rw [htrans_eq s hsC, h0, ENNReal.toReal_zero]
  have hboe_C : ∀ s ∈ C, T.qVal θ s (μ s) = M.meanReward s (μ s) +
      ∑ s' : S, (M.trans s (μ s) s').toReal * T.qVal θ s' (μ s') := by
    intro s hsC
    obtain ⟨i, hi1, hi2⟩ := hC_obs s hsC
    have hi_eq : (M.constraintMap D T.qVal θ) i = (M.datasetMeanReward D) i :=
      congrFun (congrArg WithLp.ofLp hθ) i
    rw [M.constraintMap_apply, M.bellmanResidual_def, hi1, hi2] at hi_eq
    have hr : (M.datasetMeanReward D) i = M.meanReward s (μ s) := by
      change M.meanReward (D.state i) (D.action i) = M.meanReward s (μ s)
      rw [hi1, hi2]
    rw [hr] at hi_eq
    have hsum : (∑ s' : S, (M.trans s (μ s) s').toReal *
          finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ s')) =
        ∑ s' : S, (M.trans s (μ s) s').toReal * T.qVal θ s' (μ s') := by
      refine Finset.sum_congr rfl fun s' _ ↦ congrArg _ ?_
      exact ((mem_finsetArgmax_iff_eq_finsetMax (M.nonempty_admissible s')).1 (hμ s')).2.symm
    linarith
  obtain ⟨μ₀, hμ₀⟩ := hAss2.1
  let μ' : S → A := fun s ↦ if s ∈ C then μ s else μ₀ s
  have hμ'_adm : M.IsAdmissibleDetPolicy μ' := fun s ↦ by
    by_cases hs : s ∈ C
    · rw [show μ' s = μ s from ite_eq_left hs]; exact (hμ s).1
    · rw [show μ' s = μ₀ s from ite_eq_right hs]; exact hμ₀.1 s
  have hμ'_closed : ∀ t : ℕ, ∀ s ∈ C,
      ((M.stateKernel (detPolicy μ') ^ t) s) Cᶜ = 0 := by
    intro t
    induction t with
    | zero =>
      intro s hsC
      rw [pow_zero]
      change (Measure.dirac s) Cᶜ = 0
      rw [Measure.dirac_apply' _ hC_meas.compl]
      have hnot : s ∉ Cᶜ := fun h ↦ h hsC
      rw [Set.indicator_of_notMem hnot]
    | succ t ih =>
      intro s hsC
      have hsub : Cᶜ ⊆ ⋃ s' : {x : S // x ∉ C}, ({s'.1} : Set S) :=
        fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, rfl⟩
      refine measure_mono_null hsub (measure_iUnion_null fun ⟨s', hs'⟩ ↦ ?_)
      have h0 : ((M.stateKernel (detPolicy μ') ^ (t + 1)) s {s'}).toReal = 0 := by
        rw [stateKernel_pow_succ_apply, statePMF_detPolicy,
          show μ' s = μ s from ite_eq_left hsC]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hz : z ∈ C
        · have hle : (M.stateKernel (detPolicy μ') ^ t) z {s'} ≤
              (M.stateKernel (detPolicy μ') ^ t) z Cᶜ :=
            measure_mono (Set.singleton_subset_iff.2 hs')
          rw [le_zero_iff.1 (hle.trans_eq (ih z hz)), ENNReal.toReal_zero, mul_zero]
        · rw [hC_out s hsC z hz, zero_mul]
      exact (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (measure_ne_top _ _)
  have hμ'_improper : M.IsImproperDetPolicy sg μ' := by
    refine ⟨hμ'_adm, fun hprop ↦ ?_⟩
    have hsrC : sr ∈ C :=
      (Kernel.mem_communicatingClass_iff sr sr).2 (Kernel.Communicates.refl sr)
    have hzero : ∀ t : ℕ, ((M.stateKernel (detPolicy μ') ^ t) sr {sg}).toReal = 0 := fun t ↦ by
      have hle : (M.stateKernel (detPolicy μ') ^ t) sr {sg} ≤
          (M.stateKernel (detPolicy μ') ^ t) sr Cᶜ :=
        measure_mono (Set.singleton_subset_iff.2 hsg_notMem)
      rw [le_zero_iff.1 (hle.trans_eq (hμ'_closed t sr hsrC)), ENNReal.toReal_zero]
    have hlim : Tendsto (fun t ↦ ((M.stateKernel (detPolicy μ') ^ t) sr {sg}).toReal)
        atTop (𝓝 0) := by
      simp_rw [hzero]; exact tendsto_const_nhds
    exact zero_ne_one (tendsto_nhds_unique hlim (hprop.2 sr))
  obtain ⟨s₀, hs₀⟩ := hAss2.2 μ' hμ'_improper
  have hdom : ∀ (t : ℕ) (x y : S), y ∉ C →
      ((M.stateKernel (detPolicy μ') ^ t) x {y}).toReal ≤
        ((M.stateKernel (detPolicy μ₀) ^ t) x {y}).toReal := by
    intro t
    induction t with
    | zero =>
      intro x y _
      rw [pow_zero]
      rfl
    | succ t ih =>
      intro x y hyC
      rw [stateKernel_pow_succ_apply, stateKernel_pow_succ_apply,
        statePMF_detPolicy, statePMF_detPolicy]
      by_cases hxC : x ∈ C
      · have hzero : (∑ z : S, (M.trans x (μ' x) z).toReal *
            ((M.stateKernel (detPolicy μ') ^ t) z {y}).toReal) = 0 := by
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hzC : z ∈ C
          · have hle : (M.stateKernel (detPolicy μ') ^ t) z {y} ≤
                (M.stateKernel (detPolicy μ') ^ t) z Cᶜ :=
              measure_mono (Set.singleton_subset_iff.2 hyC)
            rw [le_zero_iff.1 (hle.trans_eq (hμ'_closed t z hzC)), ENNReal.toReal_zero, mul_zero]
          · rw [show μ' x = μ x from ite_eq_left hxC, hC_out x hxC z hzC, zero_mul]
        rw [hzero]
        exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      · rw [show μ' x = μ₀ x from ite_eq_right hxC]
        refine Finset.sum_le_sum fun z _ ↦ ?_
        by_cases hzC : z ∈ C
        · have hle : (M.stateKernel (detPolicy μ') ^ t) z {y} ≤
              (M.stateKernel (detPolicy μ') ^ t) z Cᶜ :=
            measure_mono (Set.singleton_subset_iff.2 hyC)
          rw [le_zero_iff.1 (hle.trans_eq (hμ'_closed t z hzC)), ENNReal.toReal_zero, mul_zero]
          exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        · exact mul_le_mul_of_nonneg_left (ih z y hyC) ENNReal.toReal_nonneg
  let W : S → ℝ := fun s ↦ if s ∈ C then T.qVal θ s (μ s) else 0
  have hW_goal : W sg = 0 := ite_eq_right hsg_notMem
  have hW_C : ∀ s ∈ C, M.detPolicyBellmanVOp 1 μ' W s = W s := by
    intro s hsC
    rw [detPolicyBellmanVOp_apply, bellmanQVal_def, one_mul,
      show μ' s = μ s from ite_eq_left hsC, show W s = T.qVal θ s (μ s) from ite_eq_left hsC]
    have hsum_C : (∑ s' : S, (M.trans s (μ s) s').toReal * W s') =
        ∑ s' : S, (M.trans s (μ s) s').toReal * T.qVal θ s' (μ s') := by
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      by_cases hs'C : s' ∈ C
      · rw [show W s' = T.qVal θ s' (μ s') from ite_eq_left hs'C]
      · rw [hC_out s hsC s' hs'C, zero_mul, zero_mul]
    rw [hsum_C, ← hboe_C s hsC]
  have hW_sg : M.detPolicyBellmanVOp 1 μ' W sg = W sg := by
    have hμ'g : μ' sg = ag := by
      have hm := hμ'_adm sg
      rw [hSSP.admissible_goal, Finset.mem_singleton] at hm
      exact hm
    rw [detPolicyBellmanVOp_apply, hμ'g, hSSP.bellmanQVal_goal hW_goal, hW_goal]
  let M₀ : ℝ := Finset.univ.sup' ⟨sg, Finset.mem_univ sg⟩
    (fun s ↦ |M.detPolicyBellmanVOp 1 μ' W s - W s|)
  let Bw : ℝ := Finset.univ.sup' ⟨sg, Finset.mem_univ sg⟩ (fun s ↦ |W s|)
  have hM₀_le : ∀ s : S, |M.detPolicyBellmanVOp 1 μ' W s - W s| ≤ M₀ :=
    fun s ↦ Finset.le_sup' (fun s ↦ |M.detPolicyBellmanVOp 1 μ' W s - W s|) (Finset.mem_univ s)
  have hBw_le : ∀ s : S, |W s| ≤ Bw :=
    fun s ↦ Finset.le_sup' (fun s ↦ |W s|) (Finset.mem_univ s)
  have hM₀_nonneg : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀_le sg)
  obtain ⟨T₁, hT₁_pos, hdecay⟩ := M.one_sub_pow_goal_le_half_pow hSSP hμ₀
  have hstep_bound : ∀ t : ℕ,
      |(M.detPolicyBellmanVOp 1 μ')^[t + 1] W s₀ - (M.detPolicyBellmanVOp 1 μ')^[t] W s₀| ≤
        M₀ * (1 / 2 : ℝ) ^ (t / T₁) := by
    intro t
    rw [M.iterate_detPolicyBellmanVOp_succ_sub μ' W t s₀]
    have hC_sub : (∑ s' : S, ((M.stateKernel (detPolicy μ') ^ t) s₀ {s'}).toReal *
          (M.detPolicyBellmanVOp 1 μ' W s' - W s')) =
        ∑ s' ∈ Finset.univ.filter (fun s' ↦ s' ∉ C ∧ s' ≠ sg),
          ((M.stateKernel (detPolicy μ') ^ t) s₀ {s'}).toReal *
            (M.detPolicyBellmanVOp 1 μ' W s' - W s') := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S)
        (fun s' ↦ s' ∉ C ∧ s' ≠ sg)]
      have h0 : ∑ s' ∈ Finset.univ.filter (fun s' ↦ ¬ (s' ∉ C ∧ s' ≠ sg)),
          ((M.stateKernel (detPolicy μ') ^ t) s₀ {s'}).toReal *
            (M.detPolicyBellmanVOp 1 μ' W s' - W s') = 0 := by
        refine Finset.sum_eq_zero fun s' hs' ↦ ?_
        have hmem := (Finset.mem_filter.1 hs').2
        rw [not_and_or, not_not, not_not] at hmem
        rcases hmem with hs'C | hs'g
        · rw [hW_C s' hs'C, sub_self, mul_zero]
        · subst hs'g; rw [hW_sg, sub_self, mul_zero]
      rw [h0, add_zero]
    rw [hC_sub]
    calc |∑ s' ∈ Finset.univ.filter (fun s' ↦ s' ∉ C ∧ s' ≠ sg),
          ((M.stateKernel (detPolicy μ') ^ t) s₀ {s'}).toReal *
            (M.detPolicyBellmanVOp 1 μ' W s' - W s')|
        ≤ ∑ s' ∈ Finset.univ.filter (fun s' ↦ s' ∉ C ∧ s' ≠ sg),
            |((M.stateKernel (detPolicy μ') ^ t) s₀ {s'}).toReal *
              (M.detPolicyBellmanVOp 1 μ' W s' - W s')| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s' ∈ Finset.univ.filter (fun s' ↦ s' ∉ C ∧ s' ≠ sg),
            ((M.stateKernel (detPolicy μ₀) ^ t) s₀ {s'}).toReal * M₀ := by
          refine Finset.sum_le_sum fun s' hs' ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          have hs'_nC : s' ∉ C := (Finset.mem_filter.1 hs').2.1
          exact mul_le_mul (hdom t s₀ s' hs'_nC) (hM₀_le s') (abs_nonneg _) ENNReal.toReal_nonneg
      _ ≤ (∑ s' ∈ Finset.univ.erase sg, ((M.stateKernel (detPolicy μ₀) ^ t) s₀ {s'}).toReal) *
            M₀ := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
            (fun s' hs' ↦ Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hs').2.2, Finset.mem_univ s'⟩)
            (fun _ _ _ ↦ ENNReal.toReal_nonneg)) hM₀_nonneg
      _ = M₀ * (1 - ((M.stateKernel (detPolicy μ₀) ^ t) s₀ {sg}).toReal) := by
          have htot : ∑ x : S, ((M.stateKernel (detPolicy μ₀) ^ t) s₀ {x}).toReal = 1 := by
            rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_measure_singleton]
            simp [measure_univ]
          have hs := Finset.sum_erase_add (Finset.univ : Finset S)
            (fun x ↦ ((M.stateKernel (detPolicy μ₀) ^ t) s₀ {x}).toReal) (Finset.mem_univ sg)
          rw [htot] at hs
          have hsub : ∑ x ∈ Finset.univ.erase sg,
              ((M.stateKernel (detPolicy μ₀) ^ t) s₀ {x}).toReal =
              1 - ((M.stateKernel (detPolicy μ₀) ^ t) s₀ {sg}).toReal := by linarith
          rw [hsub, mul_comm]
      _ ≤ M₀ * (1 / 2 : ℝ) ^ (t / T₁) := mul_le_mul_of_nonneg_left (hdecay t s₀) hM₀_nonneg
  have hiter_bound : ∀ T : ℕ,
      |(M.detPolicyBellmanVOp 1 μ')^[T] W s₀ - W s₀| ≤ 2 * (T₁ : ℝ) * M₀ := by
    intro T
    have htele : (M.detPolicyBellmanVOp 1 μ')^[T] W s₀ - W s₀ =
        ∑ t ∈ Finset.range T, ((M.detPolicyBellmanVOp 1 μ')^[t + 1] W s₀ -
          (M.detPolicyBellmanVOp 1 μ')^[t] W s₀) := by
      simpa using (Finset.sum_range_sub (fun t ↦ (M.detPolicyBellmanVOp 1 μ')^[t] W s₀) T).symm
    rw [htele]
    calc |∑ t ∈ Finset.range T, ((M.detPolicyBellmanVOp 1 μ')^[t + 1] W s₀ -
            (M.detPolicyBellmanVOp 1 μ')^[t] W s₀)|
        ≤ ∑ t ∈ Finset.range T, |(M.detPolicyBellmanVOp 1 μ')^[t + 1] W s₀ -
            (M.detPolicyBellmanVOp 1 μ')^[t] W s₀| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range T, M₀ * (1 / 2 : ℝ) ^ (t / T₁) :=
          Finset.sum_le_sum fun t _ ↦ hstep_bound t
      _ = M₀ * ∑ t ∈ Finset.range T, (1 / 2 : ℝ) ^ (t / T₁) := (Finset.mul_sum _ _ _).symm
      _ ≤ M₀ * (2 * (T₁ : ℝ)) := mul_le_mul_of_nonneg_left (sum_range_half_div_le hT₁_pos T)
          hM₀_nonneg
      _ = 2 * (T₁ : ℝ) * M₀ := by ring
  let L₀ : ℝ := -(Bw + 2 * (T₁ : ℝ) * M₀ + Bw)
  have hret_low : ∀ T : ℕ, L₀ ≤ M.finiteHorizonDetReturn μ' T s₀ := by
    intro T
    have hpol : (M.detPolicyBellmanVOp 1 μ')^[T] W s₀ =
        (M.policyBellmanVOp 1 (detPolicy μ'))^[T] W s₀ := by
      rw [show M.detPolicyBellmanVOp 1 μ' = M.policyBellmanVOp 1 (detPolicy μ') from
        funext fun V ↦ (M.policyBellmanVOp_detPolicy 1 μ' V).symm]
    have heq := M.iterate_policyBellmanVOp_eq 1 (detPolicy μ') W T s₀
    rw [one_pow, one_mul, ← hpol] at heq
    have htail : |∑ s' : S, ((M.stateKernel (detPolicy μ') ^ T) s₀ {s'}).toReal * W s'| ≤ Bw := by
      have htot : ∑ x : S, ((M.stateKernel (detPolicy μ') ^ T) s₀ {x}).toReal = 1 := by
        rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_measure_singleton]
        simp [measure_univ]
      calc |∑ s' : S, ((M.stateKernel (detPolicy μ') ^ T) s₀ {s'}).toReal * W s'|
          ≤ ∑ s' : S, |((M.stateKernel (detPolicy μ') ^ T) s₀ {s'}).toReal * W s'| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s' : S, ((M.stateKernel (detPolicy μ') ^ T) s₀ {s'}).toReal * Bw := by
            refine Finset.sum_le_sum fun s' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hBw_le s') ENNReal.toReal_nonneg
        _ = Bw := by rw [← Finset.sum_mul, htot, one_mul]
    have h1 := (abs_le.1 (hiter_bound T)).1
    have h2 := (abs_le.1 (hBw_le s₀)).1
    have h3 := (abs_le.1 htail).2
    change -(Bw + 2 * (T₁ : ℝ) * M₀ + Bw) ≤ M.finiteHorizonReturn 1 (detPolicy μ') T s₀
    linarith
  have hev : ∀ᶠ T : ℕ in atTop, (M.finiteHorizonDetReturn μ' T s₀ : EReal) < (L₀ : EReal) :=
    hs₀.eventually (Iio_mem_nhds (EReal.bot_lt_coe L₀))
  obtain ⟨T, hT⟩ := hev.exists
  exact absurd (EReal.coe_lt_coe_iff.1 hT) (not_lt.2 (hret_low T))

end TabularQ

end FiniteMDP

end ModifiedMDPAndProperGreedy

section Lemma7Theorem3Corollary2

namespace FiniteMDP

namespace TabularQ

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] {M : FiniteMDP S A}
variable {sg : S} {ag : A} {dΘ : ℕ} (T : M.TabularQ sg ag dΘ)

private lemma surj_linearConstraintCLM_of_proper [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S] {n : ℕ} (hSSP : M.IsSSP sg ag)
    (D : M.UniqueDataset sg n) {μ : S → A} (hμ : (M.modifiedMDP D).IsProperDetPolicy sg μ) :
    Function.Surjective (T.linearConstraintCLM D μ) := by
  let Mt := M.modifiedMDP D
  have hSSP_t : Mt.IsSSP sg ag := M.modifiedMDP_isSSP hSSP D
  let L_ext : EuclideanSpace ℝ (Fin dΘ) →ₗ[ℝ] EuclideanSpace ℝ (Fin dΘ) :=
    { toFun := fun α ↦ WithLp.toLp 2 fun k ↦
        let p := (T.invIdx hSSP k).1.1
        α k - ∑ s' ∈ Finset.univ.erase sg, (Mt.trans p.1 p.2 s').toReal * T.qVal α s' (μ s')
      map_add' := fun α β ↦ by
        ext k
        simp only [PiLp.add_apply, ← T.qCLM_apply, map_add, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c α ↦ by
        ext k
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← T.qCLM_apply, map_smul,
          smul_eq_mul]
        have hmul : (∑ s' ∈ Finset.univ.erase sg,
            (Mt.trans (T.invIdx hSSP k).1.1.1 (T.invIdx hSSP k).1.1.2 s').toReal *
              (c * T.qCLM s' (μ s') α)) =
            c * ∑ s' ∈ Finset.univ.erase sg,
              (Mt.trans (T.invIdx hSSP k).1.1.1 (T.invIdx hSSP k).1.1.2 s').toReal *
                T.qCLM s' (μ s') α := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hmul, ← mul_sub] }
  have hinj : Function.Injective L_ext := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    let Q : S → A → ℝ := fun s a ↦ T.qVal α s a
    have hQ : ∀ s : S, s ≠ sg → ∀ a ∈ Mt.admissible s,
        Q s a = ∑ s' ∈ Finset.univ.erase sg, (Mt.trans s a s').toReal * Q s' (μ s') := by
      intro s hs a ha
      let k := T.idx hs ha
      have hk0 := congrFun (congrArg WithLp.ofLp hα) k
      have hk_p : (T.invIdx hSSP k).1.1 = (s, a) := congrArg Subtype.val (T.invIdx_idx hSSP hs ha)
      have hQa : Q s a = α k := T.qVal_of_ne α hs ha
      change α k - ∑ s' ∈ Finset.univ.erase sg,
          (Mt.trans (T.invIdx hSSP k).1.1.1 (T.invIdx hSSP k).1.1.2 s').toReal * Q s' (μ s') = 0
        at hk0
      rw [hk_p] at hk0
      linarith
    have hQ0 := Mt.unique_zero_of_proper_bellman hSSP_t hμ Q hQ
    ext k
    have h0 := hQ0 (T.invIdx hSSP k).1.1.1 (T.invIdx hSSP k).2 (T.invIdx hSSP k).1.1.2
      (T.invIdx hSSP k).1.2
    change T.qVal α (T.invIdx hSSP k).1.1.1 (T.invIdx hSSP k).1.1.2 = 0 at h0
    rw [T.qVal_of_ne α (T.invIdx hSSP k).2 (T.invIdx hSSP k).1.2, T.idx_invIdx hSSP k] at h0
    exact h0
  have hsurj : Function.Surjective L_ext := LinearMap.injective_iff_surjective.1 hinj
  intro y
  let idxMap : Fin n → Fin dΘ := fun i ↦ T.idx (D.ne_goal i) (D.admissible i)
  have hidx_inj : Function.Injective idxMap := fun i₁ i₂ heq ↦ by
    have ⟨hs, ha⟩ := T.idx_injective (D.ne_goal i₁) (D.ne_goal i₂)
      (D.admissible i₁) (D.admissible i₂) heq
    exact D.pairwise_ne (Prod.ext hs ha)
  let y_ext : EuclideanSpace ℝ (Fin dΘ) :=
    WithLp.toLp 2 fun k ↦ if h : ∃ i : Fin n, idxMap i = k then y h.choose else 0
  obtain ⟨α, hα⟩ := hsurj y_ext
  refine ⟨α, ?_⟩
  ext i
  have hki := congrFun (congrArg WithLp.ofLp hα) (idxMap i)
  have hval : y_ext (idxMap i) = y i := by
    change (if h : ∃ j : Fin n, idxMap j = idxMap i then y h.choose else 0) = y i
    have hex : ∃ j : Fin n, idxMap j = idxMap i := ⟨i, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact congrArg (fun j ↦ y.ofLp j) (hidx_inj hex.choose_spec)
  rw [hval] at hki
  have hp_eq : (T.invIdx hSSP (idxMap i)).1.1 = (D.state i, D.action i) :=
    congrArg Subtype.val (T.invIdx_idx hSSP (D.ne_goal i) (D.admissible i))
  rw [T.linearConstraintCLM_apply, T.qVal_of_ne α (D.ne_goal i) (D.admissible i), ← hki]
  change α (idxMap i) - ∑ s' : S,
      (M.trans (D.state i) (D.action i) s').toReal * T.qVal α s' (μ s') =
    α (idxMap i) - ∑ s' ∈ Finset.univ.erase sg,
      (Mt.trans (T.invIdx hSSP (idxMap i)).1.1.1 (T.invIdx hSSP (idxMap i)).1.1.2 s').toReal *
        T.qVal α s' (μ s')
  rw [hp_eq, M.modifiedMDP_trans_of_mem D i,
    ← Finset.sum_erase_add (Finset.univ : Finset S)
      (fun s' ↦ (M.trans (D.state i) (D.action i) s').toReal * T.qVal α s' (μ s'))
      (Finset.mem_univ sg),
    T.qVal_goal, mul_zero, add_zero]

/-- **Lemma 6 (`\label{lem:cor:hausdorff}`)**: under Assumptions 1 and 2, for a tabular model `Q_θ`,
every differentiable point `θ ∈ \mathcal{O}_τ^{\bar{r}}` satisfies `JG_τ(θ) > 0`. -/
theorem jacobianNormDet_pos_of_fiber [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S] {sg : S} {ag : A} {dΘ n : ℕ}
    (hSSP : M.IsSSP sg ag) (hAss2 : M.HasAssumption2 sg) (T : M.TabularQ sg ag dΘ)
    (D : M.UniqueDataset sg n) {θ : EuclideanSpace ℝ (Fin dΘ)}
    (hθ : θ ∈ bellmanFiber (M.constraintMap D T.qVal) (M.datasetMeanReward D))
    (hdiff : DifferentiableAt ℝ (M.constraintMap D T.qVal) θ) :
    0 < jacobianNormDet (M.constraintMap D T.qVal) θ := by
  have hex : ∀ s : S, ∃ a : A, a ∈ finsetArgmax (M.admissible s) (T.qVal θ s) :=
    fun s ↦ finsetArgmax_nonempty (M.nonempty_admissible s) (T.qVal θ s)
  choose μ hμ using hex
  have hμ_prop : (M.modifiedMDP D).IsProperDetPolicy sg μ :=
    T.modifiedMDP_proper_of_greedy_fiber hSSP hAss2 D hθ hμ
  rw [jacobianNormDet_pos_iff, T.fderiv_constraintMap_apply D hdiff hμ]
  exact T.surj_linearConstraintCLM_of_proper hSSP D hμ_prop

/-- **Theorem 3 (`\label{thm:hausdorff_maintext_tabular}`)**: for a tabular parametrisation `Q_θ`,
(1) under Assumption 1, `G_τ` is `2√n`-Lipschitz and differentiable Lebesgue-almost everywhere;
(2) under Assumptions 1 and 2, `0 < JG_τ(θ)` at every differentiable point
`θ ∈ \mathcal{O}_τ^{\bar{r}}`. -/
theorem hausdorffMaintextTabular [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S] {sg : S} {ag : A} {dΘ n : ℕ}
    (hSSP : M.IsSSP sg ag) (hAss2 : M.HasAssumption2 sg) (T : M.TabularQ sg ag dΘ)
    (D : M.UniqueDataset sg n) :
    LipschitzWith (⟨2 * √n, by positivity⟩ : ℝ≥0) (M.constraintMap D T.qVal) ∧
      (∀ᵐ θ ∂(volume : Measure (EuclideanSpace ℝ (Fin dΘ))),
        DifferentiableAt ℝ (M.constraintMap D T.qVal) θ) ∧
      (∀ θ ∈ bellmanFiber (M.constraintMap D T.qVal) (M.datasetMeanReward D),
        DifferentiableAt ℝ (M.constraintMap D T.qVal) θ →
          0 < jacobianNormDet (M.constraintMap D T.qVal) θ) :=
  ⟨FiniteMDP.TabularQ.lipschitzWith_constraintMap M T D,
    (FiniteMDP.TabularQ.lipschitzWith_constraintMap M T D).ae_differentiableAt (μ := volume),
    fun _ hθ hd ↦ T.jacobianNormDet_pos_of_fiber hSSP hAss2 D hθ hd⟩

/-- **Corollary 2 (`\label{cor:tabularhausdorff_m}`)**: under Assumptions 1 and 2 with a tabular
model `Q_θ`, if `θ₀ ∈ \mathcal{O}_τ^{\bar{r}}` is a differentiable point of `G_τ` and the prior
density `p^Θ` is positive everywhere on `\mathcal{O}_τ^{\bar{r}}`, then `0 < m(\bar{r})`. -/
theorem pos_hausdorffNormalizingConst [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S] {sg : S} {ag : A} {dΘ n : ℕ}
    (hSSP : M.IsSSP sg ag) (hAss2 : M.HasAssumption2 sg) (T : M.TabularQ sg ag dΘ)
    (D : M.UniqueDataset sg n) {pPrior : EuclideanSpace ℝ (Fin dΘ) → ℝ≥0∞}
    (hpMeas : Measurable pPrior) {θ₀ : EuclideanSpace ℝ (Fin dΘ)}
    (hθ₀_fib : θ₀ ∈ bellmanFiber (M.constraintMap D T.qVal) (M.datasetMeanReward D))
    (hθ₀_diff : DifferentiableAt ℝ (M.constraintMap D T.qVal) θ₀)
    (hp_pos : ∀ θ ∈ bellmanFiber (M.constraintMap D T.qVal) (M.datasetMeanReward D),
      pPrior θ ≠ 0) :
    0 < hausdorffNormalizingConst pPrior (M.constraintMap D T.qVal) (M.datasetMeanReward D) := by
  let G := M.constraintMap D T.qVal
  let rBar := M.datasetMeanReward D
  have hex : ∀ s : S, ∃ a : A, a ∈ finsetArgmax (M.admissible s) (T.qVal θ₀ s) :=
    fun s ↦ finsetArgmax_nonempty (M.nonempty_admissible s) (T.qVal θ₀ s)
  choose μ hμ using hex
  let L := T.linearConstraintCLM D μ
  have hsub := (T.differentiableAt_constraintMap_iff D θ₀).1 hθ₀_diff
  have huniq : ∀ s' ∈ M.nextStateSupport D, s' ≠ sg →
      ∀ a' ∈ M.admissible s', a' ≠ μ s' → T.qVal θ₀ s' a' < T.qVal θ₀ s' (μ s') := by
    intro s' hs' hns a' ha' hne
    refine lt_of_le_of_ne ((hμ s').2 a' ha') fun heq ↦ hne ?_
    exact hsub s' hs' hns ⟨ha', fun b hb ↦ by rw [heq]; exact (hμ s').2 b hb⟩ (hμ s')
  have hev := T.constraintMap_eventuallyEq_linearConstraintCLM D huniq (fun s' _ _ ↦ (hμ s').1)
  obtain ⟨V₀, hV₀_sub, hV₀_open, hθ₀_V₀⟩ := eventually_nhds_iff.1 hev
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.1 hV₀_open θ₀ hθ₀_V₀
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin dΘ)) :=
    (L : EuclideanSpace ℝ (Fin dΘ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).ker
  have hL_surj : Function.Surjective L :=
    T.surj_linearConstraintCLM_of_proper hSSP D
      (T.modifiedMDP_proper_of_greedy_fiber hSSP hAss2 D hθ₀_fib hμ)
  have hK_dim : finrank ℝ K = dΘ - n := by
    have hrr : finrank ℝ (LinearMap.range
        (L : EuclideanSpace ℝ (Fin dΘ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) + finrank ℝ K =
        finrank ℝ (EuclideanSpace ℝ (Fin dΘ)) :=
      (L : EuclideanSpace ℝ (Fin dΘ) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hL_surj, finrank_top,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrr
    omega
  let f : K → EuclideanSpace ℝ (Fin dΘ) := fun y ↦ θ₀ + (y : EuclideanSpace ℝ (Fin dΘ))
  have hf_iso : Isometry f := by
    rw [isometry_iff_dist_eq]
    intro y₁ y₂
    simp only [f, dist_eq_norm, add_sub_add_left_eq_sub]
    rfl
  let U : Set (EuclideanSpace ℝ (Fin dΘ)) := f '' Metric.ball (0 : K) r₀
  let w : EuclideanSpace ℝ (Fin dΘ) → ℝ≥0∞ :=
    fun θ ↦ pPrior θ / ENNReal.ofReal (jacobianNormDet G θ)
  let S_fib : Set (EuclideanSpace ℝ (Fin dΘ)) :=
    bellmanFiber G rBar ∩ {θ | DifferentiableAt ℝ G θ ∧ 0 < jacobianNormDet G θ}
  have hU_sub : U ⊆ Function.support w ∩ S_fib := by
    rintro x ⟨y, hy, rfl⟩
    have hy_norm : dist (f y) θ₀ < r₀ := by
      simpa [f, dist_eq_norm, Subtype.dist_eq] using Metric.mem_ball.1 hy
    have hx_V₀ : f y ∈ V₀ := hr₀_ball hy_norm
    have hev_x : G =ᶠ[𝓝 (f y)] L := Filter.mem_of_superset (hV₀_open.mem_nhds hx_V₀) hV₀_sub
    have hx_diff : DifferentiableAt ℝ G (f y) :=
      (L.hasStrictFDerivAt.congr_of_eventuallyEq hev_x.symm).differentiableAt
    have hLθ₀ : L θ₀ = rBar := by
      have hG0 := hV₀_sub θ₀ hθ₀_V₀
      change G θ₀ = L θ₀ at hG0
      rw [← hG0]
      exact hθ₀_fib
    have hLy : L (y : EuclideanSpace ℝ (Fin dΘ)) = 0 := y.2
    have hx_fib : f y ∈ bellmanFiber G rBar := by
      change M.constraintMap D T.qVal (f y) = rBar
      rw [hV₀_sub (f y) hx_V₀, show T.linearConstraintCLM D μ (f y) = L (θ₀ + ↑y) from rfl,
        map_add, hLθ₀, hLy, add_zero]
    have hx_J : 0 < jacobianNormDet G (f y) :=
      T.jacobianNormDet_pos_of_fiber hSSP hAss2 D hx_fib hx_diff
    have hx_w : f y ∈ Function.support w := by
      rw [Function.mem_support]
      exact (ENNReal.div_pos (hp_pos (f y) hx_fib) ENNReal.ofReal_ne_top).ne'
    exact ⟨hx_w, hx_fib, hx_diff, hx_J⟩
  have hU_pos : 0 < μHE[finrank ℝ (EuclideanSpace ℝ (Fin dΘ)) -
      finrank ℝ (EuclideanSpace ℝ (Fin n))] U := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, ← hK_dim]
    change 0 < μHE[finrank ℝ K] (f '' Metric.ball (0 : K) r₀)
    rw [hf_iso.euclideanHausdorffMeasure_image]
    exact Metric.measure_ball_pos (μHE[finrank ℝ K] : Measure K) (0 : K) hr₀_pos
  have hw_meas : Measurable w :=
    hpMeas.div (ENNReal.measurable_ofReal.comp (measurable_jacobianNormDet G))
  rw [hausdorffNormalizingConst_eq, setLIntegral_pos_iff hw_meas]
  exact hU_pos.trans_le (measure_mono hU_sub)

/-- **Remark 2 (`\label{rem:hausdorff_corr}`) & Theorems 2–3**: combining Theorem 2, Theorem 3,
and Corollary 2, when `p^Θ` is a positive measurable prior density with `m(\bar{r}) < ⊤` and
`θ₀ ∈ \mathcal{O}_τ^{\bar{r}}` is differentiable, there exists a regular conditional probability
with Hausdorff posterior density `\propto p^Θ(θ) / JG_τ(θ)` on `\mathcal{O}_τ^{\bar{r}}`. -/
theorem exists_isRegularCondProb_bellmanPosterior [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S] {sg : S} {ag : A} {dΘ n : ℕ}
    (hSSP : M.IsSSP sg ag) (hAss2 : M.HasAssumption2 sg) (T : M.TabularQ sg ag dΘ)
    (D : M.UniqueDataset sg n) (rDet : S → A → ℝ)
    (hdet : ∀ s : S, ∀ a : A, M.reward s a = Measure.dirac (rDet s a))
    {pPrior : EuclideanSpace ℝ (Fin dΘ) → ℝ≥0∞} (hpMeas : Measurable pPrior)
    (hP_prob : IsProbabilityMeasure (volume.withDensity pPrior))
    {θ₀ : EuclideanSpace ℝ (Fin dΘ)}
    (hθ₀_fib : θ₀ ∈ bellmanFiber (M.constraintMap D T.qVal) (M.datasetMeanReward D))
    (hθ₀_diff : DifferentiableAt ℝ (M.constraintMap D T.qVal) θ₀)
    (hp_pos : ∀ θ ∈ bellmanFiber (M.constraintMap D T.qVal) (M.datasetMeanReward D),
      pPrior θ ≠ 0)
    (hm_lt : hausdorffNormalizingConst pPrior (M.constraintMap D T.qVal)
      (M.datasetMeanReward D) < ⊤) :
    ∃ Pcond : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin dΘ)),
      IsRegularCondProb (M.constraintMap D T.qVal) (volume.withDensity pPrior) Pcond ∧
        Pcond (WithLp.toLp 2 fun i ↦ rDet (D.state i) (D.action i)) =
          hausdorffPosteriorMeasure pPrior (M.constraintMap D T.qVal)
            (WithLp.toLp 2 fun i ↦ rDet (D.state i) (D.action i)) := by
  have hm_pos := (T.pos_hausdorffNormalizingConst hSSP hAss2 D hpMeas hθ₀_fib hθ₀_diff hp_pos).ne'
  have hmean : ∀ s a, M.meanReward s a = rDet s a := fun s a ↦ by
    rw [FiniteMDP.meanReward_def, hdet s a]
    simp
  have hr : (WithLp.toLp 2 fun i ↦ rDet (D.state i) (D.action i)) = M.datasetMeanReward D := by
    ext i
    change rDet (D.state i) (D.action i) = M.meanReward (D.state i) (D.action i)
    exact (hmean _ _).symm
  have hreg : ∀ θ ∈ bellmanFiber (M.constraintMap D T.qVal) (M.datasetMeanReward D),
      DifferentiableAt ℝ (M.constraintMap D T.qVal) θ →
        0 < jacobianNormDet (M.constraintMap D T.qVal) θ :=
    fun _ hθ hd ↦ T.jacobianNormDet_pos_of_fiber hSSP hAss2 D hθ hd
  rw [← hr] at hreg hm_pos hm_lt
  exact FiniteMDP.exists_isRegularCondProb_bellmanPosterior M D rDet hdet T.qVal hpMeas hP_prob
    (FiniteMDP.TabularQ.lipschitzWith_constraintMap M T D) hreg hm_pos hm_lt

end TabularQ

end FiniteMDP

end Lemma7Theorem3Corollary2

end Papers.arxiv_2606_04845

end
end
