module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunan Wang, Jizhou Yan, Chuxiong Hu, Zeyang
   Li, "Reachability-Augmented Dual Dynamic Programming for Optimal Path Parameterization",
   arXiv:2605.19089v2 (2026-10-30), https://arxiv.org/abs/2605.19089v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.ClusterPt
public import Papers.arxiv_2605_19089.CoppLipschitz
public import Papers.arxiv_2605_19089.Opp2AndOpp3

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# RDDP Forward Trial Pass, Optimality Gap, Global Convergence, and Bidirectional COPP2

Formalizes Section 3.1.2 (`sub2sec:refinement`, Eqs. 11–13), Algorithm 1 (`alg:ardp_copp`),
Section 3.2 Theorems 1–2 (`thm:near_optimality_gap`, `thm:adrp_optimal`, Eqs. 17–19), the
one-step DDP optimality gap remark (`eq:dual_gap_k`), the Theorem 3 Part 1 stopping lemma
(`document.tex:1166`), and Section 5.1.3 (`subsec:ardp_copp2`) bidirectional RDDP convergence
for COPP2 of `arXiv:2605.19089v2 (2026-10-30)` under standard Lean axioms:

1. **Forward trial pass (Section 3.1.2, Eqs. 11–12)**: `IsForwardTrialPass`, existence for any
   `IsBoundedSubgradCutPass P C_V C` (`exists_forwardTrialPass_of_subgrad`) and derived
   `IsClarkeCutPass` form (`exists_forwardTrialPass`), automatic trajectory feasibility
   (`IsForwardTrialPass.isFeasibleTrajectory`), and Bellman one-step attainment
   (`IsForwardTrialPass.oneStepApproxValue_eq`).
2. **DDP optimality gaps (Eq. 18 & Remark Eq. `eq:dual_gap_k`)**: `ddpGap`, `oneStepDdpGap`,
   exact telescoping decomposition (`ddpGap_eq_sum_oneStepDdpGap`,
   `ddpGap_eq_sum_sub_of_forwardTrialPass`), nonnegativity and vanishing at sampled points for
   both `IsBoundedSubgradCutPass` (`*_of_subgrad`) and `IsClarkeCutPass`.
3. **Theorem 1 (`thm:near_optimality_gap`, Eqs. 17–18)**: tractable upper-lower optimality gap
   certificate `0 ≤ J_0(x^{p*}, u^{p*}) - J^* ≤ ε_gap(x^{p*}, u^{p*})` for any
   `IsBoundedSubgradCutPass` (`thm_near_optimality_gap_of_subgrad`) and `IsClarkeCutPass`
   (`thm_near_optimality_gap`).
4. **Algorithm 1 sequence & historical best (`alg:ardp_copp`, Eq. 13 `eq:ardp_more_sample`)**:
   `IsRddpCoppSubgradSequence` (full v2 bounded-subgradient passes and cumulative trial-state
   sampling rule `∀ j ≤ p, x_k^{j*} ∈ \mathcal{S}_k^{p+1}`), `IsRddpCoppSequence` (Clarke
   specialization), existence (`exists_rddpCoppSubgradSequence`,
   `exists_rddpCoppSubgradSequence_of_isCOPP`, `exists_rddpCoppSequence`,
   `exists_rddpCoppSequence_of_isCOPP`), and `historicalBestCost` monotonicity and bounds.
5. **Theorem 2 (`thm:adrp_optimal`, Eq. `eq:convergence_condition`) & Theorem 3 stopping lemmas**:
   full-sequence convergence `ε_gap(x^{p*}, u^{p*}) → 0` and `J_0(x^{p*}, u^{p*}) → J^*`,
   moreover convergence `ε_gap(x^*, u^*) → 0` for every globally optimal `(x^*, u^*)`,
   historical best cost convergence, optimal cluster/subsequence theorems
   (`thm_adrp_optimal_of_subgrad`, `thm_adrp_optimal`), and finite-iteration DDP stopping
   certificates (`exists_rddp_ddpGap_le_and_cost_le_of_subgrad`,
   `exists_cutPass_ddpGap_le_and_cost_le`).
6. **Section 5.1.3 COPP2 bidirectional RDDP (`subsec:ardp_copp2`)**:
   `IsBidirectionalRddpSubgradSequence`, `IsBidirectionalRddpSequence`, existence, and full
   v2 global optimality convergence w.r.t. the original COPP
   (`copp2_bidirectional_rddp_optimal_of_subgrad`, `copp2_bidirectional_rddp_optimal`).

## Main declarations

- `Papers.arxiv_2605_19089.IsForwardTrialPass`, `exists_forwardTrialPass_of_subgrad`,
  `exists_forwardTrialPass`, `IsForwardTrialPass.isFeasibleTrajectory`,
  `IsForwardTrialPass.oneStepApproxValue_eq`
- `Papers.arxiv_2605_19089.ddpGap`, `oneStepDdpGap`, `ddpGap_eq_sum_oneStepDdpGap`,
  `oneStepDdpGap_eq_sub_of_forwardTrialPass`, `ddpGap_eq_sum_sub_of_forwardTrialPass`,
  `oneStepDdpGap_nonneg_of_forwardTrialPass_of_subgrad`,
  `ddpGap_nonneg_of_forwardTrialPass_of_subgrad`,
  `oneStepDdpGap_eq_zero_of_mem_sampleSet_of_subgrad`,
  `thm_near_optimality_gap_of_subgrad`, `thm_near_optimality_gap`
- `Papers.arxiv_2605_19089.IsRddpCoppSubgradSequence`, `IsRddpCoppSequence`,
  `exists_rddpCoppSubgradSequence`, `exists_rddpCoppSubgradSequence_of_isCOPP`,
  `exists_rddpCoppSequence`, `exists_rddpCoppSequence_of_isCOPP`, `historicalBestCost`
- `Papers.arxiv_2605_19089.ddpGap_tendsto_zero_of_subseq_tendsto_of_subgrad`,
  `ddpGap_tendsto_zero_of_subseq_tendsto`, `thm_adrp_optimal_of_subgrad`, `thm_adrp_optimal`,
  `exists_rddp_ddpGap_le_and_cost_le_of_subgrad`, `exists_cutPass_ddpGap_le_and_cost_le`
- `Papers.arxiv_2605_19089.IsBidirectionalRddpSubgradSequence`,
  `IsBidirectionalRddpSequence`, `exists_bidirectionalRddpSubgradSequence_of_isCOPP`,
  `exists_bidirectionalRddpSequence_of_isCOPP`,
  `copp2_bidirectional_rddp_optimal_of_subgrad`, `copp2_bidirectional_rddp_optimal`

## Source correspondence

`document.tex` (`arXiv:2605.19089v2`, `2026-10-30`):
- Section 3.1.2, Eqs.,,, Algorithm 1
- Section 3.2 & Appendix B: Theorem
  `\label{thm:near_optimality_gap}`, Eq., Theorem
  `\label{thm:adrp_optimal}`, Eq., Remark Eq.
- Appendix B proof of Theorem 3, line 1166
- Section 5.1.3, lines 690–693

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Finset Metric
open scoped Topology BigOperators

namespace Papers.arxiv_2605_19089

/-! ### Private Continuity & Telescoping Helpers -/

private lemma continuous_of_locLip_copp {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} (hf : ∀ x : E, VariationalAnalysis.IsLocallyLipschitzAt f x) :
    Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt

private lemma continuous_stageBellmanObj {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) {C_V : Fin (N + 1) → ℝ}
    {C : RddpCutPass d N} (hcut : IsBoundedSubgradCutPass P C_V C) (k : Fin N)
    (z : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn
      (fun u : ℝ ↦
        P.stageCost k z u + C.cutApproxValue P k.succ (P.dynMat k z + u • P.dynVec k))
      (P.admissibleControlSet k z) := by
  have hL : Continuous (fun u : ℝ ↦ P.stageCost k z u) :=
    (continuous_of_locLip_copp (hcopp.toHasSmoothCompactAssumptions.stageCost_locLip k)).comp
      (continuous_const.prodMk continuous_id)
  have hV := continuousOn_cutApproxValue_of_subgrad hcopp hcut k.succ
  exact hL.continuousOn.add
    (hV.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun u hu ↦ (P.mem_admissibleControlSet_iff.1 hu).2)

private lemma continuous_finset_sum_copp {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_jointTrajState_copp (d N : ℕ) (k : Fin (N + 1)) :
    Continuous (fun z : JointTrajSpace d N ↦ jointTrajState z k) := by
  rw [show (fun z : JointTrajSpace d N ↦ jointTrajState z k) = ⇑(jointTrajStateCLM d N k) from
    funext fun z ↦ (jointTrajStateCLM_apply k z).symm]
  exact (jointTrajStateCLM d N k).continuous

private lemma continuous_jointTrajControl_copp (d N : ℕ) (k : Fin N) :
    Continuous (fun z : JointTrajSpace d N ↦ jointTrajControl z k) := by
  rw [show (fun z : JointTrajSpace d N ↦ jointTrajControl z k) = ⇑(jointTrajControlCLM d N k) from
    funext fun z ↦ (jointTrajControlCLM_apply k z).symm]
  exact (jointTrajControlCLM d N k).continuous

private lemma continuous_totalCost_joint {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P) :
    Continuous (fun z : JointTrajSpace d N ↦
      P.totalCost (jointTrajState z) (jointTrajControl z)) := by
  simp_rw [P.totalCost_def]
  have hsum : Continuous (fun z : JointTrajSpace d N ↦
      ∑ k : Fin N, P.stageCost k (jointTrajState z k.castSucc) (jointTrajControl z k)) := by
    refine continuous_finset_sum_copp Finset.univ fun k _ ↦ ?_
    have hL := continuous_of_locLip_copp (hsm.stageCost_locLip k)
    exact hL.comp ((continuous_jointTrajState_copp d N k.castSucc).prodMk
      (continuous_jointTrajControl_copp d N k))
  have hterm : Continuous (fun z : JointTrajSpace d N ↦
      P.termCost (jointTrajState z (Fin.last N))) :=
    (continuous_of_locLip_copp hsm.termCost_locLip).comp
      (continuous_jointTrajState_copp d N (Fin.last N))
  exact hsum.add hterm

private lemma sum_fin_sub_castSucc {N : ℕ} (f : Fin (N + 1) → ℝ) :
    ∑ k : Fin N, (f k.succ - f k.castSucc) = f (Fin.last N) - f 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Fin.sum_univ_castSucc]
      have hih := ih (fun t : Fin (N + 1) ↦ f t.castSucc)
      have hcongr : ∑ k : Fin N, (f k.castSucc.succ - f k.castSucc.castSucc) =
          ∑ k : Fin N, (f k.succ.castSucc - f k.castSucc.castSucc) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [Fin.succ_castSucc]
      have hlast : (Fin.last N).succ = Fin.last (N + 1) := rfl
      have hzero : (0 : Fin (N + 1)).castSucc = (0 : Fin (N + 2)) := rfl
      rw [hcongr, hih, hlast, hzero]
      ring

private lemma jointTrajState_mk_eq {d N : ℕ}
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    jointTrajState (jointTrajMk x u) = x :=
  funext (jointTrajState_jointTrajMk x u)

private lemma jointTrajControl_mk_eq {d N : ℕ}
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    jointTrajControl (jointTrajMk x u) = u :=
  funext (jointTrajControl_jointTrajMk x u)

/-! ### 1. Forward Trial Pass (Section 3.1.2, Eqs. 11–12) -/

section ForwardTrialPass

/-- Predicate stating that `(x, u)` is a forward trial trajectory generated by the cut-based
approximate value function `C.cutApproxValue P` (Section 3.1.2, Eq. 11 `eq:forward_refine`). -/
def IsForwardTrialPass {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C : RddpCutPass d N)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) : Prop :=
  x 0 ∈ P.backwardReachableSet 0 ∩ P.initSet ∧
    (∀ z ∈ P.backwardReachableSet 0 ∩ P.initSet,
      C.cutApproxValue P 0 (x 0) ≤ C.cutApproxValue P 0 z) ∧
    (∀ k : Fin N, u k ∈ P.admissibleControlSet k (x k.castSucc)) ∧
    (∀ k : Fin N, ∀ v ∈ P.admissibleControlSet k (x k.castSucc),
      P.stageCost k (x k.castSucc) (u k) +
          C.cutApproxValue P k.succ (P.dynMat k (x k.castSucc) + (u k) • P.dynVec k) ≤
        P.stageCost k (x k.castSucc) v +
          C.cutApproxValue P k.succ (P.dynMat k (x k.castSucc) + v • P.dynVec k)) ∧
    ∀ k : Fin N, x k.succ = P.dynMat k (x k.castSucc) + (u k) • P.dynVec k

theorem isForwardTrialPass_def {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C : RddpCutPass d N)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    IsForwardTrialPass P C x u =
      (x 0 ∈ P.backwardReachableSet 0 ∩ P.initSet ∧
        (∀ z ∈ P.backwardReachableSet 0 ∩ P.initSet,
          C.cutApproxValue P 0 (x 0) ≤ C.cutApproxValue P 0 z) ∧
        (∀ k : Fin N, u k ∈ P.admissibleControlSet k (x k.castSucc)) ∧
        (∀ k : Fin N, ∀ v ∈ P.admissibleControlSet k (x k.castSucc),
          P.stageCost k (x k.castSucc) (u k) +
              C.cutApproxValue P k.succ (P.dynMat k (x k.castSucc) + (u k) • P.dynVec k) ≤
            P.stageCost k (x k.castSucc) v +
              C.cutApproxValue P k.succ (P.dynMat k (x k.castSucc) + v • P.dynVec k)) ∧
        ∀ k : Fin N, x k.succ = P.dynMat k (x k.castSucc) + (u k) • P.dynVec k) := by rfl

@[simp, grind =] theorem isForwardTrialPass_iff {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {C : RddpCutPass d N}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ} :
    IsForwardTrialPass P C x u ↔
      x 0 ∈ P.backwardReachableSet 0 ∩ P.initSet ∧
        (∀ z ∈ P.backwardReachableSet 0 ∩ P.initSet,
          C.cutApproxValue P 0 (x 0) ≤ C.cutApproxValue P 0 z) ∧
        (∀ k : Fin N, u k ∈ P.admissibleControlSet k (x k.castSucc)) ∧
        (∀ k : Fin N, ∀ v ∈ P.admissibleControlSet k (x k.castSucc),
          P.stageCost k (x k.castSucc) (u k) +
              C.cutApproxValue P k.succ (P.dynMat k (x k.castSucc) + (u k) • P.dynVec k) ≤
            P.stageCost k (x k.castSucc) v +
              C.cutApproxValue P k.succ (P.dynMat k (x k.castSucc) + v • P.dynVec k)) ∧
        ∀ k : Fin N, x k.succ = P.dynMat k (x k.castSucc) + (u k) • P.dynVec k :=
  Iff.rfl

/-- Every forward trial trajectory is a feasible trajectory of `P` (reachability-based feasibility
preservation of RDDP). -/
theorem IsForwardTrialPass.isFeasibleTrajectory {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {C : RddpCutPass d N}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (h : IsForwardTrialPass P C x u) : P.IsFeasibleTrajectory x u := by
  rcases isForwardTrialPass_iff.1 h with ⟨hx0, _, hu, _, hdyn⟩
  exact (isFeasibleTrajectory_iff_forward_propagation P x u).2 ⟨hx0, fun k ↦ ⟨hu k, hdyn k⟩⟩

/-- **Eq. (12) (`eq:widehat_V_L_V_refine`)**: along any forward trial trajectory, the one-step
Bellman approximation attains its minimum at the chosen trial control `u k`. -/
theorem IsForwardTrialPass.oneStepApproxValue_eq {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {C : RddpCutPass d N}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (h : IsForwardTrialPass P C x u) (k : Fin N) :
    C.oneStepApproxValue P k (x k.castSucc) =
      P.stageCost k (x k.castSucc) (u k) + C.cutApproxValue P k.succ (x k.succ) := by
  rcases isForwardTrialPass_iff.1 h with ⟨_, _, hu, hmin, hdyn⟩
  rw [C.oneStepApproxValue_def P k (x k.castSucc), hdyn k]
  refine IsLeast.csInf_eq ⟨⟨u k, hu k, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩; exact hmin k v hv

/-- Existence of a forward trial trajectory for every bounded-subgradient cut pass in COPP. -/
theorem exists_forwardTrialPass_of_subgrad {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) {C_V : Fin (N + 1) → ℝ}
    {C : RddpCutPass d N} (hcut : IsBoundedSubgradCutPass P C_V C) :
    ∃ x u, IsForwardTrialPass P C x u := by
  classical
  have hsm := hcopp.toHasSmoothCompactAssumptions
  have hcont0 : ContinuousOn (C.cutApproxValue P 0) (P.backwardReachableSet 0 ∩ P.initSet) :=
    (continuousOn_cutApproxValue_of_subgrad hcopp hcut 0).mono Set.inter_subset_left
  rcases (isCompact_backwardReachableSet_zero_inter_initSet hsm).exists_isMinOn
      (backwardReachableSet_zero_inter_initSet_nonempty hcopp) hcont0 with
    ⟨x0, hx0_mem, hx0_min⟩
  have hstage_ex : ∀ (k : Fin N) (z : EuclideanSpace ℝ (Fin d)),
      z ∈ P.backwardReachableSet k.castSucc →
        ∃ uStar ∈ P.admissibleControlSet k z,
          ∀ v ∈ P.admissibleControlSet k z,
            P.stageCost k z uStar +
                C.cutApproxValue P k.succ (P.dynMat k z + uStar • P.dynVec k) ≤
              P.stageCost k z v +
                C.cutApproxValue P k.succ (P.dynMat k z + v • P.dynVec k) := by
    intro k z hz
    rcases (isCompact_admissibleControlSet hsm hz).exists_isMinOn
        ((P.mem_backwardReachableSet_castSucc_iff k z).1 hz).2
        (continuous_stageBellmanObj hcopp hcut k z) with ⟨uStar, huStar, hmin⟩
    exact ⟨uStar, huStar, fun v hv ↦ isMinOn_iff.1 hmin v hv⟩
  let chooseU : Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun k z ↦
    if hz : z ∈ P.backwardReachableSet k.castSucc then Classical.choose (hstage_ex k z hz) else 0
  let xNat : ℕ → EuclideanSpace ℝ (Fin d) := Nat.rec x0 fun m xPrev ↦
    if hm : m < N then P.dynMat ⟨m, hm⟩ xPrev + chooseU ⟨m, hm⟩ xPrev • P.dynVec ⟨m, hm⟩ else x0
  have hxNat_mem : ∀ (m : ℕ) (hm : m ≤ N),
      xNat m ∈ P.backwardReachableSet ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m; induction m with
    | zero => intro _; exact hx0_mem.1
    | succ m ih =>
        intro hm; have hm_lt : m < N := by omega
        have hprev : xNat m ∈ P.backwardReachableSet (⟨m, hm_lt⟩ : Fin N).castSucc := ih (by omega)
        have hspec := Classical.choose_spec (hstage_ex ⟨m, hm_lt⟩ (xNat m) hprev)
        have hu_adm : chooseU ⟨m, hm_lt⟩ (xNat m) ∈ P.admissibleControlSet ⟨m, hm_lt⟩ (xNat m) := by
          simpa only [chooseU, hprev, ↓reduceDIte] using hspec.1
        have hstep : xNat (m + 1) =
            P.dynMat ⟨m, hm_lt⟩ (xNat m) + chooseU ⟨m, hm_lt⟩ (xNat m) • P.dynVec ⟨m, hm_lt⟩ := by
          simp only [xNat, hm_lt, ↓reduceDIte]
        rw [hstep, show ⟨m + 1, Nat.lt_succ_of_le hm⟩ = (⟨m, hm_lt⟩ : Fin N).succ from rfl]
        exact (P.mem_admissibleControlSet_iff.1 hu_adm).2
  let x : Fin (N + 1) → EuclideanSpace ℝ (Fin d) := fun t ↦ xNat t.1
  let u : Fin N → ℝ := fun k ↦ chooseU k (x k.castSucc)
  have hx_mem : ∀ k : Fin N, x k.castSucc ∈ P.backwardReachableSet k.castSucc := fun k ↦
    hxNat_mem k.1 (Nat.le_of_lt k.isLt)
  have hu_eq : ∀ k : Fin N, u k = Classical.choose (hstage_ex k (x k.castSucc) (hx_mem k)) :=
    fun k ↦ by simp only [u, chooseU, hx_mem k, ↓reduceDIte]
  refine ⟨x, u, isForwardTrialPass_iff.2 ⟨hx0_mem, fun z hz ↦ isMinOn_iff.1 hx0_min z hz,
    fun k ↦ (hu_eq k) ▸ (Classical.choose_spec (hstage_ex k (x k.castSucc) (hx_mem k))).1,
    fun k v hv ↦ (hu_eq k) ▸ (Classical.choose_spec (hstage_ex k (x k.castSucc) (hx_mem k))).2 v hv,
    fun k ↦ by
      change xNat (k.1 + 1) = P.dynMat k (xNat k.1) + chooseU k (xNat k.1) • P.dynVec k
      simp only [xNat, k.isLt, ↓reduceDIte]⟩⟩

/-- Existence of a forward trial trajectory for every valid Clarke cut pass in COPP under
`HasLipschitzControlBounds P`. -/
theorem exists_forwardTrialPass {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C) :
    ∃ x u, IsForwardTrialPass P C x u :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  exists_forwardTrialPass_of_subgrad hcopp hsub

end ForwardTrialPass

/-! ### 2. DDP Optimality Gaps (Eq. 18 & Remark Eq. `eq:dual_gap_k`) -/

section DdpGaps

/-- Global DDP optimality gap `\varepsilon_\mathrm{gap}(x, u) = J_0(x, u) - \mathcal{V}_0^p(x_0)`
(Eq. 18 `eq:dual_gap`). -/
def ddpGap {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C : RddpCutPass d N)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) : ℝ :=
  P.totalCost x u - C.cutApproxValue P 0 (x 0)

theorem ddpGap_def {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C : RddpCutPass d N) :
    ddpGap P C = fun x u ↦ P.totalCost x u - C.cutApproxValue P 0 (x 0) := by rfl

theorem ddpGap_apply {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C : RddpCutPass d N)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    ddpGap P C x u = P.totalCost x u - C.cutApproxValue P 0 (x 0) := by rfl

/-- Tractable one-step DDP optimality gap
`\varepsilon_\mathrm{gap}^k(x_k, u_k) = L_k(x_k, u_k) + \mathcal{V}_{k+1}^p(A_k x_k + u_k b_k)
  - \mathcal{V}_k^p(x_k)` (Remark Eq. `eq:dual_gap_k`). -/
def oneStepDdpGap {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C : RddpCutPass d N) (k : Fin N)
    (xk : EuclideanSpace ℝ (Fin d)) (uk : ℝ) : ℝ :=
  P.stageCost k xk uk + C.cutApproxValue P k.succ (P.dynMat k xk + uk • P.dynVec k) -
    C.cutApproxValue P k.castSucc xk

theorem oneStepDdpGap_def {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C : RddpCutPass d N) (k : Fin N) :
    oneStepDdpGap P C k = fun xk uk ↦
      P.stageCost k xk uk + C.cutApproxValue P k.succ (P.dynMat k xk + uk • P.dynVec k) -
        C.cutApproxValue P k.castSucc xk := by rfl

theorem oneStepDdpGap_apply {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C : RddpCutPass d N) (k : Fin N)
    (xk : EuclideanSpace ℝ (Fin d)) (uk : ℝ) :
    oneStepDdpGap P C k xk uk =
      P.stageCost k xk uk + C.cutApproxValue P k.succ (P.dynMat k xk + uk • P.dynVec k) -
        C.cutApproxValue P k.castSucc xk := by rfl

/-- Telescoping decomposition of `ddpGap` into the sum of stagewise `oneStepDdpGap` terms along
any dynamically consistent trajectory. -/
theorem ddpGap_eq_sum_oneStepDdpGap {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} {C : RddpCutPass d N}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (hdyn : ∀ k : Fin N, x k.succ = P.dynMat k (x k.castSucc) + (u k) • P.dynVec k) :
    ddpGap P C x u = ∑ k : Fin N, oneStepDdpGap P C k (x k.castSucc) (u k) := by
  have hterm : ∑ k : Fin N, oneStepDdpGap P C k (x k.castSucc) (u k) =
      ∑ k : Fin N, (P.stageCost k (x k.castSucc) (u k) +
        (C.cutApproxValue P k.succ (x k.succ) - C.cutApproxValue P k.castSucc (x k.castSucc))) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [oneStepDdpGap_apply, ← hdyn k]; ring
  rw [hterm, Finset.sum_add_distrib, sum_fin_sub_castSucc (fun t ↦ C.cutApproxValue P t (x t)),
    C.cutApproxValue_last, ddpGap_apply, P.totalCost_def]
  ring

/-- Along a forward trial pass, each one-step DDP gap equals
`\widehat{\mathcal{V}}_k^p(x_k) - \mathcal{V}_k^p(x_k)`. -/
theorem oneStepDdpGap_eq_sub_of_forwardTrialPass {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {C : RddpCutPass d N}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (h : IsForwardTrialPass P C x u) (k : Fin N) :
    oneStepDdpGap P C k (x k.castSucc) (u k) =
      C.oneStepApproxValue P k (x k.castSucc) - C.cutApproxValue P k.castSucc (x k.castSucc) := by
  rw [oneStepDdpGap_apply, ← (isForwardTrialPass_iff.1 h).2.2.2.2 k, ← h.oneStepApproxValue_eq k]

/-- Along a forward trial pass, the global DDP optimality gap equals
`\sum_{k=0}^{N-1} (\widehat{\mathcal{V}}_k^p(x_k) - \mathcal{V}_k^p(x_k))`. -/
theorem ddpGap_eq_sum_sub_of_forwardTrialPass {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {C : RddpCutPass d N}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (h : IsForwardTrialPass P C x u) :
    ddpGap P C x u =
      ∑ k : Fin N,
        (C.oneStepApproxValue P k (x k.castSucc) -
          C.cutApproxValue P k.castSucc (x k.castSucc)) := by
  rw [ddpGap_eq_sum_oneStepDdpGap (isForwardTrialPass_iff.1 h).2.2.2.2]
  exact Finset.sum_congr rfl fun k _ ↦ oneStepDdpGap_eq_sub_of_forwardTrialPass h k

/-- Every one-step DDP gap along a forward trial pass is nonnegative for any bounded-subgradient
cut pass. -/
theorem oneStepDdpGap_nonneg_of_forwardTrialPass_of_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {C_V : Fin (N + 1) → ℝ}
    {C : RddpCutPass d N} (hcut : IsBoundedSubgradCutPass P C_V C)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (h : IsForwardTrialPass P C x u) (k : Fin N) :
    0 ≤ oneStepDdpGap P C k (x k.castSucc) (u k) := by
  rw [oneStepDdpGap_eq_sub_of_forwardTrialPass h k, sub_nonneg]
  exact cutApproxValue_le_oneStepApproxValue_of_subgrad hcut k
    (h.isFeasibleTrajectory.mem_backwardReachableSet P k.castSucc)

/-- Every one-step DDP gap along a forward trial pass is nonnegative. -/
theorem oneStepDdpGap_nonneg_of_forwardTrialPass {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    (hlip : HasLipschitzControlBounds P) {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (h : IsForwardTrialPass P C x u) (k : Fin N) :
    0 ≤ oneStepDdpGap P C k (x k.castSucc) (u k) :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  oneStepDdpGap_nonneg_of_forwardTrialPass_of_subgrad hsub h k

/-- The global DDP optimality gap along a forward trial pass is nonnegative for any
bounded-subgradient cut pass. -/
theorem ddpGap_nonneg_of_forwardTrialPass_of_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {C_V : Fin (N + 1) → ℝ}
    {C : RddpCutPass d N} (hcut : IsBoundedSubgradCutPass P C_V C)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (h : IsForwardTrialPass P C x u) :
    0 ≤ ddpGap P C x u := by
  rw [ddpGap_eq_sum_oneStepDdpGap (isForwardTrialPass_iff.1 h).2.2.2.2]
  exact Finset.sum_nonneg fun k _ ↦ oneStepDdpGap_nonneg_of_forwardTrialPass_of_subgrad hcut h k

/-- The global DDP optimality gap along a forward trial pass is nonnegative. -/
theorem ddpGap_nonneg_of_forwardTrialPass {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (h : IsForwardTrialPass P C x u) :
    0 ≤ ddpGap P C x u :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  ddpGap_nonneg_of_forwardTrialPass_of_subgrad hsub h

/-- Whenever a forward trial state `x_k` already belongs to the cut-generation set
`\mathcal{S}_k^p`, its one-step DDP optimality gap vanishes identically for any
bounded-subgradient cut pass. -/
theorem oneStepDdpGap_eq_zero_of_mem_sampleSet_of_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {C_V : Fin (N + 1) → ℝ}
    {C : RddpCutPass d N} (hcut : IsBoundedSubgradCutPass P C_V C)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (h : IsForwardTrialPass P C x u) {k : Fin N} (hmem : x k.castSucc ∈ C.sampleSet k) :
    oneStepDdpGap P C k (x k.castSucc) (u k) = 0 := by
  rw [oneStepDdpGap_eq_sub_of_forwardTrialPass h k,
    cutApproxValue_eq_oneStepApproxValue_of_mem_sampleSet_of_subgrad hcut hmem, sub_self]

/-- Whenever a forward trial state `x_k` already belongs to the cut-generation set
`\mathcal{S}_k^p`, its one-step DDP optimality gap vanishes identically. -/
theorem oneStepDdpGap_eq_zero_of_mem_sampleSet {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    (hlip : HasLipschitzControlBounds P) {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (h : IsForwardTrialPass P C x u) {k : Fin N} (hmem : x k.castSucc ∈ C.sampleSet k) :
    oneStepDdpGap P C k (x k.castSucc) (u k) = 0 :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  oneStepDdpGap_eq_zero_of_mem_sampleSet_of_subgrad hsub h hmem

end DdpGaps

/-! ### 3. Theorem 1: Near-Optimality Gap Certificate (`thm:near_optimality_gap`) -/

section Theorem1NearOptimality

/-- For any feasible trajectory `(x, u)` and bounded-subgradient cut pass `C`, the DDP optimality
gap `ddpGap P C x u` is nonnegative. -/
theorem ddpGap_nonneg_of_isFeasibleTrajectory_of_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    {C_V : Fin (N + 1) → ℝ} {C : RddpCutPass d N}
    (hcut : IsBoundedSubgradCutPass P C_V C)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (hfeas : P.IsFeasibleTrajectory x u) :
    0 ≤ ddpGap P C x u := by
  have hcut_le : C.cutApproxValue P 0 (x 0) ≤ P.valueFunction 0 (x 0) :=
    cutApproxValue_le_valueFunction_of_subgrad hcopp hcut 0 (hfeas.mem_backwardReachableSet P 0)
  have hv_le : P.valueFunction 0 (x 0) ≤ P.totalCost x u := by
    have htail : P.IsTailFeasibleFrom 0 x u := ((P.isTailFeasibleFrom_zero_iff x u).1 hfeas).1
    simpa only [Fin.val_zero, P.tailCost_zero] using
      valueFunction_le_tailCost hcopp.toHasSmoothCompactAssumptions 0 htail
  rw [ddpGap_apply]
  linarith

/-- For any feasible trajectory `(x, u)` and Clarke cut pass `C`, `0 ≤ ddpGap P C x u`. -/
theorem ddpGap_nonneg_of_isFeasibleTrajectory {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (hfeas : P.IsFeasibleTrajectory x u) :
    0 ≤ ddpGap P C x u :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  ddpGap_nonneg_of_isFeasibleTrajectory_of_subgrad hcopp hsub hfeas

/-- The initial cut-approximation value at the forward trial initial state `x 0` lower-bounds
the globally optimal value `P.optimalValue` for any bounded-subgradient cut pass. -/
theorem cutApproxValue_zero_le_optimalValue_of_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    {C_V : Fin (N + 1) → ℝ} {C : RddpCutPass d N}
    (hcut : IsBoundedSubgradCutPass P C_V C)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (hfwd : IsForwardTrialPass P C x u) :
    C.cutApproxValue P 0 (x 0) ≤ P.optimalValue := by
  rcases exists_isGlobalOptimalTrajectory hcopp with ⟨xStar, uStar, hopt, hval⟩
  have hfeasStar : P.IsFeasibleTrajectory xStar uStar :=
    ((P.isGlobalOptimalTrajectory_iff xStar uStar).1 hopt).1
  have hx0Star : xStar 0 ∈ P.backwardReachableSet 0 ∩ P.initSet :=
    ⟨hfeasStar.mem_backwardReachableSet P 0,
      ((P.isFeasibleTrajectory_iff xStar uStar).1 hfeasStar).2.2.2.1⟩
  have hmin0 : C.cutApproxValue P 0 (x 0) ≤ C.cutApproxValue P 0 (xStar 0) :=
    (isForwardTrialPass_iff.1 hfwd).2.1 (xStar 0) hx0Star
  have hcut_le : C.cutApproxValue P 0 (xStar 0) ≤ P.valueFunction 0 (xStar 0) :=
    cutApproxValue_le_valueFunction_of_subgrad hcopp hcut 0 hx0Star.1
  have hv_le : P.valueFunction 0 (xStar 0) ≤ P.totalCost xStar uStar := by
    have htail : P.IsTailFeasibleFrom 0 xStar uStar :=
      ((P.isTailFeasibleFrom_zero_iff xStar uStar).1 hfeasStar).1
    simpa only [Fin.val_zero, P.tailCost_zero] using
      valueFunction_le_tailCost hcopp.toHasSmoothCompactAssumptions 0 htail
  linarith

/-- The initial cut-approximation value at the forward trial initial state `x 0` lower-bounds
the globally optimal value `P.optimalValue`. -/
theorem cutApproxValue_zero_le_optimalValue {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (hfwd : IsForwardTrialPass P C x u) :
    C.cutApproxValue P 0 (x 0) ≤ P.optimalValue :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  cutApproxValue_zero_le_optimalValue_of_subgrad hcopp hsub hfwd

/-- **Theorem 1 (`thm:near_optimality_gap`, Eqs. 17–18, bounded-subgradient form)**: for any
bounded-subgradient cut pass `C` and forward trial trajectory `(x, u)`, the optimality gap
`J_0(x, u) - J^*` is bounded by the computable DDP optimality gap `ddpGap P C x u`. -/
theorem thm_near_optimality_gap_of_subgrad {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) {C_V : Fin (N + 1) → ℝ}
    {C : RddpCutPass d N} (hcut : IsBoundedSubgradCutPass P C_V C)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (hfwd : IsForwardTrialPass P C x u) :
    0 ≤ P.totalCost x u - P.optimalValue ∧
      P.totalCost x u - P.optimalValue ≤ ddpGap P C x u := by
  have hopt_le : P.optimalValue ≤ P.totalCost x u :=
    optimalValue_le_totalCost hcopp.toHasSmoothCompactAssumptions hfwd.isFeasibleTrajectory
  have hcut_le : C.cutApproxValue P 0 (x 0) ≤ P.optimalValue :=
    cutApproxValue_zero_le_optimalValue_of_subgrad hcopp hcut hfwd
  rw [ddpGap_apply]
  exact ⟨sub_nonneg.2 hopt_le, sub_le_sub_left hcut_le _⟩

/-- **Theorem 1 (`thm:near_optimality_gap`, Eqs. 17–18)**: for any valid Clarke cut pass `C` and
forward trial trajectory `(x, u)`, the optimality gap `J_0(x, u) - J^*` is bounded by the
computable DDP optimality gap `ddpGap P C x u`. -/
theorem thm_near_optimality_gap {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {C : RddpCutPass d N} (hcut : IsClarkeCutPass P C)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (hfwd : IsForwardTrialPass P C x u) :
    0 ≤ P.totalCost x u - P.optimalValue ∧
      P.totalCost x u - P.optimalValue ≤ ddpGap P C x u :=
  let ⟨_, _, hsub⟩ := hcut.isBoundedSubgradCutPass hcopp hlip
  thm_near_optimality_gap_of_subgrad hcopp hsub hfwd

end Theorem1NearOptimality

/-! ### 4. Algorithm 1 Sequence & Historical Best (`alg:ardp_copp`, Eq. 13) -/

section Algorithm1Sequence

/-- Predicate characterizing an infinite iterate sequence `(cutSeq, xSeq, uSeq)` generated by
Algorithm 1 (`alg:ardp_copp`, Eq. 13 `eq:ardp_more_sample`) with uniform Proposition 1
Lipschitz constants `C_V` and bounded-subgradient cut passes (`IsBoundedSubgradCutPass`),
requiring only that all prior trial states `{x_k^{j*}}_{j=0}^p` remain in `\mathcal{S}_k^{p+1}`. -/
def IsRddpCoppSubgradSequence {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C_V : Fin (N + 1) → ℝ)
    (cutSeq : ℕ → RddpCutPass d N)
    (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uSeq : ℕ → Fin N → ℝ) : Prop :=
  (∀ k : Fin (N + 1), 0 < C_V k) ∧
    (∀ p : ℕ, IsBoundedSubgradCutPass P C_V (cutSeq p)) ∧
    (∀ p : ℕ, ∀ k : Fin N,
      ∀ y₁ ∈ P.backwardReachableSet k.castSucc, ∀ y₂ ∈ P.backwardReachableSet k.castSucc,
        |(cutSeq p).oneStepApproxValue P k y₁ - (cutSeq p).oneStepApproxValue P k y₂| ≤
          C_V k.castSucc * ‖y₁ - y₂‖) ∧
    (∀ p : ℕ, ∀ k : Fin (N + 1),
      ∀ y₁ ∈ P.backwardReachableSet k, ∀ y₂ ∈ P.backwardReachableSet k,
        |(cutSeq p).cutApproxValue P k y₁ - (cutSeq p).cutApproxValue P k y₂| ≤
          C_V k * ‖y₁ - y₂‖) ∧
    (∀ p : ℕ, IsForwardTrialPass P (cutSeq p) (xSeq p) (uSeq p)) ∧
    ∀ p : ℕ, ∀ k : Fin N, ∀ j ≤ p, xSeq j k.castSucc ∈ (cutSeq (p + 1)).sampleSet k

theorem isRddpCoppSubgradSequence_def {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C_V : Fin (N + 1) → ℝ)
    (cutSeq : ℕ → RddpCutPass d N)
    (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uSeq : ℕ → Fin N → ℝ) :
    IsRddpCoppSubgradSequence P C_V cutSeq xSeq uSeq =
      ((∀ k : Fin (N + 1), 0 < C_V k) ∧
        (∀ p : ℕ, IsBoundedSubgradCutPass P C_V (cutSeq p)) ∧
        (∀ p : ℕ, ∀ k : Fin N,
          ∀ y₁ ∈ P.backwardReachableSet k.castSucc, ∀ y₂ ∈ P.backwardReachableSet k.castSucc,
            |(cutSeq p).oneStepApproxValue P k y₁ - (cutSeq p).oneStepApproxValue P k y₂| ≤
              C_V k.castSucc * ‖y₁ - y₂‖) ∧
        (∀ p : ℕ, ∀ k : Fin (N + 1),
          ∀ y₁ ∈ P.backwardReachableSet k, ∀ y₂ ∈ P.backwardReachableSet k,
            |(cutSeq p).cutApproxValue P k y₁ - (cutSeq p).cutApproxValue P k y₂| ≤
              C_V k * ‖y₁ - y₂‖) ∧
        (∀ p : ℕ, IsForwardTrialPass P (cutSeq p) (xSeq p) (uSeq p)) ∧
        ∀ p : ℕ, ∀ k : Fin N, ∀ j ≤ p, xSeq j k.castSucc ∈ (cutSeq (p + 1)).sampleSet k) := by rfl

@[simp, grind =] theorem isRddpCoppSubgradSequence_iff {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {C_V : Fin (N + 1) → ℝ}
    {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ} :
    IsRddpCoppSubgradSequence P C_V cutSeq xSeq uSeq ↔
      (∀ k : Fin (N + 1), 0 < C_V k) ∧
        (∀ p : ℕ, IsBoundedSubgradCutPass P C_V (cutSeq p)) ∧
        (∀ p : ℕ, ∀ k : Fin N,
          ∀ y₁ ∈ P.backwardReachableSet k.castSucc, ∀ y₂ ∈ P.backwardReachableSet k.castSucc,
            |(cutSeq p).oneStepApproxValue P k y₁ - (cutSeq p).oneStepApproxValue P k y₂| ≤
              C_V k.castSucc * ‖y₁ - y₂‖) ∧
        (∀ p : ℕ, ∀ k : Fin (N + 1),
          ∀ y₁ ∈ P.backwardReachableSet k, ∀ y₂ ∈ P.backwardReachableSet k,
            |(cutSeq p).cutApproxValue P k y₁ - (cutSeq p).cutApproxValue P k y₂| ≤
              C_V k * ‖y₁ - y₂‖) ∧
        (∀ p : ℕ, IsForwardTrialPass P (cutSeq p) (xSeq p) (uSeq p)) ∧
        ∀ p : ℕ, ∀ k : Fin N, ∀ j ≤ p, xSeq j k.castSucc ∈ (cutSeq (p + 1)).sampleSet k :=
  Iff.rfl

/-- Every earlier trial state `xSeq j k` belongs to every strictly later sample set
`(cutSeq i).sampleSet k` (`j < i`) in an Algorithm 1 bounded-subgradient RDDP sequence. -/
theorem IsRddpCoppSubgradSequence.mem_sampleSet_of_lt {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {C_V : Fin (N + 1) → ℝ}
    {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hrddp : IsRddpCoppSubgradSequence P C_V cutSeq xSeq uSeq) {j i : ℕ} (hji : j < i)
    (k : Fin N) : xSeq j k.castSucc ∈ (cutSeq i).sampleSet k := by
  have hi : i - 1 + 1 = i := by omega
  simpa only [hi] using (isRddpCoppSubgradSequence_iff.1 hrddp).2.2.2.2.2 (i - 1) k j (by omega)

/-- Predicate characterizing an infinite iterate sequence `(cutSeq, xSeq, uSeq)` generated by
Algorithm 1 (`alg:ardp_copp`, Eq. 13 `eq:ardp_more_sample`) using Clarke subgradient passes
and monotone sample insertion. -/
def IsRddpCoppSequence {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (cutSeq : ℕ → RddpCutPass d N)
    (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uSeq : ℕ → Fin N → ℝ) : Prop :=
  (∀ p : ℕ, IsClarkeCutPass P (cutSeq p)) ∧
    (∀ p : ℕ, IsForwardTrialPass P (cutSeq p) (xSeq p) (uSeq p)) ∧
    (∀ p : ℕ, ∀ k : Fin N, (cutSeq p).sampleSet k ⊆ (cutSeq (p + 1)).sampleSet k) ∧
    ∀ p : ℕ, ∀ k : Fin N, xSeq p k.castSucc ∈ (cutSeq (p + 1)).sampleSet k

theorem isRddpCoppSequence_def {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (cutSeq : ℕ → RddpCutPass d N)
    (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uSeq : ℕ → Fin N → ℝ) :
    IsRddpCoppSequence P cutSeq xSeq uSeq =
      ((∀ p : ℕ, IsClarkeCutPass P (cutSeq p)) ∧
        (∀ p : ℕ, IsForwardTrialPass P (cutSeq p) (xSeq p) (uSeq p)) ∧
        (∀ p : ℕ, ∀ k : Fin N, (cutSeq p).sampleSet k ⊆ (cutSeq (p + 1)).sampleSet k) ∧
        ∀ p : ℕ, ∀ k : Fin N, xSeq p k.castSucc ∈ (cutSeq (p + 1)).sampleSet k) := by rfl

@[simp, grind =] theorem isRddpCoppSequence_iff {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ} :
    IsRddpCoppSequence P cutSeq xSeq uSeq ↔
      (∀ p : ℕ, IsClarkeCutPass P (cutSeq p)) ∧
        (∀ p : ℕ, IsForwardTrialPass P (cutSeq p) (xSeq p) (uSeq p)) ∧
        (∀ p : ℕ, ∀ k : Fin N, (cutSeq p).sampleSet k ⊆ (cutSeq (p + 1)).sampleSet k) ∧
        ∀ p : ℕ, ∀ k : Fin N, xSeq p k.castSucc ∈ (cutSeq (p + 1)).sampleSet k :=
  Iff.rfl

/-- Sample sets in an RDDP sequence are monotonically increasing in the loop index. -/
theorem IsRddpCoppSequence.sampleSet_mono {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hrddp : IsRddpCoppSequence P cutSeq xSeq uSeq) {j i : ℕ} (hji : j ≤ i) (k : Fin N) :
    (cutSeq j).sampleSet k ⊆ (cutSeq i).sampleSet k := by
  rcases isRddpCoppSequence_iff.1 hrddp with ⟨_, _, hmono, _⟩
  induction hji with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih => exact ih.trans (hmono m k)

/-- Every earlier trial state `xSeq j k` belongs to every strictly later sample set
`(cutSeq i).sampleSet k` (`j < i`). -/
theorem rddp_mem_sampleSet_of_lt {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hrddp : IsRddpCoppSequence P cutSeq xSeq uSeq) {j i : ℕ} (hji : j < i) (k : Fin N) :
    xSeq j k.castSucc ∈ (cutSeq i).sampleSet k :=
  hrddp.sampleSet_mono (Nat.succ_le_of_lt hji) k ((isRddpCoppSequence_iff.1 hrddp).2.2.2 j k)

/-- Every `IsRddpCoppSequence` induces an `IsRddpCoppSubgradSequence` for the uniform Proposition 1
Lipschitz constants `C_V`. -/
theorem IsRddpCoppSequence.isRddpCoppSubgradSequence {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    (hlip : HasLipschitzControlBounds P) {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hrddp : IsRddpCoppSequence P cutSeq xSeq uSeq) :
    ∃ C_V : Fin (N + 1) → ℝ, IsRddpCoppSubgradSequence P C_V cutSeq xSeq uSeq := by
  obtain ⟨C_V, hpos, _, hcut_all, hone_all, hclarke, _⟩ :=
    exists_uniform_lipschitz_subgrad hcopp hlip
  rcases isRddpCoppSequence_iff.1 hrddp with ⟨hcut, hfwd, _, _⟩
  have hsub : ∀ p, IsBoundedSubgradCutPass P C_V (cutSeq p) := fun p ↦ hclarke (cutSeq p) (hcut p)
  exact ⟨C_V, isRddpCoppSubgradSequence_iff.2 ⟨hpos, hsub,
    fun p k ↦ (hone_all k (cutSeq p) (hsub p)).2.1,
    fun p k ↦ (hcut_all k (cutSeq p) (hsub p)).2.1, hfwd,
    fun p k j hjp ↦ rddp_mem_sampleSet_of_lt hrddp (Nat.lt_succ_of_le hjp) k⟩⟩

/-- Existence of an Algorithm 1 RDDP sequence starting from any nonempty initial stage sample sets
`S₀` contained in the backward reachable sets `\mathcal{B}_k`, with exact trial-point insertion
at every step. -/
theorem exists_rddpCoppSequence {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    (S₀ : (k : Fin N) → Finset (EuclideanSpace ℝ (Fin d)))
    (hne : ∀ k : Fin N, (S₀ k).Nonempty)
    (hsub : ∀ k : Fin N,
      (S₀ k : Set (EuclideanSpace ℝ (Fin d))) ⊆ P.backwardReachableSet k.castSucc) :
    ∃ cutSeq xSeq uSeq,
      IsRddpCoppSequence P cutSeq xSeq uSeq ∧
        (∀ k : Fin N, (cutSeq 0).sampleSet k = S₀ k) ∧
        ∀ p : ℕ, ∀ k : Fin N,
          (cutSeq (p + 1)).sampleSet k = insert (xSeq p k.castSucc) ((cutSeq p).sampleSet k) := by
  classical
  let StepState :=
    { st : RddpCutPass d N × (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) //
        IsClarkeCutPass P st.1 ∧ IsForwardTrialPass P st.1 st.2.1 st.2.2 }
  have mkFromSample : ∀ (S : (k : Fin N) → Finset (EuclideanSpace ℝ (Fin d))),
      (∀ k : Fin N, (S k).Nonempty) →
      (∀ k : Fin N, (S k : Set (EuclideanSpace ℝ (Fin d))) ⊆ P.backwardReachableSet k.castSucc) →
      ∃ st : StepState, ∀ k : Fin N, st.1.1.sampleSet k = S k := by
    intro S hSne hSsub
    rcases exists_clarkeCutPass_of_sampleSet hcopp hlip S hSne hSsub with ⟨slope, hcut⟩
    rcases exists_forwardTrialPass hcopp hlip hcut with ⟨x, u, hfwd⟩
    exact ⟨⟨(⟨S, hSne, slope⟩, x, u), hcut, hfwd⟩, fun _ ↦ rfl⟩
  let st0 : StepState := Classical.choose (mkFromSample S₀ hne hsub)
  have hnextStep_ex : ∀ st : StepState, ∃ st' : StepState, ∀ k : Fin N,
      st'.1.1.sampleSet k = insert (st.1.2.1 k.castSucc) (st.1.1.sampleSet k) := by
    intro st
    refine mkFromSample (fun k ↦ insert (st.1.2.1 k.castSucc) (st.1.1.sampleSet k))
      (fun k ↦ Finset.insert_nonempty _ _) fun k z hz ↦ ?_
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
    rcases hz with rfl | hz
    · exact st.2.2.isFeasibleTrajectory.mem_backwardReachableSet P k.castSucc
    · exact (isClarkeCutPass_iff.1 st.2.1).1 k hz
  let nextStep : StepState → StepState := fun st ↦ Classical.choose (hnextStep_ex st)
  have hnextStep : ∀ (st : StepState) (k : Fin N),
      (nextStep st).1.1.sampleSet k = insert (st.1.2.1 k.castSucc) (st.1.1.sampleSet k) :=
    fun st k ↦ Classical.choose_spec (hnextStep_ex st) k
  let seq : ℕ → StepState := Nat.rec st0 fun _ st ↦ nextStep st
  refine ⟨fun p ↦ (seq p).1.1, fun p ↦ (seq p).1.2.1, fun p ↦ (seq p).1.2.2,
    isRddpCoppSequence_iff.2 ⟨fun p ↦ (seq p).2.1, fun p ↦ (seq p).2.2,
      fun p k ↦ ?_, fun p k ↦ ?_⟩,
    Classical.choose_spec (mkFromSample S₀ hne hsub), fun p k ↦ hnextStep (seq p) k⟩
  · rw [show seq (p + 1) = nextStep (seq p) from rfl, hnextStep (seq p) k]
    exact Finset.subset_insert _ _
  · rw [show seq (p + 1) = nextStep (seq p) from rfl, hnextStep (seq p) k]
    exact Finset.mem_insert_self _ _

/-- Existence of an Algorithm 1 bounded-subgradient RDDP sequence starting from any nonempty
initial sample sets `S₀` with exact trial-point insertion. -/
theorem exists_rddpCoppSubgradSequence {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    (S₀ : (k : Fin N) → Finset (EuclideanSpace ℝ (Fin d)))
    (hne : ∀ k : Fin N, (S₀ k).Nonempty)
    (hsub : ∀ k : Fin N,
      (S₀ k : Set (EuclideanSpace ℝ (Fin d))) ⊆ P.backwardReachableSet k.castSucc) :
    ∃ C_V cutSeq xSeq uSeq,
      IsRddpCoppSubgradSequence P C_V cutSeq xSeq uSeq ∧
        (∀ k : Fin N, (cutSeq 0).sampleSet k = S₀ k) ∧
        ∀ p : ℕ, ∀ k : Fin N,
          (cutSeq (p + 1)).sampleSet k = insert (xSeq p k.castSucc) ((cutSeq p).sampleSet k) := by
  rcases exists_rddpCoppSequence hcopp hlip S₀ hne hsub with ⟨cutSeq, xSeq, uSeq, hrddp, h0, hins⟩
  rcases hrddp.isRddpCoppSubgradSequence hcopp hlip with ⟨C_V, hsubseq⟩
  exact ⟨C_V, cutSeq, xSeq, uSeq, hsubseq, h0, hins⟩

/-- Existence of an Algorithm 1 RDDP sequence for any feasible COPP instance satisfying
`HasLipschitzControlBounds P`. -/
theorem exists_rddpCoppSequence_of_isCOPP {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P) :
    ∃ cutSeq xSeq uSeq, IsRddpCoppSequence P cutSeq xSeq uSeq := by
  rcases hcopp.feasible with ⟨x₀, u₀, hf₀⟩
  rcases exists_rddpCoppSequence hcopp hlip (fun k ↦ {x₀ k.castSucc})
      (fun _ ↦ Finset.singleton_nonempty _) (fun k z hz ↦ by
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz
        exact hz ▸ hf₀.mem_backwardReachableSet P k.castSucc) with ⟨cutSeq, xSeq, uSeq, hrddp, _⟩
  exact ⟨cutSeq, xSeq, uSeq, hrddp⟩

/-- Existence of an Algorithm 1 bounded-subgradient RDDP sequence for any feasible COPP instance
satisfying `HasLipschitzControlBounds P`. -/
theorem exists_rddpCoppSubgradSequence_of_isCOPP {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    (hlip : HasLipschitzControlBounds P) :
    ∃ C_V cutSeq xSeq uSeq, IsRddpCoppSubgradSequence P C_V cutSeq xSeq uSeq := by
  rcases exists_rddpCoppSequence_of_isCOPP hcopp hlip with ⟨cutSeq, xSeq, uSeq, hrddp⟩
  rcases hrddp.isRddpCoppSubgradSequence hcopp hlip with ⟨C_V, hsub⟩
  exact ⟨C_V, cutSeq, xSeq, uSeq, hsub⟩

/-- Historical best real objective value up to loop `p` (Algorithm 1, lines 18–20):
`\min_{0 \le q \le p} J_0(x^{q*}, u^{q*})`. -/
def historicalBestCost {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uSeq : ℕ → Fin N → ℝ) (p : ℕ) : ℝ :=
  (Finset.range (p + 1)).inf' Finset.nonempty_range_add_one fun q ↦ P.totalCost (xSeq q) (uSeq q)

theorem historicalBestCost_def {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uSeq : ℕ → Fin N → ℝ) :
    historicalBestCost P xSeq uSeq = fun p ↦
      (Finset.range (p + 1)).inf' Finset.nonempty_range_add_one
        fun q ↦ P.totalCost (xSeq q) (uSeq q) := by rfl

theorem historicalBestCost_apply {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uSeq : ℕ → Fin N → ℝ) (p : ℕ) :
    historicalBestCost P xSeq uSeq p =
      (Finset.range (p + 1)).inf' Finset.nonempty_range_add_one
        fun q ↦ P.totalCost (xSeq q) (uSeq q) := by rfl

/-- The historical best cost at loop `p` is bounded above by the cost at any loop `q ≤ p`. -/
theorem historicalBestCost_le_totalCost {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uSeq : ℕ → Fin N → ℝ) {q p : ℕ} (hqp : q ≤ p) :
    historicalBestCost P xSeq uSeq p ≤ P.totalCost (xSeq q) (uSeq q) := by
  rw [historicalBestCost_apply]
  exact Finset.inf'_le (f := fun r ↦ P.totalCost (xSeq r) (uSeq r))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hqp))

/-- The historical best cost sequence is monotonically nonincreasing. -/
theorem historicalBestCost_antitone {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uSeq : ℕ → Fin N → ℝ) : Antitone (historicalBestCost P xSeq uSeq) := by
  intro p₁ p₂ hle
  rw [historicalBestCost_apply, historicalBestCost_apply]
  refine Finset.le_inf' Finset.nonempty_range_add_one _ fun q hq ↦ ?_
  exact Finset.inf'_le (f := fun r ↦ P.totalCost (xSeq r) (uSeq r))
    (Finset.mem_range.2 (Nat.lt_of_lt_of_le (Finset.mem_range.1 hq) (Nat.add_le_add_right hle 1)))

/-- Under `HasSmoothCompactAssumptions P`, if all iterates up to loop `p` are feasible, then
`P.optimalValue` lower-bounds `historicalBestCost P xSeq uSeq p`. -/
theorem optimalValue_le_historicalBestCost {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ} {p : ℕ}
    (hfeas : ∀ q ≤ p, P.IsFeasibleTrajectory (xSeq q) (uSeq q)) :
    P.optimalValue ≤ historicalBestCost P xSeq uSeq p := by
  rw [historicalBestCost_apply]
  refine Finset.le_inf' Finset.nonempty_range_add_one _ fun q hq ↦ ?_
  exact optimalValue_le_totalCost hsm (hfeas q (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)))

/-- At every loop `p`, `historicalBestCost P xSeq uSeq p` is attained by some trial trajectory
`(xSeq q, uSeq q)` with `q ≤ p`. -/
theorem exists_historicalBestCost_attained {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uSeq : ℕ → Fin N → ℝ) (p : ℕ) :
    ∃ q ≤ p, historicalBestCost P xSeq uSeq p = P.totalCost (xSeq q) (uSeq q) := by
  rcases Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
      (fun q ↦ P.totalCost (xSeq q) (uSeq q)) with ⟨q, hq, heq⟩
  exact ⟨q, Nat.lt_succ_iff.1 (Finset.mem_range.1 hq), by rw [historicalBestCost_apply, heq]⟩

end Algorithm1Sequence

/-! ### 5. Theorem 2 (`thm:adrp_optimal`) & Theorem 3 Stopping Lemmas -/

section Theorem2Convergence

/-- Along any convergent subsequence of an Algorithm 1 bounded-subgradient RDDP sequence, the
limit is feasible and globally optimal, the DDP gap converges to `0`, and the trajectory costs
converge to `P.optimalValue`. -/
theorem ddpGap_tendsto_zero_of_subseq_tendsto_of_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    {C_V : Fin (N + 1) → ℝ} {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hrddp : IsRddpCoppSubgradSequence P C_V cutSeq xSeq uSeq)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {zStar : JointTrajSpace d N}
    (htend : Tendsto (fun i ↦ jointTrajMk (xSeq (φ i)) (uSeq (φ i))) atTop (𝓝 zStar)) :
    zStar ∈ P.feasibleSetJoint ∧
      Tendsto (fun i ↦ ddpGap P (cutSeq (φ i)) (xSeq (φ i)) (uSeq (φ i))) atTop (𝓝 0) ∧
      P.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar) ∧
      Tendsto (fun i ↦ P.totalCost (xSeq (φ i)) (uSeq (φ i))) atTop (𝓝 P.optimalValue) := by
  have hsm := hcopp.toHasSmoothCompactAssumptions
  rcases isRddpCoppSubgradSequence_iff.1 hrddp with ⟨hpos, hcut, hone_lip, hcut_lip, hfwd, _⟩
  have hmem_feas : ∀ p, jointTrajMk (xSeq p) (uSeq p) ∈ P.feasibleSetJoint := fun p ↦ by
    rw [P.mem_feasibleSetJoint_iff, jointTrajState_mk_eq, jointTrajControl_mk_eq]
    exact (hfwd p).isFeasibleTrajectory
  have hzStar_feas : zStar ∈ P.feasibleSetJoint :=
    (isCompact_feasibleSetJoint hsm).isClosed.mem_of_tendsto htend
      (Filter.Eventually.of_forall fun i ↦ hmem_feas (φ i))
  let L : ℝ := 2 * ∑ k : Fin N, C_V k.castSucc
  have hL_nonneg : 0 ≤ L :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ le_of_lt (hpos k.castSucc))
  have hgap_le : ∀ {j i : ℕ}, j < i →
      ddpGap P (cutSeq (φ i)) (xSeq (φ i)) (uSeq (φ i)) ≤
        L * ‖jointTrajMk (xSeq (φ i)) (uSeq (φ i)) - jointTrajMk (xSeq (φ j)) (uSeq (φ j))‖ := by
    intro j i hji
    rw [ddpGap_eq_sum_sub_of_forwardTrialPass (hfwd (φ i))]
    have hterm : ∀ k : Fin N,
        (cutSeq (φ i)).oneStepApproxValue P k (xSeq (φ i) k.castSucc) -
            (cutSeq (φ i)).cutApproxValue P k.castSucc (xSeq (φ i) k.castSucc) ≤
          2 * C_V k.castSucc *
            ‖jointTrajMk (xSeq (φ i)) (uSeq (φ i)) -
              jointTrajMk (xSeq (φ j)) (uSeq (φ j))‖ := by
      intro k
      have heq_j := cutApproxValue_eq_oneStepApproxValue_of_mem_sampleSet_of_subgrad
        (hcut (φ i)) (hrddp.mem_sampleSet_of_lt (hφ hji) k)
      have hbi := (hfwd (φ i)).isFeasibleTrajectory.mem_backwardReachableSet P k.castSucc
      have hbj := (hfwd (φ j)).isFeasibleTrajectory.mem_backwardReachableSet P k.castSucc
      have h1 := (le_abs_self _).trans
        (hone_lip (φ i) k (xSeq (φ i) k.castSucc) hbi (xSeq (φ j) k.castSucc) hbj)
      have h2 := (neg_le_abs _).trans
        (hcut_lip (φ i) k.castSucc (xSeq (φ i) k.castSucc) hbi (xSeq (φ j) k.castSucc) hbj)
      have hnorm : ‖xSeq (φ i) k.castSucc - xSeq (φ j) k.castSucc‖ ≤
          ‖jointTrajMk (xSeq (φ i)) (uSeq (φ i)) - jointTrajMk (xSeq (φ j)) (uSeq (φ j))‖ := by
        simpa only [jointTrajState_jointTrajMk] using
          norm_jointTrajState_sub_le (jointTrajMk (xSeq (φ i)) (uSeq (φ i)))
            (jointTrajMk (xSeq (φ j)) (uSeq (φ j))) k.castSucc
      have hmul : 2 * C_V k.castSucc * ‖xSeq (φ i) k.castSucc - xSeq (φ j) k.castSucc‖ ≤
          2 * C_V k.castSucc *
            ‖jointTrajMk (xSeq (φ i)) (uSeq (φ i)) -
              jointTrajMk (xSeq (φ j)) (uSeq (φ j))‖ :=
        mul_le_mul_of_nonneg_left hnorm (by linarith [hpos k.castSucc])
      linarith
    exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq
      (by simp only [L, Finset.sum_mul, Finset.mul_sum])
  have hgap_tendsto :
      Tendsto (fun i ↦ ddpGap P (cutSeq (φ i)) (xSeq (φ i)) (uSeq (φ i))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ : ℝ := ε / (2 * (L + 1))
    have hδ : 0 < δ := div_pos hε (by linarith)
    rcases (Metric.tendsto_atTop.1 htend) δ hδ with ⟨I₀, hI₀⟩
    refine ⟨I₀ + 1, fun i hi ↦ ?_⟩
    have hgi_nonneg := ddpGap_nonneg_of_forwardTrialPass_of_subgrad (hcut (φ i)) (hfwd (φ i))
    have hdist_i : ‖jointTrajMk (xSeq (φ i)) (uSeq (φ i)) - zStar‖ < δ := by
      simpa only [dist_eq_norm] using hI₀ i (by omega)
    have hdist_j : ‖jointTrajMk (xSeq (φ I₀)) (uSeq (φ I₀)) - zStar‖ < δ := by
      simpa only [dist_eq_norm] using hI₀ I₀ le_rfl
    have htri : ‖jointTrajMk (xSeq (φ i)) (uSeq (φ i)) -
        jointTrajMk (xSeq (φ I₀)) (uSeq (φ I₀))‖ < 2 * δ := by
      rw [show jointTrajMk (xSeq (φ i)) (uSeq (φ i)) - jointTrajMk (xSeq (φ I₀)) (uSeq (φ I₀)) =
          (jointTrajMk (xSeq (φ i)) (uSeq (φ i)) - zStar) -
            (jointTrajMk (xSeq (φ I₀)) (uSeq (φ I₀)) - zStar) by abel]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have hgi_lt : ddpGap P (cutSeq (φ i)) (xSeq (φ i)) (uSeq (φ i)) < ε := by
      calc ddpGap P (cutSeq (φ i)) (xSeq (φ i)) (uSeq (φ i))
          ≤ L * ‖jointTrajMk (xSeq (φ i)) (uSeq (φ i)) -
              jointTrajMk (xSeq (φ I₀)) (uSeq (φ I₀))‖ := hgap_le (by omega)
        _ ≤ L * (2 * δ) := mul_le_mul_of_nonneg_left (le_of_lt htri) hL_nonneg
        _ < (L + 1) * (2 * δ) := by nlinarith
        _ = ε := by dsimp only [δ]; field_simp [show L + 1 ≠ 0 by linarith]
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hgi_nonneg]
  have hcost_tendsto_opt :
      Tendsto (fun i ↦ P.totalCost (xSeq (φ i)) (uSeq (φ i))) atTop (𝓝 P.optimalValue) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add hgap_tendsto)
      (fun i ↦ optimalValue_le_totalCost hsm (hfwd (φ i)).isFeasibleTrajectory) fun i ↦ ?_
    linarith [(thm_near_optimality_gap_of_subgrad hcopp (hcut (φ i)) (hfwd (φ i))).2]
  have hcost_tendsto_zStar :
      Tendsto (fun i ↦ P.totalCost (xSeq (φ i)) (uSeq (φ i))) atTop
        (𝓝 (P.totalCost (jointTrajState zStar) (jointTrajControl zStar))) := by
    simpa only [Function.comp_def, jointTrajState_mk_eq, jointTrajControl_mk_eq] using
      (continuous_totalCost_joint hsm).continuousAt.tendsto.comp htend
  have hzStar_opt : P.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar) :=
    (totalCost_eq_optimalValue_iff_isGlobalOptimalTrajectory hsm
      (P.mem_feasibleSetJoint_iff.1 hzStar_feas)).1
      (tendsto_nhds_unique hcost_tendsto_zStar hcost_tendsto_opt)
  exact ⟨hzStar_feas, hgap_tendsto, hzStar_opt, hcost_tendsto_opt⟩

/-- Along any convergent subsequence of a Clarke Algorithm 1 RDDP sequence, the limit is feasible
and globally optimal, the DDP gap converges to `0`, and costs converge to `P.optimalValue`. -/
theorem ddpGap_tendsto_zero_of_subseq_tendsto {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hrddp : IsRddpCoppSequence P cutSeq xSeq uSeq)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {zStar : JointTrajSpace d N}
    (htend : Tendsto (fun i ↦ jointTrajMk (xSeq (φ i)) (uSeq (φ i))) atTop (𝓝 zStar)) :
    zStar ∈ P.feasibleSetJoint ∧
      Tendsto (fun i ↦ ddpGap P (cutSeq (φ i)) (xSeq (φ i)) (uSeq (φ i))) atTop (𝓝 0) ∧
      P.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar) ∧
      Tendsto (fun i ↦ P.totalCost (xSeq (φ i)) (uSeq (φ i))) atTop (𝓝 P.optimalValue) :=
  let ⟨_, hsub⟩ := hrddp.isRddpCoppSubgradSequence hcopp hlip
  ddpGap_tendsto_zero_of_subseq_tendsto_of_subgrad hcopp hsub hφ htend

/-- **Theorem 2 (`thm:adrp_optimal`, Eq. `eq:convergence_condition`, bounded-subgradient form)**:
for any Algorithm 1 bounded-subgradient RDDP sequence on a COPP instance:
1. `ε_gap(x^{p*}, u^{p*}) → 0` as `p → ∞`,
2. `J_0(x^{p*}, u^{p*}) → J^*` as `p → ∞`,
3. for any global optimal trajectory `(x^*, u^*)`, `ε_gap(x^*, u^*) → 0` as `p → ∞`,
4. the historical best cost converges to `P.optimalValue`,
5. every accumulation point of `{(x^{p*}, u^{p*})}` is globally optimal, and
6. there exists a convergent subsequence whose limit is globally optimal. -/
theorem thm_adrp_optimal_of_subgrad {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) {C_V : Fin (N + 1) → ℝ}
    {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hrddp : IsRddpCoppSubgradSequence P C_V cutSeq xSeq uSeq) :
    Tendsto (fun p ↦ ddpGap P (cutSeq p) (xSeq p) (uSeq p)) atTop (𝓝 0) ∧
      Tendsto (fun p ↦ P.totalCost (xSeq p) (uSeq p)) atTop (𝓝 P.optimalValue) ∧
      (∀ xOpt uOpt, P.IsGlobalOptimalTrajectory xOpt uOpt →
        Tendsto (fun p ↦ ddpGap P (cutSeq p) xOpt uOpt) atTop (𝓝 0)) ∧
      Tendsto (historicalBestCost P xSeq uSeq) atTop (𝓝 P.optimalValue) ∧
      (∀ zStar : JointTrajSpace d N,
        MapClusterPt zStar atTop (fun p ↦ jointTrajMk (xSeq p) (uSeq p)) →
          P.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar)) ∧
      ∃ zStar : JointTrajSpace d N, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i ↦ jointTrajMk (xSeq (φ i)) (uSeq (φ i))) atTop (𝓝 zStar) ∧
        P.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar) := by
  have hsm := hcopp.toHasSmoothCompactAssumptions
  rcases isRddpCoppSubgradSequence_iff.1 hrddp with ⟨_, hcut, _, _, hfwd, _⟩
  have hmem : ∀ p, jointTrajMk (xSeq p) (uSeq p) ∈ P.feasibleSetJoint := fun p ↦ by
    rw [P.mem_feasibleSetJoint_iff, jointTrajState_mk_eq, jointTrajControl_mk_eq]
    exact (hfwd p).isFeasibleTrajectory
  rcases (isCompact_feasibleSetJoint hsm).tendsto_subseq hmem with
    ⟨zStar₀, _, φ₀, hφ₀, htend₀⟩
  have hsub₀ := ddpGap_tendsto_zero_of_subseq_tendsto_of_subgrad hcopp hrddp hφ₀ htend₀
  have hgap_nonneg : ∀ p, 0 ≤ ddpGap P (cutSeq p) (xSeq p) (uSeq p) := fun p ↦
    ddpGap_nonneg_of_forwardTrialPass_of_subgrad (hcut p) (hfwd p)
  have hgap_tendsto :
      Tendsto (fun p ↦ ddpGap P (cutSeq p) (xSeq p) (uSeq p)) atTop (𝓝 0) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    rcases hnot with ⟨ε, hε, hfreq⟩
    have hfreq' : ∀ N₀, ∃ p ≥ N₀, ε ≤ ddpGap P (cutSeq p) (xSeq p) (uSeq p) := fun N₀ ↦ by
      rcases hfreq N₀ with ⟨p, hp, hdist⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hgap_nonneg p)] at hdist
      exact ⟨p, hp, hdist⟩
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq' 0))
      fun _ prev ↦ Classical.choose (hfreq' (prev + 1))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
      (Classical.choose_spec (hfreq' (ψ m + 1))).1
    have hψ_ge : ∀ m, ε ≤ ddpGap P (cutSeq (ψ m)) (xSeq (ψ m)) (uSeq (ψ m)) := fun m ↦ by
      cases m with
      | zero => exact (Classical.choose_spec (hfreq' 0)).2
      | succ m => exact (Classical.choose_spec (hfreq' (ψ m + 1))).2
    rcases (isCompact_feasibleSetJoint hsm).tendsto_subseq (fun m ↦ hmem (ψ m)) with
      ⟨_, _, α, hα, htend⟩
    have hgap_sub :=
      (ddpGap_tendsto_zero_of_subseq_tendsto_of_subgrad hcopp hrddp (hψ_mono.comp hα) htend).2.1
    linarith [ge_of_tendsto hgap_sub (Filter.Eventually.of_forall fun i ↦ hψ_ge (α i))]
  have hcost_tendsto :
      Tendsto (fun p ↦ P.totalCost (xSeq p) (uSeq p)) atTop (𝓝 P.optimalValue) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add hgap_tendsto)
      (fun p ↦ optimalValue_le_totalCost hsm (hfwd p).isFeasibleTrajectory) fun p ↦ ?_
    linarith [(thm_near_optimality_gap_of_subgrad hcopp (hcut p) (hfwd p)).2]
  have hmoreover : ∀ xOpt uOpt, P.IsGlobalOptimalTrajectory xOpt uOpt →
      Tendsto (fun p ↦ ddpGap P (cutSeq p) xOpt uOpt) atTop (𝓝 0) := by
    intro xOpt uOpt hopt
    have hfeasOpt := ((P.isGlobalOptimalTrajectory_iff xOpt uOpt).1 hopt).1
    have hcostOpt := (totalCost_eq_optimalValue_iff_isGlobalOptimalTrajectory hsm hfeasOpt).2 hopt
    have hx0Opt : xOpt 0 ∈ P.backwardReachableSet 0 ∩ P.initSet :=
      ⟨hfeasOpt.mem_backwardReachableSet P 0,
        ((P.isFeasibleTrajectory_iff xOpt uOpt).1 hfeasOpt).2.2.2.1⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgap_tendsto
      (fun p ↦ ddpGap_nonneg_of_isFeasibleTrajectory_of_subgrad hcopp (hcut p) hfeasOpt) fun p ↦ ?_
    have hmin0 := (isForwardTrialPass_iff.1 (hfwd p)).2.1 (xOpt 0) hx0Opt
    have hopt_le := optimalValue_le_totalCost hsm (hfwd p).isFeasibleTrajectory
    rw [ddpGap_apply, ddpGap_apply, hcostOpt]; linarith
  have hhist : Tendsto (historicalBestCost P xSeq uSeq) atTop (𝓝 P.optimalValue) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcost_tendsto
      (fun p ↦ optimalValue_le_historicalBestCost hsm fun q _ ↦ (hfwd q).isFeasibleTrajectory)
      (fun p ↦ historicalBestCost_le_totalCost P xSeq uSeq le_rfl)
  have hcluster : ∀ zStar : JointTrajSpace d N,
      MapClusterPt zStar atTop (fun p ↦ jointTrajMk (xSeq p) (uSeq p)) →
        P.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar) := by
    intro zStar hacc
    rcases hacc.tendsto_subseq with ⟨φ, hφ, htend⟩
    exact (ddpGap_tendsto_zero_of_subseq_tendsto_of_subgrad hcopp hrddp hφ htend).2.2.1
  exact ⟨hgap_tendsto, hcost_tendsto, hmoreover, hhist, hcluster,
    ⟨zStar₀, φ₀, hφ₀, htend₀, hsub₀.2.2.1⟩⟩

/-- **Theorem 2 (`thm:adrp_optimal`, Eq. `eq:convergence_condition`)**: for any Algorithm 1 RDDP
sequence on a COPP instance satisfying `HasLipschitzControlBounds P`:
1. `ε_gap(x^{p*}, u^{p*}) → 0` as `p → ∞`,
2. `J_0(x^{p*}, u^{p*}) → J^*` as `p → ∞`,
3. for any global optimal trajectory `(x^*, u^*)`, `ε_gap(x^*, u^*) → 0` as `p → ∞`,
4. the historical best cost converges to `P.optimalValue`,
5. every accumulation point of `{(x^{p*}, u^{p*})}` is a globally optimal solution of `P`, and
6. there exists a convergent subsequence whose limit is a globally optimal solution of `P`. -/
theorem thm_adrp_optimal {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hrddp : IsRddpCoppSequence P cutSeq xSeq uSeq) :
    Tendsto (fun p ↦ ddpGap P (cutSeq p) (xSeq p) (uSeq p)) atTop (𝓝 0) ∧
      Tendsto (fun p ↦ P.totalCost (xSeq p) (uSeq p)) atTop (𝓝 P.optimalValue) ∧
      (∀ xOpt uOpt, P.IsGlobalOptimalTrajectory xOpt uOpt →
        Tendsto (fun p ↦ ddpGap P (cutSeq p) xOpt uOpt) atTop (𝓝 0)) ∧
      Tendsto (historicalBestCost P xSeq uSeq) atTop (𝓝 P.optimalValue) ∧
      (∀ zStar : JointTrajSpace d N,
        MapClusterPt zStar atTop (fun p ↦ jointTrajMk (xSeq p) (uSeq p)) →
          P.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar)) ∧
      ∃ zStar : JointTrajSpace d N, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i ↦ jointTrajMk (xSeq (φ i)) (uSeq (φ i))) atTop (𝓝 zStar) ∧
        P.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar) :=
  let ⟨_, hsub⟩ := hrddp.isRddpCoppSubgradSequence hcopp hlip
  thm_adrp_optimal_of_subgrad hcopp hsub

/-- Explicit epsilon-threshold form of Eq. (`eq:convergence_condition`): for every `ε > 0` and
every starting index `N₀`, there exists a loop `p ≥ N₀` whose DDP optimality gap is `< ε`. -/
theorem exists_ge_ddpGap_lt {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hrddp : IsRddpCoppSequence P cutSeq xSeq uSeq) {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ p ≥ N₀, ddpGap P (cutSeq p) (xSeq p) (uSeq p) < ε := by
  rcases isRddpCoppSequence_iff.1 hrddp with ⟨hcut, hfwd, _, _⟩
  rcases (Metric.tendsto_atTop.1 (thm_adrp_optimal hcopp hlip hrddp).1) ε hε with ⟨I₀, hI₀⟩
  let p : ℕ := max I₀ N₀
  have hnonneg := ddpGap_nonneg_of_forwardTrialPass hcopp hlip (hcut p) (hfwd p)
  exact ⟨p, le_max_right I₀ N₀, by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using hI₀ p (le_max_left I₀ N₀)⟩

/-- Finite-iteration stopping lemma for Theorem 3 Part 1 (`document.tex:1166`) along any
Algorithm 1 bounded-subgradient RDDP sequence: given any feasible trajectory `(x0, u0)` and
`ε > 0`, there exists a finite loop `p` and a feasible trajectory `(x', u')` (equal to `(x0, u0)`
when `(x0, u0)` is already optimal, or the forward trial `(xSeq p, uSeq p)` otherwise) with
`0 ≤ ddpGap P (cutSeq p) x' u' ≤ ε`, `P.totalCost x' u' - P.optimalValue ≤ ddpGap ...`, and
monotone cost decrease `P.totalCost x' u' ≤ P.totalCost x0 u0`. -/
theorem exists_rddp_ddpGap_le_and_cost_le_of_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    {C_V : Fin (N + 1) → ℝ} {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hrddp : IsRddpCoppSubgradSequence P C_V cutSeq xSeq uSeq)
    {x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u0 : Fin N → ℝ}
    (hfeas0 : P.IsFeasibleTrajectory x0 u0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ) (x' : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u' : Fin N → ℝ),
      P.IsFeasibleTrajectory x' u' ∧
        (IsForwardTrialPass P (cutSeq p) x' u' ∨ (x' = x0 ∧ u' = u0)) ∧
        0 ≤ ddpGap P (cutSeq p) x' u' ∧ ddpGap P (cutSeq p) x' u' ≤ ε ∧
        P.totalCost x' u' - P.optimalValue ≤ ddpGap P (cutSeq p) x' u' ∧
        P.totalCost x' u' ≤ P.totalCost x0 u0 := by
  have hsm := hcopp.toHasSmoothCompactAssumptions
  rcases isRddpCoppSubgradSequence_iff.1 hrddp with ⟨_, hcut, _, _, hfwd, _⟩
  rcases thm_adrp_optimal_of_subgrad hcopp hrddp with ⟨hgap, _, hmore, _, _, _⟩
  by_cases hopt0 : P.totalCost x0 u0 = P.optimalValue
  · have hglobal0 := (totalCost_eq_optimalValue_iff_isGlobalOptimalTrajectory hsm hfeas0).1 hopt0
    rcases (Metric.tendsto_atTop.1 (hmore x0 u0 hglobal0)) ε hε with ⟨p, hp⟩
    have hnonneg := ddpGap_nonneg_of_isFeasibleTrajectory_of_subgrad hcopp (hcut p) hfeas0
    have hdist := hp p le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
    exact ⟨p, x0, u0, hfeas0, Or.inr ⟨rfl, rfl⟩, hnonneg, hdist.le, by linarith, le_rfl⟩
  · have hopt_lt : P.optimalValue < P.totalCost x0 u0 :=
      lt_of_le_of_ne (optimalValue_le_totalCost hsm hfeas0) (Ne.symm hopt0)
    rcases (Metric.tendsto_atTop.1 hgap) (min ε (P.totalCost x0 u0 - P.optimalValue))
        (lt_min hε (sub_pos.2 hopt_lt)) with ⟨p, hp⟩
    have hnonneg := ddpGap_nonneg_of_forwardTrialPass_of_subgrad (hcut p) (hfwd p)
    have hdist := hp p le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
    have hthm1 := (thm_near_optimality_gap_of_subgrad hcopp (hcut p) (hfwd p)).2
    exact ⟨p, xSeq p, uSeq p, (hfwd p).isFeasibleTrajectory, Or.inl (hfwd p), hnonneg,
      hdist.le.trans (min_le_left _ _), hthm1,
      by linarith [hdist.le.trans (min_le_right ε (P.totalCost x0 u0 - P.optimalValue))]⟩

/-- Finite-iteration stopping lemma for Theorem 3 Part 1 (`document.tex:1166`): given any
feasible trajectory `(x0, u0)` of COPP `P` and `ε > 0`, there exist a valid Clarke cut pass `C`
and a feasible trajectory `(x', u')` with `0 ≤ ddpGap P C x' u' ≤ ε` and
`P.totalCost x' u' ≤ P.totalCost x0 u0`. -/
theorem exists_cutPass_ddpGap_le_and_cost_le {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    (hlip : HasLipschitzControlBounds P)
    {x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u0 : Fin N → ℝ}
    (hfeas0 : P.IsFeasibleTrajectory x0 u0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : RddpCutPass d N) (x' : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u' : Fin N → ℝ),
      IsClarkeCutPass P C ∧ P.IsFeasibleTrajectory x' u' ∧
        (IsForwardTrialPass P C x' u' ∨ (x' = x0 ∧ u' = u0)) ∧
        0 ≤ ddpGap P C x' u' ∧ ddpGap P C x' u' ≤ ε ∧
        P.totalCost x' u' - P.optimalValue ≤ ddpGap P C x' u' ∧
        P.totalCost x' u' ≤ P.totalCost x0 u0 := by
  rcases exists_rddpCoppSequence_of_isCOPP hcopp hlip with ⟨cutSeq, xSeq, uSeq, hrddp⟩
  rcases hrddp.isRddpCoppSubgradSequence hcopp hlip with ⟨_, hsub⟩
  rcases exists_rddp_ddpGap_le_and_cost_le_of_subgrad hcopp hsub hfeas0 hε with
    ⟨p, x', u', hfeas', hor, hnn, hle, hgap_opt, hcost⟩
  exact ⟨cutSeq p, x', u', (isRddpCoppSequence_iff.1 hrddp).1 p, hfeas', hor, hnn, hle,
    hgap_opt, hcost⟩

end Theorem2Convergence

/-! ### 6. Section 5.1.3: COPP2 Bidirectional RDDP Convergence (`subsec:ardp_copp2`) -/

section BidirectionalRddp

/-- Every forward trial trajectory lies in the bidirectional reachable set
`P.bidirectionalReachableSet k` at every stage `k : Fin (N + 1)`. -/
theorem IsForwardTrialPass.mem_bidirectionalReachableSet {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {C : RddpCutPass d N}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (h : IsForwardTrialPass P C x u) (k : Fin (N + 1)) : x k ∈ P.bidirectionalReachableSet k :=
  h.isFeasibleTrajectory.mem_bidirectionalReachableSet P k

/-- Predicate characterizing a bounded-subgradient RDDP sequence whose cut-generation sample
sets lie inside the bidirectional reachable sets `P.bidirectionalReachableSet k.castSucc`. -/
def IsBidirectionalRddpSubgradSequence {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (C_V : Fin (N + 1) → ℝ) (cutSeq : ℕ → RddpCutPass d N)
    (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uSeq : ℕ → Fin N → ℝ) : Prop :=
  IsRddpCoppSubgradSequence P C_V cutSeq xSeq uSeq ∧
    ∀ p : ℕ, ∀ k : Fin N,
      ((cutSeq p).sampleSet k : Set (EuclideanSpace ℝ (Fin d))) ⊆
        P.bidirectionalReachableSet k.castSucc

theorem isBidirectionalRddpSubgradSequence_def {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} (P : OppProgram d N ιf ιh) (C_V : Fin (N + 1) → ℝ)
    (cutSeq : ℕ → RddpCutPass d N) (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uSeq : ℕ → Fin N → ℝ) :
    IsBidirectionalRddpSubgradSequence P C_V cutSeq xSeq uSeq =
      (IsRddpCoppSubgradSequence P C_V cutSeq xSeq uSeq ∧
        ∀ p : ℕ, ∀ k : Fin N,
          ((cutSeq p).sampleSet k : Set (EuclideanSpace ℝ (Fin d))) ⊆
            P.bidirectionalReachableSet k.castSucc) := by rfl

@[simp, grind =] theorem isBidirectionalRddpSubgradSequence_iff {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {C_V : Fin (N + 1) → ℝ}
    {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ} :
    IsBidirectionalRddpSubgradSequence P C_V cutSeq xSeq uSeq ↔
      IsRddpCoppSubgradSequence P C_V cutSeq xSeq uSeq ∧
        ∀ p : ℕ, ∀ k : Fin N,
          ((cutSeq p).sampleSet k : Set (EuclideanSpace ℝ (Fin d))) ⊆
            P.bidirectionalReachableSet k.castSucc :=
  Iff.rfl

/-- Predicate characterizing an RDDP sequence whose cut-generation sample sets are drawn inside
the bidirectional reachable sets `P.bidirectionalReachableSet k.castSucc` (Section 5.1.1 &
Section 5.1.3, `document.tex:492, 660, 690–693`). -/
def IsBidirectionalRddpSequence {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (cutSeq : ℕ → RddpCutPass d N)
    (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uSeq : ℕ → Fin N → ℝ) : Prop :=
  IsRddpCoppSequence P cutSeq xSeq uSeq ∧
    ∀ p : ℕ, ∀ k : Fin N,
      ((cutSeq p).sampleSet k : Set (EuclideanSpace ℝ (Fin d))) ⊆
        P.bidirectionalReachableSet k.castSucc

theorem isBidirectionalRddpSequence_def {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (cutSeq : ℕ → RddpCutPass d N)
    (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uSeq : ℕ → Fin N → ℝ) :
    IsBidirectionalRddpSequence P cutSeq xSeq uSeq =
      (IsRddpCoppSequence P cutSeq xSeq uSeq ∧
        ∀ p : ℕ, ∀ k : Fin N,
          ((cutSeq p).sampleSet k : Set (EuclideanSpace ℝ (Fin d))) ⊆
            P.bidirectionalReachableSet k.castSucc) := by rfl

@[simp, grind =] theorem isBidirectionalRddpSequence_iff {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ} :
    IsBidirectionalRddpSequence P cutSeq xSeq uSeq ↔
      IsRddpCoppSequence P cutSeq xSeq uSeq ∧
        ∀ p : ℕ, ∀ k : Fin N,
          ((cutSeq p).sampleSet k : Set (EuclideanSpace ℝ (Fin d))) ⊆
            P.bidirectionalReachableSet k.castSucc :=
  Iff.rfl

/-- Every stage sample set in a bidirectional RDDP sequence stays inside
`P.bidirectionalReachableSet k.castSucc`. -/
theorem IsBidirectionalRddpSequence.sampleSet_subset_bidirectional {d N : ℕ}
    {ιf : Fin N → Type*} {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh}
    {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hbi : IsBidirectionalRddpSequence P cutSeq xSeq uSeq) (p : ℕ) (k : Fin N) :
    ((cutSeq p).sampleSet k : Set (EuclideanSpace ℝ (Fin d))) ⊆
      P.bidirectionalReachableSet k.castSucc :=
  (isBidirectionalRddpSequence_iff.1 hbi).2 p k

/-- Every `IsBidirectionalRddpSequence` induces an `IsBidirectionalRddpSubgradSequence`. -/
theorem IsBidirectionalRddpSequence.isBidirectionalRddpSubgradSequence {d N : ℕ}
    {ιf : Fin N → Type*} {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh}
    (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P) {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hbi : IsBidirectionalRddpSequence P cutSeq xSeq uSeq) :
    ∃ C_V : Fin (N + 1) → ℝ, IsBidirectionalRddpSubgradSequence P C_V cutSeq xSeq uSeq :=
  let ⟨C_V, hsub⟩ := (isBidirectionalRddpSequence_iff.1 hbi).1.isRddpCoppSubgradSequence hcopp hlip
  ⟨C_V, isBidirectionalRddpSubgradSequence_iff.2 ⟨hsub, (isBidirectionalRddpSequence_iff.1 hbi).2⟩⟩

/-- When an RDDP sequence starts with initial samples in `P.bidirectionalReachableSet` and updates
by inserting each forward trial state, all subsequent sample sets remain inside
`P.bidirectionalReachableSet`. -/
theorem isBidirectionalRddpSequence_of_insert {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hrddp : IsRddpCoppSequence P cutSeq xSeq uSeq)
    (hinit : ∀ k : Fin N, ((cutSeq 0).sampleSet k : Set (EuclideanSpace ℝ (Fin d))) ⊆
      P.bidirectionalReachableSet k.castSucc)
    (hins : ∀ p : ℕ, ∀ k : Fin N,
      (cutSeq (p + 1)).sampleSet k = insert (xSeq p k.castSucc) ((cutSeq p).sampleSet k)) :
    IsBidirectionalRddpSequence P cutSeq xSeq uSeq := by
  refine isBidirectionalRddpSequence_iff.2 ⟨hrddp, fun p ↦ ?_⟩
  induction p with
  | zero => exact hinit
  | succ p ih =>
      intro k z hz
      rw [hins p k, Finset.coe_insert, Set.mem_insert_iff] at hz
      rcases hz with rfl | hz
      · exact ((isRddpCoppSequence_iff.1 hrddp).2.1 p).mem_bidirectionalReachableSet k.castSucc
      · exact ih k hz

/-- Existence of a bidirectional RDDP sequence starting from any nonempty initial sample sets
contained in `P.bidirectionalReachableSet k.castSucc`. -/
theorem exists_bidirectionalRddpSequence {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    (S₀ : (k : Fin N) → Finset (EuclideanSpace ℝ (Fin d)))
    (hne : ∀ k : Fin N, (S₀ k).Nonempty)
    (hsub : ∀ k : Fin N,
      (S₀ k : Set (EuclideanSpace ℝ (Fin d))) ⊆ P.bidirectionalReachableSet k.castSucc) :
    ∃ cutSeq xSeq uSeq,
      IsBidirectionalRddpSequence P cutSeq xSeq uSeq ∧
        ∀ k : Fin N, (cutSeq 0).sampleSet k = S₀ k := by
  rcases exists_rddpCoppSequence hcopp hlip S₀ hne
      (fun k ↦ (hsub k).trans (P.bidirectionalReachableSet_subset_backwardReachableSet k.castSucc))
      with ⟨cutSeq, xSeq, uSeq, hrddp, h0, hins⟩
  exact ⟨cutSeq, xSeq, uSeq,
    isBidirectionalRddpSequence_of_insert hrddp (fun k ↦ by rw [h0 k]; exact hsub k) hins, h0⟩

/-- Existence of a bidirectional RDDP sequence for any feasible COPP instance satisfying
`HasLipschitzControlBounds P`. -/
theorem exists_bidirectionalRddpSequence_of_isCOPP {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    (hlip : HasLipschitzControlBounds P) :
    ∃ cutSeq xSeq uSeq, IsBidirectionalRddpSequence P cutSeq xSeq uSeq := by
  rcases hcopp.feasible with ⟨x₀, u₀, hf₀⟩
  rcases exists_bidirectionalRddpSequence hcopp hlip (fun k ↦ {x₀ k.castSucc})
      (fun _ ↦ Finset.singleton_nonempty _) (fun k z hz ↦ by
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz
        exact hz ▸ hf₀.mem_bidirectionalReachableSet P k.castSucc) with ⟨cutSeq, xSeq, uSeq, hbi, _⟩
  exact ⟨cutSeq, xSeq, uSeq, hbi⟩

/-- Existence of a bidirectional bounded-subgradient RDDP sequence for any feasible COPP instance
satisfying `HasLipschitzControlBounds P`. -/
theorem exists_bidirectionalRddpSubgradSequence_of_isCOPP {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    (hlip : HasLipschitzControlBounds P) :
    ∃ C_V cutSeq xSeq uSeq, IsBidirectionalRddpSubgradSequence P C_V cutSeq xSeq uSeq := by
  rcases exists_bidirectionalRddpSequence_of_isCOPP hcopp hlip with ⟨cutSeq, xSeq, uSeq, hbi⟩
  rcases hbi.isBidirectionalRddpSubgradSequence hcopp hlip with ⟨C_V, hsub⟩
  exact ⟨C_V, cutSeq, xSeq, uSeq, hsub⟩

/-- **Section 5.1.3 (`subsec:ardp_copp2`, bounded-subgradient form)**: full v2 global optimality
convergence of bidirectional bounded-subgradient RDDP with respect to the original COPP `P`. -/
theorem copp2_bidirectional_rddp_optimal_of_subgrad {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    {C_V : Fin (N + 1) → ℝ} {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hbi : IsBidirectionalRddpSubgradSequence P C_V cutSeq xSeq uSeq) :
    (∀ p : ℕ, ∀ k : Fin (N + 1), xSeq p k ∈ P.bidirectionalReachableSet k) ∧
      Tendsto (fun p ↦ ddpGap P (cutSeq p) (xSeq p) (uSeq p)) atTop (𝓝 0) ∧
      Tendsto (fun p ↦ P.totalCost (xSeq p) (uSeq p)) atTop (𝓝 P.optimalValue) ∧
      (∀ xOpt uOpt, P.IsGlobalOptimalTrajectory xOpt uOpt →
        Tendsto (fun p ↦ ddpGap P (cutSeq p) xOpt uOpt) atTop (𝓝 0)) ∧
      Tendsto (historicalBestCost P xSeq uSeq) atTop (𝓝 P.optimalValue) ∧
      (∀ zStar : JointTrajSpace d N,
        MapClusterPt zStar atTop (fun p ↦ jointTrajMk (xSeq p) (uSeq p)) →
          P.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar) ∧
          (∀ k : Fin (N + 1), jointTrajState zStar k ∈ P.bidirectionalReachableSet k) ∧
          ∀ x' u', P.IsFeasibleTrajectory x' u' →
            (∀ k : Fin (N + 1), x' k ∈ P.bidirectionalReachableSet k) →
            P.totalCost (jointTrajState zStar) (jointTrajControl zStar) ≤ P.totalCost x' u') ∧
      ∃ zStar : JointTrajSpace d N, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i ↦ jointTrajMk (xSeq (φ i)) (uSeq (φ i))) atTop (𝓝 zStar) ∧
        P.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar) := by
  have hrddp := (isBidirectionalRddpSubgradSequence_iff.1 hbi).1
  rcases thm_adrp_optimal_of_subgrad hcopp hrddp with ⟨hgap, hcost, hmore, hhist, hcluster, hsub⟩
  refine ⟨fun p k ↦
      ((isRddpCoppSubgradSequence_iff.1 hrddp).2.2.2.2.1 p).mem_bidirectionalReachableSet k,
    hgap, hcost, hmore, hhist, fun zStar hacc ↦ ?_, hsub⟩
  have hopt := hcluster zStar hacc
  have hrestr := (isGlobalOptimalTrajectory_iff_restrict_bidirectionalReachableSet P
    (jointTrajState zStar) (jointTrajControl zStar)).2 hopt
  exact ⟨hopt, hrestr.2.1, hrestr.2.2⟩

/-- **Section 5.1.3 (`subsec:ardp_copp2`, `document.tex:690–693`)**: global optimality convergence
of bidirectional RDDP (in particular COPP2 with exact interval bidirectional reachable sets)
with respect to the original COPP problem `P`. Every trial trajectory and accumulation point lies
in `P.bidirectionalReachableSet`, the full DDP gap converges to `0` (`liminf = 0`), the trial
costs and historical best cost converge to `P.optimalValue`, `ddpGap` vanishes at every global
optimum, and every accumulation point is globally optimal for both `P` and the
bidirectional-restricted problem. -/
theorem copp2_bidirectional_rddp_optimal {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (hlip : HasLipschitzControlBounds P)
    {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hbi : IsBidirectionalRddpSequence P cutSeq xSeq uSeq) :
    (∀ p : ℕ, ∀ k : Fin (N + 1), xSeq p k ∈ P.bidirectionalReachableSet k) ∧
      Filter.liminf (fun p ↦ ddpGap P (cutSeq p) (xSeq p) (uSeq p)) atTop = 0 ∧
      Tendsto (historicalBestCost P xSeq uSeq) atTop (𝓝 P.optimalValue) ∧
      (Tendsto (fun p ↦ ddpGap P (cutSeq p) (xSeq p) (uSeq p)) atTop (𝓝 0) ∧
        Tendsto (fun p ↦ P.totalCost (xSeq p) (uSeq p)) atTop (𝓝 P.optimalValue) ∧
        (∀ xOpt uOpt, P.IsGlobalOptimalTrajectory xOpt uOpt →
          Tendsto (fun p ↦ ddpGap P (cutSeq p) xOpt uOpt) atTop (𝓝 0)) ∧
        ∀ zStar : JointTrajSpace d N,
          MapClusterPt zStar atTop (fun p ↦ jointTrajMk (xSeq p) (uSeq p)) →
            P.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar) ∧
            (∀ k : Fin (N + 1), jointTrajState zStar k ∈ P.bidirectionalReachableSet k) ∧
            ∀ x' u', P.IsFeasibleTrajectory x' u' →
              (∀ k : Fin (N + 1), x' k ∈ P.bidirectionalReachableSet k) →
              P.totalCost (jointTrajState zStar) (jointTrajControl zStar) ≤ P.totalCost x' u') ∧
      ∃ zStar : JointTrajSpace d N, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i ↦ jointTrajMk (xSeq (φ i)) (uSeq (φ i))) atTop (𝓝 zStar) ∧
        P.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar) := by
  rcases hbi.isBidirectionalRddpSubgradSequence hcopp hlip with ⟨_, hbisub⟩
  rcases copp2_bidirectional_rddp_optimal_of_subgrad hcopp hbisub with
    ⟨hreach, hgap, hcost, hmore, hhist, hcluster, hsub⟩
  exact ⟨hreach, hgap.liminf_eq, hhist, ⟨hgap, hcost, hmore, hcluster⟩, hsub⟩

end BidirectionalRddp

end Papers.arxiv_2605_19089

end
