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

public import Papers.arxiv_2606_04845.SSPReductions
public import Papers.arxiv_2606_04845.TabularHausdorff
public import Papers.arxiv_2606_04845.UnboundedImproperLikelihood

/-!
# Example 1 (`2`-State Deterministic SSP) and Joint Non-Vacuity Verification

Formalization of Example 1 (`\label{ex:2dmdp}`, Figure 1 `\label{fig:2dmdp}`) from Section 4.3 of
`arXiv:2606.04845v1` under standard Lean axioms, instantiating the full main-theorem pipeline on
a canonical non-degenerate intended-domain SSP with both proper and improper policies:

- `Papers.«arxiv-2606.04845».twoStateMDP`, `Papers.«arxiv-2606.04845».twoStateTabularQ`,
  `Papers.«arxiv-2606.04845».twoStateD1`, `Papers.«arxiv-2606.04845».twoStateD2`: 2-state
  deterministic SSP (`s^1`, goal `s^2 = s^g`), tabular coordinates `θ = (θ₁, θ₂)`, partial
  dataset `\mathcal{D}_1`, and complete dataset `\mathcal{D}_2`.
- `Papers.«arxiv-2606.04845».twoStateOptQ_eq`,
  `Papers.«arxiv-2606.04845».twoState_maxReachVec_eq`: exact `Q^*(s^1, a^1) = -2`,
  `Q^*(s^1, a^2) = -1`, `Q^*(s^2, a^g) = 0` and maximum reachability vector `u = (1, 0)`.
- `Papers.«arxiv-2606.04845».twoState_hausdorff_nonvacuous`,
  `Papers.«arxiv-2606.04845».twoState_gaussianMixture_nonvacuous`,
  `Papers.«arxiv-2606.04845».twoState_unboundedLikelihood_nonvacuous`: simultaneous joint
  non-vacuity checks across Theorems 1, 3, and 4, Corollary 2, Proposition 1, and Lemmas 1–2.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Module Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Real

namespace Papers.arxiv_2606_04845

section Example1TwoStateMDP

/-- **Example 1 (`\label{ex:2dmdp}`, Figure 1 `\label{fig:2dmdp}`)**:
2-state deterministic MDP with `\mathcal{S} = \{0, 1\}` (`s^1, s^2`, goal `s^g = 1`),
`\mathcal{A}_{s^1} = \{a^1, a^2\}` (`0, 1`), absorbing action `a^g = 2` at `s^2`, deterministic
transitions `0 --(a^1)--> 0`, `0 --(a^2)--> 1`, `1 --(a^g)--> 1`, and rewards `r^1 = r^2 = -1`. -/
def twoStateMDP : FiniteMDP (Fin 2) (Fin 3) where
  admissible s := match s with
    | 0 => {0, 1}
    | 1 => {2}
  nonempty_admissible s := by fin_cases s <;> decide
  trans s a := match s, a with
    | 0, 0 => PMF.pure 0
    | 0, 1 => PMF.pure 1
    | _, _ => PMF.pure 1
  reward s _ := match s with
    | 0 => Measure.dirac (-1)
    | 1 => Measure.dirac 0
  reward_isProb s _ := by fin_cases s <;> infer_instance
  reward_integrable s _ := by
    fin_cases s <;> exact integrable_dirac (f := (id : ℝ → ℝ)) (by simp)
  init := PMF.pure 0

lemma twoStateMDP_isSSP : twoStateMDP.IsSSP 1 2 where
  admissible_goal := rfl
  trans_goal := rfl
  reward_goal := rfl
  unique_goal s' hadm _ _ := by
    fin_cases s'
    · exfalso
      have hm : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) := hadm ▸ (by decide)
      simp at hm
    · rfl

/-- Proper deterministic policy `\mu(s^1) = a^2, \mu(s^2) = a^g`. -/
def twoStateProperPolicy : Fin 2 → Fin 3
  | 0 => 1
  | 1 => 2

/-- Improper deterministic policy `\phi(s^1) = a^1, \phi(s^2) = a^g`. -/
def twoStateImproperPolicy : Fin 2 → Fin 3
  | 0 => 0
  | 1 => 2

lemma isProperDetPolicy_twoStateProperPolicy :
    twoStateMDP.IsProperDetPolicy 1 twoStateProperPolicy := by
  refine ⟨fun s ↦ by fin_cases s <;> decide,
    fun s₀ ↦ tendsto_atTop_of_eventually_const (i₀ := 1) fun t ht ↦ ?_⟩
  have h1 : (twoStateMDP.stateKernel (detPolicy twoStateProperPolicy) ^ 1) s₀ {1} = 1 := by
    rw [pow_one, FiniteMDP.stateKernel_detPolicy_apply_singleton]
    fin_cases s₀ <;> simp [twoStateMDP, twoStateProperPolicy, PMF.pure_apply]
  have hle := twoStateMDP_isSSP.stateKernel_pow_goal_le_of_le
    ((twoStateMDP.isAdmissiblePolicy_detPolicy_iff twoStateProperPolicy).2
      (fun s ↦ by fin_cases s <;> decide)) ht s₀
  rw [h1] at hle
  simp [le_antisymm prob_le_one hle]

private lemma twoStateImproper_kernel_pow_zero_apply (t : ℕ) :
    (twoStateMDP.stateKernel (detPolicy twoStateImproperPolicy) ^ t) 0 {0} = 1 := by
  have h00 : twoStateMDP.trans 0 (twoStateImproperPolicy 0) 0 = 1 := by
    simp [twoStateMDP, twoStateImproperPolicy, PMF.pure_apply]
  have h01 : twoStateMDP.trans 0 (twoStateImproperPolicy 0) 1 = 0 := by
    simp [twoStateMDP, twoStateImproperPolicy, PMF.pure_apply]
  induction t with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _)]
    rfl
  | succ t ih =>
    rw [add_comm t 1, Kernel.pow_add_apply_singleton, tsum_fintype, pow_one, Fin.sum_univ_two,
      FiniteMDP.stateKernel_detPolicy_apply_singleton,
      FiniteMDP.stateKernel_detPolicy_apply_singleton, h00, h01, one_mul, zero_mul, add_zero, ih]

private lemma twoStateImproper_kernel_pow_one_apply (t : ℕ) :
    (twoStateMDP.stateKernel (detPolicy twoStateImproperPolicy) ^ t) 0 {1} = 0 := by
  have h00 : twoStateMDP.trans 0 (twoStateImproperPolicy 0) 0 = 1 := by
    simp [twoStateMDP, twoStateImproperPolicy, PMF.pure_apply]
  have h01 : twoStateMDP.trans 0 (twoStateImproperPolicy 0) 1 = 0 := by
    simp [twoStateMDP, twoStateImproperPolicy, PMF.pure_apply]
  induction t with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  | succ t ih =>
    rw [add_comm t 1, Kernel.pow_add_apply_singleton, tsum_fintype, pow_one, Fin.sum_univ_two,
      FiniteMDP.stateKernel_detPolicy_apply_singleton,
      FiniteMDP.stateKernel_detPolicy_apply_singleton, h00, h01, one_mul, zero_mul, add_zero, ih]

private lemma twoStateImproper_kernel_pow_eq_dirac (t : ℕ) :
    (twoStateMDP.stateKernel (detPolicy twoStateImproperPolicy) ^ t) 0 = Measure.dirac 0 := by
  refine Measure.ext_of_singleton fun s ↦ ?_
  match s with
  | 0 => rw [twoStateImproper_kernel_pow_zero_apply t]; simp
  | 1 => rw [twoStateImproper_kernel_pow_one_apply t]; simp

lemma isImproperDetPolicy_twoStateImproperPolicy :
    twoStateMDP.IsImproperDetPolicy 1 twoStateImproperPolicy := by
  refine ⟨fun s ↦ by fin_cases s <;> decide, fun hp ↦ ?_⟩
  have h1 : Tendsto (fun t ↦
      ((twoStateMDP.stateKernel (detPolicy twoStateImproperPolicy) ^ t) 0 {1}).toReal)
      atTop (𝓝 1) := hp.2 0
  have h0 : (fun t ↦
      ((twoStateMDP.stateKernel (detPolicy twoStateImproperPolicy) ^ t) 0 {1}).toReal) =
      fun _ ↦ 0 := by
    funext t
    rw [twoStateImproper_kernel_pow_eq_dirac t]
    simp
  rw [h0] at h1
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h1)

lemma isRecurrent_twoStateImproperPolicy :
    (twoStateMDP.stateKernel (detPolicy twoStateImproperPolicy)).IsRecurrent 0 := by
  rw [twoStateMDP.isRecurrent_iff_saHitProb_eq_one twoStateImproperPolicy 0,
    twoStateMDP.saHitProb_eq_sum_stateHitProb 0 (fun _ ↦ twoStateImproperPolicy) 0
      (twoStateImproperPolicy 0), Fin.sum_univ_two]
  simp only [twoStateImproperPolicy, twoStateMDP, PMF.pure_apply, Fin.isValue,
    ↓reduceIte, ENNReal.toReal_one, one_mul, one_ne_zero, ENNReal.toReal_zero, zero_mul,
    add_zero]
  refine le_antisymm (ciSup_le fun k ↦ twoStateMDP.stateHitWithin_le_one 0 _ k 1 0) ?_
  calc (1 : ℝ) = twoStateMDP.stateHitWithin 0 (fun _ ↦ twoStateImproperPolicy) 1 1 0 := by
        simp [FiniteMDP.stateHitWithin_succ]
    _ ≤ twoStateMDP.stateHitProb 0 (fun _ ↦ twoStateImproperPolicy) 1 0 :=
        le_ciSup ⟨1, Set.forall_mem_range.2 fun k ↦
          twoStateMDP.stateHitWithin_le_one 0 _ k 1 0⟩ 1

lemma twoStateMDP_hasAssumption2 : twoStateMDP.HasAssumption2 1 := by
  refine ⟨⟨twoStateProperPolicy, isProperDetPolicy_twoStateProperPolicy⟩, ?_⟩
  rintro μ ⟨hμ_adm, hμ_imp⟩
  have hμ0 : μ 0 = 0 := by
    have hm := hμ_adm 0
    simp only [twoStateMDP, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h0 | h1
    · exact h0
    · exfalso
      apply hμ_imp
      have hμ1 : μ 1 = 2 := by
        have hm1 : μ 1 ∈ ({2} : Finset (Fin 3)) := twoStateMDP_isSSP.admissible_goal ▸ hμ_adm 1
        exact Finset.mem_singleton.1 hm1
      have heq_pol : μ = twoStateProperPolicy := by
        funext s
        match s with
        | 0 => exact h1
        | 1 => exact hμ1
      rw [heq_pol]
      exact isProperDetPolicy_twoStateProperPolicy
  have hμ1 : μ 1 = 2 := by
    have hm1 : μ 1 ∈ ({2} : Finset (Fin 3)) := twoStateMDP_isSSP.admissible_goal ▸ hμ_adm 1
    exact Finset.mem_singleton.1 hm1
  have hμ_eq : μ = twoStateImproperPolicy := by
    funext s
    match s with
    | 0 => exact hμ0
    | 1 => exact hμ1
  refine ⟨0, ?_⟩
  have hret : ∀ T : ℕ, twoStateMDP.finiteHorizonDetReturn μ T 0 = -(T : ℝ) := by
    intro T
    change twoStateMDP.finiteHorizonReturn 1 (detPolicy μ) T 0 = -(T : ℝ)
    simp only [FiniteMDP.finiteHorizonReturn_def, hμ_eq, one_pow, one_mul]
    have hterm : ∀ t : ℕ, (∑ s' : Fin 2,
        ((twoStateMDP.stateKernel (detPolicy twoStateImproperPolicy) ^ t) 0 {s'}).toReal *
          ∑ a' : Fin 3, (detPolicy twoStateImproperPolicy s' a').toReal *
            twoStateMDP.meanReward s' a') = -1 := fun t ↦ by
      rw [Fin.sum_univ_two, twoStateImproper_kernel_pow_eq_dirac t,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp [detPolicy_apply, PMF.pure_apply, FiniteMDP.meanReward_def, twoStateMDP,
        twoStateImproperPolicy]
    simp_rw [hterm]
    simp
  change Tendsto (fun T : ℕ ↦ (twoStateMDP.finiteHorizonDetReturn μ T 0 : EReal)) atTop (𝓝 ⊥)
  simp_rw [hret]
  rw [EReal.tendsto_nhds_bot_iff_real]
  intro M
  refine eventually_atTop.2 ⟨Nat.ceil (-M) + 1, fun T hT ↦ ?_⟩
  have hle : -M ≤ (Nat.ceil (-M) : ℝ) := Nat.le_ceil (-M)
  have hT' : (Nat.ceil (-M) : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast hT
  have hlt : (-(T : ℝ) : EReal) < (M : EReal) := by
    rw [← EReal.coe_neg]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  exact hlt

/-- Index map from admissible pairs of `twoStateMDP` to `Fin 3`. -/
def twoStatePairToFin (p : twoStateMDP.AdmissiblePair) : Fin 3 :=
  match p.1 with
  | (0, 0) => 0
  | (0, 1) => 1
  | _ => 2

/-- Inverse map from `Fin 3` to admissible pairs of `twoStateMDP`. -/
def twoStateFinToPair (k : Fin 3) : twoStateMDP.AdmissiblePair :=
  match k with
  | 0 => ⟨(0, 0), by decide⟩
  | 1 => ⟨(0, 1), by decide⟩
  | 2 => ⟨(1, 2), by decide⟩

/-- Explicit tabular index bijection for `twoStateMDP` (`dΘ = 2`), indexing `(s^1, a^1) ↦ 0`,
`(s^1, a^2) ↦ 1`, and `(s^2, a^g) ↦ 2`. -/
def twoStateTabularQ : twoStateMDP.TabularQ 1 2 2 where
  ν :=
    { toFun := twoStatePairToFin
      invFun := twoStateFinToPair
      left_inv := by
        rintro ⟨⟨s, a⟩, ha⟩
        fin_cases s <;> fin_cases a
        · rfl
        · rfl
        · exfalso; simp [twoStateMDP] at ha
        · exfalso; simp [twoStateMDP] at ha
        · exfalso; simp [twoStateMDP] at ha
        · rfl
      right_inv := by
        intro k
        fin_cases k <;> rfl }
  ag_admissible := by decide
  ν_goal := rfl

lemma twoStateTabularQ_idx_00 (hs : (0 : Fin 2) ≠ 1) (ha : (0 : Fin 3) ∈ twoStateMDP.admissible 0) :
    twoStateTabularQ.idx hs ha = 0 :=
  Fin.ext rfl

lemma twoStateTabularQ_idx_01 (hs : (0 : Fin 2) ≠ 1) (ha : (1 : Fin 3) ∈ twoStateMDP.admissible 0) :
    twoStateTabularQ.idx hs ha = 1 :=
  Fin.ext rfl

lemma twoStateTabularQ_qVal_00 (θ : EuclideanSpace ℝ (Fin 2)) :
    twoStateTabularQ.qVal θ 0 0 = θ 0 := by
  rw [twoStateTabularQ.qVal_of_ne θ (by decide) (by decide), twoStateTabularQ_idx_00]

lemma twoStateTabularQ_qVal_01 (θ : EuclideanSpace ℝ (Fin 2)) :
    twoStateTabularQ.qVal θ 0 1 = θ 1 := by
  rw [twoStateTabularQ.qVal_of_ne θ (by decide) (by decide), twoStateTabularQ_idx_01]

/-- Optimal parameter `θ^* = (-2, -1)` for `twoStateMDP` (`ex:2dmdp`). -/
def twoStateOptTheta : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-2, -1]

theorem twoStateOptQ_eq :
    twoStateMDP.optSSPQValue twoStateMDP_isSSP twoStateMDP_hasAssumption2 0 0 = -2 ∧
      twoStateMDP.optSSPQValue twoStateMDP_isSSP twoStateMDP_hasAssumption2 0 1 = -1 ∧
      twoStateMDP.optSSPQValue twoStateMDP_isSSP twoStateMDP_hasAssumption2 1 2 = 0 := by
  let V₀ : Fin 2 → ℝ := fun s ↦ match s with
    | 0 => -1
    | 1 => 0
  have hmean0 : ∀ a', twoStateMDP.meanReward 0 a' = -1 := fun a' ↦ by
    rw [FiniteMDP.meanReward_def]
    simp [twoStateMDP]
  have hmean1 : ∀ a', twoStateMDP.meanReward 1 a' = 0 := fun a' ↦ by
    rw [FiniteMDP.meanReward_def]
    simp [twoStateMDP]
  have hV₀_fix : twoStateMDP.bellmanVOp 1 V₀ = V₀ := by
    ext s
    rw [FiniteMDP.bellmanVOp_apply]
    match s with
    | 0 =>
      have hq0 : twoStateMDP.bellmanQVal 1 V₀ 0 0 = -2 := by
        rw [FiniteMDP.bellmanQVal_def, hmean0, one_mul, Fin.sum_univ_two]
        simp [twoStateMDP, PMF.pure_apply, V₀]
        norm_num
      have hq1 : twoStateMDP.bellmanQVal 1 V₀ 0 1 = -1 := by
        rw [FiniteMDP.bellmanQVal_def, hmean0, one_mul, Fin.sum_univ_two]
        simp [twoStateMDP, PMF.pure_apply, V₀]
      refine le_antisymm ((finsetMax_le_iff _).2 fun a ha ↦ ?_) ?_
      · have ha01 : a = 0 ∨ a = 1 := by simpa [twoStateMDP] using ha
        rcases ha01 with rfl | rfl
        · rw [hq0]; change (-2 : ℝ) ≤ -1; norm_num
        · rw [hq1]
      · calc V₀ 0 = twoStateMDP.bellmanQVal 1 V₀ 0 1 := hq1.symm
          _ ≤ finsetMax (twoStateMDP.admissible 0) (twoStateMDP.nonempty_admissible 0)
              (twoStateMDP.bellmanQVal 1 V₀ 0) :=
            le_finsetMax_iff (twoStateMDP.nonempty_admissible 0) (by decide : (1 : Fin 3) ∈ _)
    | 1 =>
      have hq2 : twoStateMDP.bellmanQVal 1 V₀ 1 2 = 0 := by
        rw [FiniteMDP.bellmanQVal_def, hmean1, one_mul, Fin.sum_univ_two]
        simp [twoStateMDP, PMF.pure_apply, V₀]
      refine le_antisymm ((finsetMax_le_iff _).2 fun a ha ↦ ?_) ?_
      · have ha2 : a = 2 := by simpa [twoStateMDP] using ha
        subst ha2
        rw [hq2]
      · calc V₀ 1 = twoStateMDP.bellmanQVal 1 V₀ 1 2 := hq2.symm
          _ ≤ finsetMax (twoStateMDP.admissible 1) (twoStateMDP.nonempty_admissible 1)
              (twoStateMDP.bellmanQVal 1 V₀ 1) :=
            le_finsetMax_iff (twoStateMDP.nonempty_admissible 1) (by decide : (2 : Fin 3) ∈ _)
  obtain ⟨_, _, huniq⟩ := twoStateMDP.bellmanVOp_unique_fixedPoint twoStateMDP_isSSP
    twoStateMDP_hasAssumption2
  have hV_eq : twoStateMDP.optSSPValue twoStateMDP_isSSP twoStateMDP_hasAssumption2 = V₀ :=
    Subtype.ext_iff.1 ((huniq ⟨_, twoStateMDP.optSSPValue_goal twoStateMDP_isSSP
      twoStateMDP_hasAssumption2⟩ (twoStateMDP.bellmanVOp_optSSPValue twoStateMDP_isSSP
      twoStateMDP_hasAssumption2)).trans (huniq ⟨V₀, rfl⟩ hV₀_fix).symm)
  simp only [FiniteMDP.optSSPQValue_def, hV_eq, FiniteMDP.bellmanQVal_def, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmean0, Fin.sum_univ_two]; simp [twoStateMDP, PMF.pure_apply, V₀]; norm_num
  · rw [hmean0, Fin.sum_univ_two]; simp [twoStateMDP, PMF.pure_apply, V₀]
  · rw [hmean1, Fin.sum_univ_two]; simp [twoStateMDP, PMF.pure_apply, V₀]

theorem twoState_maxReachVec_eq :
    twoStateTabularQ.maxReachVec twoStateMDP_isSSP 0 = WithLp.toLp 2 ![1, 0] := by
  have hrec : twoStateMDP.saHitProb 0 (fun _ ↦ twoStateImproperPolicy) 0
      (twoStateImproperPolicy 0) = 1 := by
    rw [← twoStateMDP.isRecurrent_iff_saHitProb_eq_one twoStateImproperPolicy 0]
    exact isRecurrent_twoStateImproperPolicy
  have hu0 : twoStateMDP.maxReachSA 0 0 0 = 1 :=
    (twoStateMDP.maxReachSA_recurrent_eq_one (sr := (0 : Fin 2))
      (fun s ↦ by fin_cases s <;> decide) hrec).1
  have hu1 : twoStateMDP.maxReachSA 0 0 1 = 0 := by
    rw [twoStateMDP.maxReachSA_bellman_of_recurrent (fun s ↦ by fin_cases s <;> decide) hrec,
      Fin.sum_univ_two]
    have hmax1 : finsetMax (twoStateMDP.admissible 1) (twoStateMDP.nonempty_admissible 1)
        (twoStateMDP.maxReachSA 0 1) = 0 := by
      refine le_antisymm ((finsetMax_le_iff _).2 fun a ha ↦ ?_) ?_
      · exact (twoStateMDP.maxReachSA_goal twoStateMDP_isSSP (by decide) ha).le
      · obtain ⟨a₀, ha₀⟩ := twoStateMDP.nonempty_admissible 1
        exact (twoStateMDP.maxReachSA_goal twoStateMDP_isSSP (by decide) ha₀).ge.trans
          (le_finsetMax_iff (twoStateMDP.nonempty_admissible 1) ha₀)
    rw [hmax1, mul_zero, add_zero]
    simp [twoStateMDP, PMF.pure_apply]
  ext j
  have hj : (twoStateTabularQ.maxReachVec twoStateMDP_isSSP 0) j =
      (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) j := by
    match j with
    | 0 =>
      calc (twoStateTabularQ.maxReachVec twoStateMDP_isSSP 0) 0
          = twoStateTabularQ.qVal (twoStateTabularQ.maxReachVec twoStateMDP_isSSP 0) 0 0 :=
            (twoStateTabularQ_qVal_00 _).symm
        _ = twoStateMDP.maxReachSA 0 0 0 :=
            twoStateTabularQ.qVal_maxReachVec_of_ne twoStateMDP_isSSP 0 (by decide) (by decide)
        _ = 1 := hu0
        _ = (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) 0 := by simp
    | 1 =>
      calc (twoStateTabularQ.maxReachVec twoStateMDP_isSSP 0) 1
          = twoStateTabularQ.qVal (twoStateTabularQ.maxReachVec twoStateMDP_isSSP 0) 0 1 :=
            (twoStateTabularQ_qVal_01 _).symm
        _ = twoStateMDP.maxReachSA 0 0 1 :=
            twoStateTabularQ.qVal_maxReachVec_of_ne twoStateMDP_isSSP 0 (by decide) (by decide)
        _ = 0 := hu1
        _ = (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) 1 := by simp
  exact hj

/-- Partial dataset `\mathcal{D}_1 = \{(s^1, a^1, -1)\}` (`ex:2dmdp`). -/
def twoStateD1 : twoStateMDP.UniqueDataset 1 1 where
  state _ := 0
  action _ := 0
  ne_goal _ := by decide
  admissible _ := by decide
  pairwise_ne _ _ _ := Subsingleton.elim _ _

/-- Complete dataset `\mathcal{D}_2 = \{(s^1, a^1, -1), (s^1, a^2, -1)\}` (`ex:2dmdp`). -/
def twoStateD2 : twoStateMDP.UniqueDataset 1 2 where
  state _ := 0
  action i := if i = 0 then 0 else 1
  ne_goal _ := by decide
  admissible i := by fin_cases i <;> decide
  pairwise_ne i j h := by
    fin_cases i <;> fin_cases j <;> simp at h ⊢

lemma isCompleteDataset_twoStateD2 : twoStateMDP.IsCompleteDataset 1 twoStateD2 := by
  intro s hs a ha
  have hs0 : s = 0 := by fin_cases s <;> simp at hs ⊢
  subst hs0
  have ha01 : a = 0 ∨ a = 1 := by fin_cases a <;> simp [twoStateMDP] at ha ⊢
  rcases ha01 with rfl | rfl
  · exact ⟨0, rfl, rfl⟩
  · exact ⟨1, rfl, rfl⟩

lemma twoState_greedyCone_improper_iff (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ twoStateMDP.greedyParamSet twoStateTabularQ.qVal twoStateImproperPolicy ↔ θ 1 ≤ θ 0 := by
  constructor
  · intro hθ
    have h0 := (hθ 0).2 1 (by decide)
    dsimp only [twoStateImproperPolicy] at h0
    rwa [twoStateTabularQ_qVal_01 θ, twoStateTabularQ_qVal_00 θ] at h0
  · intro hle s
    match s with
    | 0 =>
      refine ⟨by decide, fun a ha ↦ ?_⟩
      dsimp only [twoStateImproperPolicy]
      have ha01 : a = 0 ∨ a = 1 := by simpa [twoStateMDP] using ha
      rcases ha01 with rfl | rfl
      · exact le_rfl
      · rwa [twoStateTabularQ_qVal_01 θ, twoStateTabularQ_qVal_00 θ]
    | 1 =>
      refine ⟨by decide, fun a _ ↦ ?_⟩
      simp

lemma twoState_greedyCone_proper_iff (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ twoStateMDP.greedyParamSet twoStateTabularQ.qVal twoStateProperPolicy ↔ θ 0 ≤ θ 1 := by
  constructor
  · intro hθ
    have h0 := (hθ 0).2 0 (by decide)
    dsimp only [twoStateProperPolicy] at h0
    rwa [twoStateTabularQ_qVal_00 θ, twoStateTabularQ_qVal_01 θ] at h0
  · intro hle s
    match s with
    | 0 =>
      refine ⟨by decide, fun a ha ↦ ?_⟩
      dsimp only [twoStateProperPolicy]
      have ha01 : a = 0 ∨ a = 1 := by simpa [twoStateMDP] using ha
      rcases ha01 with rfl | rfl
      · rwa [twoStateTabularQ_qVal_00 θ, twoStateTabularQ_qVal_01 θ]
      · exact le_rfl
    | 1 =>
      refine ⟨by decide, fun a _ ↦ ?_⟩
      simp

/-- **Joint intended-domain non-vacuity check (Theorem 3, Corollary 2, `ex:2dmdp`)**:
on `twoStateMDP`, `twoStateD2`, and the Gaussian prior `σ = 10`, every hypothesis of Theorem 3 and
Corollary 2 is simultaneously satisfied at `θ^* = (-2, -1)`, proving `0 < m(\bar{r})` and
`0 < JG_τ(θ^*)`. -/
theorem twoState_hausdorff_nonvacuous :
    twoStateOptTheta ∈ bellmanFiber (twoStateMDP.constraintMap twoStateD2 twoStateTabularQ.qVal)
        (twoStateMDP.datasetMeanReward twoStateD2) ∧
      DifferentiableAt ℝ (twoStateMDP.constraintMap twoStateD2 twoStateTabularQ.qVal)
        twoStateOptTheta ∧
      0 < jacobianNormDet (twoStateMDP.constraintMap twoStateD2 twoStateTabularQ.qVal)
        twoStateOptTheta ∧
      0 < hausdorffNormalizingConst (fun θ ↦ ENNReal.ofReal (gaussianPriorDensity 10 θ))
        (twoStateMDP.constraintMap twoStateD2 twoStateTabularQ.qVal)
        (twoStateMDP.datasetMeanReward twoStateD2) := by
  have hq00 : twoStateTabularQ.qVal twoStateOptTheta 0 0 = -2 := by
    rw [twoStateTabularQ_qVal_00]; rfl
  have hq01 : twoStateTabularQ.qVal twoStateOptTheta 0 1 = -1 := by
    rw [twoStateTabularQ_qVal_01]; rfl
  have hfib : twoStateOptTheta ∈
      bellmanFiber (twoStateMDP.constraintMap twoStateD2 twoStateTabularQ.qVal)
        (twoStateMDP.datasetMeanReward twoStateD2) := by
    ext i
    change twoStateMDP.bellmanResidual twoStateTabularQ.qVal twoStateOptTheta
        (twoStateD2.state i) (twoStateD2.action i) =
      twoStateMDP.meanReward (twoStateD2.state i) (twoStateD2.action i)
    rw [FiniteMDP.bellmanResidual_def]
    have hmean0 : ∀ a', twoStateMDP.meanReward 0 a' = -1 := fun a' ↦ by
      rw [FiniteMDP.meanReward_def]
      simp [twoStateMDP]
    have hmax0 : finsetMax (twoStateMDP.admissible 0) (twoStateMDP.nonempty_admissible 0)
        (twoStateTabularQ.qVal twoStateOptTheta 0) = -1 := by
      refine le_antisymm ((finsetMax_le_iff _).2 fun b hb ↦ ?_) ?_
      · have hb01 : b = 0 ∨ b = 1 := by simpa [twoStateMDP] using hb
        rcases hb01 with rfl | rfl
        · rw [hq00]; norm_num
        · rw [hq01]
      · exact hq01 ▸
          le_finsetMax_iff (twoStateMDP.nonempty_admissible 0) (by decide : (1 : Fin 3) ∈ _)
    have hmax1 : finsetMax (twoStateMDP.admissible 1) (twoStateMDP.nonempty_admissible 1)
        (twoStateTabularQ.qVal twoStateOptTheta 1) = 0 := by
      refine le_antisymm ((finsetMax_le_iff _).2 fun b _ ↦ by simp) ?_
      obtain ⟨a₀, ha₀⟩ := twoStateMDP.nonempty_admissible 1
      simpa using le_finsetMax_iff (twoStateMDP.nonempty_admissible 1)
        (f := twoStateTabularQ.qVal twoStateOptTheta 1) ha₀
    fin_cases i
    · change twoStateTabularQ.qVal twoStateOptTheta 0 0 - ∑ s' : Fin 2,
          (twoStateMDP.trans 0 0 s').toReal *
            finsetMax (twoStateMDP.admissible s') (twoStateMDP.nonempty_admissible s')
              (twoStateTabularQ.qVal twoStateOptTheta s') = twoStateMDP.meanReward 0 0
      rw [hmean0, Fin.sum_univ_two, hq00, hmax0]
      simp [twoStateMDP, PMF.pure_apply]
      norm_num
    · change twoStateTabularQ.qVal twoStateOptTheta 0 1 - ∑ s' : Fin 2,
          (twoStateMDP.trans 0 1 s').toReal *
            finsetMax (twoStateMDP.admissible s') (twoStateMDP.nonempty_admissible s')
              (twoStateTabularQ.qVal twoStateOptTheta s') = twoStateMDP.meanReward 0 1
      rw [hmean0, Fin.sum_univ_two, hq01, hmax1]
      simp [twoStateMDP, PMF.pure_apply]
  have hdiff : DifferentiableAt ℝ (twoStateMDP.constraintMap twoStateD2 twoStateTabularQ.qVal)
      twoStateOptTheta := by
    rw [twoStateTabularQ.differentiableAt_constraintMap_iff twoStateD2]
    intro s' _ hns a₁ ha₁ a₂ ha₂
    have hs0 : s' = 0 := by fin_cases s' <;> simp at hns ⊢
    subst hs0
    have heq1 : a₁ = 1 := by
      rcases ha₁ with ⟨hadm₁, hmax₁⟩
      have ha01 : a₁ = 0 ∨ a₁ = 1 := by simpa [twoStateMDP] using hadm₁
      rcases ha01 with rfl | rfl
      · exfalso
        have hle := hmax₁ 1 (by decide)
        rw [hq00, hq01] at hle
        norm_num at hle
      · rfl
    have heq2 : a₂ = 1 := by
      rcases ha₂ with ⟨hadm₂, hmax₂⟩
      have ha01 : a₂ = 0 ∨ a₂ = 1 := by simpa [twoStateMDP] using hadm₂
      rcases ha01 with rfl | rfl
      · exfalso
        have hle := hmax₂ 1 (by decide)
        rw [hq00, hq01] at hle
        norm_num at hle
      · rfl
    exact heq1.trans heq2.symm
  have hp_meas : Measurable (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (gaussianPriorDensity 10 θ)) :=
    (continuous_gaussianPriorDensity 10).measurable.ennreal_ofReal
  have hp_pos : ∀ θ ∈ bellmanFiber (twoStateMDP.constraintMap twoStateD2 twoStateTabularQ.qVal)
      (twoStateMDP.datasetMeanReward twoStateD2),
      ENNReal.ofReal (gaussianPriorDensity 10 θ) ≠ 0 := fun θ _ ↦
    (ENNReal.ofReal_pos.2 (Finset.prod_pos fun _ _ ↦
      gaussianPDFReal_pos _ _ _ fun h ↦ by
        have h0 : ((10 : ℝ) ^ 2) = 0 := congrArg Subtype.val h; norm_num at h0)).ne'
  refine ⟨hfib, hdiff,
    (twoStateTabularQ.hausdorffMaintextTabular twoStateMDP_isSSP twoStateMDP_hasAssumption2
      twoStateD2).2.2 twoStateOptTheta hfib hdiff,
    twoStateTabularQ.pos_hausdorffNormalizingConst twoStateMDP_isSSP twoStateMDP_hasAssumption2
      twoStateD2 hp_meas hfib hdiff hp_pos⟩

noncomputable instance instFintypeNextStateSupportTwoStateD2 :
    Fintype ↥(twoStateMDP.nextStateSupport twoStateD2) :=
  Fintype.ofFinite _

noncomputable instance instFintypeSupportChoiceTwoStateD2 :
    Fintype (twoStateMDP.SupportChoice (twoStateMDP.nextStateSupport twoStateD2)) :=
  @Fintype.ofFinite _ (twoStateMDP.finite_supportChoice _)

/-- **Joint intended-domain non-vacuity check (Proposition 1, `ex:2dmdp`)**:
on `twoStateMDP`, `twoStateD2`, `σ = 10`, and `ε = 2`, the approximate posterior equals the
truncated-Gaussian mixture over `\mathcal{L}^{\mathcal{D}_2}`. -/
theorem twoState_gaussianMixture_nonvacuous
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : MeasurableSet E) :
    twoStateMDP.gaussianApproxPosterior twoStateD2 twoStateTabularQ.qVal 2
        (gaussianPriorDensity 10) E =
      (∑ ℓ : twoStateMDP.SupportChoice (twoStateMDP.nextStateSupport twoStateD2),
          ENNReal.ofReal (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 2))
            (bellmanObsCov 10 2 (twoStateTabularQ.bellmanPolicyMatrix
              (fun i ↦ (twoStateD2.state i, twoStateD2.action i,
                twoStateMDP.meanReward (twoStateD2.state i) (twoStateD2.action i)))
              twoStateD2.ne_goal twoStateD2.admissible
              (instF_obs := instFintypeNextStateSupportTwoStateD2) ℓ))
            (twoStateMDP.datasetMeanReward twoStateD2)) *
          multivariateGaussian
            (bellmanCondMean 10 2 (twoStateTabularQ.bellmanPolicyMatrix
              (fun i ↦ (twoStateD2.state i, twoStateD2.action i,
                twoStateMDP.meanReward (twoStateD2.state i) (twoStateD2.action i)))
              twoStateD2.ne_goal twoStateD2.admissible
              (instF_obs := instFintypeNextStateSupportTwoStateD2) ℓ)
              (twoStateMDP.datasetMeanReward twoStateD2))
            (bellmanCondCov 10 2 (twoStateTabularQ.bellmanPolicyMatrix
              (fun i ↦ (twoStateD2.state i, twoStateD2.action i,
                twoStateMDP.meanReward (twoStateD2.state i) (twoStateD2.action i)))
              twoStateD2.ne_goal twoStateD2.admissible
              (instF_obs := instFintypeNextStateSupportTwoStateD2) ℓ))
            (E ∩ twoStateTabularQ.greedySupportCone ℓ)) /
        (∑ ℓ : twoStateMDP.SupportChoice (twoStateMDP.nextStateSupport twoStateD2),
          ENNReal.ofReal (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 2))
            (bellmanObsCov 10 2 (twoStateTabularQ.bellmanPolicyMatrix
              (fun i ↦ (twoStateD2.state i, twoStateD2.action i,
                twoStateMDP.meanReward (twoStateD2.state i) (twoStateD2.action i)))
              twoStateD2.ne_goal twoStateD2.admissible
              (instF_obs := instFintypeNextStateSupportTwoStateD2) ℓ))
            (twoStateMDP.datasetMeanReward twoStateD2)) *
          multivariateGaussian
            (bellmanCondMean 10 2 (twoStateTabularQ.bellmanPolicyMatrix
              (fun i ↦ (twoStateD2.state i, twoStateD2.action i,
                twoStateMDP.meanReward (twoStateD2.state i) (twoStateD2.action i)))
              twoStateD2.ne_goal twoStateD2.admissible
              (instF_obs := instFintypeNextStateSupportTwoStateD2) ℓ)
              (twoStateMDP.datasetMeanReward twoStateD2))
            (bellmanCondCov 10 2 (twoStateTabularQ.bellmanPolicyMatrix
              (fun i ↦ (twoStateD2.state i, twoStateD2.action i,
                twoStateMDP.meanReward (twoStateD2.state i) (twoStateD2.action i)))
              twoStateD2.ne_goal twoStateD2.admissible
              (instF_obs := instFintypeNextStateSupportTwoStateD2) ℓ))
            (twoStateTabularQ.greedySupportCone ℓ)) :=
  (twoStateTabularQ.gaussianApproxPosterior_eq_mixture twoStateMDP_isSSP twoStateD2
    (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 2) E hE).1

/-- **Joint intended-domain non-vacuity check (Lemmas 1–2, Theorems 4(i)–(ii), `ex:2dmdp`)**:
on `twoStateMDP` and the complete dataset `twoStateD2`:
1. `hat{L}_ε(θ + c u | D₂) = hat{L}_ε(θ | D₂)` for all `θ ∈ O^φ`, `c > 0`, `ε > 0` (`u = (1, 0)`);
2. at `θ^* = (-2, -1)`, likelihood invariance along `c u` for all `c > 0` forces `u = 0`;
3. `∫_{O^φ} hat{L}_ε(θ | D₂) dθ = ⊤` for the improper policy `φ`, while
4. `∫_{O^μ} hat{L}_ε(θ | D₂) dθ < ⊤` for the proper policy `μ`. -/
theorem twoState_unboundedLikelihood_nonvacuous {ε : ℝ} (hε : 0 < ε) :
    (∀ θ ∈ twoStateMDP.greedyParamSet twoStateTabularQ.qVal twoStateImproperPolicy,
      ∀ c : ℝ, 0 < c →
        twoStateMDP.gaussianApproxLikelihood twoStateD2 twoStateTabularQ.qVal ε
          (θ + c • WithLp.toLp 2 ![1, 0]) =
        twoStateMDP.gaussianApproxLikelihood twoStateD2 twoStateTabularQ.qVal ε θ) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2),
      (∀ c : ℝ, 0 < c →
        twoStateMDP.gaussianApproxLikelihood twoStateD2 twoStateTabularQ.qVal ε
          (twoStateOptTheta + c • u) =
        twoStateMDP.gaussianApproxLikelihood twoStateD2 twoStateTabularQ.qVal ε twoStateOptTheta) →
      u = 0) ∧
    (∫⁻ θ in twoStateMDP.greedyParamSet twoStateTabularQ.qVal twoStateImproperPolicy,
      ENNReal.ofReal (twoStateMDP.gaussianApproxLikelihood twoStateD2 twoStateTabularQ.qVal ε θ)
        ∂volume = ⊤) ∧
    (∫⁻ θ in twoStateMDP.greedyParamSet twoStateTabularQ.qVal twoStateProperPolicy,
      ENNReal.ofReal (twoStateMDP.gaussianApproxLikelihood twoStateD2 twoStateTabularQ.qVal ε θ)
        ∂volume < ⊤) := by
  have hϕ : ∀ s : Fin 2, twoStateImproperPolicy s ∈ finsetArgmax (twoStateMDP.admissible s)
      (twoStateTabularQ.qVal (twoStateTabularQ.maxReachVec twoStateMDP_isSSP 0) s) := by
    intro s
    rw [twoState_maxReachVec_eq]
    match s with
    | 0 =>
      refine ⟨by decide, fun b hb ↦ ?_⟩
      dsimp only [twoStateImproperPolicy]
      have hb01 : b = 0 ∨ b = 1 := by simpa [twoStateMDP] using hb
      rcases hb01 with rfl | rfl
      · exact le_rfl
      · rw [twoStateTabularQ_qVal_01, twoStateTabularQ_qVal_00]
        change (0 : ℝ) ≤ 1
        norm_num
    | 1 =>
      refine ⟨by decide, fun _ _ ↦ ?_⟩
      simp
  have hθ_proper : ∀ μ : Fin 2 → Fin 3,
      (∀ s : Fin 2, μ s ∈ finsetArgmax (twoStateMDP.admissible s)
        (twoStateTabularQ.qVal twoStateOptTheta s)) →
      twoStateMDP.IsProperDetPolicy 1 μ := by
    intro μ hμ
    have hμ0 : μ 0 = 1 := by
      have hm := hμ 0
      have ha01 : μ 0 = 0 ∨ μ 0 = 1 := by simpa [twoStateMDP] using hm.1
      rcases ha01 with h0 | h1
      · exfalso
        have hle := hm.2 1 (by decide)
        rw [h0, twoStateTabularQ_qVal_00, twoStateTabularQ_qVal_01] at hle
        change (-1 : ℝ) ≤ -2 at hle
        norm_num at hle
      · exact h1
    have hμ1 : μ 1 = 2 := by
      have hm1 : μ 1 ∈ ({2} : Finset (Fin 3)) := twoStateMDP_isSSP.admissible_goal ▸ (hμ 1).1
      exact Finset.mem_singleton.1 hm1
    have hμ_eq : μ = twoStateProperPolicy := by
      funext s
      match s with
      | 0 => exact hμ0
      | 1 => exact hμ1
    rw [hμ_eq]
    exact isProperDetPolicy_twoStateProperPolicy
  refine ⟨fun θ hθ c hc ↦ ?_, fun u hinv ↦ ?_, ?_, ?_⟩
  · rw [← twoState_maxReachVec_eq]
    exact twoStateTabularQ.gaussianApproxLikelihood_add_smul_maxReachVec twoStateMDP_isSSP
      (sr := 0) (by decide) (fun s ↦ by fin_cases s <;> decide)
      isRecurrent_twoStateImproperPolicy hϕ hθ hε hc twoStateD2
  · exact twoStateTabularQ.gaussianApproxLikelihood_complete_invariance_imp_zero twoStateMDP_isSSP
      isCompleteDataset_twoStateD2 hθ_proper hε hinv
  · exact twoStateTabularQ.gaussianApproxLikelihood_improper_integral_eq_top twoStateMDP_isSSP
      (sr := 0) (by decide) (fun s ↦ by fin_cases s <;> decide)
      isRecurrent_twoStateImproperPolicy hϕ twoStateD2 hε
  · exact twoStateTabularQ.gaussianApproxLikelihood_proper_integral_lt_top twoStateMDP_isSSP
      isProperDetPolicy_twoStateProperPolicy twoStateD2 isCompleteDataset_twoStateD2 hε

end Example1TwoStateMDP

end Papers.arxiv_2606_04845

end
end
